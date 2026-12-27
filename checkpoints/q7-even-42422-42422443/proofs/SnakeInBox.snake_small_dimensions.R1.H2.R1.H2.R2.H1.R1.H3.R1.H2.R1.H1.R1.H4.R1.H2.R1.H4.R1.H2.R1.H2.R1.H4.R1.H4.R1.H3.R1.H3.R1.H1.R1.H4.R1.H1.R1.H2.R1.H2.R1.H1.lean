import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s37344 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260675) (lf 124809335406672) (lf 90117)) (node (lf 6641602578041397330052) (lf 12080701492) (lf 127555697705016) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 8855364991469339918380) (lf 56630687948871) (lf 56630687948871)) (node (lf 134705812644005) (lf 9298167932724164952142) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1646745) (lf 3424565) (lf 990873291411587086) (lf 1646745)) (node (lf 97318390292621) (lf 1117005966346223694) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531337228) (lf 119858445107246) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 892971) (lf 9298185951520720978006) (lf 892971) (lf 892971))) (node (node (lf 14026940557) (lf 3539301) (lf 101165002326036) (lf 14026940557)) (node (lf 11289668610479358230546) (lf 1144039658134208517) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8855378520966094717072) (lf 8486466143189543338036) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718383) (lf 1044959917515800588) (lf 17114718383) (lf 17114718383))) (node (node (lf 32437539397643) (lf 126452897726492) (lf 7674728328156437577760) (lf 32437539397643)) (node (lf 16711622809) (lf 15301640220) (lf 16711622809) (lf 16711622809)) (node (lf 14832853147) (lf 113263388508236) (lf 14832853147) (lf 14832853147)) (node (lf 8121147495) (lf 124809335013408) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1335435) (lf 3211535) (lf 7969633027961332547596) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1144013270325116980) (lf 8560226106682844512324) (lf 8486285992611741450374)) (node (lf 8486466157489772093574) (lf 9298122878036193493036) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143297191) (lf 125358687682646) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624369291) (lf 3350935) (lf 7674593210272011567118) (lf 13624369291)) (node (lf 1433647) (lf 15435874309) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 8855419035764380090414) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 9298185953719744233562) (lf 1958091) (lf 1958091))) (node (node (lf 14161207443) (lf 3408241) (lf 6789122477532624715798) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 11543085084) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106587207) (lf 9372026952319524274228) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085498367919587504) (lf 16845488142) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1279039888305635340) (lf 927836086473162757) (lf 96768029491236) (lf 1279039888305635340)) (node (lf 12685107373) (lf 1035951066443415580) (lf 12685107373) (lf 12685107373)) (node (lf 17114603739) (lf 8043744298613848326220) (lf 17114603739) (lf 17114603739)) (node (lf 66527500640313) (lf 1044959919126413348) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 188423) (lf 3277083) (lf 990876589812301836) (lf 188423)) (node (lf 11879653541) (lf 1135009369000722437) (lf 127557845188696) (lf 11879653541)) (node (lf 15638012103) (lf 6862999539014284247086) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 136354475212896) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046280383705464964) (lf 3359055) (lf 7674728318260832927758) (lf 7527046280383705464964)) (node (lf 131403384938639) (lf 17046757502) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 8855274923874838855732) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501005) (lf 9372026976508780085344) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777027746147745798) (lf 3506553) (lf 846764701210902554) (lf 10256777027746147745798)) (node (lf 9002857885867424645268) (lf 1035926877187244060) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430036119) (lf 8265069188806141919290) (lf 14430036119) (lf 14430036119)) (node (lf 2023669) (lf 1022405086409916438) (lf 2023669) (lf 2023669))) (node (node (lf 1297054836503805968) (lf 1135001673023848492) (lf 8560081975002093977638) (lf 1297054836503805968)) (node (lf 12416589985) (lf 95669054717996) (lf 12416589985) (lf 12416589985)) (node (lf 1843297) (lf 9150611993433217990732) (lf 1843297) (lf 1843297)) (node (lf 1024123) (lf 124809335144496) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598041) (lf 3227943) (lf 120958896668684) (lf 598041)) (node (lf 12550791339) (lf 1135019264605519877) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 9371783754641110941742) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 139654620758136) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140973581) (lf 3440987) (lf 990876590349172756) (lf 1140973581)) (node (lf 11879702701) (lf 1117012563415990362) (lf 11879702701) (lf 11879702701)) (node (lf 101553901283135817486237712) (lf 8265069185507607035956) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584211023) (lf 9372081028500401651824) (lf 7584211023) (lf 7584211023))) (node (node (lf 5972959257) (lf 3539327) (lf 14765211674) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 1117004865827602460) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 8412679170193105797178) (lf 136903762043033) (lf 136903762043033)) (node (lf 2007157) (lf 124807187480602) (lf 2007157) (lf 2007157))) (node (node (lf 11476983971) (lf 1026916381478387758) (lf 7969876242132420296752) (lf 11476983971)) (node (lf 55530505150531) (lf 7896044227642150830124) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709890896033) (lf 8043744299713359953998) (lf 123709890896033) (lf 123709890896033)) (node (lf 139104127525053) (lf 118759873077336) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 13959651408) (lf 286731)) (node (lf 8412526040113757855876) (lf 1008905281503756340) (lf 13289095238) (lf 8412526040113757855876)) (node (lf 98531217821735768159698950) (lf 119858310889516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8707908163813707907236) (lf 9371972923417646891086) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1006739467) (lf 3211577) (lf 990874390923231246) (lf 1006739467)) (node (lf 97318390243469) (lf 14362001413) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510062301381) (lf 136351119769646) (lf 121510062301381) (lf 121510062301381)) (node (lf 909355) (lf 9298194958719975735382) (lf 909355) (lf 909355))) (node (node (lf 7674638256168252850316) (lf 3457383) (lf 12617678868) (lf 7674638256168252850316)) (node (lf 12148170899) (lf 1117019160351539302) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 9371909858729212428340) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 1022401787338113038) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10404368996933625331722) (lf 136348502523932) (lf 7674737335355692335136) (lf 10404368996933625331722)) (node (lf 11585104751532957909018) (lf 16912449564) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890977997) (lf 8486430127586663841868) (lf 123709890977997) (lf 123709890977997)) (node (lf 7986798679) (lf 16845635616) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597603) (lf 3178773) (lf 6051198665889813790732) (lf 1597603)) (node (lf 3825541159) (lf 12482723845) (lf 14765555780) (lf 3825541159)) (node (lf 5436416071) (lf 9150566939844758159404) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 138552827412566) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217674763) (lf 3342661) (lf 7674638246268285353998) (lf 42334217674763)) (node (lf 26941189316623) (lf 16107217008) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920481182758551622) (lf 8855446057362144362542) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056395) (lf 9371981937213971415130) (lf 2056395) (lf 2056395))) (node (node (lf 1220629) (lf 3506545) (lf 990888685111476246) (lf 1220629)) (node (lf 103916265447589) (lf 1035922479140667420) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511405016791359471638) (lf 7600977394952135344186) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085497268139327664) (lf 1022408384810631188) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1319067) (lf 963864884028997637) (lf 936838887815757860) (lf 1319067)) (node (lf 12685058221) (lf 1117018059967332380) (lf 12685058221) (lf 12685058221)) (node (lf 1843415) (lf 9150548943038434689100) (lf 1843415) (lf 1843415)) (node (lf 113643491687329514818043960) (lf 1022418281623388198) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1237127) (lf 3473693) (lf 7674566187574735667212) (lf 1237127)) (node (lf 15637815465) (lf 13690830853) (lf 15637815465) (lf 15637815465)) (node (lf 14564335817) (lf 8043591159733843034158) (lf 14564335817) (lf 14564335817)) (node (lf 108807456308923179341512744) (lf 131956697071716) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961448974183116652550) (lf 3244369) (lf 114358739402766) (lf 9961448974183116652550)) (node (lf 1071953480082866318) (lf 1035945571099918422) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781587041621250719886) (lf 112162266251316) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980517101) (lf 9371981942711529554020) (lf 16980517101) (lf 16980517101))) (node (node (lf 1237139) (lf 3391869) (lf 846766900234190874) (lf 1237139)) (node (lf 12013854871) (lf 1144013269854748700) (lf 12013854871) (lf 12013854871)) (node (lf 53332287348809) (lf 9371873833230728282170) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007219) (lf 1022425977131155478) (lf 2007219) (lf 2007219))) (node (node (lf 1297089471455625232) (lf 810743599498428462) (lf 120957419634726) (lf 1297089471455625232)) (node (lf 12617908384) (lf 9297942734051098345516) (lf 12617908384) (lf 12617908384)) (node (lf 193520556769312) (lf 9298276018015710412876) (lf 193520556769312) (lf 193520556769312)) (node (lf 2072827) (lf 16845766704) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1187975) (lf 3391789) (lf 9395748876) (lf 1187975)) (node (lf 6862972516324592599178) (lf 13825064967) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 8265060175009817395246) (lf 14698504387) (lf 14698504387)) (node (lf 136905372803273) (lf 8486484176279750525014) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2214731789) (lf 3318163) (lf 7674566191972782178324) (lf 2214731789)) (node (lf 16174686383) (lf 1080987064797626464) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595533) (lf 9371873829932193398836) (lf 132505178595533) (lf 132505178595533)) (node (lf 7449927727) (lf 1022399588180606988) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393367) (lf 98959536390149) (lf 90170691190816) (lf 12416393367)) (node (lf 12416622761) (lf 963883575726948380) (lf 12416622761) (lf 12416622761)) (node (lf 1008925627905540248) (lf 9371909862027747311674) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389566565) (lf 124809334964250) (lf 8389566565) (lf 8389566565))) (node (node (lf 55528894275619) (lf 1116988373152940037) (lf 114361021104176) (lf 55528894275619)) (node (lf 11953940561512800755716) (lf 112161729380396) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 843875) (lf 8855401038958056620110) (lf 843875) (lf 843875)) (node (lf 1139548160517701820) (lf 1859772) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 1802339) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 1035926879268028468) (lf 14497054808) (lf 10847144904496058220550)) (node (lf 127008023060679) (lf 136350985551916) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273252903) (lf 9371981930616901648462) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9597722763) (lf 3359035) (lf 6493974567954688507918) (lf 9597722763)) (node (lf 130304007577741) (lf 14630469637) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 8265105211006091182126) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133264657432618) (lf 9298276023513268551766) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1812127763) (lf 3359083) (lf 107762072190996) (lf 1812127763)) (node (lf 12550824099) (lf 1144046255673950320) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 9371927873127721943092) (lf 6107586627) (lf 6107586627)) (node (lf 13577312605488510795824) (lf 124807187382286) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550627467) (lf 783720896249823237) (lf 990906277968871456) (lf 12550627467)) (node (lf 103916399648923) (lf 1117010363385823260) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520908) (lf 119860458373196) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2040055) (lf 124807187562532) (lf 2040055) (lf 2040055)))) (node (node (node (lf 172037) (lf 3162391) (lf 7674512144379207122956) (lf 172037)) (node (lf 7046766629) (lf 1008908577555300357) (lf 118760544075846) (lf 7046766629)) (node (lf 5973286981) (lf 8855464070661142249516) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498665) (lf 126458467762266) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 80999653353768227677749252) (lf 3260743) (lf 8560117990604973473806) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169894) (lf 16643981319) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920480632667160590) (lf 9298276001523035996206) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1941613) (lf 9372063002007264231514) (lf 1941613) (lf 1941613))) (node (node (lf 10182836929063844724740) (lf 3424627) (lf 12617695254) (lf 10182836929063844724740)) (node (lf 134702591025301) (lf 1144008871808172060) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564384967) (lf 8265060181606887161914) (lf 14564384967) (lf 14564384967)) (node (lf 958515) (lf 1022425976996937748) (lf 958515) (lf 958515))) (node (node (lf 10403111055) (lf 1008900880973791237) (lf 990906278237306916) (lf 10403111055)) (node (lf 1135011022429913260) (lf 1117019159478976540) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1794263) (lf 8855419052257054507084) (lf 1794263) (lf 1794263)) (node (lf 136905641107641) (lf 1022431475763118118) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 204807) (lf 3211553) (lf 7231862344203410636812) (lf 204807)) (node (lf 3959791659) (lf 963882476215304199) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 9297969756748374245422) (lf 5302231115) (lf 5302231115)) (node (lf 136904835916005) (lf 131956831289446) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9961593105863866925062) (lf 3424599) (lf 127552879132686) (lf 9961593105863866925062)) (node (lf 26941189365801) (lf 1117010364392734806) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412361) (lf 8412634130898297126964) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676941) (lf 9372063007504822370404) (lf 15906676941) (lf 15906676941))) (node (node (lf 1677910037) (lf 3506557) (lf 96767358402586) (lf 1677910037)) (node (lf 135252279705750) (lf 1116994970222805020) (lf 135252279705750) (lf 135252279705750)) (node (lf 66526963769417) (lf 125356808634426) (lf 66526963769417) (lf 66526963769417)) (node (lf 2023603) (lf 138003474464790) (lf 2023603) (lf 2023603))) (node (node (lf 1843361) (lf 927837189676056622) (lf 127554489745446) (lf 1843361)) (node (lf 4765294659) (lf 8043591158634331406380) (lf 4765294659) (lf 4765294659)) (node (lf 15101305049) (lf 119860592590926) (lf 15101305049) (lf 15101305049)) (node (lf 2072701) (lf 1022435875017654328) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1187973) (lf 3522861) (lf 990906276626694156) (lf 1187973)) (node (lf 26941055082509) (lf 1026933973664432206) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 8043708253324154880046) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855486620552901755048) (lf 9371927891819419615318) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5436088337) (lf 3473761) (lf 846766899831537684) (lf 5436088337)) (node (lf 16174686381) (lf 1135030260460388448) (lf 16174686381) (lf 16174686381)) (node (lf 132505178595473) (lf 125356405981236) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194343) (lf 1022408384273760268) (lf 16175194343) (lf 16175194343))) (node (node (lf 14563877013) (lf 229381) (lf 96767761055776) (lf 14563877013)) (node (lf 1515673) (lf 1035941170838618140) (lf 1515673) (lf 1515673)) (node (lf 1117015867454455960) (lf 9371927876426256826426) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16712114405) (lf 1022407286104293408) (lf 16712114405) (lf 16712114405))) (node (node (lf 88253503491431971867082756) (lf 837768490630152197) (lf 12617973816) (lf 88253503491431971867082756)) (node (lf 918844288368394372) (lf 8486421102795223040044) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1859779) (lf 8486484171881704013902) (lf 1859779) (lf 1859779)) (node (lf 1720444884832141422) (lf 15235317828) (lf 1720444884832141422) (lf 1720444884832141422))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 5534662810227242549260) (lf 1597573)) (node (lf 11745419427) (lf 1116991672560844852) (lf 15570108478) (lf 11745419427)) (node (lf 127008023109831) (lf 8265105209906579554348) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563297027211302) (lf 9372062995410194464846) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403045515) (lf 3506491) (lf 87970459942926) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 15033171975) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 9150548926545760272430) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 9298167939321234718810) (lf 1941707) (lf 1941707))) (node (node (lf 12013707411) (lf 3506539) (lf 114359142055956) (lf 12013707411)) (node (lf 64324987297813) (lf 1144052852877934716) (lf 64324987297813) (lf 64324987297813)) (node (lf 14698569923) (lf 9371972909123995729972) (lf 14698569923) (lf 14698569923)) (node (lf 132507057856689) (lf 1022435872199081998) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 18143888236565) (lf 837764092583575557) (lf 127554087092256) (lf 18143888236565)) (node (lf 1126003273486385306) (lf 1080983764853276700) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 138553297944780) (lf 131955086458956) (lf 138553297944780) (lf 138553297944780)) (node (lf 16577781975) (lf 1022431475628900388) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1220741) (lf 3293463) (lf 990874390789013516) (lf 1220741)) (node (lf 11342766245) (lf 1080966172666970117) (lf 118761215164496) (lf 11342766245)) (node (lf 7047159881) (lf 9372026947921477763116) (lf 7047159881) (lf 7047159881)) (node (lf 66527500754985) (lf 139652607492186) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552835723) (lf 3391821) (lf 12617629710) (lf 112711552835723)) (node (lf 97318524477583) (lf 16912539772) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967751) (lf 7600896326860307644468) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194605) (lf 9298185957018279116896) (lf 7584194605) (lf 7584194605))) (node (node (lf 98966046916740) (lf 3375481) (lf 114359276273686) (lf 98966046916740)) (node (lf 9002857885867424759972) (lf 837768490630152220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134471) (lf 9371864826031473524794) (lf 14430134471) (lf 14430134471)) (node (lf 811091) (lf 1044959918052671508) (lf 811091) (lf 811091))) (node (node (lf 87971266216078) (lf 1080958476085460997) (lf 14765293604) (lf 87971266216078)) (node (lf 174830805049390) (lf 1144046255204073500) (lf 174830805049390) (lf 174830805049390)) (node (lf 1761487) (lf 8412724216084984234060) (lf 1761487) (lf 1761487)) (node (lf 1121531563521802424) (lf 15235072038) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 204817) (lf 3195173) (lf 990888684440387596) (lf 204817)) (node (lf 11611234467) (lf 1080976068271767557) (lf 11611234467) (lf 11611234467)) (node (lf 6107521091) (lf 7896044228741662457902) (lf 6107521091) (lf 6107521091)) (node (lf 132506789404841) (lf 136355548954736) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745222795) (lf 3227993) (lf 990874391325884436) (lf 11745222795)) (node (lf 62125695672337) (lf 1080983764853276677) (lf 62125695672337) (lf 62125695672337)) (node (lf 62128917192781) (lf 9371864822732938641460) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906480301) (lf 9298276032309361573990) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797333) (lf 3408255) (lf 120956614328346) (lf 2214797333)) (node (lf 1515577) (lf 981896874993221660) (lf 1515577) (lf 1515577)) (node (lf 103972048137830297584074776) (lf 138550948364346) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859795) (lf 1022405086678351898) (lf 1859795) (lf 1859795))) (node (node (lf 3422855203) (lf 963865986829303854) (lf 12617908272) (lf 3422855203)) (node (lf 13624729795) (lf 9297969755648862617644) (lf 13624729795) (lf 13624729795)) (node (lf 15101272225) (lf 131955220676686) (lf 15101272225) (lf 15101272225)) (node (lf 208915598884972) (lf 16845832248) (lf 208915598884972) (lf 208915598884972)))) (node (node (node (lf 1253521) (lf 3244337) (lf 14765096972) (lf 1253521)) (node (lf 11068532857727317475340) (lf 1080977169192976462) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12248998395249496195084) (lf 9150512897748741242926) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909421) (lf 9298167937122211463254) (lf 909421) (lf 909421))) (node (node (lf 11879456911) (lf 3391845) (lf 990888684977258516) (lf 11879456911)) (node (lf 8855234388183685070992) (lf 1080989262411497479) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353737) (lf 138550545711156) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 1022431474018287628) (lf 17114718439) (lf 17114718439))) (node (node (lf 7969822190145161576596) (lf 117656804573212) (lf 120958896832544) (lf 7969822190145161576596)) (node (lf 12416622761) (lf 1144027563506122780) (lf 12416622761) (lf 12416622761)) (node (lf 1558312547386998810) (lf 9372026955618059157562) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 16443547829) (lf 124807187529760) (lf 16443547829) (lf 16443547829))) (node (node (lf 125906229436579) (lf 927840488210939956) (lf 114361557975096) (lf 125906229436579)) (node (lf 1026932878649892996) (lf 9371864818334892130348) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 107598678076773038304280644) (lf 9371927887421373104206) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 14093884496544902529086) (lf 1044959921408114758) (lf 14093884496544902529086) (lf 14093884496544902529086)))))) (node (node (node (node (node (lf 90119) (lf 3293443) (lf 1044959922079203408) (lf 90119)) (node (lf 8412490009117514285188) (lf 963869285229969460) (lf 114361826410558) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 9150512896649229615148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 128108474179749) (lf 9371954909019137376334) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1646761) (lf 3473717) (lf 8559955861018387841038) (lf 1646761)) (node (lf 95119232770189) (lf 1135020364117164037) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 123156980039726) (lf 114912724082829) (lf 114912724082829)) (node (lf 909411) (lf 9371972927815693402198) (lf 909411) (lf 909411))) (node (node (lf 11879587985) (lf 3359079) (lf 972880883537870868) (lf 11879587985)) (node (lf 1482931) (lf 1144039658604183652) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966672) (lf 8855401024664405458996) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040714415) (lf 9396051980) (lf 16040714415) (lf 16040714415))) (node (node (lf 50029725442059) (lf 131948911755269) (lf 7969876233336327274528) (lf 50029725442059)) (node (lf 1531963) (lf 15435874332) (lf 1531963) (lf 1531963)) (node (lf 14698569883) (lf 7896134317226884448332) (lf 14698569883) (lf 14698569883)) (node (lf 8121147479) (lf 1044959918857977888) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1597579) (lf 3244303) (lf 990869992742436876) (lf 1597579)) (node (lf 1384489) (lf 1144013269854748679) (lf 114362363281476) (lf 1384489)) (node (lf 8486466157489704943750) (lf 9371909854331165917228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805189808295) (lf 126458199326806) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 7453250302387237781643) (lf 3547567) (lf 990883187016384526) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 15436128358) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898083468) (lf 9150566940944269787182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 9371972930014716657754) (lf 1958059) (lf 1958059))) (node (node (lf 12013756563) (lf 3441009) (lf 7969714098252183502870) (lf 12013756563)) (node (lf 101716973740181) (lf 963864884028997660) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 9298276004821570879540) (lf 48934106488855) (lf 48934106488855)) (node (lf 8892402629997261095088) (lf 1022401787740766228) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1279038238836817932) (lf 11543085061) (lf 990893084097576996) (lf 1279038238836817932)) (node (lf 16980091067) (lf 1080987063388209180) (lf 16980091067) (lf 16980091067)) (node (lf 1843419) (lf 8265105227498765598796) (lf 1843419) (lf 1843419)) (node (lf 13872496543863466164312) (lf 11006664740) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 319495) (lf 3375389) (lf 84671790792716) (lf 319495)) (node (lf 12416524453) (lf 1135009369605242938) (lf 15571058792) (lf 12416524453)) (node (lf 14027399365) (lf 7527082325669036064814) (lf 14027399365) (lf 14027399365)) (node (lf 66527500738601) (lf 138553498501216) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 918828891447050372) (lf 3408207) (lf 107761669537806) (lf 918828891447050372)) (node (lf 792729753094504590) (lf 981902375571374166) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 13893198023) (lf 9150422829054728552500) (lf 13893198023) (lf 13893198023)) (node (lf 8389500973) (lf 9372081019704308629600) (lf 8389500973) (lf 8389500973))) (node (node (lf 1252047977019793414) (lf 3187075) (lf 7674566195271317061658) (lf 1252047977019793414)) (node (lf 12416606375) (lf 1080962874132037660) (lf 12416606375) (lf 12416606375)) (node (lf 135804116066455) (lf 8855364999165921312826) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056437) (lf 1022407285433204758) (lf 2056437) (lf 2056437))) (node (node (lf 10625756950164750401552) (lf 1144008871808172037) (lf 96768163708966) (lf 10625756950164750401552)) (node (lf 103366442483872) (lf 7895990184446622285868) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332287299617) (lf 9298194953222417596492) (lf 53332287299617) (lf 53332287299617)) (node (lf 1040507) (lf 138003474677808) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598057) (lf 3260711) (lf 12617613324) (lf 598057)) (node (lf 11745452171) (lf 1135019265209892940) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 112161863598126) (lf 13893198019) (lf 13893198019)) (node (lf 132506789388457) (lf 139654889193596) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2214731791) (lf 3473755) (lf 84672327663636) (lf 2214731791)) (node (lf 132503030849709) (lf 1026943867054456837) (lf 132503030849709) (lf 132503030849709)) (node (lf 101553901350691461298454544) (lf 8486430114392524308532) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584210991) (lf 9372081032898448162936) (lf 7584210991) (lf 7584210991))) (node (node (lf 5973155865) (lf 94567060045829) (lf 127553684439066) (lf 5973155865)) (node (lf 1405189058262794264) (lf 1135019264605519900) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136904298930377) (lf 8855401027962940342330) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389599349) (lf 1022425977399590938) (lf 8389599349) (lf 8389599349))) (node (node (lf 8338730055520019054755) (lf 1035923580733145134) (lf 107763951239216) (lf 8338730055520019054755)) (node (lf 55530505183301) (lf 8855274919476792344620) (lf 55530505183301) (lf 55530505183301)) (node (lf 123709622460577) (lf 8265105228598277226574) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548161054703836) (lf 124809066807384) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 548875) (lf 3178761) (lf 124809335472216) (lf 548875)) (node (lf 1368103) (lf 1026919677798285317) (lf 120960239239248) (lf 1368103)) (node (lf 118210990497987) (lf 123156845821996) (lf 118210990497987) (lf 118210990497987)) (node (lf 9003056068993060733092) (lf 8855473096552094679118) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1812045835) (lf 3227961) (lf 82472901722126) (lf 1812045835)) (node (lf 130304007577765) (lf 14362386518) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 138550143057966) (lf 114912724033677) (lf 114912724033677)) (node (lf 811083) (lf 9371981935014948159574) (lf 811083) (lf 811083))) (node (node (lf 1204243) (lf 3228009) (lf 882786895388983316) (lf 1204243)) (node (lf 1532083) (lf 1135039055815114757) (lf 1532083) (lf 1532083)) (node (lf 6107619411) (lf 8855419039062914973748) (lf 6107619411) (lf 6107619411)) (node (lf 62129454063665) (lf 1022405085873045518) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10404369013426366930962) (lf 138547391594524) (lf 990900780410650656) (lf 10404369013426366930962)) (node (lf 11585104751532957843482) (lf 17046683676) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139103322218715) (lf 9150512914241415659596) (lf 139103322218715) (lf 139103322218715)) (node (lf 17114800375) (lf 1022408385884373028) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 7158066364012550996100) (lf 3195157) (lf 846758103201513484) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 12483338298) (lf 127556503011396) (lf 7046766631)) (node (lf 5973286983) (lf 9298140892434703007788) (lf 5973286983) (lf 5973286983)) (node (lf 1908841) (lf 139652339056726) (lf 1908841) (lf 1908841))) (node (node (lf 24740957921293) (lf 3162439) (lf 990888684574605326) (lf 24740957921293)) (node (lf 34637904994319) (lf 16107233392) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364581849158054887438) (lf 9298167915131978907694) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 2056363) (lf 9298239996915272777818) (lf 2056363) (lf 2056363))) (node (node (lf 29139004497941) (lf 3539313) (lf 96767089967126) (lf 29139004497941)) (node (lf 103916265447573) (lf 1080958476085461020) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713690646) (lf 112162668904506) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 974965) (lf 1022413882368851988) (lf 974965) (lf 974965))) (node (node (lf 10805764239) (lf 963864887183458348) (lf 11006361636) (lf 10805764239)) (node (lf 16980091061) (lf 1135032458745249820) (lf 16980091061) (lf 16980091061)) (node (lf 1843407) (lf 9298122895628379537484) (lf 1843407) (lf 1843407)) (node (lf 136905775456473) (lf 124807187578918) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1368199) (lf 3490077) (lf 990879888347234316) (lf 1368199)) (node (lf 15637881001) (lf 13691297868) (lf 15637881001) (lf 15637881001)) (node (lf 15638077641) (lf 8264952088618760306734) (lf 15638077641) (lf 15638077641)) (node (lf 108807751456828358694338600) (lf 136354743648356) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9961593089371192508422) (lf 3260753) (lf 990910674807488526) (lf 9961593089371192508422)) (node (lf 1071953480082833550) (lf 1080981567239487574) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1712209) (lf 7896125296833490157620) (lf 1712209) (lf 1712209)) (node (lf 16175177933) (lf 9298240002412830916708) (lf 16175177933) (lf 16175177933))) (node (node (lf 14429642899) (lf 3416479) (lf 990882088310046746) (lf 14429642899)) (node (lf 16577257623) (lf 918836583665713180) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769431) (lf 117660227125306) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056439) (lf 1022431474689376278) (lf 2056439) (lf 2056439))) (node (node (lf 10625756950164750401552) (lf 837765192095219717) (lf 11140579366) (lf 10625756950164750401552)) (node (lf 12349472928) (lf 6862999537914772619308) (lf 12349472928) (lf 12349472928)) (node (lf 193520556703776) (lf 9372062994310682837068) (lf 193520556703776) (lf 193520556703776)) (node (lf 2089211) (lf 124807187726392) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1253511) (lf 3440941) (lf 990899679556829196) (lf 1253511)) (node (lf 1417261) (lf 13825531982) (lf 1417261) (lf 1417261)) (node (lf 14698504331) (lf 9298077843139431333934) (lf 14698504331) (lf 14698504331)) (node (lf 136905372803241) (lf 8855419057754612645974) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288473613) (lf 3375457) (lf 7969714097152671875092) (lf 3288473613)) (node (lf 11879686313) (lf 1080987064931844192) (lf 11879686313) (lf 11879686313)) (node (lf 114912858316945) (lf 117659824472116) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523735119) (lf 1022401787203895308) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877015) (lf 98964972404764) (lf 91270202834976) (lf 14563877015)) (node (lf 12416622745) (lf 981897974504865820) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867454570648) (lf 8855419042361449857082) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389566517) (lf 1044959918455324698) (lf 8389566517) (lf 8389566517))) (node (node (lf 29140078370853) (lf 1116988374025961518) (lf 118759067680816) (lf 29140078370853)) (node (lf 112713432342723) (lf 7896125292435443646508) (lf 112713432342723) (lf 112713432342723)) (node (lf 811075) (lf 9150548944137946316878) (lf 811075) (lf 811075)) (node (lf 9335178535360133824700) (lf 2056380) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1859804) (lf 1138821)) (node (lf 10847144907794660253702) (lf 1080962874132037637) (lf 1802428) (lf 10847144907794660253702)) (node (lf 118211393151171) (lf 138550008840236) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798918) (lf 9298239990318203011150) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403029131) (lf 3391803) (lf 7674566188674247294990) (lf 10403029131)) (node (lf 103915460010125) (lf 14630821978) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 8412679163596036030510) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958125) (lf 9372062999808240975958) (lf 1958125) (lf 1958125))) (node (node (lf 3422773267) (lf 3391851) (lf 990900779605344276) (lf 3422773267)) (node (lf 12550824083) (lf 1144046255204073479) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 8412724202890844700724) (lf 14698602707) (lf 14698602707)) (node (lf 13577312604388730732592) (lf 1022425976594284558) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14698111115) (lf 783720902088310828) (lf 114359947362336) (lf 14698111115)) (node (lf 103916399583387) (lf 1135024762163740700) (lf 103916399583387) (lf 103916399583387)) (node (lf 123160135155916) (lf 123158993305676) (lf 123160135155916) (lf 123160135155916)) (node (lf 17114783975) (lf 1022424878559035428) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 303109) (lf 3211543) (lf 990873291277369356) (lf 303109)) (node (lf 3825606697) (lf 1026922976333217797) (lf 14765572166) (lf 3825606697)) (node (lf 7047028805) (lf 8855473077860397006892) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642343) (lf 131956025983066) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 81000833945388945089052676) (lf 3293511) (lf 101164599672846) (lf 81000833945388945089052676)) (node (lf 91277957880799342247591950) (lf 16912449541) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027448523) (lf 9372062977818008420398) (lf 14027448523) (lf 14027448523)) (node (lf 7584194661) (lf 9372081016405773746266) (lf 7584194661) (lf 7584194661))) (node (node (lf 810731505810817156) (lf 3473779) (lf 7305793441184017317910) (lf 810731505810817156)) (node (lf 103915996881045) (lf 11677319196) (lf 103915996881045) (lf 103915996881045)) (node (lf 16577667287) (lf 8855355991966666555450) (lf 16577667287) (lf 16577667287)) (node (lf 974947) (lf 1022431474555158548) (lf 974947) (lf 974947))) (node (node (lf 1269911) (lf 1026915279751708677) (lf 114360215797796) (lf 1269911)) (node (lf 69823216705583) (lf 1135033558256893980) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114554575) (lf 9150566957436944203852) (lf 17114554575) (lf 17114554575)) (node (lf 136904835801273) (lf 1022435873809694758) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 335879) (lf 3244321) (lf 990882087370522636) (lf 335879)) (node (lf 3959808043) (lf 1026932871938015237) (lf 3959808043) (lf 3959808043)) (node (lf 6107537483) (lf 9371756733043346669614) (lf 6107537483) (lf 6107537483)) (node (lf 128108608659657) (lf 136354877866086) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 96216999387275) (lf 3473751) (lf 5903633724897170210836) (lf 96216999387275)) (node (lf 62125695688749) (lf 1144031961552699397) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434569) (lf 8855355988668131672116) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906676909) (lf 9372081021903331885156) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214797335) (lf 3539325) (lf 990893083426488346) (lf 2214797335)) (node (lf 1107986675349635222) (lf 1144016568389681180) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769369) (lf 126456320278586) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056419) (lf 1044959918186889238) (lf 2056419) (lf 2056419))) (node (node (lf 1335331) (lf 927837185984806919) (lf 8560118009296671146032) (lf 1335331)) (node (lf 13356277955) (lf 8264952087519248678956) (lf 13356277955) (lf 13356277955)) (node (lf 15101305041) (lf 123159127523406) (lf 15101305041) (lf 15101305041)) (node (lf 1711436586065756268) (lf 138003474743352) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1253509) (lf 3440943) (lf 114358605185036) (lf 1253509)) (node (lf 11068262641749675245580) (lf 1035941172919189582) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388872717) (lf 8265069182209072152622) (lf 44535388872717) (lf 44535388872717)) (node (lf 9150634525732254580904) (lf 8412724221582542372950) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5436219409) (lf 3490145) (lf 7231862348601457147924) (lf 5436219409)) (node (lf 132503030833297) (lf 1035953267547095140) (lf 132503030833297) (lf 132503030833297)) (node (lf 132505178579145) (lf 126455917625396) (lf 132505178579145) (lf 132505178579145)) (node (lf 17114734831) (lf 1022418279878557708) (lf 17114734831) (lf 17114734831))) (node (node (lf 12416458905) (lf 1089564) (lf 7969822190140798730272) (lf 12416458905)) (node (lf 2039993) (lf 1080977167783411740) (lf 2039993) (lf 2039993)) (node (lf 1794139) (lf 8855446063959214129210) (lf 1794139) (lf 1794139)) (node (lf 16712114357) (lf 1022408385615937568) (lf 16712114357) (lf 16712114357))) (node (node (lf 88255274378863047984037892) (lf 837768495663366196) (lf 12348538936) (lf 88255274378863047984037892)) (node (lf 8412634141899923931268) (lf 8855355984270085161004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859747) (lf 8855419053356566134862) (lf 1859747) (lf 1859747)) (node (lf 14093884496544902529086) (lf 1022431477910601798) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 5903597691702104670220) (lf 1138823)) (node (lf 127005338427555) (lf 1135006070465789957) (lf 7674737355146901635140) (lf 127005338427555)) (node (lf 7896134315035445444742) (lf 8486466138791496826924) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407277777095) (lf 9372081009808703979598) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476787339) (lf 3522875) (lf 7674584203072756809742) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 15033491552) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 9298122879135705120814) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 8486529214475047567450) (lf 1941675) (lf 1941675))) (node (node (lf 14161191059) (lf 3539307) (lf 118757188632596) (lf 14161191059)) (node (lf 11363446580124630417428) (lf 837764092583575580) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14698569875) (lf 8855473082258443518004) (lf 14698569875) (lf 14698569875)) (node (lf 132507057660081) (lf 124809334865934) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 18143888236557) (lf 837764097616855084) (lf 7674593222366639472676) (lf 18143888236557)) (node (lf 9224218816401005428890) (lf 1117012562409111580) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138553499295948) (lf 136353133035596) (lf 138553499295948) (lf 138553499295948)) (node (lf 2023655) (lf 936838890701586468) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1351813) (lf 3326231) (lf 82472767504396) (lf 1351813)) (node (lf 11879653543) (lf 1080966174076698682) (lf 14765654096) (lf 11879653543)) (node (lf 13490512069) (lf 9298276000423524368428) (lf 13490512069) (lf 13490512069)) (node (lf 66528037642341) (lf 125359358771296) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552868493) (lf 3440973) (lf 120955809021966) (lf 112711552868493)) (node (lf 131403519221927) (lf 17046683653) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858267791) (lf 102266661453876) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501029) (lf 8855473106447699329120) (lf 8389501029) (lf 8389501029))) (node (node (lf 98966248267908) (lf 3408249) (lf 118757322850326) (lf 98966248267908)) (node (lf 9002857885867424759956) (lf 927840484519739420) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134423) (lf 113262180548666) (lf 14430134423) (lf 14430134423)) (node (lf 811059) (lf 15234924564) (lf 811059) (lf 811059))) (node (node (lf 1318945) (lf 1080958477495304236) (lf 127554355527716) (lf 1318945)) (node (lf 12685090993) (lf 1135043453861691420) (lf 12685090993) (lf 12685090993)) (node (lf 2089175) (lf 8855446073854818779212) (lf 2089175) (lf 2089175)) (node (lf 9187586568371679461560) (lf 1022418282294476848) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 335889) (lf 3309861) (lf 96766418878476) (lf 335889)) (node (lf 12550774955) (lf 1080976069681348684) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 8855274920576303972398) (lf 13893214411) (lf 13893214411)) (node (lf 136904835915977) (lf 138554572243056) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13892968591) (lf 3277145) (lf 82473304375316) (lf 13892968591)) (node (lf 11215841098488869093392) (lf 1080983766262743130) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62127843418129) (lf 113261777895476) (lf 62127843418129) (lf 62127843418129)) (node (lf 1957999) (lf 9372063008604333998182) (lf 1957999) (lf 1957999))) (node (node (lf 3825410069) (lf 3441023) (lf 10335272986) (lf 3825410069)) (node (lf 66524279119913) (lf 1008918473160097820) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900407449987383320) (lf 139650460008506) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1859763) (lf 1022407285701640218) (lf 1859763) (lf 1859763))) (node (node (lf 11208532131) (lf 981880385338818606) (lf 972874282441359408) (lf 11208532131)) (node (lf 14161600707) (lf 9371756731943835041836) (lf 14161600707) (lf 14161600707)) (node (lf 15101206689) (lf 136353267253326) (lf 15101206689) (lf 15101206689)) (node (lf 1711436586065756268) (lf 124807724630084) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1384593) (lf 3309873) (lf 127552744914956) (lf 1384593)) (node (lf 11068532859376786243596) (lf 1080977167783411719) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827885064449117683724) (lf 9298086850338686091310) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893027) (lf 9371954913417183887446) (lf 893027) (lf 893027))) (node (node (lf 14026940559) (lf 3424613) (lf 96766955749396) (lf 14026940559)) (node (lf 1466419) (lf 1080989263955099748) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 139650057355316) (lf 132506252353681) (lf 132506252353681)) (node (lf 16040911055) (lf 1022435872064864268) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 125351036682245) (lf 12617777184) (lf 1269787)) (node (lf 12416622745) (lf 14362001436) (lf 12416622745) (lf 12416622745)) (node (lf 12765696388194831515674) (lf 9298276008120105762874) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1135043461982748852) (lf 1022425977802244128) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 125905692598437) (lf 12080021509) (lf 118759604551736) (lf 125905692598437)) (node (lf 1630279) (lf 113261241024556) (lf 1630279) (lf 1630279)) (node (lf 107598678076773038304280612) (lf 8412724217184495861838) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 140204511772910) (lf 15235334214) (lf 140204511772910) (lf 140204511772910)))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 13959454800) (lf 548871)) (node (lf 8412526037914533249156) (lf 981883683739484212) (lf 1540158) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 9371873825534146887724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041039229124) (lf 8855464089352839921742) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7379454317793767374980) (lf 3522869) (lf 81373390077966) (lf 7379454317793767374980)) (node (lf 103915460059277) (lf 1144027563506122757) (lf 103915460059277) (lf 103915460059277)) (node (lf 121509793849541) (lf 125356003328046) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007727) (lf 8855473100950141190230) (lf 1007727) (lf 1007727))) (node (node (lf 14027071633) (lf 3408231) (lf 120958896734228) (lf 14027071633)) (node (lf 12550840499) (lf 1080990363332509798) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906933904) (lf 9150548929844295155764) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9372026984762097385646) (lf 15234859020) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 50031738724379) (lf 136347495137285) (lf 990899680899006496) (lf 50031738724379)) (node (lf 34638576115739) (lf 16107044892) (lf 34638576115739) (lf 34638576115739)) (node (lf 14698504347) (lf 8265069198701746569292) (lf 14698504347) (lf 14698504347)) (node (lf 8523800679) (lf 10738229280) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335443) (lf 3260687) (lf 78074720927756) (lf 1335443)) (node (lf 2751782949) (lf 918836583665713157) (lf 8560262135479863541828) (lf 2751782949)) (node (lf 1646665) (lf 8265123224305089069100) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394310) (lf 131955757547606) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1155085) (lf 3195205) (lf 8560036925811680657422) (lf 1155085)) (node (lf 26941189349391) (lf 15435874311) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 9298140893534214635566) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 9150621008329054142554) (lf 1859787) (lf 1859787))) (node (node (lf 14161240211) (lf 3457393) (lf 990879889018322966) (lf 14161240211)) (node (lf 103915996995749) (lf 981879282806915100) (lf 103915996995749) (lf 103915996995749)) (node (lf 12618104419557713788998) (lf 9372062981116543303732) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1085498367919390896) (lf 1022405086275698708) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805797015) (lf 11543814188) (lf 8560118002699601379364) (lf 10805797015)) (node (lf 139100906021045) (lf 1035953265466703900) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101255887) (lf 8412679180088710447180) (lf 15101255887) (lf 15101255887)) (node (lf 13872496543863466164280) (lf 15235055652) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 581639) (lf 3391773) (lf 6493974566855176880140) (lf 581639)) (node (lf 15637749925) (lf 1144016568389681157) (lf 15637749925) (lf 15637749925)) (node (lf 14564270277) (lf 98967723868206) (lf 14564270277) (lf 14564270277)) (node (lf 66528037642313) (lf 139653010145376) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918828891648401540) (lf 3440975) (lf 108861181181966) (lf 918828891648401540)) (node (lf 1071953480082866342) (lf 1008923973335646294) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 13893165199) (lf 9297996781644673400884) (lf 13893165199) (lf 13893165199)) (node (lf 7315497005) (lf 9150621013826612281444) (lf 7315497005) (lf 7315497005))) (node (node (lf 1252047976952643590) (lf 3219847) (lf 990879889286758426) (lf 1252047976952643590)) (node (lf 12416508055) (lf 1116991671687872540) (lf 12416508055) (lf 12416508055)) (node (lf 9076770979996205891734) (lf 9150512904345811009594) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007267) (lf 1022408384944848918) (lf 2007267) (lf 2007267))) (node (node (lf 1297089471455658008) (lf 1144008872278605868) (lf 8560118003799113007142) (lf 1297089471455658008)) (node (lf 12617973936) (lf 8264925065921484406828) (lf 12617973936) (lf 12617973936)) (node (lf 193520556769360) (lf 9298239989218691383372) (lf 193520556769360) (lf 193520556769360)) (node (lf 1007707) (lf 1044959919931719728) (lf 1007707) (lf 1007707)))) (node (node (node (lf 79791760605869320014184452) (lf 3309863) (lf 936825693676224524) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 13825064965) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 7896125293534955274286) (lf 14698537163) (lf 14698537163)) (node (lf 136904835899593) (lf 8265123247394833252438) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288473615) (lf 3490139) (lf 6789122476433113088020) (lf 3288473615)) (node (lf 11879702697) (lf 1026943869403299936) (lf 11879702697) (lf 11879702697)) (node (lf 101553901350691461164236816) (lf 8855364995867386429492) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523735143) (lf 1022395190134030348) (lf 8523735143) (lf 8523735143))) (node (node (lf 10268893333) (lf 1089543) (lf 846766900636844064) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 1144026463994478620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930329) (lf 9150548933142830039098) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121131109) (lf 1022431474957811738) (lf 8121131109) (lf 8121131109))) (node (node (lf 1351717) (lf 1035923580867362862) (lf 108863462883376) (lf 1351717)) (node (lf 11953832472922519257092) (lf 9150422824656682041388) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1013430876934635680) (lf 8412679181188222074958) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1139548161054703804) (lf 15235514556) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 286739) (lf 3211529) (lf 1044959922616074328) (lf 286739)) (node (lf 10846892702916925472774) (lf 1026919680013271092) (lf 13960183888) (lf 10846892702916925472774)) (node (lf 118211393167559) (lf 125355869110316) (lf 118211393167559) (lf 118211393167559)) (node (lf 9003074083391570215076) (lf 9150621001731984375886) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1812062219) (lf 3277113) (lf 990876589946519566) (lf 1812062219)) (node (lf 103915728511117) (lf 14362001415) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960662733) (lf 139649654702126) (lf 130306960662733) (lf 130306960662733)) (node (lf 811051) (lf 9298239994716249522262) (lf 811051) (lf 811051))) (node (node (lf 1543675923) (lf 3309929) (lf 120956211675156) (lf 1543675923)) (node (lf 1466531) (lf 1135039056419192944) (lf 1466531) (lf 1466531)) (node (lf 5839151171) (lf 9150566944242804670516) (lf 5839151171) (lf 5839151171)) (node (lf 13577312605488510992464) (lf 1022407284896333838) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10404369013426366930954) (lf 138546786828295) (lf 108862389141536) (lf 10404369013426366930954)) (node (lf 11585104749883086422042) (lf 1035945568885194780) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 139103053766861) (lf 9371873843126332932172) (lf 139103053766861) (lf 139103053766861)) (node (lf 16712130791) (lf 1022413883442593828) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1089541) (lf 3277077) (lf 666609714825691148) (lf 1089541)) (node (lf 3288670245) (lf 12483354682) (lf 8560226107782356140102) (lf 3288670245)) (node (lf 7047028807) (lf 9371927868729675431980) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243941) (lf 123159932829786) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 42333143965709) (lf 3211591) (lf 8560081961807954444302) (lf 42333143965709)) (node (lf 34637770743823) (lf 16643981317) (lf 34637770743823) (lf 34637770743823)) (node (lf 12322920481182758551566) (lf 9298239972726016966702) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1663147) (lf 9372026973210245202010) (lf 1663147) (lf 1663147))) (node (node (lf 83417800140907063963435012) (lf 3359091) (lf 990893083158052886) (lf 83417800140907063963435012)) (node (lf 134702859493557) (lf 1116987273641295900) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104419007622332438) (lf 7896125300132025040954) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958563) (lf 1022418280415428628) (lf 958563) (lf 958563))) (node (node (lf 1319063) (lf 981879282806915077) (lf 107763145932836) (lf 1319063)) (node (lf 16980091053) (lf 1144039658134208540) (lf 16980091053) (lf 16980091053)) (node (lf 2089185) (lf 9371909871923351961676) (lf 2089185) (lf 2089185)) (node (lf 136905775325369) (lf 1022424878693253158) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1630343) (lf 3522845) (lf 87970325725196) (lf 1630343)) (node (lf 1400875) (lf 13690830855) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 8855247898978539700270) (lf 15638143177) (lf 15638143177)) (node (lf 108807751488355205353373736) (lf 138553766936676) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 81605370723237347941498886) (lf 3342673) (lf 118756785979406) (lf 81605370723237347941498886)) (node (lf 1071952929991475342) (lf 1080981567373705302) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750412365) (lf 8043699249423435006004) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177901) (lf 9372026978707803340900) (lf 16175177901) (lf 16175177901))) (node (node (lf 1761431) (lf 3441021) (lf 90170288537626) (lf 1761431)) (node (lf 101167016493206) (lf 12482723868) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332287348761) (lf 119859250413626) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023651) (lf 1022435872735952918) (lf 2023651) (lf 2023651))) (node (node (lf 1319065) (lf 837765197128482862) (lf 118758396592166) (lf 1319065)) (node (lf 103366442483872) (lf 98967589650476) (lf 103366442483872) (lf 103366442483872)) (node (lf 1585320401054597152) (lf 9372081008709192351820) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2056411) (lf 1022425979412856888) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1384583) (lf 3457325) (lf 107761535320076) (lf 1384583)) (node (lf 26941055131685) (lf 963883579015348302) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 113261375242286) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9150666052579048063176) (lf 9150566962934502342742) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5435957261) (lf 3408225) (lf 990879888884105236) (lf 5435957261)) (node (lf 132503030833321) (lf 1135030259721961477) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595529) (lf 119858847760436) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735087) (lf 1022405085738827788) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805780629) (lf 98965106622492) (lf 7674638256163890004000) (lf 10805780629)) (node (lf 16711622837) (lf 1008919572671741980) (lf 16711622837) (lf 16711622837)) (node (lf 1117012018962432152) (lf 9150566947541339553850) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 7852564533) (lf 15234973722) (lf 7852564533) (lf 7852564533))) (node (node (lf 55528894308389) (lf 1135002772535476270) (lf 14765391920) (lf 55528894308389)) (node (lf 125907840311491) (lf 8043699245025388494892) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876195) (lf 9298122896727891165262) (lf 1876195) (lf 1876195)) (node (lf 2089087) (lf 114355853721662) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 2056412) (lf 1204357)) (node (lf 11745435815) (lf 1080962875541815348) (lf 15570796648) (lf 11745435815)) (node (lf 127007486173379) (lf 139649520484396) (lf 127007486173379) (lf 127007486173379)) (node (lf 108203214782563847118798886) (lf 9372026966613175435342) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476770955) (lf 3440955) (lf 7969714093854136991758) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 14630838362) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793800333) (lf 8486466139891008454702) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 9372081014206750490710) (lf 1941731) (lf 1941731))) (node (node (lf 10134659219) (lf 3441003) (lf 108861583835156) (lf 10134659219)) (node (lf 1482805) (lf 1144046255808168048) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 8855446060660679245876) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074417) (lf 936826794463068174) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14698373275) (lf 810742494416699397) (lf 118757993938976) (lf 14698373275)) (node (lf 1126003273486450858) (lf 1144031961552699420) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 138553499295962) (lf 125358016593996) (lf 138553499295962) (lf 138553499295962)) (node (lf 17114783959) (lf 1022425978070679588) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 565253) (lf 3227927) (lf 81373255860236) (lf 565253)) (node (lf 7046832169) (lf 1026922978548154426) (lf 127556637229126) (lf 7046832169)) (node (lf 5973352521) (lf 9150620983040286703660) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243913) (lf 136354072559706) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81000834017446539126980612) (lf 3342663) (lf 936852086116188174) (lf 81000834017446539126980612)) (node (lf 97318524510375) (lf 16912523388) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912858300559) (lf 9372080992216517935150) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389533805) (lf 8486529217773582450784) (lf 8389533805) (lf 8389533805))) (node (node (lf 83572884127876) (lf 3539315) (lf 990900779739562006) (lf 83572884127876)) (node (lf 134702859460773) (lf 1008901980485435420) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564384919) (lf 9150503897146556252218) (lf 14564384919) (lf 14564384919)) (node (lf 974931) (lf 1022435872601735188) (lf 974931) (lf 974931))) (node (node (lf 1269903) (lf 1026915281966759980) (lf 118758262374436) (lf 1269903)) (node (lf 174826577149998) (lf 1117024657037197340) (lf 174826577149998) (lf 174826577149998)) (node (lf 1794255) (lf 9298140910026889052236) (lf 1794255) (lf 1794255)) (node (lf 1121531563521933528) (lf 124809335062566) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 139269) (lf 3277089) (lf 90169349013516) (lf 139269)) (node (lf 3959775243) (lf 1026932874152804428) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 7600896323561772761134) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803303) (lf 138553901154406) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11745239183) (lf 3490135) (lf 6789077440436839301140) (lf 11745239183)) (node (lf 62125695688721) (lf 1144031961552699399) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192783) (lf 9150503893848021368884) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484301) (lf 9298240003512342544486) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825410071) (lf 3359103) (lf 101165404979226) (lf 3825410071)) (node (lf 135252279607446) (lf 927853678659469340) (lf 135252279607446) (lf 135252279607446)) (node (lf 12691792317210438467608) (lf 131953878499386) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2056403) (lf 15234940950) (lf 2056403) (lf 2056403))) (node (node (lf 2617548835) (lf 11678031918) (lf 101166881374256) (lf 2617548835)) (node (lf 13624713411) (lf 8855247897879028072492) (lf 13624713411) (lf 13624713411)) (node (lf 15101304993) (lf 125358150811726) (lf 15101304993) (lf 15101304993)) (node (lf 1711436586065756268) (lf 1044959920468590648) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1384581) (lf 3457327) (lf 990910674673270796) (lf 1384581)) (node (lf 11068532859376786292772) (lf 1035941170838618119) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 59928551661581) (lf 8486430111093989425198) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579047833768) (lf 8486511197877514797142) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9731956877) (lf 3514795) (lf 990882087907393556) (lf 9731956877)) (node (lf 16174686377) (lf 1035953267681312868) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353741) (lf 131953475846196) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194319) (lf 124807187365900) (lf 16175194319) (lf 16175194319))) (node (node (lf 14563942553) (lf 229383) (lf 990893083829141536) (lf 14563942553)) (node (lf 16711622825) (lf 1117005965339246620) (lf 16711622825) (lf 16711622825)) (node (lf 1558312547387064394) (lf 9298167921729048674362) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 16980549861) (lf 1022413883174158368) (lf 16980549861) (lf 16980549861))) (node (node (lf 88255274414894044227608580) (lf 918833285130780677) (lf 990900782021263416) (lf 88255274414894044227608580)) (node (lf 1026930679425286276) (lf 9150503889449974857772) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 9150566958536455831630) (lf 1876069) (lf 1876069)) (node (lf 1720444884832141374) (lf 1022435875957178438) (lf 1720444884832141374) (lf 1720444884832141374))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 6493893502061884063756) (lf 1204359)) (node (lf 15503515811) (lf 1135006071070359604) (lf 8560181070686570725444) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 8855401020266358947884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777063) (lf 119861129461846) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624270987) (lf 3244351) (lf 8560027918612425900046) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 15301640197) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 9371909855430677545006) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 8855464095949909688410) (lf 1958115) (lf 1958115))) (node (node (lf 10403111059) (lf 3285391) (lf 14765162516) (lf 10403111059)) (node (lf 11363716797751741530148) (lf 918828887084204060) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 981902380672499858) (lf 9150620987438333214772) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132506789224625) (lf 1044959917650018318) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15944730714125) (lf 918828887084204037) (lf 6789194542823244169252) (lf 15944730714125)) (node (lf 1126002723126591642) (lf 1144034160575987740) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101288663) (lf 138552156323916) (lf 15101288663) (lf 15101288663)) (node (lf 2023639) (lf 1022435873675477028) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1613957) (lf 3195163) (lf 846761401736445964) (lf 1613957)) (node (lf 12416524455) (lf 1080966172666970119) (lf 127557308317776) (lf 12416524455)) (node (lf 14027399367) (lf 9372062976718496792620) (lf 14027399367) (lf 14027399367)) (node (lf 62129454227529) (lf 126458870415456) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 774698310208405636) (lf 3457357) (lf 1044913185855356942) (lf 774698310208405636)) (node (lf 131403519221903) (lf 17046741118) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040730831) (lf 7896044232040197341236) (lf 16040730831) (lf 16040730831)) (node (lf 7315693645) (lf 9298194964217533874272) (lf 7315693645) (lf 7315693645))) (node (node (lf 1237015) (lf 3424633) (lf 14765178902) (lf 1237015)) (node (lf 9002839869819446395028) (lf 12080021532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 7896134307331279798330) (lf 118211661586583) (lf 118211661586583)) (node (lf 679987) (lf 16845537300) (lf 679987) (lf 679987))) (node (node (lf 53328528777241) (lf 1116987274514333740) (lf 6789194543922755797030) (lf 53328528777241)) (node (lf 12685090977) (lf 1144050653250650140) (lf 12685090977) (lf 12685090977)) (node (lf 2089167) (lf 9298167931624653324364) (lf 2089167) (lf 2089167)) (node (lf 1121531562716496056) (lf 1022431476434206768) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 598033) (lf 3162407) (lf 990893082486964236) (lf 598033)) (node (lf 11611234443) (lf 1117004865827602437) (lf 11611234443) (lf 11611234443)) (node (lf 13758980291) (lf 9150422825756193669166) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915945) (lf 139654083887216) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7600842263877932630150) (lf 3359067) (lf 846761402273316884) (lf 7600842263877932630150)) (node (lf 11216124826914795094032) (lf 1117012562409111557) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192721) (lf 7896134304032744914996) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211047) (lf 9372081023002843512934) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972893717) (lf 3473791) (lf 114359544709146) (lf 5972893717)) (node (lf 66524279119897) (lf 1035940071326973980) (lf 66524279119897) (lf 66524279119897)) (node (lf 136904298930391) (lf 8043744288718243676218) (lf 136904298930391) (lf 136904298930391)) (node (lf 1728691) (lf 1022413882771505178) (lf 1728691) (lf 1728691))) (node (node (lf 11476967587) (lf 1008901982968873006) (lf 120958090723376) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 7527109346167288709164) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709890961617) (lf 138552290541646) (lf 123709890961617) (lf 123709890961617)) (node (lf 139104664527037) (lf 124807858847814) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1646737) (lf 3309875) (lf 7674512145478718750734) (lf 1646737)) (node (lf 97318390292645) (lf 1080977169327194190) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124497688531386380) (lf 9371873826633658515502) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1007725) (lf 8855464093750886432854) (lf 1007725) (lf 1007725))) (node (node (lf 10805715085) (lf 3457381) (lf 7969822183543728963604) (lf 10805715085)) (node (lf 3959857203) (lf 1117018060839911524) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906966728) (lf 8043744285419708792884) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040911023) (lf 120955675107340) (lf 16040911023) (lf 16040911023))) (node (node (lf 32437539397651) (lf 125353251864604) (lf 120957016981536) (lf 32437539397651)) (node (lf 16711622837) (lf 14630469660) (lf 16711622837) (lf 16711622837)) (node (lf 14832853203) (lf 9372062984415078187066) (lf 14832853203) (lf 14832853203)) (node (lf 2023543) (lf 1022431475360464928) (lf 2023543) (lf 2023543))) (node (node (lf 125906229469349) (lf 12080685108) (lf 1044956072177893432) (lf 125906229469349)) (node (lf 56630687899719) (lf 7896134299634698403884) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598382910851810972958756) (lf 8486511193479468286030) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3162371) (lf 1022435876628267088) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155659) (lf 3514795) (lf 15235416144) (lf 155659)) (node (lf 8412526040113556504708) (lf 1008905279020367877) (lf 13154877508) (lf 8412526040113556504708)) (node (lf 98531217821732469624815622) (lf 117659287601196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041039229092) (lf 9150611994532729618510) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1138699) (lf 3178809) (lf 6051207674188580175886) (lf 1138699)) (node (lf 103915728511141) (lf 1144027563506122759) (lf 103915728511141) (lf 103915728511141)) (node (lf 121509793849485) (lf 131953073193006) (lf 121509793849485) (lf 121509793849485)) (node (lf 909387) (lf 9150621006130030886998) (lf 909387) (lf 909387))) (node (node (lf 14027202705) (lf 3424615) (lf 1044938477575929876) (lf 14027202705)) (node (lf 12148170915) (lf 1080990363466727526) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609772716176) (lf 9298122882434240004148) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974385) (lf 1022398488803180558) (lf 1974385) (lf 1974385))) (node (node (lf 50031738707979) (lf 136347495137287) (lf 107762877497376) (lf 50031738707979)) (node (lf 11585104751532957909034) (lf 16643981340) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224362949183415074970) (lf 8412643151291691417676) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8523800663) (lf 15235022880) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597587) (lf 3326223) (lf 5682263784414951669772) (lf 1597587)) (node (lf 3288670247) (lf 918836587491065914) (lf 118760409858116) (lf 3288670247)) (node (lf 4899528773) (lf 8855419034664868462636) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 136353804124246) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 24740957888523) (lf 3227973) (lf 91268994875406) (lf 24740957888523)) (node (lf 34637904994343) (lf 16107044869) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523106831) (lf 9371927869829187059758) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859755) (lf 9298194960918998990938) (lf 1859755) (lf 1859755))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 87970996813846) (lf 7748434236364146507923)) (node (lf 103915996995733) (lf 1008900880973791260) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419557713788950) (lf 9372080995515052818484) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1085498367650955440) (lf 1022407285298987028) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805797007) (lf 11543085063) (lf 12617809956) (lf 10805797007)) (node (lf 139100906021037) (lf 1080989262411497500) (lf 139100906021037) (lf 139100906021037)) (node (lf 17114603735) (lf 8855401037858544992332) (lf 17114603735) (lf 17114603735)) (node (lf 13872496543863466033208) (lf 1022413883576811558) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1171591) (lf 3440925) (lf 846764700271378444) (lf 1171591)) (node (lf 12416589993) (lf 1144016568860000314) (lf 12416589993) (lf 12416589993)) (node (lf 15638012101) (lf 7896017207143898185774) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642281) (lf 126459138850916) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3457359) (lf 990906276760911886) (lf 1171471)) (node (lf 8781442908838841073806) (lf 1035945568885194759) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532684431) (lf 9371783757939645825076) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177957) (lf 9298194966416557129828) (lf 16175177957) (lf 16175177957))) (node (node (lf 1253527) (lf 3375485) (lf 87971265249306) (lf 1253527)) (node (lf 16577405079) (lf 1135006070465789980) (lf 16577405079) (lf 16577405079)) (node (lf 1777753) (lf 9298086856935755857978) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 1022418280549646358) (lf 2007251) (lf 2007251))) (node (node (lf 1297089471455658000) (lf 810743599364210734) (lf 12617826342) (lf 1297089471455658000)) (node (lf 12617973920) (lf 9150368781461153497132) (lf 12617973920) (lf 12617973920)) (node (lf 1585320401054597152) (lf 9372026965513663807564) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1007675) (lf 15235153968) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1106053) (lf 3375405) (lf 120955674804236) (lf 1106053)) (node (lf 12550758539) (lf 13825515598) (lf 12550758539) (lf 12550758539)) (node (lf 13893197963) (lf 8043699246124900122670) (lf 13893197963) (lf 13893197963)) (node (lf 136904835899561) (lf 8412697199984778100822) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5435957263) (lf 3539291) (lf 846764700808249364) (lf 5435957263)) (node (lf 11879702673) (lf 1035951068658057312) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573325) (lf 9150512901047276126260) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449927759) (lf 1022398488668962828) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805780631) (lf 95666571690012) (lf 990882088712699936) (lf 10805780631)) (node (lf 1515701) (lf 13825064988) (lf 1515701) (lf 1515701)) (node (lf 1117015867454570696) (lf 9298122885732774887482) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121131061) (lf 1022435873004388378) (lf 8121131061) (lf 8121131061))) (node (node (lf 29140078338083) (lf 1080959577006932014) (lf 990906279042613296) (lf 29140078338083)) (node (lf 97926681079912863791333380) (lf 7600977387255553949740) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 827491) (lf 8486466157483194499150) (lf 827491) (lf 827491)) (node (lf 1139548161054572732) (lf 127558584074344) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 548899) (lf 3227913) (lf 15235481688) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1026919677798285319) (lf 120960776110168) (lf 88859811084653856798556166)) (node (lf 127007486189767) (lf 131952938975276) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 9298194954321929224270) (lf 1892455) (lf 1892455))) (node (node (lf 2885804043) (lf 3309881) (lf 84671925010446) (lf 2885804043)) (node (lf 130304812916909) (lf 14362402902) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510062301325) (lf 8043744282121173909550) (lf 121510062301325) (lf 121510062301325)) (node (lf 614443) (lf 9372026971011221946454) (lf 614443) (lf 614443))) (node (node (lf 1812111379) (lf 3342697) (lf 9932619796) (lf 1812111379)) (node (lf 1466515) (lf 1144046255204073477) (lf 1466515) (lf 1466515)) (node (lf 5839151123) (lf 9298140896832749518900) (lf 5839151123) (lf 5839151123)) (node (lf 13577312605488510992432) (lf 1022413881966198798) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12550627475) (lf 138547525812252) (lf 7969930276531855818784) (lf 12550627475)) (node (lf 94905178124557991190806554) (lf 1080981565829988380) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103322218701) (lf 117661435084876) (lf 139103322218701) (lf 139103322218701)) (node (lf 16712130775) (lf 1022418281489170468) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 106501) (lf 3293461) (lf 7231790286609372577804) (lf 106501)) (node (lf 3825541157) (lf 963872583899070522) (lf 114362497499206) (lf 3825541157)) (node (lf 5436416069) (lf 9298167914032467279916) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 125358956118106) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217805837) (lf 3227975) (lf 96766553096206) (lf 42334217805837)) (node (lf 34637770711055) (lf 16644087928) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920481182758518798) (lf 9372026949020989390894) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 9224444023323630321834) (lf 9298276025712291807322) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10182728842672787832836) (lf 3391859) (lf 101165136543766) (lf 10182728842672787832836)) (node (lf 101716973625493) (lf 1135001672419213340) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564384979) (lf 8043699252721969889338) (lf 14564384979) (lf 14564384979)) (node (lf 958547) (lf 124807187431444) (lf 958547) (lf 958547))) (node (node (lf 1319055) (lf 981879285692973100) (lf 990900780679086116) (lf 1319055)) (node (lf 139100905971885) (lf 1080990361923141660) (lf 139100905971885) (lf 139100905971885)) (node (lf 14698602703) (lf 8486484170782192386124) (lf 14698602703) (lf 14698602703)) (node (lf 136905641238745) (lf 1022425978204897318) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 139271) (lf 3178785) (lf 846766899294666764) (lf 139271)) (node (lf 3154485291) (lf 963882476215304197) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 9150395804158429397038) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 139653278580836) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 9961593105863934074886) (lf 3408215) (lf 14765113358) (lf 9961593105863934074886)) (node (lf 1450033) (lf 1117010363385823237) (lf 1450033) (lf 1450033)) (node (lf 62127843434573) (lf 8265060178308352278580) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484325) (lf 9298276031209849946212) (lf 16980484325) (lf 16980484325))) (node (node (lf 1253401) (lf 3473789) (lf 990888685379911706) (lf 1253401)) (node (lf 135252279705766) (lf 1026922976333217820) (lf 135252279705766) (lf 135252279705766)) (node (lf 66526426882073) (lf 123157785346106) (lf 66526426882073) (lf 66526426882073)) (node (lf 2023635) (lf 124809334931478) (lf 2023635) (lf 2023635))) (node (node (lf 1319057) (lf 918829990421299246) (lf 14765309990) (lf 1319057)) (node (lf 1597507) (lf 7896017206044386557996) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 117661569302606) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2056379) (lf 1022431476971077688) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1646727) (lf 3506477) (lf 108861046964236) (lf 1646727)) (node (lf 26941055131661) (lf 1026933971449659397) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 7896134300734210031662) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 9298140915524447191126) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3288604689) (lf 3440993) (lf 87970862596116) (lf 3288604689)) (node (lf 11879686289) (lf 1135030259721961479) (lf 11879686289) (lf 11879686289)) (node (lf 132506252353743) (lf 123157382692916) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 1022407284762116108) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416393365) (lf 102258473926661) (lf 990888685782564896) (lf 12416393365)) (node (lf 1515689) (lf 1026933971449659420) (lf 1515689) (lf 1515689)) (node (lf 9150593986187843141784) (lf 9298140900131284402234) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980582645) (lf 16845586458) (lf 16980582645) (lf 16980582645))) (node (node (lf 55528894341157) (lf 1144009971790233646) (lf 127555160834096) (lf 55528894341157)) (node (lf 125907840344261) (lf 8265060173910305767468) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892579) (lf 9371909873022863589454) (lf 1892579) (lf 1892579)) (node (lf 69826975227967) (lf 127558583386174) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 15571116136) (lf 1335429)) (node (lf 15503532199) (lf 1080962874132037639) (lf 1802302) (lf 15503532199)) (node (lf 127008023044291) (lf 8043744281021662281772) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214755541699262988326) (lf 9298276019115222040654) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 13624254603) (lf 3473723) (lf 990879888481452046) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 15033171973) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306960629901) (lf 8855401021365870575662) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056429) (lf 8855446081551400173658) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 3457387) (lf 990906277163565076) (lf 10403094675)) (node (lf 31339638464533) (lf 1135043454465704056) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 9298167918430513791028) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 1022431474152505358) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 981886983751221386) (lf 810742499852582956) (lf 14765260832) (lf 981886983751221386)) (node (lf 1126003273486450842) (lf 1035947767908483100) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266232520908) (lf 126457528238156) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2089207) (lf 936838889090973732) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1155205) (lf 3277079) (lf 5682272791614206427148) (lf 1155205)) (node (lf 7046897705) (lf 1035930177802911802) (lf 8560262142076933308496) (lf 7046897705)) (node (lf 7047094345) (lf 9298239971626505338924) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755017) (lf 138553095848026) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017453136398098436) (lf 3375437) (lf 1044938477173276686) (lf 81000834017453136398098436)) (node (lf 97318524510351) (lf 16912449543) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448519) (lf 7527109350565335220276) (lf 14027448519) (lf 14027448519)) (node (lf 7584194637) (lf 8855464099248444571744) (lf 7584194637) (lf 7584194637))) (node (node (lf 810731505810817156) (lf 3252619) (lf 990906277297782806) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 1116988373152940060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 9298077849736501100602) (lf 119311441649815) (lf 119311441649815)) (node (lf 974899) (lf 124809334915092) (lf 974899) (lf 974899))) (node (node (lf 1237135) (lf 1035922481221517356) (lf 1044956070835716132) (lf 1237135)) (node (lf 174830805049402) (lf 1135039055815114780) (lf 174830805049402) (lf 174830805049402)) (node (lf 2089179) (lf 9371927886321861476428) (lf 2089179) (lf 2089179)) (node (lf 1121531563521933496) (lf 1044959919260631078) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 204805) (lf 3178789) (lf 7674638245168773726220) (lf 204805)) (node (lf 11745468587) (lf 1035940073407561804) (lf 11745468587) (lf 11745468587)) (node (lf 5302214667) (lf 102266258800686) (lf 5302214667) (lf 5302214667)) (node (lf 132506789404873) (lf 139653412798566) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892722831) (lf 3178841) (lf 7969669061156398088212) (lf 13892722831)) (node (lf 62125695672361) (lf 1144031962157006934) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434513) (lf 9298077846437966217268) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980484269) (lf 9372026979807314968678) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972893719) (lf 3383707) (lf 12617728026) (lf 5972893719)) (node (lf 135251876954262) (lf 13690830876) (lf 135251876954262) (lf 135251876954262)) (node (lf 12691900403601495359512) (lf 136351925076026) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2056371) (lf 16845553686) (lf 2056371) (lf 2056371))) (node (node (lf 2885984291) (lf 963865983540641799) (lf 1044938479454978096) (lf 2885984291)) (node (lf 14161584323) (lf 9150395803058917769260) (lf 14161584323) (lf 14161584323)) (node (lf 15101272273) (lf 126457662455886) (lf 15101272273) (lf 15101272273)) (node (lf 208915598884980) (lf 15235219512) (lf 208915598884980) (lf 208915598884980)))) (node (node (node (lf 1646725) (lf 3178801) (lf 118756651761676) (lf 1646725)) (node (lf 11068532859376786292748) (lf 1080977167783411717) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12249124497688531386436) (lf 8855364992568851546158) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052578913616040) (lf 8855446079352376918102) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10805715087) (lf 3375461) (lf 90169885884436) (lf 10805715087)) (node (lf 16174686353) (lf 1080989263820882020) (lf 16174686353) (lf 16174686353)) (node (lf 132505178579089) (lf 136351522422836) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194287) (lf 1022425976460066828) (lf 16175194287) (lf 16175194287))) (node (node (lf 14564139161) (lf 1105948) (lf 101165807632416) (lf 14564139161)) (node (lf 16711622809) (lf 1135020364117164060) (lf 16711622809) (lf 16711622809)) (node (lf 1558312547387064346) (lf 9298239979323086733370) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 16980549813) (lf 1022418281220735008) (lf 16980549813) (lf 16980549813))) (node (node (lf 99517413499043) (lf 918833288956182580) (lf 990906279579484216) (lf 99517413499043)) (node (lf 1026932878448541828) (lf 9298077842039919706156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139018789) (lf 9298140911126400680014) (lf 57731139018789) (lf 57731139018789)) (node (lf 1720444884832075838) (lf 124809335324742) (lf 1720444884832075838) (lf 1720444884832075838))))) (node (node (node (node (lf 1204363) (lf 3162383) (lf 7674485122781442850828) (lf 1204363)) (node (lf 15503581351) (lf 1144013269854748677) (lf 7969930296323065118788) (lf 15503581351)) (node (lf 8486466154191170060422) (lf 9150548925446248644652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108608413863) (lf 123159664394326) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476885643) (lf 3309887) (lf 90169483231246) (lf 11476885643)) (node (lf 8707709976289488437388) (lf 15301910628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 8265123225404600696878) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 9150612001129799385178) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 3375473) (lf 127553281785876) (lf 12013723795)) (node (lf 11363716797751741530132) (lf 927836086473162780) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1761367) (lf 9298239976024551850036) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 15234875406) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 18143888187405) (lf 918828890909671468) (lf 8560081973902582349860) (lf 18143888187405)) (node (lf 12685107381) (lf 1026943867054456860) (lf 12685107381) (lf 12685107381)) (node (lf 15101288655) (lf 139651667968076) (lf 15101288655) (lf 15101288655)) (node (lf 2039929) (lf 124809335046180) (lf 2039929) (lf 2039929)))) (node (node (node (lf 122887) (lf 3244315) (lf 7674539165976971395084) (lf 122887)) (node (lf 15637749927) (lf 1116994971095728186) (lf 14765719640) (lf 15637749927)) (node (lf 14564270279) (lf 9372080991117006307372) (lf 14564270279) (lf 14564270279)) (node (lf 62129454227497) (lf 131956428636256) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 918813498284261508) (lf 3490125) (lf 9529966606) (lf 918813498284261508)) (node (lf 96218744414351) (lf 17046683655) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448463) (lf 8264979113515059462196) (lf 14027448463) (lf 14027448463)) (node (lf 7315693613) (lf 9298240000213807661152) (lf 7315693613) (lf 7315693613))) (node (node (lf 1252013892092182534) (lf 3449251) (lf 127553416003606) (lf 1252013892092182534)) (node (lf 9002857884217955877012) (lf 1008905279020367900) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16577650887) (lf 8043708259921224646714) (lf 16577650887) (lf 16577650887)) (node (lf 111830139851395718072385586) (lf 1022401787874983958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 53328528777233) (lf 1135001672419213317) (lf 990888686185218086) (lf 53328528777233)) (node (lf 12685025441) (lf 1144052852273938460) (lf 12685025441) (lf 12685025441)) (node (lf 1144037465285902542) (lf 9371954907919625748556) (lf 1144037465285902542) (lf 1144037465285902542)) (node (lf 1121530463204868280) (lf 1022435874480783408) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 335897) (lf 3211559) (lf 101164465455116) (lf 335897)) (node (lf 11745452195) (lf 1117004865827602439) (lf 11745452195) (lf 11745452195)) (node (lf 14698520779) (lf 9297996778346138517550) (lf 14698520779) (lf 14698520779)) (node (lf 136905372803301) (lf 138555109113976) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187857) (lf 3391835) (lf 7674539170375017906196) (lf 1187857)) (node (lf 11216124826914660876304) (lf 1117012562409111559) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553310987325458780586000) (lf 8043708256622689763380) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523751535) (lf 9298276037806919712880) (lf 8523751535) (lf 8523751535))) (node (node (lf 3825475609) (lf 3506559) (lf 118757591285786) (lf 3825475609)) (node (lf 1405154423310975000) (lf 1080976068271767580) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 136903762043081) (lf 8265105217603160948794) (lf 136903762043081) (lf 136903762043081)) (node (lf 9224480056518695862450) (lf 1022418280818081818) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013838499) (lf 1008901983103090734) (lf 11811668016) (lf 12013838499)) (node (lf 1613893) (lf 102266124582956) (lf 1613893) (lf 1613893)) (node (lf 123709890961569) (lf 139651802185806) (lf 123709890961569) (lf 123709890961569)) (node (lf 139104664395965) (lf 124808529936464) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1384601) (lf 3375413) (lf 7969660050658608447502) (lf 1384601)) (node (lf 103915728511147) (lf 1117005966212005966) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124496039062568972) (lf 117659421818926) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893003) (lf 9150611998930776129622) (lf 893003) (lf 893003))) (node (node (lf 11879456909) (lf 3506533) (lf 990893083023835156) (lf 11879456909)) (node (lf 3557187619) (lf 1135032458745249797) (lf 3557187619) (lf 3557187619)) (node (lf 8265082710607389065360) (lf 8265105214304626065460) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718415) (lf 124809334849548) (lf 17114718415) (lf 17114718415))) (node (node (lf 50029725442067) (lf 125353386082332) (lf 10737926176) (lf 50029725442067)) (node (lf 16711622825) (lf 15033171996) (lf 16711622825) (lf 16711622825)) (node (lf 14832853195) (lf 9372080998813587701818) (lf 14832853195) (lf 14832853195)) (node (lf 8523817079) (lf 1022435873407041568) (lf 8523817079) (lf 8523817079))) (node (node (lf 125906229502117) (lf 12080021511) (lf 14765457464) (lf 125906229502117)) (node (lf 56630151012419) (lf 8043708252224643252268) (lf 56630151012419) (lf 56630151012419)) (node (lf 107598678076771388835266596) (lf 8855446074954330406990) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195139) (lf 120960238510160) (lf 3195139) (lf 3195139)))))))
set_option maxRecDepth 524288 in
private def p37344 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cc448853bd82ee091c9ddc10701094abe3e38185255d4ee6451889a9213249c48453b7883218924aac95511221fce3e187f30e6e0e1a9dad29f128d4ece38782cf05894ec62858574a75f1f3c3f2874907291f9e1d187e6917322e49d6c94b11d94eae4a388c192ae230298bc5e9262d4ea63c286e50fe14e9e35287590b0d4e96130933ea6fb100430948f391e64df29d1c26126cd4e8636487e4a73f1b14057929aa73b0c2c989539b89d21322945c44701091f9e3e787e70fd21d24945539990aa4e5e4088064a4931f3c356826504ce4922445c9371115223e474888ea72b142c29353938c3e19ca404c80910cd4e4698587f0a71f1d441ca538d8dbe1fc29b7c6f70e49245e48b869088cb1b34232936e8fb31f043ec4805900a25229c5c4cf0e214e261859320a6171f144aa8959101220144a388df261619fc3ec538782f6494a997c7c508a61b0499753858f9e09841cc538384c21aba9c0d34b0d5d4ade3e288f3256e4df29b6d36d11a14ade46e87f110121cac95b537f92ae23729bec7c50af215dc34393428fef1f0c3fb537b8832491a9bcc6f50e3d4ace37587f6a4ff1f3c93f48f38f8225544ac8809100a251c46f92b2900f201c479525f8f9e497a97ac06525ea0d929bbc26703224cfa9b3c3a324d5494e3e792528ad71b0c9b387f08acf159c040856aa6eb1f3c1ce53738f3a05341ab537191ba202448f8710a6df1bd4357536d927e256a233c46708c600aa3e9c7c30fa64c7c9b5c7c30f0a1b943f946198bd218629b4c45b25a94d9e98f87d8a6cb08fc11c8606a6c717bc2f98220a4a349443f8536188fa4c0445b873926bf202448886908fb71f6c9aec691128e255c488535b917e23d44375359900e23929abc6c126ab1f0c9a887d326a7251c40488dd12aa49da9a8c4550dd61f0c395872f0fe2140c2ba534f9296237a9a6c25b24d54d2e230845d0055140e28188dea69305ec94a5347874249aa9a2d31d12b54d0e39a87f0a68317c42f9802aa67f1f3c185839ca67b1e1c3f848bd924e22f299dc58f0daa1fa299cc6b9099e1144057847ca66f1c3c99ac94912962482999d24b123d4cc64ab891ea5ab1b6496a532f92b2201446f89551012251c3e9872f0ae94cb63e187f2a65717b43ba86cf0c0d4ca68bf910f033e41a2993c0db264b0984164532383a20f2a990c79d029a0d4298fd2fd12a94c7649f8906a637094c158491392261a4298cc3ad25594c5e2008618a5f71fe497d82b0a62b1a444718927122d4c4e351869f07294c461788296a61f1f1412983b3030a4a4694887f8a61b0614949530b8f8a15d439787d6a6131a043478711054a12b2983c6b5260b1f043e947f18f861fc2980c57508fa4c0446e530392aa4c064ab88b6a5ff237497ec957128d21d64938874a5f721d4493895ca5f31e441b987baa5ef0d8c03292f5911a204648e8810a5e70c3c3af812106a14bc61e9841ca5df012c30e82bb04410d0601d823903b6081219bc3370e920d0205ec037051a02f2976c82b031b2514428418b831a001c0c552eb81d20702974c11b02321d7a973c30507294b961818350826700e4181830f0265491e3cd9246a5c714bc299875e8b0704942c1851ca31310ac21a9188a5c300e40b78084a5bf17bc31086aea5bb076c10152db809a0f6422d841a896712cc2eb84fea5b3012c12b82590441130e26183d908354b5e0f08268a48b491496b8421083e12dc1e98498a5af10ec21e8498a48b130c92252d58f9e096c35752d182ee113496852d38df6116c35752d1809608f404252cf822e04ca966c23306bd4b2e08b816f02654b263e68859017e4b1e12b86d9258b117c357453f8a7e14e43af52c3887a12dc28252c1809a110404252bfa3321c2c8c952bd85262162455c859017e1b6414b4859806e02f2001c94510b10006005800300020194201880b128622aa95dc7cb0f164ac295cc809256f251c3ed52b58f82224444c8809100e251c47292b38aee15e4397867f0fb54ac638087faa55f0e3439e857aa55b1f2436787750fc94aae1bf838101094aa61b983c6912b112c042467b8cf61a0439f8387126224fc44a52a7832a4a52952c11502714a8e43588bb24c61a3c23f52a180f215a294fc95711214a7693985c48a0720144ac44fd89fa01f4281529b899a114423e52998746495294bc0af20d14a563e7825b07420e62449c7c311262264402880712b223943f886870af1498e3629262a5271f0c1d986ed04a61fdc948d267071549762f3876d0d7e4972947c30b251b1f3c1d187e525171a6c1ca52898daa164a943c3ad07894a16182833ea507031c0dc52818bda181293fc39707321d2434d87eaa4fb20d449b8822a4f71e743af52798f9a117c2c352778f861bac22a87f10e6a15d293ac4450f6949ce92588eaa4e31f243f3526f87da00aa936c76b0d861f52935c7cf06160e52934c7c30fea1fdc39586790fa9499e4ac92659296224a931c0af04f1498617e8386a4bf0c2c1308394a4bb07bc2ff525b899a171292cc4470ce9495e3e188dd11be2024402894712b21f4c33c87f0a4ab1f3c0ca925386160e5a928c69112b2244e4a58912a49f1d8c36087d4a49b0f4c21d877107e9492e4ab8954a493161c28c851b0055491e2f786fd043e18a2922c3d9084519be2288401095119b633680830cdd) (ReplayFast.packedGroup 6 0x15ee3e2857a8bf7179c2fd45fd8bce17f22ffc5e70bfd505e2f89416a87f1f2ca1f54198f965062a09c5ef282528de3658a36a7b31f249ec53c3809a4f0a9e3c257278d4e863e493a0a5df08ec97740bd81fe02f29b2c5ed26c94bc602692f0a64f1c0c993533b8f924ceaa32c6eb26794b9e3e792e68987013426152dd84724b72965c03925954b3e01c92cea8c7024c95e42218096088220fc04d083d108e0268422883b013420e441b809a106a210c04d08411fee3e587fa840700ec10145878f9a161a061c037018502fe01b80be83c717cc0f143dd8be20f7209cc039027104d601c813481bb011c06e46298bde18a2952c0392549030601b80c0818b00dc0624137807204daa30c0390275181e2f686068c1717b430546278bde189a312c5ef0c49080601d8200841300ec104420580760812103c03b040d0fce01e83f287e300f41f843f7807a0fda1fac03d07e90fe601e83f8872b1f3c1ca43978f9e0e5a1ccc7cf07310e6e3e7839aa4db1f0493646098bda1822306c5ed0c191fae3e487ea8fd31f243f447e58f921f923f1c7c90fc54ede3e093b6a8171b1ca0554298d9a50a29d3c7cd274d4d8e0259362a49b00f492647fd8ffa0042a2fc0f30852138a04ec09d0d5d51768f791eb0f424752a2dc41f0be20f6c3af54598ebe049ca2954578a2a145c0155455a2f648342e19210a8a71a9c35280a3268151463728614a89f1d143a687b4858f011c02582c6a86f17bc10f9436a8971dc432f87b4a8831afc0f78274a87b0c2c9b953b78f8a1f0c75952758f1e1bd42f78655276d472e22884cd095942fe85f82a9239518163b892750c0950be8a8819b20b51efe880819922a91ef63de87410f7d45f6833910d033e45f2a0bc43f088a0f729ffc56327fd4eb60cc819f20814ae69f78025023a08841ab43758f2219ac1ba87b6960706a42f24a378dea13a439244f18dea13c439243778f220ddc0a3835089db1bd433484ed0e3d019ea03806693df226c451942e8ff31f0495c47d3a49623da033c06705d21f4ca1483730ff11f4e174826106161e441b9933f06a206941e54067a80e4f6455a8067007a502ca1f87d3138e28344f98a210d761da44eec2530fa927163c894168fab0ecca2547d3a7b22ad403387d50fa51fe61d883c48fab0dcc13583b128791f4ea1f80670f8200f4a0587d313c228d44da8b0305e20ecc37692fd24c22bcc44d8785114625843fc47d38d761dac3e08037007601d43e9899305e20a643c8837325fa1a8c96c83cb0e4a0d3c0dd84cb0e921ee42a385e313ba1f542e78949a75a25223e9d43f00ce00dc01d80750fa628dc1d989ef138928de01b803b00ea266c4f7c2f105321e441b992fd25b20f2c0d683548fa71aec3b5943f00ce00dc01d89ef28821bb41788299049a255417892fd0ed6019c3e98a36a89b0bc414f544b8dda25563e089549123056c97b480990122242a20c76b0f8200f4a058993133626d493086bb257127be01e940b13de2c0a033c06700ea005c03b801900e65102a24c5e711ee21fc2fd831d0c560d643db54478ed21aec98254458bde50daa21c2f104b60a62a20c79106e60c2ca0b835126c6088432a86f10e3e1ef431285370ad213bc20d543f8f165062436c92710d950f601c803b2877469c884831723e150e60ce8f588faf1f043eb526184a64982a1bc6550f1a504aa1ac27f0d5d50ce97e820b059e0ac2a18d0ef209a06748a352fd8caa45063788720a08f07bc8d0503d8a1615da4aac7d525fa2552463c927118d291e5239047033a4502523c199033e40f24f7c6bb0ed61f0452389ef04a60bf41c392b9a5722242a17c96126d550b61749414a8570c7447ec8fd124e220aa14c03700760b8c12b8298a84f23ec49f886aa80f1dcca03542585e25052a11c6a30e49501e01c803b0606501aa10c1ef1f21507e1128fb6a7f34fe4032439d856e0e7205bc06527f202daa0ec6f509de1c7aa0dc4e90e3d506637987faa82f0dcc1a7541586e60f2aa09c6f10c4d237646e895711d61712a08c6f705d21c82a07c3730f221edaa05c5ed2815241e483893f118950361b9830b069d502e3b8865f0c09502649388fca80f0dcc19e54058dca184a407c937101e0192271c4e31193232403253d380ca4f4c0f8540391f624fc4a6540182d2021246bc8d71063250c41853ff8aca02129fec90911c54f860b993e0925f252c497873ea7f7070c9f4d3e9106920ae4a2882aa7f34f9440653f790a6072a9fac15f25ed20660868140831b063440c53f38aca4fc627d8084a7df01240258356a7db1db4498c93f12621cfa9f5c84f103f250c40f48d9838623649f4c93710a54f9e1b987b8a7cb251440c53e382ea4f860818084a7bf01240258352a7bb041404253db83760f329ecc7430e960dcc3db86690f724f649ed855d27ad4f6e2b485d120294f663a1874b06e61ee42b293d7a02a4f563e68594a7a7000c406455b8ab62046032881111b52326407893711914f461798084a79f011c16653cd81f602129e5c177010923963c3850b0aee239447a889912be0e2c34487f8a61f1bb43c3930ea7930bdc17a8084a78f0b8c9e2c6f705914f0e28983db08354f06189831126954ac63e592b0a77f226c45188e6a71f1f2c3c986f90ff54cc634d86970d264e3c3fd48d1927e2342488c6910e1a)) (q (ReplayFast.packedGroup 6 0x55b698f87d885ff0bfc0f38320aad74c7c3eb5301a6020b22ab4c0fd0189559e4158832aacb03d406248c18dda4cb218fc881063d19be266939f0cde230445b556384624e5aab0c3a324a5557e3b187d6aa8f0c2caa39548aabb114c23f4557a72e155aaadc6ed195155663bf87f48aaf236c2ab55579c4a152c72c55558f225422aa9c7870fe9554610f8356a8ff0db4a3f554f92be2544934554d8e564c12aa5cd43099a34caaa4c7970ff5551e3519374aa8b07941ef860caa8701e409a55418dae54fe1d687e4928b1bb44a2553d87461a6c935553b8df61e6420c8624aa7307bc3b685faa8ff0c0ca3f553786ce0e7c1e354df8742537a998c7770fc94c4e1d1931326621f92a9ac797256154ce1b9876f0f7154c63c08930aa5f1ddc1d587e4aa5b0c34110552b8d021f62a94c30306da0ce2a93c2570535549612b82c8a7b70b3c9ed552384ae1abaa90c1ef0639540e3609502aa3f115437784b087230e443af551d88ce1abaa8dc76b28e153be0c294eeaa331de494055178d1615d26ddc6c11b755456048802aaa271b0c98255118a961e9a472c18511c9543e17083c8aa1b1dac982550b8f1654263b9837d0f71541e3b5925711e554160ff8606aa071b0c5f952af8dde4abaa80c267073153fe31586268927124c35754fd84c25342a7dc76b0fad53e63b18e58a9ef21f44a35399a7320702a7ac08329e701fc2b854f18a163892a77d2b507114c4e3a0874926261feaa76c07d07e553ae03c8506a9d320ac40554e783fe5396369860ca9c70bf41c654e18e061abaa6fc25b07295376128838ca9b710dc11b88c991921382a6cc77f0ec6533aa6bc8052609535612d94d0a9a7025442c54d1873e4b9aa67d2570aea19fc34394cda60a4c7c3f854cb91da23ac402924b260a19e43f854c9a49615d4a63c6870fe153161fd8524a98718aca60c3fb0c4952fe9ac8576a97b4c7c98254bb8dfa1892a5cc1df040152de1e9841aa96b51c426694b3a80a2542a3bc58f28ed52c62268624a95f08b4a4240d384c6034c164518da32646342539098a95b4d3c2ba54ab87ca228403254a98d9e1dd43f154a7926a1e8ca52c8f512711816332860487df1b441f79280a94724bc4ac54a184c20b32a4fc359067151e63679478a93b1dbc9d8844d0f71526e402893aa9331d9431787a4a92f0aa486654958a4a2344470549390f62032a48c22b101d523e0b78136a91b09841ca548ba8a215e2a44c1ef2489521e8cc91950f4245daa42c80d10f60b72a41c237045224b2a40c7ff104151fe3b9833aa8fb0504a3dc831100151e63ba9280a8ef1b543f149258f122574492895aa8eb0b9c1728084924b242446889250a4a51ce31585470f7951c63609304a8df1b542c687e2a8db4bfc3eb546b899a19baa34c3a32559519e3b1945f8d824fcca28d2ff260951369da838aa893231c47154438daa1f92a02c8070b894fce28593e188a615d23edc7c104a61f6a97bc23325ed4ec63b787b6a6fb0924338536188aa15d2984c2ef05d6021216fc80d10f60b7a980c0f701094bee2a587a2a593094c1c752b9849219d2462c8c511a21492957c24f122d49861e9841ea48b1db4a24503d8f8a4d824abc04528bd02de01780b692971bbc98449458f864bea4a1c7c5260124fe18792b88ad71f042b5493d89f24fca49bc453255d23963e388e4915700dc964467d806e22aa33dc67d0cf518162f68604926b1e249be4933809a4912337c6e70cdd24b62f49450873b1f3c1ce49278f8e498240cc041103124962f49404923b1b34a26491b8d9a510a48cc24727c1242e3e1903c92071f149d8413b806e04ea259c4490965160e29785828c2f17a430b438b8f8e0e2a2fcc5e70bf104b6018812c8c2717a430941f3806607ca0f8c03303e10f9e01a83e687cb00d41f240b5805e02d2058c02f016102ce01780b2828301040a04145808205120a1c041028504fe020813e826300c409840c9807e0322066c03f0199032e01f80ca81a300fc06840cf807e033a107c043041d08460218210841b010c10643e9806a0fa20fac03303e9084e0218212825f00c40974405808a1012203c045080d100e02284028813011420447f58f861fd230ac5e90c2921a64a58868908b252c42248f9929623e243ec95710f923d64ab8902802324740084863923a218a40ec91d1039209648e88249197247446548b1923a22c2457c9371215229e49b88a690c324dc4304835926e20d2451c937115d2216451888490e3228c438484d9146213246ac8f511a922fe47a88be909723d44254917924e245a487c927124923ee49f893c910324fc44048a9927e23ea450c8a1115123a6450890e919b228446648b5914222d2180c8e906012436474890c913f23a444f487b91d221ea432c8e910c9216e474885a8fff25143ff48a5928a229241ec94510791ff64a187fc90bb250c42e473f926a1cfa48ac9330e7d21f6496873e8d23246c348481592321a42409c9150d210c0643e830080cb2054032480d90260192405c80d00c920064058064802320040084803900600423ffc7ff00214a461d986ed0f86061412992909137226c45189612659237e4ac894b11be15ea959c7c325650e1e3e38386871f1f1c1c743898f8e0e221c6c7c70719493e3e0924e8af31f142bc45758f8a15d22bbc7c50aed) (q (ReplayFast.packedGroup 6 0x812b61c1852d83142c2bb56bf8bda17c41fa56bda7ca02c24b6c96b12da0212b5dd00f200e170c7c356b989125ade22183f2a7bf1d343ad93deab9b00e4ae656b58e9a1d6c1a856b39f423ce418b8fd4ad6317b42f78bb597522ed43168bb0ad5f05bca3043e980ca22841f456ad88860404245850693df0ecc4f789269dff3bfc0cf8f36abfb0404afe5493a9260b6ab55c10109fd5aa61218204ad4f0b8c39056a5847608824abc4a712ad573608b8093268157162f685ef2a0b020403f8670a8b7239c9dc8388a72711542bc524d820e1412862c7750fd5430e36f877f26593c863bc95048a7b110429e40538082014c84548119022155254cc80d111e4b32507c6930d360b224ffc8b111b518061a096a30a871b4c9404349873e494a029c043214e01148628053068a42cc1a487730a6e433430084410a8518063bc87730086429c02290c50a7a150a29bc16b0a6e10fc2b643498086429c1a290b300a6011486292a5210a1804866816b0a6e10fc2b6924d0ee21ebc861834106924342300d2a5210a010c85383452166014c02190a713fe0c5c84f83410c021dc42a1d0d10f422ac229ec23f27250d2e1e983f48693427c18b85f7141d014e02190a7008a4314790805302d614dc21f856d00920d2c1a483450f6e187ca2d405380a606b484c40538086429c02290c51e423c7c029853d0a865732311c851105604b2029d0cd0c46010c8538045218a013c02880531532571430f90d1068a42cc3d083631116214c0e455c58086429c02290c51e423c7c1a583490ebe0f6c2d584228c47010c8538045218a3c8478f85c3219210f425b95c50a8210841ed86232b995a8e0ed8200ad4303fc42c559b8a16566ab4fc30b0f360d42b4ec60d048a4a028a4d149209e0674878569b8db20a72b4cc171259d58be3b2962ead2f1e2c3fd569581fe041c24e43eb8d9613cc1f5849cad271c6c38b86aead23142c2bd568fa556021433587bcad1b0e8c3f2568b8de2195438f56898d920e9499856878f220d42a67c7870e53142ca6747278e521a4c39356858d9613d438f49358bd224d2b41c6f32a914bfe98292ff26c15a063c1854b2cff4c14b3ed49b0f4559ee0bd9546a94f1b842f48633294d59e647a8946acef253c487870caceb146428d819526ea0994133802aace7099493553f7901e4fdab38c451095159be31d87a2acdb1ad4a5e439981260e62b35c195072d4b4e2f792d2acd316c42ca566786160dcc990534784b64d1ab32c77903fe0ea419c562dac5a17eab31c3032cc31e741a8565f8f465294309565d8f4a596e47d8922acb31e64312565789961c7ab2ac64f0de21c7ab29c359264524560f78915281217eab28c9171229593eac0932cac9b22fc47f564b848a0822b24c40128ca257446384a8ac8f4d84b22d35912a21f62b21c6ff0ff559063e587972bb158fe36f86b709b21c32b1ec251070d58ee36a952eac7318ac167870ea93f25744ad940911f617ec3d281e5293d589eb13895cac6f0c14942833902de04d2b1ac1ff0da60a5ab19c37d0f7923e647c8920ab4356844ad56318c7617ecb1687a4ac5f18ec2fc562d91f224eab15c763260958a631592f8925721c44955627921e1c3ab12c6b50fb1588e3c8836d25c9588692587f0a6674ccc3f8561f82e215a2a82c6d32a0958761b9961b86064c82b0cc66b00ce0212090c5050caa108208fc11f0242585e3d787ab0ebd585622d87032be1209e45a8826ac27086cb08c6fd0589583e086813089471a4c350849c8937128c34c849aac1b125c24386ae905f04b41af888f105d582e0b68134ac130b04af8420f8c22083ab03c831027d581601780ed1001580e34d86ad093d58060878199025d57fe197813680c7018c02f84a70806050c41dc8b5107557f62478506abf7040428255f9827e003410655f788821082afac6930d42127aaf9cc110a96301aaf8c6d92a4557be0ba856eabdb18b41f355eb8d6a56a2af4c42d101d569618195a4abcf1e6c37e821f0c4d57963bb87eaabc7120c24886ae86ab08bc019804102aa4e5a1a6c3550ea20d32af0c5230281577e2988568abbb12ec06e412382461d7aaedc10d025d5766181875e83bf077c10255d78bba15a2aeac6010409574e3018676aba304b400380b0ab9f045c09a55cd86921d7aae5c60307e9572624483f0ab8f043c0ce812eab8b12dc2a0841aab87024c05f55c190ba215aadfc5670cbe141aadec089019602ccaddd3e5104156e6187802a90b7216c41c5591ab22208aadbc1110312050441a883e8fe7492c94f87f2ab6b1d6c3a68352ab671f1cad98917112e25743f955b38e661cecad8d32d2b5f499c1c355ad812a040405f55ab84820812ad4d3372609569e1218202ab4b1e441a7528b807a4a2aad1c4350b8603c427155a191f61e92acfc6ed193d56762858e36ab371e0c2a58524ab331cdc1c35597822204fa8b6c0e501c645b2acac08d0195564e07880e72121478621a842f23c1564641a813eab1f00c401a803321e556363cd8628ab171bb41298954ab1310d4801558783aa0842326c80d121a1932ac2c50b1c71560e730876719f5498621d9260ab0323ec4ad557f83aa07c2abec289040555ee94083ef24c155e601e8037093955de1fd852caaeb1b0c3ec55738f9e0c2c93d557182e25182ab7c25b0731) (ReplayFast.packedGroup 6 0x5a0c72258338d7638ec35a8e3f0cf260bc720877f0ec655ac3f858318cf21a04ad8566586060d9cb32582f8cbe60b63b8940eb0571ac4a9782f1075a1fa49568e3b06821af448e98111b26123c3925829889a15c29e5c2472795609e225871d304b092433b573d82de5cf2beac3f12faa0fd2c11c43501e62002c10c1010189607e21e84b708415cf6b9e977c93ff27fc2aa55198f420d8a451c2012a32080a0f9c22b0bee07540f948178ee2181a04ec0f901ba5d1c04e40cd894e039c40d88171146207c201800b0199607638184c8b037058c40758198d9a1c8a453c035114e203c00283e4b02f03fcbf5581580424bbc04b58138202123cae14121896e14c4090856eaf9b05c4be68134b0231a4c3518296912b092444a580f8142027c357580d820e092438e82f8af830404be04307860e00aaae4c3d32b91602e25f980981f613fac03c6f508b61b2c35753dd82ce4f723cac795283160162288476a66b4cd438858038ede51dac00c7470e9e1ee2bffc43d08395646aca81112b210b2e40f88310196001c09f42c385961a8c16157fd8ca2579a862c6cf21891fae3a487eaaff7095c1708a0f05355fa63c897e8aff325843fb57f785c20f12bfac6550f795f8ebf18498afe7253ca0485feafe30c2cbf457ef86ce4b92bf6c74906a15fae0498858aceb1d74b3a57e986e60d42bf3c6b52a195f963b194cc817302e412e80a2afc71b6442c849aafc31bc431257df8352161ab92c10d2e49576e0a895da8ab34e5c46d8558afbb4f94bd557db8d8e181a1b0c3612e9a04fa092c30f024d048e0928122afb30224bec411982324c82becc0e101655f5e18a96e6afab1b4430357d383aa0832be8d5e3017d5f3e01a842f272d5f3600e801502e2112404256dbadb602cabe5c43f01095d9e0469766af9300bc078815300825edabe3c7ad0f624ba2be2c04527ed5f0e2c08592af83122c05f570582025c12bccc19903854fe60ce808b01da4fe4bcc57bfabd2208caca57bd862e5d42bddc5df2f7305d42b857b7a72e0a7e41b813e852b0a5434d829eaf6b0c541af57b382825ec641d8406ab97009cae557afab225cfa456c1751159188e31181c2af5b16042ca57ab833a5e5abd4c44707e9150e100854304095e9e24a80beaf4b05dc3d9844d0ad95e8e07e80beaf4303f442c579f87a610ec1f8579d891613fabcdc4450ad15e66076847301655e5e04580b2af2b10a420153fb82a64fec0a0579384960212bc8c155046e5e3e09f83632e9b223c41c572582a25d34b92578d81120384065578b8cbe1b1c390578990a2072abc3c09101ea02fabc2c4490bc615babc1c1172e9d57a602295e8af03005400e8084aeff004c00d8084aefb4ba409a55d1a7ca5742bbdc07900fa15c2bbcc3d507e55dde49789050c315dd600380b2aee712541f85771808a0f44a554331849619ca191c13706460cc43af576f8df6189ab00c1592c015db619592ca812f025404b86aeaed711240b585350ad1572e22395caaed30abc06456a384725a8abb3c4a701955d9615480c8905b00c441657638062057421a882c816b022423980b4aec303d442c48ad806e03f404244b5896a130435742bd884e0f4420183e5114a22b215bc2b7057a1ababafc10f062e04b2baec07f0102187c33a427b84520d7a139c2730d0209eaae9c4472ba55d6e4069759911e0d7a108c86504215d5e0408136aeab00cc0ab80410872558aba9c15302224fec09f5751845e0d7aba7c17102694a8603e92a0ae9b559c097574b8a0a13fcba4c6cb09415d1e04d82b701b94bb60e192ed025d5d1621d84c5296d22560838894ae870ae4110802101b95d0601a8431272d572622195c8ae7f0234064573d86625abab9dc7770eea0812b9cc6a70bda17ccb9780bf00f603fc1028296ae6f148c7a9573581324d02b99cf670b863d92b97c6a72e5d3f2e2e18fd09e5f3cbc7e5573181c63c5aa9fc6d70e8a54fab97c29d2b560a6ab96c36d2d515cae792815d1efd5ca63198e46ae4f0544b92c10d027d5c8e3a6875b06ae4fbcb90c14928a55c7e3a6875b03560d5ab81c62f1ca1507eb81941f1f415c7600681f0ae3705840ac8f34905b4e5c416812eadb35b640e04f619ec2066c77a5719807600dc14e5717803e04d2b83d3970f425c1aad5c5ed0be656aab8ac1710ae15c4e09a833aae2303cc0728f16ae1f11141fa570dae120ceab85c74d0eb65c261a8816582ca045409a4f2f9e5e0c5c7c85707911a0d82b82c48f017d5c0e118822b1f153e4e01a80331f255c0679781991ec15bfe07480f11df1574641595d0adfb12541fb56fb9dea067c79756f9803601a405f56f7865e5aa2b7ad0030b864032b79c09101b93e9e7d38fc5044e3eda7d3c23504563e9ab78cf350b863ccab77cf7d03323d92b76c917112e0e32b75d0172d6317b42f796b0add32e1c71a81851aad5b9e0b694609097212c44c56e59c9618b472956e38282235e46b8554ad93045c09c56b1ad625b24b70c6330c762e92b6fc0e1272d5b7640f80c8adb706340e156d9ac0e213ab54c5ed0be65aa243fd29f10fd5b5e00f80beadab054c0a056d381de0b7ab68c04500823d22b67c0bf003e04dab66c74d0eb217bc2f88545096e1072b65d017201e1e847eb56c98bda17bc5d7862f174d5b1e1c6868f0af55b162f685f3048a)))) (q (q (ReplayFast.packedGroup 6 0x86c31358eda5ba0cf21f3c5f707cd63ae3b8986eb1d310dc40758e7832a4cfac72c62b07be4a02c71c78d0c4963863a487510f75637e31598dd8da2205ac6dc451122d63663778916b1af18acaf358d58096013431458cbb1962782431c20d10c620da76fc6dd1dbd634e229847cb1a305ec9d258cf83b60882c66c6dd0c661e0430a58cb8da61822c64c68708f9631e9f581c2adb7022c074819b2db5188e08781590c45631631987810f49630e3688608a5d34ba409c53c3861a4f0ac60c26304be00aac02c4cf300954a63b99528b17f1de41f758bd84161852c5dc5e90dce245a289c5130ebd0fb601483ed30dd62e6b51830d26e562de347838cb16b024c0cb58b3843e0d3a1a9c79b043e0d4ac31d5e730c6491ab63d37f253e5b1a495c92b0e2162c607893fab15f048c0cb58ad80fe19dac55c86d04ed58c635c81ef0c7658c42fd8737285562a6359863b0e19227e44f8838b14f133c38648f991f21c32c52c57b0d1624c2a7fc875121e0ac4387820b29fd628e1058359069d204e4548812b14311141f8589f807600dc14a589d88b6127ac4dc73b122d4b1636592c4b13302bc3628276a2f3114423f40c181fe0302882d10520c2067c8bc58978d8a245ac4ac3d508d9624e0b795ceb12311542bd538b8dc24e2a76fc6330e1d181e3bc86069d973b7c765862f1da9453e31d8ed8a1f343e48a7819d20b1623e4878710ac631accb18588d88a615ea9a6c3a72699622e07f80c4b1131a4c3508498a4df1b8c38746078da24a049378606b10f025cb505153a1fe454c0ce905cb10b013420b802ab1070c2c990943d310308f4110587f82025faa47ac8f5123d584610f9610aaa31e6caa84ec98c663b22c3ec0a10126127ac3dc6750c0d5a76b4e8675250161e62b6816b02ee0d32c3ad86f0106111cc3a5877a7de00aa9b2d365044161d61008606b0e71e0436e86330c2a52943d258718d7209da92cc60724b21832937c1f924dd61be306969d040161b64848618b0d71dfc3c38e26b0d309849ba469188a61a4448b93b911c624dac33d33d0a1652b44ac58658eee0c1494657138126030aad3c3052e26045c94295a706755c4e1829637040601fc1219712b0c7092c2208676b0c30bc43668724ac73087c3cd95e7069e18ac1ac87a48c4f1bf416296390c4d4b9e13092e6a787097c10c81e28987579c92384412786130c2c3585f970e366c0578c10b0bb18ac1678726b0b71aec3b485fab0b308740f158578d9a096c14b56ed8f8e5bb2c2ac24b0ced589e36f86b3218618ecb1358539aaa2e140c28e32b0a3093ca20584f8d7a179c0f7824f26be219c931584da73a55229d9c6fd2bce087c31593b2b0971bdc12b82e30d9a0b141a08296a86750cca22584984ae1b343575847a48e579c220841aa917114ca4558458dc61bb472e58438d261d043fd58418d7a1afc5f4583f8d7a1acc6cc438f8f861bb412983b3122e225c471838f0e7a15eab2ed65d0e1d0e66057904e812b030c04a8398b07b093c169926d288260ee4388952b07352f499653f189f24fc2bf2d50d276a249abe4c1d1079158f617e963cae5318ecb9457778bd25ddab0cc6692c3156fe22695bea07b114c81e41218bae0482976c15925d95dc6213977086c305541b0432382de0c8a417c15b105d529e3c494a6ab470584ad1494388a6250aa8cc1632a314fee08893faaea3054cba857998efe5f92bc2c1112f915dce0469764aed7054cbcc57398d2a5ce2b24c6eb2c9155ee368957aa7bb01249ee575f82b65d7abb3c0e72ecd57860ab95e0816b039c05a574381f25d0aadec0e12b79083e115820eaa1f0e84a8754998f025262aeac2452ba95cbe0ba97848173118405c56dd8bae5daaae9c2452ba559562229772aaff0894abf43eb88ba0faab17c6b32c5d57fe34a972eab4b05bcaff559386da569249ac6e7126955f63639654aa070904abe516d81ce45b2a41c0f32b2550363c29482925b1ad4a8148778f0a24b240cc1511031160e3c8940c827705b409d43d787ae160a16ec0e505ba5b7443b576181225d82c1ac16d2b9d5d1e07c974680a700fc029434b88760d2ab79c0f52de5549e22296bea9cf1de4a7354b7887652da978c43b25e14b7601d92dc86131c0c06d82cc860f0c24183466185c6549a1f7c66107dd60c60c28578a6630ebc99853afaf3e189298cc67f0d621a049d78e3b2632302c36186c50d72390c6c98e3f0eea4e84a37952f074638b46778d4f30722dfac15d3590af14c6698c8e430d6a38fcc1a93191c861ad471f82f1275e38ecc1593471a9e60ecc1e98310efe60bc720583d8766320c37b8257058960ee17e966519dd4c669d793191c754ebe35e8d930d76390c35886bf18160eb43f48b7f0b1a38b4a978cef0cfe1a049d78d4f3073061417e8579306f4efc1c653af8d620eb412d93aeb067140c996582bb066390cc1b8e3b0d661afc71f982b181560dec198e430eea5504c198e430eea60dc722820b0cf21ac43408c0b0d8a1ae46c98e3f274254bca3783a319de5a8c7168d4f16fe0bf430381850c56193c1c68e3d112e1e144848614b06f60cc72187c90d6254bcc1b8e3f30561bcc60596a30d8a1afc6c98e3b0bda1dd4a54860d26ca181c24484850c9e1c9435782b503c20882c1bc6b30d7238ec98c8c0ab0671ad471f9833306b) (ReplayFast.packedGroup 6 0x689e03d8676a8571afca9c81ef285568963658720aa771e64378953b0e421c7c31282f7082213fad11c5e92ca1641e3c999068d1b2384473893127721a341c65a21a73e308ad0fc5ef0de21c8c04b82f12d41579636a95e4b0234d3c48156358eee0eac9384529808a010429454e78d9e640a45cc8b90b8907fe17883a929ce07fcb1a9811123a0974be09860b43b193c3045a1b80f213faaf2c3ab2bc9686631d966f2cb6685e37084d50e1968569dc838cb4270f7c3159478b42324344015a0f84a60e1a9c5c6b7271562a637084d531516836716854b1c39682e1e983f2b413152c71456a78d9a1bdcb535a078dea1322d02c73927c1680e26a8710b403136435b8710b3ff3674b1f8e5ab3fb1b7c386591181d24e625fbc6b717ed625e3759896a58f1f342f786fd258d59c62669670b1cb1bc4c88551d8dea5472b71c1572dc511ee38698e508f567ee0c28388b1b71b04c6d59f98bce1af4cfbc7c70dda094c48b59f58eee49c2aa2d54524c559be3b2966eb3e7135426c8d86aa471f24a9159f18eca1af42fd55ad8d9a0bc414a9811052e56b4c3059ef81b60b84cf6c7032a4967ae2a585c4b3d30ba499159e784ae1bdc17182c4b3cb1a1c2bd428b89ea0a2acf1c4cf1bb953a6a748130b3c318cc49a59df984e061459559dd8b1633bacedc185311922ae04b88aab3b320c4b6a58a5830a6292a0dc6f50d96506acebc4d50b8967563758ce4b3a71b24a0859d18dd64cb2ce7c6ed339d0a2e365936e84fb09f414586aeb39f1bac63d57c985c25f22ce6c4f50e4d672e32b87990de2104431259c985d25f22ce3c24f05a66262c38c6d50b1a1fa2404c253015e0b4c1c3880930e163d622d98f4a5130eac3bb952f251249c2a91c7032a45596637e9658b38b132c25759c3a63e511ace0c6cd0e4166fe3fc8386b2c31bc4cb059bd8dae1fa2cddc881063966e6c428628b36f1a4cafa84a1088614121bdc07905f10de61bd83792792021427b8724a9ef179ca7b94468827104c1ee59b584e241e2cd9c6df0dd637facd8c049008e06e218fc31f129966be2b8854498e731cc3f85963b2c6430ac36c62b2821545e228870d298612a20e3c94d128e24c49bf9516838b071402c81c691a761b4469421b84be086acb0c6c732c166b622584feb357094ccaf59a98dea1c92cd3d6c902720c4c1cb59a58f8e0944c4bc451312d668ea2b98850a8a60a431259a18c66184accfc77f271962e63ba860d317261baccec6ed3337242ccccc5032679665e2378592b32b0ba451b599385e228dacc8d80f032d61de3e287f112b661dc4ac589b84a21ae4c4d598fa4ce430acc6c5ef0cda405acc5c53506a1662635982d32a72509ea139440b1e31e6cc78598781265e8acc2c2fd0641660e1678359079566063ba946eb2ff0eac95653318dae4cc2cbec1ef2a7223f647e8320b2f7515c2a259798b2652a2c7ac6f509d263d41a5849890ff0bf412881ef071a21fc19050f183de43c2cbbc4cb26df0ba49b7484b9096068acbac2fd0efe56c2cb9c199223556c61d986ed04a656c2cb8c2d30e1d65be49888e10ae965b635682c8922b1dfc3e185e70c762452cb5c6c90fd165a606382ccb2cf0c0c1b3834eb2cb098c166596392b24994b1e59618c9e1c82cafc6ef08a24d7acaec1bb0795636622a98d8b2b70bc41e45959a7d2050acabc6a30535655636199538dda5e62bfbc3a92fed654610c834ea6cb53541859253073e0d9ca7e94d10e821e6cb3983972b4e1a6c19d936502ca0d32ca7c6d905c20a62ca6c62f10ed652e366829ab29318bca9c46198dca18623eac2510d861f52ca3c303328b0d9c9905943a4be59cc11059418f2e494e1cf97ef0366494aa26d44d0fad64fe129838c9d6b18ec75a41f98ef207e419e593d849a4ecac9dc2fd29ee5432c9cc25705c25842c3dc6b3122d61d6100987530f55d0e11d9742b26f040cc9ac23b05f133866de8e01099e3afa667cce1199d56e618695b899c334542678ce0b2676084c458724b2631b243f1592f8dd61144ad953af81865c4c133933e83fb1bc49d741f983fa07e411053af8c9e4ebc940592d81b60b0ac95c19530d164a68b08199223961de498934f2a2d5d2e37a84e90e45146636a830b08be639c0ca858d04ce09942c385b50e9e146428d974b30ed649e0ca93a4b183165491f53a7a74e63042c354138f36504ac7ac4e931ea643ac92c239044131ce3768c72b2471f3437b92c6b2430b3c51b54a58c5e5264a528876b23f012c3e786cb0dee4e941308219031e63dc9c04c738dd631ca9c1c6f72705612637b9848b23b11142b8591b80465ea2c8cd1ff2d5e4472c8bd197223a067c83c59158eee51bac89c3930d5d64463278722b183146428d98c10d5d5d2e03b803d006e01c4ba59578b21f1b2c274989cb21b13a422d849cb21304f4c84590b84166332c84c35925c962bec0798ae98672424c664c31986218bc61958adb0521134c5659078df21892a91c6d72a7e548a1fcc44507f1641648788f0b20700f401d860c8c470664311590188be127ac55c24f3156253ac7fc5e90dce115448b45178296145c09358fd8c9e579aa98c5e92a6163ee3158722b1f31f5c442c88512a563de3a6830b267e06449f7818f268163d6bb084c8b1e7025c061589bb1360e32c78c6fb0c4963be0b296228437)) (q (ReplayFast.packedGroup 6 0x38a2929c87313ba1dfc64287770ec21d243a085a31c8667fc4ad99452fde234447d8e29314604f42a58e552b021e8c2958e5b0c565302439c5b50eee2acc55b881108de277464287790ee61d8471b887334c2396cccf86b30dbe5604ad0895d12b2058ca04890f269e58bc2fd870d0e1e10c411780f3101622941f2851108b215d2439c81108b627743bf87790ee61ddc3a487450e861d0436585ab09d2601c72198f51ab265141b399673522494c714820b19160ea4ace854b0dda0eccc848872b1eb1b2c12d859531e9670ed2793c8a9934dfca64432d83a20cb499154c3815e41e2408c811298669cc4ee877734de670c6458c7f18c6519c2d18c80b387530c0e889dd0efe32143bb87410dda0d9cd3e996710064c8c10583a9059e6104bcc8d5907666a52a61c749328a20444ee8c850bce1ddc3a487413386367435e94c32cd616d46ac8ddd33fe11444ae99f71212659cd438c8aa98727743bb8e431c52152c6ce877f0fda1d843a08e3727e6114c2df88e130ce1bd446888fb0dca566c3d194c31ca9670e40889dd0efe32143b099c3288e25344a388fb24964ea43f886db0dd61bb43949a63353b388c98d8c7eb4c71dfca6594cf0a9632046e885c50f460ba406d84cb0c56698a394ce2d0e52387ace1cc850b6a670ccffc9dd0efe4ea43f886eb0dda375c98d8c6c902320444ee877f0eee366472d924f128e492c9d487f11ca24c6cd4248118eee27746428761333e1acc36f863b2b0256844ae895902c6502448788050bf61c3411788110b6a511ccf14811921e18eca2399ff0dbe1acc31d890f0e1a1c3c07994092c5e10c401a8d9d156e38dc4089a9b88a6619acf1d9e31b39200e1b383c686030c0440156858de25a12c51d3a93146256a62ac6eb0dda3152c51c8fb263a277464287490e826534c519498b533151c26585e4b3f31144cfc5a9584a62512a60c6f129816a4ece1999e953303cc54c5a878416087cca68e54b50b1b7c3768c86ab031dfcccf95812cdd391eaf38c9a93bb6a543b09a87190a1aec7239a93350a27743b99447128e4dfcd4b8ca324964ea498d8ea4b52f06144795a95b52a16d47239a85350e3214a23894724964ea43b094650d7627743b99a9718f16a56d378761350e321435d8e47350a2774a23894724961dcc64c93a935296a5e98d8e0cb52b1dcc98d8e8697231e1c5c85a938ee62e1ac43c7490e820d3a929c7410ee61de436587450e86601c274845b35221bd4cb39253069614f4c8698870e45494e3a0996703c2132404d925304d16a4637a82e90e46659c29e82bf09916a3e26582e90e4d56663fb87f50d125662d46c25331b1234e09e820b11a614b2b35c39f2cd56a2e1d98c98865b0cb41e45a89b3861fc2d43c7770ee6397ad42c77326ca355ad41c6df0fed6a063168934b4cf0ea414a4e478ee61ddc72f8c850ee61d843a086bb1c8e699cb218e351bb64bfc28585bb1c4d699e3b98e609c8f1dcc2db8e609bab0be41e54c858ee61de47258779190a69f46a84c85b5021de47238c8534ce1d846ea89dd1c9d37563bc9a8134ce1d842db8e2f0b7a3754982894726fe68d42dd8e20b5031de47238c8534ce19e435a86c31c923034b4193471c9e35443bf83b3265a25644029a670ec21f5ad3fc94d11f6253c48487810ec21d243a0861531461e92723c7791c8e393c3a092b09c8f1d043bc9a6726365fbc1b38e4734fe1ad43618e49181a0ba49e383a903560f0ad3fc6e52f3162ce37b92c4a6370d9c98d53db893a166a98dc7490e8262ca439c87311de4c6c9ed85c8b4fb1d049295a7b86ce0f2ad3cc5c90b8a057c078975ab4ef0e7c1cb5a758d964e0ad39d9c9065a67a2d38c20b32cd69be3a49944b4db1bdc1748722b4d714d42b3567f8f021ad4319967eb4d359e49825a678ef21ddc7265a65911a0d7ad31ca0f0e4564263b0874111a223ec29399090f4d5fde1b397f6b4b31bac3f85833b066242ab94c45534b156863bf95a1333d31f637086e318f95c0e72497031cb15b96b9496e4b4c3396c72f863b1c993b3e319862d1d9d1bce3b886f30f161812d2fc55d2a656976ccf84d92539696e21f841eaa9f0bc4ca554518d821cd4395945127c1512e997954f0fea4d6439a93e0a77b1a4c3fd46058d8e197cbc5944b0c0a1c7c9de87b6af27112cbc95a598dd6619ad2bc6df30cd695636280af1285694e3c3938cb4a3135435a85c512924c120fcc1f9069d693e0a3837106a169363bf87f0b49718aca9c5a49875a4e82d23c75f0f6215c2012c021004a065ad22c0db099157e641a88612bf1690e04480c8b4830a34c0b5a3f8ede1f8abb5c0e32ed64facb9f5a3d88a61b14057847d085e5572d1dc16d259d53a60ae810f29d14a8e05786c525450e6e061971304ce0e6aa56c453295968e600f8079026d68de36598690eb64f049c159bba4da07bccdd894ca9c30984a7058c9b1921c32d1ac50b26c168cec2d9403a806511a43dc87b05b568c644c9359030a114c2bc5a2f830a4e4ad16c10d105968ae2298916b2931afcca4598d8bda66329c1c7cf270514662d1851887cf10cc1f343ed8da20fb2962c7cd2589033621480ccaa3308dca8c577381ca5dcac72c6c731c918663c28618b21b1b2cc8658f78d4e63dac2cc30d30b154e635f9538aa671e44a995a298d9254baa4fc765293d) (q (ReplayFast.packedGroup 6 0x61498287310719226e0c294dc90e70d9c1d483c4902b179c35e845110291de6122820286230c4413293748eef025c05e477391c615d2394c30b000a0d9c1cf83388e27492c9bf850b33ca4cf230bc6e7262d16be3c394cc8a9f08fc1a64513861605343ce9883349e668a277c0930055136e3e6851289af0eb4cde43e18e7a1cd41d9889b25910cd6002803b00720cf20fcc303000a0d9cbf799672e1a05941d481f931d90c062929395080a20ec09f41139a7668d46a54005866a0c043b08c85000a044c1f086bb0e9216f4ca28dd929e24bfa1f0c301000a1d04a0c85b71c650cd6b418004860300143a09643022627741808c850c761aeca23894f121e685c3b09681000a16ec6e743018226321418080050e82511c4a3937f066a16dc7164335ac8616ec6e99a351c3d044e08983018b5a0012089c7771c8600144ee8c850ef21dcc3bb87610e8250642de85bb1cb669846ee8e290d66685cb2d83e2801f1e0c20086e709ad0016002800f1b3e32143bb8e630d761f0419a85e70ec2044ca23894f281217e41ef93651ab60c0464683e11c8a16ac2778ddf351a38e21f0c005190a1ddc73189dd066a511c4a688fb0ec21d241f192528603001464287771cc61aec19a876113ba003c6cf8113288e253ca0485f9129a23ec484874105164c6c72299671cae0f8c105878134fe185c37382bc8227001464287771cc61aec19a9447129e5024c2d81e5121e242472e874106ce0c046468113182a0ea419b81652fdd0c0600289dd0e824c6ccb3990b1cad07c622a8dde82276114cb8400f800a2e2c26d8947253e4dfc0078c8d190a1ddc73186bb0bce044c6ad872904a624dc6ef81d98b6a38e2089c0050eee398c5c58c850d760cd43b084db129e50242fc83e113ba67c44a3937f34de38ac3c181f10f822afc55d83150706168c71c958529ee62340ec811303060c02007c1f134e6003a26dc0050eee398c3b0947083e300143b089dd066a39143bb8e6328e2253447d83e31c5607c426685b91bbd0f8e3c192fa83e327746428761000a1ddc7318e4528e2253c45e86bb03e24a6cc698ddf1c7216bc53a41f18eee0cd4007846f03e2166c8f692430e3a48ea0f8c0a513ba0cd46428761000a1ddc7319471129e5024cf881e5059e07c2007cc85000a1ddc73186bb066a27743b08e5d001e3914a3884d9129e502445e890f33e21c4cc6481e5059e02940f8c27134ce3052007c0050eee398c72e8c850d760cd4a23894f117a243c00784db0e2603acc64400f990a00143bb8e630d760cd43b089dd1cba511c4a794090bf20f8c55f894d11f6243c0f88ddf0b4a38ac3c187a5001e2aec2a7880d111e32144ee80050eee398ca23894f2812253447d83350ec21e0c3d2800f2f6a153e3c1854f0f4507c637081f08e871ba430946618d9a1982394c7c7335513be36584f508be162424c433593ba321431d80051cba32144ee862f000a395c19a87430e52321443986bb0c5600143b092571bbe507427786cd17161c9c60a80af059e0ba498298ab1919495e0028abd0e821bc431598d50e92495c38f872109f2670a92bc7430e5211440028c8510e61aec3e0862b0bce1d843668c15171602bc982894f117a4abc23e9a8f19190cd63a187790e821bc43158625069632143bb859b245217dc8dc83352425223638f8721020e13fa3a1cc8513ba18ec0028e5d190a277431780051cae22343a180051c721d0431586f10c4a0fec6428873000a27743a48e45288e2534468959b24a76514715488d8c56494cb42888ca4a732144ee862f000a395a3a1cc8513ba18bc0028e570e8218ac3a186250de222323a1c743111b27740028c850c7639723a1c7790696117c31587430d9622342d884f509963214439800513ba29d67228e2b0a9652cca23488db43e1272439c0050eee398a408d49b2c551ca6002938f1b3d190e31583fb320d1906af38a7489af18bcb2f41f18c76629a0ebd5e71705001640880050b4627740eb877f190a1d84a239257128e492cccf87f10dd61bb40f88e33350a53f4c2988f283e316ac1458c6c80c30eccb13400593ba075c3bf8c85000a1bacd444057832a49e2002c9dd03ae3214d4981d7190a511c4ee877f03ae251c92587f10d122544403894d11f6253c4369409102211bc64283150ec2015c28f80051ba616d43944005800a544202bc9dd0efe1fc437693a90e926514d4e405184f203ac13a4005801e0014030805100ae154cd3c400f8c8608bcc2d40058d760d7c444888d111e000c45288cb09ae1e8cc2d85f90aa200cc1f28005001e20340f884e189c2172c07780e904ed138607980ed04ed135e32087a10b8a172407884e087d75d6441c43798c765682196c7610e9258e20ebc7c313ba32142f387790ee61ddc18a8761156e2acc4398ddd0dd6494c71b8455065a698472d999f0d665604ad0895d12b2244c0b19409121e58bc2fd870d0e1e10c4117826d03ae135c9e9432d8eee21cc6ee92531c6e115440889dd0efe1d24c519a5912b24d3c1968e430a965302196c77715722ad41968d5930622e22196c1d10d961d241cf9a7729a2096c1338265065a0f1c0c798170d4600ac1f58378b14720443bb88731bba494c71b89dd0efe32143b087490e8269644ad88d111f61e8c315862f1caa5a143788e430c4a0fecacd94c1b28a) (ReplayFast.packedGroup 6 0x50f61df869d0d4e020c9b1941783560b22797c74d0bda17bc3a2866d047e1de63dc813b889a19c2094c1bb27de17b476686a70eb61d1493594171af23964a1e862b025254fc77086bb0ed204ec19c81e5280617ea09dd6c51a4257fc09d8f2e825318ac2f68ecd0be630e43bc86bf2a5234843b68f2f05fa04a4cbe543d83764fbca0b8e590e9a1d143db54178bda3b342f78ed70f3e18bc3368fe6a7df17b476685ef1dae1a9c34a837306ce19b472c96a91a4218bc7d08f8303de0ef41e093a3852e30e27f7cf1d1fde0aac7e25389aef64c962248504a44f093ccc449058896495a3bdce5d1cc218ec727439381d205640cf81c0847b1bdc99241f1a6ee50f4ca381f1047a0c2c0a69551019a63dc9c4879d27de1f3c1c983970b720ef42d481b901ba01f43bd94610a2d1dee10e94570f3a691c9d1439383e2063c1c94513a21e43ec155908487270334a1e821d0f3a0c2c9f79457029a16a401593a3047a5544b3385130ae21a84a0b423d819a1e7418593ef271250f40a6817730aa06440c793a283e350f49c4823d32860e8c4828393271250f411e830b0ef605ec2d89347328e489c2dd8c1519f638e4936894726fe16e40f88578a44f16ec48283931cc52416b33814d0f3a2414913876b2fde33da913c79d029a397c482c7670ec65fbc67c4393a87a4e241ac820b07262414913987328f61f5c72d547bb1da251a913d667120a39641c98e5f0f0a1b948dac6b5299924161c994a528f64e24a1e823d32860c2c3bd976d2cce0334105879d27de05349a39947349e0eec1de96a3236a55cc393862b10ee241440287d71cbd46d6105851f223647acbed91b5227646540188151103208b407787470a2a010441b99a3272e490421284332faa489aa3dc30b0f3a693c9c4943d047a650c1dd947b3347082c3158877263a256c9d4547ba71250f411e994306161decbb680cd0f3a4fbc2d8814d0a3e4d1cca383bd2d461c9c9f88595248647b488e913d232e46e421c822d01de00c40a88819008251eabedc54507f61862a52c393287a4e241ac820b0f3a0534cd19347328e5a8c3c287a50c561e9c2a394a50dca18643f883fb12b2151440287470fae5f6c72659a3872665ee49c98eda4964ea2ab9c44927e215c29e6c44927990e4e185943d271208f43bd817b2cce16c41c98ed91d4e16e470794c1a982629a1c9d8ed061650f49c4823d0ef605ecca183932cce0334c7b879d0b621f3c9a39947349e0ef43eb894726fe492ccbd8ea5176249dc70698072e2655cacbdc77f0b72629c67195071be163b672896670b6263b472a99698dbe1ad4bcc58ed8b72396476c8e0d1d4a1ad49aa4619a7524d1430c5855a71205bc0bb80cd287a08f43ce830b27de05349ba877b0a2e099c9d15579a2d241341389170a7471e7410e988532f54e768cb923f0b8648ea914d1e9236609c4839477bb0d20c4411040cd92e614e492f9389077655e40a6830b0a72554400c8077264e10743bd82a100e200dc01e85b1287a147c9d182c130aa1664280922920f248cc91d90cf273a033405a5855894616a428253a38a721deccb485b1264a069c9d155798a7265a437b81b526494e8e03980370b5216549d155738b324e8ec769078a51f41540cf91688ef74e8c29cc539268e269229cd347287a4e242d8928f0a72651c1b9814d0f3a1dea947d94727120dcc9a38017287a08f4110803d029a1e7428f83a326ce1a6cc5c928f2ae614f420c8071007200dc0168013007600f406e80532172442489891a7240e418c90a80e102a22064118843328f51dee00b823d044201c401d803d0ef655cc30f86090da21b1c2cc82f9273955ce3a3807300ee15142d485708a734e242d899a30a720eec9ce85a90b294e7601b803b237266d48f64539a87a4e2411e93632ae60dcc00b822100ee16c43ce926b273a1a6c356853932066154cd585950b3213d4abc59ab807200dc8828972b3470ef40e899718b2a484a29cc5390c4965a69c4830b029a61a41cb83bd00e2004c2dc994581ba06e218fc31f260949eeadc927ab21351ac4838934a9b3142ca6c58f58cd219ac04258eda32e067c0cd911d2b9e4582b3fc7632cfd63263c78570b15701bc0358568a7371bd4026804708b64e6aa02c4512c912506a028940b14f1bacd2658a388aa619ac48c65531c562369f98d6b34a635c2c41d4fb110a0c82b35c3052cd561ee9a38c3894fb29f453c802ab0b702fc06286cd012d61160ab95b6af970134be5583988b6122c1e984c8ac43588445b56d384665b4abacc567247d5a1617e99faacbf4dfc4795639841665a29fec45512064ff430b489192b622044ae886d28121afc12882fd0eda07bca9c8275063a014419085ff086608d444855af84a20ecca88c6ed12a953de1d6933aa9e31b0cc1c54e3827a5376105834ca9a316042c8544988aa68d4a2484b0a98325649a79392a9671daca2f549b8d124cb29e9c50b312124ae35b86e305a624acc4c484b90960e329aec43d083d4c6e16782c28c2f1e2430b5317830a538a97dc5e730f54b262f386bb26ba511a3fcc7f90719120639c857a88f3120433f8478a4af17bc2f6867291571f344555253a81254e24aac95524a61cc4ad75253a65a1cac4aa4c85a71e088253ad3310f2e00141d5836732ce0ce495692dc93bb1b0c128889912a2))))) (q (q (q (ReplayFast.packedGroup 6 0x31c7f8869d0d4a17b42f783fb1c1e2324d3784c920062dc45b7862d1b0e2dca800c5ed0be20fdc800846f092a5f6477c537d82a268b27c1c5ed0bde3e0a8c4c42b30353e0e38e937c9c1f04ac1fd86a50d3a031c26584c916cd18c6316871f16e504ae7f89a67025618c47c08d858bda17c4b7e4631807e031c3a6869d0d4a17b42f887451dda00bc79280e12a4e3e047bc8f7f2d7237f49d191891efa13247bd83f72f523ddc3dd84a708de3e0c0b187a10c6104aed338ff10bda17c46c2812b2a4e5ae470797a91b0e3fa43a6874527460efc3dc9261ad963964589d0171626401a707cff1018e00f43a687590eb61d4c3a28e0f28b201bcb5f4e0f818e00f402497209bfb17b41a54d878d3a1a5438f4d859fe217bc6c292f10b7249826c2cff129da1a947f893ef0d3a031c2649a7701fa02943a687590bda17bc80995270baa1254062953f035a165c2a285b7025269e43c38d871b0a38046fd8dfd0d821da46c4c6e52999361e3c38d870bde383c9d4895f100e17242918f549b0f17b42f794c71b12361c3729a88a98f1b043ec894f128e22f492594c708fd69e62f685ef1bca379c6c18ded0d7a1b943c28769299969de9f790070bde129497884a729db53b424a8ff6b4e71a742f686950bde19b47c98724a9db17b42f883f6a7df17b42f8844327dd04ae09596be89df17b42f88093092a53b4bd3411d809204742775a6f88865afad33c1a91f0d23262f685f12f5118c62f685ef1c1a381c31686311191698e08b96bf010204d2058d5bb016169863a68759009201342a25515808e5452d2cc4490ad150f61de943c85bb0aac16e5a47891e166ad0fc17133ff11242b759fb88925c52cfbd3a30fc9045608a9340b3871a54ce15717ae2e2162cf2c48f3041670e3a287e2b1db011cc76535d8bde17c49ae59bd983202bc6d144ef8be617c401b84eeb36b08ec15c9362b357214c44597bd82b65ef2cd1c24b0f662412ab9c75b0e8a2c4419d95aa9daf0a4cbb0420d845208323d4c69d0d2a55cc3d48ed70e411ea63d4869528224dbccc4c23f12091ea617483730f520f2aca1c74d0e8a3cbc3db58f78c5e18b472c55a38e9a1d143db87b902e263d22fcc74d0bda17bc3a285f90f6d4f3ead1804b0d3a1a9c9e795a38eb6568ac76c0390be617c404c811700553b3635a86bb1d990c7e0cc831eb0e7067c7775855909e0702bf9cf451ea618447a45735ae6a3deaac4d589087210dc7fe5589ab124032b5cc5ed0be25ae2b9acf730c223e0a7dccfb9202d599e35d87692fe6511a7dccfb90c223feaad1cf1130d14e8e19596ae9fc7405c7f885f71f493c460c78191268104a63a281291e224e847f193a304960dcc4829872a74704a4788874527423f8c3a6875b28420f2c1a787a91dad3f8e34e86950e426154a104fdf889a3e4a792cf251fbb067c0cd8f229f57092c4824f938492495a788d6672746092c09487070e9a1a743ad85ed0d2a17bc1b983670ce62414b9a96a9088211347c998731f223f7c7f18fdd008a4dbc3928ed707823eac1ab8f79044a568c25381b71e2161ce34e869507761c929d1d66702524e8cc2ac69d0d2a0eec39053a3a7463f9a988c6a70d2a4c42b9ac5ed0bde092cb9a4fdb8d3a1a543924ef59dea3f6c2398fdeae6b111c33956c584060ca414d481190221e92a1cc23f04413c96a1c8f24ac334f7cb0c566782525084b3393df025258663a6875b06a20d3c0b3869d0bda1a542f787250e42112c082823f2c3219cab52c22f04663e32ab9c5ef0be655cab33c5ef02521d343ad85f32cce0d3a11ec2e90479599e1e5957385ea0ba411054a585d20f2aa1ec74d0e8a1ee29f7c48b07e54f462f685f3007609049e882029f5b3e2c2fb8faca7474e8c9f7812928431d343ad82f505d24d8c1a754178e9a1d6c9909a4f0add4e8e9d193ef8c561a54094869d0e414e8e1dd8fe8a603395c3178e60905f0c5c41741ed862e3e72094c129260207b2094c1291d931d14a0741299d9204a2980c12906e63b26764998c9fdf1b743708e10863b0bf418e4edb9f4a3f1c1388f049daf08fc9b14ec98bde3b2431d862d1db53b262f685ef1d923b42589c70b1f8d2c462f685f3050e090410147a98d3a1a9ca0b96b482571a942f686950be2110c24f83f6825317b476685ef1dae1a9c34a85f3025204ac9358d790f520f341b78367162208149d147a98f521a9c095926b1af217b476685ef1dae1d6c2f9874505ca0b841018c3916220ce4a108d208f531a9c095926b1af217b476685ef1dae1d343ad85f30f5230e458896a5069d2c461ac837306ce396469087650c5e0bf4a1547a98f5204ac2f68ecd0bde3b5c3a6875b05d64d8c1a783731cb218bc7f347a98bde17b4336812902560dcc2f785ed0cda1d343a283cd0bf31ee4226937c825717bc2f6812b0cda0dcc0f6c74d0eb63cbc1a7412b8bda3b345878b130bde3b5c3ad8b1106b20dcc1b393ef07763964b548d210f021d943178fa103da3f140f780ef1872537ca9f8d7917723b8417e86bb260a0c7c4a7894d0256502447d82df0bf210c43d44b15823a5cd2588c5ed1d9a17bc76b874d0e8a1edc72c862f202d04a62f68ecd162a2c442f78ed70e9a1d6c3a281bb27de04a41df8351069e059c79787b71cb218bca1e9301042a32bc0d58feea6031a74353930126c5) (ReplayFast.packedGroup 6 0x217a096c5ef0be25ffa08ac12b0122037c25f80dd0542072c02380372682042ccda84ef0be617b4a81805900b63d4c7db8f6b1f42045479c81990cc204b4414885d2fa519862f985ed2a065acc1dd8fe68ab3000401a85ed0bde07542fb87ff030e3a6a277c44b1f05072e0958091008e00dc9a085f30bda540c085970503950fde1e884028407016409f41cb825666d402c805b01be3e7c7da81d5097e0374150816f90c604fa095c0ef1f8d02de214939680bf10b49cb40019fe2549c7f885ed0be25ea409585ed0bde17cc05b8001044605bc02f900d039608d4118822b1f7e3ecca8185590406088202fcff1202617b42f896fd00bd07b62f685f31f4e540ca0f405f800207b4115816f016e3fc480996b902560fdc7d885c300bd0fde095816f000207b411880b7044608d4277855900b60d141fb4559adf62c44c398f2689df1a9c2f686950be63e34b6296a887ef17bc2f98221054266d41018f271dde3d0c7869a4324fa5c9a101c5ed0be6080c588972d0cc25ac202fc05f00b6088c2f685f31e523bc4a0f96a904060c54135819f07ed07b60b78001016e3fc480996b902565bd479c81ed2d520ca47f343f7aba25e220f6c05b02563fc4a0f97211f420a8411683451f8a3d4ccda97271e3a20dcbb588251ed6690c2778f0082df000405b8ff120265ae409585ed0be25bf4b7b816f0696507cae78345039607b4b7a8f011bfa53b20f6d6f7283e0d1402d82311f323bbc7ca8f431eb6170c0cd93fa839740341188f9c800302dc7f890132d72562409585ed0be200047fe81cb2dfa05bc77d95cf1ece5e140b28f4c83970004c638ff503da04ac7f890132d723ff4078900d0bda17c4b8d8f35006257a442983f7092a072c77d41ed9fe2404cb5c812b03765aea000cff120265ae409585590256000405b8ff120265ae4ac498c71de607b40b085ed0be22c54018880b27ca0fdc7f890132d7204ac2e1816108de125477c819f2e665f640da8f16962b04ac00085c3016e3fc480996b92b12631c779816106b217b42f896f12dfa05bc1fb8fcb1e323be423784df90164f9479640019fe217b42f88d871fe2404cb5c812b0ab2404c7f896b92b1202dcc6380011de604ac0b0835909be2c5478c8f0510164f947968d851e62624c7b14d85ad7236140b795cf1ed936167998f23094e06d47834b159b0a3fc226fd0131fe25ae4ac480b7318e3bcc09581610bda17c4018880f10a6072cb7e8f04839704ac0cf81ca80033bcc095816106b23fc4b5c803d0bda17c4b5f83f700de020424a96ff1e32202c03293e5119a137c7f98ef91e5a3f2c7b2819f01665f640008f170a462c547a54f2d83365e5a78cc031006600bcc0d8ee69de73ebc1a296d08ab3037cb7196ff01225e9a0f6cff10bda0d2c0958ff120265ae480180f12dea0584ac48ff9008a07b4780802f1bfa4fda0f6cff11b0a404a05bcff1202617b42f881ed016e1564b7e8f008ab7043c41645599fe2404c0f680b70e9a1d143dd812b2e625ae4ac485ed0be20fdc1a584951dee3bec77c8ef3008a1e842e180f10ab2059477380310ab5156677b80451df61d343ac85451dd2148c567855883db1d343ad81ed046a08dc1188fbb1f1e5c24ab941ed9faa08cc1178fc51f425c2cab940b783da04acb988ff120265ae4ac480b71bfa04ac074802f1fe217b41a597c51ff137f60958ff1033e066c79c9a631ed502de0958ff1016e37f40cf819b1e5a698c7af4dfd9fe2404cb5c80b703da04ac074802f2e6256246fe97c51f9902de0f6812b01d200bcb988ff120265ae4ac485ed0be202dc7e78f352d7e0fdc1a5808108de3fd4ae795e91ece206c0cd8f189f9f04ac074802f1fe217b43d0834b0ab60114b6881651e613f2e79995cf1ec902de0f6812b01d200bc3a687450f765cc47f890132d7256240cf8dfd016e1e844c393f6816f02dc7fa41ed82565cc47f890132d7256242f696f51f965bc47e78fd1016e0d2c7fa40b7846e04ac0cf80e9005e3fc402295e9103600bc405882b0bda17cc2f896bf07ee020c23780b3016e001c135812d040607b27e7c12b1fe2404cb5c96f51f965bc40cf80e9005e5cc401e85c31f9e08dcb9998c71fe657a440d90012d7e3c5c0378b152d69631e6fe8ff0ae6704ac0cf8ff120265ae40749733318e37f47f958c7811600bc2f685f12bd2206c6c380b29f9704ac074802f2e623fc480996b90bda17c4b5f83f70696020423795cf2e66022c0cd80b310363f2caf48ff50b863fca7e5cf99046e3f2ac58c24b25153c6605997d901163c64c768f669f2b5bdca0f8f950a460d147a1581b9dde5bdc7794f99846e08c47e796f71f313da65bd8b8308022d9a79bcf6903323cda08ac04902295cde3b6997c9f5f01140218faeae6305840af8fd0ae43088c9b1941eae3f631cb9f56e381e25cc2a76cf6b20063d4cc5894c7a01a5cdc7fc53efb36a5c7a707c1112dc5361e23783f696df66d43a6875b06ad04ae0958f87035e3c7a0d5c5f30be2011c048802b0eb21d6c0d581a7024d18c638f96ea825704ac3188ff12d7e110c2f784a525e217c42f697a916de549c3a687451b0e1ed4b584b6fa006129c7fc48c98d3a1a54cd183c10e4118c609588c91fe269bc7f885ed0be25ea4063869d0d4a37f42648ff90d3a17b434a85ef16e218c45b748c98256)) (q (ReplayFast.packedGroup 6 0x1b24d1f4337807600f477c402d805a0cdca038ee913fa2ad44b289a524da253c4a3940924964ea455197fd2bce692c54f4965805a2ad419b940713fa1dac774825728522aa436f86b5260a53344a78785121e4ecc551402d94c63d2419b940713fa07bc0168a4b006e00ec7a58972805b27fc4d28f491e9a2a2c0668a2b066e501c4fe89650f3e3ba4016889127522a8c7a7d533029a361a7a6c337300601cc03b851f0ad254ca7a5c0af20a93d2658a8a9e9e8b082ca224eef859e4c9a43fc04126f90cde43f8ee9066e253c4a3940924964ea47a48aa290ff3ba419b894724964ea419b894724963bbc54f98fd15450cde19b887f0d8658ac5574eef9dd22abcccf8aa890ff2abc19b8ee9134a50a4cb48aa8866f21fc19b8a6393fe269243fc3371dde00dc01d8a631382095cca74337866e2ad21bcc6d5006e00f41bc4337962a3bbc19b8a9e86f3117c2c684a0866f3ba4557887f1e8a1d9401c803b13fa68a419b8aa906b20de27a2c87f007200dc01d81ef12e643c48a4904f033e06a48b2487f9e8a21fc4b94f4587563d0e0f789fc90ff0eac4fe83a3155e28ac52583a30eca1b5443f8f43002a004c01d858d1526065c0c2914c9e8700dc00a8013007600f4250905308be06740cb914a90ff00e401d887f1526163487a4eef956a01dc03a8aaf162a2a7c7a186bd0eca3ba43bf8965054200b47a2895d12b65024484890f11f63bbc7a48aa30ce61b94317940d329a674c3d199f12fa62aa40b1885d0e1e608c3864f49abce087c3cd99390c56659c4d2953913f93d1677498a70b6a299a777c7651dd21dfc3d294990c563bba7a1c973162a2a7c35e8ee91526114c7a18a2b24be4e9406683a7074a05ec54589a513fa1c4cc3380af03de219c34482789e872a4c4b9845312ca3ba41508039006e00b400a8013070606140cb857911c6239c9ac88bd10da21344af999f155250a44d280af347a094423e81a104ee409c13c80f102b252ba79fc04128f93ce698f924e9e6b00dc01e907b245611cc91e4f29a4b63c9e93998a69e470ba49934f1f8e6a4e3278ec1ef20a93c6e37594cc9e3318cc57948118ec60c5c4084f178bce4fb2787c1ef07313c3628596469e031b04a454efba8b615da43fc18510fd3be63b894e49def09ac1d84ef3a056439c0cd90dc9de3057c87e4a35946a2c545214eefabce2a8a774d53515793b963b196808163022407080b134853a6e507936e9bfb179c9af886728812dbe01d803d0da22dba6c3d5e7043e1ecc1a64d85a84e54e25b7d9030c121dc433a44db8f3a001418184da962b1dd4a73433586060d9c19a49ff875a095c36b97189193012c024875d0e9e0d5a459c04b008e1ab435082cc90c703e4c9a45e181f6178242fc23f0882187c33848578876682a330c18f062661a22f0c43d097614022eec02f007e5b7a2c3c70b086e52122acc0e72f9d0e76ab880052ef908460a996d883574fa40e04115862e441a02cc0591ea90176224941680b35ad408a805900ba0e74a9f81ab0bc2691a0d5c05900ba0e7401b86a70d2a0ef41e082972dee06ac108439d80ba0454c10848f2ec201641e082119f82039478d411580b2017408a96b5042200dc0d541cb830a32f208ad6b500b201740e5811504230f04b888f0f01ce3ef20e5d6f700b2017406f86a7003e0ef41e0867c80b3013c02c8f7d01ce03cc7858b6f1ee9016602e8059009e604c7c0405980ba016408a81b8824f12dc096405980b2013c02e801f2e0a3e0202cc04f1eb2044402e87590eb617b42f98f7d01ce03cc7858f75022a5d84a81812704d6072c0278f71336a3dcc02c83152afe581c42b41cbad5e5ad208ac0370be617c4a8a405d9e0a017407580e11e1e013c0d78f7480bb5ad478280e1009e0174cda83c11e150176b5a811509de0e740e5935d009e016402e805b000215641e08f7f1ee65cd47bd83d10a46101cbd988b3001a08422acd6b5009e0f047a041cb8e9a1d640e58544822b3c1407580ed009e3df408a8fbc873b3c140769007073a037c22485590b0e141446496b48b0f161c78280eb01c212fc7874587822a15660278f86873b3c140278559073a178c2ee8f808ab33c14076874d0eb215642a285a5025a401a2accf05009e15642c3885f0cc23d042f08f4e90bf3dfc2f0900a8cc3170407580e1009e016402e80010cc23c2c7ba8f7b09de66d41e885232e6a27fc20346618bc2404a2c3cf05073b03ac07080ed009e0e722accf0501d60384076804f26ba0e767be8f1727de3ef20e5c43d2d9904ae0ba9a58822b0f04b5a404f80ba000407480e30256013cb7f8ee509de66d47808ef1022a3bdc1e88611073a3ba40da8eeb0222072c2ac840710765b522acc1151dee147c2918efb0bae1124b0f41cb809e03a41ce8ee900ba5bfc0718ee5025666d477884ef1e02045477b86110ab200041e8804701be3b9c2c385231df611240e54587af6220622acc0010bda17bc01d8af30bee3bba1cec04f01d2038c0db8ee4809f013cb7181b7009e04ac5b796e2809f038c0278f1e83974f2cb5a4115897604b2027c04f0e9a0474095875b336a0d5a027c047006e02449a0812b336a13bc2f985ed2a06013c06f875b039612fc06e82a1073a045409681490216000435287590bde3cfc7a18f451e925fccb8281d507a2083c6a985870ab2) (q (ReplayFast.packedGroup 6 0x5f9451d83a1240512ae038807708e201842378501002600b406e803b099e0a8c2558f971f36426c8d486b705560ab49c5995f123d12ae01c911912da0c5c8fc920d0cee00dc1de898b20e6067c8c942a38d6e25b43e0876b260a133c35b86ef08a201c403b847100c211bc2808691002600b406e801700ea253c4a388c7121e1c44386862b134a12ac78a83fb32be641c15182212141269626786b705560a947f6995e8d5b1ab424e499b85a66142030c0610b7a2af24b6c471142a01845108071003201dc4cd896d141226945019643271e14144fc841b14221354200922e934b01842dd8a20933701843cb8a2092db01842d68a2092d760ec931467792d61a4458a802d00e2004c00b803b007a01d403b896d234e481c3cb96830cee4e3c90287fb242a088437f85f7238e03744f082af217125ae1d5896a932f0ac478c49738eda54824b6c6910ede2c5403a8077287e4e3c338940e92d725cc3489313145625ac4b6869092fb18ec913496d8b6e2a4a4b5c691262600e401b8015002600ec2b98185032e27f48a690e320860c5c0cf9155077a451a3eac1ef1e951a460308abc8a730014b20447180c25a0c55e42b18c7618bc58241158f8a1a42039c6c90e49019e35f8dfc80c325b415880730e5201841d686d72e32096c51f83b3162a2bf40338e590d661a8c126989f059e0cd450c86ed06f2249c3be8785112e53fc5844073934a25b40338335022a14e4158807303de11c229cca1505a6265a08ac06705620cd4038802d00ea0be408a91d90746271c4f9411580e2019c016807505f2018401c803b022a26f48d090fb062e0dcc8ea411592da019c158833500e601c4016807505f200ec823407380e200b403a82f9162a00e401b803b15ee26d450682d3234243ec82d831723b247541de897d033e45c2030c2b100c20e8c03986d7151501ce03082b100ea019c03b8b150f3e19dc1d1807300e200b417c8115153e18ec8eb4115822a0ac2039c2b100c201cc08ad56102f6019c4b686ed005a14e40ca8acb33362b6a039c2b1059e1f54030896d0dda00b4169956102f614e40ca89ab333626ba030c2b10efe0cd44b6807300c20b3c16987d513360de44cb40738efe019c4b68a3b06f22852030c2b1162a1dfc19a896d00e601841d68115146a0de4506411580ea019c03b82b1162a1e7c33b877f12da1bb401c87650d6618ecb13870f2cba0ecc49189f3115204542fd406180ce25b4039802d00e201d417c896b1dd201844cd496b80ea019c03b82b1162a1e7c33b896d00e625ac51a8a0d0766658a4b5c03b0c76589c8cf83b303de27ca3f9c19d22a1019e03382b180e62ad2033c2b100ce25b40398037345211c41389063074625ac0f787f3146925ae4b6803713e61fce1d9906888e300ec8d383a3007625b48d583b314550ac603982b115690de617e95b085630cd4033803b162a0ac48d38f43153d0ac64b686ed00ce093c19a8b1500e60e8c1bc8a0d146a0eccb1e82fd112e56c443a877f0f0a0ac457e8f4515e50de63e1896d0dda019c1278335074600dc01d803d0d7e0de44e687f303de37f482a847123591fce4b6824f0dda25ac4f987f331310de601680170026019c13587c312da1bb412783350d920e8c13487c906f227444b589f3261a28124e8c6bf006e00ec01e81ef1bfa46847d2844f2d2612724e6c96d049e1bb44fb8a2728821fce1d987f310cd019e01b803b00ce24744d249b78d92246e3b787e480cf01cc4db89c10d9a246c0338b16923701cc01b803b139a246c52149cd8efe25b403995b105fa0ea450e49b7875a26da4e3c96d07661bb43fb895924ca249c4fe49b7b4521b244b686ed132e0e8c4cd83b304a60bf449395b1112e1dfc3c28875137a50cc4db47d5875a627a394c76f2a8101ce01689d50faa3d6c39489cd00e61b7c4e882d32bd618ac4e3803b007a630a4e8c7290faa267c4d249cd8ec21da45318a9e938f27f4c1e8a9e933f00dc01d825b07425a6a394c0730faa25b401d8a4b0e524d1c4fe89a512e649b4c1d99c692db00b44ea47d580e61ad401689d514561f461d987d4819b136491d4073955200b401d803d0fa20cd4039940b0d8e18247ac89fd155e27544d2860d0c562a8c93686ed34fd01ce01689d50fa2269419a8a9f049e1bb406687c300e601c403a8077288e4b244a79409133e02bc238925d12d9267ea23894f10da033412786c11e8609e23e8c335019a1b044e887d11ece562c01b803b133d1f464e880cd005a271c3b586cd0d8200dc01d891b05e2273414c82fd049a66fa066c0cd066a2aa44d287d113a300b401b803b13aa0ecc4cfc91b14551f464cf802d0fa21aec4fe89d5153e3d64551936b12b249947af934714551f464fe876b0fa252f44e847d18fa21dfc5334f658de26242545c25b2e31299e4cf8067155d1f561299510819b0cd47b286c3005a03344f399531cb103367b5802d006e00f44fe926d128e492c4ea8a4b0faa64345158a67019a51945454f6b8ec61dac50c4f678ed627f27b2caa90fa2019c3658a4a93a300b401b803d11824cb44e786eb321a27427afc3b3124d3d6e01c803b000a0e7c9424f59807600f4d0e499f8d961b344cf4f53acda4e327a6c3730f793d260a6834c9df300141be87b69dd3270458a89b494c700ec01e86d10c1927fe36f870e92cb) (ReplayFast.packedGroup 6 0x2af600992c08057004c01540858026021255ac01325552abe3768a7c88db02842364aa9a8da15da380c7010df20882551d53519092a7eb9d87e49527004c22493ba9517055409f49158d7e2452510c005144102de02280b68563057c15842118222084253fc0452311003e3b2800e94fb1e1cc194a798f8a6a3253ac76b337529ce35f97368647549c19145a7899e169a538c7cf29c1156601f855894cf09446c24a63877650821f0c6ed07c10fde21383f690c70ae44314a5b844a5f4a52bc7972fdd14561818a74882714542094a558dbe31f2525c0e13485145e18785168673001419c433f800a0cfa19dc0050675290e00295d4947f0b9410a82c294770bc41d09856946b0014a4f49158ece2452515c7c73135289e36798b894430c0cb864a1d800a569a50cc6a1336d071e3e281c6942b1d9cb184a11a54256fa506c7c131b528263e19896940b1db4a154a038f8a63620fec6c703f90486225812093fb00d4bb849f9800a58da4fbc6b7300927ce009844d04924f8a05bc0f1016d27b6239896c870f201493282fd2a1a1a041c349eba4a625723e9d99f0fa658ba4f3c76f00d60134024806f0e821d1ccd749e38d261a6426449e18e821d1c2a249d582c2057c3d3433d800a0cf246cc8d90aa9274600995b926e5273e00992f32701273632c9140938f0244bd149c180265e4a26fc02f09bd26f6071971e9377056c0cf99ab25d5100e82f907b0f4241da005c8251162032c0058402936b10bc01a80f102be202a191c171088a15c42b487b10f5a1eccbe383232b4a1454bea489f827e227c1da49afb04202fc148809693571e740a68544934b1004acd467580fa01ec33a49078c26241c254499f869a54b41a8499781b61c0ca5049938ec638d24c5c7630ed633da4b6c0e91e592046217843724390e760b8839c8d231acc3c1854b343119de28592fe8c171b8448788c7099e545a2d3c4510dc212a22adc3632e9a050a255c2ab0552472223ad0ab21460a9c85d447189b24fcc9bf88eb33d50c8635c824f05a609d218ece4f03de1db435f82fd04a20c74a9c997d11ee240494f8871071a09e40ce8b8a863b11c472786bf1cc62afca86805184a20bf40f7876d0d7e253c4a68947281221b4440929f24ba09d40288279063a0c841c68433046606740ad855a88e318ac12882fd1c9e07bc3b6831504d604a43e484710ef64c0436486f10e420b3c17a9441041221ac43391a711024a7c3bb8321071a2e2c0ce905488e318ac3b7940e866f06141c64335a212067c83143198046009c0cb42b183364baa151c0fb2bb90a7621883e480ef00ccab1407582ae0502038c4d9099e3502030c261058900f636b829505360774102403b802602149e582490f6d00e60098107112a4f2c3db40378d8e197c40b402d80260124a0040198d961bc427986570e3d004e19a8012802f1a4c351829c802b21b44a787d880270a8c348896d0cee00b401c803b002a4e3c0388017006e004c4f689cf13c61ad400c89eb0f02447c40891ba802f00ec01e860b30861822009c071002e01d40168691271e0884030801280e31a449c78471002e00f403a80770ce219d419b847480c3486415791d0806f1a449c78015054611c44cb803700322c243168afc80331a440308471003100de52b862d14a9004e0098071005a018406e90bd002e01d40168691271e0884009807100c203744b680390076429484e9083054e0c5c85690b7077642c200ac471002a12ac57b8691271e0ac472c82a314b6018400cc071006e00f403b96970d261a8425184a10ba6141200ac4710cee2c342558af70d76005c009801500c2006453e869106324e3c582898b0b4e2b2a4c5c96d0ed669a449a431988e212ac57b801700260054030801914fa00b44f386ef00e201dc282831889570a8c2388a5b0d2201d403b938f16dd0c6601e8037054611c452d8677161a1f0401689e712da68cc0f789bb133e1b6451d849d04a6113c96442a380c20a8c2388a7900e201dc23785010d2201d49c78a73063212ac53f86750c663cd2255c4710d224e3c19b8017007a11d63c593bd31d50cde01d803d00ea01dc19b86d30cea182218cc061054629cc2388a7900e201dc237850100ea19c4538862d1e690a8e038807708e201842378501005a00dc01d80750546279c267831905f248a44c94319805a11c415189e7099e1b8433b89ed0d821144038807700c211bc280869112da005c01d807508ea546c4a788c7121e12a438683fb0c560c64c83822113c618448cd4475807a488a18cc02d007600f431585f731950a8e0388471005a01d425582f900ee0184237850113560c6423a82a313162692151c4ab08e219dc4dd82a3138126ae348896d08e219dc26784cd161a2ba43b585a70b422b2ca2f8ada934b01c403b847100c211bc28086910cee479c2d685b70b21262e01d82ab04e246a223ac03720ae0aac832431980e211c4016807509560be4377845100ee01842378501002603744b68677007200dc01d803d2182407c84d907d215212b423a82710632230ca6b89c0895712ac238898b099a2ba42d68690931711c4038807700c211bc2808013005a037486484ab08e219dc58686c112da1dac3e0807100ee0184237850113160ab4802995f128e4c124c5c4710cee2c34360807100ee0184237850112da)))) (q (q (ReplayFast.packedGroup 6 0x26864db86c9134126764af9559350639643fb9a2919ee26cc713889903e2355cb428b868fef257caa9895f2ab226a44a8936b25661fd43fb872b0cf21bb4982899c9353257cd418951135a26cc95987f50fee1cac33c86ed260a26c44d48e1326f63a324d9c95f2aa514963c68f650caa0fec3da85470a4926c66568c7b24ea326a4d6c95f0fee257c4a88679135a55343fa49ad92be4dac72a49a98dda19547239275286e673a4cec99d1db1268e6a98185168258f459449a18f1a195497e83bb276126767488cb126f6385a4cccefb07161cdca4d499187464cea4b4c1852899258e37a86c90e3d254e11c98ce91ff1f2437886c90d5d221693e978c8cb3085c32c941290df693c574486b8896141a426c14d248e087c37e9551082e3cd406c9964802b1b0400a926288f302bc45e886d2a8a11e2425c5c5320a1c32424d3f3030a60da423c1cf039a02123b6c18534620e3232fc2d324dd17f63e29a2a87bb11741ee459f8186031400f9542870b00bc0198035006243d4814849521e5068e550859f0eda068c1d0839f006a00bc019803106e61e4418585832d460d4495290f5205243cc24a859a834728a4550876d0cbe0ea455981a312d21dacc7c884283472a843b685fd0cbe0ea455980330062068c1c289fb0de71dacc414385805e00d401882fb070a0dcc3c88351254a443481684952215068e017803103462124423884d281222044a98a891086282ca9586f30e624c14c1786b514251bce01780311095197e3b683b11566197c4cc89630bd200cc01a9667136621ac4e192bb0f161bcc4c889b90d6a1f64b2185b7129e268453c89ac90d700d40199667136660bcca389b913521af635a956d34a5197e32f868904a2093c4e592bb148a1e142b5465f8d8600bc01986bc8bfb2a843b6802f006617f41d4865f14c2267451286c310d5197e0178033006a21bc55986c12cce1f644a788bd10da11e47cb847f09961a3c13c89b31342197c363937890df21bc017803315da290458589bf04a21adc580935b04f121be0178033006a1b043ec894f117a21b423f868f04f226c458089b890d7094435eca530fb117f6550876d10d61af42cd85fc90871dac42146bd95da281c4378a308bfb2a843b6886b0d7a0ec447f88850bfa268ca018b0a91ff00ccc1688ff052646e247fc02f006600d4829860320d51af61d882f10d9a1af4c1788848d7b00bc01a86bd134623fc45488bf129a11e47cb9447099666a45414885910a28ca4d1ca890d7a3e7450d488595fe282c437c76b2a362214421486b806600c453089f51f3228923b6c02f00661ca41d583a31522268c4b29a3f29521ac43b68a9704a209e4435886f115222fc53b8a491f2e27c253bc035140e497457149f1960227c42da8a76952f28945188a390bfa28ca4d1c7e11345299632f871e934700bc0198035152e29244b889a313f628a495186c504a222a47ce9263153a21bc45f8b0108f24e7c55384cb15b22992587c5472a652a46394876f28de27ec548802f006225c44d18a2904a2061417e884a8bfb17f4b268b01805e00d47cf4ad98cbe4de2544c033006a1aec7c74a6f8f161ee252cc4430a01294ec1d827893e300bc01a8a5915b21b14aae49838626119a2fec6b30bf917fe49a934528c9167e55085ff0b3e2aca45dc0ff05f1167e2cf85ad1575167e45d859f14c90fbe3b8865f339a0fbc57485651f29167e55086e50f0a167c9c88a90917722ec54e8aa10dca1e14556877113061004a32895d12122654309498393062a224cac62b281d260e2ae878f0ee24f9a4bdc20b0b0522ee55085ff11762aca4b7c7b3079923f61b983c4917700cc01a9666908700cc01899848bff2ab447e8a910bfe25bc394802f006a268c4b88a9d0d8a4ab4aae83a3116e28a49bf929f04a224da2ffc729300617fc35e86bf133917fe39489a312de23f445d83ab074625c45488033006a4a8c4548f9d0bfe210c4f848bb92de23f44db8a91005e00d4aae88bb154e22a42fe496fb006292247ec72930061dbc018858b0b4252a4b1a8965347e49c435883a30eda25bc51289f514a63e8452c476d806600c44ca89b313321db417e88fd1f3925be018896f14de28a450f8b0f1f422c024b7c031130625bc4b4897b1f4318b417e8a7294df1b943e185e9006628a4128926310d6219c454935f08a229bc7ce85fd142529be2cf8a6e8bfb00cc01a862d0bf93e7e26c84789f3b00cc01a876d0bfd3e6e39e838c90871cc4397802f006206140d196c710853e663b582fd31053e5e017803522f13e561c087bc9f1f1da42ff4f8d82aa2a2cba692cc9f0703bc10842038222207c41882032e7d23163c484010dce115428588c50951004e00995a29eff004c9e64f6b80264f3a788c0131e213d9e00998f49eb7004cbe54f59802649ea379c0130de5181600986049e97004cd1b4f45802654727a1c01333713cd600995b89e5b004c9d34f198026647a78ac0133109181e00986069dd3004c9f84dfd80264f72183c013060d361600993ca9a83004cb3a489580262252642c0132d1d31f6009972296df004ca2b4b17802651d258ac01328b12c3600994529613004c9844b0580264ffa57ec01327c524660098918927b004c49e4af780264f02579c01324912ba600993c888cf004c2334adb80264d2a565c01325a1) (q (ReplayFast.packedGroup 6 0x628c6a640719a76162ca378071280a34aa425c4d9109521261298848945b06e406d85be9257170c8ae492989b269520bcc1cd02f11ac68bb91fb0b8647e22e7c6df33a90dfe128884886c3697c1b985bb0f1e1dec1d583a30e521dbc9d8949d0f7215841b08ac1063a2d047cb43618f1e4ec4315892b0d6211bc3bd83ab06ea1ca43b783612632302c6778e3f05ae38ec2d8997885af0bf416b43618f1e1dbc3dc85612762527449586b108de1dec1d583a306ea1ca41b08c0f19ea2e1455580af06fe2c5c1e59569039e021433382451e3a39221bfccf505fa16c477d43618f1e1dbc3dc85610ef60eacab885472762527435884d91f42173c358846f0f1e0dd43b7879f029a16e47a784fd06fe47e488c9139236608bc086831706c1173e315963f1252201c26c8b170b9e0f2a495c6b10f1e1dec1d183750e521dbc6798bdf1aaa28b45a685a91a9e13644958c5706e64ec4a4e87b90c56151c2b0963f162e24a41e588070b9f06ec2e74cf38b761dec1d18d5a8d631ca43588cf316420dd45c286b90ede600c5bf9533281e16e42a3862b13962d9a679cb570d6316c46798f9d34be1dec1d186b11a55132622d86fb09913e86024804b06993d3e3c78373281e05344ce8667133d3bee7198c8730a60ecc1f08efa99e71dec1d583a319761dec1d585bb19921dec1d5876f28de33b467d818525263e3c6228f4f19e53e7e2fe88e286ff1dec1d587290412592c1bf93b09f2f199c7cb4f9d8daa1dec1d187290ede1f24a998373281e0534990855f0ac25ad41a6830f061a012c11f8adb1f2e021410f861d0ca2073c357941504d2646cb4a4f9b809608fc0424f99962e0f2a7cbc085039e1e3c0a69415162e267a7cac2c3068a06e27c7cad912b24ea2723c78d2761385e90a964b234d0e260c2982b071137f645e934f100e2a0a698d29d350534a6132831c97e7510c2c94bf18a16301a5b6c4d9099a2dca4dbcba316b6133c5b648fd8bbe15a2358c2fd0d611dee3b7940f11fa1dbc3f28693255a0dd4124877b0ce21e34c6a89b68ef723f439483750ef62fb603e808305f12f9e038954b1ae501c60388d3109aa34a25eed15122ba1c2c8b1431d99f6305418e8d5a8ef74ab41ba876f2a661e441b9940f293a1dec0248aa6918b00d4019802f20a11ac646283750ede503ccbc86b0963b0614ccd42d784a21e7c0f78a67248a54e45398a0505ae4a7c480815b071a21c41b18279111220acae346b18ede164c3f186b11b3218ac3c882510f3e36540f78a67248a54e45398a0505ae0b6494f890102b60e34438836304f25f7444449b786e61dea462c9b70e520dd45f98bef0ede54cca0785470c562c744628bf917ba2fb42da872906ea2fcc5f786df17ce13542d88beb34a617fc4ae8bf1121e2d0438686b318192f7636f818533362b645f588ed0b72675c5f348c5a71e5a5c5f886ff17ce13542db85bb17da23145f549b78e5226dc5ee4d87837617225a0c37313392ca635f9488961706143fb4affaefe5e040cb4ae3810601fc2b44aa184a21b1408a464d8bee10cc32643758d9226843b795330f220dcca07837515c6267c0248aa095c711341b9936f285a04146fe8175069a012c7b34ad9a4ca4d3c0c298310aee1a3c7cd4aa98cfe1cbc2ba4aa7869a361c11f867095431e441b9949d0ede503ca9989a106ea2a74a169415133e0bdc0a3803a953b07340e78f6694c305945304a9783a22a461d5880294c3564c96e8a609507114c35b84d913f615e253bc4fb09f22ad43de871d07950e2e12983b3071525262e589490fb12986181836d067926a631695388a431e0c98e88fb2a62184c29087a284cb4d94132931319f50c4e1d1859332d5063e189818f072d22a63b288a911f617ec3d281e506b20ce2132c3a3255a0e8c53082648ef726a41e24265a68e4a649898e392626099428581f11c5509969898e4f14ee07bc1328a770d7e07bc2f3931307464d9cab0925f049a05ec5418c8d0ef615dc471886d140609d4c908dde8ef739743bd922695071f9c94c859284cb0c5498983a31322367c5c59367015e099404a8207209d29de9898c149257093c4954a618ede54f43f24a53b11e25723bcc78b28324e3c3bc87b6948b0204a754a33848a092c19e4a318d8259149f94a2bacda694a514c6e50ad5289617e8f16943721bca0a4a0b8a960f8c31989f084bf087c12f4295848e090c14a482f821e20ba141c1010506025cbe84a0783924fa45454893830a0bf4c188893316d27ee2e5819b31a527d62299a5693e303c43d387a313aa536a4e5c6e109aa212a341c6870d0665ba4e1c111031126fe2f687710ebd26e60f887870f0a388a3fbd4bf0fed26de185876f25191cae3958735155126ce47188e7277228aa2c3c6d3102d05be1818338801308d42c34007844e57e441180c9000e00240b749b182e25e6a12fc6fb2b1a105406d82cd04c6097c79a802b029255424d1c3b3118126763c686510ee21eda3fbc7f7242d12ee21e84bb3011266629885be871306141c447f78fee26743b7895f350626644d189b10daa5a346aa49b18b8226b62b9859293531dbc9d887b913e60f1a4d1c95f35061fdc4ce87291332170444c85730712061494499df2c7a2d0a1c4c95f11320e224ccc72912be4dac44c89b734520e8c4d08d5313460e261c4873d1331) (ReplayFast.packedGroup 6 0x27b68a8905b13da478a822c04b010908360ea820ca05b40b491e842d245d40b621b84292469407e07080ed21514036806909101c2411280dd01f205a03b4073901aa05b41240709092a03f03a407880e3203d3be63c88ef8a057057c0a990d4a04f011c07a8084a03b45b4a4190a89d6b18cc75a500d81d2038c80e500b889a15ba801c6b50ec656a2800c6970d52127a7f9c6fd31a93f3e0ac8fce9fe30394849443b809a10ec0424fed82b2070261ac63b0c5a30d27e8c0e501d6406a7e7c15d02a2448a7e6c0cb103e61527e5c15302c2435a02fc04500bd3f1621c97069f7f040428349b5905626d27dec1111f190036006820c8da71b4c3b892809f6b50441748a0e9f6705ac2b74fb1806a52aa564c52315913e763ab874b06a13dfe0ba979a9e9f20c4b934f27885e4fe278ec6950d4a127278bc4a72ece209c1fb481b81da2004407881f10365e3426680b281830a240604efb9df63c5c11a822723893c5e77d91bd0456474a77dc229046e08cc8e04ef383824fac0644e47822e6642444c23731d1000e1179751110e222441880032e3a04fa707ccbd1a120ecc62343eb82a20facb934dd5aa0200aa6a8ce5909b213546c54983a91a29c4b3989829a630eb4be44d29a48e611ca5b802930dd281617e8a6733062812523ca471de5001e154800697e3066c0cc903497bf055cac84bcda15e129c8f24b29a04a129c8374b0fa10a129c88a4aa7845e08cc8d047f38fe6416a53bd2b1035a267a46ec54b11ba68d2397c6c3049e1f0422a86ef14ee245c471894f26c21cbca894a778e721cb497f4a1189aa1b8422a84a927564c1a504c76334a127d607190b4927b1bac36082510ad61f643998a09129d24962859495346918163b8860491ef29dc27c84fb127a2ad417a83ca91333dac53844778d6e243c45e847734261c32449c0050bde1e6caec487784a22552438c6c32b5d20263e284d908a61c44490934f340a244a3bdc0471efd1dce0ee82008e5310d47074603846e00c40ad95e88a0305740b0816321c910162539767104e101223dc48b0202110c0b697c130425be4042802303f65ada23cc10108865e72223c1070e3a112c280427d83b64bbc02584470c064b7413e8adb2ef10dee0ba856886eb1f04c9d43618b8a27c42e442d79e4e675a051c07f06f501c61b980710f1652743b787b925760d841ba87292d2e1a4cd1f85d1254215a403f81751ba901c6438837306c21dec1d583a30e521dbc0388cbb140233ec6758bcd0f0e1ae405183b3188a54cc3c8940f293a18ac7ce8569271a05d44ae9415121e0b3c4ff40a38ef60eac59e836119d60e8c65d876f242e2394676946f33ba332426c8b0f1a6101c63bd83ab0e5201c42fa8d2901460d843948c070f0e1dec1d18bdf0bea0dcc1ba876f2a66503c22682d70ad205ac1bc8aa717810b5e1b0872908f22fc416b44798e521dbca3b8be906c2301c3c3877b07462f7c17e8b210f863c5c47099db05af168c60440a38e521dec1d580710bea34a4438837306c20e8c0518d4b05ae23dc9259a5285af54e44d4862b1c8e354a051c07110e20dcc3c886b30ede4ec431582d680e321c41b983610ef60e8c394876f00e22d345908b7b17022e2c35c82512952267436f8b830bd2028c5bf94770b162d5c5be850b0bfa114c3b940a386c22dec1b9876f0b82694c4ae9533281e242422685690c5605aca6e887680e321c41b983610ef60e8c394876f0146352c5ef8d5b1aa21e1c35c86df295226746a9807108f235344fa850b1a56600c22d8d4f34a6619ca64999b124a1a3c43388eb123e0fec23d84cb101218ac32f8c5710971c0cd2248098f7a4cac2a381e50b92066c13c447b8b8a51cc3864479a9521b3c36f86b928de162c6958d4f015e1364d29895d117a243c23c868f08f5028e43883610e521dbca99940f0a8e18ac0518c0d180e3054a548f4f181251bc2c58be918161adc42540a38ede503ca9982fd10e20d843bd83ab07461ca412880a31c56202471c9585030a3c72404c31d29521b3c128844d2ae251bc2c58d9f142239149508569015e3bec26c80c502ea225c818904903320e32051c76f281e54cc1b983610e52028c71094a9133a388c3c283ed1c3a51bc2c58d8f1422387c95080af09b2031483943ed84a20bf40c2838d11324d6444940a384a21dbca079533089a1e4417e837306c21dec1d583750e521f24404980328de1b542b4807f00d657140ba816b19e638bc4ce83ed349e505479a899f069a605415c82bb08c2098cc0780a29013094435c876f281e18aca99854705fa33cc4048d951b2252a42c58d93139616d46c0480985fa094467986b90ede503c3159533089a151c1b9884b1f4220247d885a316513ec67168c811f3b159458b932290130ecc4044f978b1652a2594d5330a8e1dbca07862b0d72212c226879106e60d842b4807f02ea05ac71d94a9133a0f2c4cf834d057216040dc484b8dbe212a438c37306c21dec1d583750e521dbc7cb8b851c4a33d46078e5d0f22503c17e82510c5621c472494a9133a39446798e3328de162c6cc8e3f321224062da8dd890e3094417e86bf03de2ca45399539253e24041c68871033a09e27cbc77b07460dd46aa4f4f8dbe2c7278ec38d297e226277dc31d1c8a136423c4cf3830a0e349df890a80e31b7c6a58d3b00e2))) (q (ReplayFast.packedGroup 6 0x43942dc938883eb60a4c56816b0bea44f40fa810d10b65b528e0c5b90e0e46f48e094a9315a4e2487951c1af06147c8e084a50796069444251c1a37a1c1c9c483cb237f05d4c1490e4910b41e488e90cf227a221440c50859fa2645c84251bd83525052842d197210a47b28dbcf9b21e5427607d93249fbb1f241d3909d032d18063008fdca3631d2499043918f9e0e4287fcfed0382057c87f51ad903220c44278fec938702344e1504da13256f482647ab8f92048c04997eb074e065a2b6c44d0f5615b27c6d11d23fe47b489e91612372043c18b8f8ca3530a1442c51a3869a3e6ca075123a246433a8cfd1192e4a44e222ed4a9088a11741fc47038e0665b4c0e519b886e192a47cc8f90bf50afe15f92d6a3271a4c34d82c4a3231e1c3f8936d0a55278e22d89e30931462ec0b9104a22f056487f45878b0e4642838c78706f1161e88b819f20e107ee0fd8586a3134ccc388508d8d661ae46064fc39f863f041ce5081a102408c0ce908ca30b00840f0867ca2f3465c83c819b22c14596b6b960aa2871134b4e866ca25f113495c50e3a1b245c286dc4490bc657ea61ac0e701e642ba522cc35181921fe2248a4481db03ac07691e8905b21fc416912ea03f03ac80f4335866a45ea821d16521ad2fc6a188bf12086438a806d03b033e436a7e8cfd1201943a69509324a10b421489e50df82b2054c86d504982b2057c880503fa2c244740ce9078a06340c486f903f228540c6824903f033640c2824d04921d145b6224849aa20f54d411049bb9376441a8b2d07b033e43f24ddc5ad1375458e07180e9204944d63a295c50f6d424e89a83c68a9f4e3c2a79092a2bb067c82d5135b4820f2a4ddcae3271e26ec0d99134a13b54fc0915073a3260a96839819f223102de05b93f7054a42724ddc5ad1375117624d86d52952127c22e83f4937726ec38392a10b7a4c928a7d9ab23710a1636c82850d5d44fe0c6896ca13705440ad912e9eff116cc0e49bb8ace1e2c95098ab137616dc958913f213601c43fd8f7f156a11148a74f7f8ace01c42b3878b0ff616548ae8f7f3111407680e91eea1cb165487950bba1ae2f7485d819921c945762b3878b0ff606e40b58569088a52748a7c595311144fe4dd85670f162b8c9c787fb0946111489f8568962b1d143ad875916293f460778fd0a29b0674831514ba71e424a8a4c6d90535410e0cf9042a27f05ac0bb90928e1744fc895870b227140768e1861123c93fc680e8ff0a28b3e6c1a65141862e0faa003c0e5000d44d61b99092a26716448795123ab7a41e24ddc5ad0ace448c4dd92a8a24726ec2ec856700e216dc890c591242500ee07f803aa0f7416c83d870b20e5424ea9a9092a2172ed491e50fda1fa43ea4ddc9bb220f16b42b34a45948a15ba87ed11f0e1644624ddc9bb0f1643f40b885d1274615a4a4e859aa1fb26ec3c587cb21e142160a99079210a433a87ac233273143ce91d91ed0e16490a878d0130739439e58483b09dd70a34c454a77b252465a4ddc78b0e0e16f495885b70b5a13f457192a114ee439c17c828d050e0eb41dd8591137646448a290ed209606744db49bb8e0e13f477589b720e2445c8fb89bb2361439ea0a8a778b5a1e2c3fd86f915c60ef453b502fa36240bc88b50e5a1f61c2c88f4f25a2ea45bc1198f249e675bbc79950e1a32644640cc915ca1bb3bac8cb50bb97ba435c0cc9118895719740424475895611d485d91dca1b343ec0cc9150a1af4afc8b850d585720d32192c3252971001e0aa80068d5b1a6c3564493aa4e124a864d5e7176943060209134a07f06640cf903ea15342a484050bd8d2a1a9424c44a18d2a1a942504dd5ace6063c6ea50bb855e46fa85bc303067542d6b5194b9069d0c1e183833aa16332dc26c8cbe854b02dc15293f6a053020c814508980fa01e42b6502980fe15b2380c1db0e010a3e14794349fbb40a4844919d0462474a793d0710162431a792d0ed209645d48c89145230a462c0ad80451e4d3bae9d690e1033640ca773cf251dda3f7477381991dd540e681c819f21b142b67b08f80895712ac23a5047846e057c97a4dfb85020a443574db9b3e637eccf984cf1b7140ae3499956976b1c1c5da4b6da056411a4dbc707136e2db426a8b54976b5b845da50ab887e1082824c19d209142a60cf9022a14b0c344e750a384a25bb2850c1dd040d41f635987652c5a59ba7f7c6df1fdd35466a88e40885b05649cc42a5886610b490d426f84de0a94058502f862e47da416c15b10592fde35a86b917ed3b3e35a96772fcd3b1e767914f1d8d150e0188035005e40ba0efc54303be41f231ec3430ebe1a9c31e509da45a109c9105083885210bc8995047a08e434c0aa90e4a05342248414ec5806200cc01790288c7b0b249b146358c7a191431a8ec4a0cb41941178237236d426e2de96f2a1271e5c4cf4811811a3f3205bc0f10386214c42a880f016e204280ec0ef203927d607889f49fe33fc480e502b82b240aa848c15332b207027f8c0f31fe1422611a822d046618048d2508581124bac779885105a65af2841c60120d541f62f9875e8c03088c3008efaa0d708bc11b919e87d300cc2fb843307d141968d1823123f9415e025823b0109414e01f9088a0a306cc2a24fc5846e3f12778c5011de13ad675a8e40a08f056c0ac81512241) (q (ReplayFast.packedGroup 6 0x3ec03b8707075a01c4958888481f707043e48533073a0c94298853501f601dc38383bf075a01c4a548885315a59643068707295262b42a3845d031a161c885418d8e0e35440c695811b71124e129811487eb216c88043258b621c1c03b81c100e20eb444283a307560eec3e485330fbe4b8c3f083bf0a6a03ec2c9832523660fd4249860db4821216bb081b887eb111424283f5056e0c648a044938946127435688b321490c9629885330a5e113489783250dfa18a424282b509250c96124912f304a1e64306875f050e0c92834c6fd315d4136bec95bb149513262cb9178831b13240c684d51b1940ee35a87d0a02b23fc89e488597da028c2b841c180ee0efc07d901500ee070477583bf01f6147c29891410a6a5344bc190cf246648ec2538884838301dc07d83bf0382405629a8533036a59a489e91972476458480a80f1073a29dc10850178b2a29da594c6a10d260a962ca849e838314d403b83bf03725e0c03b83bf01f6690480d85310a6a11bc1dd851f16da0a940e097ad322d07060e0904c854b406c8c681c1054a2c3e587819f16513f4eb1183b09f971ad499b9624966b1ad499a9624948b1dbc2b840fb8e0e01dc22485b9249901de03b8b352a7e1c1c7e58b13089203ecafe85ed0bde17cc03883ab040e405c76d8a449f9703ec03b95270e0e1d1434a85ef1f96450a264c4d903190a9e85f82a70556429a03bc077099205d47e99828a04f10a4202501fa21e41a40ce915a8fe71fcc87d4b35acd203ea354c21706991a5e34b86a90939132603b9415166a60a220cc41909913cb636f877f272118061e88427080d070630081c090b7067c82f47aba2ba43ea300c84f10a220c49f286012fb23cb48454601a06a206481d40779fa601dc07d84490ae205dcbdd83ca80ef01dc07d82b18b62164a03bc14d1fa603ec28f852f0a66407c24a85b10e160104bbd90e505621f243ef87ab28f243f40188151103220dc41880772f760ef40d78083084a0eac30081df100230d442d4077a1fa435c85d884f006201dc07781c085630e7415893d4a03f16c483d802f01f614cc38580411fa6147c87287c90fbe0e7487e8151103220dc81397bb077a06bc21284450756180480f9396a04f147c38590fd103220c4427907b0726435a7f8c22d23753f4e7e580fa8017206400588369f9701c4b344f51808a202c03288a5116a3d4277dc231046e3bec1a0919c9f8741b40cf91109ea30f44af684069e8744540cf906e80ef47a48f780f1086e200403b822b046e46848e191d506520a4cb514f2d909e214441893e52eea0502778c1112da93b0e89f92ea93df3b0c6ba8d1713de3af2701c5311ff536fe368989c966b05dc1e5445d88ba126a4e7cf3506a1026e04d834c93971d3489a49b782b23bc2483c7c531fd068e3cf81a291ff054c0a1465f8d72197a15fc6b5342d089611295868137026c15f470182a2583a333c0fd22c9137e119906a89a705647e544c18bde23fa0fdc66703f5118e11c87008827118c20943018e7a0c02250cfa1139d00e62248038863f1dac18f4475806253a21f5c6e7120d0ebe07484de801303cc00443658f9a3cb20fac7991e85063670184cf1b7d043e8ff911d22c220bc8dc4097812e46a207dc10f2746043c0bb81f5021e0634023855f156a03ec1b2418d821e0ef40c6810f02ee0fac0c6810f06cb1ecc879418d8e0e11244e5914103664212087c10f02e206340fad8290ae21124879418d936e043e1d785b108ea06348df818d08ea07d428f8a77232e44748b090f306ca41240879829038205ac42799d922790636250818d0e0e11247df8483098257ea250c475075e06342d8870709a646fc38381f5031a1284269c449139511d626981af09a606341d781f50b6203f42b0855f0f3e2cd48728f9b08ea48ec88e91ff23da45848678c3502b608ccb9f882311160d8a59ac4d3031a1c1c2dc90da89a706340fa8b3509a6157c2b0902714ee465c879911d23fe0d948248245229e0702269c1f5166a128653b8ff1232e43fc427881f00a648ec88e91ff23da412425080310466134c9cc44c189825d8480a901305092cd6383855f031a272e2dc95fa89434584aca90ce875f670c3e4818d00e25dec1e581750ae20eb4224844529a62164ab4988908c21b54357436581de03c48f342b182e255c41d79716831b0d94158818d02e216c42509133305226de3c7901521e11c2602290c0894306341d5957086cb0ac40c681710a3e126c22296bf0ae21e3c1b242b18e0e0ac42dc84fc8563063422481710a3e15c43c782b106cb1e7c0b881652ae204d418a810b1f860e747a88fd302aa0504119974d06c90ac6a9384a0831b16e40c681af0795063615881f50e1226dc237849b031a1114bdc4709856207d44db82b121e657d40fa846f031a157cb0185610a8e073c1648f9b08ea43cc315923b23da40fc891870913962cd24dbd23b207e26da158c1f50b721c1c8e0909d09fa11bc0c6cfd122c2465c88e91ff20f25eac0c682b0a38311248dec1050a0946cea3c932b088a53cca5c51418a6a06e20fac1f5034e0f2a88ccf9b0589216e88c91b323f2450489c41f58b6207d21f5d82921e507d6bc191bd2ef6470404997eb257a135cbbd97eb04d644748ff91ed237208cc18b81f5034a0fac89e41f5a23a1c1c28f919703ea) (ReplayFast.packedGroup 6 0x338620798f099533b046b98ca920e234525f3c3a9144111b6014846c959717bcac697e1301e2b2c90c41e183c20d32516c4bf03711f66b3e955e8d331dfc73d457f8d3212620c9c1930acd0a561d1927e8383380c0b8856e832737fc5bf8e4500e228b40e081931df61f649508ae30afe2f9c86e89b12f9a126c14a4be7945a1f64670457f9df616542cd857f0d9633846dd8ee731563d2c36585b515c64a843e7966b06222f9c10080371cea1274222970f0ad2008c0b599449ceb5b74b499747037136ee57192a113625f3424e4ce1a5424ddc42c4ccf9e6e3e02516c07114592db6b808f78945b4a84c5581c1145a0014a07830306ee3d9a516c7d91df60ec49544a07a21245ec0cc915692cb1e1c3c28e748fb31f640e0c9650382064c77d80710b2a0d24ab88a76838301c44b285950b7e2b8c95081931df6281c0e08a2d136205c4be69717093528b677d8193202d07062ca8d4f018a070486e81651459281ecf781c11a9d25962da8071140e259471f4a07a2da1e1c70f496592b22014b128e42852b01c494a83490b360314ab890dc84ab50bc8b841c98dbe556a0e0ce9712ca061474c903b193d064e5bf81b51df662ac95081930b7e129412a86f52f0606cc0388be703825eb48c583bb34822db484e9039052a5e340708823103e20d442781c92e4e43b212ace4504aa161e0d9915a852b40cc825905d021a0a54503425584aa064c2df9783254206cc77d817b00e2161c03899ef12cb3a5c916922e84ab01c4bd64193af064a84c5581b3036a3bec2c085b5032a064c2c2825512ca2f9c1788fd323152f9e1e58eb51569095672280712f064a8412a8587afd63f4c8824255a1d25e0c95098ab04aa1b64bf19901088a2ad4849425582f6570c882917d213a40e480d8587075233846678be71b760bf41d9950d128e4a7c1c682550192208c40f8835109e5c9c87681530391070617881c123f11f6677d94248cf319e43ec522f8dbe399473c86b5256d48b63c386df33361fc49148e98a4571ecc77c47ad8f5a0f2a7eec76f0f22024c7ee97eaa4472304933838aa3a71eac8b850d5889a15a204cc09901f206c486a80dc9d2f2e8c73b8e971d813bee2b383731df51a867da8f9b3259085e10b976e8d331a64350871e9d2f35cc74b930f1951469621f85689bff151c4dd85bd0b6e50fc9c78dfe9df7159c0d6837b089a1e4491144df89be3bec8d2822d23a548a635a956ca4471edc3a49686a43b44f48ff91ed1f7a458275dd375076137fe73b8e971bfe3aec90dc789124b100449252199f42273a901c0e12b2147f62698fcf21d507760ee8a42a3f30bc4ce051f788825d747cd4efb846a3bea78ec00107be3c728b3d17521da0c5c8b351e7b412397a8eecddb0a96373a8ebc24304014746686854b19f9468e8d18d8e80f3020403c8504a393355c2a58d4aa38b33ac2a58cf6925724ac8a351bf8116023481251b3811a0b72815d4b725b65d2212cd02b2f1609628d4d02b30c109a63c8912e83c3078415a82689b771ad46dd486b820e1c7443551a38a96366a8ced69309f946361b997f4a2df0d9c19d49eb8c7627aa8b6d9b30fe14596d4d8dbca2bb442c1e141f786ce07dc0b74e7b8f0639ea8adc7912fe1456614483c2a29f1dac17e87f8a1972e1c863c54b16f5425ed068e34923b2474865502381e2084248ed0c70b86425a3b9c52300150a6eb51877306110a5607480e32045096617886cd123a0a6c14a82590409450e3a097eca2831ad435c8b2ea27f5b240bc513580fa689a899c21f069944be00295d89f9b038c7e6512585a632327e2c1631f89448e644854b18fd33c63b4876b19e144661b38a20a22b2ccc59e910d86f22d3263ac7f127521bac3768c74a2170dc41b78084a1ff5ce404995fea1e31b7cccc857a944b1f1c51250e58dbe666a86dce2b2183152c73050bf8d76533285dc4f709e60212854c08134351936118864c88cb1f34232481181c6204246fc8df33a1429e2008ea6a0d71954b194f119c8a4c646a7906b1c851a5e353875b1e224dd2251c697094662ba084c4f7021140e681c9124a14b1dfc4a2509da152425a833d10d22b206748334e1585e21e6482c4dc79b8e133470a50858dea01ca83dc02127860372836c69d0d2a69cc38f506b8fa2320a82cc2572d4e1bdc88c4723889a11243914ff99ff245bc075904a9ff303bc07490589ea305c4c8e4eb5889a11243934e03888a45b26dcc0010866109c7fc4d51829a08541a64af586de0f2a555cd771a3e0de465646358d9618d2554d3b92ff127be10e802a8a9f128c38f432583e2153c4f783250ac2157c1dd82f39f422ba2176c2ed05e602124f7c071064a15842af805d1cba396c6aa8aab162e2c246438871181d22161ef940a90b71f6455487d6902f1f0c3c294a327511e6637b80d52a491d7e36087d08d5b1b2cba5463589461c92314d35126a61f5a306d24b24ed153e3c7854f06e6503c3a4998a8a9f1ecc29a854e88bb27bc65543258ac2157ca0a83bd039e05349908749234507063d983ca831b079440b4051929e014492940fb9aee0ecc65640779f722bd202ec07701f62c442f685ef0e0e0eec1df85f9331a18d402e8001006a17b42f787070a3e3e947eb8f87331a401c118815f009e3ad426c8f511c05017638385f900b903ee2dc81c10a66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bac64445cf85de173c617cddf1cba1ad47868c258b4638e22e7c5cf131634ecab594648b9f1e1c0e885cf0b4630bc61298473272009c18c83b10272281a625c6eb2f321aec7244c2f86f21f4435a8d0a984b3284cb48ca297cf611caf3993930c644cc0118319226a0ec49528859148d173e3c38185163a541c2e7499d878e439c1e542ef8f1a07441b992a9282a3e844ce8a6107620bbc1758b050f721ef43a4865b069e693c82b4a6186e6588c5f38a6092636784b3c962a91a71e24ac988d32c4523d647a8ede8327064c4989313032616f470f8193126230943cb92b10b6e1454aa486db1c5a353c641850b00e239043c182530f8a33bc98c8dd31c7a1d9c17e8455344530969c7819298170bf43464bef8f2650625e9c1850bd619fc2bc4bc5a2b606ccaa34af1ade606d40d78bf09263064c72193190b6e16f457845eba60a251c9bf81850af215dc347873d0ff114362f5850d12612bc670f8e2d1e1a374a4b2c3b32445064e5bf81931c891c4e953869987424482305c455262a68d21d2c2610dee0ba41638f4a86cb1dac78041c987460e5c3a493a0832707241b2896503260e949738e1f1c5a320c37693873335064e4b2860b03260d9434c81c929fa53541a4817b15e22f143898e78978b55d438989472cbe3992578cc2f184a2f1454dc6ed272125960e4966b06c91a663bf896520d639022fec6ed353511961d3926a86cb07241b283a328d259cc71d934d181633bc0f78207234d0d9630581c903261a641b284650d962f4c2fe8e791cca1b0caba8629128e378c925845b113232443768a9b0fe117f60e4860b0d3217f40e4860b0d320d945e984650f0e1f3c389817b17de251caba8af119563a6434b86ed0a16619c99e844f08aa256c70088d109d2601c1338c4b18d31654c874c4baec25e840dc9a07183304f4abb4bef8f0e492c3f886ed193e142ca6447138e26251caba8cab333a3a62389c78724961c4cacf87f097a730bc6128c1909862f4a232c1c90c161a6423285fd85d24c9c2df44658392182c34c836517de165c2328e791cca368c64899bd0d8655d4376824f129e17f49d78efc88cb2fbc23286ed193e312c65594b318d12fbe6178c2518322f4ca598bee88cb1e1c3f8846512b23a6440295748d33064c95385b50d3239e467f8c191bc61b0c3b586eb299a2a6ebcc8965231a390234cc1930d3128867b5826131651a663c385b5032a4e946398959100a19a4720955f1c850d5ec4083568c17387c71f8a210c16072436f956102f6666c716446b8c7654e2234c46b08d21a62510c1c92532182a459c8c91a811a66459802a8c17387c71f86bd1c85130e3b594ce88cb4e448b24365a68e07266a78365039201c47208e450d32387c71681850a16119471f86c9345233bc17e876706f21a3464193e10af64dbc6c9845509d2374a232c18521ca39121f5c6b70c150d960e480711c82391434c8a9b1c3e130c364846519061bdcce9936f0c56112c2da8dd307d6163422f946f09ee0d943a087490366442c1a843eba6de132c6c98d1708a238f420083ea88cb68a41bc8cee83bb1bd4d24953f075a47e4ad681dd08c9130e0e480711c82387c34c8e450f8e38fc5108c831abe302c1288d730b1a6454677999f05fa1d9c4ad895924ca0e340bd92790b6a130c28495311c7935ce0e480711c82387c71f86991442320c0388e411b26391471f8d5f1816667c4ae88bd267216d46e94d5fb3de64e46e98a1b1c7928860388e451c820ecc861895d12120de467783ab06ce0c0c8b78a2102ca1e6c1a6990b1c7933ce0c28cf30d12666a68bc2e926de491c10f84bb0585345617e87670d19344e3cd90b48d1b1f1c3464cbf8dca2c72654c18527a52bbe28599da943718cc2ff46698f220dcc3dc87bd1f421d243348a9d143521ce1788872839307247214aeb8f36087ccb343fd8416185a0e4ce4507fa39043b186991e2207245758e3d26323622576c4010c312bae3b1879b31fa087c7f999e704be2a644a3924b1c3e51946e94a99a88e4c143618c0c87fb3c440e4819306e650b47d08a9d0f79058e3d1822702c60bf41fe8a988393072472249a98766663c1c5445d8ec63d4a0e4ce3f1c860724cb48e40866f031c16141c983923912184c77115d507260c981c912ca0c246b98d5f1aea354c36f9a5312ba256448488052fce0cdc65f43099c7e07244b281930dbe1fc44ae890915da3af41848337800a4be4ac9862b31790c260e48aed1d7a39e44b286df0fe2257448789092812064c68b845d05fa26a475c87712c521fc44ac926512ba24242ff86151c02082c2da83091d32093419b49a98c5a6a0435989a90e1e380461782cf01b667b2576c9650dbe1fc44ac880512ba24240c997e719de1b7cb1995930c56082c30a8e3c95d71e3432887b48393064c0e48d731abe35d4d298959100a5f9caaa8cbe8393064c5768e771d7e1e1c57596332b26194410f8eb703926a22575c78715d63454654876b2ffa097c75b99b3217d2bb60c995550dbe1e7c6898e7915da2bbc5788d170f0e0de43f88cab12ba491cbfe825f118e0fec75c85bf1c02169c4488dbd258e30ba689c6df0d6a1f4473a95e72ffa18ac6899307299a253c3c3940919fe39ccc9c9539183139d66258c911bff1dac2d743758ed60dd26ddc1650679344e3b587691a25) (ReplayFast.packedGroup 6 0x38e472e9585030a32a436488e726b24ee408a8d9f0b1e600ca3b95e51cc21d8467d87831815045671c81851bbe1bbc12987c7102a393c3ba993f022a0bf4362952f2a822f6a1c5c97d0b4626a43bf887307160614c299a2906f233b21c5c3b307164ee44b099d090e70ecc6e888731b9d26a6038986b252238d24beca550b4626a44be8c8d1902600c36a952f152331b4644986b18fe312c622497d9522163c4be82530f8e377c71584551952238c97d94a91c9d25f6c01858f0daa3ac426b952f295230b4688897d1d452a462c783b3242d26a62d180711352323452a8c6718da320463f845130cd26a652a89a904a6074454886b7022b377c71c8451030a0452548cdcb1b5a2a4457749a98766094c4d486b718f60e3e0c2845317fe0e3a63dc6b7325e37424d4cd9b1b2206144d44c6798ce2c746324c718f06312a60cc253076656ca08ac11517ff1cb41724aef8f0636346db8c4b19b12abe31d8a0494fb45ec831819b22ad286e7638eca8cbb0694b43440f881e196cc7842178f1a197410b4969830a3a546e68d270f06142c68a8aee91bf06141d986ed0efe0de453e8d0690e70614557473b8cae338230ac7630f45182e3bf87871ac907fe3cd81fe8a4b32ac6928eb10a07251c17e8185253e64fa27ac7630f060bf464894fa88bb0de467a416382c6097e2d5819283ff3fcc12f416382c65a0c0b1819308ba07fa1fed24718325542166c4010bd2142c9b094490c16238c063824d12120ff4166445db3d20ba4ce486f70c2a0d9c1b8806f1c2a0ec20ffc1ff1ab207fc0c981630b46117465a8e951c363acc0c28ca911ce4ee41798ee30f06074447189091632312cc9f8d270e760d9c4398a79079630fc36286bf1b9a3b4c27a98bf2afa2ba476e814729ba185a22ec163032611740c282f30a0637b464d8e9108aa0ecc1f0877f11bd140ece787870a064a4463d445d832639bc6fb8ca50f0e327c22e8eaf0f0e268c4ac926512b623441d98253341e1cf43c3836726460b3c852820b069a659c09e879b214e14b222ecdf70f0e268c4ac926512b623444ae8909000a0eccd07873d1df2149431589351d4d07fe0c981630b46286c0ff89691ae235a46a4845d1af925a64b48d4b18aa5364c518d4497cf0abca8f49699a7e184c6b641ff92d22f9c0ff8e2a85cb1ce4399873b0d1a15ea0ffc18503a22ffcd1a9359256a277463882e5196630f4c9f81ff05fa3492638da3526b22544a2389dd1da230343c18c4b1a320ea44014bff8a16061470c87830ec62ffca239513260a3824602867f03fe5a4468a8ce897ff142c0c2894726fe15da5f3cc2512d32f9c3148bff1bd631bc3b18253076625a25ffc78729b24a4463c4be78b462f9c5ff8c8f1cda1dfc1bc887119fa21cc60b4bff97fe184c6514bff8f0e0ecc4d1837912b24994d078731100a184ca2395131a1a3a7cb328c2897cf37d46f08c710f060ecc1bc887119be2ffc1d492049437064c0b182f383a219a41b994150aca158c179499588023952498c3711dd118560e88af506ce0dc41d88ee930c1184e4a298a68b9f1dfc46042ef810a2ba44e642e586ea32a20b1c1930b5a058c71581631c52058c1778e251c4651ecb12416385ca058c731445db46a0dd69ac89512abd058e0c982ef05ca39746ad837502c6168c22e86b51e1a24c4758445d8d6a3c3475441638d6a3fbc3e08e11150e2a1470c87890ec618cc8019305129e2534484890f11f61484c6686130e1a058cc6243758b460dd435a8f0d1c710dd635a8fef1c2237e42f487890a160dd4b128ce9129e001448495930416265430a42e588ba0b9470986eb1aee064c2d18eab0a07666465442e588ba0bbc0c982e50a06351c6a98a1b1af5140e0c982ef08ba0b947f788d30b9e140ca3285ff12b218cc9a78ca91d5d140e7538ed91952140cccf45cf963a37da04cc219058a026416642e59fde0b946a385a3314635ba172cfef0b461e1c3f88959269e257448482e519523a9c2ff9a810c5660b475042e58f0e37dc94882e518f511762e7845d1cb23764a32894592b22014aaf445d88ba48a4a32445d8f0e11746ed45cf85de173c6a988d30dca4cf44ac934f1a7668d46a648d38b46064a2e7c2ef0326168c2e787910f0e07441729415059e321c1d9825325220de44a29a711a15173e7f786b5163a1f4464082e58f2207441b992a9282a3e8417282e705c22c14a8483b0865b100446942ef8326173c2d193b7065a3a3c74a8d691bde39c435a86e1030a11541778e932abe253c4a3890f26fe15ec39c8a79122e64f464e432d9c520cb473586291bd10cb635a832d1aba4d5469e432d85de1ad43e88d730dbe1e6caf3821f0c562f9c314832d1cd92f9e35a87d11ae6579c315821f0f361b7c6f5832d8efe1d8c8019305059e25340e899673272464c47d8be7065a34a26b9c6b518de4d5464745cf8b9e064a6afc73119e533fe3b58cda99573494bf38e58993f343c1bc8ca49923251c9bf894d0f82142cc524c4b8a16061468a8ca8815b1ad422884cf27164ce423e80ad2925173e2e78e630b9e312c6ac4c739a460de46584c4b8b9e3774a328959269e32a4617c5a31c6d173e17785cf185e312c6aa85a31a7651944ac934f100a68d44c99306989731cca7c8e591bb21e1c3758c4b299a1b0cb328c0e98e71ad436f87d12f32)) (q (ReplayFast.packedGroup 6 0x199622d807104be04a42e083b10cca3a546848c231d1e49b44a7886d121e1b4c64e899714e25a8c3688e8303de16548dc46d3b07a0c8432f8bff1d05199672e8e3900e20ec43328cfb1cc630949ac98d12d81199667d8071182a398c936894f10da243c646983d0642197c5ff8e4e870301c412f85b507021992346d0613042482a332c5c122410cb61968c2c8703097c0fd85b500e219941c083b08ccb3a546848e7118463a3c6d686b5141a02bc26c894f117a634a1c0c25f0b6a01c40fd95851c72367c67d825927e624a49ac8c251dc1096661f94b317f107ee0389347025267bc2da81fb0dea1b34cc982f123f213c427693d925fa19acc2d8259051f1e44147425985e20e0412c8ab515fe0ef4cd841fba68e16d4cf781fb04ff35a474a8d091ce2327474782530d6a0bf43b581850ff107ee9a385b533de04a43c8837304fe19941b9879103f60a3a2c3c68d2d810a3e7d0899f108e051c4ce427f86e63e843c886fb081e085c4239415078e2674143827f349e61643ab830f051d07ee0fd85868cef318465a8ca718a632bcb1281850a161cac17e876b038d19962c387710cca1b4c22287ba8b0f561433b8e632c4a33c44a689470b0e4dfc6638bd31a2119de6bc8ee11d5a348476686768f8b1acc47c46778ed617aa142c3191f42065c0a489ce8177211c1429461010a02ec86e42858db2116cd2781470eae28b4142989c8b0f356c7278e570f1228922bdc50b21e1119e9d28c96882b08f41d18a6a87fb030cd1c80c4865b02bc6db43058052107a147c467051d0b363618c26858f1d8c3b58d04847b064c2d5809883c71e6cc78976f082a27ba04cc1930b5a29ac3e78193059a0b1c1828677163208f4a6a8c3f065a078c04c8dcc83c71bdc74a8e1b0d8a078a196cee11c361b8474a850b0f9e25841fe8edd065a3b8a11ec57b047a3b822bdce951c36161c77183fd8f06115428593a502f615ec47188e112122344cf083fd1db919de1828a6b29fa0b34535830503261f1411ec5730516166433081d10cee08f4cf49761291e06d486e47c5858e38a416682c714d61f1418243fd86160ff23e2d7291c261b7cc68999a860b0b1c73182c71c520b3416399cf31463774163ca6b060a53f45358305059a064c54a8ddf1c5619dcd1a935912a20b1c3e28c25051628323e2cbdb0f8a3492506d26d2a362fe2163c2c7184a33ea163c1d1058d241e46188052a3519de0e8950e860b29ac0c983050ced1f163b195128e5b31bc5fe99551bd519de1668a6b03262a540e8867711ee1cb46848def193a308c361926d049e253c4a38a0326fe1ce49b0472d8f8a241c6298ce917b61154d1a86c311c64d644a8872c920f377cd1a935912a249b460a467783a21f146178d091bde3274747876b08aa1ad4982894f128e21b49bf8907268e19dc24092af0e723e140cd857a920f21b47478c9d1bde34245068c23049e266c4838e8316823a2a617c7c51bbe1154d1a88e326b225446128c531a421ad4396934717b530964a8926d2a1a1ad4c3d4a95859a064c54a86291b9d302ea8d926d17d52ffe0f298de952b5ca4a6c8a9505e6376a54ac7870a16533ca64876b128e5894672472daa261cb49574a0d83a20e8495448f78742656a166c193059a30ba258c6e70802231c48484b12c72185a166c19314d60b34182c1d12a6d0b360c98c2514d6064c50682cc858f098417486f733d208f4163838101aa23dc1824a0d97fe1bac2d181d1268e302c67e8c17191e49b41308661129e2a5414582e90dee67a411e8da1058a523cbb080af2d46474c781905504da283254ac5a317fe4d1c6058c8f152a161e2c393a4981751944ac880515dd2ffe37585a3268e2ffc60b86c318160bccbcc8e6c981733f460b926d129e243c54a8e6b307a197c733862b30592ffe9a3946512b220142d18aefa9f655d45e843059ece1c9a166c1930b4637420f1c1e312c23b720f1c7c50dce0b3204cc6f7060a61a4973866104c23dacd3a8f1915b6078c194809895431bf4c714677a6aa19dc6114a959c3a2a5471c8dd128ca25644028e37152f1b7c35a97e72f32343233bc6770ec630f254ace59184e3aac7568df30f061d8c548c6c31e352a3e692876b1dc529ae12f8114926f0944c4c886726fe4a7c49b4a5586f231fa500c379190126a61698c289263624c1e34115832616b408a8d5b022a064c4988d4b2e5234ea498c5a31a99120635c82d3049e09da08ac1930b5a058c0c98a970229092e31d907c822b168c03889a9022a120412581d11c4a2a3c52a424b822a12044988cf51402092a498c1150902168c03882fd0f0e34c45358931030a32a462588e718220944d0a49319c662a54125c6c933a667a49b7824b126129ae0e88dd914d6295636482e933d22bd4498936e890312042d18071135338ac4beccfb1cc238e46388dde890304542d1807112fa074469889a90dbe38746758c07030a115417e86b9214626cc24049a98dbe26a4a548a55030a115465493591366257cccf8c1094ab38d46048ced155e38ba4d4c6df0b1e2c7471a8c091b22667c981933892fb168c6e786df12fa2c7466f497d85fa33cc6e848178bd2205a4b0d247308e0f6c44948738e661dfc7368da91542307a1c5c4cf08ed04564be85a3022a32346438c8100e268a454841158b4625f41c58ddf1c56) (q (ReplayFast.packedGroup 6 0x72a10bcd67030a3e3c9498e8903fe326a0f1d7e70d6a1dac985894f0bd64ea4436890f1aa607fc346418d8dbe33f4737818d2fce251c92581ff275239a206bc03701f616d4196825f00e202ec2e080d70cc24c9c92f859502720efcc8b981714ed035e19680d700e238a206bc03701f616d4196807101761b7c0c686b527224adc0bd83110efa097c03885c10b2a0dcc18593771372160c8ad8fa1349e1bec2078217254a05240428569108e43740f1802b01ae13ac184885f3072278a0c6cc1719fa39bc64797e70ed660f4169894f1cce57ac43686d10c56063419040bbb3de01c405d8d031d1a325c73594fb0dda251c9c8929f0e564d2413940bbb3de01c49a380bb0702341a05dc071268e67bc33c86d300e24d1ccf786790dbe1ad4985876b27224adc9d485eb0efa05ec6a98a2f0bde1bec207821704be17042ca80bb242519e67378c8f0d6a1f449a38d5c865b16d407d803711ca01c43c38751065a142ca6489470cf2396a196c0710ea223e43c38eab184e0cb42b5475191f201c436f9a5312ba25644878805128624a48728b1d30ce05ec33f87510d7a33123a8d327270a61a416783bb0e921d444ff862b0f6d250ed298959100a1b7c47c80712fce250c8728b1d02f64e946ac494380e238da47cc0710f0e23e44a1850b2992251c4b586791a3d25ae3c3850b2992251c03894fb1cb5250e6508eab184e24b6376856a91f301c447c86bd19f124a65778d0e91f301c4d298959100a5f9c4ae890f10da11766458c130cbe266c190862b08ba3932472c03733de01c49a3828e8d1b2f8462c983d0cbe0c845ff8d6088bb0794c6e428f851e322c35e8c86851f081467c87870d7a11746aa42058f0e1bb43f88959100a0de4a7d8d5881f700dc12f80fb051e01c410285b50b82165c1fe868d0dea3c8c9d788e518ca530c5e148e5a75e1bb44728beb1b561b0c95b817b22f223ce0d6915a91cb1bb43e184531136308412786c5015e40f426588e51a0e613c74048e58d8e299244dd45127210ff62e08597182e368405790792e2655a41fe8a76840b01c4102428f80e20a3a332d8990d126a6a147c25f006e03ec2da85c10b2e0a3c332868d8762484a332c5c10b2e1f0c79193af0cca1a346878cd718a22f649f984530dda1b14057824f11c63bf448b468d8f0e41e434688858a1653244a386798cf24e42346cccd015e2f42332d3af1e4619942e0859720f21a346ce80af35361bb45e4468d9b6a02bc61546658f0e53ec3b58947299e492c3f886ed19010a3e07d82058dea1b34cf782f123f213b4bc592fd0cd608141b9828e88ff1e1c0f59a9b163a34da102c3a1147659cc10241e785fa33ca07dc07101f5060e4ae89591bfa257a07dc5b5006e097c2e08597030603ec442847f33de0ec40f39625129e251c4a888bd26fe201c3328c171b421364057868c910b39ac7468da71ac6340c0c2836488ff11fc67e8d071996383ca25447f88fe39bc369cc9b261a359a23fd7e7129e251c4a888bd26fe4a7c403847f0ccb6a5c5418d2c88ff323c7af8d5c81f7060c2da803701f611fc36986651d5630dc6e28d7706ff0bf41bf4665925a1eec3b585af065b1b940ff8e5081f767bc33280fb0f760cb466081851a1503ee75580fb11ca35da3ddc78729f61dac4a394cf249632844d18d6a8ccb1af4d298959269e1b7c3c381eb163a4fcc69b41eb993e35ba0c1c5b5006e1e7c9a38665030630747358e8d1b4e340c936932f129e514443687f10d121bb4c4c8eef192d060e12f86df17ee079c0c18bcf19fa332ca28856a83cf2fdc36f8e6f184236ac22980af1252136423e87352c41060e36f8c0b129e251c487937f03064c9c1679a011b42634447941839816251c925937f129e243c43686df0f861eec5f58da118ca293c528939111e6093c169983d0cbe0c849d4873302fe060c48b8b3503d6079c8cd845934211eee4a88807128e4dfc4a7886d117a2a0c60b99c7191d19969a385b5006e11fc33286d39a16347c5188cd28ccb396c49694fb0ed6253ca6785af10da36c461386890dda62647778ca088ff1b7c23f86bd1a1e6a6c66b447fb4a62564402934f29f6567471b93e11b390e0665e903b188d0cb63c386bd198225946264273992e3d7c6b141fb8a8e4be201bc25f0b8204a40fd85b500e20e049ec8037146e601c17b8259a9a631a201bc0371d2a34247388c231b5a28343618453015e253ca0488bd10da11f423f84cb07be502c1398e82806f1994196803704b2265c936876b128e517c9bf96c31a7100de6b88eb3185a36dc1288a0d006e25aa332cd271a222f6c66c86c5015e4fcca2f88e30ed222f468c88852ab90cb61968c3f1d66373436280af0a164fcc4a188e30996502445e886d2aba0f7ca058ed304e707bca9c985d04e50cb63b58a0d129e21b4196945f1b3d0cb66168db7065a00dc9318273049e0b3c9938ca6806f07940f780371d450e060fd80710b6a0e0433287bb1d2a34247388c231d1e49b44a7894710da243c94f86d3193a497c6b482fd11351eee03887bb1c7223e46638d27133a2f6a47cc0711c72265c47c8d79187226764ee818526b25b024cbcd7f187e258617e8251030a0e349df96c091f338e43b586b50bd6356a3ddc0711c72305447c8d272aea251c9bf87ba91f301c471c8e63184a4d643ddd3872d81) (ReplayFast.packedGroup 6 0x3abc56c8d7a831b063472c8f230f0e07ac0ec850b2992251ca7d8e5e83d730a42618c3a83b33abc4968ca2831b694c4ac88052fce397a07dc073006e097c25285b501f611bc0c6826503b234945118a1f1a222f6c66387830a962b640c28251119e23b449d96c12b3617242e288e7085206fc0de93b9071a1cc41f187a713e2191cbad41d984ca16d40f587830ece07640e58d5a83d73ac46be89611879063612f80370b6a17042388e6081f700dc03985b504be063407d41cb8a1607aa0c6c5c10ace09940e5818c83d70bf40c285868397152c2e08593247d06366e58d251d6235f41bf8c3c81f700dc2da825f0b82165c2b390c1247d033672e9125182902ee05786c529926954a5688670996256439287f1059e1a2413b407381761b3437a80cd0f9254fc1789a49075a01cc3ba91f9332656b414182450079033607d80bb0dea00dc12f82f133de03349cd86ad0c560cb42da818d07c211940e5877f08fe0de40c295071935072e6b28e9119320bf41d994ee831b1b343c381cb031a07ac6878cc5261e31420f5c78729b21d8c163840f134631220e5c78709da1d9c1f1893b12724d3c92587f10d0e072c48181ea89db1e1c06b876b299e13ae6b6837919450d966b28f5f19310cb634b9368819b67bc17886f504be17042da80cd065a0f8423284eb0efe11fc1bc818519360d94632447f98b22a6c6b3432d8d9a1e1c196818d081e11fc68788df18a111fea6c8ccd0ebe31220c6ccc3031a0614686432d8f0e1f0c1968767039607ac23f850b0dda1a0c17e8c5e865b1e1c06b832d0ed61bb4a678ca2819b4a541d090ff019913ae6b28e911b521d7c64c440f8f0e331462087630dda1fc4163c54b12b6257c47d8807081d072e3b3854b0f0e53eca65894d0b8a23ec26598fb07c503ee05d825f0b8203ec1788a3709ae07742c940fb825202ec01b825f0b820bc4cf780cd01f61ab431585b503963a546848d69193a39c428194fa8397072c6938d252abe1e0c2a587632cf9072e0e582fd058e1e0c2a587670f4624ec40287d715b23aca163ceb11dc62a3c28581850fae1cac0e341cb9afa35fc3c1854b0ece1f6207dc25f0b8204a406699ef01f63a546848dad1ad2327416386c105fa094c3fc81850b6a39c207dc25f0b8204a406699ef05e216d407d81cb1a2228c466c41cb84be03ec37a94fb0ed625344a888fb100e072c2a5840f87c618acc0c81e3899617120e5cdcb039635f2066c6f526d21c4a05dc0cd0176116c01b825f0b6a078ca91840f268e124c1f0ccfd197a311c707818507c21fda249c46509261cd4305877f35162c2a249ca551a9511966ae8c8f32ea39b2207c45b2a4612949a38217842e103c68584651981103e2078d54842f1b7c10b8ced05cb2c7465d4217b4a6256c47d88d10dbe1e1c10b854b0ece0f8c3d386450c660d7413f850b21ca619cc3b817f08b20c0213fca011a99099e84b8e352cde38ba0f1c5b5019a02ec237803704be12949a399ef04fe099c0f18d051a0e1dfc1638f5283c7078c3b3877f1ea6359c1bc8c9a84ff1e1c13f8e5905ca2aaa13fc7870dbe694c4ac934f100a09fc24984eb29b22c7466244eb952e07aa249c7871986035cd4b8d0c84ff694c4af880712b220144ad88fb11a21b7c3c397e703d6035c28590e5163a619cacd854b33d61d9cc3b85290a4e05fc5208459085217243d3815514160c02066c0bb08b600dc12f85b5268e0334a918e2b075a560c67d95850b82436c2b38d5b0f8e0bf47f08e610f061cfc9dc8e39191a0614c9f40cda68e16d401b825f33de09fc33b85c11ab60334238c54b071f159cc6040cd8a4a3b8a05dc03704be03342da80bb33de0e041c782679cb2340c3bf8266871f0e9c1c78d0519fa332c0c1c183333d0e3e36f838f0efe0de46328c8f030669321c7ce6d1b52326435b838e874f182c6ae8d2d03064e321c0c381074e103c6858465a61e3132207c78705fa0de46798ca0874f35ac69985fd18b50e062e086df34a6257c4038381074e152ccf59a5d21622c7466643a799862c746864381b4a6256c47d88d10dbe1e1c196854b0ece0f8cd2e862b0c660e041bc8c66870334bc6a9959b07f663c2196c78706420de458e8ca2864335b4d4d8d3485cb1eeca6c8d0a8177170405d86d7074e164c3f594de84cf358c1bc8c96842f1e1c6ab83791911078e72c8d651d2240ec64c418d9986259462740d798e635ea066c03704be035c06685b533de06347498d091ce23a3c6d68d69193a1d9c17e818508a61adc12986e305ca5bb20c6c18d1a4a3444690847119b106360c681e31b6e372c28581850f0634542bb41e3831a0eb42e081cb0a96159c2c9920e83970bf47588849196506366b88d791a7211c46be40cd81ae00dc12f85c133de16d42cb901101f603347388e8f1b5a35a464e86b50dc6124a066c0fb0b82165c066867681f735fc77189691d6503360668d251a22519c66c40cd8b8253ec4a380fb0a4a152c27a923f1d5a36dc43f80cc81f7492c9bf988d1a71035e12d8465254e097c05dc5c10d3100de12f80fb006e02ec06b86cb273601c41d88a37283613b417b8a9d156a0f1a06bc5b50b821f3c365939b0dea116c0388697146e1abc17b826710b231a205dc0fb332600de1968e2500e20cb401b80fb0b6a02ec36f80d7031a085c35a92b703c6)))) (q (q (ReplayFast.packedGroup 6 0x13a40f5418d99fa342412f83e1197a3e3c0c640cf8306097c2e085b503b2033c27499950ace07ac2498e2a840f1dfc1f641eb874607240d49454819f1b2437a825f0b821294c99831303d6081c3bf827707da34b405784530d8a3c0c13c8c5901b60ba49e2936f204a416c12684cb096e0394d2a903d20de033c28886e5104e102213cc7c30dda093c92842778d922b0c1638464840f36b46b48e7105fa09443b641eb9d2639b46b28da908a60fb41c487ef10e507662da825f0b8207645f083a30ace57cc90841d99846305c0c28f8f2526306c0ff8bc28307060c675418d83fe34020c1ce2b0b6a060c36a8c07031a07643bf81eb07da352a0f5ce6b08ca667c06d895d281207fc51f846b0536399c3ba925883b339b46b281851f1e4a4c74381ff19310636a348e271c4a667c4ae940908d638820c1c5b51c56097c0c6818303b21dfc0f583ed074e358a0f5ce6b08ca36840ff8e690c6658fc48f924b333d07667368e591aca36a40c286df08a626cc2bc4183831a51a41d193af2ce6081c0ec81eb0306369c6d289eb333d060e1cc81ef030639f20f5cda11e1e399a0eccda91e1e39fa0c6cc1f182e30740c18bea81f702ec03980371c5616d407d818d179e341467e8d070efe1d8c361856b0bd61bb465e8f23188d063607d80bb0b6a00dc0398e2b031a07643bf827703d60fb46a58037017601cc71585b501f606340ec8f231c521dfc2b586ed18fd07ae2748e6f03d615ac06d82e91efe1b94356992d1cd2193c29e427784be38ac0c681d90ece1dfc2e082770762448213bc5c10b2e1f0c79193af03d609dc6d58c9b015e114c36286ed049e3bf49284277a9f61b0c2b595072996253c34486ed0dca22f44368c65192a27ec00a9899099607bc16798e5192507ae737892d191d07667488e6d15a20764a7d8f23129e4c2c64c940927521bb4743889b0e761e6c6d4830b10de13a4a0d98e50c5654e473f418d983e305c610877f2a0e4e440c286ed17c23c8c5e140fb817600dc71580fb1a0a341ccb48d0281f700dc03980bb1c5616d407d818d03b21dfc3b381eb07da358c7a98d6683b33a447368d650ed61b0c2f5418d84be00dc2da85c1071e097c05d803700e638ac2da818d08b603ec0ec877f0ece555c7a991e683d739ac7a98e6e83b317047488e6d1cb253ec36186df129e4adc436817b267e4e9434d8c9905a6120459a80a509960a920c6c5c10b2e0ff490983b1275e41e407d80af1b4e36ac7968da881f7307c6108c1d0efe1d9c7a940bb83b2097c01b807301f606342da87c90f0e17040f586f50d9233b428594c911d602ec22d9995146e159c8e282f7201e48442e4809720ee066cccd86ed188902ee3c3850b299223ac43386c90dea02ec2a582770b8a1d8439884cb274233cc84283a3179632dc167866481771e1c2858bd7017633520f5c1d904be00dc07d818d0b6a1e1c2e084a519da142ca6488eb127233dc2a585c90b8a07ac237827905ca330450b8a131abe27c2172c6df05c909e636a845b074622642b399a722060664872999b0dda31320f5c25f01f61e1c01b8073031a16d40ec8ced0a1653244758cf70a9617240de81bf0b8a22dc43385c103d60e0415082790dbe2c74858427997aa330450b8a1319a6094449b9a3d295e498a0f5c7870a165324475854b0b9206f40df88b710ce51a41d19673275e081c0f58bd5142e284c6699a9b015e1994d1e86ed295e413a0f5d58134ba33420ecc25f006e01cc07d818d0b6a1e1c0f5854b0ece09e40ec821704ee4dfc92587f10d0e240c13f427791d624e42e287a3099618ac4b142178d92152cce9936f0c56132c4a083e283b3097c01b807301f6063413c81eb0ece152c3c384a5064211bc10b850b03ce0764a648a3d147209da10bc25f0b6a38cc3b3854b0f0e1294d29895b11f61e8c319821703fe38c2190c25f006e01cc07d818d04f207ac3b3854b0b6a1e1c252838105420c8428581e72992219c47589390b9217143d187a7037e06f421b823703b228f451c8be31a66521433241d98f0e152c28594c912721e8c47585c5086e18cc0ec432181b61d9c3e183211ad6309c17e81ff147e394414d86e5275225744ad94090a426524315932b1d390c862a5878734a669744ad88fb0f4618cc0ff8dae84f307ac2a585c10746159c90841eb8b6a1e1c0f582791cb20c84cca84eb03ce355a190c6c90f0e0cb428581e717ca0c8469a86ed34aa65dc62e432d8d922b846b6837919460b1e06d99d305d264b49b7844b047e13c4350884706e20f2a13cce352dd243920f5c5b50b8251a41d19673040e07ac72c996b0392159c2c981a909d251520f5c6df34a642344ae895f10da201c19693af058e07ac2e490e53536619c0cd8bf51b821a3c0f78278865b116c36a88991c9630444cd8c88858f15342a49a5312be201c4ae886d2812423436f93af03d66a6cc338a5d17ea297c6e0868f08b254e492e863f09c252aa0f5cc291d3e3c3c6d9418d84be00dc07d85b5031a0b1c2a581ea858f1e1c69188851a1909de475893906c1063601b807301f6063412f854b0b6a07ae2e0838e83b31e1c28594c911d617240de86df34a64394c33987712b605fc22c88d1060106362da825f0b8206341d884ed2242116c0ec8e5905d213a436586ad325a212c30f859512650766d2986bd12b2) (q (ReplayFast.packedGroup 6 0x6fc21b889d115e1924544880f030719044e94015950237d463c8697254e06543308a2118060c442348d8b002a07bc9c186c71c0d033672c8e0b030631da056c037013253ec4a68951100e251c94f88fb11a222044a78875003202b40668ddf0ed61f042e08e610f06152c1f187a70b9217141ad835d037e356c17e850d108610dc3838567157e203c44e81e7001232341dc82e923b5079e421880110620bf43b586ef04a664fc0be818103321ff454586f305fe14ac0ea82df0802101415940cd806e026400c80ad019a53ec4a3937f346a38e4a7d894d12a2201c47d876b1cc2152c1f185c50c56132cc73818d8d3603ee351871e819b0e0c383876b1c322a1c54287830a96557c4a6895111f6201c1f187a70b9217141ae81bf13e222249a3846f113a30149d783b7252d02b601b809900321dac6ef8e5d2182694200cc0ad003238a202bc3b31552683a00cc0ad00ae006401b809929f6251c4a8924b253e201c6e786eb27521fc43be8d4b1ebe033407d8c950cd250b42a38d8681f7511432a8f650de2012c8fc94b70c0a0ec4b519207234e48542fb821f1925033601b809900ae53ec4a68881003202b46a58843128e4a7c7af924b1b9e2544403894f121e03349d486eb1d0a2b1c35a84d5057e675c4a48b35087206ec0df81bd059e08d41e48ef72925033601b809900ae53ec4a68881003202b46a58843128e4a7c7af8dcf019a3894a7d894f121e635c15f40cda9f6251c92586eb0fe21cdc4a88807253e253c487879f04e6275c35a84d5057e675c4a48b350a8e10e40df81bd046a0c249fa949314ea324a056c057003200dc06680ad04be351c0f38df6815b00dc04c801900ae03343c385c101f635641bc818d19160ba4056418d9cb600dc04c818d04b3694c4ae890f1212231c26a86eb1caa0a3c20096490c2e12bc33f820b018e4c6c388418d831a35620f5da5312be201c4ae890f118e22f43758b012c7e27dc2d391cb2716496c9cf8433008a08d4072854d292506363c69a5312ba1e7c1478ab3156e1bf41f58d9d258e304cbfe88911c9903ee01b801900ae3774066c76b145653ec3c3894724961fc437693a928ca34ec0668dd7288a087c63640cd94f6394463b99392ffa30040288e0480af015c71540ad8cd2505475a837a80af00dc04c80570b8216fa02bce63003200dc04c8057015a356c17e80cd01f60634c17831c831b395c09482f1324632340c69447305e393a0c6c6e70802253c4a388c712124a7c49a8617341e18ac15799c50e4d03ee72b80fb1b3d03363c686f10caa635430291f9063902b602b8037013200643cf80ad1ab63974bf3818d129e09ac4638909121e03320c6c76b0dc21ad426a9a51166a25247678abb157e06342a4854d046a06fc0f540ad80ae00dc04c8019015a356c3cf831d2ffa0632056c0370132015c00c879f1ab602b4963818d85fa1dac72e8abb157e323437086b509aa69441298b35129215242a6914f05aa0632056c5c109fa17042cd876b1cba2aec55f8d9f29f61b8435a84d534a211444a78b351d9e3ffc2a4854d0fb622f44878235015907ae1509492831b4bdc18f4057806e377a00cc03700ae0634714803700ae063400c8dcf0c52387200cc03729f6251c92581eb0dd61fc44dc8037013253ec4a3924b03d61bac3f8877d032a4a9c2e082590de2635400c827684b300dc04c86eb032a389460393a509aa31fc1698b3483d753ec4a3924b27520654953894f10da29b45fe8de71a821e340f58de90de2511400c86052d46360c9d787d51bc907ae3e7830b274a26fc637899b1bc9063604c85c1031a16fa0ecc25b074223dcab799872a9d06360c681eb0132170495381950622096413c82a5074a0762152d2a701323954609866f1b3909e6375819504f2396c72a8c1334a6135420085ff0d7225744af862b10da231c487880733ae172c257845d0e22151c0dd80c732560b3c7ca98e084f3396c72a8d9d33c6501213bd8e70b362bca0c6c1eb031a096412fd46512b24d3cd1a8e36831b096437592a70f1a07ac04c946512ba257c45e886d118e243c403818d0de23d94c6a83fb003259c46ce418d8dd602640ca878d0bde1f3c72d8ab91826135435c9a171a824e7c3158d9d08be49e422e82610cc21bf4a5d85cb0c4e58340c692de84b337740f5c7870ed628aca6794fb128e492c9d494650fe21b6c0f58c75324e37c20f5c0990b8216fc3c698d5013217049538dd900324ebc5fd8d810b36530a02bc0571c550766334858315c6088202bc057006e398ca7d894f1212377c72b897b0c2d033672b8e5d08021b9c30b86b509aa082c0668b35095e0b3c19b4057806e026402b8e951bde2b5ca7d894f117a076474786f10caa00648fc9a211b590766a7d894f121e1dac5698ad50f3e1b8435a84d51d9e694438881c7929210e411a81bf037a155a02bce63006e53ec4a78947117a243c9bf8ddf346a38e404c8195254e04a43e78ac1182a3504361939f1b3e015c22f80191cba033426a82610cc21bf44a486af2c1a063609c81bb091a40c200cc78d0de2195400c9a25061621ba066cc8d0dde39740669a028307579c31583e281f7241ca3540cf8a16071a05dc54b2cfd00de2de803680e728dc17b939b0f9e1a5c12c9806806f01cc01b825f0b8202ec07d8183019e16d40c683130ace) (ReplayFast.packedGroup 6 0x146c93c40bb806e360401b8015012a01c405d80711bbe34ec6ed878706f21d9c10b8c6c8177170427e8dd90b82159c26c91dd2471026601b8dd12532005204ac015082a064c99d8a6b269a074404a8019b34e0cd200ac01919d6006400a8cf8811f135446e40158032005401b8099011e02ec06b9a3511c623849ac88c7121e23444a880fb02265a0c72c89a51a35044e22a86e109aa237425484011a3903ee285943f01f6346c3c4840127fa14b41058373030103ee3c589bb057e4c1c31587610f69035e2db8cec81771be43c99697283216dc05d8cf5346a4d644a89624817734348e88a091a15023e01b8099003200542e085b7011e3394a1f847119cd02b61f18ee5127619fcc08408f813216dc0478ce3015a1ad466f8bc5197233fc2f540ad8176339a047c6f90f265a5ca0c85b719ce339466f87830ec6152c35a850b260e3b944a6862b11a25314c834019803238a400a80370032373c04c80ad01ae023cb4194fb128e4dfc9c9817b345e03ec2338d62811f11543b587c10dc21ad4bf384d514226944b238949129e251c7678b350e721cf40df81bd118e243c9bf8235122e12b49c9894b011e032418f88230f422b3caf440d781ae16dcb418e6a81af1dac2e085b71cda6834d2840ad806e026400a80191b9e50fcb4b85b7271e1b6c06b80ad287e16dc9c796970db6035c95d8c9701f753ec3978947183a4dfc9c99a2f02f64a546b140ad8f3e1dac35a84d51422252459a804503760b3c05681a30791035e3c58e6b1cd226ec26a8ecf0c5618b43da87711ccd02b63b586e10d6a1354d288b35038e3b3a00cc015006e0064056809901f605fc06b9a3511c6238446388d102261e4ca0c81d91aee31c472c41d9b46a4dfc47588e72772238c48788c708aa1b8426a99eb095235ec1fd9907262e18ac0c1c681342d05fe07d8099257650fc2db8e3708aa68d447188e7118e4ee40bf8d77195a094c98b417fad2e1b6c9c784d5132a12a207dc099178a035cd1a88e311c2231c46888fb01f6044e08996831daa269472c411388aa1b8426a88dd0952100476c40fb8f26506407d8e590ece566c32183e281f7243c46384550dc2135446e84a907f6641c3159a170d724d1c61d40d78b6e38da056c0370132005400c80d70b6e03eca7d894726fe68d44a88807253e253c48788c70ed61b8435a84d5057e694438899eb129218ac2a4854d059e08d40dd81bf282a35b456f8add015a203c4068ea510f22434c83864b07f6014425782db0556249a056c2cf1212231c2008617015a12bc021820b1046031c154880f058627a206bd4fb128e4dfcd1a8951100e253c3b585b701ae03eeb4194fb128e4dfcd1a8e3281af16dc48788c701321b8435a84d5057e694438899eb129218ac21c854d046a06fc5e28ae115be2b7434b8801103e02b475286f90f260facc838db307f612bc254844f08ae4b544d480c8815b242446384010c2e12a425784572ec9006601b8ddd002a00dc00c80ac815f18ac1fd99071aa502b62db94fb128e4dfc3b58dd117a6044a00cc09929f6251c9bf85b7003202b4b3d96c0815b5a0c6f940198b6e53ec4a6894726fe23ec4688bc51ba25b040bf80190f06376a00cd37f12061164345850b0ed61f0443e876b1bb6477430a87a72cfe19141ae8300802b0054675801519f2005401b8cdb003251944ac8805015a262c3eb40ada8ca256440286bd19ea1f5cc178cf0803333ec00ac0151c5200dc04c8019002a53ec4a789472812243c925929f015a38ac6e798a727523a1c1b299392bce307c3159539057e39fcc7e8e58815b53ec4a3924b1c5602b405798a71c4d02be9d48a6d1bd6379c34b877f333e1fc46f486ed0d9631bc9c182610cc20ba4b098ada815b026471594fb128e492c4a788bd015a18a4c538e6d1b524a9c9cf8c1e815b38aca7d894724964ea44a7886d117a37ac6c180ad1bce1dfc36081d90fe22ff439686890d0e02bc174926308fa07bc26598e51bc902b66f5999f1bd1005601b8099015a005400c80fb1bba51944ad88fb01ae397c3b3854b07c618ac0c186cb013251944af88070b8a132cd3682051915060ea32895b1cbe1d9c47d83e30c56396c12c95e7051d035ea32895b11f6257448488c7117a1bac3c380d70ece152c1f18f290f4e18ac69b835906f231acaf38dc30802185ca719190830304f41a640d78dd61e1c6bd80d71b920de49cf91cb03d630ec06393c71cb103ee01b8099015a005400c8ddd0302060c72f876728ca256c47d854b07c618ac4ac934f346a257c40385c5099638dc36580fb31cd060ea328959269e68d44af880712b623ec4ae88bd03061d9c2a583e31e5218ac6da98e70d361a8cb2b85c483073abc6e492a7273e30ea0c0ce5f0a960b5c72d417d88a213343e386ef04a6657cb7688b711d64a6c0cd85c6819b133445c939e815b398c00ac019006e02643e0876b015a1e1c51594cf299653ec4a68947110223ec925929f28ca4ea43f887f50d121bb4066801503ce152c1f187a70b921714315835b06ba06fc21b825b05fa210c1c6850d02fa06040cc86f30306019440588e90ffe07a4324425b9aa6579c62a41e79502383463c82e90cb2579c10f99390cae0b0c1d8884701aa457200ac76b29f6253447d80cd129e50241c180150a960f8c3d385c90b8a18ac1ad835d076a))) (q (ReplayFast.packedGroup 6 0x81e18e8bc118ae081c64042dd8a260aac84d908b219a0a948684295a9a6123c26094390e4d09fe7a4801482fb0f2c0d7817d04fe00541e581cd0e0e046414a915282fb00541e2817d002a0f2c0e68119035a0f1413f82db85263e3208cc119026d0b5634d9422814f0b54053827105ba421a16ad019236640da13fc3cb03a209fa003d13d239e47fc8f68007219d0b1e72292931a9d0aa630f943882b7056c0af911682b745d40ad90ec854b1e842ad4295a0ce43e4840823323660b740449040851f1e84bc842838f3a267a13fd669002909e60a681b884ef1f3cc8942739e3a0e4425141e989a607a2133c1550ab5097e20684110e0907a67e791fd02ae434a0f3c1e903ce48dc219921e84b747dc30f867484b309648c784312301096621a842f230507a621a81e883d726dc28081ea842f1124bdd420583e200520f5d17302b6057c87541bfa04206fc84a41e9885e10dc91241e7886210e491041e38ac2157c04241d99e2a0f720e5c5ef20d1071e32d84aa837f067c83f41bd9ec23de20d1c02503661e74990834d1f420a1497998af0eba0aec11d899f15b6027c96f89aa833b1e741b78f5913a21a7431e4183802a05f60f883b0825b16e42d4879d0a2e4c841868fa10eba2b6c24e991d0a8a4bc4354843a822b170c39441138632107421e92f1094603ee0968f1c81af10f428240cda20245540ce905e8177455c8a69108813305dc2b44095a72e00de41b8a8a803313542e588ed11d64d3c3064015802a025404c8193082a4cec01b8115269a1b243f287490736074400c4099812a5a0c08985c1006e16fc00a80710b8202542b380bb01ae026205dc1950391026604c80371b9e026400a8071017634248e28f29199502ee04c8015012a01c42e085670d9202ec1d6954102fa4ab4c2580cd099603ec86d921081f7629c4ae895f100e17148d191c9224667e471040cdab5a0bc439391a914860914010867300fa02fa05dc0cd314e25744af88bd100e02ec26585c523464e7caf940bba6de02ea066cdad21b6033461140bb8dd602ec2668d2d18ca0bf402b40bbb14e257437585c10ace48e480291a32be666948e44095812a005403880991c4e005407d8099006e02ec989938f1b9e389470e8ceb1a96388c17e8185345e18cc47188e727720e344878182817702ec07dc8d301f6044e04c801500e2389a07dc79f013200dc07d91c519ba340c16b85b71a1103ee2db8099006e373c04c80fb09aa389207dc099002a00dc07d845f0b1a51bc0d184d729521d1c6a58c071c423894bef8aae81f71e7c2e0856709fa48e486d955723461bacc53845112ba243c1c598a91c41026604c801500e203ec67b409982265a0c04a80990177170401b85be8133025407d8099017606f42668cc8837b044c2db801500e202542e085670a9603ec04c8037037a42a4a3081bf075a0bc495695ad19f6612c1a08f2915e24734621949723d506fe2e090a928c201c42b39821247e446c83b8581033a457a0dec0710b8206062b3923882271e0c04a854b01f60264089938f0b6e060426a8d0b124a346a0c0c8dd19d9044e04a80fb0132044c26a8cf4822767ac475924b314e33ea07dc015012a026407d81132d064e3c98980711cb21b8426a85b71aae38d422a8ad9118612a42008e528227005407d938f012a02642db96832626044c7198c711aa9044e3b3854b294e38c46388d5281f700540388099012a00dc07d8113030239647308787271a256471a934f34690606038818104ca25f46ad41818ece1e0c03885c1314e256c4ac88fb269e0f8cd1a8e330c5618cc1338e3128d2579c13f4113802a01c404a80fb0132044c72c8e6100e21e1c9c681bd1b362ac4556858d09ae52a40d18c111c9622446ab4113802a01c404a85c10ace03ec04c8037022609940c0858d09ae52a418e41818a96170427e8181247106f63c3938d12ba243c46387c309aa1b8422881eb0716252c97d8e4a830313546e341138ece1e0c04a854b002a03ec04c98a712b623ec1f1862b0226163426b858d03461d9cc53895b11f61e9c1ac895f100e078c0c041a3832a0a520c0c58d08be1b54c53895924ca2574a04990109325d841ef82d71aaa303c17e837904a24974643838d1c9228fc0bd932b24f21d3c85a41138a963ca416b8d9881f7005404a85c1006e03ec0e481950b7d03ee04a85c1006e16fc00a80950132170401b8113017605f40bf8071063a1f0c37580fb1aae366c6088e4b04a24e7c45f881481f7152c79480fb1a5505fe37886c90c9e55f43ba888d08864a020bec6f10bde1b243e483ad05e2618495695ad139a0a0c01e40fb8ece1e0c10b80fa8227005403880950b82159c04c811301ae394c72b8d970a963ca2089c0150d9201c404a80990f1202ec08990c12392468c1bc990930da448a089c0710226355c6ad8f291a55044e3c486c900e2044c7308d9b06f26424c368c8882271e242f48767042e03ec0898f2932120eb431792ad1c9d044e17e80fb1e52305464686c502f903ee6cf837918c502ee00a8071012a17042b380d68133005404c931300e200dc05d8cdb1bb61e0c3b381cb1a7502ee2db8dd0813300dc04a85c1013215cc2df4099813200dc66d8dd1012a005403885c10ace02ec06bc58d08be035ca3784d70e8e49e4bef939d30fe645a06bd6c90272) (q (ReplayFast.packedGroup 6 0x645c8e987df0fc2164c00480fb0a7e044cc5783430396186c153932b188a081c6444009802a16c403985bb0b5216e403192cb035206d400b808701260ec41dd80bb322e164c23787e10fbe474c0298af50f3a3f443e4802523ae3b140d981e90a3e26ac3ae875911922dbc9b998af013e0324150961130ea19b4004848904f202e48068f430286109c41b810b272e08b49474009a3a63b148399043205a00247f89484819300542d885a900e6018c96581a9322e164c23791d3036a014c7e881b303d2005c8eb851f3102183c30e80c9091209e405c900d1e86050c21383d12f6103260398063259606a48e99329036a3f440d980150b52147c8399043205a38fc064900d1e86170c58781bf0016446a064d0990556321a05dc07301260eec00b83b1002a16ec2d885a90b72018c0d481b5010e0c643648af506e202ec2c994a90fc61d1c3a489ab26e6082421e853d2a76107205dc10915fe01bc2798727316218d2049c01500e616ec2d885a90b72005c03181a9036a021c9658334810f009418c817b2fd6605c049987f00fa01a41e48b6f13a226ac1d8841d0f92087c0ce87df273a0b1c641406380e6021c14a83bd00c602ea043c063052a2fc2031c12d00e600542d48119077a005cab4806302e6510c5228449255a5e84011970f0b6216e42dd89992ec2147c90491572172483478b920680c7005c03981192f4200848eb83bd0782021cab4846f00c65d8409686d50fd2679424a90b9240a44248ec9211234e0324906412d80e6046400a85a9077a04b2064d2070556039c064815d086a08b44538822823300540a680170909018e00b976100e64a94a47801f2f4206e201ec37300e5005e01e81b5035200542d485b100e61e740f8836f06e2009403181190dae55041d68a9f0e8e1d244f383c92ff6005c9b98b0931021044a589050823301cc00a85a9007a4b2c0d480630b621654c8b410ba236447cbaa90f6817345a48cc822d07d1018e00a85b1007a07c4012807306e20dbc0da81a9259616a42dd98b5003a042c0ec80b90f921b5ca9f84d7075a2a7cc098593090e12541e483851bf62c2408c8425036a06cc0d480732596005428f917b217244c4903920d241227d486f83d100c63cfa05cc015007a16c42d480b9348265c20ecc01d06de1e749e3893f0de2672cc308101221502e601e81a907920a4c00a85b1036a06cc039826b0b520d6428f8595323247b48679217227a46e440c82ab01ca08b443d8838807b079c03980150b520f041de836f017204b4956803c8173005403981e70b520f041de81cf2d5e145c1b781af0b62484c09685932a824ab405c84950e8e1d244f39373068219f48c292d903b200aa0f3c015029a16e40dc829503ce0eb414283c883cf16a40f34295ad5e01ca142c2e12de6291a13fc22f046e46ea13ccfc3230d099e01880352221097e3c7876f12360c943dc4217862e46ea104c7270e4a1104378841c840b03c4be741a383460814d2091f0840b0fd48bb41e7acd229da0d1c7bf22ed06861a6886303710466170825f161101ce08c8073002a16c42d481a10f9201c40f383bf07460eb40a6879d2d6a4c841a6830f0e9208ec43181390372424c14299170142027c3f085930d5e068c15d977b05f1079e0d080150b524c843a48216834300542d485b1023205343ce81f12d6a4c847ce874903420efc1d8828d0b2a4ba4c8b41a1802a16a4096c5b132e1046610283c5075a0e8c03881190796073c0e681d1037601cc00a85b10b7206a40d681e70a8e0174a7a85713052470471f844528f208247c685c90fc2164c4768845025a0294c2981a083cf0f2c0d681a9002a16c410283c5075a01c408c81cf03a201cc3ce9321069a1d74b5185452586096c995834b03ce099c2c99569207d099e08c8205078a0eb41e581ad069a5a8c038807304b64cac1a5958f09be07440e792c307f6082c00a93210eb606a428b830d1f4206bc3e481cd0b76147c36a8adb025a025c31082670e1643f45ee815102223cfcb728c352479099e72886191cb9085ea2182b124e1081610283cb078a0ec40d681a9002a04640e8966905b640fa066c0cd23d1046600a83cb039a04620c1c5c332e6457a0becf3d1ede06647c4407380e600542d885a90352424c0be82172d32164cc8b417d802a16c403981a9078e060c1d18319004a1b243e483cb05ee0ba417a909303665b240be82170a6609fc11086f11595085e03981b3002a06a41e582f505ee060cb6485b1078e0e8c1748179042e2bfa0c1c07303520f2c1788183078d05f6365804d0a6205e421d8abd2176153a053c78f30021512039c17d035e00542d480a702fa0ba400a80730f921b2413f87a90b725d0c378809c80e70054053817d078e0bc4bb083b10b62132402386970b621f3c178976105d21b2c039809d0e2e2ca20bec0a705ee0ba417a801502fa073413f814d20ae085ece5828282fb09e400a40a7879606bc00a817d042e029c00a83cb03a20ac2066d1e5215e478c78b9150814f00541e5817d039e073413f80cd014e085e8d89930819b674c74d84f31f35029e1e5817d2dce005428b827f00964c841868adb039e05340e68071250e5a8c0e486c90b621c1c14a812d091213cc10b90bb144e3e6c1118015029a16ec28f901f019a1fcc16e82e5178e099c05342e5988a) (ReplayFast.packedGroup 6 0xec2b2897715d104ee34e85ed0d2a17bcab982450e4a04ea142c03b06e6081c12185ef0be2089c1929a5b03d2097e0008f87200e3e9479d8f6d1fae08bc4da975e8487081c226869d0d2a1c94ae281e7044f174410341a18d4e1a5414c800107be17b40d041e983d266d47d741df80020f7c3528695093a3bd45ad40eb80020f7c3a687590ea617b43a282430652077a027c04f1eea03ac776422580020f7c34a85f30486228a079c04f1efa03cc7ba40c9819200020f4c045007e3c4a0ecc001085e10c47fe4183ae365caa095cedb164100ee01d800906fa1d343a2812b0f6e4f7c54e412b8256081c3a6875b0bda17bc3a282b10f6d04ae103803b044a0c94095869500760efc34e875b0e4a089cca189c48077081c0c181e903b207a401d822504ce3f920f4c207030605c401d8449044a079e1928568830700ec0c181cb16da604c7f2419d89de1eda0c1c207044a00ec224832504be02640ce8101199e518c0f4826b03063f0400085ef0be2696c7fb84270ad205acb688059029e000401a89cb0e0e1ea40f382de84bf097c77381b304ff588c004425f844a099c01d41d9af0606f201dc0091df209fc10387b3044a00041ef86a50d2a00ec24e828504be0c942cd81d921590a16103827f02e2113411285688077081c0b8844d0f6608943a6869d0eb617b434a85ef0e8a0a1400e856900760c9439282b18672091409d4285aae2081a13fc2070f661a743ad85ed0d2a17bc0048a33067a04ecab98724844f0db400441e783ce089a13cc5231e2d09ce95296b484cf691ca9f99e484bb3c2478581991e0d096634a874533ed089eb528fba844b01c4103855d0b8208f2104c59f2a7e1662103c74d0e8a4f9a0f3c22d044e3e2a0f0c5c10b5229aa0ecc74d0e8a5e0cc4987b88383000c4018008803b0074035813482df4b940b7834d0f3664920d1c36702dd02e67208ae50c5e2b9a001c003035a02e20d0cfe31db630320cfc69d0d2a07620c1c19d3482333a04dc69d0d2a026c390417d80de01b492b41639f0e3cec0cc819f1eda690478241299ee6016400080352da2203443297350449039e0738f7702aa3d02073c15302be3d1a001c0030eb6002405c80e707762c446dd40e780061d3434e87fb0172039c00483a90756000c094901333ca06cc0f341298bda17bc33681291626663472c8e51143630c43bf8a2881cf000c53180aa8173000c3a697ef001102ae34e86950e420f2c04dcfab0e49000e0048315000601e41df83bd03523dbc7e48fd91f7a06b47ab4079800600241de80790f3a44bc29d92e480f3000c03c8009035a295a03cc00300f20ef41df80090756085c0558595032606b400483150b6a159c04d95f321b6479c8ee86eb0ad61df4bf740ab800606b41de83bf00120c5490e409ba2be44ec8fd8fbd23d501e60d4800280e7559c380400380120eac9eb80790006002407383330656026c1d582170156082429c83cb00e60f2c0b281a080e7082400482f7300e651c2df92c502ca01cc83d81b880e7224c039834c8157000c073821722f25d8414a40798006002407383ab042e166c2cf9178800700240d98a5701ce00241cf81b5064e0cac04d83ab000606cc7ce807881430bd485d4079af5a0f2c849800900f2126c7a8939d328e058a03cc117015601e40cb80a10012001418a8273040e6644368982700a6465c8b1817c80f316c42da819303824e7403c95ce81571b2c055819733221c5cc3e40ab8b0a5a4c05c40038366039c00481b506660cac04d83ab042e0c54b8994d10796000c3e68182800741e48ff913d232e433c8dc80030156054cba8888710620b2c80a84a50a3e16fa0c1c05329a206cc00483150b0a16c42da8193233a4e7480d8f5102e215bc462900b084a47fc13f975b02aa057c893417da0f247fc91f825d2485039e10b82792ec200241d5831503c2679414283bb34823bac05e81b9092e1254b34819300a6068c0be90e104ce69ac0c191952132039c12c8fc504524664c0a916a83c309e40f08a7684f32fc413c99168137026c35186ab0d361ddc142da7b001109e600483ab2f59078600483672125026e0f08009073e085c13c832b050a026c14ac16503710a1635186ab0d361604723427980120eac0f097ad17e1026e0db809a83c307848bc4273a5c6687a0f0c009322e0cac35186ab0d360e7c10b980f036607841e5425d805e3f1212cd0e10232060c877825908ea46520ecc53503b1085e1d48008841315f42ca4207820e12f450c919c800747fc8dc913d232e054c00141e980020f7cb89987f2179079e7828f8703363db20ecc7231f65072eb7d8f78837f0d5c1a8419d9dfe3e020aec105258504b61a6969f04410466495915e8217008400d801f04ba3d12084c48f09f903ee24796aa8193109c2188ff48177085c90040b98d96640204fc6f10ce5024e03d807f2d9d021e02e89ba80e708ec15d822080c7164c3f4403d9e563dd40cc8f5c802f37540c8802a802b1dfcb2787a6801300540f8803d002a16a40048073002e018c0d492cb2ef65fac0438073002a16c42d4801700c64b2c0d4800902ee15c4bbd97eb088a1124299852f07920ec4c8b87df0fc209cc2c9408787760cd2012c22b00bd002600a80730b7616c42d485b900c64b2c0d481b5002e021c04983b107761e743e4802523ae))))) (q (q (q (ReplayFast.packedGroup 6 0x6682079cb5107662cda075c77f1721039e1b390b681a71b7c3758b7281931bb460c40578dda015a061d90f205502e60cd95bc81570b8c3cc409b875207da03bc5431e4901ae01f881a80d31adc404405982c2236201dc03b30ed013e0718ef2808f00cc326403b8d0a1a0a00dc6c310ed004e117882e8003404c00080470036012c01d81a9002654fcbd08c7c802700ec05585df0026026c0018fe880770004035806f0026013c2b8803b2a7e0004034801b10b2016403b40ab80026984009817d009a012c02485ef201e3d547dc8ac91ff500ee04d8001003600ecb8280588137000400985ed0bde263c4c4897f130201dc3b194470f0218bc2a3967c80b3013c000806b00d201b403780130d4e1d6c00181bd072a016203bda61002605f402680490bda17bc4bc898912fe260431794c680b3160457f403b809e004c000817d00de07b400180592e2a00ec1e44059802605f402680490bda17bcd3096bb158a02e4a63404f9fd2174c009800102fa1744037906d009e2c4c026804b162201da027da61002605f402680490bda17bc5668afb160e63dca63400180023fa201ec10700b100ee3ad85ed0be600240e59503067d000602783bf009e00f40098003013600ec1dd80ab33f62c44009800107be17b4b658fe3175101662248d848077026c05581271b72013c0f48b11007a004c0018001006a034c1dd82f505d21ea4b9080c31526053c0b58059273200ea061c0132d962e1a055c03d0026000c0f1809b809e004c3a6875b0bda17bc336809b07821ea41a7409b8bde17b402780130d2a1d1404d87e51f26020403e84ef1fbe19b401e96bb0156039c1789717037a077a055d7ad16da2dfa04dc04f002613bc7ef803d00060efcb5d8b7e809f02ac01e86950e8a013c06487e4809f02ac02780130bde17b4336809b345209ca055c0eb0156030c004874d035a5fba075c0ab002617b42f7866d01365862073c03d2b9a3c74a6840ab8156013c01e801301ce59a42b340e78d4e1a5407383cd2dee0a5c07599e5034103ae34a869d0e4217b458996bb02763ada073c0130bda17bc336809b079902ae01e80e7002602aa073c0130006039a027c04f1fd1039e2f685ef0cda030a027c04f007a032600980030187004c34e86950e425baa027c013009e113492b823f007a17bc2f6866d033e0cc4ada404f8d2a1a7406180c9007a1a543a287e52f5a004c34e85ed0bde19b4392812704ce067402740c98d3a1a5406480c38e42030a064c03d0026000c34e85ed0d2a17bc336872504ce1a7434a80130bde17b433687250d4e241412282990255013e02780130bde17b433681830d3a1a543928905048a088ccc48707000200d40648faf1f8e3b6c16f403d8ba600f2069c01302c65baa01ec5d10079030e009998d002617b42f796e5025100f6073803d0d2a1d1410387e4807b039c01e82592e1500f607386950e8a1f9401e80c301a60eec0d996b481a71a54a9f80130d3a17b411240c3818606dc0a48b0c81871a543a287e51dce04740b9403d8b16163ca9f82092e2654fcc458013018a01ec03e925701e6060cbb081d90b82000401a85ef0be203ac0b98b131e6600f412e803f01860d147d384e312ae129420e8f7b1e6206647b140c3aa7e030c062988b0e9a1a743ad85ef0be6034c0df42258bde1c94075866d0449039e0e880e6840f0ef41df80ea81cf039c7f441ed8026078e34e86950c6105ce009869d0bda1a542f787250cda2c4c5c24129802617b42f79702823b0eecb5a40e781ce3c7401c40e781ce4e8cb8540eb80261a742f686950bde1c94336926081cf1704009869d0bda1a542f7803901d6690408e87250cda2c4c07340eb8d4e1d6c0758b11051a0eec19e8eba81d711bc0c181d90b82004c00083df0d3a17b434a85ef0e4a19b45898e592d9603ac094834503da05cc0218af91f5a3eda0b9c0130bde17b434e86950e4a19b458980f3000200d403288cd09ca401a094c5c101cf16ac2d480130bde17b433685f1047a108cb5894c7171d00e62d18598802700e49ef8013077a3fa201cc0130252081c0ba817301ce1d343a28039078905ce0098129020a05cc2248ab482e7004c0b98129020a2704a274129840e004c3a687450252078c4f987b683c7081c094874d0d3a1d6c34a87450f6e1c9479789c48253004c1e0822681cf1d343a2812901ce1eda0cec74d0ea60672094c129089a404c121801302ea23f20cec1af035a2c52094d43d0025039e1de8012807736e401d80e702523dc209dc0011f2217dc7f3403b807608dc1158fa880773f541148fb680270dcc9ef819d0e9a1d141b987b7040e11342fc813b0076004c809403b8eb60cec19c817127a1004e0ce874d0e8a0dcc3db824909de17e409d8695040e00ec00083df0d4a17bc2f895ab050a5a5424e801303c6696c0f49311302e097a142c2850e8a04ec34a87e50b350a160ce874d0e8a0dcc3db8207089a17e42b28ae880ef00041ef85ed0bde3f8c03b422780761ecc7ed8b132e5a00041ef85ed1fc62e9a112c22503410676764813b12de081a09dd013040e090c3a68745027605c49d182270339090e2ae8324833b15a422687b682771d343a2837302760674a0a413b86e61d343a287b7040e0dcc226813b050a090c158807100020f7c352869534824f6a158c5f9040e) (ReplayFast.packedGroup 6 0x4794151838d22a20d7c82d942f072242bc00e980a872303a4017815f003a0e648f484ff07221294bdf91ee873310a40354391808a007427f8507094a3d9caca8823101e29fc21391eb323a478a108c21122550d7e8f68391010600747e480010b6247a40c985c306bd0e46151801d0b250e361c882a323ca01ecae1838d035245c21c6d05b22560074074838d026e44ac0aa822311fe424441c8009111e5ed21c8c1ad071f04dc1ac995d22e10a8e15191ec871b147c291835f95c647aa151d1e5008a04dc11182a320b600bc1af9171035a44ac0aa838d23d203b42149397035220dc8a8811115150e3609b835f22e206b4895846f23ca12248f1842707a206a48a88111151620cc45283e486bf0a8c82d802f08de47940228137044601fc0af80e906be47a424491e3084e0ebc8a895cf21f61eac216435fa3ca011421483af2c0a454440f835f2f1a0e160da90ae86bf06d45e642a388de479409b848f092a47a48f182a306be45c2151d1e5026e06b48958155054606bc61a4365835e2f321afc15f01e20a8e11189fc81f7007423c96ad0dea03ea0d3d1710f560954bb691d8826f0dbc8ea4131836a4542006c07f010604147cd91c3035a44ac0988111021a454487d81a7347642bc8ef8315001904c60d6912b00fe020c0828f9b238609148d081d5005e05541118041027e20e44198865111e296cbde835f054243ec18a9a3b026e454400f808b23be1ffc15783d1215e0a8c8f2412f825e0e14098434784860dea16dc2430ae108f61a382668363112c7cd401da3da00742e891ea833329ac16d823c809344ac0d883ca803b007489580490a8e04aa00ed1ed003a174c8f4401d86ca06648f6801d025506660cc91eb06cb17448f64199a1f60d948b880f123da17042a38435033245440da812b215e01348f28bcd0ee5066687d810d01e20664976438bae8a52dc8578c35094a56521c4d79f23c5048e09198b4870b0c540044381896e52da0d8c3450362477c8e190af05860abc599437f886647ba1bbc435085210bc8f591e523c61314080c531296d03ee7e4810109160972000d70533ca57f407d86cd00010d962ea91ec86c325744ad890f11f61c34d4c87a2807300e42f2406b811200fc074802f00d64fda1adc2ab009d0d5e2c8923a86a316549ce434f896e5ffa1a5c5bb03250d061d1996a867f26eca85432b865633bc18183672642064a19dc2432aa90cae18a824a85b31e24195424b80122dfa0b9c2fd0ece1b7c3c3863b03de299c50a891514e6092c3e2823305b205ca14dc29b2d460904c9643398012068219bc51500110cd69d48e5086630c0caaa8ef906ee4352193c65926de345c85d81cd06e252920d0d34704ca2644a34956102f64d9c12687e70b160e8c92f8b330dda2dec5ab8b8130822df448585e71f3d049e9c785bb024e06842de8b708343049cb418baf00e22ec40d08b97171a023c2d68ba0834312945d789bb171a16845d084d50a961a4491c8ba5330213f2093c3312d06068412883270f02049c28a95492a6a2d0c36d86ff16661d9c17e8b730b762e3c19585b717310cae20085e90f8e142c22a892f2eee59444618be70cf5049e2dd83270c661b740d083310f8e049c28a95492a6a1bfc5998b6916761d9c17e865f0a42248a093c1a12a6a2ccc16984a5064e1ae47b48126834301c45c381a12d0601c43198b21075a4ab433685bb13760cac2d68b7e86634c4c5a6432d85a62c82195d0c724810ca62f3863b12210c9e0388b8684f74d6440388d52d8217242e29023272905be2a59a5c8137026c073816502dd00360aa827b055e221c418885d001a2a2a0b7c36702dd0c961b38008864368a400441e180120784b448128863f0a9c8ef431da7662e92189c4550af50c260758b950f062ef2180d7a507950bfe2e8812a85bb08c48d341bfab26254ca94412b837e04ac2c582dd16f90b96ca38a6a837f16b416e81bf17150b2ecf482cb26dd06fe2d585a9037d0b7e0ff8d2885bb078409582dbb0ca0022165c4fb09f2442a085c3bb07290006000810a80f3000403c4277800209da134c00104d10b1e00098b2856f000489740978002025a158c00107210a6600098f2852f0004c57428d8002260a13ec00104f90a2e00089ae850b000425042738002136a133c0010739097e00088aa84bb0004c2d42598002648a113c0012c2908960009848813b000404e420980025cf2103c001096907de00082b68247000409141ed80025f1a0f4c0012c11078e00095f083bf000429c411f8002047a0ecc0012c2d072e00095e2837b1ad4cfe412b8ba600e601c8129025616245be412b8b5a04aa0d0d683170904ae0948b89025204ac0de8b8a825704ac094803917162d340e58b850d960fbc145968b17022ccc5c185e70d760ecc3768785265a257453c81a083971ad49aa81a18b562d9a095c12903422efc2d585a90255068609481a0837f2d9cb948b7a83432e2c0d081bd970e53645bd85a50c262d9a0d0c79126ca4d1c1b98b3d16421ef43dc926d0c561dc44a792531701067e36f8fca833b4d94004418387a2101a0bed947001105ce287976282c7262c98241498d6a1b045af413b973239645db94d9171d04ae5c9972916ed04a62e085a90479020609c9461004e02041f84017ace6005a093c7810c6623d43a1411d8dba)) (q (ReplayFast.packedGroup 6 0x6bc0ab852323ca087c09f8421106e2094026403380220a8400581ad225606a48a88111035e42bc01991eb02ae148c8f2843d23d230d4bd74033835e0044a9a800b0a3e06a48a890af011a06b48958111003a112421f91e923ca1c0cbb385bf104620842b98835107a0624545804a802306bc85781a922a2003400891eb00660884307805f0892111421f803680bf002c28f801d06f500ce00891eb0016147c0d6912b0352454408881af215e010400e802903a6076c8d08033043a696c8f2837b011a112422291e923c65d9c1e89480806f47948f491e307a2409a008c1a922a206b4895811102ae0a7c005851f035a44ac29191e5002247bc0ab81a922a204440d790af001a00747e48825009a52dc8f18037087a47a461a85592eaa08dc8d091d503b62a8c09f85bf106615cc41e8325138500de088803704422a8c09f8833107a106c2df83db0ae6224c00489c2809b42bc25284b72b2a30d48f440378052087420f401188820aa430f8304801700340d49151035a44ac088800b23d601d441b8825035e42bc00891e92ece47940268c3523be0234bb491c32e7e0a8401b8847088210448f789532eaa468201bc1a922a206b48958111001647ac03a8833002247a439481af215e20dc412808d186a032c26684d5094a5d9c8f288a502ae0e2c8f18559006e11048f78727046e2e3c025c32523a900de8f191eb08360f3c14e4011a3be06bc857805f0022012c01b401180220034423401180be06b489581a922a2044400591eb00ea20dc45881af215e0234020800d003a3f24212844b088610f48f191e5006a0f441fb818300221294307901d03a6441c2df8573308a0024b11807923b1017e0d6912b03524544088800b23d601d441b88b1104a06bc857808d0082003400e85b900be01bc212844b088610f48f191e5006a0f440c180110c1e40740e9822113560a845b78a4b04c6416c9e2810923d9017e2d88105035a44ac0d491510222002c8f5815723be06bc857800d039a211c82291c305860abc4ed8967030a227a005c1ad225606a48a8811123be06bc85781bb001a00747e4854702ea01ac00584cb020a021482291c305860abc4ef89d9040605142e685330a5e20a47d09373056e20e4477835905f600244e488651102576c52d831a801706a40d7806b001a002c0268846801706bc8f48c35035a44ac0d49151022242bc00e8fc923ca03341b2842900be002c41b90fb15160c8c8ea406b8892111421f80cc80bf2094458978d2ece0fdc82d91e901f6478a01bd1c305860abc4ec400d801a45440d4838e801b00348b881ad2256044403581ad225604dc0aa851f028220e4432805f06b2088c03f807b010606bc29890af23be00dca2e82451f3646848e182af041901ae0069171035a44ac088807f00f604dc1ac8223010601ac01b914528b901b68f6848f23d101ae0069171035a44ac088801d026e088c04195ef0f3e00de89581552f1d0036006806b006e123c8f6403780da42bc029813702be0034035817b00be088c03d801d23d202fc0c980b90a3e025442c91ed21b2007c24a80372e9e025a05fd1e9003a170c8f5853115c502e603690af00be00740c985b1012a47b400493310b29025e46d91eb23c2155204ac51f01c64fec149406d826e06ec006806b00be0d6403d8fc92ec21b6404a806d2de6131c04b83cc812b121c8f6406d81b6017c09b835901063f240f181e90dfa3d242104037891e12548f4820523c50036035846f02f604dc82d800d22e209540af8ec2801b06bc82d806b00be04dc11190af00da45c40d6912b02aa044400685dd006d00360d6912b02aa038400691e9085e10d48f191eb2b221294080400d801a478c24491ec801b00341bf406da15e014c82d806b08de017c09b822300fe01ec00e815f01725b6c1d784a509a247a406b86cb139a4bc48f18433086247bc09091ea80d7017c09b807b010600740368053215e025403584b709fd01ae8b880e302be05ec111807f00f6020c8f480ed00d602fc12e801f094a5654411880f006204d487d406ba2e2416c12a806a84bb45c406280bf0046106c28f825d05271504895425d81c60444b6a883706aa476414991a0812b01b4857805300be04dc111807b010600747e481ad22560554088809520b602fc011825d23d230d4151841b0a3e050441b97cf07110a8e8f48c35026e06b48958155215e1294ac8425d9f7e5aac25c825c812b04dc0d6912b02aa01ec00e805f0446020c01780e1012a47a427f84a52f3e5e348f18823001a0dfc407409581c200bc09b81ad2256055402f8223012a03b6217838880db017c09b822300fe0074bc384bb20b647a401780ed00da45c40d6912b008205540888a8b107220dc44797cf272e0d8c8f184350f3e64748f5406d80be007425d91e92f0e416c11181b722560ddcbc2405f81064794151838d22a201b48b88137035a44ac088835f106e209402f905b23da00747e489c7000242bcbb391e880bf0e348a8802f026e47940369171035a44ac088835f106e0554151807b0106007402f80ed01c213fc25f90ae80bf0114111807b0106007402f939723de10ac213842923d6478c8f483f90cc6141a1afc1ad151644aa036c38d23ca011409b822302be0d7c82d942f005e03a403691e908524e62036c08300da01ec03f8223026e) (q (ReplayFast.packedGroup 6 0x160c1b9934724be0f14c06823b0241003601c81cf22b600e400681a5274900369a3858306e6456c059803902ce64dc1e2800d010608fc7a6824303a215a2006d15b0072059c2c183730f220c2c32e937506221a8c11081c7001a3d32059d15b00720c2c0d29375072e0efc16a4039a2b6160c1b983cb0476098c01c8f4d0166529417b8f5b1eca08840d98310816700e41b98f4d22b654dc2c183cb04764d1cb5180b3026203fc10892a503664374832810e81670dcc1e380391e9a090c2c183cb0476456c9a392a105f206cc9d2403984c6160c1b983cb04760f1c8ad830b0f9e00e4121844d03b2047c09b88b30166194411080290a3902ce1b983cb04c600e422681372a6e0024599858304764d1c3d781ab0c560b3c038877901662e2c0cf8b8481672cbc5d58bb7244e2d1a01cc3730796160c9a38263035608ec038803901660be40ca93a481671f3c3c8830b06e660044df85830796098c0d5934710c618ac8ad9537254a5a8c038879f01be03fc1738293007207ac1c182950b3616542378573051a04643588bf1237e062c41f8841111620741b180b3045e4152146cbf105190a569ce90dd05190a4e01c819583e206541a88192851b2ccc5cf8b3f164e489c5d141ab85ee06aa131c7910616693a12ec16b038104867a68373089204841e341e3b1de51fa076c63927ed02e607681e2815b1d8c05640438172010a01cc0b90071095605c884c843b02e4165421b81720c9a109c0b91f31084605c82fe825702e409540178172005a01ec0b90079028605c80a0838f02e40e3420d8172211a102c0b905dd080e05c910a83eb02e417641e981720c1a0f3c0b90519078605c8a9c83b702e44e841c181722a4a0d5c0b91ecd069e05c8606833702e47744189817236120c1c0b91129051605c8c84828702e4945414181722dba09bc0b9162d04c605c8b04824302e457e410981722462080c0b915ed03ee05c8ae881db02e456d40d781724b82015c0b90055021605c808481a302e455a40cda0f2413486740cba276449c2e19138818f129c90440bf83c2070205cc0b906ce3e8205cc00912ed026636f9188812f694c19a409594a6430a044d29d0fe101d600582c3054e2cca039c6e1340501be3ae875506ce099c19e406d8dc2114426784ac80d71b0437587c128e2253c4a388bd118e492c94d91cb25661fc405882ad0e66657a032c25305b1017e471895d1e3e15d202cc0091689013624a8666809308cc11b870e808f015c59940438f3a4ecc10f92470dfa086c131841703ea3cd40a59550807f10fc2e895de806f0cbcb51401d8b820f4401a80450462019445a88a107ce136426680472f2a1e7c28f85668023010ca48400d9eb61892000d7050002007cbab400b806e42bc0988037215e01348f4800b22e2012482d80e900224f9400691eb007e44ac0a9801d0222066c4b6846f097647940d595e0809b012400893e5001a47ac01f912b006e42bc0059171009a45444f681150a3e148cba291e4809300348f5800b22e201248f485c300b1012601b8049215d016600e805b006e42bcbc3800d23d6002c8b8803f225601348a8811500d9013601b8384802320cc0059171007e44ac01b90af002204c2006c03f003a3f2400682672ae214ccb118566801b00dc857800b036a438c0059171006e42bc00691e9036a4544078803f042100360059171007e44ac01b90af001a1dec0b8817721f64754b9388391062223c42797bd072646848ec8ed720b50126048970523d900fe01b81b7215d00de00583c90092147c0059171006e454401f978321f601340718059235a44aa02cc14d0093013401b91510016012401b9151007e47b4026801d0b02016402f905b0ace5eb49508fdc80bf665cade4059806e45448f68581027a00fc063800d003a12942df938f21562f348f4914b0892026201fc03f0a3e00dc8a881b32256002c8b8804d01c6424201fc03722a2002c8b891ed00b247a4c09905b011247ac0b0804d1f9a017c01b9151001645c48f6805923d2604c82d8089005e477c0d9912b0b0247ac0b0804d007e003400e84a50b7e54d4599938f055e607c8e191e50442148c0e9914b171a050cbb683ff106643ec08687fe80bf002c1e44059801645c48f5804d01c600742e1843500b2016e28f8192809b00dc8a8804d036644aa026c01d009a475402d91eb23b20024915800280b700dc8a8800b22e247b402691d5034e604c8f4801d00b50136005917102a6002418a91ed006e4544071803f003a0134bc191eb00b647a48ec833323422a9cd3283552e8210ac8f195c923c9016e0a985c3086a064c28f88d702850136004831521f601ccb934037806e05ec063800b052900de0bd800b22e2038c87d90e3006e20ac4288fec8097079c2b84037a1f6002cb0091708023054cacb400b835a44ac0d481af22a242bc8ef81110022470c16182af0016208c41a886115165c9c52d91d521f64684197803380122cca005c1ad225606bc0d4915123be002c00891c3006647ac0ba90af055e0b0c28f808d001a0074b9f8a4b01a2037c61a905b094a3d6c8f491e508921414cff8401115a51144f24033a15e0abc28f81570a46565c8f28839106e2194412973f00b630d410991e90c1e607a008c0330022017c8f5401180660044005851f035a44ac0d491510222) (ReplayFast.packedGroup 6 0x1acc2f386df0f861dfcd2687650c7656043e9895d12b256842a585530aa20f7ca048909121e4d3c02485fb0e1a62a44ff84cb09ba0af408e81a7089e116424e8fb12ec229a454684191549069e48b857504da14444d38fb0834b0cac359801509b2114c02f88bd121e11f4b1f863b30bd067e1d1967328d206445c04195a6ca01620c8c00929aa28741a4418fb0ca0024098c5a90341005e0ca81310daa0e8c1328071064239640cf81e71cb2067cb39818b002e05ec1a48008802f6a14ccd8e25002e063c00494d5069206440d38a1c802f063c00b800913f2574c209419f80120d240bd818b298237620cac26507462e149d08749291a2ccc376818b039207c40bd999b16f5059e0f880ea826307c41d1926b26ca1a6c19c8062821f0cdc093403b8a16205a010d4f708de043c010963b075a4d1c0049871167a2dfc03886df170e021c5a68b670efe1d9cccf82fd09aa11544ae88c709520fec16b803b0a8e022428489aa821f2e2cb1d80088043005401083ad0f92089c04d80ed80122e2a010c01529ee1f2411386df00e20eb42dc809b001203ac044938d12ba256c4af887511f6201c0108359170e1e9c3b38b3c804353dc03883ad0b721f24113809b0012022459985b506564d1c36b80ed069a082c01091430b9206ec1e182cf05d608843cd92d30df6093414b928305650086014802124321d04aa040ed875a06b41e34089a1960caa03cd1f908966182028c79d056d00e6315863303ad005601c8d9f002a16ec6c740158072367c2d680391b3e16f46c08051002a1c1c19584fd09aa16dc1ab4051802a00e46cf851f13761c1c03885bd1b0216b419584fd09aa468c91c40398072318c028810f29fa0d9cca38089069a659c3a58b5702ca29ac07385c100f102260288d9b0072318c00a820b043e365cc66931d12b6667a028c10f00e2367400a837d0d7a586c6c74039807218ac0448d9b00a260b46ca4051802a01446ce86b501da33243e88d2b307a0652076c01500a2367435a93650fa234aa044c01500a2367401c862b0c7636540878f2117d221c49b28d2a80a3043c01c801500e2366c31d997f1b2900e600a86df021e00e469583b300a20eac1d48d9d00362fa2028c10f060600e469582530766005438380511b3a01c46cd877f218625744ad890f0cbe2fa4b328d95307e22a2028c0150dbe1ad44aa40159b320054d14810e802b04c46cf805118c600541d98d2b00734d9408740159b32059c6cb808900a2318c0988d9f033e366c6ce86e90ec6292452685cf12b623ec00a82f117d221c401c8d2b26ca332200ac78103a245fc4ea85c100164c8c077835906ce00543d28009087203b2028cd9d033e366c3b18d99011229340d28d2b33d208741b386c70d9a2a646648d9500a22fa20d2d4fd021d067e04482f31b3102260b38d971b3202246ce943f1b3e4ea44ac8805021e166caba921307522fa2098d6831b3102266ce8d9b0ec60cac0b38d970f0236640cf8d9f0dca06946c791a302624ea4315862f0c6e18e44ad895912be365447d8805100e1d8c5248a4d01121724a8980f113aa2fa49cc8f2100110696ca3810e833f16dc2c887950ace468c91f416782ce043a0cec2032949059e6cc8167345236720b3d9472d06367c0b380052cd634ac3cd81fd32ce365410f86bb0fa2318a0b3c0871b1e059c6cd87632d06533c6cf416782ce50fc6cf4195a68e2fa20b3c167001a34aa0b3c9a11b3a3d94bcf940b1b2a1aec3e8943718c5043e0048b5681ff114c26c8476810f003c07f8b7d0316353408f8195021e38e4b418e33010e542c001411f96fa00241d5800f823e38e400792bb01fe4e3c0df400f9c6a047c71c81670b76003a0b3c11f0b5a38e208fc1670316353408f810e82cf059c03890c532d638d47178e330c7658d467684d7034a30220b3c1671c660674d1480fe82cf03fc0cf8c09033a01c40b38e391c6a599471781ab8d6606aa0cfc195065606740388e3502ce38e40c5819f1c66071c67681d912be201c4ae886d034607941b386b91a9a0944ca39a0d0b9206ec1e182cf04e90766d2999471c39071e18a80fe835718ec3bf8303146a667a0d2c26b062a07bc70b419f84d606740388e3502ce38e43bf818b1a9a4e84d14877519da38bc17e81ef2b62469c640964b33a5059e0b3819d8b2a06560c5811f1a99062e0ce8b7c801f003c5f7818a801f1e7c2b39a0d0656387471881671c6e1d8c2de81951ba2003c20094b51c5e3644a0c92310e8257dcabd4167ad06059a0cace370ec6387471985bd294e37420c5ce330656683470e85bd1ba21a44717818b0c56641ca5b9479141238da0c5cdd11c660cacd068e1d0f06059c71b86152cb60afa0b3c0711c6a38cc2d6832b0b7a16ec6e88e1d0d2238bc956800316f904c6cbd83e282431e5ccb3411f81fe0e0c2e082e516f9043e71b811f1902043c3e8411f9c6e043c098811f0f0a38c2087ce370d861aec604810f1c5d047e71b81210ed6264c08f8cec82430484a66413182421e6c10f825532ce38746ff8cec82431b943758e3103fe374208fd9470661043eb3280ff80122df2059d355173500e63b3877f29e100368ad858306e61e4418593470f9e003401c80b3079608ec12e87bd300260340c1871d137e087ca8240b3820a059c0d88f4d0892178c1a34039801a)))) (q (q (ReplayFast.packedGroup 6 0x88c0008011226248440ab803722ae04440b681af240a42e401f91f1051e48549018abd018d00fe00083c100160aac116904d234e0cbc004403d82da177c0224037b06a0002018d83522ad00b60008feb2c16046c02896e6803b08d4118822b23b2469c8e38289006d0006008913122f600c44989157000217040169752800324c48ab8031003a48448bd801122623fac9098b7f28aa0004831803d0a3e148c0449209303e12dc21e878d083608243dc8027000a04e201ecef110664f940a9808b12da56dc23789ac806300c4b64803d042267d4094403d80625b2400292132f5a16045f94031803a3fac8ab8a7d242604ac0188001b48e67949988000806345ec909812b002244c4908920d28aa016c08a401da2f6004489880411fd605c400e9461026a5e0c1339213062a009c00f8a7d0a6615b42e8803f2caa5c142b39215205a481c3cf81ed006200d482391f0803b00748bd802d0b82004489897832ea6455a00ecb7f242645ec0188171002244c40a98feb2f0600fc8ab9209009e15a44d8856700da10942269207241a485401a801d234e00f48f8823701e9013e7f5853304cd01160838266807b07b4ad2402d81e200b4906403181d20604831402d81de03a4071802d23b2418c85c84e7012100b67f580ef01d2038c8ec906321725e1cb798483092207da008c1ad22f6061c0cf80310b8200f490894552426049c1e381b322ae48140db816902c242e4046835b23b200b40c19207242a00d4022973f10460044098403d836e06cc8ab917b030e42e404680f9241201a48848159009e48141ad91d9007a48342538810809f03e490481b322ae42e40b58187009e481207cc16b006217040a691a4806345ec0c3803124120f1c0d99157240a069c0db90b901f2056488492a506da14da07cc9bd008b0abc0984031837a47c40d381b322ae01a4884917b02b200c40b58045033e061c31181c32876213c429881f0c065b7490a920d089a09142149767010a43d485c80f923b106f60d38069221245ec0ac8031029a067c0c381c310aa5e9490a8025026101a60d9915702d6061c7f581b7240a42e411e804f811a45ec8f8815f1022013c1ad84a7055e47649068069238d069e0c381a682eb47c41178175234d069e909812b16fd067e07181b72171061e0b281b3140d049e21884390856049c90392152412122442b84b7069e21accb084fc81eb044402080f12f6d03060a78155010a0dbc8f84091aaca09ac04880f51fd603041408291234e081cb79844705420b8c15c921514b217848e39207241207540f995c1041d06067f580f101de038c90691d921725e1cbb086d909060a0410381f72de505d68f88feb045208cc11b91c723b24854ae5827c82630d148e34127885610c490483d3240d047608e85e302ea0b6a08ec4490bc60dea064d5e110760322083d8c90ad103262918600805b091c2218107005901b622495d680d308ec0e0406780d22e2c0368b6700ce2e249ab808680db019c5c48b67019201b42d88f39034d01b60368b86819301a45c5406d80d22e2c3e1806716ce114437081c717124d5c5be811d12ba231c48780c916f650140368b831666252c97d8b41170103269ab8b7d12ea25c4064411da8ca16c45bd40c98a3e492c08e859d065501b65b384510dc2071c4ae88c7121e12a40de83fb0c562a847b4406980ce01a423782110b3501a62d681d680cf049c02fc071170e017c5b381c700ce084486296350fd2135c34d813103fe2d32033cb6708a21b840e3806708ee25740ec406796fe2d9c5c081dd3151017e0e3846f0e0e017c3ef806709fa48ea033c12700be1f743ba80050f922d9c22886e1038e1adc237806707460eb45a6822701922ccc0348c0d04a207ac0f386a32142243ccd2829927163c0c1388fa280d31f1c22886e10d6e07f4194406780be1dd4002807116ce114437083a3075a019a02fc19f042201a40388b67038e11bc38384fd024e114437086b7177a40141d183ad07562d4459680c9334a2ccc02f81e30b622e6a034c071038e11bc383823f09fa2dfc8049005024e060402e92390aa60e8c1d683ab16fe16c45b384510dc2071c35b81c9112e238c478895d0b96629c5ce8b5316622d242bc82512c7a061c034891306b6230c036423f8422067a0c0cb7f218e06020cfc07116ce114437081c7024e0e8c1d683ab03ae1f8ca54869b00ce07fc58d8b39033e2d3a0ffc4510dc21adc11380c903fe2cca113c7c716622d245d682510bce204c23541ff83a207fc5988b49155e2eb20ffc4510d6e07ac0fec251164107ae3e386e10652079c48798bb0639079e4ae85a9034d019e5a88b2d00b22ea43e3825105fa4bec0338883059e594c4b941e3977a01644c38985165a1b841848b7b0fe250144488bb117521b3c16f41dd923e492c0ecd8a71715075e237870709fa071c91d41c988a21b8435b88bd118e243c48b847d239609bc039409587660b4c04a41c7899e2d9a0dfcb550c2e2d720d3d46516f5069631590c8809705d42ec804a833f1d9c31d81ef0f89018e0ee806283230ea40f1418b8a32005a08ed96909b21adc36f88eb123e17142e587110e1a10e40b080ef046a155a07fc8e312ba4d0c2bb404981fe017a00bc18f268e09940c580710656005c0cf85f5074659cc0d286d5009206445c3404988de) (q (ReplayFast.packedGroup 6 0x640e88037174e2cac2d585a30d7e034c5b98b9908aa01d201bc4d72952007400c877f00e2423436f999f034a0d8200bc6c90439001600e80190efe00dc0028b3d00921b2402a80170b160d0402f8b4c802f007400c8037002e2d3402a80490d92001459e877f00bf0de410e8b3280ab0124364846f00be01541d6806280ab00dc03d8b4d00da017c00e801900921b240028b3d0eea11bc0388055164207bccba8083166501ee02f85b5002d01b601b87751701017e02486c9003a00dc3ba846f003201c40298b4d00be2cccce9936f089666b403d821b0ce5017e3bf86ed07664cb44ae8b6733f22e02029c3a3000101265c280370eea007400c87ed00be014c2d58b7e806f00dca34803700923e5c03685e9014e00643f6805f006e11bc5c2817f1705029e2da804880db01242da806d04d6007405d801880db2dfc01b80a700da006400e8b85349202d458f406d88de01b2053c46f00321fb400e805f333e2574487963f0c5618cca3c979f31e22e0a024c04908de029c2c999308093047c01b80a716fe00645c284530dbe0122053c037042252a201bc0a9006e006400e80a734922e042f380bb96ce02d637598a712ba2d34cd28b20815300dc1d193a1014f00643f6805f1709020e25282e901b60a6c27880bf20aa427c0a781cd01523f34abc407584a2179c3bf87c324a100de008846f0032007401b832b00a601b65c299310b6a164a029c6df170218ecb1f891f2496693201bd54100a61f941d1806d0b5200da036c053167a2e145c08b21169a50740e8862b1409014e3648b850b4a00de00e8b3d003206845bd897517022c840b98b4c803300640878b8a803b01c45c38019801200461d58000800f00040d681d1005a0ef42d881af002201c4121801d0f7a029c3b8859503c2217c0034011835e06a42d881d100da0ef40d681cd006e08342128019005a014c005859522c247fc89e90cf0022044411980e5105a4472025d2170556433a00cc037041a06bc2dc85b103a201b42dd83bd035a00b40e681cf03760eac1d683a30102002c03a96a317160064599828333965b9c5c280b505a60ecc58d4019971602fc50780d301062e145bf8019211a012a041d32b0eea194c92c401996ea00645cd404b96fe667c4ae890f018200e43864037835e06a42d8806d0a3e012c06281cf039a00b405f8b33010607441de81ad001601d47cd8239018e0eac1d680812dce02d428982ab0176433484580372165031e01685951f1a5f5c90e40c5810606bc2dc85b103a201b41de81ad039a073c06291bd005a16545c291b7000d031603681d10b72020c8de8b7f035a0eacb738b85233e030626a8b668097020c025406d877a01b205fc2c31f6a06c474d40b5a3e6443c18b91ab2d460b0c18f8b3280d724f4035403782aa00da04fc36906d60212049d035062e4152048c30d32a102365ac8b6516aa0c4c5af408b8d961114226857e811300c401680be8103002459e40418082414a03fc12b0bc901b60a69663001101a63c3888480b72d8c0338bb680ab6084c4580c532661c9c03e807b013d01461d88000809f0134018804f00a219a475a820c80a300c4a0a404f8062020c03d807f0cd60514393811d282901361b9803c80470ea4011404584225eb201fc5ad069500f61e2802d078d00de11b82a4806b07d482c40318f2260bc5308373005a0f1c00682f100e20ec2016c3bf000100963bf83b3128a2302011c1a306ce456200ec78f04861ee2008c1332cc100060089131000244240868151025e0044898800122123d3c4144001800200c400891310222000400e920d020a008c0128449018204fa012c001003a4834082802d02da004489892112bc248242ed843d303e12dc0ae84ff0d960812011c839111e008c9088001003a4834082816d08920214111801122620304016972f0f3e03441b191f080470004022801122620444000801d241a04140b6808d004a015407080e520c647640c18035240e110c24597c1010a55a404980231e420fca01ac01d241a00040b68183242a20e44478833002244c401a91c7006e482421e81092a3247c201bc611019100d6000801d241a04140b68011226201047f59057047610f490483d101921ffc30781d304420aec15a81cb0515009604680112262055c41b882510660444000801d241a04140b680412e7e0a8401b91d903064854baa91a704820214221843d240e482401a83d1019200943ff860f238e074c1104037802244c40ab882500020074906810502da0104bb991c70362485421c82352eaa5d042ee91a7240e11ec831401d805a00040089131006e455c00e80df020603dc07e800b2172418c01e921102ae10d401f84a5094e4824a5b9207009a20cc41b93e5104a177405a82d12e7d013601b9157007a4844008913102ae565a01fc01117be44c201ec001003a01f47f5803d2425007601680011fd60074909960b0bbe55c408d82690acd00769088435002244c4020801d02ae00fc8319605106200dcacb9156807f00740009213242200448988157006e455c088804d240e00fc85c8559053d00fe0d78000803b484c908803722ae00040b680112262088c01f9063009a481c00e9215157a482413c8045835e42e200ec237003a47c201fc223000205b401f846f08e6481c040817502860cbc16e9214807f) (ReplayFast.packedGroup 6 0x16e43bf800300e6025401286291a8501ce17083a9222900963b1877f00e6394404a8629004a095463b40959be62a446134073a7521b944ac94cd017e0b32038c065000601bc03885b5015101c672c876300062e3c59580d30d8616ba02dc047000600e436f805b00460c241cf8b3d0fe201ae4ac88052fce01ea02dc6df0b7216c403d86b52f3202cc5ba404780d6003402d8009010201545a682fd05c2011a035c05b007203b202dc33b066100e6b4185bb077600e403292bb17da028c0358249271e19c43b88a6f117616f492696970f1616dc3e5802d04ce0254021800d322e008a01cc5b70b7601942de802d00721e5c02d92b1002a02ea01cc5bb007100be201802f290d01ae2b487bc80cb0e84032402f805e6442032c2170045016e1cf824a80b3001c02d802311e6016202dc1d10ace06b413f405983a2159a027c37d00b100ee0cc8069164500e60018023802e2dea010c0172c3a2dea00cc017328e2dea00bc0650f0e00e45a68019009e008400b82fb06062cf4ad88b3333de034c3b585af0d6a2e1200bc01900722d3400b83b32fd22ccc0d682e12829005e00c8b4d004201cc59e80390f0e1fd44ac8805009e599400b80a52609008600c8039169a008459e83730f0e008c1a69887027a00ec1bc8b328077013c03786df33de64e403880750bfe100431581fb2321008e59e82fd0f0e082cad8803b1665008600c81910071006600c803900420ea404d40218f0e2d3400c8b3306f22cf200cc03904ae0b84010851f33de006401186cd0dee02ac02d8b3d0752652c12f85be80b7016c011801916fe00e45a699ef32721daca6782570f0e01ac5b88b6b0dca0b1ca6686c116a901ae3b594cf33ce082c37b82570f0e51940358f1b12ba19fc48484b1037e09645cb405b8072008ccf3820b007767bc038993915da01d2011c03933de034c99e8959100a008c59e807b2fce2e12011d7f70071006601c8b4d018a0064cf780d303a264e40118b3d05fa01ec3b5805b175e00ec2d18b9880b71e1c8da402384ae0b841d480232291006601c99ef018a034c02d801902925e62062c6cd043902963b48b80807301ec052803900c903061c08624814b019428f8021009e0c2403d8b8716421d8c36194cf1e36021c2da8b6680cb2e2c010cb4d00f616f4b4180210f164ac459985b72d2e4e3c36d80a516e62ebc5cc806524362cf42a39508814b147c19f8b3d05fa1dacbf380a516d62dc43c480ce814b1ad4786808680435a0c2de85ad16fe029472c8b730b6e00845cc40a5970e01ec35a85ad16fe4e3c3b187830a964c144a688fb0f4618cc5c140178d6a005a039c38712b256649da92688037006c05880030001017e0be819880b30e7c01e401b80361b8c02c805f012221c45a881f10612065404886b90ed6533202fc0591779006e02c801b18ae01cc4a3924b19661b7c0f8933d1c4d006e02c8cb30dbe017c1c1801b01e605f435e8e2680e7589402f405980b200cc3cb85ad1666000c88c4059a71e030437182d30b5a390435c8059018a5f9c4a7886d121e120432f80730e22680405284cb0b5a031c2d98009176a2d8400a8dbe818f00245ba40c580120242060c79703f102fe9a7880510b501963b582fd00c902ee5f680a30ade49349ce40afa4da2c82056c00316fd009e285936111c22344056959b134a02ba00fc027003e052c90c40b5864a00f2042c241050e0804188805480a311340bb8084800b0014028405b800a016a058c005025102a6002813a814f0014b344097800a450204ac005165102460028bba811f00145974083800a2e4a03dc005171101d60028bb280e300145bb406f800a2eda036c0051319018e0028bbe80bf00146584055800a0ec2029c0050b3501260028baa808b001472d4043800a165a01cc6bd170900de0028044801f4c1c4a7890f118e1ad426a92ff12961ce45014005800a003a010c08f1709007600e80b11239007682590750b863c9a00cc0191cb10046aa4879103be5424090846300dd00160c785c100220b94002401980ce2d8200bc6bb174d00562ca800f80a6003c008c0090009003e007801104e664541d580e702ca007400c8071065668a40028015002e555c7948900802f068c0f2836706061b7c0d586b709b205bc71080172cca0d4c603809518fd005e7108e232cca18cc603963f04a2248443492628023003c1d580e702ca0d9c00e80193452001408f818522320d34b31879b0416004436f90e501fe30cc71140119c4a32fc728400fa5120064038832b34520074c8a827323920054d2e8d54800b00140088b3c800b00140c5800f1666006400e877f2219003e00286d50032005c010862b001e4dbccca821b089613dc5b38b83033a17fc0038b7a801f003c5c24021801e674c5c2400f80321fb4010801d001e2cf43b3877f164200dc021895b11f600e43d1404380321b7cd26801c806f007400b8b7f0a962dec00c87ed00421b540078b3d00e2667c4ae895b281211ac5c0877511f61ae436f8707167a1d9cccf895d121e010c01b8359318a2e0a01bc79d01223544c3a400f8032005c002991516fe68a41d5801d0efe0d9c07381652cc644cc5bd90c7012e257c13d800e800b001400a40178022001400b858f0029005e0028017006e1f9c5a5403783162d3200bc4d72952007459e80170ece))) (q (ReplayFast.packedGroup 6 0x240118001000a001c005933d2752519436d86ed16664c9c030821f16e1002e004802312b2201400593651679002e0048023268e02ba004c1f10011001e0008051171500060058007001a003c000808332d2389a000c0110001003e00380232cd6003a008c00b34a62564402800700464d1c04b996902c653f400d4001800e00045bf80150122152cbac400f967a002c0038b7b00d6694a005c007004600b45c540018b56001c0119365000e008c2d181d1001a4d1c03385c1167a0004007800b0776007c0428011254a4ddc0db80bd003a00648a39177002643ba00cc1c5209221449f28018803b024c82f4019afb25b6c847401183a2007c2e080070046168c9a3800b0372016c1a6400f800e0042005cb33000e008c016800b05a601b4592803b1661001e0f88019000d0036006800e8037006c596401180464e942d582110046168c016826102f600740d4801f036a004458185650ac6497c09b821305921eb43d8988907ae0ac200fc01d042217942d4801f036a16ac01193470016605c002806721120084814803c80430a84066401f84220074167801f0bca0b3c2d48300803f43cc018401d842206d4058801f0b5600bc00e8067268e61fc02580cc803f02c42e0803f0b4616ac2d4802f003e05ec265934700420076019803900390086184809701322e745bc8b9508aa1b849b89690803f002c01781b30bae000402783bb0f7a44fc0c1401d840600a200bc00d2aaa001a008c06700d2363a007c021000d0026ca38007801202040118b4d000201542dd85b90b6216a45bf8011001e001c599400f85fa015c0318b79001e2e72003c0010012008c0a685a901020154008805d000e00945bf85bb002e4c849b9800b04320074a9281b501b203540a08203135610f422080cb02323e0c86b401d8012008c3ce800100aa020400385bb0022005cd279373029a5fa412a82a10b5201742dc8067004a16c434f82c103720c64967801d13c200dc09180cc803b0194bff90fd2e4a1c2a00bc02304aa1e740a685a900ba16e40338007004a16c413587490eae1d74186830f1356005c00e807d01aa107418c81b8803b1a4c011825505421e740a685a900ba001c023801d01b20b040ed8f490816080a00ec0230b522dfc2d885b90372048c08997c30039005e12b82c50172082c5b297db16b9004601185a9004a16c42dc8b4d000e16ec1358017008205343ce806f04ae011402f8053009206d410a821901b2050400f802b00221d243ab8343009a0a141ec989500865e1c4d587091ff2099c259854300ee424489b9129225a420c013401180be0114d2780110069007e092801f0022035a037c2fd1666015c5c5406d96660b4c047402d8e0e00b2034c7070119004603c8010800b001400840658e0e096a02fc0ab002100d601a801080b71c1c4314053b3ce0042028d683002101361128010805300a40084049a78e0042023c7072585011637b801080831b34008403d8e0e0be201cc4fb002100ce27c801080631c9c008402d8f2e4ac40169365006500b69a399410b5a0044004802d065a002a016c025309900a60029322803f1e7400f402782be5b4a008c0110b8200a2008c0110b76004472e8031008a18a42dc8dd8802300e40c9802d004616f40088e59004e01143b1803106ea2f4a013c031008a358c0138d42805b4d9401640399cba38940188069008900c6018817d170900c6043802d2cd635542db8e250062303c0328000806301143618e5d0f0e1f44643856b15d61b94728402d80122e12014c05f005216a40114029801a16b45dc85a303e202a2002c029004a00140299212800b00a4012802d000a0f1c1b880a0800b00c40a680390d9600a4012803d093e580c0028101072900f6178802d2ec2605c0dc4005805200c401682e905e200e42dc85b10d960cac01290012bea126c24f809d08c20f540dc8197022e00f40024039806200a405340318052009404480232426495400a4029806216ac01440318092011c04485a9004605ac07d844d031a06cc99f4029805a0ba417b8211011216a401180492a6e011cab88b3d0b820bc4018870726ee5a8406e901b005211bc70180c3031261e4b51902f22ce071442a88cb09ca10a48fa91af062e444a014c02d05ee0ba404485a900464ddc06e81b9008e168c17a802900a21c5438c8039025a11b413b402985ee0ba4044802d0b52008c9bb80dd0422010402482f12d42406c1859537008e55c459e85c105ea0634085815b2d3e04b41a690ab00525a8cc508ec520ca02dc8b340498bae011e044802d0b52008ca9b87cf05d20bd403f85ab0e361c5c0cd809d06e2051c0bc96c9037100f617b802d03d2027c279808b273900e617a82f700a200f2009c01322d100be2d480b10045003e3b5800e802300342d6804d002200e40049415000f001c011402580de016c01282f505d20bc40188089077600b41679537015a2cf459986ed02ce1fc44ae895b12b221b447d8805015e0244036808f0ece093ca20804903e2020c2a583e30f4e18ac11b835d26ee011c05e80750c6e159c017405b804a022402d406f804a0bc4044801900a9011e363864f0de21e6cabe8d1301821822012c047004a000c02dc03917150096023800300b601bc72c80710b721dfc001802507422cac069856a804b39643b180710b62) (q (ReplayFast.packedGroup 1 0x2d400280590162005c001400581620094a0a8002800301ec0048023001a4d1c0058b230d86389c3b18001000a001c0758f1b16d24c9cca98b328017) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37344 : (runProg 6 (evenMask 217) (s37344,get4 s37344 0) p37344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4535 := (m.poolC true [38, 50] [2] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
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
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h30 h42 h46 h64 h78 h79 h91 h96 h106 h111 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37344 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,(R Z6658 u46 46),(R u1 Z4 1)⟩,⟨Z911,(R (R Z4276 u42 42) u106 106),(R (R Z7732 u64 64) u128 128),Z911⟩,⟨Z1782,Z5144,Z1782,Z1782⟩,⟨Z2601,Z5736,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z172 68),Z3566,(R Z6897 u46 46),(R u68 Z172 68)⟩,⟨Z1105,Z4544,Z1105,Z1105⟩,⟨(R Z1950 u46 46),(R (R Z5269 u42 42) u106 106),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2725 53),Z5805,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3783,(R (R Z7127 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R Z1256 u27 27),Z4689,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2079,Z5385,Z2079,Z2079⟩,⟨(R u117 Z2847 117),Z6022,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z607,(R Z4032 u78 78),Z7462,Z607⟩,⟨(R u96 Z1439 96),(R (R (R Z4862 u42 42) u78 78) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u111 Z2325 111),(R (R Z5653 u42 42) u106 106),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u57 Z3001 57),(R Z6334 u46 46),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3384,Z6726,(R u65 Z29 65)⟩,⟨Z966,Z4310,Z7806,Z966⟩,⟨Z1816,Z5163,Z1816,Z1816⟩,⟨Z2658,(R (R Z5755 u42 42) u106 106),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z219 65),Z3613,Z6965,(R u65 Z219 65)⟩,⟨Z1129,(R (R Z4569 u42 42) u106 106),Z1129,Z1129⟩,⟨Z1975,Z5288,Z1975,Z1975⟩,⟨(R u117 Z2744 117),Z5826,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3827,Z7191,(R u65 Z428 65)⟩,⟨(R Z1313 u30 30),(R (R (R Z4758 u42 42) u78 78) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2191,Z5414,Z2191,Z2191⟩,⟨(R Z2907 u128 128),(R (R Z6100 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4145,(R (R Z7511 u64 64) u128 128),(R (R Z676 u30 30) u46 46)⟩,⟨(R u96 Z1528 96),(R Z4884 u78 78),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u111 Z2430 111),Z5672,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3072,Z6394,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3446,(R Z6775 u46 46),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1008 68),Z4413,(R (R Z7848 u64 64) u128 128),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),Z5194,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2680,(R (R Z5771 u42 42) u106 106),Z2680,Z2680⟩⟩,⟨⟨Z277,Z3680,Z7010,Z277⟩,⟨Z1174,(R (R Z4588 u42 42) u106 106),Z1174,Z1174⟩,⟨Z2013,Z5336,Z2013,Z2013⟩,⟨(R u53 Z2761 53),Z5849,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3863,(R Z7297 u30 30),(R Z515 u15 15)⟩,⟨Z1340,(R Z4794 u78 78),Z1340,Z1340⟩,⟨(R u111 Z2233 111),Z5535,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2930 121),Z6174,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4182,Z7576,(R (R Z779 u15 15) u32 32)⟩,⟨(R u96 Z1649 96),(R (R Z5063 u42 42) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2454,Z5695,Z2454,Z2454⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6478 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3501,(R (R Z6844 u30 30) u46 46),(R u4 Z156 4)⟩,⟨(R u117 Z1064 117),Z4505,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),Z5234,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2704,(R (R Z5787 u42 42) u106 106),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z335 4),Z3737,(R Z7064 u46 46),(R u4 Z335 4)⟩,⟨(R u96 Z1210 96),Z4640,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2053,Z5366,Z2053,Z2053⟩,⟨(R u53 Z2809 53),Z5871,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3886,(R (R (R Z7394 u46 46) u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R Z1418 u27 27),(R Z4846 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2278,Z5553,Z2278,Z2278⟩,⟨Z2946,(R Z6254 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z849 65),Z4230,Z7662,(R u65 Z849 65)⟩,⟨Z1718,Z5106,Z1718,Z1718⟩,⟨Z2495,Z5717,Z2495,Z2495⟩,⟨Z3204,(R Z6549 u30 30),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3341,(R (R Z6671 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z916,Z4286,(R (R (R Z7753 u30 30) u64 64) u128 128),Z916⟩,⟨Z1791,(R (R Z5149 u42 42) u106 106),Z1791,Z1791⟩,⟨Z2609,Z5742,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z176 1),Z3582,(R Z6913 u46 46),(R u1 Z176 1)⟩,⟨Z1114,(R (R Z4553 u42 42) u106 106),Z1114,Z1114⟩,⟨Z1961,(R (R Z5274 u42 42) u106 106),Z1961,Z1961⟩,⟨(R u53 Z2729 53),Z5809,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z384,Z3789,(R (R (R Z7136 u30 30) u64 64) u128 128),Z384⟩,⟨(R u121 Z1271 121),Z4698,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z5389,Z2083,Z2083⟩,⟨Z2875,Z6038,Z2875,Z2875⟩⟩,⟨⟨(R Z621 u15 15),(R Z4040 u78 78),Z7468,(R Z621 u15 15)⟩,⟨(R Z1470 u30 30),(R (R (R Z4866 u42 42) u78 78) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2376,Z5658,Z2376,Z2376⟩,⟨(R u57 Z3013 57),(R (R Z6348 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3412,Z6734,(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R (R Z4381 u42 42) u106 106),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z978 4)⟩,⟨(R u4 Z1825 4),Z5169,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2665,(R (R Z5759 u42 42) u106 106),Z2665,Z2665⟩⟩,⟨⟨Z238,Z3641,Z6976,Z238⟩,⟨Z1135,(R (R Z4574 u42 42) u106 106),Z1135,Z1135⟩,⟨(R Z1998 u47 47),Z5294,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2749 117),Z5831,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z440,Z3831,(R Z7234 u46 46),Z440⟩,⟨Z1325,(R Z4763 u78 78),Z1325,Z1325⟩,⟨Z2213,Z5521,Z2213,Z2213⟩,⟨(R Z2911 u128 128),Z6118,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4153,(R Z7533 u95 95),(R u111 (R u79 Z735 79) 111)⟩,⟨(R u96 Z1537 96),(R Z4891 u78 78),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z5677,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨Z3076,Z6406,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3455,Z6787,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z4473 u42 42) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1862 68),Z5200,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2689,(R (R Z5775 u42 42) u106 106),Z2689,Z2689⟩⟩,⟨⟨(R Z302 u15 15),Z3691,(R (R Z7026 u64 64) u128 128),(R Z302 u15 15)⟩,⟨(R Z1179 u95 95),Z4604,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2026,(R (R Z5353 u42 42) u106 106),Z2026,Z2026⟩,⟨(R u117 Z2781 117),Z5856,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z3874,(R Z7310 u30 30),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1381 91),(R Z4798 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2247,Z5541,Z2247,Z2247⟩,⟨(R u121 Z2934 121),Z6206,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4192,(R (R Z7601 u46 46) u95 95),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5071,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z5705,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6492 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3528,(R (R (R Z6855 u64 64) u95 95) u128 128),(R u68 Z160 68)⟩,⟨Z1070,(R (R Z4515 u42 42) u106 106),Z1070,Z1070⟩,⟨(R u117 Z1914 117),Z5251,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2709,Z5791,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z345 4),Z3756,Z7076,(R u4 Z345 4)⟩,⟨(R u96 Z1217 96),Z4658,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2059,Z5372,Z2059,Z2059⟩,⟨(R u53 Z2819 53),Z5962,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3985 u78 78),(R (R Z7410 u64 64) u128 128),(R u68 Z580 68)⟩,⟨(R u91 Z1422 91),(R Z4850 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2290 u106 106),Z5558,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2951 57),(R Z6278 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z873,Z4241,(R (R Z7677 u64 64) u128 128),Z873⟩,⟨(R Z1738 u42 42),(R (R Z5128 u42 42) u106 106),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5721,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3208 u128 128),(R (R (R Z6566 u30 30) u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,(R (R (R Z6697 u46 46) u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R Z941 u27 27),Z4294,(R (R (R Z7762 u30 30) u64 64) u128 128),(R Z941 u27 27)⟩,⟨Z1799,(R (R Z5154 u42 42) u106 106),Z1799,Z1799⟩,⟨Z2623,Z5746,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z202 65),Z3589,Z6934,(R u65 Z202 65)⟩,⟨Z1118,(R (R Z4557 u42 42) u106 106),Z1118,Z1118⟩,⟨Z1966,Z5278,Z1966,Z1966⟩,⟨(R u53 Z2736 53),Z5814,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3801,(R (R Z7151 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z4718,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z5396,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2883 u64 64),(R Z6062 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u79 Z639 79),Z4121,(R Z7475 u46 46),(R u79 Z639 79)⟩,⟨Z1479,(R Z4873 u78 78),Z1479,Z1479⟩,⟨(R Z2395 u106 106),(R (R Z5664 u42 42) u106 106),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6362 u30 30),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3422,Z6742,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),Z4393,(R (R Z7826 u64 64) u128 128),(R u4 Z986 4)⟩,⟨(R u4 Z1833 4),Z5179,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2670,(R (R Z5763 u42 42) u106 106),Z2670,Z2670⟩⟩,⟨⟨Z249,Z3647,Z6990,Z249⟩,⟨Z1151,(R (R Z4579 u42 42) u106 106),Z1151,Z1151⟩,⟨(R Z2003 u47 47),Z5310,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2753,Z5836,Z2753,Z2753⟩⟩,⟨⟨(R Z464 u42 42),Z3837,(R (R (R Z7256 u30 30) u64 64) u128 128),(R Z464 u42 42)⟩,⟨Z1330,(R Z4767 u78 78),Z1330,Z1330⟩,⟨(R u111 Z2220 111),Z5525,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2918 57),Z6142,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z742 79),Z4161,(R Z7553 u46 46),(R u79 Z742 79)⟩,⟨(R Z1551 u78 78),(R Z4895 u78 78),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 (R u79 Z2440 79) 111),Z5683,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,⟨Z3094,Z6426,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3470,Z6798,(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),Z4479,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),Z5206,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2694,(R (R Z5779 u42 42) u106 106),Z2694,Z2694⟩⟩,⟨⟨(R Z307 u15 15),Z3719,(R (R Z7036 u64 64) u128 128),(R Z307 u15 15)⟩,⟨Z1183,Z4612,Z1183,Z1183⟩,⟨Z2035,Z5357,Z2035,Z2035⟩,⟨(R u117 Z2785 117),Z5861,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3878,(R (R Z7342 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z4823 u78 78),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2259,(R (R Z5545 u42 42) u106 106),Z2259,Z2259⟩,⟨(R u121 Z2938 121),(R Z6220 u46 46),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4210,(R (R Z7632 u64 64) u128 128),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u1 Z1663 1),Z5080,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2481 111),(R (R Z5709 u42 42) u106 106),(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3158,Z6514,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3534,(R Z6870 u46 46),(R u68 Z164 68)⟩,⟨Z1088,Z4530,Z1088,Z1088⟩,⟨Z1931,Z5260,Z1931,Z1931⟩,⟨Z2715,Z5795,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z352 4),Z3761,(R Z7085 u30 30),(R u4 Z352 4)⟩,⟨(R u96 Z1223 96),Z4668,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2066,(R (R Z5376 u42 42) u106 106),Z2066,Z2066⟩,⟨(R u117 Z2833 117),Z5978,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4009 u42 42) u78 78) u106 106),(R (R Z7433 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z4854 u78 78),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R Z2294 u106 106),Z5565,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z2974 121),Z6294,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z885,Z4257,(R (R (R Z7696 u30 30) u64 64) u128 128),Z885⟩,⟨(R Z1760 u106 106),Z5133,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5727,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z6626 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,Z6714,(R u65 Z23 65)⟩,⟨(R u91 Z954 91),Z4302,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u91 Z954 91)⟩,⟨Z1808,Z5158,Z1808,Z1808⟩,⟨Z2639,Z5751,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z212 65),Z3595,(R (R Z6945 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1125,(R (R Z4563 u42 42) u106 106),Z1125,Z1125⟩,⟨Z1971,Z5282,Z1971,Z1971⟩,⟨(R u117 Z2740 117),Z5821,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3808,(R (R Z7162 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1308,Z4732,Z1308,Z1308⟩,⟨(R u121 Z2126 121),Z5407,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2898,Z6082,Z2898,Z2898⟩⟩,⟨⟨Z653,Z4133,(R (R Z7488 u64 64) u128 128),Z653⟩,⟨(R Z1497 u95 95),(R Z4879 u78 78),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z5668 u42 42) u106 106),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u121 Z3039 121),Z6378,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3428,(R Z6760 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z4405,(R (R Z7836 u64 64) u128 128),(R u68 Z999 68)⟩,⟨(R u4 Z1838 4),Z5189,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2675,(R (R Z5767 u42 42) u106 106),Z2675,Z2675⟩⟩,⟨⟨Z264,Z3672,(R (R (R Z7000 u30 30) u64 64) u128 128),Z264⟩,⟨Z1161,(R (R Z4584 u42 42) u106 106),Z1161,Z1161⟩,⟨Z2009,Z5329,Z2009,Z2009⟩,⟨(R u53 Z2757 53),Z5841,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3858,(R (R Z7282 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1336,(R Z4785 u78 78),Z1336,Z1336⟩,⟨(R u111 Z2226 111),Z5531,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2926 57),Z6162,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4173,(R (R (R Z7563 u46 46) u64 64) u128 128),(R (R u79 Z752 79) u95 95)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z4900 u78 78),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z5687,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R Z3101 u128 128),(R (R Z6446 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3489,(R Z6825 u46 46),(R u4 Z152 4)⟩,⟨(R u117 Z1056 117),Z4497,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1888 53),Z5226,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2699,(R (R Z5783 u42 42) u106 106),Z2699,Z2699⟩⟩,⟨⟨(R u79 Z321 79),Z3727,(R Z7049 u46 46),(R u79 Z321 79)⟩,⟨Z1198,Z4633,Z1198,Z1198⟩,⟨Z2044,Z5362,Z2044,Z2044⟩,⟨(R u117 Z2789 117),Z5866,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3882,(R (R Z7366 u46 46) u95 95),(R u4 Z557 4)⟩,⟨Z1394,(R Z4841 u78 78),Z1394,Z1394⟩,⟨Z2267,(R (R Z5549 u42 42) u106 106),Z2267,Z2267⟩,⟨(R u121 Z2942 121),Z6234,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4220,(R (R (R Z7651 u30 30) u64 64) u128 128),(R u1 Z819 1)⟩,⟨(R u65 Z1698 65),Z5086,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 Z2487 111),(R (R Z5713 u42 42) u106 106),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z6532 u64 64) u128 128),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3547,(R (R (R Z6880 u46 46) u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R Z1101 u30 30),Z4538,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z1946 u46 46),Z5265,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2721 53),Z5800,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3776,(R Z7114 u46 46),(R u68 Z366 68)⟩,⟨Z1231,Z4679,Z1231,Z1231⟩,⟨Z2073,(R (R Z5380 u42 42) u106 106),Z2073,Z2073⟩,⟨(R u117 Z2843 117),Z6006,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z595,(R Z4016 u78 78),(R (R Z7449 u30 30) u46 46),Z595⟩,⟨(R u96 Z1431 96),(R Z4858 u78 78),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5583,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u121 Z2981 121),(R Z6310 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z899,Z4270,(R (R Z7722 u64 64) u128 128),Z899⟩,⟨(R Z1764 u106 106),Z5137,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2581,Z5731,Z2581,Z2581⟩,⟨(R Z3237 u47 47),Z6646,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3325,Z6666,(R u1 Z8 1)⟩,⟨Z913,Z4278,(R (R Z7735 u30 30) u95 95),Z913⟩,⟨Z1787,Z5145,Z1787,Z1787⟩,⟨Z2602,Z5737,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z173 68),Z3568,Z6899,(R u68 Z173 68)⟩,⟨Z1108,Z4545,Z1108,Z1108⟩,⟨Z1954,(R (R Z5270 u42 42) u106 106),Z1954,Z1954⟩,⟨(R u53 Z2726 53),Z5806,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3784,(R Z7132 u30 30),(R u68 Z377 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4690,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2080,Z5386,Z2080,Z2080⟩,⟨(R u117 Z2848 117),(R (R Z6025 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z608,(R Z4033 u78 78),Z7463,Z608⟩,⟨Z1447,(R (R (R Z4863 u42 42) u78 78) u106 106),Z1447,Z1447⟩,⟨(R u111 Z2334 111),Z5654,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u57 Z3002 57),Z6342,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3385,(R Z6727 u46 46),(R u65 Z30 65)⟩,⟨Z970,Z4311,(R (R Z7807 u64 64) u128 128),Z970⟩,⟨Z1817,Z5164,Z1817,Z1817⟩,⟨Z2659,(R (R Z5756 u42 42) u106 106),Z2659,Z2659⟩⟩,⟨⟨Z225,Z3620,(R Z6967 u46 46),Z225⟩,⟨Z1130,(R (R Z4570 u42 42) u106 106),Z1130,Z1130⟩,⟨Z1976,Z5289,Z1976,Z1976⟩,⟨(R u117 Z2745 117),Z5827,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3828,Z7197,(R u65 Z430 65)⟩,⟨Z1317,(R Z4759 u78 78),Z1317,Z1317⟩,⟨Z2198,Z5415,Z2198,Z2198⟩,⟨Z2908,Z6106,Z2908,Z2908⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4149 u42 42) u106 106),(R Z7518 u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u96 Z1530 96),(R Z4885 u78 78),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u111 (R u79 Z2431 79) 111),Z5673,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨(R Z3073 u64 64),(R (R Z6397 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3451,(R (R Z6778 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1010 68),Z4414,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z1010 68)⟩,⟨(R u68 Z1857 68),Z5196,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2681,(R (R Z5772 u42 42) u106 106),Z2681,Z2681⟩⟩,⟨⟨(R Z279 u78 78),Z3682,(R (R Z7015 u64 64) u128 128),(R Z279 u78 78)⟩,⟨(R Z1176 u95 95),Z4592,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u111 Z2014 111),Z5337,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2762 53),Z5852,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),Z3866,Z7301,(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1369 91),(R Z4795 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2235,Z5538,Z2235,Z2235⟩,⟨(R u121 Z2931 121),Z6178,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4185,(R (R Z7577 u64 64) u128 128),(R Z780 u15 15)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5064,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2472,Z5700,Z2472,Z2472⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6480 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3503,(R (R (R Z6847 u30 30) u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),Z4506,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),(R (R Z5248 u42 42) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2705,(R (R Z5788 u42 42) u106 106),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z339 4),Z3738,(R (R Z7067 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1212,Z4649,Z1212,Z1212⟩,⟨Z2055,Z5368,Z2055,Z2055⟩,⟨(R u53 Z2810 53),Z5872,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3902,(R (R Z7397 u64 64) u128 128),(R u4 Z566 4)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4847 u78 78),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2285,Z5555,Z2285,Z2285⟩,⟨(R u57 Z2947 57),Z6266,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z859,Z4234,(R (R Z7666 u64 64) u128 128),Z859⟩,⟨Z1724,Z5111,Z1724,Z1724⟩,⟨Z2498,Z5718,Z2498,Z2498⟩,⟨(R Z3205 u128 128),(R Z6550 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3351,(R Z6674 u46 46),(R u1 Z14 1)⟩,⟨Z917,Z4289,(R (R Z7755 u30 30) u46 46),Z917⟩,⟨Z1793,(R (R Z5150 u42 42) u106 106),Z1793,Z1793⟩,⟨Z2610,Z5743,Z2610,Z2610⟩⟩,⟨⟨(R u1 Z180 1),Z3583,(R (R Z6916 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1115,(R (R Z4554 u42 42) u106 106),Z1115,Z1115⟩,⟨Z1963,(R (R Z5275 u42 42) u106 106),Z1963,Z1963⟩,⟨(R u53 Z2731 53),Z5810,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z387,Z3795,(R Z7137 u95 95),Z387⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4713,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2095 57),Z5393,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2878,Z6042,Z2878,Z2878⟩⟩,⟨⟨(R Z622 u15 15),(R Z4042 u78 78),(R Z7470 u46 46),(R Z622 u15 15)⟩,⟨(R Z1471 u30 30),(R (R (R Z4867 u42 42) u78 78) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2377,Z5660,Z2377,Z2377⟩,⟨(R u121 Z3026 121),Z6350,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3413,(R Z6738 u30 30),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R (R Z4382 u42 42) u106 106),(R (R Z7817 u64 64) u128 128),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z5170,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2666,(R (R Z5760 u42 42) u106 106),Z2666,Z2666⟩⟩,⟨⟨Z242,Z3642,(R Z6978 u46 46),Z242⟩,⟨Z1137,(R (R Z4576 u42 42) u106 106),Z1137,Z1137⟩,⟨Z2000,Z5296,Z2000,Z2000⟩,⟨(R u117 Z2750 117),Z5833,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z452,Z3832,(R (R Z7237 u64 64) u128 128),Z452⟩,⟨Z1326,(R Z4764 u78 78),Z1326,Z1326⟩,⟨(R Z2214 u47 47),(R (R Z5522 u42 42) u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2914 57),Z6122,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4154,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u79 Z736 79)⟩,⟨(R u96 Z1539 96),(R Z4892 u78 78),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z5678,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨Z3086,(R Z6410 u30 30),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3456,(R Z6789 u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z4474 u42 42) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1863 68),Z5201,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2690,(R (R Z5776 u42 42) u106 106),Z2690,Z2690⟩⟩,⟨⟨(R Z303 u15 15),Z3692,(R Z7027 u46 46),(R Z303 u15 15)⟩,⟨(R Z1180 u95 95),Z4606,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2030,Z5354,Z2030,Z2030⟩,⟨(R u117 Z2782 117),Z5858,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3875,(R Z7316 u46 46),(R u91 Z535 91)⟩,⟨(R u91 Z1387 91),(R Z4814 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2248,(R (R Z5542 u42 42) u106 106),Z2248,Z2248⟩,⟨(R u121 Z2935 121),Z6210,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z784 u32 32),Z4197,(R (R (R Z7604 u64 64) u95 95) u128 128),(R Z784 u32 32)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5074,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z5706,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6494 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3530,(R Z6859 u46 46),(R u68 Z161 68)⟩,⟨Z1076,(R (R Z4516 u42 42) u106 106),Z1076,Z1076⟩,⟨(R u117 Z1917 117),Z5256,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2710,Z5792,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z346 4),Z3758,Z7077,(R u4 Z346 4)⟩,⟨(R u96 Z1219 96),Z4660,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2060,(R (R Z5373 u42 42) u106 106),Z2060,Z2060⟩,⟨(R u53 Z2820 53),Z5966,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3986 u78 78),(R (R Z7422 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u91 Z1423 91),(R Z4851 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2291 u106 106),Z5562,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2953 57),Z6286,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z875,Z4242,(R (R Z7681 u64 64) u128 128),Z875⟩,⟨Z1739,Z5129,Z1739,Z1739⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5722,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3209,(R (R (R Z6568 u30 30) u64 64) u128 128),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R (R (R Z6698 u46 46) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R Z942 u27 27),Z4297,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),(R Z942 u27 27)⟩,⟨Z1802,(R (R Z5155 u42 42) u106 106),Z1802,Z1802⟩,⟨Z2634,Z5748,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z206 65),Z3591,Z6940,(R u65 Z206 65)⟩,⟨Z1119,(R (R Z4558 u42 42) u106 106),Z1119,Z1119⟩,⟨Z1967,Z5279,Z1967,Z1967⟩,⟨(R u117 Z2737 117),Z5815,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3803,(R Z7154 u46 46),(R u1 Z404 1)⟩,⟨(R u121 Z1280 121),Z4719,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),Z5397,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2885 u64 64),Z6074,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u79 Z640 79),Z4122,(R (R Z7478 u64 64) u128 128),(R u79 Z640 79)⟩,⟨Z1481,(R Z4874 u78 78),Z1481,Z1481⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z5665 u42 42) u106 106),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u121 Z3036 121),Z6370,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3424,(R Z6744 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),Z4397,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z987 4)⟩,⟨(R u4 Z1834 4),Z5183,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2671,(R (R Z5764 u42 42) u106 106),Z2671,Z2671⟩⟩,⟨⟨Z250,Z3649,(R (R Z6991 u64 64) u128 128),Z250⟩,⟨Z1152,(R (R Z4581 u42 42) u106 106),Z1152,Z1152⟩,⟨(R u111 Z2005 111),Z5311,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2754 53),Z5837,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3839,Z7265,(R Z487 u78 78)⟩,⟨Z1331,(R (R (R Z4774 u42 42) u78 78) u106 106),Z1331,Z1331⟩,⟨(R u111 Z2221 111),Z5528,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2920 57),Z6146,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4165,(R (R Z7556 u64 64) u128 128),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1568,(R Z4896 u78 78),Z1568,Z1568⟩,⟨(R u111 Z2441 111),Z5684,(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3098,Z6430,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3471,(R Z6802 u46 46),(R u4 Z146 4)⟩,⟨(R u53 Z1038 53),Z4489,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1879 53),Z5207,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2695,(R (R Z5780 u42 42) u106 106),Z2695,Z2695⟩⟩,⟨⟨Z310,Z3721,Z7038,Z310⟩,⟨Z1186,Z4617,Z1186,Z1186⟩,⟨Z2036,Z5359,Z2036,Z2036⟩,⟨(R u117 Z2786 117),Z5862,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3879,(R Z7349 u46 46),(R u4 Z551 4)⟩,⟨(R u91 Z1391 91),(R Z4825 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2261,(R (R Z5546 u42 42) u106 106),Z2261,Z2261⟩,⟨(R u121 Z2939 121),Z6226,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z811,Z4211,Z7641,Z811⟩,⟨(R u65 Z1689 65),Z5081,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2482 111),(R (R Z5710 u42 42) u106 106),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6520 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3539,(R (R Z6873 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R Z1097 u30 30),Z4534,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1937,Z5261,Z1937,Z1937⟩,⟨Z2716,Z5796,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z353 4),Z3762,Z7087,(R u4 Z353 4)⟩,⟨Z1224,Z4674,Z1224,Z1224⟩,⟨Z2068,(R (R Z5377 u42 42) u106 106),Z2068,Z2068⟩,⟨(R u117 Z2834 117),Z5986,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4010 u42 42) u78 78) u106 106),Z7439,(R u68 Z589 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z4855 u78 78),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2295,Z5568,Z2295,Z2295⟩,⟨(R u121 Z2976 121),Z6298,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z887,Z4258,(R (R (R Z7704 u64 64) u95 95) u128 128),Z887⟩,⟨Z1761,Z5134,Z1761,Z1761⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5728,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R Z3233 u64 64),Z6630,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z6716,(R u65 Z24 65)⟩,⟨Z956,Z4305,Z7797,Z956⟩,⟨Z1813,Z5160,Z1813,Z1813⟩,⟨Z2645,Z5752,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z213 65),Z3596,Z6953,(R u65 Z213 65)⟩,⟨Z1126,(R (R Z4564 u42 42) u106 106),Z1126,Z1126⟩,⟨Z1972,Z5283,Z1972,Z1972⟩,⟨(R u117 Z2741 117),Z5823,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3809,(R (R Z7166 u64 64) u128 128),(R u65 Z422 65)⟩,⟨(R Z1309 u30 30),(R Z4754 u78 78),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u121 Z2128 121),Z5408,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2901,(R Z6086 u46 46),Z2901,Z2901⟩⟩,⟨⟨Z654,Z4134,Z7495,Z654⟩,⟨Z1498,(R Z4880 u78 78),Z1498,Z1498⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z5669 u42 42) u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6379,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3430,(R (R Z6763 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z4406,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z1002 68)⟩,⟨(R u68 Z1848 68),Z5190,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2677,(R (R Z5768 u42 42) u106 106),Z2677,Z2677⟩⟩,⟨⟨Z270,Z3674,(R (R Z7005 u46 46) u95 95),Z270⟩,⟨Z1162,(R (R Z4585 u42 42) u106 106),Z1162,Z1162⟩,⟨Z2010,(R (R Z5330 u42 42) u106 106),Z2010,Z2010⟩,⟨(R u53 Z2758 53),Z5843,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3859,(R (R Z7286 u64 64) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1337,(R Z4788 u78 78),Z1337,Z1337⟩,⟨(R u111 Z2228 111),(R (R Z5532 u42 42) u106 106),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2927 57),(R (R Z6166 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z758,Z4174,(R (R Z7566 u64 64) u128 128),Z758⟩,⟨(R u96 Z1643 96),(R Z4901 u78 78),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z5689,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨Z3102,Z6450,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3495,(R (R Z6828 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u117 Z1058 117),Z4498,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),Z5231,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2700,(R (R Z5784 u42 42) u106 106),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z327 79),Z3729,(R (R Z7052 u64 64) u128 128),(R u79 Z327 79)⟩,⟨(R Z1203 u32 32),Z4634,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2046,(R (R Z5363 u42 42) u106 106),Z2046,Z2046⟩,⟨Z2806,Z5867,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z560 4),Z3883,(R (R (R Z7369 u64 64) u95 95) u128 128),(R u4 Z560 4)⟩,⟨Z1409,(R Z4842 u78 78),Z1409,Z1409⟩,⟨(R Z2268 u42 42),(R (R Z5550 u42 42) u106 106),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 Z2943 121),Z6238,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4224,(R Z7655 u95 95),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5087,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 Z2489 111),(R (R Z5714 u42 42) u106 106),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6538 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3550,(R (R Z6883 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R Z1102 u30 30),Z4539,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1947,Z5266,Z1947,Z1947⟩,⟨(R u53 Z2722 53),Z5801,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3778,(R (R Z7117 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1235,Z4680,Z1235,Z1235⟩,⟨Z2076,(R (R Z5381 u42 42) u106 106),Z2076,Z2076⟩,⟨(R u117 Z2844 117),Z6010,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z599,(R Z4025 u78 78),(R (R (R Z7452 u30 30) u64 64) u128 128),Z599⟩,⟨(R u96 Z1432 96),(R (R (R Z4859 u42 42) u78 78) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2320 u46 46),Z5584,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z2998 u106 106),Z6322,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z903,(R (R Z4273 u42 42) u106 106),(R (R Z7726 u64 64) u128 128),Z903⟩,⟨Z1765,(R (R Z5138 u42 42) u106 106),Z1765,Z1765⟩,⟨Z2582,Z5732,Z2582,Z2582⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z6650 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3331,(R (R Z6669 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z914,Z4282,(R (R (R (R Z7740 u30 30) u64 64) u95 95) u128 128),Z914⟩,⟨Z1788,Z5147,Z1788,Z1788⟩,⟨Z2607,Z5739,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z174 68),Z3570,(R (R Z6900 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1110,Z4549,Z1110,Z1110⟩,⟨Z1955,(R (R Z5271 u42 42) u106 106),Z1955,Z1955⟩,⟨(R u53 Z2727 53),Z5807,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3786,(R (R Z7133 u30 30) u46 46),(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),Z4694,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2081,Z5387,Z2081,Z2081⟩,⟨Z2857,(R (R Z6026 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z609,(R Z4037 u78 78),(R Z7464 u46 46),Z609⟩,⟨Z1459,(R (R (R Z4864 u42 42) u78 78) u106 106),Z1459,Z1459⟩,⟨(R u111 Z2336 111),Z5656,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u57 Z3010 57),(R (R Z6345 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3386,(R (R Z6730 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z4373,Z7810,(R u4 Z973 4)⟩,⟨Z1818,Z5165,Z1818,Z1818⟩,⟨Z2660,(R (R Z5757 u42 42) u106 106),Z2660,Z2660⟩⟩,⟨⟨Z228,Z3633,Z6969,Z228⟩,⟨Z1132,(R (R Z4571 u42 42) u106 106),Z1132,Z1132⟩,⟨Z1977,Z5290,Z1977,Z1977⟩,⟨(R u117 Z2747 117),Z5829,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3829,(R Z7198 u46 46),(R u65 Z431 65)⟩,⟨Z1319,(R Z4760 u78 78),Z1319,Z1319⟩,⟨(R Z2210 u47 47),Z5416,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z2909 u128 128),Z6110,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4150 u42 42) u106 106),Z7520,(R u79 Z732 79)⟩,⟨Z1533,(R Z4889 u78 78),Z1533,Z1533⟩,⟨(R u111 Z2432 111),Z5674,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R Z3074 u64 64),(R (R Z6398 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3452,Z6781,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1012 68),Z4417,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1859 68),(R (R Z5198 u42 42) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2683,(R (R Z5773 u42 42) u106 106),Z2683,Z2683⟩⟩,⟨⟨(R Z280 u78 78),Z3683,(R (R Z7021 u64 64) u128 128),(R Z280 u78 78)⟩,⟨(R Z1177 u95 95),Z4596,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u111 Z2021 111),Z5338,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2763 53),Z5854,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z3868,(R Z7303 u46 46),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1375 91),(R Z4796 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2239,Z5539,Z2239,Z2239⟩,⟨(R u121 Z2932 121),Z6182,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4186,Z7586,(R (R Z781 u15 15) u32 32)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5066,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z5703,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6486,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3505,(R Z6850 u95 95),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),(R (R Z4513 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),Z5249,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2706,Z5789,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z340 4),Z3739,Z7071,(R u4 Z340 4)⟩,⟨(R u96 Z1213 96),Z4652,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2056,Z5369,Z2056,Z2056⟩,⟨(R u53 Z2817 53),Z5954,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z3935 u42 42) u106 106),(R Z7401 u30 30),(R u68 Z574 68)⟩,⟨(R Z1420 u32 32),(R Z4848 u78 78),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2287,Z5556,Z2287,Z2287⟩,⟨(R u57 Z2948 57),Z6270,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z864,Z4236,(R (R Z7672 u64 64) u128 128),Z864⟩,⟨(R Z1734 u42 42),Z5112,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2506 u128 128),Z5719,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R Z3206 u128 128),(R (R Z6554 u30 30) u46 46),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3352,Z6682,(R u1 Z15 1)⟩,⟨(R Z938 u27 27),Z4290,(R (R (R Z7758 u30 30) u64 64) u128 128),(R Z938 u27 27)⟩,⟨Z1796,(R (R Z5151 u42 42) u106 106),Z1796,Z1796⟩,⟨Z2611,Z5744,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z186 1),Z3585,(R Z6928 u46 46),(R u1 Z186 1)⟩,⟨Z1116,(R (R Z4555 u42 42) u106 106),Z1116,Z1116⟩,⟨Z1964,(R (R Z5276 u42 42) u106 106),Z1964,Z1964⟩,⟨(R u53 Z2732 53),Z5812,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3799,(R (R Z7141 u46 46) u95 95),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4714,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2097 57),Z5394,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2880 u64 64),Z6046,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z623 u15 15),(R Z4043 u78 78),(R (R Z7473 u64 64) u128 128),(R Z623 u15 15)⟩,⟨(R Z1472 u30 30),(R Z4871 u78 78),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2382,Z5662,Z2382,Z2382⟩,⟨(R u121 Z3027 121),Z6354,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨Z35,Z3417,(R Z6739 u95 95),Z35⟩,⟨(R u4 Z982 4),(R (R Z4384 u42 42) u106 106),Z7821,(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),Z5171,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2667,(R (R Z5761 u42 42) u106 106),Z2667,Z2667⟩⟩,⟨⟨Z243,Z3644,Z6980,Z243⟩,⟨Z1143,(R (R Z4577 u42 42) u106 106),Z1143,Z1143⟩,⟨(R Z2001 u47 47),Z5308,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2751 117),Z5834,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z461,Z3833,(R Z7244 u46 46),Z461⟩,⟨Z1327,(R Z4765 u78 78),Z1327,Z1327⟩,⟨(R Z2215 u47 47),Z5523,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2916 57),Z6126,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4157,(R (R Z7545 u64 64) u128 128),(R u111 (R u79 Z738 79) 111)⟩,⟨(R u96 Z1541 96),(R Z4893 u78 78),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z5679,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨Z3088,Z6418,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3458,(R (R Z6792 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R (R Z4475 u42 42) u106 106),Z1023,Z1023⟩,⟨(R u68 Z1864 68),Z5204,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2692,(R (R Z5777 u42 42) u106 106),Z2692,Z2692⟩⟩,⟨⟨Z304,Z3696,(R (R Z7030 u64 64) u128 128),Z304⟩,⟨(R Z1181 u95 95),Z4608,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2032,Z5355,Z2032,Z2032⟩,⟨(R u117 Z2783 117),Z5859,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z3876,(R (R Z7319 u64 64) u128 128),(R u91 (R u79 Z538 79) 91)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R (R Z4816 u42 42) u78 78) u106 106),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2249,(R (R Z5543 u42 42) u106 106),Z2249,Z2249⟩,⟨(R u121 Z2936 121),Z6214,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4198,(R (R Z7626 u64 64) u128 128),(R u96 (R u79 Z790 79) 96)⟩,⟨(R (R u96 Z1658 96) u128 128),(R (R Z5078 u42 42) u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2479 u47 47) u64 64),Z5707,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6506,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3531,(R (R Z6862 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1077,Z4520,Z1077,Z1077⟩,⟨Z1919,(R (R Z5258 u42 42) u106 106),Z1919,Z1919⟩,⟨Z2713,Z5793,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z347 4),Z3759,(R Z7078 u46 46),(R u4 Z347 4)⟩,⟨Z1221,Z4665,Z1221,Z1221⟩,⟨Z2062,(R (R Z5374 u42 42) u106 106),Z2062,Z2062⟩,⟨(R u53 Z2821 53),Z5970,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z3988 u78 78),Z7428,(R u68 Z583 68)⟩,⟨(R u91 Z1424 91),(R Z4852 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2292 u106 106),Z5563,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2955 57),(R (R Z6290 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z879,Z4246,(R (R (R Z7684 u46 46) u64 64) u128 128),Z879⟩,⟨Z1744,Z5130,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5723,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3211,(R Z6577 u95 95),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R (R (R Z6700 u46 46) u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u91 Z948 91),Z4298,(R (R (R Z7768 u30 30) u64 64) u128 128),(R u91 Z948 91)⟩,⟨Z1803,(R (R Z5156 u42 42) u106 106),Z1803,Z1803⟩,⟨Z2635,Z5749,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z207 65),Z3593,Z6941,(R u65 Z207 65)⟩,⟨Z1123,(R (R Z4560 u42 42) u106 106),Z1123,Z1123⟩,⟨Z1968,Z5280,Z1968,Z1968⟩,⟨(R u117 Z2738 117),Z5816,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3805,(R (R Z7157 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1288,Z4720,Z1288,Z1288⟩,⟨(R u121 Z2123 121),Z5399,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2892,Z6077,Z2892,Z2892⟩⟩,⟨⟨(R u79 Z641 79),Z4125,(R (R Z7482 u64 64) u128 128),(R u79 Z641 79)⟩,⟨(R Z1495 u95 95),(R Z4875 u78 78),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z5666 u42 42) u106 106),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u121 Z3037 121),Z6374,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3425,(R (R Z6747 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),Z4398,(R (R Z7832 u64 64) u128 128),(R u4 Z989 4)⟩,⟨(R u4 Z1836 4),Z5184,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2672,(R (R Z5765 u42 42) u106 106),Z2672,Z2672⟩⟩,⟨⟨Z251,Z3651,(R Z6995 u30 30),Z251⟩,⟨Z1156,(R (R Z4582 u42 42) u106 106),Z1156,Z1156⟩,⟨Z2007,Z5312,Z2007,Z2007⟩,⟨(R u53 Z2755 53),Z5838,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3841,(R Z7274 u46 46),(R (R Z488 u78 78) u106 106)⟩,⟨Z1332,(R Z4777 u78 78),Z1332,Z1332⟩,⟨(R u111 Z2222 111),Z5529,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2921 57),Z6150,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4166,(R (R Z7560 u64 64) u128 128),(R u111 (R u79 Z746 79) 111)⟩,⟨(R (R (R Z1574 u15 15) u27 27) u32 32),(R Z4898 u78 78),(R (R (R Z1574 u15 15) u27 27) u32 32),(R (R (R Z1574 u15 15) u27 27) u32 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),Z5685,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,⟨(R Z3099 u128 128),(R Z6434 u46 46),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3472,(R (R Z6805 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u53 Z1043 53),Z4490,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),Z5224,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2697,(R (R Z5781 u42 42) u106 106),Z2697,Z2697⟩⟩,⟨⟨(R u79 Z315 79),Z3722,Z7042,(R u79 Z315 79)⟩,⟨Z1192,Z4619,Z1192,Z1192⟩,⟨Z2038,Z5360,Z2038,Z2038⟩,⟨(R u117 Z2787 117),Z5864,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3880,(R (R Z7352 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z4838 u78 78),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R Z2264 u42 42),(R (R Z5547 u42 42) u106 106),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2940 121),(R (R Z6230 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4214 u42 42) u106 106),(R (R Z7642 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5084,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2484 111),(R (R Z5711 u42 42) u106 106),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6526,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3540,(R Z6874 u46 46),(R u68 Z166 68)⟩,⟨(R Z1098 u30 30),Z4535,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1943,Z5263,Z1943,Z1943⟩,⟨Z2717,Z5797,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z361 68),Z3763,(R Z7091 u46 46),(R u68 Z361 68)⟩,⟨(R u96 Z1226 96),Z4676,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2070,(R (R Z5378 u42 42) u106 106),Z2070,Z2070⟩,⟨(R u117 Z2835 117),(R Z5990 u30 30),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4011 u42 42) u78 78) u106 106),(R Z7440 u46 46),(R u68 Z590 68)⟩,⟨(R u91 Z1429 91),(R Z4856 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2316 u46 46) u47 47),Z5570,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u121 Z2977 121),Z6302,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z890,Z4265,(R Z7714 u46 46),Z890⟩,⟨(R Z1762 u106 106),Z5135,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,Z5729,Z2560,Z2560⟩,⟨(R (R Z3234 u47 47) u64 64),Z6634,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,Z6719,(R u65 Z25 65)⟩,⟨(R u91 Z958 91),Z4306,Z7801,(R u91 Z958 91)⟩,⟨Z1814,Z5161,Z1814,Z1814⟩,⟨Z2646,(R (R Z5753 u42 42) u106 106),Z2646,Z2646⟩⟩,⟨⟨(R u65 Z214 65),Z3609,Z6957,(R u65 Z214 65)⟩,⟨Z1127,(R (R Z4565 u42 42) u106 106),Z1127,Z1127⟩,⟨Z1973,Z5284,Z1973,Z1973⟩,⟨(R u117 Z2742 117),Z5824,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3823,(R (R (R Z7169 u46 46) u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1310 u30 30),(R Z4756 u78 78),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2131 u106 106),Z5409,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2904,Z6094,Z2904,Z2904⟩⟩,⟨⟨Z657,Z4141,Z7501,Z657⟩,⟨(R Z1499 u95 95),(R Z4882 u78 78),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u111 Z2428 111),(R (R Z5670 u42 42) u106 106),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6382,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3443,(R Z6769 u30 30),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),Z4407,(R (R Z7842 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨(R u68 Z1851 68),Z5191,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2678,(R (R Z5769 u42 42) u106 106),Z2678,Z2678⟩⟩,⟨⟨(R Z275 u78 78),Z3675,(R Z7007 u95 95),(R Z275 u78 78)⟩,⟨Z1165,(R (R Z4586 u42 42) u106 106),Z1165,Z1165⟩,⟨(R u111 Z2011 111),Z5331,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2759 53),Z5845,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z493,Z3860,(R (R (R Z7289 u46 46) u64 64) u128 128),Z493⟩,⟨Z1338,(R (R (R Z4789 u42 42) u78 78) u106 106),Z1338,Z1338⟩,⟨Z2230,Z5533,Z2230,Z2230⟩,⟨(R u57 Z2928 57),(R (R Z6168 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z771,Z4178,Z7567,Z771⟩,⟨(R u96 Z1644 96),(R Z4902 u78 78),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u111 (R u79 Z2447 79) 111),Z5691,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨(R Z3103 u128 128),Z6470,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3498,(R Z6835 u46 46),(R u4 Z154 4)⟩,⟨(R u117 Z1059 117),Z4501,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1903 117),Z5232,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2701,(R (R Z5785 u42 42) u106 106),Z2701,Z2701⟩⟩,⟨⟨Z330,Z3733,(R Z7058 u30 30),Z330⟩,⟨(R Z1207 u32 32),Z4637,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2050,Z5364,Z2050,Z2050⟩,⟨(R u53 Z2807 53),Z5868,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3884,(R (R Z7387 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1410,(R Z4844 u78 78),Z1410,Z1410⟩,⟨Z2274,Z5551,Z2274,Z2274⟩,⟨(R u121 Z2944 121),Z6246,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4226,(R (R Z7656 u46 46) u95 95),(R u65 Z843 65)⟩,⟨Z1706,Z5103,Z1706,Z1706⟩,⟨Z2491,(R (R Z5715 u42 42) u106 106),Z2491,Z2491⟩,⟨Z3202,(R Z6542 u30 30),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3560,Z6895,(R u68 Z170 68)⟩,⟨Z1103,Z4540,Z1103,Z1103⟩,⟨(R Z1948 u46 46),Z5267,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2723 53),Z5803,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3780,Z7123,(R u68 Z371 68)⟩,⟨(R u57 Z1242 57),Z4682,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2077,Z5382,Z2077,Z2077⟩,⟨(R u117 Z2845 117),(R Z6013 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z605,(R Z4026 u78 78),(R (R Z7457 u46 46) u95 95),Z605⟩,⟨(R u96 Z1433 96),(R (R (R Z4860 u42 42) u78 78) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u111 Z2322 111),Z5585,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z2999,Z6326,Z2999,Z2999⟩⟩,⟨⟨Z905,(R (R Z4274 u42 42) u106 106),(R Z7728 u46 46),Z905⟩,⟨Z1773,Z5139,Z1773,Z1773⟩,⟨Z2583,Z5733,Z2583,Z2583⟩,⟨Z3317,Z6654,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R (R Z6670 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z915,Z4285,(R (R (R Z7747 u30 30) u64 64) u128 128),Z915⟩,⟨Z1789,(R (R Z5148 u42 42) u106 106),Z1789,Z1789⟩,⟨Z2608,Z5740,Z2608,Z2608⟩⟩,⟨⟨Z175,Z3581,Z6903,Z175⟩,⟨Z1113,Z4551,Z1113,Z1113⟩,⟨Z1959,(R (R Z5273 u42 42) u106 106),Z1959,Z1959⟩,⟨(R u53 Z2728 53),Z5808,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3787,(R Z7135 u30 30),(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),Z4696,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2082,Z5388,Z2082,Z2082⟩,⟨Z2859,Z6030,Z2859,Z2859⟩⟩,⟨⟨Z619,(R Z4039 u78 78),(R (R Z7467 u64 64) u128 128),Z619⟩,⟨(R Z1469 u30 30),(R (R (R Z4865 u42 42) u78 78) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2346,Z5657,Z2346,Z2346⟩,⟨(R u57 Z3011 57),(R (R Z6346 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3390,Z6732,(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z4374,(R (R Z7811 u64 64) u128 128),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z5168,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2661,(R (R Z5758 u42 42) u106 106),Z2661,Z2661⟩⟩,⟨⟨Z236,Z3635,(R (R Z6970 u64 64) u128 128),Z236⟩,⟨Z1134,(R (R Z4573 u42 42) u106 106),Z1134,Z1134⟩,⟨Z1984,Z5291,Z1984,Z1984⟩,⟨(R u117 Z2748 117),Z5830,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z436,Z3830,(R (R Z7201 u64 64) u128 128),Z436⟩,⟨Z1320,(R Z4761 u78 78),Z1320,Z1320⟩,⟨(R Z2212 u47 47),Z5417,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z2910 u128 128),Z6114,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4151 u42 42) u106 106),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u79 Z733 79)⟩,⟨Z1535,(R Z4890 u78 78),Z1535,Z1535⟩,⟨(R u111 Z2433 111),Z5676,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R Z3075 u64 64),Z6402,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3454,(R Z6783 u30 30),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),Z4418,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1860 68),Z5199,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2684,(R (R Z5774 u42 42) u106 106),Z2684,Z2684⟩⟩,⟨⟨Z281,Z3684,(R Z7023 u46 46),Z281⟩,⟨Z1178,Z4603,Z1178,Z1178⟩,⟨Z2022,Z5339,Z2022,Z2022⟩,⟨(R u117 Z2780 117),Z5855,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z3873,(R (R Z7306 u64 64) u128 128),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1377 91),(R Z4797 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2242,Z5540,Z2242,Z2242⟩,⟨(R u121 Z2933 121),Z6190,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4190,(R (R (R Z7596 u30 30) u64 64) u128 128),(R (R Z782 u15 15) u32 32)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5070,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R (R Z2476 u46 46) u47 47),Z5704,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6490 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3527,(R (R Z6852 u46 46) u95 95),(R u68 Z159 68)⟩,⟨(R u117 Z1069 117),(R (R Z4514 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1913 117),Z5250,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2707,Z5790,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z341 4),Z3741,(R Z7072 u30 30),(R u4 Z341 4)⟩,⟨(R u96 Z1216 96),Z4656,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2058,Z5370,Z2058,Z2058⟩,⟨(R u53 Z2818 53),Z5958,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3984 u78 78),(R Z7407 u46 46),(R u68 Z577 68)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R (R (R Z4849 u42 42) u78 78) u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2289 u106 106),Z5557,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2950 57),Z6274,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z869,Z4238,(R Z7674 u46 46),Z869⟩,⟨Z1735,Z5127,Z1735,Z1735⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5720,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R Z3207 u128 128),(R Z6562 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R (R Z6686 u64 64) u128 128),(R u1 Z17 1)⟩,⟨Z940,Z4291,(R (R Z7759 u30 30) u46 46),Z940⟩,⟨Z1797,(R (R Z5153 u42 42) u106 106),Z1797,Z1797⟩,⟨Z2613,Z5745,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z187 1),Z3586,(R (R Z6931 u64 64) u128 128),(R u1 Z187 1)⟩,⟨Z1117,(R (R Z4556 u42 42) u106 106),Z1117,Z1117⟩,⟨Z1965,Z5277,Z1965,Z1965⟩,⟨(R u53 Z2735 53),Z5813,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3800,(R (R (R Z7144 u64 64) u95 95) u128 128),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4717,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 Z2099 57),Z5395,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2881 u64 64),Z6054,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4044 u78 78),Z7474,(R u79 Z637 79)⟩,⟨Z1473,(R Z4872 u78 78),Z1473,Z1473⟩,⟨Z2388,(R (R Z5663 u42 42) u106 106),Z2388,Z2388⟩,⟨(R u121 Z3028 121),Z6358,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3418,Z6740,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),Z4388,(R (R Z7822 u64 64) u128 128),(R u4 Z984 4)⟩,⟨(R u4 Z1831 4),Z5176,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,(R (R Z5762 u42 42) u106 106),Z2668,Z2668⟩⟩,⟨⟨Z248,Z3645,(R (R Z6981 u64 64) u128 128),Z248⟩,⟨Z1146,(R (R Z4578 u42 42) u106 106),Z1146,Z1146⟩,⟨(R Z2002 u47 47),Z5309,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u117 Z2752 117),Z5835,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z462 u42 42),Z3835,(R (R Z7247 u64 64) u128 128),(R Z462 u42 42)⟩,⟨Z1328,(R Z4766 u78 78),Z1328,Z1328⟩,⟨(R u111 Z2216 111),Z5524,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2917 57),(R Z6130 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4158,(R Z7548 u46 46),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1544,(R Z4894 u78 78),Z1544,Z1544⟩,⟨(R u111 Z2438 111),Z5682,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3092,Z6422,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3469,(R Z6796 u30 30),(R u4 Z144 4)⟩,⟨(R u53 Z1027 53),Z4477,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1871,Z5205,Z1871,Z1871⟩,⟨Z2693,(R (R Z5778 u42 42) u106 106),Z2693,Z2693⟩⟩,⟨⟨(R Z306 u15 15),Z3718,(R (R (R Z7033 u46 46) u64 64) u128 128),(R Z306 u15 15)⟩,⟨Z1182,Z4609,Z1182,Z1182⟩,⟨Z2033,Z5356,Z2033,Z2033⟩,⟨(R u117 Z2784 117),Z5860,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z546,Z3877,(R Z7339 u46 46),Z546⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z4820 u78 78),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2252,(R (R Z5544 u42 42) u106 106),Z2252,Z2252⟩,⟨(R u121 Z2937 121),(R Z6218 u46 46),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4206,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1659,Z5079,Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z5708 u42 42) u106 106),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6510,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3533,(R (R Z6868 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1079,Z4529,Z1079,Z1079⟩,⟨Z1924,Z5259,Z1924,Z1924⟩,⟨Z2714,Z5794,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z351 4),Z3760,(R (R Z7081 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u96 Z1222 96),Z4667,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2064,(R (R Z5375 u42 42) u106 106),Z2064,Z2064⟩,⟨(R u53 Z2822 53),Z5974,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z3993 u78 78),(R Z7430 u46 46),(R u68 Z586 68)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z4853 u78 78),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2293,Z5564,Z2293,Z2293⟩,⟨(R u121 Z2973 121),(R (R Z6292 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z882,Z4250,(R (R Z7687 u64 64) u128 128),Z882⟩,⟨Z1750,Z5131,Z1750,Z1750⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5724,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3229,(R Z6594 u95 95),Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R (R Z6710 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u91 Z952 91),Z4299,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u91 Z952 91)⟩,⟨Z1805,Z5157,Z1805,Z1805⟩,⟨Z2637,Z5750,Z2637,Z2637⟩⟩,⟨⟨(R u65 Z208 65),Z3594,(R Z6942 u46 46),(R u65 Z208 65)⟩,⟨Z1124,(R (R Z4561 u42 42) u106 106),Z1124,Z1124⟩,⟨Z1970,Z5281,Z1970,Z1970⟩,⟨(R u117 Z2739 117),Z5819,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3806,(R Z7159 u46 46),(R u65 Z418 65)⟩,⟨Z1302,Z4722,Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z5401,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2895,Z6078,Z2895,Z2895⟩⟩,⟨⟨(R Z650 u78 78),Z4126,(R (R (R Z7485 u46 46) u64 64) u128 128),(R Z650 u78 78)⟩,⟨(R Z1496 u95 95),(R Z4878 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2398 u78 78),(R (R Z5667 u42 42) u106 106),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6377,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3427,Z6748,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),Z4402,Z7835,(R u4 Z990 4)⟩,⟨(R u4 Z1837 4),Z5188,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2674,(R (R Z5766 u42 42) u106 106),Z2674,Z2674⟩⟩,⟨⟨Z254,Z3671,(R Z6999 u30 30),Z254⟩,⟨Z1158,(R (R Z4583 u42 42) u106 106),Z1158,Z1158⟩,⟨(R u111 Z2008 111),Z5328,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2756 53),Z5839,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3854,(R Z7279 u46 46),(R Z490 u106 106)⟩,⟨Z1335,(R Z4781 u78 78),Z1335,Z1335⟩,⟨Z2224,Z5530,Z2224,Z2224⟩,⟨(R u57 Z2922 57),(R Z6154 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4170,(R Z7562 u46 46),(R u111 (R u79 Z749 79) 111)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),(R Z4899 u78 78),(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z5686,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,⟨(R Z3100 u128 128),Z6442,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3488,Z6823,(R u4 Z149 4)⟩,⟨(R u117 Z1053 117),Z4494,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1887 53),(R (R Z5225 u42 42) u106 106),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2698,(R (R Z5782 u42 42) u106 106),Z2698,Z2698⟩⟩,⟨⟨(R u79 Z316 79),Z3725,Z7048,(R u79 Z316 79)⟩,⟨Z1195,Z4620,Z1195,Z1195⟩,⟨Z2040,Z5361,Z2040,Z2040⟩,⟨(R u117 Z2788 117),Z5865,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3881,(R (R (R Z7361 u30 30) u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R (R Z4839 u42 42) u78 78) u106 106),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R Z2266 u42 42),(R (R Z5548 u42 42) u106 106),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2941 121),(R (R Z6232 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u1 Z817 1),Z4219,(R Z7650 u30 30),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5085,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2485 111),(R (R Z5712 u42 42) u106 106),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z6530 u64 64) u128 128),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3545,(R (R Z6877 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1100 u30 30),Z4537,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1945 u46 46),Z5264,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2718,Z5798,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z365 68),Z3775,(R (R Z7094 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u96 Z1228 96),Z4678,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2072,(R (R Z5379 u42 42) u106 106),Z2072,Z2072⟩,⟨(R u117 Z2836 117),Z6002,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4012 u42 42) u78 78) u106 106),(R (R Z7443 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u91 Z1430 91),(R Z4857 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5582,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u121 Z2979 121),Z6306,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z895,Z4266,(R Z7719 u46 46),Z895⟩,⟨(R Z1763 u106 106),Z5136,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2576,Z5730,Z2576,Z2576⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6638 u46 46),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3382,Z6725,(R u65 Z28 65)⟩,⟨(R u91 Z961 91),Z4309,Z7803,(R u91 Z961 91)⟩,⟨Z1815,Z5162,Z1815,Z1815⟩,⟨Z2649,(R (R Z5754 u42 42) u106 106),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z218 65),Z3611,(R (R Z6958 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1128,(R (R Z4566 u42 42) u106 106),Z1128,Z1128⟩,⟨Z1974,Z5285,Z1974,Z1974⟩,⟨(R u117 Z2743 117),Z5825,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3826,(R (R Z7172 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R Z1311 u30 30),(R Z4757 u78 78),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2189,Z5413,Z2189,Z2189⟩,⟨(R Z2906 u128 128),(R (R Z6098 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z663,Z4142,Z7510,Z663⟩,⟨(R u96 Z1527 96),(R Z4883 u78 78),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u111 Z2429 111),(R (R Z5671 u42 42) u106 106),(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3052,(R Z6386 u46 46),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3445,Z6773,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1006 68),Z4410,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),Z5192,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2679,(R (R Z5770 u42 42) u106 106),Z2679,Z2679⟩⟩,⟨⟨(R Z276 u78 78),Z3677,(R (R (R Z7008 u64 64) u95 95) u128 128),(R Z276 u78 78)⟩,⟨Z1167,(R (R Z4587 u42 42) u106 106),Z1167,Z1167⟩,⟨(R u111 Z2012 111),Z5333,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2760 53),Z5848,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z3861,(R (R Z7292 u64 64) u128 128),(R (R Z514 u15 15) u27 27)⟩,⟨Z1339,(R Z4792 u78 78),Z1339,Z1339⟩,⟨(R u111 Z2232 111),Z5534,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z2929 57),Z6170,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z773,Z4181,(R Z7574 u46 46),Z773⟩,⟨(R u96 Z1646 96),(R Z4903 u78 78),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u111 Z2448 111),Z5692,(R u111 Z2448 111),(R u111 Z2448 111)⟩,⟨(R Z3104 u128 128),Z6474,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3500,(R (R Z6838 u64 64) u128 128),(R u4 Z155 4)⟩,⟨(R u117 Z1062 117),Z4503,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1905 117),Z5233,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2703,(R (R Z5786 u42 42) u106 106),Z2703,Z2703⟩⟩,⟨⟨Z334,Z3735,Z7062,Z334⟩,⟨(R Z1208 u32 32),Z4639,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2052,Z5365,Z2052,Z2052⟩,⟨(R u53 Z2808 53),Z5869,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3885,(R (R Z7391 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4845 u78 78),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2276,Z5552,Z2276,Z2276⟩,⟨(R u121 Z2945 121),Z6250,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4228,(R (R (R Z7659 u64 64) u95 95) u128 128),(R u65 Z845 65)⟩,⟨Z1712,(R (R Z5105 u42 42) u106 106),Z1712,Z1712⟩,⟨Z2493,(R (R Z5716 u42 42) u106 106),Z2493,Z2493⟩,⟨Z3203,(R Z6546 u30 30),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3563,Z6896,(R u68 Z171 68)⟩,⟨Z1104,Z4542,Z1104,Z1104⟩,⟨(R Z1949 u46 46),(R (R Z5268 u42 42) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2724 53),Z5804,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3782,(R Z7124 u46 46),(R u68 Z372 68)⟩,⟨(R u57 Z1244 57),Z4685,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2078,Z5383,Z2078,Z2078⟩,⟨(R u117 Z2846 117),(R Z6014 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z606,(R Z4028 u78 78),(R (R (R Z7460 u64 64) u95 95) u128 128),Z606⟩,⟨(R u96 Z1438 96),(R (R (R Z4861 u42 42) u78 78) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u111 Z2323 111),Z5586,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u57 Z3000 57),Z6330,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z908,(R (R Z4275 u42 42) u106 106),(R (R (R Z7729 u46 46) u64 64) u128 128),Z908⟩,⟨Z1777,Z5140,Z1777,Z1777⟩,⟨Z2585,Z5734,Z2585,Z2585⟩,⟨Z3319,(R Z6657 u46 46),Z3319,Z3319⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37344 ok37344)
