import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s34138 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16980517089) (lf 1044959919931719728) (lf 90117)) (node (lf 2617548835) (lf 927843786880041018) (lf 936836688792502304) (lf 2617548835)) (node (lf 4765294659) (lf 9297996777246626889772) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451407) (lf 1080977167783460942) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 1384601) (lf 3424565) (lf 8560009903114404757516) (lf 1384601)) (node (lf 3959775267) (lf 123154362794068) (lf 7674737355146901635140) (lf 3959775267)) (node (lf 1663051) (lf 8043699246124900122670) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 8486484176279750525014) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456911) (lf 3424615) (lf 936826793187852302) (lf 11879456911)) (node (lf 62125695688749) (lf 125353386246244) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 927840487338524724) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177957) (lf 9372026979807314968678) (lf 16175177957) (lf 16175177957))) (node (node (lf 120409073868939) (lf 1134993976442454046) (lf 747685501624123414) (lf 120409073868939)) (node (lf 16510238886) (lf 9298077834343338311710) (lf 16510238886) (lf 16510238886)) (node (lf 135254360342726) (lf 9298140900131284402234) (lf 135254360342726) (lf 135254360342726)) (node (lf 2056419) (lf 15234482198) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1335431) (lf 3293449) (lf 16845094974) (lf 1335431)) (node (lf 125905692565667) (lf 1144016568860000314) (lf 7969840206738331500580) (lf 125905692565667)) (node (lf 125907840311491) (lf 1026915279752036396) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510288929) (lf 8855446074954330406990) (lf 6510288929) (lf 6510288929))) (node (node (lf 13624270987) (lf 3350935) (lf 7674674273965792755724) (lf 13624270987)) (node (lf 90673421238059478307651620) (lf 981902375571374166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 1080959575597416494) (lf 1679437) (lf 1679437)) (node (lf 132506789404901) (lf 9371981935014948159574) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161240211) (lf 3391859) (lf 6936669407425293664276) (lf 14161240211)) (node (lf 8855234388183685070992) (lf 1135039056553410672) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132505178579145) (lf 8265123228703135580212) (lf 132505178579145) (lf 132505178579145)) (node (lf 8523735087) (lf 124803965501452) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214764557) (lf 1008900883591462956) (lf 118753161887766) (lf 2214764557)) (node (lf 34638710399003) (lf 1134993975838146590) (lf 34638710399003) (lf 34638710399003)) (node (lf 123159866687688) (lf 1144016568390189114) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852564533) (lf 1022431474957811738) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1351813) (lf 3211543) (lf 639588117061419020) (lf 1351813)) (node (lf 11342766243) (lf 112159246712908) (lf 7305757426680649449520) (lf 11342766243)) (node (lf 127007486189767) (lf 8855446056262632734764) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859779) (lf 1135024762163740756) (lf 1859779) (lf 1859779))) (node (node (lf 918828891648401540) (lf 3457359) (lf 720654007852515342) (lf 918828891648401540)) (node (lf 130303739076749) (lf 1144031961552699397) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 9298140893534214635566) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909411) (lf 8855473103149164445786) (lf 909411) (lf 909411))) (node (node (lf 10256777031044749778950) (lf 3473789) (lf 738671706910261268) (lf 10256777031044749778950)) (node (lf 33538661834789) (lf 8043555122140730982430) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698602707) (lf 9372026952319524274228) (lf 14698602707) (lf 14698602707)) (node (lf 111225344864161882050265136) (lf 124804099719182) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 18144022421519) (lf 95666572001326) (lf 8560036932408750424090) (lf 18144022421519)) (node (lf 4094124085) (lf 8855446048566051340318) (lf 4094124085) (lf 4094124085)) (node (lf 6510305357) (lf 8043744298613848326220) (lf 6510305357) (lf 6510305357)) (node (lf 16577781975) (lf 972865487086747680) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 335889) (lf 3227943) (lf 693631310174011404) (lf 335889)) (node (lf 7046832169) (lf 1080977169327194190) (lf 972878680890736696) (lf 7046832169)) (node (lf 5436416069) (lf 7896017207143898185774) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229124) (lf 1080989262411497556) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7600842271574581174406) (lf 3473755) (lf 7969714093854136991758) (lf 7600842271574581174406)) (node (lf 34637770711055) (lf 1035951068658057312) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300559) (lf 8043618184630142189620) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859787) (lf 9298194964217533874272) (lf 1859787) (lf 1859787))) (node (node (lf 12416458905) (lf 918821194328277022) (lf 936830091722735636) (lf 12416458905)) (node (lf 134702591025317) (lf 8855247890182446678046) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232775721031) (lf 963872580610719802) (lf 52232775721031) (lf 52232775721031)) (node (lf 958547) (lf 936830092997951508) (lf 958547) (lf 958547))) (node (node (lf 88521357615247) (lf 98964972666932) (lf 738678306127511584) (lf 88521357615247)) (node (lf 139100905971885) (lf 8264925065921484406828) (lf 139100905971885) (lf 139100905971885)) (node (lf 696397) (lf 1026932873280389196) (lf 696397) (lf 696397)) (node (lf 14020088513050675347516) (lf 1022420480646676518) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 548871) (lf 139654890127584) (lf 882808887701962812) (lf 548871)) (node (lf 12013838499) (lf 981886979388424197) (lf 7969930276531855818784) (lf 12013838499)) (node (lf 13624729795) (lf 8043699245025388494892) (lf 13624729795) (lf 13624729795)) (node (lf 52232641437727) (lf 8043744299713359953998) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 1138699) (lf 3211577) (lf 7231862344203410636812) (lf 1138699)) (node (lf 12550774955) (lf 126452763508820) (lf 8560226106682844512324) (lf 12550774955)) (node (lf 5302214667) (lf 9371864819434403758126) (lf 5302214667) (lf 5302214667)) (node (lf 62129454243941) (lf 9371927891819419615318) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14026940557) (lf 3342697) (lf 7674728318260832927758) (lf 14026940557)) (node (lf 62125695672337) (lf 1144039658738401380) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553310987325458780586000) (lf 1008905279020630068) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676941) (lf 1135039055815180400) (lf 15906676941) (lf 15906676941))) (node (node (lf 981886983952621706) (lf 1144001175831429150) (lf 87965091233814) (lf 981886983952621706)) (node (lf 1405154423310975000) (lf 8043708244528061857822) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332287348809) (lf 8855446063959214129210) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859763) (lf 1130491477735243802) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597579) (lf 3162383) (lf 124807858077766) (lf 1597579)) (node (lf 125906229469349) (lf 963882479369502796) (lf 7674728330355460833316) (lf 125906229469349)) (node (lf 1026930679425286276) (lf 1144008871808499756) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101272273) (lf 9298194954321929224270) (lf 15101272273) (lf 15101272273))) (node (node (lf 1140957195) (lf 3227973) (lf 846753702068322316) (lf 1140957195)) (node (lf 97318390292645) (lf 1026938371845161046) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 8043744282121173909550) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789388457) (lf 1144031961552978006) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5704687637) (lf 3252619) (lf 693635712783958036) (lf 5704687637)) (node (lf 1482931) (lf 138546787581957) (lf 1482931) (lf 1482931)) (node (lf 8855446076609906966728) (lf 9298140896832749518900) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194319) (lf 1022435872064864268) (lf 16175194319) (lf 16175194319))) (node (node (lf 270349) (lf 1080958477495304236) (lf 108857959956502) (lf 270349)) (node (lf 94905178124558541550600218) (lf 8412679154799943008286) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008925627905540248) (lf 8855365009061525962828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16443547829) (lf 1044959918455324698) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 188423) (lf 3326231) (lf 5682263784414951669772) (lf 188423)) (node (lf 15503515811) (lf 113258623828046) (lf 8560136023695180660784) (lf 15503515811)) (node (lf 127008023044291) (lf 9298185928430976794668) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076773038304280644) (lf 1035947767908483156) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 43433863667727) (lf 3342673) (lf 78069486501902) (lf 43433863667727)) (node (lf 8707655931444491223180) (lf 1008926172224684122) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 1008901982096457774) (lf 1695823) (lf 1695823)) (node (lf 811051) (lf 9298239996915272777818) (lf 811051) (lf 811051))) (node (node (lf 2214797335) (lf 3408255) (lf 6789194534027151147028) (lf 2214797335)) (node (lf 31339638464533) (lf 6862972508620426952734) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 918836584202731578) (lf 14698569875) (lf 14698569875)) (node (lf 16175194321) (lf 1022435872199081998) (lf 16175194321) (lf 16175194321))) (node (node (lf 52229017165839) (lf 1008901982968873006) (lf 828747000140202010) (lf 52229017165839)) (node (lf 8389107771) (lf 8486529181489698734110) (lf 8389107771) (lf 8389107771)) (node (lf 8389353557) (lf 9298122895628379537484) (lf 8389353557) (lf 8389353557)) (node (lf 13872496543863466164312) (lf 137999447474208) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 79791760605869320014184452) (lf 3375405) (lf 76972122357772) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 1135020364855738446) (lf 972880879511126076) (lf 12416524455)) (node (lf 7047094345) (lf 7527109347266800336942) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 1080990361923141716) (lf 1892455) (lf 1892455))) (node (node (lf 2214731791) (lf 3342687) (lf 738668410522861582) (lf 2214731791)) (node (lf 91277957943849737030778894) (lf 123154228772960) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 9297996781644673400884) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224444023323630321834) (lf 1135030259722158176) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 3959676955) (lf 86870478979102) (lf 7674737328758622568468) (lf 3959676955)) (node (lf 6936804533563976614036) (lf 8043618172535514284062) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 52232641372183) (lf 1080966172667183162) (lf 52232641372183) (lf 52232641372183)) (node (lf 974899) (lf 1044959918052671508) (lf 974899) (lf 974899))) (node (node (lf 10738720910) (lf 981883683739484212) (lf 7674638256163890004000) (lf 10738720910)) (node (lf 69823216705567) (lf 6862999537914772619308) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690034767) (lf 9298194953222417596492) (lf 53332690034767) (lf 53332690034767)) (node (lf 2089087) (lf 1044959919260631078) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286739) (lf 3326211) (lf 1022431477239513148) (lf 286739)) (node (lf 29140078338083) (lf 1008908580038639674) (lf 6936768495413189017636) (lf 29140078338083)) (node (lf 1613893) (lf 8043708252224643252268) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 9371909873022863589454) (lf 1843297) (lf 1843297))) (node (node (lf 1812062219) (lf 3359035) (lf 6789194529629104635916) (lf 1812062219)) (node (lf 11745452171) (lf 8053751813) (lf 972886377472131142) (lf 11745452171)) (node (lf 13758980291) (lf 8412643134799017001006) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243913) (lf 1008923972329013334) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7674638256168252850316) (lf 3285391) (lf 936826794127523854) (lf 7674638256168252850316)) (node (lf 11879702701) (lf 126452763656294) (lf 11879702701) (lf 11879702701)) (node (lf 132505178595533) (lf 1144013269855010868) (lf 132505178595533) (lf 132505178595533)) (node (lf 15906480301) (lf 1022395190134030348) (lf 15906480301) (lf 15906480301))) (node (node (lf 4093911067) (lf 918828890909671468) (lf 91265773649942) (lf 4093911067)) (node (lf 11511308765289616048152) (lf 9371873817837565493278) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426865689) (lf 8486529196882861523002) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389599349) (lf 1022418280818081818) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 7158066364012550996100) (lf 3293455) (lf 138002668699728) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 1026932874152804428) (lf 1044925280483524644) (lf 8412526037914533249156)) (node (lf 47834058006599) (lf 9371909854331165917228) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709555343520) (lf 1144027563506466894) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 5167751181) (lf 3162439) (lf 882782499087351820) (lf 5167751181)) (node (lf 103915728511141) (lf 1080981567373705302) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082829) (lf 963865985822670894) (lf 114912724082829) (lf 114912724082829)) (node (lf 1049465172316979368) (lf 8855446081551400173658) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83572884127876) (lf 3449251) (lf 6936696429023057936404) (lf 83572884127876)) (node (lf 1532083) (lf 139646903238776) (lf 1532083) (lf 1532083)) (node (lf 8855446076609906933904) (lf 8855446060660679245876) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040911023) (lf 1022398488803180558) (lf 16040911023) (lf 16040911023))) (node (node (lf 499733) (lf 1135001673158066220) (lf 127550328913942) (lf 499733)) (node (lf 103916399583387) (lf 9371909846634584522782) (lf 103916399583387) (lf 103916399583387)) (node (lf 6107586587) (lf 981896874993287244) (lf 6107586587) (lf 6107586587)) (node (lf 8121147495) (lf 1022418281220735008) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1368199) (lf 3277089) (lf 6493920523659648335884) (lf 1368199)) (node (lf 2751782949) (lf 981897977524863054) (lf 936845485825196080) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 9298239971626505338924) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132933) (lf 1144034160575987796) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 113810124972175) (lf 3473751) (lf 693632412101591054) (lf 113810124972175)) (node (lf 1433647) (lf 1080983766262743130) (lf 1433647) (lf 1433647)) (node (lf 52232238784527) (lf 9298194936729743179822) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941731) (lf 9372081016405773746266) (lf 1941731) (lf 1941731))) (node (node (lf 3825410069) (lf 3539327) (lf 792714904586289172) (lf 3825410069)) (node (lf 93091568025198314593337364) (lf 8043564129339985739806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5973385285) (lf 9298077849736501100602) (lf 5973385285) (lf 5973385285)) (node (lf 16175177905) (lf 1022405086275698708) (lf 16175177905) (lf 16175177905))) (node (node (lf 52228882915351) (lf 1080959575597105159) (lf 972862187813453850) (lf 52228882915351)) (node (lf 8389107757) (lf 9298194927933650157598) (lf 8389107757) (lf 8389107757)) (node (lf 1024091) (lf 9298140910026889052236) (lf 1024091) (lf 1024091)) (node (lf 1040507) (lf 1022420480512458788) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1646727) (lf 3522861) (lf 693631312589963276) (lf 1646727)) (node (lf 15637749925) (lf 1144027564110495822) (lf 891816086621175868) (lf 15637749925)) (node (lf 14564270279) (lf 8043618181331607306286) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 131949449314388) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473613) (lf 3514795) (lf 792711606051405838) (lf 3288473613)) (node (lf 96218744414351) (lf 1144037459580928096) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071971074416656526) (lf 8265060178308352278580) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 7584194637) (lf 9298194966416557129828) (lf 7584194637) (lf 7584194637))) (node (node (lf 50031738740763) (lf 1008893186875850782) (lf 936830092662407188) (lf 50031738740763)) (node (lf 9002857884217955877012) (lf 837756400163045406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 8043744288718243676218) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023669) (lf 124805575901206) (lf 2023669) (lf 2023669))) (node (node (lf 10625756950164884619280) (lf 1080962875541815348) (lf 7674674284960909033504) (lf 10625756950164884619280)) (node (lf 1548473) (lf 8855247897879028072492) (lf 1548473) (lf 1548473)) (node (lf 69825498701911) (lf 1135019264605880396) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544902398014) (lf 1022424879364341808) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1335429) (lf 3178761) (lf 1044938474623098940) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 1080966172666970119) (lf 8560081973902582349860) (lf 88253503491431971867082756)) (node (lf 97926090784102505085681668) (lf 9371873825534146887724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690018385) (lf 981897976518230094) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11476770955) (lf 3522875) (lf 792710506539778060) (lf 11476770955)) (node (lf 33538393350181) (lf 138547525812308) (lf 1044949469739335760) (lf 33538393350181)) (node (lf 14698537163) (lf 981880382318870574) (lf 14698537163) (lf 14698537163)) (node (lf 66527500738633) (lf 1026938370838528086) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10403094675) (lf 3457393) (lf 81368021385236) (lf 10403094675)) (node (lf 16174686383) (lf 1135033558256893959) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353743) (lf 8855401024664405458996) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584210991) (lf 1022405085738827788) (lf 7584210991) (lf 7584210991))) (node (node (lf 221205) (lf 94566926155820) (lf 101161378447382) (lf 221205)) (node (lf 1515673) (lf 1026907583170641950) (lf 1515673) (lf 1515673)) (node (lf 103972048137830297584074776) (lf 9298194943326812946490) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389566565) (lf 124804905025562) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 303109) (lf 3195157) (lf 1044959922616074328) (lf 303109)) (node (lf 10846892702916925472774) (lf 1035940073541779532) (lf 6936804530807277813808) (lf 10846892702916925472774)) (node (lf 98530627489893313900199942) (lf 981879284820557868) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811075) (lf 1026938369496236116) (lf 811075) (lf 811075))) (node (node (lf 774698310208405636) (lf 3293511) (lf 666610814337318926) (lf 774698310208405636)) (node (lf 130304812916909) (lf 1135024762163740677) (lf 130304812916909) (lf 130304812916909)) (node (lf 130306155323533) (lf 8412697177994545545262) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 8486529214475047567450) (lf 893027) (lf 893027))) (node (node (lf 47830836387863) (lf 3375485) (lf 720657310548230164) (lf 47830836387863)) (node (lf 12550824083) (lf 6641602572536254922782) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 9371972909123995729972) (lf 6107603027) (lf 6107603027)) (node (lf 1974385) (lf 1022408384407977998) (lf 1974385) (lf 1974385))) (node (node (lf 18144022454295) (lf 837765197128482862) (lf 7674566195271317061658) (lf 18144022454295)) (node (lf 9224218816401005428890) (lf 981871588239163422) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 137453651968154) (lf 1080976068271833164) (lf 137453651968154) (lf 137453651968154)) (node (lf 7986798679) (lf 1022424878290599968) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 335879) (lf 3260709) (lf 7674512144379207122956) (lf 335879)) (node (lf 3288670245) (lf 1026933973798649934) (lf 8560136028093227171896) (lf 3288670245)) (node (lf 4899528773) (lf 9372080991117006307372) (lf 4899528773) (lf 4899528773)) (node (lf 128108474179749) (lf 123153356161108) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113811198828687) (lf 3342681) (lf 6789122473134578204686) (lf 113811198828687)) (node (lf 34637904994343) (lf 1144034161180262490) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929465358) (lf 9372080992216517935150) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958115) (lf 9298185957018279116896) (lf 1958115) (lf 1958115))) (node (node (lf 5973155865) (lf 8926167047) (lf 7674692292762348781588) (lf 5973155865)) (node (lf 99517816152213) (lf 9371729702649489375262) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974708232082422267924) (lf 8855364999165921312826) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16174948529) (lf 1022413882368851988) (lf 16174948529) (lf 16174948529))) (node (node (lf 34636696838159) (lf 1135002772669693998) (lf 1044919782925385754) (lf 34636696838159)) (node (lf 139100906021045) (lf 1144001175227400222) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389402701) (lf 9298167931624653324364) (lf 8389402701) (lf 8389402701)) (node (lf 2089211) (lf 124805576376356) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646725) (lf 3260721) (lf 720652910354235404) (lf 1646725)) (node (lf 1400875) (lf 119852807913479) (lf 108857959956542) (lf 1400875)) (node (lf 15638012101) (lf 9297996778346138517550) (lf 15638012101) (lf 15638012101)) (node (lf 128108608413863) (lf 139646433427540) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5436219409) (lf 3457381) (lf 846754799432466446) (lf 5436219409)) (node (lf 1071953480082866318) (lf 1080989263820882020) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 53331750412365) (lf 927840484922605620) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315693613) (lf 1135032458745413732) (lf 7315693613) (lf 7315693613))) (node (node (lf 102815008776331) (lf 1080950780913909790) (lf 846761396367736854) (lf 102815008776331)) (node (lf 135252279705766) (lf 8043699237328807100446) (lf 135252279705766) (lf 135252279705766)) (node (lf 118761685926086) (lf 9298122885732774887482) (lf 118761685926086) (lf 118761685926086)) (node (lf 2056439) (lf 16844832790) (lf 2056439) (lf 2056439))) (node (node (lf 15100813471) (lf 1135006070465789959) (lf 7674692299359418548256) (lf 15100813471)) (node (lf 1515697) (lf 7600896322462261133356) (lf 1515697) (lf 1515697)) (node (lf 69825498701855) (lf 981897974504915022) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833121) (lf 936845487771353136) (lf 17114833121) (lf 17114833121)))))) (node (node (node (node (node (lf 548869) (lf 2072817) (lf 846777891659677752) (lf 548869)) (node (lf 3422855203) (lf 102263507550266) (lf 972865486348337184) (lf 3422855203)) (node (lf 5570601027) (lf 9371783753541599313964) (lf 5570601027) (lf 5570601027)) (node (lf 52232909873183) (lf 113257751412814) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 1646745) (lf 3473717) (lf 6493992581253686394892) (lf 1646745)) (node (lf 3959775243) (lf 125353251864660) (lf 891820484667686980) (lf 3959775243)) (node (lf 5302231115) (lf 8855355985369596788782) (lf 5302231115) (lf 5302231115)) (node (lf 9076843046387410583718) (lf 8855419057754612645974) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 14026940559) (lf 3457383) (lf 972855590743687182) (lf 14026940559)) (node (lf 62125695688745) (lf 1135032459349426276) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192777) (lf 9298086853637220974644) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175177933) (lf 1135033558257041510) (lf 16175177933) (lf 16175177933))) (node (node (lf 837756402512576650) (lf 1134993975837704199) (lf 792721498568917014) (lf 837756402512576650)) (node (lf 1515577) (lf 9371864810638310735902) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 9371927876426256826426) (lf 1777753) (lf 1777753)) (node (lf 2056403) (lf 16845094934) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597575) (lf 3326217) (lf 1044959921273897028) (lf 1597575)) (node (lf 125906229436579) (lf 927853682350473292) (lf 846766896207855652) (lf 125906229436579)) (node (lf 125907840344261) (lf 1080958476085788716) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510223393) (lf 1008919574282502222) (lf 6510223393) (lf 6510223393))) (node (node (lf 11476885643) (lf 3547567) (lf 846753699920838668) (lf 11476885643)) (node (lf 90673421184014633310388236) (lf 1008923973201428566) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388921925) (lf 95665565368366) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108608659657) (lf 9298239994716249522262) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 945853788618653843) (lf 3424627) (lf 693635710636474388) (lf 945853788618653843)) (node (lf 1466419) (lf 1144046255673950320) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 8486484157588052852788) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449731119) (lf 1022424876948422668) (lf 7449731119) (lf 7449731119))) (node (node (lf 4093911061) (lf 1026915281966759980) (lf 6308741142) (lf 4093911061)) (node (lf 33539064487963) (lf 1144001175227105310) (lf 33539064487963) (lf 33539064487963)) (node (lf 1008925627905540248) (lf 9372080998813587701818) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852433461) (lf 1022435873004388378) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1613957) (lf 3227927) (lf 7305550241306580729868) (lf 1613957)) (node (lf 11745435815) (lf 1135019265209892940) (lf 7674692308155511570480) (lf 11745435815)) (node (lf 127008023060679) (lf 1008900882584829996) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 1144031961552699476) (lf 1859747) (lf 1859747))) (node (node (lf 1171471) (lf 3178833) (lf 792711602964185102) (lf 1171471)) (node (lf 130304812884109) (lf 1144031962022789206) (lf 130304812884109) (lf 130304812884109)) (node (lf 1062963875027697804) (lf 9371927869829187059758) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 909387) (lf 1035947769116541018) (lf 909387) (lf 909387))) (node (node (lf 10256777031044682629126) (lf 3539325) (lf 7674584206371291693076) (lf 10256777031044682629126)) (node (lf 29140480991253) (lf 774706005379743774) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134467) (lf 1135006070466347060) (lf 14430134467) (lf 14430134467)) (node (lf 13577312605488510795824) (lf 1022425976594284558) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 34636831121431) (lf 963865986695086126) (lf 6936768489915630878746) (lf 34636831121431)) (node (lf 68723570860085) (lf 1008893186003435550) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389402715) (lf 8265105227498765598796) (lf 8389402715) (lf 8389402715)) (node (lf 2023655) (lf 1022435873407041568) (lf 2023655) (lf 2023655)))) (node (node (node (lf 598033) (lf 3260711) (lf 720652908340887564) (lf 598033)) (node (lf 7046897705) (lf 113258624122958) (lf 1044936275599802424) (lf 7046897705)) (node (lf 5973286981) (lf 8264952088618760306734) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229092) (lf 125352379449428) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7600842271574514024582) (lf 3490139) (lf 720654012013346830) (lf 7600842271574514024582)) (node (lf 91277957943850287122169894) (lf 1080987063388209157) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 8264979113515059462196) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859755) (lf 9371981940512506298464) (lf 1859755) (lf 1859755))) (node (node (lf 14563942553) (lf 927828393583034398) (lf 972858889278570516) (lf 14563942553)) (node (lf 134702591025301) (lf 9297969747952281223198) (lf 134702591025301) (lf 134702591025301)) (node (lf 52232775720983) (lf 981886979388637242) (lf 52232775720983) (lf 52232775720983)) (node (lf 958515) (lf 1022435872601735188) (lf 958515) (lf 958515))) (node (node (lf 87971601793166) (lf 98965106884660) (lf 8560036935707285307424) (lf 87971601793166)) (node (lf 1135011022429913260) (lf 8412499018511429255212) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1024085) (lf 9298185946023162839116) (lf 1024085) (lf 1024085)) (node (lf 16980549821) (lf 124805710331942) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 155659) (lf 3162371) (lf 1022424880169648188) (lf 155659)) (node (lf 11476983971) (lf 981886982274367546) (lf 936836689732173856) (lf 11476983971)) (node (lf 14161600707) (lf 8265060173910305767468) (lf 14161600707) (lf 14161600707)) (node (lf 69825364418591) (lf 8265105228598277226574) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 1006739467) (lf 3227961) (lf 7674584201973245181964) (lf 1006739467)) (node (lf 11611234443) (lf 126452897726548) (lf 8560262135479863541828) (lf 11611234443)) (node (lf 6107521091) (lf 927837186387722286) (lf 6107521091) (lf 6107521091)) (node (lf 66527500755045) (lf 8412724221582542372950) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879587985) (lf 3359083) (lf 882783598598979598) (lf 11879587985)) (node (lf 11215841098488869093392) (lf 1080990363332509798) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461298487312) (lf 1080962874132299828) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 15906676909) (lf 9372081028500401651824) (lf 15906676909) (lf 15906676909))) (node (node (lf 981886983751221386) (lf 783720902088310828) (lf 972865486348091414) (lf 981886983751221386)) (node (lf 1405189058262892568) (lf 8265069173412979130398) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 66526963769431) (lf 1008908579166224442) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 1022407285701640218) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1335443) (lf 3211535) (lf 1044959921408114758) (lf 1335443)) (node (lf 125906229502117) (lf 963882479503720524) (lf 8560172045895129923620) (lf 125906229502117)) (node (lf 1026932878448541828) (lf 8043744281021662281772) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709622460577) (lf 9371981930616901648462) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5167489035) (lf 3260741) (lf 936825693676224524) (lf 5167489035)) (node (lf 103915728511147) (lf 1035945570965700694) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436448781) (lf 8265105211006091182126) (lf 5436448781) (lf 5436448781)) (node (lf 1080992019110461640) (lf 9372081014206750490710) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 83418980840614172431630340) (lf 3375481) (lf 8559982885914686996500) (lf 83418980840614172431630340)) (node (lf 12550840499) (lf 138547391594616) (lf 12550840499) (lf 12550840499)) (node (lf 8265082710607389065360) (lf 9371927873127721943092) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194287) (lf 124803965763596) (lf 16175194287) (lf 16175194287))) (node (node (lf 499745) (lf 1080958476085460999) (lf 114355518177302) (lf 499745)) (node (lf 94905178115550791936065562) (lf 8855401012569777553438) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 123159866572952) (lf 927853681478058060) (lf 123159866572952) (lf 123159866572952)) (node (lf 138554908639412) (lf 1022407286104293408) (lf 138554908639412) (lf 138554908639412)))) (node (node (node (lf 319495) (lf 3391773) (lf 5903624713299868942348) (lf 319495)) (node (lf 15503581351) (lf 963883578881130574) (lf 96763331985456) (lf 15503581351)) (node (lf 127008023109831) (lf 9371972904725949218860) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280612) (lf 1080983764853276756) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81604190059559036492267526) (lf 3424597) (lf 972855590743359502) (lf 81604190059559036492267526)) (node (lf 8707709976289488486540) (lf 1008926172358901850) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523139655) (lf 9298167915131978907694) (lf 44535523139655) (lf 44535523139655)) (node (lf 614443) (lf 9372026973210245202010) (lf 614443) (lf 614443))) (node (node (lf 3825410071) (lf 3441023) (lf 6936768486617095995412) (lf 3825410071)) (node (lf 33538661720085) (lf 7527055295275178770462) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972369477) (lf 7896125300132025040954) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194289) (lf 1044959917650018318) (lf 16175194289) (lf 16175194289))) (node (node (lf 52231030448159) (lf 1008901983103090734) (lf 846761396502233114) (lf 52231030448159)) (node (lf 4094074925) (lf 1026907584512950302) (lf 4094074925) (lf 4094074925)) (node (lf 745557) (lf 8265123241897275113548) (lf 745557) (lf 745557)) (node (lf 13872496543863466164280) (lf 1044959918857977888) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1187975) (lf 3391789) (lf 5903651734897633214476) (lf 1187975)) (node (lf 15637749927) (lf 1144027563506122757) (lf 103360401752124) (lf 15637749927)) (node (lf 7047159881) (lf 7600896323561772761134) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 126451891093588) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3288473615) (lf 3375457) (lf 7674593210272011567118) (lf 3288473615)) (node (lf 97318524510351) (lf 123154362990688) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416656582) (lf 9371783757939645825076) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1941613) (lf 1144037459111116896) (lf 1941613) (lf 1941613))) (node (node (lf 6107160603) (lf 963857190602063902) (lf 891794096388620308) (lf 6107160603)) (node (lf 9002857885867424759972) (lf 8264979101420431556638) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 102262635135034) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811059) (lf 124804904730646) (lf 811059) (lf 811059))) (node (node (lf 10671571086) (lf 1008905281503756340) (lf 7969786161343779700768) (lf 10671571086)) (node (lf 69823216607263) (lf 7896017206044386557996) (lf 69823216607263) (lf 69823216607263)) (node (lf 69825498701915) (lf 1080976068808933452) (lf 69825498701915) (lf 69825498701915)) (node (lf 69826975096895) (lf 846773493613166640) (lf 69826975096895) (lf 69826975096895))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 972880880249536572) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 1008908580172857402) (lf 7674638258362913259556) (lf 29140078370853)) (node (lf 55531042021443) (lf 8265069181109560524844) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510338137) (lf 8265123242996786741326) (lf 6510338137) (lf 6510338137))) (node (node (lf 5033385995) (lf 3391803) (lf 6936768482219049484300) (lf 5033385995)) (node (lf 12550758563) (lf 8926462036) (lf 8560262136579375169606) (lf 12550758563)) (node (lf 14698520779) (lf 9298086850338686091310) (lf 14698520779) (lf 14698520779)) (node (lf 62129454243881) (lf 9298167937122211463254) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1204243) (lf 3375473) (lf 972855591146553358) (lf 1204243)) (node (lf 132503030849709) (lf 126452897874022) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912858316945) (lf 8043744285419708792884) (lf 114912858316945) (lf 114912858316945)) (node (lf 7584211047) (lf 1022398488668962828) (lf 7584211047) (lf 7584211047))) (node (node (lf 270363) (lf 918828887084204039) (lf 846773490995822614) (lf 270363)) (node (lf 1515701) (lf 963857187447930910) (lf 1515701) (lf 1515701)) (node (lf 66526963769369) (lf 8855464078357723643962) (lf 66526963769369) (lf 66526963769369)) (node (lf 8121131109) (lf 846761398985261082) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1089541) (lf 3326223) (lf 1044959922079203408) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1026932871938015239) (lf 6936768496512700645414) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 8265123224305089069100) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859683) (lf 9372081009808703979598) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017446539126980612) (lf 3211591) (lf 972854491634925580) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 117655797940229) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713566560397) (lf 9298122879135705120814) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110232232) (lf 1008926171352268890) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 810731505810817156) (lf 3473785) (lf 720657308400746516) (lf 810731505810817156)) (node (lf 1466531) (lf 1144052852743716988) (lf 1466531) (lf 1466531)) (node (lf 8855446076609772716176) (lf 1008905280631341108) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718415) (lf 124804099391502) (lf 17114718415) (lf 17114718415))) (node (node (lf 499725) (lf 1144008872278605868) (lf 6493974574551758274586) (lf 499725)) (node (lf 1126003273486450858) (lf 8265123216608507674654) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 104576584825607806998102042) (lf 1008918473160163404) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147479) (lf 846764697520144416) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1630343) (lf 3178789) (lf 6789068428839538032652) (lf 1630343)) (node (lf 3288670247) (lf 1008919575154917454) (lf 972874282844225584) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 9372026947921477763116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307766132901) (lf 1026943867054456916) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 113811198713999) (lf 3178841) (lf 693632414249074702) (lf 113811198713999)) (node (lf 26941189349415) (lf 119855693889626) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232104501263) (lf 9298239972726016966702) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056429) (lf 8486529217773582450784) (lf 2056429) (lf 2056429))) (node (node (lf 5972893717) (lf 95666437472263) (lf 7674674278363839266836) (lf 5972893717)) (node (lf 93091568025196665124454420) (lf 8486285987109820284958) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973385237) (lf 927843783457488954) (lf 5973385237) (lf 5973385237)) (node (lf 132507057660081) (lf 1022407285298987028) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 34636696870927) (lf 95665565057029) (lf 84668704079898) (lf 34636696870927)) (node (lf 12685107381) (lf 9298239963929923944478) (lf 12685107381) (lf 12685107381)) (node (lf 6510256205) (lf 9371927886321861476428) (lf 6510256205) (lf 6510256205)) (node (lf 1007707) (lf 124805576114212) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187973) (lf 3457327) (lf 693631314737446924) (lf 1187973)) (node (lf 12416589993) (lf 117656670355540) (lf 7969930291925018607676) (lf 12416589993)) (node (lf 15638012103) (lf 8264979110216524578862) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777095) (lf 1135039055815114836) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 5435957261) (lf 3375461) (lf 828740400922951694) (lf 5435957261)) (node (lf 131403384938639) (lf 1144037459715145824) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074416623758) (lf 8412634130898297126964) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 7584194605) (lf 9371981942711529554020) (lf 7584194605) (lf 7584194605))) (node (node (lf 50031738707979) (lf 1008893187010068510) (lf 972858889681436692) (lf 50031738707979)) (node (lf 9002857885867424645268) (lf 9297996769550045495326) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 8265105217603160948794) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007267) (lf 124805710135318) (lf 2007267) (lf 2007267))) (node (node (lf 10805829785) (lf 98964972961844) (lf 7969822190140798730272) (lf 10805829785)) (node (lf 1548465) (lf 9297969755648862617644) (lf 1548465) (lf 1548465)) (node (lf 53332690001951) (lf 1144026463994839116) (lf 53332690001951) (lf 53332690001951)) (node (lf 14093884496544365527102) (lf 1022425978875985968) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1597573) (lf 3211529) (lf 1044959920737026108) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 102263507845178) (lf 7674674287159932289060) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 963864884029325356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332690018337) (lf 9298140911126400680014) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 13624254603) (lf 3162431) (lf 8560081960708442816524) (lf 13624254603)) (node (lf 26941055082509) (lf 139646903238740) (lf 1044953867785846872) (lf 26941055082509)) (node (lf 13893197963) (lf 1008901980485746734) (lf 13893197963) (lf 13893197963)) (node (lf 66527500738601) (lf 9298185951520720978006) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 12013707411) (lf 3482023) (lf 81370168868884) (lf 12013707411)) (node (lf 11879686313) (lf 1135033558995271782) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573265) (lf 963869284357554228) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523735143) (lf 1022408384273760268) (lf 8523735143) (lf 8523735143))) (node (node (lf 4093861901) (lf 963864887183458348) (lf 103358254252054) (lf 4093861901)) (node (lf 12416622761) (lf 1035914782559600670) (lf 12416622761) (lf 12416622761)) (node (lf 103972048137830297449857048) (lf 9298239979323086733370) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8389566549) (lf 137999044558874) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 565253) (lf 3277077) (lf 127558583386206) (lf 565253)) (node (lf 88859811084653856798556166) (lf 1080976069681348684) (lf 828759094768107568) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 9298140892434703007788) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811043) (lf 1035945568885194836) (lf 811043) (lf 811043))) (node (node (lf 918813498284261508) (lf 3342663) (lf 7674512145478718750734) (lf 918813498284261508)) (node (lf 130304007577741) (lf 1135024762768031830) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 8486484154289517969454) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007725) (lf 8855464095949909688410) (lf 1007725) (lf 1007725))) (node (node (lf 10256524826167014998022) (lf 3391869) (lf 8560009907512451268628) (lf 10256524826167014998022)) (node (lf 1482805) (lf 6862963501421172195358) (lf 1482805) (lf 1482805)) (node (lf 5704933443) (lf 9298194940028278063156) (lf 5704933443) (lf 5704933443)) (node (lf 62129454063665) (lf 1022413881966198798) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18144022454287) (lf 918829990421299246) (lf 7969714100451206758426) (lf 18144022454287)) (node (lf 1126002723126591642) (lf 9298140884738121613342) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1126020317460381850) (lf 112158239785036) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17114783975) (lf 1022425977802244128) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 598023) (lf 3309861) (lf 7969660049559096819724) (lf 598023)) (node (lf 3825541157) (lf 1035941172919189582) (lf 891813887597920312) (lf 3825541157)) (node (lf 5436416071) (lf 6862999539014284247086) (lf 5436416071) (lf 5436416071)) (node (lf 134706081079461) (lf 1135030259721961556) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 6936696425724523053070) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 1026943869269082208) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644900102929432590) (lf 7600896326860307644468) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056431) (lf 9371972933313251541088) (lf 2056431) (lf 2056431))) (node (node (lf 10805780629) (lf 131950321729543) (lf 7969840197942238478356) (lf 10805780629)) (node (lf 103916265447589) (lf 6862999530218191224862) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 927843785873408058) (lf 1761367) (lf 1761367)) (node (lf 8892402629997261095088) (lf 846758100450377748) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 52228882882575) (lf 1144009971790233646) (lf 6493992592248802672672) (lf 52228882882575)) (node (lf 12685058221) (lf 9372080983420424912926) (lf 12685058221) (lf 12685058221)) (node (lf 794701) (lf 9371954907919625748556) (lf 794701) (lf 794701)) (node (lf 2056411) (lf 1044959919126413348) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1253521) (lf 3309873) (lf 7674566187574735667212) (lf 1253521)) (node (lf 3154485291) (lf 123151745449989) (lf 972891874627551294) (lf 3154485291)) (node (lf 14564335817) (lf 9371783754641110941742) (lf 14564335817) (lf 14564335817)) (node (lf 131407143297191) (lf 1144052852273938516) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 82209907429036952849072140) (lf 3539301) (lf 7674692289463813898254) (lf 82209907429036952849072140)) (node (lf 1071953480082833550) (lf 1080989262411497479) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 62127843434573) (lf 8265069185507607035956) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389501005) (lf 1144039658134372452) (lf 8389501005) (lf 8389501005))) (node (node (lf 120407194820747) (lf 1080950781048127518) (lf 84666556301334) (lf 120407194820747)) (node (lf 16510288050) (lf 8265060166213724373022) (lf 16510288050) (lf 16510288050)) (node (lf 135254427492562) (lf 9371909862027747311674) (lf 135254427492562) (lf 135254427492562)) (node (lf 2023651) (lf 124807857881110) (lf 2023651) (lf 2023651))) (node (node (lf 15100813465) (lf 1135006071204577332) (lf 7969840204539308245024) (lf 15100813465)) (node (lf 1515681) (lf 8264979109117012951084) (lf 1515681) (lf 1515681)) (node (lf 52232909938767) (lf 1008919572671791182) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089213) (lf 1022435874480783408) (lf 2089213) (lf 2089213)))))) (node (node (node (node (node (lf 90119) (lf 2072801) (lf 138001058086968) (lf 90119)) (node (lf 11208532131) (lf 963872583764852794) (lf 87967238963232) (lf 11208532131)) (node (lf 13356277955) (lf 7600977387255553949740) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451359) (lf 1135020364117213262) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 1646761) (lf 3522869) (lf 6936714439023520940044) (lf 1646761)) (node (lf 11745468587) (lf 125353386082388) (lf 8560181070686570725444) (lf 11745468587)) (node (lf 6107537483) (lf 918829989548884014) (lf 6107537483) (lf 6107537483)) (node (lf 9076870067985174806694) (lf 981902374564741206) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10805715085) (lf 3260777) (lf 78071634313230) (lf 10805715085)) (node (lf 62125695688721) (lf 1135032459483644004) (lf 62125695688721) (lf 62125695688721)) (node (lf 62128917192721) (lf 963869282075836468) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177901) (lf 1144040757646000230) (lf 16175177901) (lf 16175177901))) (node (node (lf 981871590588432522) (lf 1134993976576671774) (lf 828750296124751894) (lf 981871590588432522)) (node (lf 66524279119913) (lf 927828390294700062) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287348821) (lf 8412724206189379584058) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056371) (lf 127558583386134) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1204363) (lf 3195149) (lf 1022431477910601798) (lf 1204363)) (node (lf 99517413531813) (lf 927853682484691020) (lf 936838887815757860) (lf 99517413531813)) (node (lf 918844288368394372) (lf 94566053740588) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332287299617) (lf 9298167932724164952142) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 13624369291) (lf 3178821) (lf 7674692288364302270476) (lf 13624369291)) (node (lf 90673421238059478307651596) (lf 1008923973335646294) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 42336231399437) (lf 1135002771931168814) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608659625) (lf 9372026971011221946454) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1220629) (lf 3473779) (lf 7674539170375017906196) (lf 1220629)) (node (lf 3959857203) (lf 1144046255204073479) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 8855419039062914973748) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194343) (lf 1022425976460066828) (lf 16175194343) (lf 16175194343))) (node (node (lf 270357) (lf 1026915279751708679) (lf 107758448312342) (lf 270357)) (node (lf 94905178124558541550665770) (lf 8043744273325080887326) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123159866687640) (lf 927853679062138956) (lf 123159866687640) (lf 123159866687640)) (node (lf 16980549861) (lf 124804905287706) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1105927) (lf 3277079) (lf 7674485122781442850828) (lf 1105927)) (node (lf 15503532199) (lf 1144026464464650316) (lf 7969840213335401267248) (lf 15503532199)) (node (lf 118211393151171) (lf 9298167914032467279916) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876069) (lf 1008926169741606996) (lf 1876069) (lf 1876069))) (node (node (lf 43432789811215) (lf 3211601) (lf 828740400520019982) (lf 43432789811215)) (node (lf 6936768500368374268044) (lf 1144031961552699399) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 8412724199592309817390) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 909355) (lf 9298194960918998990938) (lf 909355) (lf 909355))) (node (node (lf 1253401) (lf 3359103) (lf 7969732111551181389844) (lf 1253401)) (node (lf 33538930286629) (lf 9297933719155262193694) (lf 33538930286629) (lf 33538930286629)) (node (lf 14430134419) (lf 1144013269855305780) (lf 14430134419) (lf 14430134419)) (node (lf 13577312605488242360368) (lf 936826794463068174) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 52229017165847) (lf 963865986829303854) (lf 792718203121172506) (lf 52229017165847)) (node (lf 4094124077) (lf 9298167906335885885470) (lf 4094124077) (lf 4094124077)) (node (lf 794715) (lf 8486466156383682871372) (lf 794715) (lf 794715)) (node (lf 2023639) (lf 87967574769696) (lf 2023639) (lf 2023639)))) (node (node (node (lf 335897) (lf 3309863) (lf 846753699786309644) (lf 335897)) (node (lf 11342766245) (lf 113258758340686) (lf 882808885621538876) (lf 11342766245)) (node (lf 7047028805) (lf 810743598491795502) (lf 7047028805) (lf 7047028805)) (node (lf 8707908163813707907236) (lf 1135032458745249876) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1187857) (lf 3539291) (lf 8560009904213916385294) (lf 1187857)) (node (lf 91277957880799342247591950) (lf 1080987064797626464) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 114912858267791) (lf 8855274923874838855732) (lf 114912858267791) (lf 114912858267791)) (node (lf 2056363) (lf 9298240000213807661152) (lf 2056363) (lf 2056363))) (node (node (lf 14564139161) (lf 927828393717252126) (lf 81370169196564) (lf 14564139161)) (node (lf 103915996881045) (lf 7600896314765679738910) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 1008908577555513402) (lf 48934106488855) (lf 48934106488855)) (node (lf 974947) (lf 81370505003028) (lf 974947) (lf 974947))) (node (node (lf 10738720922) (lf 963869285229969460) (lf 6936768493214165762080) (lf 10738720922)) (node (lf 34638576082975) (lf 783720901215895596) (lf 34638576082975) (lf 34638576082975)) (node (lf 1024077) (lf 8855473095452583051340) (lf 1024077) (lf 1024077)) (node (lf 16980484285) (lf 1022435873809694758) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 286731) (lf 3195139) (lf 891816086956720188) (lf 286731)) (node (lf 8338730055520019054755) (lf 981886979388424199) (lf 972865486751203360) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 918828890037256236) (lf 14161633475) (lf 14161633475)) (node (lf 69825364353055) (lf 8855401038958056620110) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 1812045835) (lf 3277113) (lf 7969732107153134878732) (lf 1812045835)) (node (lf 11745452195) (lf 131950321729620) (lf 7969930297422576746566) (lf 11745452195)) (node (lf 99739700883462732043010058) (lf 8043708253324154880046) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273498665) (lf 8486511197877514797142) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14027071633) (lf 3391851) (lf 891790797853736974) (lf 14027071633)) (node (lf 11216124826914795094032) (lf 1080990361923141639) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461164236816) (lf 98964100251700) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16980484301) (lf 1144052852273938552) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214813717) (lf 810742499852582956) (lf 87967238717462) (lf 2214813717)) (node (lf 11511308765289616048152) (lf 8855364983772758523934) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348761) (lf 9298167921729048674362) (lf 53332287348761) (lf 53332287348761)) (node (lf 9224480056518695862450) (lf 1022408385213284378) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1597587) (lf 3244303) (lf 1022435876628267088) (lf 1597587)) (node (lf 6641602578041397330052) (lf 981896877879017548) (lf 7969930278730879074340) (lf 6641602578041397330052)) (node (lf 1026932878649892996) (lf 8265105209906579554348) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101272225) (lf 9298239990318203011150) (lf 15101272225) (lf 15101272225))) (node (node (lf 3020038157) (lf 3293509) (lf 76972122685452) (lf 3020038157)) (node (lf 95119232770189) (lf 1080981567239487574) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167947789) (lf 8486466139891008454702) (lf 5167947789) (lf 5167947789)) (node (lf 1080992019110461608) (lf 8412724223781565628506) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 99516071190675) (lf 3408249) (lf 6051252713483388846100) (lf 99516071190675)) (node (lf 12148170915) (lf 138546787581959) (lf 12148170915) (lf 12148170915)) (node (lf 8855378520966094717072) (lf 8412724202890844700724) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718439) (lf 137998105296908) (lf 17114718439) (lf 17114718439))) (node (node (lf 4093812749) (lf 94566926450732) (lf 118753564753942) (lf 4093812749)) (node (lf 94905178124557991190806554) (lf 963857189729648670) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794139) (lf 9298086866831360507980) (lf 1794139) (lf 1794139)) (node (lf 2023543) (lf 1022408385615937568) (lf 2023543) (lf 2023543)))) (node (node (node (lf 581639) (lf 3178785) (lf 6051198665889813790732) (lf 581639)) (node (lf 8486285992611741450374) (lf 963883579015348302) (lf 891809489551409200) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 9298194935630231552044) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678058756990325784612) (lf 119854821228628) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 81605370651179753903570950) (lf 3359063) (lf 78071633985550) (lf 81605370651179753903570950)) (node (lf 8707709974640019669132) (lf 1026940570734198874) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784583) (lf 9371954891426951331886) (lf 52232238784583) (lf 52232238784583)) (node (lf 109412288176133264657432618) (lf 1135026961187274842) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5972893719) (lf 3473791) (lf 7674638249566820237332) (lf 5972893719)) (node (lf 64324987297813) (lf 7600842271570151194654) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972369429) (lf 8855355991966666555450) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507057856721) (lf 124804502044692) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 17044242358287) (lf 1026916381478387758) (lf 846761398649716762) (lf 17044242358287)) (node (lf 68723570810925) (lf 9298185920734395400222) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389353549) (lf 8486484170782192386124) (lf 8389353549) (lf 8389353549)) (node (lf 13872496543863466033208) (lf 1022408385884373028) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1253511) (lf 3440941) (lf 6051225687487578062860) (lf 1253511)) (node (lf 11879653541) (lf 1144027563976278094) (lf 1044938474622795836) (lf 11879653541)) (node (lf 13490512069) (lf 837765193840148526) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 1135033558256894036) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5435957263) (lf 3473761) (lf 747675609777618958) (lf 5435957263)) (node (lf 97318524477583) (lf 1135030260326170720) (lf 97318524477583) (lf 97318524477583)) (node (lf 936862535504150670) (lf 918833285667848244) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7584194661) (lf 9372081019704308629600) (lf 7584194661) (lf 7584194661))) (node (node (lf 3959644179) (lf 963857190736281630) (lf 8560181044298291658772) (lf 3959644179)) (node (lf 9002857885867424759956) (lf 8412553054010376405022) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038939215151126) (lf 1135009369000935482) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 679987) (lf 137999044263958) (lf 679987) (lf 679987))) (node (node (lf 1318945) (lf 1008905281637974068) (lf 792721501656055840) (lf 1318945)) (node (lf 1432179320012783646) (lf 8043591158634331406380) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 53332690034719) (lf 9298239989218691383372) (lf 53332690034719) (lf 53332690034719)) (node (lf 14093884496544902529118) (lf 1022420481317765168) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1022435875286089788) (lf 1138821)) (node (lf 55528894308389) (lf 1026922978548154426) (lf 7969786163542802956324) (lf 55528894308389)) (node (lf 55531042054213) (lf 8855364991469339918380) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510338129) (lf 8486484171881704013902) (lf 6510338129) (lf 6510338129))) (node (node (lf 9597722763) (lf 3440955) (lf 7674638245168773726220) (lf 9597722763)) (node (lf 12550758539) (lf 9060679764) (lf 1044943972181196870) (lf 12550758539)) (node (lf 13758980235) (lf 9371873826633658515502) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642341) (lf 9371954913417183887446) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1543675923) (lf 3408241) (lf 720657306387398676) (lf 1543675923)) (node (lf 11879702697) (lf 1135033558256893957) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573321) (lf 8265105214304626065460) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523751535) (lf 124803965173772) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111373) (lf 927836090164428844) (lf 96763331870742) (lf 1812111373)) (node (lf 12416622745) (lf 981871586225848350) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 9298185936127558189114) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121131093) (lf 1022420479841370138) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 106501) (lf 3490065) (lf 124809066037336) (lf 106501)) (node (lf 8412526040113757855876) (lf 1026932874287022156) (lf 792724800190939174) (lf 8412526040113757855876)) (node (lf 56630687899719) (lf 8486484153190006341676) (lf 56630687899719) (lf 56630687899719)) (node (lf 827491) (lf 981902372551442516) (lf 827491) (lf 827491))) (node (node (lf 112711552835723) (lf 3227975) (lf 666610811652964366) (lf 112711552835723)) (node (lf 130304007577765) (lf 117656670634070) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323589) (lf 9371909855430677545006) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992018976014504) (lf 9298167939321234718810) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 98966046916740) (lf 3187075) (lf 7674566191972782178324) (lf 98966046916740)) (node (lf 1466515) (lf 1144052852877934716) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 9298167918430513791028) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 1022405085873045518) (lf 17114718383) (lf 17114718383))) (node (node (lf 10478020867438598586380) (lf 1144008871808172039) (lf 6936696432321592819738) (lf 10478020867438598586380)) (node (lf 1126003273486450842) (lf 8412697169198452523038) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 137453652033738) (lf 1026932871938080844) (lf 137453652033738) (lf 137453652033738)) (node (lf 8523800679) (lf 1022420480244023328) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 139271) (lf 3195173) (lf 6936642381429482881036) (lf 139271)) (node (lf 3825541159) (lf 1008919575289135182) (lf 846777889176649784) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 1135001672419835948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 134705812644037) (lf 1035951066443415636) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 113810124955787) (lf 3211609) (lf 8559982882616152113166) (lf 113810124955787)) (node (lf 34637904994347) (lf 1135026961791287386) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465414) (lf 1135002771931463726) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941707) (lf 8855464099248444571744) (lf 1941707) (lf 1941707))) (node (node (lf 3825475609) (lf 98964972404743) (lf 8560117993903508357140) (lf 3825475609)) (node (lf 93091568025198314593222676) (lf 8855220868584682405918) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972254741) (lf 8043708259921224646714) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175145169) (lf 1022408384810631188) (lf 16175145169) (lf 16175145169))) (node (node (lf 52228882915343) (lf 95666438078510) (lf 1044919782925123610) (lf 52228882915343)) (node (lf 12685107373) (lf 9372026940224896368670) (lf 12685107373) (lf 12685107373)) (node (lf 8389402709) (lf 8855446073854818779212) (lf 8389402709) (lf 8389402709)) (node (lf 1007675) (lf 936838889090973732) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253509) (lf 3211569) (lf 6493974566855176880140) (lf 1253509)) (node (lf 15637815465) (lf 117656804573268) (lf 972880879913992252) (lf 15637815465)) (node (lf 14027399365) (lf 8855274920576303972398) (lf 14027399365) (lf 14027399365)) (node (lf 135805324288199) (lf 1144046255204073556) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 3288604689) (lf 3391845) (lf 7674674275065304383502) (lf 3288604689)) (node (lf 792729753094504590) (lf 1035953267547095140) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1071970524325265550) (lf 9298077846437966217268) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389501029) (lf 9298240002412830916708) (lf 8389501029) (lf 8389501029))) (node (node (lf 102815008776339) (lf 1026907585385365534) (lf 1044916484390502420) (lf 102815008776339)) (node (lf 16577405095) (lf 9371783745845017919518) (lf 16577405095) (lf 16577405095)) (node (lf 135804250415303) (lf 8855401027962940342330) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007251) (lf 124806381305878) (lf 2007251) (lf 2007251))) (node (node (lf 123705863954585) (lf 1135006070465789957) (lf 828750298675085344) (lf 123705863954585)) (node (lf 1548449) (lf 9371756731943835041836) (lf 1548449) (lf 1548449)) (node (lf 69825498701903) (lf 9372081008709192351820) (lf 69825498701903) (lf 69825498701903)) (node (lf 115457101795695841518534718) (lf 936845486160740400) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138823) (lf 3227913) (lf 114355853721662) (lf 1138823)) (node (lf 88255274414891845003001860) (lf 1135009369605242938) (lf 846766894060372004) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 981879282807242796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332689952801) (lf 9371927887421373104206) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 10403045515) (lf 3309887) (lf 6936804511016068513804) (lf 10403045515)) (node (lf 33538393350157) (lf 139647037456468) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504387) (lf 1026916379263664174) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642281) (lf 1035945570093285462) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161191059) (lf 3539313) (lf 5903651739295679725588) (lf 14161191059)) (node (lf 11879686289) (lf 1144040758115811430) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595473) (lf 9298122882434240004148) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449927759) (lf 1022413881831981068) (lf 7449927759) (lf 7449927759))) (node (node (lf 221197) (lf 981879285692973100) (lf 103360401735702) (lf 221197)) (node (lf 1531963) (lf 1080950779504394270) (lf 1531963) (lf 1531963)) (node (lf 123709622509769) (lf 9372026955618059157562) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566517) (lf 1022424877887946778) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1155205) (lf 3326229) (lf 138004279394398) (lf 1155205)) (node (lf 10847144904496058220550) (lf 1080976068271767559) (lf 846773491130138672) (lf 10847144904496058220550)) (node (lf 98531217821732469624815622) (lf 9371927868729675431980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876195) (lf 1080981565829988436) (lf 1876195) (lf 1876195))) (node (node (lf 7527046280383705464964) (lf 3162443) (lf 666610816484802574) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 1135024762163740679) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963875027697860) (lf 8855419035764380090414) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 893003) (lf 1026940569861783642) (lf 893003) (lf 893003))) (node (node (lf 84023517438318590189256710) (lf 3416479) (lf 6493992585651732906004) (lf 84023517438318590189256710)) (node (lf 31339638579237) (lf 774706002963824670) (lf 31339638579237) (lf 31339638579237)) (node (lf 5704933395) (lf 9371981916323250487348) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488510992464) (lf 1022418280012775438) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 34636831121435) (lf 927837189676056622) (lf 720660609083113498) (lf 34636831121435)) (node (lf 1548349) (lf 9371927861033094037534) (lf 1548349) (lf 1548349)) (node (lf 1126020317460381850) (lf 1135019264605585484) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17114783959) (lf 1022431475360464928) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 204805) (lf 3162407) (lf 666609716973174796) (lf 204805)) (node (lf 7046766629) (lf 1080977169192976462) (lf 7969930289725995352120) (lf 7046766629)) (node (lf 5973286983) (lf 7600869301964008489006) (lf 5973286983) (lf 5973286983)) (node (lf 130307497435301) (lf 1144037459110920276) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7600770206283894702214) (lf 3391835) (lf 720654009865863182) (lf 7600770206283894702214)) (node (lf 34637904994319) (lf 1026943869403299936) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644899552838074382) (lf 837768492375031860) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958091) (lf 8855473106447699329120) (lf 1958091) (lf 1958091))) (node (node (lf 12416393365) (lf 139646903238663) (lf 846758100114833428) (lf 12416393365)) (node (lf 103916265447573) (lf 810734799982854174) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775721043) (lf 9298086856935755857978) (lf 52232775721043) (lf 52232775721043)) (node (lf 974965) (lf 1022424877485293588) (lf 974965) (lf 974965))) (node (node (lf 52231030431767) (lf 837768495663366196) (lf 738678303980027936) (lf 52231030431767)) (node (lf 16980091061) (lf 6641611587432091074604) (lf 16980091061) (lf 16980091061)) (node (lf 1024097) (lf 8486529206778466173004) (lf 1024097) (lf 1024097)) (node (lf 2056379) (lf 1022413883576811558) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1384593) (lf 3375413) (lf 7969714092754625363980) (lf 1384593)) (node (lf 3959791659) (lf 123154228576340) (lf 114355518177342) (lf 3959791659)) (node (lf 15638077641) (lf 918829987132964910) (lf 15638077641) (lf 15638077641)) (node (lf 135805189808295) (lf 8265123247394833252438) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9731956877) (lf 3359079) (lf 846754801579950094) (lf 9731956877)) (node (lf 1071952929991475342) (lf 1080989263955099748) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 62128917192783) (lf 8412643138097551884340) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389500973) (lf 9372081021903331885156) (lf 8389500973) (lf 8389500973))) (node (node (lf 120409073901723) (lf 86870345056286) (lf 972862187813158934) (lf 120409073901723)) (node (lf 135252279705766) (lf 8855355976573503766558) (lf 135252279705766) (lf 135252279705766)) (node (lf 1108004270019068102) (lf 8265123232001670463546) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023635) (lf 124808529051670) (lf 2023635) (lf 2023635))) (node (node (lf 15100813457) (lf 1144013270325116980) (lf 846764697184600096) (lf 15100813457)) (node (lf 1450145) (lf 8855274919476792344620) (lf 1450145) (lf 1450145)) (node (lf 69825364451415) (lf 1026933971449708622) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089201) (lf 124806381682736) (lf 2089201) (lf 2089201)))))) (node (node (node (node (node (lf 286727) (lf 1974497) (lf 103360737296444) (lf 286727)) (node (lf 11476967587) (lf 963872583899070522) (lf 891800693458386976) (lf 11476967587)) (node (lf 14161584323) (lf 918828887621337132) (lf 14161584323) (lf 14161584323)) (node (lf 69825364418639) (lf 1144027563506171982) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 7379454317793767374980) (lf 3178809) (lf 738667308863750156) (lf 7379454317793767374980)) (node (lf 11611234467) (lf 126450682986501) (lf 936856480941473860) (lf 11611234467)) (node (lf 6107553867) (lf 9298077843139431333934) (lf 6107553867) (lf 6107553867)) (node (lf 1908841) (lf 9298140915524447191126) (lf 1908841) (lf 1908841))) (node (node (lf 11879456909) (lf 3309929) (lf 7305793436785970806798) (lf 11879456909)) (node (lf 62125695672361) (lf 1144039658604183652) (lf 62125695672361) (lf 62125695672361)) (node (lf 101553901350691461298487368) (lf 981883680853753908) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16980484325) (lf 9372081023002843512934) (lf 16980484325) (lf 16980484325))) (node (node (lf 981886983952621714) (lf 1144001175697211422) (lf 846764694902669334) (lf 981886983952621714)) (node (lf 66524279119897) (lf 7896134291938117009438) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526426882133) (lf 8486511182484352008250) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 1022405086678351898) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335435) (lf 3244301) (lf 1022435875957178438) (lf 1335435)) (node (lf 125905692598437) (lf 112159112200268) (lf 1044925280483262500) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 1135001672419541036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12986944728738332016672) (lf 9371954909019137376334) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1155085) (lf 3195205) (lf 7969840193544191967244) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 1026938371710943318) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436448837) (lf 1144009971320127534) (lf 5436448837) (lf 5436448837)) (node (lf 132506789388489) (lf 1135024762164019286) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46732801155093) (lf 3539315) (lf 7969687075554907602964) (lf 46732801155093)) (node (lf 3557187603) (lf 1144046255808168048) (lf 3557187603) (lf 3557187603)) (node (lf 132505178579089) (lf 981883682867068980) (lf 132505178579089) (lf 132505178579089)) (node (lf 17114734831) (lf 1022431474018287628) (lf 17114734831) (lf 17114734831))) (node (node (lf 4093911053) (lf 1035922479140667399) (lf 1044942872669356054) (lf 4093911053)) (node (lf 94905178124558541550665754) (lf 8265105202209998159902) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311374549144) (lf 8043708269816829296716) (lf 119311374549144) (lf 119311374549144)) (node (lf 16980549813) (lf 137999044821018) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 122887) (lf 3293463) (lf 639588119208902668) (lf 122887)) (node (lf 11745419427) (lf 1144026464598868044) (lf 846773493277622320) (lf 11745419427)) (node (lf 127007486173379) (lf 9371954890327439704108) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731139018789) (lf 1026940568519524436) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 43433863553039) (lf 3244369) (lf 846754799297937422) (lf 43433863553039)) (node (lf 8707709976289488486564) (lf 1144031962157006934) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062963875027648652) (lf 8855446057362144362542) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811083) (lf 9371981937213971415130) (lf 811083) (lf 811083))) (node (node (lf 1677910037) (lf 3383707) (lf 8560027921910960783380) (lf 1677910037)) (node (lf 33538930286613) (lf 9371720695450234617886) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569923) (lf 9372080995515052818484) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074449) (lf 1022431474152505358) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 34636831121423) (lf 981880385204600878) (lf 8560081968405024210970) (lf 34636831121423)) (node (lf 68723570860077) (lf 9371954882630858309662) (lf 68723570860077) (lf 68723570860077)) (node (lf 6107603021) (lf 963882478497087564) (lf 6107603021) (lf 6107603021)) (node (lf 66527500640313) (lf 124805307940896) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 598057) (lf 3326247) (lf 76969974874124) (lf 598057)) (node (lf 11879653543) (lf 1135020364721520718) (lf 936852081955291196) (lf 11879653543)) (node (lf 5973352521) (lf 9297969756748374245422) (lf 5973352521) (lf 5973352521)) (node (lf 9003074083391570215076) (lf 1144039658134208596) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1140973581) (lf 3318163) (lf 7674584203072756809742) (lf 1140973581)) (node (lf 91277957943850287122169870) (lf 1080987063388209159) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 837768494790950964) (lf 113813078204559) (lf 113813078204559)) (node (lf 1663147) (lf 9372026976508780085344) (lf 1663147) (lf 1663147))) (node (node (lf 1269787) (lf 86870344761374) (lf 7674728321559367811092) (lf 1269787)) (node (lf 134702322458773) (lf 837756397747126302) (lf 134702322458773) (lf 134702322458773)) (node (lf 52232641470535) (lf 1035930175722389562) (lf 52232641470535) (lf 52232641470535)) (node (lf 974931) (lf 124804502634516) (lf 974931) (lf 974931))) (node (node (lf 87971601793166) (lf 963869285364187188) (lf 792721499508572192) (lf 87971601793166)) (node (lf 69823216705583) (lf 9297942734051098345516) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690034775) (lf 1035940072535146572) (lf 53332690034775) (lf 53332690034775)) (node (lf 1139548161054703804) (lf 124805710594086) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 548875) (lf 3293443) (lf 936852083230507068) (lf 548875)) (node (lf 1351717) (lf 981886982408585274) (lf 1044923081460269088) (lf 1351717)) (node (lf 8338874188302428700867) (lf 9298077842039919706156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105784551419033653416149022) (lf 9298122896727891165262) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 5033271307) (lf 3309881) (lf 738667311011233804) (lf 5033271307)) (node (lf 12550791339) (lf 131950455947348) (lf 936857580453101638) (lf 12550791339)) (node (lf 13893214411) (lf 8265069182209072152622) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642343) (lf 8855446079352376918102) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14027202705) (lf 3457387) (lf 7969930266636251168782) (lf 14027202705)) (node (lf 11216124826914660876304) (lf 1080990363466727526) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085573325) (lf 1135006070466052148) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980484269) (lf 138001326563388) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214813709) (lf 837764097616855084) (lf 90166262005782) (lf 2214813709)) (node (lf 1405189058262794264) (lf 9298086841542593069086) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 66526963769429) (lf 9371954898024021098554) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007157) (lf 1022413882771505178) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597603) (lf 3260687) (lf 124808529166416) (lf 1597603)) (node (lf 8412490009117514285188) (lf 1008918475643289676) (lf 936838888755429412) (lf 8412490009117514285188)) (node (lf 1630279) (lf 9298122878036193493036) (lf 1630279) (lf 1630279)) (node (lf 15101206689) (lf 1135020364117508174) (lf 15101206689) (lf 15101206689))) (node (node (lf 5167521805) (lf 3342661) (lf 7305793435686459179020) (lf 5167521805)) (node (lf 103915460059277) (lf 1080981565829988359) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082885) (lf 8855401021365870575662) (lf 114912724082885) (lf 114912724082885)) (node (lf 8855486620552901755048) (lf 8486511200076538052698) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 810731505810817156) (lf 3424633) (lf 6493974571253223391252) (lf 810731505810817156)) (node (lf 12148170899) (lf 138547525812344) (lf 12148170899) (lf 12148170899)) (node (lf 8855446076609906966672) (lf 8486511179185817124916) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16040911055) (lf 1044959917515800588) (lf 16040911055) (lf 16040911055))) (node (node (lf 172045) (lf 1135001673023848492) (lf 1044953867785797654) (lf 172045)) (node (lf 103916399648923) (lf 9298122870339612098590) (lf 103916399648923) (lf 103916399648923)) (node (lf 6376087579) (lf 963882476215369804) (lf 6376087579) (lf 6376087579)) (node (lf 8523817079) (lf 1022413883174158368) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1171591) (lf 3244321) (lf 6124985642184786214924) (lf 1171591)) (node (lf 1384489) (lf 981897977390645326) (lf 7969930285327948841008) (lf 1384489)) (node (lf 8486430125394151096454) (lf 9371981911925203976236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076771388835266596) (lf 1135026961187029076) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 96217938927759) (lf 3424599) (lf 5903651735997144842254) (lf 96217938927759)) (node (lf 8707709976289488437388) (lf 1035947769988956250) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535523106831) (lf 8855473078959908634670) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958125) (lf 1144034160576233562) (lf 1958125) (lf 1958125))) (node (node (lf 2214797333) (lf 3506559) (lf 7969786154746709934100) (lf 2214797333)) (node (lf 93091568025198314593337380) (lf 783713202218582046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 46734814781461) (lf 918836586618650682) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507057856689) (lf 1022401787740766228) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 34636696870935) (lf 1080959577006932014) (lf 8560136011600552755226) (lf 34636696870935)) (node (lf 8389107765) (lf 1035914783767707678) (lf 8389107765) (lf 8389107765)) (node (lf 745549) (lf 981896877006602316) (lf 745549) (lf 745549)) (node (lf 1024123) (lf 846766896543399972) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1384583) (lf 3457325) (lf 6936669403027247153164) (lf 1384583)) (node (lf 12416524453) (lf 1144027563506122759) (lf 7969885255928744820796) (lf 12416524453)) (node (lf 14027399367) (lf 7896044228741662457902) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 1144040757645852756) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731789) (lf 3490145) (lf 6936768483318561112078) (lf 2214731789)) (node (lf 131403519221903) (lf 1135030260460388448) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 7896125296833490157620) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389533805) (lf 1035953266674679908) (lf 8389533805) (lf 8389533805))) (node (node (lf 6107389979) (lf 981871589111578654) (lf 7969930269934786052116) (lf 6107389979)) (node (lf 9002839869819446395028) (lf 8855274911780210950174) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511405016791359471638) (lf 1144016568389894202) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 111830139851395718072385586) (lf 124805307432982) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6509830175) (lf 1026919680013271092) (lf 828750296527601696) (lf 6509830175)) (node (lf 12685090977) (lf 8264952087519248678956) (lf 12685090977) (lf 12685090977)) (node (lf 53332690001999) (lf 9372026965513663807564) (lf 53332690001999) (lf 53332690001999)) (node (lf 14093884496544902529086) (lf 1130506872374657072) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 103360737558588) (lf 1204357)) (node (lf 55528894341157) (lf 1080966174076698682) (lf 792723700679311396) (lf 55528894341157)) (node (lf 55531042086981) (lf 9298086849239174463532) (lf 55531042086981) (lf 55531042086981)) (node (lf 6510338081) (lf 8855419053356566134862) (lf 6510338081) (lf 6510338081))) (node (node (lf 10403029131) (lf 3473723) (lf 7969786150348663422988) (lf 10403029131)) (node (lf 1417261) (lf 138547391594580) (lf 972891875030270032) (lf 1417261)) (node (lf 13893198019) (lf 963865983540953134) (lf 13893198019) (lf 13893198019)) (node (lf 62129454227529) (lf 8486529212276024311894) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1812127763) (lf 3441009) (lf 846758097832820756) (lf 1812127763)) (node (lf 11879702673) (lf 1135033558861054054) (lf 11879702673) (lf 11879702673)) (node (lf 132505178595529) (lf 8486466143189543338036) (lf 132505178595529) (lf 132505178595529)) (node (lf 7584211023) (lf 1022401787203895308) (lf 7584211023) (lf 7584211023))) (node (node (lf 4093861909) (lf 927836090298646572) (lf 101159230963734) (lf 4093861909)) (node (lf 1515689) (lf 1008893184392724510) (lf 1515689) (lf 1515689)) (node (lf 103972048106303450790821912) (lf 9371972912422530613306) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8121131061) (lf 1130506870898262042) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 172037) (lf 3178773) (lf 138003205570648) (lf 172037)) (node (lf 1368103) (lf 1035940073407561804) (lf 891803991993270310) (lf 1368103)) (node (lf 56630687948871) (lf 8855419034664868462636) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 1008923970718318676) (lf 843875) (lf 843875))) (node (node (lf 112711552868493) (lf 3260743) (lf 5903624714399380570126) (lf 112711552868493)) (node (lf 103915728511117) (lf 117656804851798) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724033677) (lf 8265123225404600696878) (lf 114912724033677) (lf 114912724033677)) (node (lf 909421) (lf 9371954915616207143002) (lf 909421) (lf 909421))) (node (node (lf 98966248267908) (lf 3219847) (lf 7969714097152671875092) (lf 98966248267908)) (node (lf 12550824099) (lf 6420241643651337650206) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 9371954894725486215220) (lf 5839167571) (lf 5839167571)) (node (lf 16040714415) (lf 1022407284896333838) (lf 16040714415) (lf 16040714415))) (node (node (lf 1302559) (lf 810743599364210734) (lf 720660606935629850) (lf 1302559)) (node (lf 1126003273486385306) (lf 8855419026968287068190) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 137453652033690) (lf 1035940071327039564) (lf 137453652033690) (lf 137453652033690)) (node (lf 8523800663) (lf 1130506871300915232) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 204807) (lf 3227941) (lf 666609714825691148) (lf 204807)) (node (lf 7046766631) (lf 1026933973664432206) (lf 7674692312553558081592) (lf 7046766631)) (node (lf 1646665) (lf 1144008871808794668) (lf 1646665) (lf 1646665)) (node (lf 134705812644005) (lf 1080987063388209236) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 113811198697611) (lf 3277145) (lf 6493974567954688507918) (lf 113811198697611)) (node (lf 26941189349391) (lf 1144034161046044762) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364581849158054887438) (lf 1144009971320422446) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1941675) (lf 1026943868396666976) (lf 1941675) (lf 1941675))) (node (node (lf 5972959257) (lf 102263507337223) (lf 846758097967349780) (lf 5972959257)) (node (lf 101716973740197) (lf 9297942726354516951070) (lf 101716973740197) (lf 101716973740197)) (node (lf 5704818709) (lf 8265069188806141919290) (lf 5704818709) (lf 5704818709)) (node (lf 132506789224625) (lf 792714904921833492) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 52231030431771) (lf 1135002772535476270) (lf 972862188216320026) (lf 52231030431771)) (node (lf 16980091067) (lf 1134993975838441502) (lf 16980091067) (lf 16980091067)) (node (lf 794709) (lf 1008918474770874444) (lf 794709) (lf 794709)) (node (lf 2072827) (lf 936838890701586468) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384581) (lf 3244337) (lf 6936696424625011425292) (lf 1384581)) (node (lf 15637881001) (lf 119855693643860) (lf 107758448312382) (lf 15637881001)) (node (lf 14564270277) (lf 837765196256067630) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288167) (lf 138546787582036) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 5436088337) (lf 3424613) (lf 828740403070435342) (lf 5436088337)) (node (lf 1071953480082866342) (lf 1035953267681312868) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1712209) (lf 9371864822732938641460) (lf 1712209) (lf 1712209)) (node (lf 7315693645) (lf 9372026978707803340900) (lf 7315693645) (lf 7315693645))) (node (node (lf 120407194820755) (lf 1035914784640122910) (lf 720660604922314774) (lf 120407194820755)) (node (lf 12349489318) (lf 918821191039942686) (lf 12349489318) (lf 12349489318)) (node (lf 1108004270019068102) (lf 963872582892437562) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2007219) (lf 103360737280022) (lf 2007219) (lf 2007219))) (node (node (lf 10805829777) (lf 1135006071070359604) (lf 846764695037116448) (lf 10805829777)) (node (lf 12416589985) (lf 7527109346167288709164) (lf 12416589985) (lf 12416589985)) (node (lf 53332689936415) (lf 963883575726997582) (lf 53332689936415) (lf 53332689936415)) (node (lf 140204511772910) (lf 1022431476434206768) (lf 140204511772910) (lf 140204511772910))))) (node (node (node (node (lf 1204359) (lf 3260681) (lf 118753900298302) (lf 1204359)) (node (lf 99517413499043) (lf 1135009369739460666) (lf 7674692301558441803812) (lf 99517413499043)) (node (lf 97926681115943860034904068) (lf 1008900880974118956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6510288977) (lf 8486511193479468286030) (lf 6510288977) (lf 6510288977))) (node (node (lf 11476787339) (lf 3326271) (lf 828739301411323916) (lf 11476787339)) (node (lf 33538124849165) (lf 981902375437156438) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698504331) (lf 1035923578652622894) (lf 14698504331) (lf 14698504331)) (node (lf 108807751456828358694338600) (lf 9298194958719975735382) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013756563) (lf 3359091) (lf 6493947549655459119124) (lf 12013756563)) (node (lf 16174686381) (lf 1135039056419192944) (lf 16174686381) (lf 16174686381)) (node (lf 123709085556937) (lf 9371909858729212428340) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735119) (lf 846753702403866636) (lf 8523735119) (lf 8523735119))) (node (node (lf 499739) (lf 1008900883457245228) (lf 114354578505750) (lf 499739)) (node (lf 34638710399027) (lf 86869472346142) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709622509721) (lf 1135009369001230394) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852564565) (lf 1022425977399590938) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1220741) (lf 3162391) (lf 5903597691702104670220) (lf 1220741)) (node (lf 10847144907794660253702) (lf 112159112495180) (lf 7231970450385677025328) (lf 10847144907794660253702)) (node (lf 118211393167559) (lf 8412724198492798189612) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892579) (lf 117655797940308) (lf 1892579) (lf 1892579))) (node (node (lf 918828891447050372) (lf 3440975) (lf 693632409685639182) (lf 918828891447050372)) (node (lf 130304812884133) (lf 1135024762902249558) (lf 130304812884133) (lf 130304812884133)) (node (lf 936861435992506508) (lf 981880384332185646) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 892971) (lf 9298185953719744233562) (lf 892971) (lf 892971))) (node (node (lf 10256777027746147745798) (lf 3441021) (lf 6936714443421567451156) (lf 10256777027746147745798)) (node (lf 31339638579221) (lf 7895981169550786134046) (lf 31339638579221) (lf 31339638579221)) (node (lf 6107619411) (lf 9298239976024551850036) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 846754801915494414) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 52229017165851) (lf 95666437783598) (lf 8560009910810986151962) (lf 52229017165851)) (node (lf 33539064504365) (lf 8412724190796216795166) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510305365) (lf 1144026463994544204) (lf 6510305365) (lf 6510305365)) (node (lf 2089207) (lf 1130517866417356832) (lf 2089207) (lf 2089207)))) (node (node (node (lf 204817) (lf 3211559) (lf 8559955859918876213260) (lf 204817)) (node (lf 3825606697) (lf 1080977167783411719) (lf 936849883871707192) (lf 3825606697)) (node (lf 7047028807) (lf 810743596075876398) (lf 7047028807) (lf 7047028807)) (node (lf 134705543946405) (lf 1035953265466703956) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 7600842263877932630150) (lf 3440987) (lf 7674566188674247294990) (lf 7600842263877932630150)) (node (lf 34637770743823) (lf 1035951066443415557) (lf 34637770743823) (lf 34637770743823)) (node (lf 114912858300615) (lf 7896044232040197341236) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958059) (lf 1035951067651424352) (lf 1958059) (lf 1958059))) (node (node (lf 14563877013) (lf 774706006252159006) (lf 8560136008302017871892) (lf 14563877013)) (node (lf 101716973625493) (lf 8264952079822667284510) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106587207) (lf 9371873833230728282170) (lf 48934106587207) (lf 48934106587207)) (node (lf 958563) (lf 1022425976996937748) (lf 958563) (lf 958563))) (node (node (lf 52231030431759) (lf 918833288956182580) (lf 7969732118148251156512) (lf 52231030431759)) (node (lf 16980091053) (lf 783720898799976492) (lf 16980091053) (lf 16980091053)) (node (lf 8389304397) (lf 8855464088253328293964) (lf 8389304397) (lf 8389304397)) (node (lf 2072701) (lf 846767996055027750) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1646737) (lf 3391797) (lf 720652912501719052) (lf 1646737)) (node (lf 3959808043) (lf 123151745449991) (lf 118753564753982) (lf 3959808043)) (node (lf 15638143177) (lf 7896125293534955274286) (lf 15638143177) (lf 15638143177)) (node (lf 9076870068535266394310) (lf 8412697199984778100822) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715087) (lf 3408231) (lf 882783596854099982) (lf 10805715087)) (node (lf 1450033) (lf 125353252028516) (lf 1450033) (lf 1450033)) (node (lf 62127843434513) (lf 8855364995867386429492) (lf 62127843434513) (lf 62127843434513)) (node (lf 7315497005) (lf 9298240003512342544486) (lf 7315497005) (lf 7315497005))) (node (node (lf 120409073868947) (lf 1134993975837704197) (lf 84668703784982) (lf 120409073868947)) (node (lf 16510288038) (lf 918821193455861790) (lf 16510288038) (lf 16510288038)) (node (lf 135254427492550) (lf 981886981401952314) (lf 135254427492550) (lf 135254427492550)) (node (lf 2023603) (lf 124809065988118) (lf 2023603) (lf 2023603))) (node (node (lf 1008894837821472912) (lf 918836587491065914) (lf 8560136014899087638560) (lf 1008894837821472912)) (node (lf 103366442483872) (lf 837764096744439852) (lf 103366442483872) (lf 103366442483872)) (node (lf 52232909938719) (lf 1035941170838667342) (lf 52232909938719) (lf 52232909938719)) (node (lf 2089185) (lf 138000521216048) (lf 2089185) (lf 2089185)))))))
set_option maxRecDepth 524288 in
private def p34138 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224483b8195236922460c681a120dd205e40b8890a10f25449bd48f9a28247740d09086910723e448d8882a7fb00f40208313050a0b229fdc8f7126221b2997c2171fa124061288fe887770bac1dd4127824e4cba45fc901126222fa9fcc91b11f120a60238935105203329fbc71b0cd92076494881d00d14fd6469883f926a20fa9e9c16127a5248649e89210edd4fce2b28a4c907324dc41c53f187862fea9f7cbf527db0f0c60153eb8b864faa6e5ce450bbe372a9f5c5cd0b9236ca9f4c11502794f9e9f385e70bd217ac70853e7a7ce389c2fd8e94a7cf17f43008e0aa7cb384c3038e7ca7c73a242f78e1ca7c317c42fa8e08a7bf4f7c2e0c5c11bb2171c72d45c18b7e17046de53df9d6a37442e98e4ea7bb222c43b53db80a20e029ecc7a1124724c4491876e90ff24f443f53d7926a20a29e2d3d7278a3a1a9ebc5fd0c0e386a412c93710494f560b193d38216021a9e8c05106f94f3e1e383c313194f3608680868b37166c40fc069103e235a9e5c04f05f9215e494885696132c1c5848086a793040c04353c7846e0df20c4c165010d061e0c48025030d4f163008e0ea7870c4c9e0c72b05f14efe0a581590ad94ede1d493b70b654ef62a0840b08994eee12c8218a7731f6c39984990fee1df42da53b79132228c47248cf9262233a953c7150bfa1edc95353b5821e021a9d9c8a311314ec618882f69207246c4814945928a22443f7c7d10fde1da41d253afa5ca24e29d6c73f05fe0bda9a0c63726814eae3da871b0fd94ea608080dca74f1b843c385baa74b0a3c9ae53a3886e19b29d0c28f257f1f741eb92be8db70cc436d539f8a2213ba9cec48f09794dbe23c8086a5471f749b583b925460cdc19c936ea737207c034536b8fba1b9c14982952541222e494888a911f239c447490f8e2a1fb2366c90f0d9916f63ee878b066e0ce49b585bca733151c018493b8fba16dc3c583ba9027204c49d539789f61d0a9cac3312691205e40b89390fc14e4e14786e8a723036427848db928e236a3f9c7d10fe54e3e3ee829503020ee29c6c07f010607fa9c5c44b253d4e2638f87f291df175c6864815902a23ba95ac7dd25694e1e14a817926b94ab61c182ff07fd16963ee92ac8b43168404185a4a70b1f741dd53838fba1ab29c0c7dd02fa4aa22bfc7c5070115e62bf877d0af14dfe39486e8a6fb126c24b8030a6f71f443da871b0fdd19c631b8670a6f318fc397844b0f821a129aac48f26a94dde3cd8d0ca6eb09ac1328662a6e718fc321824ca54f4a9c3f6490b902e242c36648e3902a238a9b8c93d11b94dbe24f936aa6db02940bf936b893a00c29b4c2892589124624a8491006114be29788dca6cf00b40c2440d814a10340908030a6cb34cc4028d42a6c71a243375361a686252a9afc6410c8600c29aec7dd06620eea9adc7b70c0e1fb29acc93b127a24529abd2a512254d56388930ea6a71c549a8c7d10fdd4d3e31e87a50e0e198a9a6c0d926970a3c17c53498f8a0dea9a3d33512894d163c58580a68724c4480490d921a1b329a0c4370ce12346481891b11a14cc63fa933105c51b6e36f86db07654cfe18f82c6a67b1afc365874305ae136299dc5370ad54ce62a087c50b011fb63e887eca66f13dc39e5335928e24e2439c91b10e54cce3e8827f07ce0ba43fa933190e6246c4a6532f871e01a4446881f9222207a996c33506f54cae202844e86e70104132820504610da61b4877706e502e601e82b701714ca62a085b6a64f047408d878ca64b0cac1d9532386520dea097c03f06520cd4097529f8f864a7a990c03f02ba021a98fc63f0cf61ba298ec7a906d94c6e102822ea6330db41b487a904e21ac298bc0530812123c226531580a20a14143824ca627099c13282c6a62311b423784bca61f1f7414486e8a61b1cbc24786e8a61700f416084b901794c2608c812ea60f097c1c45305823205740975303850a1c44980c4930dd14bfe0298473010d4bf601e92fb82320d7c09752f9a5ee02ec38882c6a5ef00f405c4855926e215297ac3f707de48f2000c00f000a00040348439103222c649a88b0a5e7147c04352f188fa021a977c17d25c14ae63ed92b8a5db1f441f492d325861fd2975c5370b0a15aa974c73709e94b9e0bb817b00614aae2a087db255616f424e844ea5cb251c448424186660e5c1208378a5c707cc0f4452f90262522294c52900fe14ba970c7dd05120f541db52bd8dfe4af296fc70f07be0b2a959c6350f421be495952dd86560dc2330c63d0cc14b6e421892910594b663e2878ca5af1f6c24985baa5ab1f5c38684930fce1dd42dd52d38fa20fa40b483c504fa0ea2968c3cb042e4b3e094913ea59b0cc43c648eba54a23aa965c42100614aee3ed92baa5931f6c95552c78f3a1bf41e687e0a58b1f7495fc33107654ac63e892c491271f4495f881712724ac4449881312924b163f887f30eba1adc3f052b1874e1d8c95852c392924b0649e8892a57f1f444488945074e1da43f852bd81620a9a95dc541257312642da52b7864a0e9295ac331051e0eca959c2170c9d4ac61d486bf0fc14abe23c86b2a55b0cc41da52ab89324aa62a085bca54f1b344a4890d927a2432952c94712894a8e2dd878b07714a862dd85470a9200c294fc63f0e62092c342529d88121152356c7bf0fed1aae35580850d59) (ReplayFast.packedGroup 6 0x2040ff5493a9260f3c1e58c50a92734fc1e88bf0a923111c018548f80f614caa46c169074d522e195836ca91346b40e09112a8bf14dca2f548784561c2c33354858e1210a2a41c3250755520613e83a8a8ff1cdc374547d85120ecaa3dc28928e551e604c92f6a8ef124c2da5475889613aaa39c3d3264951c62038424a8df4b0c3f8546d8d0e10bc33f546ba68e1f82104c209045951a6202844ca8cf1f849d783a6a8cb11fc33f54639136106aa30c419115e01a2a2fc5870ad55176498945b8f925166478892aa8af1c242118660a8ab24844a4545387060daaa16c7072859514604e80daa89f1e4c34587caa89b09dc359544b82ba04caa24c28f0765511e04e80e290f7206c43d830ca88b1a2c9dbc6f7276d510e115836aa883098c12a8926905720344155439827e20fc408542d8f4a1982a0bc09d01b95026287848f09d5500618b8315010d4fde1368234a7d309d4357431d863a0c6c04353d38f2a163c3e453bb8a8216d29dbc4170c914e8e2c587c8875b09fc1d6533d919e15aa999c6dd09d94cc62028450a5f71a2c3e452f98b0e1f22955c7d5276d4a9e3e892a6a5431c8c99e526d8fa24cc24a3c04f287124f619a9416926f1f6c9504935807a4be2498c7b9274524be39093329253014c95549278c6e50b2492c7c50af50eee3ee83ba9123068c448491f8faa49b248dc04927d1246631b93f692231c14a0449098e0a5002483c27327a5241601c93ba826f00f409b48fd82ba4bea1d4c7d50751192631a86488cdb18dc336421b8072086a10ec0390439086601c8218883700ec20d44198076106220ec03b083902ce01a80b2827f012409f413d809204f20a1c0490285050602481408277012409d412b806e04aa065c0470195033602380cc8477012c11d423d809608f211cc04b0471107e01d841e847f012c11f443b809a10ea21ec04d087910e602684388fe31f443f8466f8c6e19ba435c93d10d5212e49e884a91eb24f447a4821928e2082478c94711f923364a388cc9157244445548639222218a42cc91110b122de488890490f3244443c482f922220ba45ac911116d22a649488a890c324a443048439252210a451c92911692216451888490e3228c43840fb91e203ea366c91b0d9923de48d891891d324c4497488192622202465c9311195239e49888f69143228447448af914222ba46cc8a11211232645088d8917b228446448bb914222ea453c8e7120d2276473889c90f7239c43d486591ce219242dc8e710b5203649b880c913724dc453448d926a1232405c9351015217649a889a906b24d442e476f924e1dba411c9250edd208648f876e891b22f424640fb906a03ea034c82300d1206e41080689033206c0344811903201a2009c8110025203e4078012901b2034009543f92a21fd29b1c7130c6e4d8a365c60507d205c41d3876d0fa20ea436587690d8a1fd4a1ec94911bb24f446e85b2a7131f449c443a58faa0e921d6c7d507590e9e3ea83a687571f541d547f58fa21fd22d9c7d30b65192e31a864a8c9b18d4326464f8c6a193aa17c053285d50c60299430a753013c9d454198a22506299ac70326694ef602993bca7870a149e140b9820e02e29bac63d26e94cae029932aa69b1cdc9a6535b8e3e4d6a954c7db25514ca63ed9328a64b1f74992531b84ca4c6a982c03f26094c2601f9308a617042498552fd82ba4bf2126c05104991146029845088ab014c22a444f80a6113a226c0530899114e0298452a53b014c94e47f78fb21fda356c7d90d5908be020822e8b731f6c2dc45b78fb616da2dac7db0b6916ee3ed85ba817f00f405f40bb807a02ea106c6430419103e320840e826b00fc09a4131807e04c206fc04f01bd038e02780e28d0b18fc34240e1809e038206dc04f01b5037602780dc817b00f405e40c1807a0302099c03f026550ee01f81368cc718f433146838c7e1a0a340c63f0d0119fe31f867e845b01041164235808208d2118c041046108ce0208232884f010c213442580861092215c043085510a60218428885b010c21643b38fba0eca1dac7dd07690ede3ee83b687731f741dc52c78f9e4b1a332c63d0cc9199e31e86668fcf1f5c3f344e1809e1382a11c7cf28454ff638293fca74f1f6c9d3537380a24dca405c80b002550e606d809f286f0284374440b88a21904205878ca86b1b8c14a82930f1a50ce2a18545006150b638d866e89c3040c270942ca863137ca17c409089d50b605080dca85750ac303860d175d50ae5c7860b1c1d50a637c82170541509e198857ea84b50942fc85eb1775509675a86051789508e3e987d11da150860298578a83f1ed43db8e9ea83b50742fa85f11c1d507671286071d25506e390871b19a1421e8438dbd0b963742a0cc729091e13c2a0bd3db005609341c05415834a06a482e5413a0f206bc899516ba2e242f4267916aa823441493e84cf24f1421e2f085cf1c9d226644c88a3210d205e3e78816a81f178c54d540da54a23caa05c27f280f0f9ca035409863e0b3aa03c721128b1f3c4a2540593fe177c50154038f321bd43f0c7cf0fc1500618f828905914ffe26f931e90df246c4375335807a010c29184c6a56f1ca428c84f2a4db09fc95b48f9807e00f402088f8928b1f8499a8944a4cb499493648c192362302932c64724c947762fe87eca283)) (q (ReplayFast.packedGroup 6 0x1b498456078326581a427c81d109d584e1b982f6ac23181c5c5560f82f605dc9af4e0b8c1a382ab06c26f04614f963f493e727c9582e7d88fab06923d42b04d029206a15947c056079f5206940d48f691e5e581608c809726bd580e38a87af26a1529e3d494a6903f207c2ca56019036223c98355ff88ba10042aa843d0b2e22d446b55fd87a61692afdc4710b4d57e62028428abef22ac46b55f5893213c2427c84f03e157ce102822cabe3041c97b55ef86621f0c1bd55ed866e0a4c1d955eb8cce09c433055e98e220b32af3c181294957960af9308ab431e4cad05223a152488c14d9246abc71d641ff55e1a1c646340ec9204abbf03fca2855dd809e07aa2dec17d0b7a4daa9ccc6e705264e642da55db892616e29b5c17d26d64e122dec78b0b791c9e3939382ab37566c49555d98f8252caaebc6f50d163272aead46b0fd924c631b8930aba7076486d55d18cda1f2421785830aed573ead5873cab9b10bc27b84eaa8bb1c5c31b868f28b9572e39986acab9323c449c55c7928223dc39e45bd8b76127c2de55c58f8215da8eec7b723b94e069c0817d0dce4e12ae1c6950f9157063d287e6ab7f05f41da530d8c7e4c32adec3bd25894b363ee92ccab770a241ea92c4ab731ea411595b787b60daaadad59f0c9556ce1949348ab630cbc9938370ab5f4d4436283a48a9b2204474892306a215343e655ad8f9656ae4748916ab3b1b344115595a9fe4d4219fc33f1041514e21b935b0c0e253446084d4a73b1c5437885010e794e3e13e83a4a6d30bfc39f52cb8f861e32951c7150f5e1a54aca935097bf143c9ce49c19382500c1de83d10792178c5ef4c9d929a252c9fc88e90c961f2c107945297bf2f7c9b48c6c93831bbc4e085e318da0f243f0879119451dfe3bf836a97c756744a649c18dde27041de87e10bc61e741e98c5e93831bbc2f185d10bca2f8c3f0878f0f3a317c1958c9d138226fc64c8c7d254605fc9c787092b5208ac11192cb2b5556a619595a8ab57124c9c784c5097a042497b4be38ba2178c1e883cf18be56ac9b48be2ab570cac3d489c1137e2f7c64c822b254605fcad4d2dd06d6057409855a784561c2c16355a591ea2452a8fd51f1295568e34a864b2b3e1f2aad0c6950c91567e47a892ca9a34fe4a68491d90e22472acec8f70e7d566e95287ecab331e741e187e0ab2f4d5c3f654a78e16529aa59c7dd296556569ab873cab2714a4299810309e9564601580252a09563e9939578ab1b0b8411c558b86920862a74c451089a4c5ca7455898f860cccac3c24906f1561604a80fd25ee02eca9780db2abb123c39b955c906722ec41955838e620bdaac0c5552aff0454095557d8d9e1b7426044c7898e1b5425f557b866e0a4c1dc557982b604c2abbc66b047555d6335823caae720fc41a813b047206dc16880da8ceb00d407988108aeb19d42ba84508e8f11f4299874d0e8e1ba2ab8c215083955be3d48666aadb22ec42453338aaa100420c44f3a66613caab5c04d009246a2ab4c72d0fed559e03d85a8aacb0dfc29955638276004411c556188e6114aaafc6cf0dba130aaaec711296d556e0b185a89053024441453458f8a4d142bf55598f861cc41258680aaaf1b5437382c6aaab1c3c258c7a70fcd0dfe25884b90dd10dde1bf877f06ed554e0a981150aca04faaa8ca490c0229daaa7c4e501bd0ebe08f8097075e062aaa6c72f0f861a02aa5c3290f190d9e138802b264e0d9caa4c6570461551e2ba85a6aa8b18a42d55543823204c2aa0c659085154fe22786a10a6154f604b80baaa77028c0c25539907e04faa9bc405084954d619a8030aa671d5429855318caa10a2a97c09501fa03723f7d2a525ca1fba3b5c7650ed654b69a8952ba5860e92a94c4990b75549e1368230aa4b09bc117536f80864dbaa91c6590859548604a92f6aa3f23a43e5551d8a7e14dc727551ba4ea49cc30e91faaa331f34a8bc821125554563b483a4aa27045c09d450b81220332283c50700c6142aa88c7c30d09543e2339032aa1b080411e4fe5a04e3f943359038aa1714fc29b8e50aa131bf43cd87e0aa0f541c6a287a31cf1541e3ca87971a215416a19857aaa071ed49bd9361123154063c5857aa66311b499854ff91d2252aa7ec201043153ee159822ea9f33da41a58fdaa9ef010c01e84c0a9eb1f7419892d8a9e7057ca1d54f182c6168c03f81fea9df041406054ed81fe0382a75c72f04921a12a74c72f0dd1539e07e80c0a9cb1c843fa54e382520d42a70c33106f5537e1eb85a4a9bb34c476a82171881536e3d787f0a9b3162c2c28e70a9af092c1c054d584f60b9aa69c07b026149b6390926ca9a3083c32554cf8e5e1f04225867ea99b085c3d0864aa9970fac3f854c587d65312a64c7690fe9531e1e1891ea98b1c843f9547d87aa51f2a61c38306f553063d88922a97f0ccc12654bd850a0b2aa5dc28505f152e63d4878ca96f0a1437454b587f60deaa59c32b286a4c92a58c645083552be1d7878ca8871ea4a2154ad8f821e32a3ac72f28e952ae04a8030a9531cd43fb4ccf8e42333a2b6c5870ad9529e1158662a94b0a541db54a38d0e1a02a50c3f52395527e147947285cf032439182e6a34306e40de91a0a93b208449c549b810a02042d554998dce0b2aa4bd4971a7e0f046cd5497879e0f24672549580fa) (q (ReplayFast.packedGroup 6 0x464c033806502260cec19793190cd219e492084010cbe4914b72855b087a22cc41c855702555b962d381632db306948f252cb8056093419a92caabef4c5433b83350f19197e200806700ca197cac085550c8a20ec455841c8cbf159403380652b02155441b883b107a22c445588c90cbe1652ad8c1e12b0955c601292f68cab57dc2ca435786ae4844128825d2466492432a867908e65134ab888072ca155c61ab921104a248cc1ba80250056005c00f802d04ba492432a86792a0a0e5232ac35724220944919837504ba4924012801f002e00ac32a96e12866160232ad2410caa491232fc067049e100421c843d083219a427c86b108fa490a32ac113232601942b2813f1082226c41c835724220944919837504ba492419a95b10caa48fc200865f00ce0194ac085552ae119560168fed1fde11e42148655264e5b643c655b186ae4844128923306ea0974924919300ca00b47f68fef067656c43d483632296560491f93ff88f210a21abd19300ca044c01683570f860dd43e2923304ae4924b709245072a49042b2813f108220e444d93ff06760d7c8a595812ce3550491f53ff80ce093c01582310c8a196491f8401083a155432fd61b22950e56239845086af0cd48c9806500c2093c089801f002e00ac7f68fef247a5b941ab878d0462197c91f83950ab604fc41f884d27fe0594923858103ba11c4b2880870c2207f40f891e4a7ff2124464855b00ce019492285510b2a188432dc3fb23c90e567f78fed066a0e54b72878d0056093c1ab82310cbe48fc322924904ae48cc8c9806700ca044cb7492452ce24904b6e802b049e08c432f923f0c8a196c1168067005a3fbc420889b0aa2107c25384ad2486424c23782ad08a24ffc22656718802159409f8841113610742aa967122955ba60b285a708f611c4921924108025ba4420889b094e106ab74c13f2dcf15a492356e5823a5b66090914b2dab06648e14395866a464c0338065049e044c012802b1fda3fbc1b3914b072a08c4b6a86450cae19643c6923f0a8a04848e181cf0276210444d96e1248a15540c68195083e4794b6c9092adc30594b7143959fda3fbc1b3914b005a0cec1ab83950a8a550491f96e1248a5b8e23f85a6adc3464c03281132dbf560441b883f2dbb04fcb6dc563248d5b567f68fef06ce452c19a824f005608c432b878d0242470c97a96d4a79b007c00b847527995b6625096d7820a02eab6ac18d23c95b4e08292f6ada3037487756cf894212a405d9092ad9b0ca4a5c56cb880a11b421256c98f8e5b12b63c7bd11995b161fd9238ad87116c21c56c184ee021ab5fc14b04c604ec1c796bd911e211ab5dc08b01ce0332b5ccfed1fde06dc0e0958521dd5ade04a80fd01755ad620096b38ad210e2b58c27125fd26262da80a50305261e4c48987010d59fe08c967ead5f005c00f8086ad5b005400e808686c34c9c098435786c20d5c3c656ab80f65aa603f85aaad4f11ec086852aad4b1cbc34056a386ba4c1204cc09901361ba2aa0c4792a815a8617080caabe70994af9569f899e0332b4ec2db01955a6e03e8085017a00a4212450b839a142ab4cc4010cd610eab4bc08b095202cab4ac0fd25ed5a4e01e8105010d555622c84010872106444d88b2919b1ccc3fb456f8f6614dc3ca87cd125623342b753df8f221f821f0c3e12aa9372eb4993df1b9617542ec8db0ad274fac9ef5087a10e178c2e885e51b610bbe27384e90dd10bae17582ef0dd14cce22b807f114a4ccc25080baad23159409e568f853602cab46c02f088e0932b45c081010619e4359568988e619e4a1756879036223c1c4568590ca08f2b41c25b07115a0601480deacff057c098567d84a2080410e4003916a4e6c0018438909f03d4427567b8a6214ac38184c4acf3027c17580dea5e3043c978567785da093401380dea96311f429686af094252c2b3ac03b08c64e6ab39c091019559c61b1961a91232244824819120a959be3d387a5046159b62b28f8491eb23d447f566b81d23d1ab34c73b1f79397e3478e5eac8b051c08a813a9f9b1dec3c483809bd718fc7e69645082e37acb33c6891bcd3f3634a868b1bca105c73449019f9a24047ed421980220862b32c157029e3d8ab31c0fd012a036ab30c041007a0b321c6d39b0f8e0e32a93c63d0c86549ab2fc13106d9597623b8428acb71c3c3b9965987be1f9a1c6c88d0719595e040822528754056808862520293f3612e82571f99595607780f71e4d594e00e806b017540061af960c9fd3025406f4fdd9fba40041298fe89fbb098412b8fdcaca30594b27c4710b5559367af85651e99592e7a881991f0d59260c98fa4a5471bb4951564782b650eab22c63d0c7e39c4731ce630d1239aab21cdbb1b6e1a2c6da53f5827a4fd42ca5641823204d2b1fd30900da5812b06c63d0c865832b1ed63d1da61a5476e563d8d161a3c76a563ba5ca21f2b1cc025017558de272844eac6b191c7dc5633829204f2b18c8ab108958be02680491ef558b60128132ac5718f431f8e3b0d1638e2b14c77b0f0e15eab13c0d109e1587eb12961f1f85589631186212059588e31e8641085158861358378a7a31dec3c493d0ac3f187c7de5605807e5812b0ec77b0f120deab0dc15d2875586623a8109096e14cab0bc94925820e9ab0acfcb03260694b038fa91ed2) (ReplayFast.packedGroup 6 0x491c0db84cd2d2255b4b61414f8002056c8c9812d003e005c0a8810d248a021c0a6847d08de492492085650256221cb23833b2d920e441c992388257464c0899538818b22ec0344001a3260124095924900024914235814f229600dc096811306ae49042b280c5247e0b3c0729438818b0004922812b249211ac8a580c52422191cafb42cfa29600941b39243059e138e25b80ba86cf04ac9248001248a053c8a5846b025a154c1b344dfad9216621abd19302564924000924508d6053c8a5812d06ae11bc2369243247e1554b6d8367809200dc7f68fef248e18642ca881f11a603cc076883f06cd0d5e8c98357000249140a781132db90d5e024812b24920004922846b029e452c01b812d003e005c4228849273623240728087248e158c0d291e502c248e43e385530b2d00068a596d9248e0d5c9209193009204ac9248151248611a40b1814f229600dc0968fed1fde15a4266800108ee48fc2008439116222ec4088675109203b41b3d093123643bc0db9584800313342b48049025a007c00b9693010e424c07280ff0cea000487793d703b65a7a1abd193009204ac9248151248611a40b1814f025a007c00b84712d26021c84980e501fe19d487793d70116491c0ed84d10199054623d8656829f452c0a89239029e196a0a9c74d0d6904ae8a5812b2db20b3c00f81530aa649120a9c47f2dd104ae8a596d92296054c8c9836702560b3e0d79092858b0b1436b82ce8257051c908812d0226009400f9693020a4bdc0b18161126a0a5c9229239069204ac41b883b107e2164a7e9233262a19e4aa9924082a7464c23f924502a611e491f84732482100423e924308ae01fc08980250aca0d5c458883f2d86107eb4884c9099e4c621b3d193229604b40128017005a051c1b3924108e6197c91f841f08c6118492292430cae479445592ff2962211c43284df21de139422780df0cd219e4168823f2465137e0a38463248a005c0168461248611cc32b91e511564bfca588845105e15d4031802500563fb47f781a121264c2c91e84c909be138c28586e923860ab4090811f045a52e4117523d802e4bfc239802b005a1134227859f0ce654fc295822f055a0dfa455c461248604240d090928caf058c08696ae883f0d9c920865f247e11cc8a58147009200dc096801f0056107c32b807b01ca204440e883f104e48f445591e52d26043407f9093248643bcb4b8297045a08bc197931c8caf051c0248037025a005c015802d25fe059491c94b1108e2114447939b0cae08c419d8388a963058c8f288ab8226491c0e2813a8caf058c8f2847301ee03a492190ef09ca11342cf953e883f0d9c920865f247e11cc8a5802b248a52c43228657045a22ac32986450aaa11cc0a38049006e04b40898025005a3fb47f79549083e229444d883f1032553c15680bb29d2156c09f554fa1260b2c07980e7050a490caa790eeaa93009425080bb095a424a455c555028e012401b812d0226007c072881100d220fc457841f2a9222ac8f2554980f65a4c08690930952490a455c1a121265ae409d4657a962195c322914b06ce490432f923f0aaa051c0248037025a009400b833b065e08acac0836d107622ac9cd841f01ca128497f80bd02c2424c07791e4a963197c91f914b028e044c015823106765b7a062c565028e012401b812d0226009401584010aaa52c4ac0833b0462191420e88a5113622c441f80c5103152c62b28049025a044c0128837107622c441f939b018b10e4b4880e50992031498cc1b72da10d9e1b384590cbe48fa1b3d14b028e00dc1b392450cbe48fcb739318a667155c20e5319880211fc024812d0226007c00b813f107221044228669113622d49cd843901ca1324043816323ca03dc9218755296148f623f8049025a044c0b296af2dc203942ad9438907304fc33bd56d0879197e0169540872b1f0c3584367805600b4b389553108220e40a395f72b02191419d823086af051c024812d004a11f423c9243247e19d49999092825b464c1ab923904c649240968473248211fc922856508f248fc200847d2486019c0328113027e211445a8439099a491a096c3572472098c924825b24220954919919300ce0194030824f022600ac0168fed1fde0e5408c811d06ce470c3b8867725960b443e286b108a248f432286530cb249040e7923f080204ec4208845113620bc20d9673094243bc17896b721260b2c254822d248604b408196ae872b0d5c91c82632492096c908824f005600b47f68fef2296550491f931904625524322865f066a0e54b18878d0f8a5b92b18c3570efa4cb21cac357247200ac13192492326019c012801f002e00b492295f724820e54affd433124957de2aa84012aa658c420e465f805a0d5c91c825b2422098c9249541247e452c12a9233232601943348679248257dc922865f0aca0e14aff55f7805a0d5c91c825b2422098c9249541247e0954919867924821004015824f263219dc334954922963fb47f795f70b4e058c8f296ed0f1a0484b7556ed823e5bae0c691c2abef0d5c91c82632492096c908802b049e08c43299549045a0954919919300ce01940898025003e005c7f68fef0ab650cc21e95f70f1a22ec165811f1092470c09e81b923ca5ba60b19692a63300b41ab923904b6484413192492a8248fc8a582552466)))) (q (q (ReplayFast.packedGroup 6 0x3ad42da877d0a823a4c8b5860b0c123bb44668e24a2d7142c26f919322d6178c1b38eb5119216d43ba878b15de17846ec8547097e058491985411d2645cc2c38ee8a467178c0948d3507ea0db225cc7db0972025c9d380988aeb15d425e44bfa71a52540ff9693021a12fa8e1c221041912fe25f9485098546be25f84c30e1257e28c9c3670bc6178475a84931bb145ae0b196a903fd142e2eb850aa247190431e8083085123ae48788eb0c4d43be07f94168a1717742854fef8efa0dea7f6c393264523260ad81312a8604742dd48ab805200b42a381830b75142e1b38e4f0bb636f4249850b0b69223e3bb837a90b30cc41fa94489077041441bc09725ed141e2838e408a170d9c72785db1b7a124c26f877d0a823904a78850b1cf64ee47028ba10be616e4a548e77288e32942c580c92225142e2a385490bb636f42498a99152e142c2dc818100620fd4af6450b89be2e842a08e410be61f6c3c3877d0eea563c6b6816907d2142c89181b12941142e2a48183012e42b40d7916489bf07e426f83678b8a0d9a26fc1f90a16137c352ce450cbf178c75a44df83f2137c32f84ec8ceb1ee42c3945c8cbf124c2da877d0f1652d232dc78b26d5195e37795988b2f1e44aea44ed8bca178c6d944df8fb607e472d85e11bb2124c2da87870efa1dd4ac785470a924eec5778aed03e607dc2dc81e102f600c426f84ed0482021a276c77503f23a4c2f08dd909da11f4290846f28ae3b947748ed90d2a161c8d7929b0ad24a4a276c77d03f23a4c2f08dd903ee165c98884bd09da108c7128ed90f3e3ba42c387b30b46507477695690ffa3b84a2e8ee48b47444c94b84cf2521165e2f08dd90d9e1c443fb84f125ee3bb471284c7283a11b48b581af0aa642ca285c1f903e607dc2ed85dd0bae393c6de87db09264eec72085b50eea1df43c3958f0b7205ec28584df8b46137c23d84770aeb1c4497b84c68a1707843be85d70bb617746de81f90a16381446694191011142e2eb85dd0bde39dc2c5917303620fd493a45078b1639da26fc5a308f611dc25e43678ba2172c72d436388c2100426696b2859f4e6c11fc8d70b31053e27993312d964c5c39784f0825b1c0433140018002464a001d6bd027500060018001010a156c040812d0b4e4912096d6db0007137c8f28003029e48e2001c003248a0534089813f108e223c0019245029a0004040812d07120e3c19d87c7249209c490883492876452a001c4df23ca000c315949b0001053e97a800104d248cc1379211040209dc9248003010a04b4016814f108e219411e95752b1a19a4920963721dd053e089813f0286051c0e7914b0232470a001d2430006051c8a5814b2472137c8f2814f0232470c0898143039e4bd20a7c00104ee4924137921104d248cc042802d108e216c0a7923f0c8e59f419d9646829f591c212842906c604ae384866280070124000807d025a044c012802d0aea452c08c811b023a470c0a7823f000604ac09e8845107e4e6c33a803921264bdcb2b92108257000403e8025036e0734b684003847e00b42ba914b023604740a7811923860124000807d025a044c0128fed1fde1324095923f059e04f4422883f105e4e6c00186750a1600e4920909325ee02ec877921109d2139c25d82ad0dd10b3e08c82cf238504ae11f8049025a044c0958506847f15d48a581192386000403e8113004a3fb47f780f301da424c877958525ee5adc0db92470e2204f442488a1047e48cc989828506ce037a11fc1131fde03b487780f321263fb42ba914b2b0a06dc09e88491142211c43292470232470c11f83678992195a11fc00100fa009497b8085025a00b47f482d1050a08fc49a866904e2113c1b3457589be47942cb857501e603b484990ef2a5e0784b6a45758b2e01242ba8845006e04b4095939b247e0004042802d08d2116c9249241089e1a949ff4597806e0124000812d005a165c42c865b02564e6c91f8469249209ac13882772466484491c82010692087432293fe8cb7137c8f28fed1fde03cc076909321de196cad891c28cb7132408982cf027a212445092470caf18542d7860e8b2f21142bac113027d141e422813e89bf064c8e18119034a452a20fc20104710e461bf80ba86cf49043359248825700ec230939a8003000408c91c30256064c8f2435788e2021a0a8c0912d3d053e22b846908b649249208fed1fde1184233923f02a24912095c001003e056c0959693029e424a0a8d5310aea1e320a7c119033a470a095c36702a24914238924108ee48fc200847f2492115c03f814f248600040ad9193004a5b3c1fd9239029618b40ff83570d16491c20d8569025622921b3c151248a11fc924807f0002056c8c9811306ce07fc0db96bf2d890d9e0a8862d24890d5e08981b7248e15a421e956d0279054622b814f248600048c9811923860544920847324920b3cb6d9193029a044c09e88491192491c30c84de859f074492341518002464c0a6814f2486044c2b2953902a248fc23c924923261594217814d0b06115c03f80490232470c08e812d004a230c4698675212602ec92385790b6e128421184cd0c3216bc28385990d2a39fa0a8d1930aca053422b807f022600942008151116220fc20f843882a3100401d91930aca0534024812d02263fb47f788110cea03b484990ef2b0a) (ReplayFast.packedGroup 6 0x55bcb958662ae5f00a401681828adb1ecc2b6572d88ee18c2b95c47908495ca624784c2a6031c0c980572781621bfc15257258dfe1b32b91d18b03b64382b90d0db230e076c8fe571fae3e46740e490c6ae3f07140e090fcae3b445489c81db216d5c6e83f903f03b6418ab8cc15d2a855c5e24385b2a72f1c5c9cb50c38392430ab8ac68f0e7d5c4e28784f0876f0a3c1db57118b6e16e43c586e707714e0e3999382ae1f3c2477a868b1dfd5c3634a8f0289774e1436f9382896712cc25d86e8ab471bb4ad1570b8d2a192ab84c09901755c1ead2873eae0b123c9c851b38d9e1b7425e516ba2d60ee288fd11f034a46cab81c7190e7d088e1118030a6cf00a49b348bd80d222f428451b3a23e06648d95413a82606940d49056a23f447c0c9912eae031ecc2c387ccadff014c2248030abf709a412654658b4e57eca3256fd8dba16eab7dc109106d5be617b82f50e6e505aac1c24b2b05535e3e194d6adef1a3c77956f585965adca5d56f3809e07a2b78d6cb0cc211ccaf556ef82fa24ee49d86e70b714ea617b93a905f95bb619b968327095bae3598662abd757ac3598660adcf169c0b28376adbf5b3c04284792dbd5b969ba824cadbf08b433156dda58a1b7c35656db8f621c4c347866f28b21f2ab6cc02d02551f4e3e985391241588633192af0ccd5136331866708f24abca269620adab0204134813106dd19d63ca8674ada303640f356cf8cce57ac11656cd86624e940c085470702091c01856c98f5e1edc71f56c58e061ca4247941909d6563cac084c0a7231cdc9c856c3851e4e12b2fc48f0e065064ac784c2ab53025c05f54d18d2a1e4c3768be32c060bfc4a694d1058d549619595a902324b74a92836cab530cacad4822f010209bcb2f56bf84ee11cc35a477f8ee21dfab5ec24b0f8655641bc868707061f2ab5cc6870e7d5ace1479324841b0a34123820cad531bd43cc864aad4f16dc2dc85492d3f127c01856998a8e12742da5675843e0832979c63f15164d7a292c52525e522365f1960306060c144a6888d10e6012c02382e8911b580c4a693f92b42252c4748be30d2a1ebcb4b87c902b259d44469306aaf75a0cabd56978d2a5a56a8f960297c71c5437696030d2a2f8ab49c27b28514eb6398955904961a1c9d656918e560a14189870505ee0dcc16352ab850a1c1437447678c0a05c43f987f10d8a1b0c3b392aaad1f4a7caac847308994d1e963934729895a0e013802b030959f637b86ed1b7156b6ad6873eacf302c41e59084acef53fcb015673879a09ec18092c72852250e4388942a8d751ac9a85671ab324ebca63548d864a0f04a46538f864a0efc9c74e5f8d2a397aab2c1092ac919562318654a7330a549cc545d8f725172a1ac7dd2869102e029840aacaf0524b4152cba6e64b2aafbc45d2bed165e3d785968adf161c2b7559180ea5642a29c71f28a51dae360876aaa470534a9152478726491a0a8c0ed02a158de078968eac631194b4c55f98c7a5b32ae0c0ed2d2d22ae24e88aaab730404b3b557784ae55daac5c25b2b15551e23f9546a89f1ec4a27548588e65212919c3d9246556de31596a6a9fb0944a7e55a18dda5682498c71d126153ae3e194eaa9f709b4a7d54418f6a5102493c7b5124d246e0a3891a92331ed448c413782b604da47ec03f11f953c607e94f0ab1f0254b4a558d82b6550aac0c46d2bf13fa607e8fe8aad311dcb1154878f7655a2a34c7a9290d50c62369468a65711bca18531b88da4caa97fc04126351aee39b80d905f90cbe19792fe8b6316c460f86fd0de61aea2d8d58d1cb61bbc72b86b72b1a396c3778e57063e560472985b12b7635941e4958f2b6e559c3d78e58ab6f0f9c64d872b050a0bdaac7c3252aa63422ac6c6eb2b02394c3d29658ab031bb437a86bb9cae1ae64018e5a8b6316c472d86bb1ca61bb435c5575ab76359235dc5b11cb61bac3d296590b62396c60f86f30d73200c72b45b18dde395c2d886b78ffa39722d8c6f51ca618f437d8db30dfa307c3778e57046e1adc37595bb1aca39643d787912aa6342419283c32ace0fa41f38b971936092c39582852786395406c8dfb0b621fb43008e450fb64c022d8c6bb0d721adc35f894d129625244818923258219c41d5842f086e16c471b93391c89559e35b86bf2a59554e19483932b71553e23f85aaaa93124c9dd418984e60622a9fc47d0eae09d435a412b884a04ac214481188ce03e4408553982120302a98c70d0fcd548e2b28117027d53c604a952f29731cdc06d54b18092053440e54a18402086aa1bc10101be59e4a1b54858cf2113aa2bc4792a454dae382875a844b04c4a1d80252d5e089497b531d820e20da98cc10128a121e636f86e709e9214643c8850a62712dcb6552f184ea4bc2052c0a501461ba2985c10d0a65138e08484e2a5ff0cb401852f5926e4a4e0bf80308cab195420c42eb8e06123ca0c82eb0202251a923c3292b6d490e237844ea48349045d88b910bf62ef2920d2411c22180c74452418c1217fc70e42fb80fe559a17ac2fb0dbe0bd291ec4930e1a16d43ba87e6a4731c1cae05233a64a1e9c8b5c6d70fcd254630592bb1c6d142e4a887f2897f142c8b58e5b09be0d9c72284ed092616d42498a810f161df42a384bf02c20dea8c9d1130aca44328b5c50b06ce137c8c985e3178a)) (q (ReplayFast.packedGroup 6 0x59048ab83f107ea0de4899823705d207248b2501fab763114665827b0f8a0cc41da92c91c4a032417483f1278d3ad62a087c506621f74a2493a5030205fc9af92cd10120fc43d5870106f25e649c945398bc60e8c69a96eb1dda1ebc3ca8325203e0f043b585391d6a600c5e29269283b4b0ca46501f8bc60e8c69a83252dd63bb43d787d10f2a168474985370b0e1dac80f83bf124631144a5935126f61c84bf08ee0a4d33bb49a897cb2cf50e8e2f1839306525bac77687af15de2bb4b728d8d07460fa41f38bc519964d2474985370b0e197c934933da83a38949ad97ad267a252a934c49930110e8e2f196e51b1a0e4c19496eb1dda1ebc3e887952692168474985370b0e407cafc8ccb0e4209fc9a8894b129223a449192c125f20e8c1d483c5188a554c76c868b1fda1f0c77043a383260e8c90183f524d157e619485e3072657e45e293491d26161c32f96eb101214dcb728d8d1dda1ebc3ca98011296252446588e925825af497c8ee10d0e1a2c76c95530f521c043308c45082209f41e2855903320ea2c00c7f126f6507477097070eaa5562afcc5e32dca36341c9833b2dd63bb43d7879502d257e4665872104fe4d444a492c125a60ea462283bd2aa63b644468ee5063e12fc1ff55f98bc65bac77696e51b1a197c1c983290f5e1e54be5894d1296252448188e925825af49698ee1188a57e4aa98e931db21a2c97c55f98fb60ca42a087c52bf20de4c008ed8af9706dc77687f126f65f2c3058ee127163a4ac06c6df0595602e3808660ac2323a429a878b29825842c04d6990b7216d40bd81770efa00c4c03c24706f15b96a3d83311fda0f4c1c9949f28e61dc43e195ed076a549436b96e506ed16463ca8591070e1f32c02c71106220b22b4fd6992d3e16d2c01d3392fa65efc02984710b5601d40f981e502f65a64a9a5801846e5feabffc24727515ff638f860d0fd95fee3458926af9f0c7c38293c3050a5f3abadc6372eb55fe647494c32e015fde34594cc8ce31c6c3385407878e09f437e9406afeb17f45d357f386220ffabf8c3e72f695fbe95a95ed049924f649e97ed872e0deab75c7bf0cbe23342f187fd2fca521cb755789864a5e22bf5c57b2ca21602bf4c27f07555f9e12f9600afcb5f0436e93baafc71ecc2c38537119e23a42b5946d25f14ab63479769255a1cfa881c3e50192440aa84c3c72a115276192949d2b315f8666597df850a0c44ac157dd8dda1b32b75cee51c4a3a4c33a8ee0adbf08b4b6f96eaab73099cadc57db87ca59c2becc0ff01b95f5e1338320afab3ac4bb68eaeafa71f142a0857aafa35bc499c5535866654d2be7d52f059552be2a087db0fc652bc99457cd82fa4ca2b08d6111d195f2e7768bc50c1a3892111d72b04455f262c08471285d5f1e27685e11bb15f0e3ed85410f8a5f0abe2c041007e0dc2be1c7a72a955f063de87f6af7f15043e29349267259442bd4295817e56a414a935caf7b182c73e57bb82fa5b0abdcc7290a221d6a3b5c7d10ed55ede06c9418af6b1c849a8567b8e42332a9d3d3a72cf616eab08d6bd195556be132824c9c17382c30596109c17382c5d353038e2a1bbca354e138fb61cac981476b8ed61dbc49193b3129656ba3b5c6c90ed52e2e5c597b50c1a181470957b59d6e180c71357b383d2079404e80de97172f1c5d9860117154e4e3959392a5571cac955465f86ce197abd8c57b0af2150c2275757a5825d5abd7c7d90e6a4c0a1d8c3b10dd1597e288965eaebf1a843ad567b8a8e1524baf86e8a9ef01e4021803d00e659eca7b57ad885e10dc94f8ee0af57144424784c0af5308dcbb657a7835a41aaba5d6bf2e953b4e343868f2ab23b4aba4d54f08fe5d22bd2c6f305415e8e396867eaf431ecca8b92f8a96f1c3cb2d94b6af3f1c1c333572b80860104333422384465caabcec0ff128d15b629b856caf374ea4bccc24726d95e5e24984c2af2b1f0c1bc57938d425562a60c63729815e463bd833126ba05e49ed817526bd50d63e29434af1f1b843c6578d82fa576abc5c72f0cfd5e263cd87cf0a6e5cfabc3d6992d1d5e1627b8630af0704a44fe57818e6e13c2bbfc17d26b95df634384110cc15c162879704aef7120c3665779899a19b22a5c7c90a965682bbbc6872ab11a1602880530d09218e11c886310895c563899714aeeb021412657738f7a52a2bb8c17d09755dbe102824caedb1c4c34787b10cdd5dae46388a908355da634787b10f955d9e384866489770cc425d573f8c6e5cfa993d32702695d96432880eaec7083c106c33304195d8624c85b8aebf0a441468030ae0f12649c841118f3e1bc4b8393b6819f033c088575d8a821e32badc71d12155d6601784212d9d5d5e0b383aaa5f31e5497c5755abe60ccc2bf57538f861a0ab80c7952e015cee3ca973aae871c5cba157518e6e1264374574f882e5682ba6c09703155b86b708630ae97092c1be56bfaab25afc94f52f98f664be248ec91d0e855d2604086b4ae8f576cb4c92e6ae8b1bb434a873cae8713ec39e55a5ab4a1cf2363c6c712455d060b78bbcae7f1ee449154a390e623dc171873f046e528ab9ec23707060de2b9dc6370f621f4ab3ac32d2ce915363ca854cae7311dc2125675850e59d2b9bc6d50dce0b32b89c48f2e255cd6263846d235d5cce020803d05895cc639a86acae57) (q (ReplayFast.packedGroup 6 0x2d7e41183a307be48e2565c7c32f15284e04b96d6904722141d18823142630fc6c287fb29be0cc41eb94492dca3b6c0be9641198a34b45df812907960fac8ab4a13910a1a6c1d187a50e0e5cac6988acb0f5e1c545af85a11daa0f5c5fd8d7319c6161c094967b12964d6c3f68d570c1612645b583d714260fc41f985b50b721e2cb209809229e0c046394c0b87ae48e25afc3a30f4a1c1cb95863d0fae1f142a095f90f1a284c5af4acb9a620e8c4428acb0ff62b8e2d083a31a6e363c6238e9502520f2ca6f83d70b0e59048ad4acb8f4a18f4afc87fb1b1d208e442869b0f2a1f54565882315ba2b6c61f8d2d078a09f41928ae31db61ebca968cc51da62f842d08e8b0a6e161c97c892d258224841d5819320260fd47e04be18a825efc5afc33506665a7a411c3a30d3622143d287071daa0ef46198b5f17c2208c2f08c0a90471a6c8b187150f5e0e8c38387a5110a1e5413e8d2102520c94a968d2f0a6e59ec48b894b18824d6c24086e70932323c41193ad1c3d34be2f08dc29a4317846784be18e7256725afcc330f5e3b541de83a30e0e1e9431e88850fae124cbac83f127762d7c5f78c2d02520c94b3d952d129631045f0935b04f25d446094b5f874622143d793bb0e0e1e943ea879504fa2d7c09483252a5a3104b3d96110b692d7e3d783a30f4a1c1cb95888513da3454b0b8b5f1a421e2ca9a817b0b75348634d83a30f4a1c1cb9588851a42252c47492f90d0e1a3c3318d2f2be65e52690c9ed2c060f9cc048c62988322541d581670b7130ce76a83a3110a30cc3fd85e11bb530ce1de83a30e0e1e9431e87d709261fec1fa8c471a6e09f409483252776168474a85872cf622541d581670b761df49938193226d2b2e1d183290f4e0e4c1ee836b1a623892442c3a3110a3ab45658d7d257e537cadd96e507ae0a4cb208c331a4208cc9684acb8d36221475686950e720e8c565870f07be3104690812907820c943fd8eb70f5e54b465b8dd5afbe0c4414286ab058e457c1b9961b06ed31061d18acb0d36221475686950dda1e543d39247041e1fec3258c411d6e23cc65b92a507ce580a565c69b110a3ab434a86ed07461e5461983c51596348409483251107085ca66888306a52b2e19487a707260f74712836a910b2b2456583a30f4a22146be92bf29be56ec19896e507ae50d4b208c331a4239f42d081290796161c8ad488587461c1c3d296591daa1a6c5718eb70f5e30cc1e28d311a420c94a968cb7110a04a413e87d107461c1c3d287390f2a0fc41fa8dd51cfa168429b858725f259ec496889512420eac0c98fc09bab37541bb833326ea092cb6f4ed5a4720e8a6eac7c50afe535caf9944c9a630e8c663c7070f4a0f743f34c4187260ca434d8739110a535c7f683770f8a08dc73e97d528b24be2571c7fb07451a6e1d18ed5275249a434d8ae32b76200c6c44ae787d64d42571c3a315c6200cbcc4ae38d3619141d196f11b12310495f96e507ae5e3414782931a6253745e08cc704660f2c1f5921c8d370e8c34d870f07be5bc41f08d3102525e64698832507821ebc32292d50fce59043b887772a5a331cba58edd0d561a2c8af469b87461e54b788ae715c631041e297cb1a6204a434d85e12c7614d46ea816725ad5f2e3d383dd0bc254c46ea563b864a09f410b83ab2c760d4abe3c3e9271d5eb639287c32fc55df611992cd842e0f2c89f4ed587464b341de83d707be0f749d492692de2362476a8c411a6204a4192977d2f3317846ea577d84fa1c1c3d2849327763a3cb3d889512960eac9ad81672ec23882934d26907454ea61d193a92de3200c1d1567b8b0e14dc3ca88cb11d259ec2ac56eb864a1ebca96c3e70e4209fca96567baefa4be2b0bc3e925a6182ca3755f98a8253d2966d2cd074502960528182ab3b5f4c99c96cb2de25944330867906ed4f1e0b483e92c2e4d429d4c7fb1dcd3b8e34a86ed0f5e1e544a6894b1dc64fe4474933d8c960cf43e552cda472200c76a526990063ac234dc3bf0d35458e37986f118153b8e34a86350f5e1f443ca894d12964fe4474854b12453abe06c87371d274e4437382f8910b1a1c34795591d5d208e3e886370e36567234dc32504fa1ebc3e886350df2085c411876f27f221bc44293b3299a50a4153834f074a1a6c34c80f1070e0f9c43d4e25a5fe0dda665c32907260de2577c23704965db477146c78d8e16ca32fc94925824e3a29cc7230906242a1d1c5e315de2bb47128bc50cbe0e8c2de8d8c8747197c2f183a31a6a04a47128bc50a725bac77687af15de2bb41ce83e70782600c66585a11d2614dc2c3933d0e6e036424c970725d24b8c237943b2802456ca5d83e2a03f0c6417a4eb581b207a2712c5390bc60e8c69a96eb1dda1e541f483eb1b1a332c9d296410252197c71285a11d26161c30591729c4b2bbc9d2817f15da06049af828f066206dc3d787c50a8253d43d592bb1c4a5ff44a6894b120623a4b5e8ee11d6a4ea41bc872b07065da47724eb595de4e940bf8aed03024d7c3ee8237048e5db49b68ee50e024e4a29cc5e315de2bb429c8d8d1d6a2f142de865e9d6b178c29c8d8d06620e8c69a96eb1dda1ebc934894d129621cc094865f1d6a168474985872ff2458c3be97c72c824b5a75ad5bb188a34d41e583311dda2bbc57687c51d6a332c390827b203e) (ReplayFast.packedGroup 6 0x4a22bc2c5e51b755de6bbc873ca9231cbc12484f109d60354a48573d8bc639e2b7ed6fd0d5919be49f88e91282240c3d8878f0eee1dc4337973d0f955df63959300aef70a3cac1575f809a012c33857598baa023abaac2371995516e3d8945b124d5d4639583190eb55d3e1c99348ae971c7c30087ecae8b1a3ca81572596ae0c045a256f98ee23fb2a8fc7af2a3e0b52b7ac7170e323252731ce611ce21a2c7344e5f9cbe398a77cc68f0d123be2771cee305a95bc639984eaaddb1c5430587b70fd95b5e2388450ada302740c156c1a71a4c2a43dc87b04be09843e553898c1a4e226ccc47d2d81361e24c94349acf359c6c388051b315b162f895938f6e243a6b3c5d71acd3666ac98d98ad3f0e641bd55938bc6359a749c7af0fd9103e20784752b25241e1469590887f1f1439b80d903d607a4749969f048e090cb6295050af215ec051843f0f160be4483837aad8b058c043847108f613cab4fd3450afe1aec22282912a693a4e06c8737021a042c7495659804e00ac0c55563a5f253fc8ee484390862184ab156518116032ab23c2b726394c260ad9308ac231a1c332474b8e960262a3fc28f28fd1b2e1f486caabaf1be4bfb53938fba4e4aae7c7092eb1570e14996ecab231f6cba853018fb64c0299ac06d2b213b563808ed4891b0f6c2464ae3a66a2b8a42ec7db10b919c63da8670ab571c0cbd555a78dc65e429dbc79f276d533637c94ccab3f1e64aeb4c9d8f2632726b9c3111ae5567603e86b4a82b505489c81af20fd559e23d852a8f771eecbd1551782ce58ea472d58f26625eaa46fc8df11ca248c9d986c9075553de28884eaa9bb178c2f08dc8a9ab172c74354b78b963b42a56c70d096151b66698bd31c5a07bc06485f721c55166383972aa89b1a8433254458d160d04acf93d2a86b036497444b187ba12c29fdc6951baa56ac9fa53978e261a3c9cb53f58e2e13f439e480f914e203a9d4cbd10d1e2f4a9cbd5cf27a54dd631a95171ba94dae13f83a4a6c71bc49cb52ad8e2e13f4ba24cf18f8233c2189c31326d549a6722858b1c69458e2028426a2b713f43a14fc18e2a1cf276ec6f1181d3b56392975e9da7369495d8dae9d5b05349fa4e8d8df65dea745c7d504fa1bcc3664dd58f26570a5dfc7d7177d361614296f49afb1e4c37b864a97e30f141e08bf09ae70a141634d5781b20c443b3c73729751b2e36592c30ecd34c63058e869a5f07e4b684d2d9a520f6c61d4d21850a1cac18982f68d871b0c2d94d158d1e24c2678c44b0b0133161e08c6699571f043988680991f44cc0d5915698c71f2439e85832f09124618094d488431c2424884210061310638992ac9867032430691048843108425e4c2d87961ea613d83012e4d088e38087a90445104e47487950c6a104a5f0d56728d52efe39b94b68827104c491485d8c7e21725afc12907820d42577c133010208c2571c703008600f4bd594f684e709cc9904add80f60c82508c07d2df127b6222840e93930ce40bf83b4920b05840ff48a3809e078a446c043007a1312442c5ab0af91236188848c8cbf197cb01485d8a8252b2425c7750b69208e34586f911051e9e0f997b28d3700ac0c1456f89061cf4a3684d48a970f34a35448d850a569a209c7950d2a152a1d1d641026a0ce41da437d89065c921a0c7952889023e2e5808e864f1a3c33642d58f5e243a101c7a50cce5d54b6741b58e2a4772049c5112d89023e1d1869b10460df444687a7110a272438a87af0fa21a5437686350f2a4be44d08933125a24ac9fc890311ee212c952974f2b42192c39f873d2c061fb49ad8413082a080c07c85090c16231c46188a31086215c42e83ed06020b5416c89050d9a4d8c193834306820cf4246843b0ade023c049813b029206d24e4c6451ae6345495f94df2b760f5c09482932c825df461648858f4e1a6c44687150fa2208c44283a313921a54376863525f22684499832527f223dcba795a10e7a33c420884f70e1a272e24984bc9393208c34d869506fa22343d387af0dda191439c83a30f2a34541928129078254b44418cab185a1c3c1ef8dd491e30c944d047a78d3622343d7837d10461a5437683a30f2a0ca43d3839307ba0dac107864b11e64fe41bd837711e224cc3e1823725f24d8c746488d86fa0e8c44689c90ff6363cadd8ae293930ca41c996e51b1e1efc1bd488d911a1f541be869b10461a5431a83a313920c944d087fb1d2926863ca89a093931fec69b49a18a6e5e82446c69b10461a5437683a30f2a0ca43d3839307ba0dac107864b11e623c41c98fed06ee1efc3e1820504ca2bbc126437d910a0df4bdf93390662014c5088be086fb0e8c44288230c8a0df4446812913d922361d1888510462b7434d87950c8a0df43d786950e72268438783df111a0f04192952d1baa27244e58be0911b19141be89a107be1c3c44683e718c60c4414297d326720b1cb28837306ed223638a94d104f20a144468c6293431a5437689a113db27ac4f68be093430f041928883133e26845f04add874622143fd8af315e22f821bec7c506521e9c1c983dd2f860dacb2d92ff06f92b6e3768301299a4feca1448238746208cadd83df16be361456d85a11d16161c3d987fb1db62b74696812907820c948ad952d2c36591cbf98cc495bb0f841d14adb96be2b6c56e8be11109))))) (q (q (q (ReplayFast.packedGroup 6 0x4794add8331270226742e58998a3cb5d3c198938123ca0f2c4f485cb13c152961e589f6a3cb573c9ca83d7257e01d403c83fb100620141fc8eeb0b565294180924523ca1884a8b54a5951a175c5724203ae9e56ec02192bf0dae080c9ca8019284e09a4126807300f2200c1fd86b52949573e9ca83f1007a010c1989381258a1b5c37384c5210d545e53e85e1145d5296a6797b2a903603c3e652d9aa6a4b62067c1f7019d4e7e28784f295d7126457552fb8e66123c27a52a98e52014c027848f273d3c2624194529dcf1ec497d4e938e3e3a4a747c06d00e2169a6f7d39130aa50d26d4c729093213aa6ced69925ce5a9a6a6c3cf30912f0602096b096fb0cacbd047a78f4e35346ce8b7d1b522f047518b1f1642182c2de8bd297830f5c402971102fa2f026d4cb7d1e163a947848bd50be620147734b7d96fa39d4aa485e11bdd2df66d495492f9a2df42f08b9c9b531834aa48541257238042f08da89b3b1e9cc1292a91b3a1834747544580a61602747c5e3257638026cecd9d255255242f28b7c97832f045d585f91d1d2f062f8860b17814aa66ce87a72402609430585e3173948062f18e3c9c43143c2634d9d9a9a05f4aee85bd2f1a2a342f08a3a905720ac0664d4d9a9a366c6c9c5e31ad136263888bde9a9b20143d38d9d1b1217c42fa8d750a8235646788d670f6a35a4aa48d4d1b1651146c987a50e0e5f425c6c6fb1b711e9e3d38b8c9c1b18649004b8dafca2e347068e210c121ffc7474e21971a38343ff8bc09c1b17dc2f78baa971b3884ae58b8d0be63832710c7ff2b9638823d3d7710f4e572c6ac47a7aee21ffc6c484c90bde35d4bb993392fa611c42d596ab0f4d3c265938b230b790d5e02983569dd71b9c36b888c9dd33ba45dc85f91d9d3ba62f585ed17b139c638787e69b17362c2eb8e709dbf04a48b94ed7a5521b74be04eb3878a52026c5cd8b0ed53a461e3827d07ce396639088be8a971bf42a54d8b9b1620147844dd7846e0dda6c5c5e31ce134ce3be878b2d3d33261e488929887068485140db81b65144a524bc383764412575c73309e92ba629f9716923b123cbc0440f8a8e111c20748db8de21c64180891d2e4d1daebf08ee9309e19ce72c98431b161dacbf08ee930823accc2b94ad1a660c941f48bc32a923a441f38cc90faa1e8c29b88db25ae5d8433985472d1e3b7c4a548db9bae1dacbf08ee930823accc2b94ad1a6604a43d198431b160c9446d8c43078a09f41f38cc907d22f0c5758ae902ce58ec1d58ed7112a573c44092e72ec60d4a6ebd7e11dd261047599857295a34cc09487a33086362c46d8c43078a1dd43d292d72a2e3b5a46dd7e11dd20f7c72c88db0bc2375a46dd8411d665f8491e8ee88ed73964bf08ee930ae1dac3d188da8ed75f84774985711b6610475997e11dd2615cc2c9531077a613477598431b160c943b595491d216166c208eb330ae124c42558579bae178472c584dafc26132c2ac46f08a1614e3db860b0fe9614617f82f4afe71d8c3f053418f724d02bc7c7db2f1e16ea3b5c5370f6e1daabeec7b50fe954ae24d80d509e9388e1809362995718d4bee4817902e0eaa4a2c27f2fe524a631f863d0d6122fe4a288bf0ec654aa45fd3510eba2512339caeb15d2388c74897d326724aa42388929049632ac33986e7117d388e9ad8e2301b207aac27c7fb1dd561363fd8ee8b0931bbc3f0584582ce5fa29d8c2852761610ec2198450b49611e19b82932709610ec2195bb18866124c258d33079661349829845308e455ac26d84d308b0f5cc22584db0823accadd8c433092612c69983cb02fe610c90e9255069204d48ab584b86625be41c983d306d56126b7295bb30920e5c1168207257e6112c24d5bb2be60dda46dd4ad1a651b0e95288db0a7e17f436191dca6831c749a0584782523962c21d843308b5f84774584387ae1fec77593a119920fac5e183312b7e3accc20c5cb1cb160fe3d1812906a54ec639a93b0b07b025c018575d8fb65d7245fc2f728020e641bb44dd8ce222fc26e4edfae7e3b7ac1dd80f1dd61614754583983ca02740f45837adf2010401f836eb06b144cb1355d9adf20cacbe295d8a7c74f9c9f1574f86525d3ab6ac2652da960ce30e927aa9ef38b4bb68e288d33123ca7b4415882a1a6432458318ffa392ac17c68b126160b62e88e44b05714fc0b885b2a7471ecc9d158298706513ac13c169075557463d895d093971c0c29189cab04b178c73a545f8f66517a877c1e121dd608e2fb8e1c91eb0d0447a9820acef1ebcb3b58218d16246299bd3372721607e1f38b56b03b0fa41e3946aacef59dc6ea4ae78e422b9ac0dd81b172a17f45c9581b8c0a182c71a581987ce2f8ac0bc3671c89605615380f10541604e07c80f3054924963c787770eea2492c08c78f0eee5af2492d34907061f342c18924b01f163c0475809888a13aac01c7750ee215dac00c3db058d580607c9600aff3201c72557f78f5e0b54a7f8dd4afe70f941d457858bc65e12bf0c5e31cb154563f987f10d8a5452beac6e709ce0bf2be5c2ff05f15f0e4a694c4a4cb499490e57bf8eea1dc42c057ab8a325c1aa64c7d10e3e120c3668897129a53241d25467879205a4a35876928cd5e8e3088808979f1a245e757a187a656fabccc5851d4d5e463ba92b8af171c543f952898d12) (ReplayFast.packedGroup 6 0x3f2c8008fb12c7a18f432195691f861f1c9f0952729f60ac49f68f191f6a066c7c353e18db21b4477b875b1b154006b06900106b63ed40d88f50a63709dc990502f87aa5122813c7870f1207840915023a066133c8154f5d899217d45c54d41899217d49f248c39e4a134c795483190ca20c2414c63d0c7e1d5c9f444278186170437087871a8260f47c390230c663ef407685bb2ad23f0c30f8467084e12844148fbb099e142446193d727960542414c0ed018618fc98d84c90a12230c9e58828884f18cc7de80c30db21b8431e8641084e01fc23680c109de3eecb2d8f5ca0473e1c0ce8f189ebb133c7704e7d8b8a39f2770cee11b5a17446d34ee18b9e179470d46338c7a190423a86329a83030c2e086d90dc218fc7ae8d41012e138c278931b1dc21dec6a087870c7e170436c86e10186025c27184f12636160441d965b204618fc2e0931b2ad23dfa811c6d90dc2030c27887870b6a38242e88e0e9a8317046a096229f734f849f24ee19dc240bc26790289eff58247bf85610ac63dea7bfd0270ad23dfa7aecfb90186170436c86e11ea2408c278863f26363d448118fbd1f8e1b843c385b50c2a3d74b9696229ebb1dec3c385811eb9408e31e864108ea109c25b9022ac7b11d4b1154ab82c607fa9f5c10503fd4f4631e864127fd408e0d78f189f73170408c8f9dac46020c0984f5d8ef61b649f287f704613b8626884d3204917062e0963f1eba408c77081191f3a064c3178fb89dc358fc7ae95791f725f44b1f8f5d2af23b847dc5023a0463ee477090232fa23ee2811c6d10dc212f4b1f8f5d11925634abc90871f3a0094b2d80bf2f4140563bd878700a615f2805c04f295517062e08f238dc21e1c2da4ee1ac7e3d740d581a920163c8cb5193d12c093b6623d85a88b8318f431f98430b821aac81197810c7a18fcb1e45c19db2405440186e10da217043aa84bc9db3610c80a9023100618f431f85c50ba23b843458ed88b834fac2e05843a02a17143b558418eaa1aaac1ec77b0f1252d280ad63f1eba4054bc086a4afc3176c2ee8dd0af034e04b1f8f5d202b596cbe68fb92f023c8c80a97d183263e72bc0d7812f9b1b443b983f50fcd5e860ce8f229cfb39f42ee8e86af0306a47dc53ed809e4fb2ba0c63f0c8261522ccc595301e1662b1fd63f2c395bde3218641007a60f2b61c26705da4dcab34c92d0f9158fe1fd81a51f71585626484389a8b09dc6a255278f121dcc158836d2a4d543e12a8238a9f303a407a8f3aa7df1a2c3448d8aa7974fbc0dc81bb1e654d6639f93593091313e62780510db21b8c9e58c4f8f12313aa7ad83713f94fbe7b781cd1e694fb601f86430c82027408c8030a67f05a4ba04ceba65e351c1e48ceaa65f0f3c1e08da2a0373dcc7c2866b1ef54056b02806b106d3c167828fba9fb73f6c235846920593f6ea8790389e0b3eb43358fca9e033b6c72e85e31dd93b6e2ee85d71cf5314e7918f290aaa3c4a627c3b92d85311eb1a8fca877305d40bc935e859b3c147fd423198a6200cb0e823104ee314c371863d0c7e0e4c3588d452c1a11fc1f8933f258a0b349f6960d07e23f4499f863d100e0fec7da90151db634dc10b8c46859b58741c98d472c1a314c371863d267e4b146274231ac3a08c416683b907260fc4997901a8773587411886e307720e4c1f8901b258a4fb21dcd61d18a61b8c3688393063e0fc4b0682c6859b58741f8961d0462314c37187890c7a406cb0a960d1fb60b34b1f83b9267e4fb47808d46a7db4fb49f7533f8dc61b4499f53ed879a0f1c67542cd84625874b068fdb20361b8c3688f2f059a0a7c62c8bf5258a4fb2997d60d29f2351a77dd3fd13653bce135824c9b2f11fc4944d3984ce4dca62bc07f00fa24a2627d6691b45312e18c94f4861f097c07a830e8c6712dc2134231ac3a5bdc1fc86330da21b8c31e863f0c860e5c1c983f1046234e41638c4b079a4cba625cc570d16313a601d2c72b32300a319c3f92dee18fc31e8ef31df61ec436883830f9e1b8c3198643072e0e4c1f882311a724b141638d9718960f0c19292c7127e153473356f78c7a3bf431f8f070d163c32b1ad6351f5559a67808c59077e3f42780cefd042e3162629d61d18a618f431f86ab1e020fec7e583f10356406ab0ac3932c393fc638987171c553c167ac85551fe13c0631f8f010d2a1a247824f018c7a18fcb7b8efa82231a2408842b18c7a190c158826d045d3bde7e596691f5d3506370863d0da2190423a842b898610aa629c63f0c7a1aac629863d1dee2c8c31f8f012c3a0e4c6c5868b2c29314e0f6961d0c7a3bdc31f8f010dc61b441c986ab1b1658346a0868b1fb63f2c10b83ef07ee0b1c6295763879e165ab8bd6ab2dff11ec29856b1a84e1daa56dc27b15b5545ea8b89b29a8b11f44944d3d9a8a04a473c4d399a8a34e43458d3cab9f351c0948e7aa9675be4be294b2ab4f39d473c86951ccd53d6395934aa84f023c72e5395a70e0cc49ca9427076a0fbc0f25427ab9e05d44e395a7284e09243e2833127b650cca7a96ff2f7d5a9e2e58e72a79311ec9e455cfa84e4e5413483f12fdd19c69d593610ce14e062ee83670bae393a339c08f0ce547960178249089d271e10192b507e24e52101c331270247944e385d10406275aa8bc07500e600fc020807913fa2c249688a9aa3cb)) (q (ReplayFast.packedGroup 6 0x102c31597411ede3cd47d78fbb1f8e2274b618569095a3c142628dc4881703cc074840a8cef102c3bd87870c563cd41d08580881718b47de41738ef61e1c2bd813f01e2039c12e81730cee230c4698f7f0815234e12e863f1e923fec44e96c31efe3f942568dc49187097420887818dc21b44262467782e604fc079825d08221b8436884c11efa40948168565205a0974205c4ad0aa236ba0b9c13f01e2039c07997411e8e40047fb413f81d23c6409f8f2502e62ea431596292e8105ce0b9813f1e4a03a478c877b0f0e18fc320840b0af6230c238844f0cee014c0748f190c86190481380d501b200c403b88d288171dec37087890f0218fc32087732e8211542059391010a234e9b98fcc918703a478c815b027e3c943bd87872c9e15ea424c15b03fd05ce09f8f2501d23c64072877b0f0e05cca55857a82e71dec3c487810c7e1dcc9c6840a827f3c5412e877b0f0e10bc20081731e26045479585690b02234c4618901027e3c440ed84d30b8104fe2b4825d0802017c03180e5282e132421c88bb109204fa480c8c30ad20974200877b0f0e1e243b98f172f1e07442e08ba70bd22e92461c56904ba100421780e91e321dec36c87870f121dcc0db85c111863c440f087f78fee5e3c6a0823091a715a4789811504ba100421780e91e32234c0db85c111863c440f081991e2d234e30880e91e3218b42b4825d0802017c03180e50822314c7948b930b2a07440ed88d31e2e3c444589615282d05ce78a890102e62ea679380f91e3a03a41fe8f1882e703a478c81730cef3c440758f1d08bf0fdcb0e417381d23c6412e8401085e3c543bd87870f121dcc9f68f17022e05cc2e084c91e561604bc7825d08221b8436884c52b6e16bc79485511c6905ce9f68f17039e3c82074c06304ba03bc074845f02e65954788889d2d863cbc78d83a11e4a10043358f150cee3c5c08b81b9175210f4ab6963297530e8479289018ad23caa33bc25d07423c9420093ed1e263cac0e28569077719dc48d417382e6117c8008fa282e7190c22f863d29f603a412e889d02e63d2c79b864712020eec6c880511e823d247a181ed04ba1dec3c3863d1e6615f42b295f703863cc45d4960503c536460748173077624047a1825d08be22747a586430c7a53ec79b86471e7219ac1fc8f491e9618f431f8f3d0f8e3bba1ddc0e902e624047a1825d08be22747a586430c7a53ec79b8647007a039431f847b1b223ce43358af707753a6e10080612d09364602883ba8b83017c03185c09203117c072974108de014c01e88b38ef61e1c2bd83bb831258720b9c173074313946c8417388be05cc12e804f2c0a1e1c01e96c3113a190c31e94fb0ef618fc2c09607034a3d347b38f531eaa3d7c323866b0ad23a5a0b9c04f007a02549af845f2d862274321863d29f601540728789074222cc06f82d1077624046c8811304ba1b843c3863f1ed63dc47b98f7b2036080420095771ace16ec0b9885e9b2318fc32092429203117c1d0889d1f0922ce1d0845f113a3e14321845f0c7a53ec26484e511665b0c12e877b0db21b8c3c4863f1f1a3e2c7cf9631040219ac45c87f7270a3e646b3886504620f9cabb48b38c86117c31e94fb113a0254027803d26be044c1d084c909ca22cc3c487730ef61e1cbc796c304ba18f431f8f712036191c2d78eb882e7097401d863d0c7e0804323880d02e63ae2459c7890ee61dec3c3978f08be5b0c02a825d00761b8c31e863f1fce3f647d290292076080420086470cd658c475c88b3101a4e140b98d90913b11f441443a1874206e40e28fa487430254027803d26be03941d080df0992139444e45c18b8204f244ec11300be04ec0318845116a064c12e8fa52d6a3e7a431c40108710e86321845f0c7a53ec04a804f007a4d7cb61806105a2218c42383a110ca3e3420f8f8a90c7044c02f813a8743117c168809501725b0c321863d29f60184423889d10ca218c1d08fd3083e3f8a431cfe1083e3f421d0c3a107d918ce431813a8b83211445a843888bf03d49f494f9009e06940c98f592c0a3e3a215c63d0c7e61021aec45f273509762e0956904b90b3e31e86431fba53ec480425d8b8258f412e42b184ee4dba12ec5c10c7a1904368825d0dc210aa12ec25d0b8218cc15880f701ea3e8c7fb8095017206ac80842b18b820d74b11807f00e218f4ac082b10c6609740219607059e1a360c981a51e9d0b3e7ce96650f0e3f6cb12877b0c7a18fc41b857d2c5e596c7d08f950bc63a6c74f8ab90d1a1a2c1674fa19f3a0694b264f9d834a3d8a7cad62b1c7d0d76891954306b9143631e863f0d2a1a3c57b435da24650ec286825d06ba064ca24450da9620ac42e086330db21e2431e86d10c861dcc286875b29f63e741b5450d84ba064c12e82b10b8218cc7d48fa10a1a06ac6c58f950e763e3c7cec0b9004a3e72a58d123287551260d58f94a247448c2e053e981ea03bc78e53e58aca207a9e8c71b0b2d3e8e07b966a9f2339543458e529def023c68448c7a07259b4815425db07a0972286cfa31f521f1c7c844278bc65352158d3d10b81097621385c10c7a190479a93ff2c7a3f2c1588fab04ba00e47de84692ad23f0c9f28faf1dee03e428694b11edd143607c88c72ad23f0c30f850d094212acb5b8f18a7cb0fe4b0e53e19f5e4006b618fcc8563) (q (ReplayFast.packedGroup 6 0x1f402591912ad6028410582cd0cfa0932050d1a3008e433415b81032356040403e807f00964644ab58f831f020bbc8f2824d0cf619e498f948723621d6c050840905562744071844d164a0f9c9ca8a18859b011c86682b7020246548d18103235603f4834807d00964644ab58f810dbe1b9c10586ad049a19e48d8875b0556274459283e71fda286498789ab2be60a6c8c742b7808e433402591912ad601147c18f81056e0b3427284e909ce0bbc8d5894704160d841d08679089646c420582ab0832110c4e8895b155e524404387b7125e2864af7817502c20792221c41900964644ab58f83008e43347c082b7059a0bbc1d084470cf213a4272875b2346012c8c8956b0cfa011c866809f07f201141bd95ef2a6a254c1f38956883355ac02390cd1f06012c8c882b7059a0e847c082ef0416102cae584470cfa0d8404f804512ba021ca9a969e85570aac39d91948817012c8c88245074355ac0259191056e3e0c02390cd059a3e04177820b09d213948d5804d049a099c13595cb232a1d6c8d8873b161a19c45924361810a110412642cd81be00a4013809f01424c7cbba844e856f011c866804b232255ac7c18f8105e20bb417982ef232a1ba4b4491b1056e0b343ad955926550b36ab584090902297c15c82cd2d1e4a72166c047009601342219773161a2c9438e84dc85735a24aac942e856f011c866804b232255ac00480571f063e0439c873b235611bc272852d0a6212843088629235a0adc17882f30dd24c5c257855b234a154432a42b789ca0b3406f867b092a027c37442ab8e72011c866804b232255ac7c18f810202099c176832105720adc98a8739009646441338047219a040417683211f023e0cab582b9056e0aac8ce809f06c2463c022867b0cfa50dc7f6968d07f246641bd834512aa54d215cc7390096464402390cd05da099c08082b906410e3e237836789ca14b215cc2bb20d20ae48ce81a707fa46321b0c2a9056a0ada166c10308de1394b40844e856f0bb417795b90cf650da0c4c07d010258b497b4173a9e65be41b0413f8dfa6072074c081010a50ec09896f92db102e61a4915e815f02bc94384cf250502be26984d1250100460748011307a3dba008c0112c39004e9c083670d4900461fd801101d21e1c3c4863d0c8606247c3811702e603a40c48f87022e04fc008805f00c60184072825d0f0e1e24009801f004a048c05d92f7094202bc7d780eb1e6a0e847dd840108be3eac05c847d056e3eb4100931b1f620b34ab982d1110e22947f4838f0832143cbac42cd81d2004409f81891f0e045c00987870f12048c072802525ee02bc7d780eb1e6a117c7d5801f01720adc7d6820107423eec14b805f00c23ec4a87957310ca214c42394fd2a460ceca798fc2817303a412e8411188e02e215bc47d04d64c84b0e40b98f0e1b842dd863d0bc6174472340af804a3e1c05c840a802703a47c38011007a039431e8643015e3cd407580911f5e53ec44e8fab056e004c029974108de22ca15bc6430c7a53ec12e8411113a311c7c380af279600f436c864100a234e401893a503c62db41e4816f1f6a2ed415b84b92a71004e12e80e91f7610047e5805500c200ec7d68f050402004c40688bb10be58c4063823a83130044074825d082218f431f864303123ef416696f7015e01440298f3501d63ebca7d889d188e3c1457b42cd81d2004408c85af1e6a03ac1668fae8b5f097407481891f7a04647a885570f0e04fc3bd86e107423eec7e385b50b0215a42e88e34859b3d44b2381b11f6906260748188827f03a409f8fbd031303b407c93e11e6904fe00880e5027e20dcb2d80e904ba10443c4863d0ee6062408c8f510aae39940d88fb5057a311c6a2836f2c16343a0c4c0e90c7e5bdc057807100a2014c58d8f351e0a03ac4148fae827f0044074825d082218f436886430ee6062416680af1e6a03ac7d794fb113a311c09f83f30fcd0b360c480e91f0e0044072825d08221b843c386e30f121b44012812325ee596c2dd85af0b8253cc23d82cd188e20a4c0045c184ba3f0cb1485512e8239042b28fba8b5f03a401280e525ee117e15e840b833e3ed2166c63d1d7e16bc7e3418981d23e1c08b80110f0e1e2431e864302e73ef407680f91e6a3ebc04a80af2b1e53ec091829702e603a47d596c31f5a080402f806101ca0ceca7e957310a505ceb0d961c827f3e1c9e5863d03c62f32057c03d0c8619048054011827e03c40b98189081658a4ba080111fe63dd40788ffb0aca097420080e71e7603a47d780e50ef61b643c387890ee602bc9f6815b1f1e07fc08b81b70b821fdc7fe40af81e2039c79d80e91f5e039412e84111eb20b340ca80af1f1e55540f084c9282d0046b0e813f01ce03a400896c307ee3cd2008d61d081622740c496292e8203a402f806300c2097422f83f71f863eb47828fbb0802159421e883911720044b42445fac3a03a41fb8f6e8817102c09f4189827e0624205c0f301d23ef407883fd1fed06260b9813f01e2039c23d818908163cec1d0877b0f0e1604aad440b88be062609f80f101ce03a479a8faf074203a444e96c31e0a3f2c7dd804f1ede11ec072825d08221dec3c3863d0c7e3f1c2c085691d2e2aacb1a818904da549c0af93c882e704fc07880e701e603a412e84110dc21b4431f81730cee) (ReplayFast.packedGroup 6 0x5e44b9542238556088c2ef8aba8447006c226968f094200fcb9882f114da2c7421b82230a5a2c8c15c84fb22d215542d3928c84470aac599801b27fa3bec38082232e56169c59889fd0eee161c1e697bb07c649ba178c2ab0c0e0bc2179c2f30bfa17ec53642f386162b0a161c34105565cc41618b330b922b5a161c2ab0bfa177c56a42bf81b2006c020804308a237bc95b86d502231acc33240bd8012001c043801b2e6202f422882bf05e60b0c39b80d910f20be417f83410be217f45648acd159e4adc38d811115a10d062e38a9e85870bccb988007010e002405e82bf05862a7c185c60114950bceb988007010e002405e82bf0fa2006c2288d870586292c5538aab0906105c37b82f327fa266c185975b11e60d0455a430b84f209f4bbf8a0485e72aac5538a4b0942010c29686af155a13ec94442c3ae62001c0438009017a0afc3038a57082e296c02182c30ac2169c53186b10d164a2a161c8f514c50afe00d8451007a010c5618b1d160e105c2e38ad71b0e29b421b90af057202c477d42b994da1284021852d164613ec94040bd80365564398929f04965a3cbea80d9272254fc17a4009800e021cb9896ad2d5e02f415c89870fa20afc39b849912ce4aec4b585f10f6e14dc4b882cd12c20bcc4ba8417001225d44b5801b008611444bb84eb0a3225e435782c2801318d400487c32ab2092c34393b711e62084191838085e70aac2ef8980857f258c4b3860712d60afc4c093290306181c4b585410b6a1b843e294af25690afe303896b2a92177c4b042b9817a001c043973105720afc17995490bc2288c3068a4485e70bcc306860915850bce536860b14950bc62ef8a6685df1f14b7c83292eb90afe15f85e105710b0e34492850ad2469a15fc007010e02f415f82cd2e62291430582c314510b3601e80431c410b0e95d80bc857f5cc415f82c30c1617e495d8aa285875cc415f8af10be64aec56142c186225cca15fc2bf0c1a17e452942bf94da17dc57842b9800e021cb9882b91536183452442b9ae62001c04380bd1536182c95d8a72817b001c04397312d5a5abc05e82b9057e181454d86052e62172459942bf8572001c04396af2d5a02f44b385c913010ae6b988007010e5abcb5680bd0572261c2f5880512e10ae6b988007010e5abcb5680bd0c0a17b44028af085571e94a2c40bdae622b5c4b7860b0c1a2a7c52780bd057225bc1f4813f056e0aac4f442b786520e4cc1b42ab933a4e2c5678899271d04fe1ef8054817b5cc456b938b159e1c6c3da896f00862b545698791056e282c1f4813f05564dec4ce89e912960ca4c1b946901790ae650582b7830a4e92155c3e9064a0f0c5f040bd91d260a456640b3adf20ca4be24055850a1c3cb3040098f2a25f2003d731009e014c004800714e24ba424c848f15b2291c2e38a9c800f5cc40048051009e001c02a89868143014402dc78b0efa0e0202cc051009e1b9c36e82fc801301440278009008a011c02ac2f506ee0fdc0f44047808e25b43038964808f182c3068a4c808b014c02893448013014c028804f0e6e21e417e400780a6180c3048ad926722b1a002c04b008e55ac8c890cd014200140039069008a0154381870925fe00248c791b100b2465414d89ab134a0aac32391ab096a469202cc1012fad0156050956b00aa1c0415b80592356012c8c880450142015438092ff231e001c83484a9132628cc14d8647232a1d3c8d840598096464402280a100aa1c0497f918f000e41a4ab5846f0ea61d348b191952362469414d86471349015602390cd2ad601548d58103071d015602a91b10556016202ac055008a001c83480050142011c866804b232209ac3288653234a463c254899305364654080832080b301140039069135602c451e4055808a001c834804b232255ac97f8009231e46c41558afb147a191c17891632349011600390690142012c8c8956b0e221c1438580092362011423782f123560aac51e404581421c2c3828711008e4334ab59163234a01148d5810306cd0116ab5804b23220284382870b001246c4388800720d20aac2548a3c800f00140508047219a012c8c8956b1fd213948d580070e220b04382870b231e00248d882ab05722bea004c26b08e619e43574007808e563c8664005808e4334002906901fa001a002c005052e0b3402390cd0096464417691950142002402b805b0536463caf992ff06760d6c322865d2332469498388890162518a003c005052e011ca9090cc800b0b340508047219a001483480fd012a0b0c17780bc800b0b3402390cd00964644176919505a20284003800500aa015c02c830b10ee21d44458857104a02cc022911b034246341f79199260e562c19d918f057e57ca022d56b05e2128402591910486092c1238047219a011401f82f32356040c27280870a56113c229859f005257fa179c2f1094212a4a9b91a485e311bc23691ab09524692166c04b2322090c1258047219a4674bf781ab231a0b3483481ad0336446c8bf8119013a07840c142cd8096464402390cd05da465416696b705df012c8c8824b2e6202840268711136a19c44d342cd8142011c866804b23220a5c14c829d231e41a497f870929cd0ae632382b7a34a11b48b140a1808e433402591912ad63e0c7c082b700fe028417882f301a60ae437440a1856e)))) (q (q (ReplayFast.packedGroup 6 0x1c54ac9890f275a1cf455a876504f21b5c37384f72716242c2608a63090628fa088c3bd079a02cc4f940178222005c178813f132204fc4cc82b90b962672088c01705e200f40208a43135e0a14c024017802e2cac1788a43001201d4039807700f204444a580070615044600b8a9716560bc452182b713ee00243d787950082010c03b807911ce23a426283232d7a2c5caeb8b0302221c2433288070971131600b8a9716560adc4fb82f11486131450e88e909ce04a41de8881051e00243d7879500ea01cc03b807906a6085c003833116060c2cb5e863d0222252458b872b26025cec56a44e7802e2a5c26292b51439131615b89f7052e01d4039803f00ee01e41ce83bf000e0f8c094915c89731a1c9e98aec861700f402182d51d262c7cad58a6685731c3401e80430571005e15582f1007a010c00b8a8314621c342e58acd0573124c262401780121fa400b84e7061602cc4ef923d100a0ae2185c30b002e139c27488050012603cbfb80b3097113a651389e12df254c2273c01709bb00fc01e8041042e4b341e581af2109005e00b83dd061601d4039807700f2001c402821713c20024c0797f70973200c4f8401787ba0c2c00b89e109ba06bc155803f008201dc03c88030d6a12e48a3401787ae0c2c155807700f2005c501812909ce200c35a44e7807e010440191470d2a285a00bc3bd0f261be41928017144e04a444188230d0e556451b401787ae0ef43c9803d002e005402080430e1a139c2628493035e06640c5906c89cf00fc01e804109cd0c2e01f803d00822a4c3cf84e913e6085c18583bd07ae286c09484e7ac760674826430b89d227cc1e58a93007e010496742f189ce178454982ab15064e8450186f70f2600243d7895905a200cc185894d12964fe448188f711d20bc428c8a890e361a2ca2097fb10061f246be841f151a056441a873f10221cf228cd55904961f0cbef868719962664a6689e0861700243d7807700ea01cc03c800700360b543f893ab1d262a341f48a8914920c644b3938b06150bc63c980090f5e1f2ca27868705e113a61ee80b289cf2cac54b84e70b0e2aec2c184e92fa62b52274c5c7152d139e273807700ea01cc03c8007152e2cac3ca84e900121ebc020804327fa2c7c16a97f712962c0c474870b2c221f22274c0b1135d139e03b807500e601e4003803d008642c403b807500e601e40038a97007e00f42ab905c89bb00fc01e8041008641342ab908889a74b1c3f083c713b912e64f7869513e112d65818695163d12be0249438892b0cc4a6b445f8bea3a4a228c68f15e9110e31a93d88833085cb3c440b853a485a204c1d5039a46321fbd0e303a2430202ad40f16650026b988a9b00aa00221f7c03f007a5e0c1d0d0552262063c8904055ae620e84059807705560154a8b43a1ae622a6c1f883a1067600241c7c3f316622a6c03a8079100a2bc42d5980f2f060e3a1d0c9fd065253d21c7c03f007a01048a7914520b60a6c2ea89b307be2cca1b3c0d910f21aea1b0c43726750d6e14f898c868328541558a1c85e3556454442c3a56a0cc4111c7bf017b0fc41bd40098bc62cca003d731000e021c05e8a9b044602f40048007010e0b0c1788a770bfa29ca185c0d90e6e0be417a86e7049637ba179c635121621a4a1442f181b2006cb838d8709ee11443e1955904961a1c35d82f504f20a1414782ff0eae332c5398a0313c2266454685f1064a0efc38a86f314fa1d04697975712290b0e00482c3044702f4003808704465544003808700360bcc11180bd000e021c524860714e5088e05e8007010e5cc454d40bd8012001c04396ad2d5e02f417882230b56271c0fc81e50316006c179c04100864ce422794d70eee4eecaac86d50dce199cac183190d690bc605e8009058703640f58007010e271cb5696af05864eec0c542c38932062a15cc9fd13d617ac4f441118082010c384811084471f142bd97b10f16535a05ec009000e021c01e80432e6202f411182b905860bc4ad582f3061629b456b85ef13962bc2185c03d008656ac2f88607149e272c52942f1948a17c42fe8607145e28b4bd58a228587001c0438009017a088c15c801b2e620bc452285fd0c0e28b45118d8705861142178c007010e002405e82230572006cb9882f12d1e113417986af06160d041ad860714b61a2452e435b96461a2458e4341807e010c1a08a6d163a10dc8b6855725090d0601e80430c0e293c24984c50e1a178c533430b9612181c52b42f18012001c043801b091e37bc1258eeb0d750afe4d985f1133d0ae6b988a2905720afc161c6b52ab10afe00d82bf091e37ba15fc03d00860bcc54f8493098a1c342f18aba85732b0c01e80432b560bcc5258a9f0bea272c5514223817a002400380870082010cb9882ab04462b0c5148abb0e125cac332956f0d0e279455a82b915561acc38d93fd0cde4b1c4cd42b985561c2402080430cca006cb4786a12e0a2022111c007010e02f4004801b044617c42fe860705721cc4125968f0d76036433986d72e265cacbc88a2c85730ae402080430ce61acc15f86650e12288a15cc7012e5619cc3ba82bf149e51dc5114223807a01040219731148a1c24b9586650eea088c35995ab05e651dc56b42238eee535a05ec009000e021c00d96ad2d5e02f41618223093237bc12586bb0dae) (ReplayFast.packedGroup 6 0x200c019834f05e60c2c03a803d00f22cac20a829b100e2a5c2d5980f214d1056019880302220d3c15b89f716561ebc1a18a1d00ea010403c880715da48741f589810012271c2c585a924410d3e019880306160ef42528033069d0bce40182f3077a00cc20a84a5816627da20ac03305e60c2c1a7c33b29490bce08887210066001c00c8041008601dc15b880313ee0bcc5818b2b0e02170433287af0f2e199c12686870ee21ddc1a18a1d06f20e0c1f887cb12564a945738981001256fc8ee8ad486870c94a9642f38066200c15b89f702220c2c13d87210fa21be410b942905e621b447392b3068600fc01e804107ea0fcc8ed913d0342420a1a1c481007a01040219211210a1d643a884a50982290a19fc7d113de2bfc541834906861ebc2aa854f2a310c2e019830b100600f40208911135d0c2e0198803135e2cac019803d00820b044848a1c85831ebc1de8111006654b419283db13ed044608880070066275c1ee80b30223001c01989d70222200c4e74111800e04444df42bf87be5cca088c007136e001c01989d70556273437687150e721e8401f803d008201dc03c82bf13160f7c16282ff13aa1ad408887af0d2a56b405cc34501710afe003803313ae0aac4e682170223001c01989d70556273437687390f4218d43e8803f0082010c03b807913aa1ad43d786952b46192c8a3922b11e6153c19f4033800e105418580330a3204444c584c5136e4b1c4a0893f27f223a415f82c113990afe00394cd0d2a2752088c033061616bc20a871502220c0415f42cd8082010cbb342bf8dde00f402184c71dd613dc3a18915102656f4c244111882a0c2c01985af022225244099849077a14aa088c415061600cc28c87e90222266cac9935b057e0b344ca4111861600cc28c81112a922672088c30b006614642e4899880670c2c2d784150dde00cc08882b7069e12e44c7434f82220c2c20a86ef069e049c50184d30926172450544d386161c44446434f856e178c4f041278786171a088c00702220adc4db4111800e10544dc8657128223dc185803313161bbc38a803d0086044417f874309ee131a088c711007a010477582c880670c2c2d784150dde1c54003803309a6254c4df89b9078e09f4a848941127e4fe443788f7110223a415b89b7064a191c1838309058227340888217299a1a5c1a7812706a50b0600389bf061601040218709058219944ea86870f5e249497c89c28c8f001c02080430e7e50a434397671399134e18585af082a1bbc38a80410086501c18082b713ba134cb398941142a23dc38496b90cc916be3c7879b0f320b045414519807a010414483d52bd10c2e20a86470a3216bc1f586550f361ce43e8800700e600fc02080770cee19744b089df2b76271c4c8832114520c2c18083d1258e1edc29b914b1eae44f449f83f112460cf48a44677898a191a32ec4150c8e14642ef86558082289cc2595bb13c22664329d2c7128630b22d7c647082a001c2f285af12925e2c9a987b71452080c4b0860d0c0a288c95d8a2c8b5f4b0440985ae8a33001c28c4647800e146420a86ef280a0f242e3c3e70c8d14662f289ba89d30f5416244e78f6e171a25cd3cf281510562f285e309ce0adc3298a2713321054003803d008226fc1f389091405105620a80070a321bd44f089bf150612e4544937b12924b0427495bb140514664f0803d00821e7432a85191292204c3f083bd2e6e2b8a32ac7af1525194e2f18a8c8ca30a24b30464784fe3962273c2b709cd19061e388be89cf190437e85e3000e191c4e784e713e2362c390940712720f343d78597142e4a9457387a712f22b444e391dd1559191e3208007007a010c4f092c712724a9454989bf144e1ebca038ae72b56280c4b38a49138e4d6c53946418f221e744f945c78be21fb22e0c701097116be15b80071376277c27492c70b2327fcadd89908a573bac9624519800e00f402197b526a226ec38f95ab137913a61f394c689cf001c4e78041280e4b1c50b984b13e1131601f80412df20f4c96e44b98082010ca2644158e061c144c84413894a1b32185c12913bd0bc64d782ab13450b0602080430e12199a15cc03d008626444d484c709ee3f0200bc7150e7d002655d8a1d272a2602003c2b9002e002403a807300ee01e400382c1128224e49fc92a5275614645444111882a23a413e87af0fa20c9410b94290b22104cc0a887a802f002403a807300ee01e400382c112724a949d5807700ea01cc03c80070222002400b82c112724a9416a893f11d21e443d7830b05e21a1c3e484b92f262a24403980e89730444004807700ea01cc03c8007058224e495282d505e21a1c749893f11d22a0c57a8a5725f24e2c55342c1802e0b0437e81110f221f841de92b50166134a185c07700ea01cc03c8007001204443d787d105aa1fb474982f1151a2c2c3608a5d0d0e1f0c12584952716332c50b8aad11e227c2178c041008655645858af50e021992160c111002e002403a807300ee01e415c899927fa0b0454683bd0e2a1bbc00385968573178c00b413f8e2a1bbcaea4111802e00f40208a93022226b4142831105921c442ef8a3e822301d4039807700f2001c00b86fd15261e6c00487d1007a010c08887e1128224e49fc88f7254a4eac588955904961f0c3438ccb13e6533457f97931b16)) (q (ReplayFast.packedGroup 6 0xaac1a5834905ae495c01e90a107ea06848f842d7807a01041f883f905890b4e27d86f100e601e41018009094214b4155803f0082010c3e7879d05a61f8416b84ad24520d2c8b342d7807e00f402090590696422a169c4fb0de21c8c241807300f2080c00484a10a5a015400a800701be006403b89411272230447b87430e7a1a1c16b84d71e8a10bc29c87bb05a6093487542d789f61bc416e82d7203a14e2160c03d0086131a15fc6e709810ae6180969280130aac10180b30012572c5998b230572288432b80092b962a6c00480072b96276c15c8a2104fe080c59182bf13660c0415582c115e201e403b807500e602cc599893925ca531c1f2898707860c941d5816703f20f8c1f742bf8012572c0598b33057e177457842bfab96002415f8a45016600242f28b32857f00f4021850f091e0c2a15cc0090406572c59180b316660aac15c82bf15e20b044d985190bb22912160c0b300122ccc377800713b61c64963967312822c1c47b87430e7e140434382cd14890ae6004800713b60bfc18082b913650afe00495cb007a010c15f8e2114890afe00482032b962c8c15582bf2b7600241018b2301662ccc37787cf000e276c38c82ab00e600f40218077064226cc1e6827b258e3fac91f90930826250215fc0b300122ccc00389db07aa194c4d942b9807a010427442ab801227f43ff89eb016627dc2ea89e084071ff402ac00901660152019c03308a10446198838081671fec05940b98d2a2b6a059c00901660f741c740b3855600245838b310f26200c59186950dda001c4ed871900ee01e435a803f016627f408889b3057e0bfc1fc873f122e239c32580b924b20d2c8aa4111800e01cc0208077052e0c0410b8321243102be05791092216133488340338d2a1a2c58540098012080c01982b713e60f7c38796610512286c1e081110012080c01983df0e1e59841448a1b07ce0aac57f82f31b161bb436f82792e660bfc15b89f30e420d0c48f87ad0f6a225ca518b10840700cc4d6811105e6080c01983011b15080e15b803313e600cc4d682f3001200cc1018073000e01dc1908041042e12ac19f420385562bfa019c00905820f5c019870f0ca100ce019800905820f5c03b82f300f20aac35a87af056e0444390800700e6010419082030572268c4f782f1067f0f2c90842f1858200240888721056e1ebc03b82f300f20aac35a83d7006601cc003832104060ae44f78797134600fc02182f122963fac19f923e85e300fc01e829f0696414215cc03d00821e4c3768695243256b484d9249068a0d6a101c2f300120f5c15b82028067002416083d705e60adc17f82bf0066080e4f889a900120aac17984dd15f100ce00482ff057e0b041eb807705e601e415586b5056e0444019800706020bc44c686350dda1a5495f94df04f2059c1a083eb12be080c0be899b133a1b0c953848512260ae21a0c6950f261ebc02080432d2e49941a29226858301dc179807900120aac35a87af056e0444019803f00820d0416082ff06020afc178898f131a1e4c34a83e706865a541a28347228d0d063d782f30222285c20a89f08583002415587af056e044401982c107be0d3c1a089ef082b0f041a1434f80ee0bcc03c800905561ad43d781110e4200fc3c986ed0d2a2f8c39f95ad07ce245c4ee88e70172192a160c2f3022200cc003807300ee0c8416082f13032263a160c07705e601e400482ab0d6a044401982c1068227bc1f3865e8583010434a8be324320f9c10b89dc80130adc01989f7094a0024179800700e6010403b82c1135e0c8425594a524210b060198b2b094a0bcc58f81110e4200f40208043069e1054b018b03129a1c2c47b86650d0e1cfc3a286f109ee56ec5218a1d09820b04b9b434f80660d3a255c03d0082420c01f913d07ea06848ed44a5801200cc1798b1f02221c8417f8301135e5ccc1de83d5143a0f9c13f832506861fbc3ae887d094a0d4a004c03305e62c7c088800700e600fc020804300ee002417f832107e60fe41b489f716561ebc3cb841516061c2c33296610d0e0a2450e83e706860d14b4a441580662f8c1a7c3e72b762872185c7110981002601982f3163e044401f803d00120c044d7973307ea0f5450e83e728250026185803305e62c7c088872116561ebc1a78915122621ac952960315ce0f9c4c082b7143a00244fb95bb23ba26bc56a8c2d2f1a290a1a7c41500660bcc58f81110e421cfc1a784b4882b00cc1798b1f0de21bcc52189af2e6614641608a1c869f1cfc3a18687059a12ac521430b80660bcc58f8111007e00f4020830b069e0fcc1fc836913ee0d2c1a4909c869f00cc01e834f060226bcb9983d507b60fc450e89f707ce0d2484f434f806600fc01e8041069e0b1484989af078a529450e96f925b90d3e019803d07e242441a482b713ed0c2e01982f3163e0444019803f007a0c2c82a834f143a13144fb94a5068a26bc82983f92e650d3e01e803f07ce415a185c033007e00f41f9905120ae0c041f389af07aa2872179c1110066001c01f803d003201dc18582f310060adc4fb834f0536085c58185c1152e0934094904f05b2415a1a7c80300661054088834f056e27dc59587af0686287403a803f007a010403c880707ea2bb447c83eb130200244e3858b0b52451484681a123bd12960948a96882b) (q (ReplayFast.packedGroup 6 0x21b467887830e82126ca3a84f508fa040c04f89470e8e1c240a9486daa561d042c0441f80965d9420f486386025c0a42bc0bf01820094a694853812e060a41cc93126c24d6a417c8051652178c548482987921132411c82915be208c4028b149053175c54348238bc62a1a003c007189d0ee600383b886af001c1ab4811800e4b623fbc0071b39108600384208f77001ca9a47ab800e4b9a3d0c007274d16f600385bc8f3f001cb664799800e5d1a292c0070a491e3e00392f2865f001c197475d800e4bd232dc0070cb51d5e00393988ea7001c978474f800e581a3a6c0072c1d1d1600395048e83001ca194735800e500218ec00706391036003840c8e3b001c9be46f9800e4db237bc00726bd1b0e00389368063001c0184087800e021a357c7dd0fb6061a352c14d27c91a865fc83c9182d10fe003843e8d2f1cd4396824c885b001c23d93b48853052c09d4227810a12dcb4d8227085903a6074822981020214098943b005a08a421442ab84b20aaa33ec32b296519ee30893e28cef1c54ab1465f8bc652da32ed6f92da90b7e05182de808713ec02146558fba51fa329c5c52fc119463f48f5c819f0c5c06746478f3a35322f4c48f306913163d184c4896b1e4c25a40dd820603722ecc45910c5107e128841e8b831efc7f645438a8627b22d7c7152de9039e07396508b235be4a45456fadf2491a1b5d6f906d50dc6b7c837086db5be41b6454fadf21eaa002c049000914e60f095de862b0c5412182f48a575be4acf4519adf2327227cd6f92a4913a63d8939685d71ca417544ddb01e49a226bc7cf1d19134e1f58c32898b0c945af44c18f46538a25cc7b72c2d12d63d79696895737ac12e4275800e11fc13a93d4880f101c9ff44a585664c72242c81325820c94acc86bf0749114600381810dba1264bcd444d82d22512209cb1b0baa2a2a1f7c5d70bba2a621c7c9730bae25a21bec2d5281a56821b7c06d00a601c43b8877511090d6e36786d509dd0d4e1ec9238869f055c0aa87cc869b15942d14341a352133c8d5433f838e070c866432180a6013c90590e3099e481a185c61f24150bcea3b95db09265524a1893bd08de11c498884c70c621c4441d42f18a1e502427994f12abd0b7e003829325250b5eb7c836e85a70b4cc07876b0b0a2eb2169cb971726162c5cf42cd800e54d42bf42c189923d745c585e917790ade0038d9885570a6cb1b800d043503360dc813c802b005476685cf1be100562f28014801f20bc45a80cd001e10e206ec4e501b90a9e03f807d0d65080e1bb94bf06f505ce3d787b51d8502ce3c8879b1c9902be3c8879d26ed01e65ca85e3177501de303860d174901d60af817280e71bb43d9858b27f5015638b88f7118213ec2b7404389061c5c26a40418de609ec18082a0807f399c10b87a10df20c9413e83bf007e533444188f311f64b9443883ab032a0a9a01fc03f1cce1be414b8e7b073a300c1df827d064a085c3d086f9128224fc49c886f11024b941538353032a0eaa01fc8032b4d00f6014802d031500ce0a6813c80371cac00cc28f05ed00562e88dce800f0adc0034009a1ca0b6c8f14007802a0154004820300e600f402180790ffe14c400384c71475001e03980790012080c02a87ff0a62005401e8043000e131c51f4007803201cc03c8009040601543ff8531002a001c03a8041008601dc057803f0d0e1a5400d89bb145e28c427e86650b56289c385980f06422644180924e803701543ff8019015e00fc343807300f200241018531007a006c021957d059a00cc3dd97c1089902be03980790012080c29880b3000e01d402086ef0de6275c57689af09fa0b5c54b85ab301e48b201fc01900aa1ffc00a82ab016600fc5218a2f27ea245440992c70cae164201fc07300f2002410180550ffe14c4160401980e601e4004820300aa1ffc2988015007a010c2638a22802b015400480b3002a299c3ff85d914a5005600a8007016617944eb401585a60154101801509f613e43ff8ae4802b01cc101800700ee0064190807900121284296801501be00f401f82f3053602bc822403f8dfe09ec0398203000e01dc00c83210e46120c03c8009094214b415580b3007e01047fc914d24263fd41a6834b121a0df448a89410e861f8458f42d38032080c05989a905a626ba057c03d212a0b74855401985be0bc400c807300f2080c00484a10a5a015400a800701be00f400d8043290e113c05784a9208e1334821401980aa00240038019003601dc03c84d1099e0b84a43824d089e48da178c2df007a010c17884d1215a12a493b42f1802a01cc003800901be00f402190ff0952410216fc203055601cc03c8009094214b400a800701be00fc17982df21760d2c1a490fb07e243d216fc2f105e6080c0598b1f0df60aac3e7807300f20024250852d019225e418582dd05be0cfc29c89392b32173450b96ef15a10cfe155803f1ec23fd41a583f3201d0c2e10180b3163e1bec03980790012128429682ab2ce2285c1e783d524cd0bce101807300f20024250852d007a01040219229095a422a178c07300f2080c00484a10a5a005400380df008213ec16b8fd51fae439c91286f105ba0b7c9b1853912250b5e00a8073000e002406f82ab007e00f402082d721760bc4162915907f20d148a942f187e6458416e914c85af) (ReplayFast.packedGroup 6 0x44ea4c6c98d131e430c8ca4a1d96ae2d2c2ef8b4e9437505450d81c9038a069485a4a1bae3606bcb8e4a198bca178c5bb417982f20cdc01844b3836227fc0cc91b4824755a425940b5816a048c157c711055e1ba250bcb6316720f1c5ad4a15834a064c0d49048812b013cac280950245107e0d781b120dd0806100841e801b03ac0064a0ba0f606cc8fc4a0380525b5a0c6c191031a457a4f2ca0313ca44d2502c47b0a65280e0d28193224927fe0d281ab032644824fec2ed06ed27de2ea85bf177527ceb4c9366801b052c00642bf8dae0afa4efc1ab13bd27c60cf81b320d527be0d581a9214926e64dc81a9034a41424dfc6d10dc212f21b4c36906d9234e88f873b137d0da6469836893db0ca41b649ebabe608241bc49e9850e1fda091c7890f0e048a4f2c199237127863ff85a091230214448497180fe01ec2d348918102169a34bc2050d2d0e8644883a112e25e9c88e49df8352064c83749dd835e41ea4c0c1a51301276e0d49058937326e489749d78aea02ea4eac9d5035606948af49d5a3fe06c489d49d18daa52624e6c6cf3019272e4e689cb036206cc82549cf8f2e2484b3449cd835606940d49054939741dc0d79130938f1a543478ddc937f26fc4e1c1a5032644aa4dfc999033246fa229c47108a526f60d281a920bd26ee19482d6937306bc83a49b7835e42024dac6ed0f2656d46ea49b38e2a3fc24d7d731133d0d2e59d83c316890d1e4ba876a868b0d141a591590692487a1a2c34b068e0d148a149ad8dde1bcc76e49ab8dde571c4d249a99df25c3477849a58f3a61221a5d21b22a60d2c92b499da85a11fc4ce40f781ee26924d3c71d09d503de07a80f6934b03dc07c80f120f5268e8f391ed03ba460a1fbc9a317961a3c5e441bb83760fda4d1c695179d267e3df82028247048c37b499d8d661aac138979e9333266489a499b8372070c0e291d2933344bc39d913a84cf01441338086932b43cc0e190c4932718743129252871b098c1c64991a2fa070c8e8496f88c210720ddc1bb12de071c0e190be81ef264407780f72129264683a80f323d1263e0e081c521e103f602780fd010d26061ae89812169263686b918303b647b24c5c6ef0f224d62488c91118091a963988684865f0144197437180921a92197c32f006208141b84987838241a21aec1c1038e4462026c04d06b90e36235838c9303070c85c4833906626047df86151f91260630b8623206125f601d946091131e143bc837a910f0e5c1ab48338ef21e14a5a45ed809203e4a1c45d98bda608a0a8c55b099e054441985d88f1b41fc8de819b23f90d66b7c83590f19086612d9657110e222441f8855043204ea4bcccdf1a3e0f9c63049778ce6395a448c3a1034e22424bacd8b0a0213f46d54973a53e5a3ca18802f2d9d25c60cb819b20950e868a083a092df45ec8db81c121a1003616d800c83770fdc0dd81b9037e43321fbc96f03760fda4b7d0cf22ee076c8de496d80fa080a340c68129d50e961e3827d0dfa5fcc1d2496b8d1e5742003c0070ca91a062208249010e1a0413b8378856f058408682b68e170a1431e870b0dd1259ebe487448c8309f432049638dfa3a42103c207045913be37086d909dd0be604e80a305f1258623e953292bf1184bb5850888131f3ca4e41bb837610224aec08115b91246439849092b75234961985292b34cfc5ba4957a45e0d2492f49118a022442473d8390315179e2f388e7178e3a542ff8eb692ab255482e819920e525560ce81af2251254e9bd8e54928b01441bb41ebabba07ac0f280ff010d24de961978a924b014413580868ca31844328451b835a069c89c45158a36145404348e791ce5ef45d948e78c0a5fd2205d22308160a6414f90988817102c84748b9917241e48fb81ad226522e647381a31171244627d8c12921742a48ae81a123f9242614d90a6807f3444614803f1add179e2f385f90be617b474445e792122ef42f38bb0921317c42f58ba49203382c2fc85f50be22e1a33dd3e70cf5194632885eb0bf22e2247dd6ad2d5e062a47cd17f0382434a33dcfb90cf63ada47acc5b07d62d6a478c3e707d22d3a195d6f906560f648b547f18f6e182c3f848db91e2201446d48f19892178c61048e79886455a46dc8db187d224e1f4889291b7175c61048d3865a08ba461c6892999157e3d9934311d25304336855f0f910ce619c8175076922fe3ca948091771e4c47388e90c961f2c107838306d522e689981a720ad1b9eadd83d7100648e437387fb1172399c73a8c292b4e0f2c56d92b5194d22e640287fb0bae5ac2459c27b11b51b9e3fd86e72dca3442373c6e7100a1fec2e996b08dcf1fec37396e519ed1b9e3fd94ad100a34dc2eb8d108107020ca4742479bde1b9c38e82470d7522763428b1291330c9422142fd84960bf244bc71b0e2a333a212c28723850e4625b8424855b042415680990721223601a80f12735222e3d785eb0fd912161e18484910b150467848838b165fda228c28f274a016422848438bae19ca33ec3d30cf918ce194836a801b094c421882d0196002c006863285fb1cbca88844701b20bf4148887d8f76535a43dc3e729c921de0b78eb290eb1c6cbee4871ab020bc2436c1592d0d1d1eb4f92e301aa1eea24dd8390f75054e28e9626813f1f0c397868526f2112ca67824904d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x266257fc5dd0ec92bee084953c95f31484404407f80fe567257ac24b06ed0a7eb7c954a853b1eecac342998532425c14f921485330a7414c908c95e30c046534aed8c26185c901438d82b20e32572cae50b1e16146584ae59946162c64b461f835606cc30f907c95c705fc3ab92c48e971d2caf845218a420c2a56cc39307fd148657185210a4e2b62571c80315bf176c2eb8add8bba36f256cc3992bc52b5e1e383cd19b92b566f885d31ced0e661cc8397010d2b4e1e88be895a32b445b983eb18f12b461f4981e959f1ebcacd87ca855b1f6c2da830b0dba0ab4aab4acd998a31e2564d5a9139522663ea889895874814310927e957760ec7218aab8b16161473c47898fb612644f487888c2b0a34bbe43a5a582204c1d2430b8c2a0c2a551caab15452a9e5538ab58c42188c93942ad855a2742556c11901490c2e556830b24192abe3ed84992ec21ca42da81210149185630986170c2a4822556c6210c464a5a555c6130c2e47ea553d1fb0c3e47e2551d1fd0c4249d2549c76b011e5ac42d88d651526396a54fc623220207048cf49afa1c607648c647898e0a4dfa371cb7f0ba62e7a1dcc6e30f120ee49c2409bab1e02fca9c809b09e12146a0a883714751cb6356872d135d0c3e18780f510a12a6e2ee85c51d910836013820d01bd12b612e84ad094e3c9a54bc5f907d24e3c96194da9527171c64d4a9184fa205a27ac72909e92a3607a80ef21310986130825f24c52a2e12e846508b240aa544cd9b1a7e0d0c6694a578f2e1e54687450ba766142a510c04f00a613ca50ac2490061126e24d837a93cb1e7468449c38fa21ed4a2a93aa933b147404348ab8e065ee242ed2c310f51a6e013869a8ecb175c73946ff8e3e1bfc13e938f29924ecc3b2943e80130fcc004466783aa437222dd2db01cd0eee22d83ba8b6f1dac0478db28803100422c843c84134ea45eb40cd822e033208fc7092e5102663c8946a8013002437093bb023e0fd4004801307ba0f5ca798187013218fc39c863d0d560fdc4e18fca8013002408f873907ea5f944048a150fca0f7c1ee83d711564aec2a087392d565c5ca7985b7106e5e5cb9c899d2a9e5d2451080810cce082442e499d8e725c5c4f248d38f760dea004c0090ff6004a160c08f0ed50026004811f07ea1ce440483dd07ae061c04cd4f313ba295c0dd40098132002423f87392a9e0204a4386b282471dac0478b968133002408f83f50e72202450a87d70fca0f7c1ee83d7030e11fc39c954f2d565d24a7980810d66026439793792be6199c4ee94790246030204cc0b51475002608f800901321f643de80752d560fd44f288d3030e0f5441b409987ea1ce440483dd07ae53cc0c388d28013002408f83f508f61ce42d597492d565c5c040815f01061c24359848f0e5e5b1c40487d707ae02640c389dc8013002408f83f508f61ce42d5971702be5b1c40483df07ae061c0dd958f13b902d61608b8b0ca22e42004c7392e2e11ec2d58083091e533c0af806d01025aac08f83f50bb21f5c3f183df07ae061c88f80b513ba1cdca78961925ee298c4ce802707ee09344e18008950f5c7cb90417982ea05e20a9c72902a5218e3798862819b052406640778c0201da128c2512a192a0e0a3957e944704145114a7d8f7e53821c8c47507211a6612894a08d2f1ca434c454384ca1a5a24bc4970a8529de38c94a293ef0fa4a33496d8f264dd2295c7b10a551e863ed87a0926f0fa449b412b845a04aa2ecc5d9178a2ecc2e48b968bb327dc5ca85c317410abe5c586510bb1026604c82ae926f24dc1d3411f87e225b408f8a8292db25b41fa811f03c70f7cac781e292db29dc08f93291b9625b41ee94f294ef29f44b684c708ee29da53eca7d12d92a0e994801294fb11ec53bc15f0b5525b61fa89dd023f29dc04e811f0f7a2334a54948712da037a08fc739142a29dc04e804f10121f5c1eb811f0a825a643a68810823f02740c5811f269129de1fa81e894e717142ed85d71b6129b63bb9348875f0ebc9a44a67a0c606bc88a4a6394c617142eb8c9894c732dc2e58c9a8d1b329c2f88c96816b277405a94792aca1a34b2542af855e4bda52fc48f0ae9286650c8b810bc22e824dbc9b70bc617446fc4a5d88d21a7a52dd5a50c95289e8fe81b12271271e4e38a2694af54bcb3196b72b1e123c5df4a37a6a64d5c00b485190a207c2519ca37147e28ccac24a53ad6e3624ac74a4f8d9e1b5c17b4a4b98120c046404a49a41e47b439d920a948b1eecbca4a438bba17146604a3f947e064c0d49072947f46f40ce907e93ff27fc0cf81ab237927fe8fe8193239912ce51f84b313fe067c88e4a3f896627fc8984a3da2a245d439d9170947728ec8de8199227128ee0c981a5225128deb248fc694673f240c98fa6941706ac0c98f9686b7123c1ad84bc93df27bc5054a31a63a272a50ac7e310111d3e3a78fca93bb28544ee906b035e44724eec19d0332412a4edc9db13ba44d24f2c9b9131e1cec4f289db834a276a4f2c9b9131e1cec4ee899891a7234c4f24a2fab2e1d0a49ac6ed0de6236a097c12f06f50ce619c95fd0265107e0cc841e8417009c1058934945b435416d91c09453040ca284a27acce3782511d6392af1288623f95eb0d5501e603c85cb0ba22e824decd8d078234d24dbce050b96386a4c7c9bd136e) (ReplayFast.packedGroup 6 0xc663b5808f04420c64bb89816863308843b5808f1aca395c71b8e5b07921e44c248941120623dcc16876b0f66023c2d88e57290e3954389868f1a2a19b439e8dfb085e13dc24c96f0858f1d347094221858e08843738318858f0b1c4018318858f088418c9233058d25deafd8380858f25dc571831904420b1c1eb8c0b0ed619cc72992b51a12307c34a8a6307962b6a24ec6952999016624f849d00b12b8e1108319112705f4a6f405980b200c218cc2212dde004a163d5bb04432b8c11083190ed65ac433988931c6e39141638b17100625da58bc16f2d6219cc3b58b1705aa326c4a485cf163a4b046d98c1f295a0f1413e94831a112c8e39880558de2015258fc4fb1e11088618c880306321dac0478e3711265ac43ea8977162e326c58e8c1f078a09f411094ad163e342416a83250f2e252c4a492c10756059c96b97612f0e14d4a608e5484430c643b5808f2d6238dc4bb8893162e326c58e8c1f04fa0f142d08db3016208846848325163e0b544a6894910de4b0495e83ab041e085c0b38e532ec25e1c9a78dfb1caa1a1c41c4b1f9c6e2a0430387f72d3237ec01582fd048d08863b5808f2d620f741c9832904424c8c42b87c306ee41948538e55046e15942b18670963b023c6ab97df1bf62be472a4b17ad621dac04783e72c06253448184151a120e4c99187c306ee2c56bd48e5491bf0c943cb88de96271f0c4f548df8faa237a574c16f15d12be6347883891cb1c0ca0c88e50d2d0c6618c8ae39b1e19cc6b244098f6e500c37a8941127e575448188e915f10c6618c8eed0ce6396a1d6c7c30496332a18cd6b116260f24404876b0ce6224c3c8840906522b8c5408e551c6e16c438d95d50c0e37ec18c80d91d5e0c5497183ac95c71e44bc9824b2d7a34844968813162910263b58791112619cc58983c910122c5c6848e551c6e16c431b871b0ba21f8420495d51c8a24fc29a92b915c52c5e3c887c32f26092c3528d2105fa2c5449c92a51c6e4d6c6fd4b15a8061f8437e88da95f31a2c57c982096270f245494b118d1e262a21ac7c904a6056419284352c012c2e37787910e2a6124aea8941127e240c474868f12322be62b087c893cb1e6c4f24ae38c0e37ec67d97891c3d247eb528acb0492111c3d5490b890e50f2449c7af1125068e0d18191032e44ea0d1d12b034646fa0c6d1cf031a47fa42ec3e710ba247a43dc87b25860ab228dc90b0a3641fc0d1905c94bf0fcc25949fd807a126a06fc09d020227f406f449bade6126a501c477092615d2170c2dd05c248d21adc35b1406297a441c7db0daa1b7424997088a2f220c28b920495931b448db81dd22ed163e4a288d288e711ccb4589248a0f141c2c79798955f09bc1bb4aa79c06162c6fb497592ea163c2c58e3d09fa37da4c8c9910b1e161468d49919a0a162c686436b86d646ec90181cf23151c2e4c88987039e4332354c70b050a584a353c6a90d4e021a50bc47528e126460e9898686970d2c50b48838a2e220a4c3d10523a607348d148f988f224920dec8f9037a2f0a28bc517133645fc0e5917a8ee71b5c36f875a8da307440eb91888a2f06f40dc91a286d746844c8434b86960efc1e68b72843f0d7485e412381061dcc36887e700263c8c041c083043e1dac047836b058e1dac047923d02465ac471b87f70c0e00ac6fd976125721dd46998e7102622b221b5c083043e200c91c8af8843f087c2d2801315c6087a197d07f130e411a196d10523460704902421f8106087c00985b90926185a10fc21f00250b1e71b8e5d0bfa3912110c39306d9087e0418517043e2a9c3fb861710121854549421f8a2e05dc0bd87f72d3208841969675043e0cbcb8c836a8443145c041880903161fdc143831f0e0a0b1c110969115252a463ce8a908a2f20240b38083155e145c091c76b2d62048c047860b1c6d2abe5578b0b0ed65ac4091808f1cb635941f48cc8955f1c145574b0b92023a545e386091c4d2be63b5808f2d6225dc2d88ac31ca52bb634a851895871e4c34a871505aa547c4a6838311ee4da41ff4aa7954e0f441e48bfa954f31141e28d8c8a2f1dac0478516954741dc0ce91b4944f1a1c56749ff826a12ca4f7c393043e18ca4dec3931c4a18ca4aec95d07fd26761af83fe921359044e548938f663a520c5c18b0bc626f230bc4ed1bb2178472d45179cb6359460f83c70a2e2e5a309c6170c260f349f846179a6a338c1e38bee8c2731141df8d8c8a2f396c6b288931cb9062e72d8d6507863422041c083154627fc30b8613033e46ea041c0831546062c0d985168317185c30981b320f9020e185808303162a8c0d58aa3144e184c0d8913686ff04241bf953889bb1374726429985324884484924486ff51e41bf4883a37a073c8c6418b8232025cb7d818b28f6590235dd0e9231e07048f04521abe6081c35d4517a0fe188485943ad8a2e2672156c3e70759020e290808315f248e496a85d70bb636bc6dd8db51b7236fc2f888828107020c156830b2df65c644e542ad95f2020c738870f0eea0fe4156461f95da2b0a041c08316160ffc553931d0c3e27ba586cbf117fa0f2c6724b0b95f239c4425c771111d020e57c83ff0a42212c0418a3090972be42908b09109639c2041d5432c8252b40414b09892612642944b0787823572581c5dd0bae32924ccc1b10356)) (q (ReplayFast.packedGroup 6 0x10c0678a8924020f244d980fb05e6109421ac5e31c7d109637787910d1e612449c92a52756250447b89030f6a19b42668fc085e7178c6fb40fb8bc638ea021c0cf008603ec7838e331e163c3433a8e7a81f7033c021982501f6357c6b38da10cea35ba0abc6ef0ba22b6c76740fb82ae0f2407d830f05e62502187c3c90bc661243c88e7885e7240c68a973c82af178c73740fb8dde26cc3e78e2b14de29ac71887b90f221a3c4c587e1128224fc48188f711d2157cbb6866d0e7a10d4bb44043819e0c3c0218d8b1c5a3bfc21b860726b6252c467945f1ce5010e18780cf008635746b38af91b3d010e067830f00864f1407d815726b620e44a4868f26e225b476641579d8a3c0c4b6852f05a903ee71782d5129a252c4a4890326e253dc363823701bf0e4c1bb40438442033c18789b308aa037c0fc84370c0e1edc0db935b107219c44a6894b0d0e26a434786930d22012c11b886f1182233c4178b2f008637c4a3b879905e61c2473b87750f1610949038663267631540d58157109e083c13e97a481bf26cc22a86071e060b544a588e9119e253c4118b190f6e07e42b0833b072639b429b945f25f25c0421889a904c64efc0f481e52aa65a1c061958f01be313427f8a8d061202b407d456183f2181c16a894b0f6e1f4469d83250f2e39b429b812912463d94b2081e488ab38bc714868f0ad6158416a894b11d211522b0c6370d1e1edc3e885670ac2166c68183931c0a1e546eb945a8b370c944e7456b8d1e1edc33689031266115697c8e04861f033c18784551b16174470b8ec10c0e4d6c21b894b119e517c7254455936615ac6b3845516bd15ae37787b7079217441a78607016657521a7c7b71c322c2c70a430f819e0c3c6b3834f1ab21e9c6c5935b086e252c467945f1ad10d3e6b3834f08ab20e4347888e869f359c3db8d5b16160ef41e88b1d0d4228044f787f6861f1edc0db83c90ad6362c3c88b5b0e3e181c9ad859712961bf447485e32d321154734843724e20fcc1fa83f1249a481c92d834f061d15ae1e482210f6e26cc37789f50c0e4d6c2cb95d5129a252c41787610f36240c467969908aa39ac21b88392ebe15ac2b892710d261a441f9814d07ea49342cd80f5240d27d61e487b713ea2c2c2f18e0293eb178c6ff40cf8442033c4fa8a4f1d5617447444a4f949e2c967438b238b963902527ca4f15d317447414a4f949e17446b84a4f8dde0f242e389f90e2a1f0caac824b0d0e174474287af0f22262c3f082ff127e332cbef8a4f11d22cc4c08897293f3174465449f593ea3aac2f18e4293eb27d43e18abf03f227e4a6e8e4093eb48044fa8a898bc635824fcd4770f320bcc3c58d33048209241bc85252dc21a0a4fac3c90dde171c2f19787192d033e067822092db17ec57449219a52105466048df9292204c4e0488f8bc635aa37ac53f02de17ec46f8ae88d7f191c37a40cf9666033a34ecd2d07fd033e067869d1c66368cae78d471e163c34a83932f1cf61ecc2e58ed10b0e14dc38b83250faa25b477e888f112a245c49097e90756336413c86bf2759248673d81672bb617846fa488f8b0e14dc465888111d21564c1f92f90bc2104410786872ece37d234ec0cf0d3a35746cd8ce91ada367c30387c31dc60b540948d95129623a4bf197010d9e0e0c447967a90bb350c66a87a38782217234ec7b7019e1f0c592860726b6252c4a4937115d21e8c490869d292e2a2473987312fc524863db8d291c9e1054bf1873119811a769ad894b11d2233c30387c303f2248468789f513f25f8c2b6945f2e024be4398814b08621a74bd980e52d0d248652b935b12924b044a686070f861edc3e881f907820c9420a8b8b124214d429b9477194a2c8c6de4b8b8d923f140c983aa8f471edc3e88e771a8614dc1e083250f4610544918cd5202e5f7c1f14b258f6e1f447028d031c5e04a41e08325164a5a3caac97df005a1a1c1f181351eb626825bac8e90f2e1bb434a933d08851b1e3db87d11a06386c7178797064a14fc0b786c6819f2ccc0674b6d8ba2178c6b14b5f9aa617246aa4b338f863fb2351cc372aa63aea067c0cf0d4622662f18d6e8d47033c351982511322bd62f18d1091330f24057984912724b9449f88e9128223dc37781f9064a22642f1871703f239e43d98af52fbe4eb4c0886d712e52bd665397e913ff059c0f248998792612449f88e9128223dc37785e30e2e39e473387b30d2a318a351c5e31c0d033e06786a3079e1bd62f18cdc8d471edc05786a30e3e181caea86ef1b251a8e2f18d52819f1edc0fc83c90ba2033c5a58b332d1e5f7c016803d07c627fa067c3c90f6e1bd40678d8b16b61c7c30385970dfa178c6118d0b2fbe105465040cf83f25bcc1e487b7015e1bbc38a98490b8e57544a0860711ee2264b479559253e5f7c01486870d460bcc7e080bf15ea13dc06783989133178c64546f5879222646c586f516b7178c70046f587921c7c30385970dea178c73048998f6e02bc37787153092171caea893f0c0e2cc46458c9118ba14dc44c4b4b879210542e386ef1a492cce65e8c8d197e1bbc38a86070b2d2cc6b5f8af496571c7c30395d4964b38cca968c92963b0f3c1e48cda962f0f3c571c3c919c12b6e68a95c927bd0c663b5808f1935088618c87fb0441298ead593310d2d0c6618c87fd0441) (q (ReplayFast.packedGroup 6 0x5474208858702521562021c7150dde191c2cb8d26802b088401395bb100e0054a39949f2bfa2df413c816709d6055c29f80430672121c2fd85b311c2238c47b894f26b617447858c5919b2388c6fa433986720f44716834f1c650ce660a834f1831010e260834f0ac2174462c80431be9055e0ab8339076e4d6c76883d118790ede4a688f7076e30ec6608dd11c463b221dbc3d10bca302219cce1b07a230420abc66d0b5e15ac22a89ad0f6e3b84303935b2baa165c4a6875f09ae373a00ac221004e56ec40381f90a8e0a5400a83b707420ce40ae895c802b07e4add88a30b7a201c1de8015099614949d284cc802b0fc41f983bd03f2228c2de880702ae109400a85d10b9e37b200ac71523ba17444a689030b9e00546d68d152bde37a20abc66d135a055c338977b0acd19d668e83cb185d10962e88424869f1c541a746719da217946e9404380863362336cd8b186e3b247658e170f661e4437e8b2a8ad7330c70e8dd3008630f22b3c455135a1edc38a8ee10c0e165caea879d1a4d151e013822103f256ecad4817d09d65904a0a85470bfa17ec2b0c5d11c65151e2a386071ba6178472845479b4e17846fc44eb89d6132a292c5d11d4513ae2e885cf1b9113362e88e0f196637240218c2e89973a1c2f28dc0898317447168f0b0e3e0d3e29f91dd0bfa242c77041579366055c3dc843282af26cc21981571da2386c58f8dd082af0d3c0ab8e1c869f2c2c1a78b1f1b9d115661d8cc11c36010c6e844339c2a3b0c7638d231d8a181cbb143a9882a32621ccc6f3060209ec15242419292067c46e4027804e201411041f58d2a26d2050cd111cf2394470383c10141033e31b89c281431ecc37a404389f622ca013c0432b96028406782210086368c0fa82411af20e646b38d6d143e367c3478677004e36021ccca1f0e5e0bf2120c8071b3507d66b685e11aa1033e02195cb019d03560ce91ca819f010c06782f30441033e0218221019e143c05081f5044207e41108043019e5d8495c969902ee05ec3be8d332de600c41208514819f08840fc82210086028406a81f50732033c1add55f098e4cc4a0440cf83ea0e64318897111220d6c23b814f01fa5b9c067965904990d6e529835a8733288439781f505fb5c4ca0485e90455035611081f90086088406a8630856b3c34783868f1e150a764d4970e81a3034427540d581aa0ad4510802712e25d8495c953d2cfe1e2c3be80bd1395035624c8a210e5e1f0ca3295f509d6059406a8447053a08e215ad7612d320784b6b84f285530f041e28bf284731eac361422b88820e6411c41f588aa10cc0fc8015100e07d4212941b283e0f9c0b7827f05fa4d441c98949258221dc1d483bd0b9e0ffc3198ded181e08ac15482b529a2378a0faced11d923b140b98dd103ea0f9c378868f06760e4c51b82ff06021a72219c43308ab33042e78c868867005459981f505fa10962e78df485fb1ebc20a85cf19e907d67688e871a521edc20a40a18086572c05040cf83ea0792050c0cf014222640508d9301420bf2187c7af0f6e35da17ec221008607e417e96f305e60c3c5b643678f361e446b5430f9ace009c1b3830f15110d9e6b381f9077a0f3c21283670d7d10961c983ff0c6609b4bb7837686cf24fc474894111ee1bbc0578c4119cd0c3e3da8b0b2f090bf611081f90dde010c599830f0ba21afc58b894111ee0bf2187c22100862ccc05781f90dde61244a088f716da0bf639787c32de612640f2891f0d0e3f0427b84eb2bea0346220823901a20e6207dc7c301f5079e389868f2eda19b411b842f06cd0286110804303f25bcc0f380a105fa009c2f185d11ca10bf62f185e51b7d028611082fd2402088417e83c90dde171c05082f3061d028605084098bc6325a17ec1f92de60bf40508027081210942f18ca0884b0f242e385e317190bf617982fc88130f2437785c70f6e07e4b7980a1004e5e1458585e3193d0c3e17e8ae907921bbc2e389f885fb225c1e487b70ba20bf46c58ec1197a1e4420489630d462d2a17ec6ef0b8e091a179c1f91d69091e3db8cbb161632fa0f3c1f91666079cc128af5061e24e497287c301f60f2419289ff2fd2178c65341e796661f0c07d81f92de60f2405782f324021bbc38a98490b8e24fc64b8c611102172c19284c119520e0c24c8247088e08e40f395890f550bce59987c301f607e4b7987b70ba20bcc17e85e5197a009c64142fd8bc6105468542f38ba21edc3e180fb07921bbc38a85c705e6178c64c42f3879202bcc24893f11d21f0c07d872f2de60bcc62f8c6525f25c0434383830cfe247c11c81e685e712641e49849127e23a43e180fb2de6091c223874705e605ec48f85e30d0e19e465187cb07062912179c72f0f865bcca9481e70f16152406a80d10d0200c2140c7af0829091e3978acb09d61a1c27b89aa8473034406a87c3088e11043a38a45048a021a07dc6a505f9028695c878b0a92151c05094d7048d033e40382208087088440382210ffe033c02180fb1d4a3aac6bd8ac1158a384475089b307923aa431b87cf0dde1e4434787b13092262c4a0893f120623dc474976d0cda1cf4bb487c904a610cc27f84cb02b2206c366886504fe0a0411c40fb8086088407d8b251c822afca6e80278f32009ca3b877d03f234cc12085250c6225c450185a681f7) (ReplayFast.packedGroup 6 0x12640f587888087122c068848f023e103c0218bbf09ba56ec28ac5150b8a344a28ac5c509d335c465482811d0913762478bbf2b760e661cc83a98b8a175c68343998f6e175c2e282b58752358a11cc4dd1c9a37547234043881e122c08f95bb1aae010c1cc823880872a6c2f887b72d8a252440984e90b8a338415a83c9008513ae2f887b70bba1152274d6c51292204c3db86470b8a0ad2245c0d1091e047c20795bb088e2efc24585c51d11122e1ef95070916132e2e28d2a8917542c3088abb0b42122c3ea83c1064a404c26587b30ede175c9d98e51194e05bcbf444cb9d9e172c73c448b8b8a360a207c0d1088e0a961ef923c81a3047c0688a728473362c68c87af09990346145811f0c221f6c24c840f054a1c3cb2d8bbf0b42122c0688d1b1a3233bc4f389791322341428086f109d2345c11c927a81a312645df840f09961ebc06884cc89af175c2ed8ed2899b35d420a8cae81a30f7c3d786110b4212645df965b0e1e1f6c06883c1082a31fc4e28ae5192e1404378927309d208e465640d1acb61c3c308840f09321f6c6a58a071ac2140437884e901a2359a265c499177e596c3878611081e1f6c6c58d771b8e2adc65883c10a0210541f383df0f6a3a7411c9266891718442d083df091613062eb85db19d9122e2f884870b1649d41e085d70bb63522243c7b70bae35ac20a8ca288ab21746cf440f82fa5d82145c11f050f175c2ed8dbe81a31cbc11c80d109e108e624c872f0dd20a2c143840f0471111ebd1811e8873184473e43b7a476485c1a49150873317146898e8719521bbc09395bb1ae10e162e285dd1a510d6e3088012869f0c5497185e908de021a0dacd1d19662afc6bc8415036a507a19cc33916050cf656683cf0792316a19cc7b705fb175c2ee8d0f082a35b2154c2f3055233a2179c3cb07820f3c60042b98dfa0c9454842b592423602152cadf023d091e1db83d1079e2fd2122c6ed14b5090601e858e83d7013c02984f4836b1c443ed89e9261905d62ee85c51da1055eaac8e48823f0884062c805015a572c00a40ad804e5b94056409b8e52563ca0c809a815b088400a80272dde0904a118247100e56ecb7782fd02ae506c0ba96a7015a34746a18c671a762fcc0da868f056902b6a0d941f0992047c55e8ab91d4e32cc33a8c2f1d3e1e5c379827b060218dc34780172b5a245c48a8385070e4d0c474886b121a24643e483990916117421c80ad0189047ea0d811f19a2335434786771949047e0da85cf129a23dc43781eb048a0f2c379830110c60e643a197151352029c27b811f1bd10916626868f0cee309a0f5cc551be20f2c19c839882eb3a1c7648ecd1a5233047628c3b0f2e1a3c1e58863048a245c3b6855e82af0bf415281571b1634fc7518cd30f5e07ac2fe87212b35055e0fc96f306621f0cb4f81750d0e0bf4add81571a3a319c5f981b5056b4d5c431415785fa56ec15a8ea7196630bc3d78156856b07e4b7983310f865a7c0ba868705fa56ec3db81b5129a252c47b88e903d633544318c5483d71e5c0f542a585fa56ecb778e871d923b346948cc118761edc0abc79702ad091618087190de61e5c3d995ad0e7e245c48a82452e7d091e6a38f0d0f2e3aac3d996ef1da214fca1188071e160bf466c87192b760edc62c86f30602055c15a8f070e7e56b431b891512262084122c86b067a01020abc33103f25bcc3e181eb2d3e24cc0ba88f702ad090600a82450ba20884403802705fa0bccb7781732b760ae412382411a4e344c6928b0b1a45090644b81730482250447b82a5069e0d6c2f18e4a86b71a3c585886318550d3e2f18e4c854b09044a0886f1d823b0c61a86ef04f60c04152834f0673029c191c50f06b5091e65e824719510bf69a683f325690bce01396ef0ba21f3c7448ecb1d9e3b1c6958cc30f221c4c34783cf0c8e262c49f83010abe30f4191947c848b088400a8027048a201cadd96ef1b16524c3c882f3127e23a40f587b30f5e3a92179c7910fc2174437e8c36848b1bbc1108015004e5bbc17995bb048a0ce417e87910fc2250449f88f711d20bcc0fc96f306621f0c0f5969f0f5e05d465a815718610bf62e88e84848b088400a80272b760bf42e88244886714544d34245adde0ae437787910fc224fc47487b303d707e4b7983310f865a7c0ba868729861f2a0bac7c3270e2b2cb528433088209140ba81ea88671f0c56596a5088e285217ec5d12dde07e4b79872f197e349c323894110de56ec61c8c2d05fa373a212c7170d1e5de200ac2210ffe00521a7c7913092262c4a0868f10de373461a87a919750ce61e783d117d5090696389a5186d005601396e50029055e3438862802b088401380152f1a56ec40381570672524c2e8834f090e0edc33a85fb04810ede6a383cb18b1090629f824103690d3e68183cb182d0ce61108027100e56ec00a978d02ae0ce42e88b228673201c2e896a72f1a174419c865f1cf50ce629f85fd036a25344a4886f26e20ce424385cb0b66059c0ce8c2707324e946524339af1a26da0abc157057230ec1e58d2885730f441e78bec82af055c74385e31c69055e33681570cbe39420abc715136e181c9ad894d12962524437890311ee232c409804318763b3469486f31a2a10cc0ab8cc1051e4eb20abc7970082218c15c820f0d0e3afc38486651c9e)))) (q (q (ReplayFast.packedGroup 6 0x23a42eb93a30b8a392c343868f0472392460595590569012e00a811f0c22168404d80430bde001c0db80731b1613f42eb8a951cf21edc2ed8dbb01a2224c24380830b12163402582a51849012e2f787b7121e253447b84fd0e2e1bcc3a18309060e5e1c0254083921e253c40a861111d607b47ce808302a60f7c0be4073802a047c30885a10136010c2f780070b161e5c07d82870e1a03442eb8e7509fa01cca2e8e671cde1e9491c83df07ea30a4379815302fa23b447b89730125054e8b781a5241103ee3cb87b3023e162c00a86110b42026c02185ef000e117c4a588e90bae4e8c34380fb054a224c068879708be252c47487cd0706253c40a815302fb13dc31381930352069482d96fb224d054e06884930e1a117c4a492c1129a4fe4bcb84bd2b1e10440a98d6917e2308c19287a304fa4acc65083ab1cc20c540b3934f25ae1df44f5415389fa23ac0d2916e81f71ecc2c5845f129623a43e6838327461a1c2ed85ef0c2214a46dc84fd00e651744758db51b6e06ac0d28ab50e0e1e949a7866122de0f7c1148b12817f17142eb8e4c8137200c00a4043802a1fec08f85c50086047c003809b0bae33e204dc007023e005404d870d017e200c2eb8e071aa6380c70087b70be21e8c3cb97f72d8a322c6fe894b0f4a48e447483df0f9225cc3478dfe81a3590409a854925ad026e003809b023d02fe2c28aa68137176c2eb8da48087047c00a86e70be2302c00380431a02264467e97f7100633fa021c01507ae0e8c08f86110b421b9c2f88007008637e42c28ede808700541eb83a30c221684af68c0b000e4bbc0be95e725aa08cc40180bf0a520e841fd83fd068a25d414c891118290056003801501f6034407d8043000e005404d94871a0634ec21b85ef0ffa34fc6a189e10b161a3c9489561253503ee003804302a6026c00a80fb0b8a3a1a07dcea72ee21ff4a438d791d463a7c1e086370d1e1ec4b988cb30a0e0c943ea87970f92166c4968535258203ea0a9c043000e054c04d9487036a00543fe8764836b00542eb80151cee1e5c2c5945d1cd9012e73582ff1206230421b9341036a136c0258237105a030c16d881d05ea274a0dac903118210dc9a084d509b61224b4e40fbb08a5bf2068c5dd1a39010e021809b000e00542eb8d0e8087001c00a8043013608aa021c007002a03443db809b008603ec2eb8231036a1c0c30885a100260bf454c8b03097e048c249872b07c60b1c3d041b5a6b6252c2eb8e770f2e23a49d186871ce606d4aac833884634d6c4a588e9129a240c2f887b715aa1e5c2c593a30bb61f343438d5107061e8c64395591bd2375c9a0422b8bae39020f5c3e70a164daa0dad6c5129a23dc48188c109fa1c7c2f88e6d067210dca29934109b61af411b80c330a21d0a0a9c00702a505ee2eb8d6e8087001c021835b0029010e02180150bae00540be8a990cb6176c96b8dbc82a7010c07dc0150bae3812068c0071db6005204dc0070085024e65387231cea03448ad40438bba0052003d5cb0086024c04d8803000e047c05cc5d71a09001e08f81b502f608ac38681eb000e08c40a985c51d0613a416a80d9129a4fe407d8315093a148473f87a52c41001e1e5870d091e302c1eb80072bda0e8c119828b0b8a3a0c73f80b919510a2e74c92d11c7d08ae0bd81b5023e08ac11885c50f5e3a0c2748dc101f63a04347939d122e4d0c0f342318b8a3a12115c1eb18160f5c14a95ed046617146e084191cfd07ae2e28c2a82f7047c115811f036a5bbc0f586110b4248f4aed870d07ea0fcc0bb817b2c825a64185861f2de600c437b85132df6241c42889b90fd613342eb83010d1908ae26484d683d7175c60d41b5823e175c721409b823e024c04d843882a7123c2f58aa109d2036439b9435069e4e4204dc043023e111c56f809b0932054c0f58697283208ac5314093823e010c04981b504620ea40218093036a200c08f85f10462175c2e28e4d0b160e141458e4a870b17142eb8c0b1006391cbfb8e4a85171e5c2c587b72d8a252c47485d70f921a3c1cc80fb1c9108c62f896ef04620ef491e828b1322200c58688ef2fee176c91c8cf285170f2c1e085db17ed08c630885a10be208c44c8927507ea4834bb081a52c8245ca118c6110b425bbc2f885d70bb65d84b2082310b1649d48b983f5034a4832118d2b90f0e2a546dd84870fee1c3448341b58086024c0da835b023d06d608f85f12dde0f8c0da828b0b1608c415482b987922b4a118c11f0c2208c2145c5dd1a8506d6b7783e3023e17c430882f3101206d42c582318b4249d20dac2f307c617c404d90a90f6e06d4bdb84ea836b0bccbb08167036a02c46f882b91a9d06d66068bff18aa1bec192879d102e1b14aea40938086024c08f81758bae171472840938462047c30896ef051616845558093247a1c34aed965f2c820fd41f9830b2de65bec3fb89b9120e175c068ce7515e230a2049c6110b42091c1f188090136298c28880931daa0ff4a8d40438086200c06880430e52047c18f8d5702ea4aa44558687077206d428a83850be21edc2078797274624ac95287ed0e42290a207c5f10f6e11542e18d7f082a32fa0dac40f0bba06d2207c6110b4217c495484eb0b1640d43c443b987724d520bac11f0ca61264bb081eb0e9a1e22068c0431006010c08f81750462) (ReplayFast.packedGroup 6 0x129c8118a24836b20140da43b184ba10444df83a3083215441d841b5836a18a420744198c7e18f44e38ddf27de3792207c25d082226fc1d043b98c7a18fcb2143b1894e40b20dac8070ef61e1c31881b50af65d020dac77b0f0e15dc37085b50c7e18f43558f7f084e39040da874e875f014c17e9015070a231c31e83a90a1a12ac58043a9a02a0bf4029863d0c7e2ac457e8b0f27de231a1d1c63d0c7e397c31e863f1cc50dc62a8837087130e2412e43a18dc21e1c2da90868733045c0dc813a871315442ab8f62870b097431e8a2b14ea105c554437b8be217d452643619f3a3f0a060d65b01810d3e038806b0a650d163b5808f1f210cf600f806d02610ce65058f89033e3eda18ed3230c660ddc3e195ae862b42dc0d6903e861b061ca9d932486130f141e88b72860f0e4c31942fd80e201bc49442d786524c8c16b837685e71efc99142d78f865dbc16b42cd8dbe1b9436b8aac8577097c18693dd071105560aa82ba858f0f2c5b142c18bae17745d042bb829605648c542b992ee0dea15ac3cf07a22ce2154c2a90bb617745c042a996f617945e2429982de2dc2145cceb05160cf214ac41f20aa0674890428b87ce2b441e788f48247168409142778bae0b02134c11910a509061208b70849300244f0424182de2ee2097c105120902064cf8081025d08e63c58fee84671404aaa422b8f5e56543e64153a2ca068490240d181a2093207ec7c511a501ce61c8301197d001e3ba87830efa1e1c9934001800e1f14000803d8a825f4c99c92bb27765a64a228471089e127c3fb87bb049215fa000c007000200f44038072807b001c9ca87c504565bcc0f281e9307200f4b2c8153260a0b343a0816504d2160423880fd03c508ae00393950f8a27f40f241f38cf23bca09ad43b026a01ecab841e387e20fec4e5417d8e920dfa0bdc4d112bd03ee3e2820280871f741d840018002001c9dd86d502f6010c0be81f307ea20243f380fb2c9e5efa0bec001000e4eec370932902f65f4caf2817d13965aac441417d800e0004b4c817c83471b844414085963a2c1c042417b800e00040fc93292d3259040bd89cb02fb0fc4115417b83f2001c00095492d6e07a2041c57900a61d12000c083000201cc0034179898e46cc529971281f71dc43ba857a810707e4000c1e52c82001c02180fb0002272cb7d817d03462bec25b810902f65bfc24b81092df65bcc0bc974d03d21514041417982f251f20d1c7711ce220220bec62902f75bcc0bd40fb8086068c40483d701f6046447340fb8086068c40483d7000e00040be83f101f506d62f185d11cbe392a0d1c00700020fc4314811e82fb2becb7d83df07aa00f440486290a1e147c2bc81b5089d00060f281a3121205f498e82bb07f2068c0008043000e202453687e683470fcc0bec17d03c6272c0d1823193be27c455141e383c60fc400382310269078e000800703c6002411440fb93ba00f407d41e3800205f44dc89db000e08a439d898f07e21f1405e83770f1607ac2be417d800e078c0be84b3026a586c118c11b269108a611485d70b8a392a114ce570b963ac20f1c17d03c60004009417d812e00040218007101208e491c817d272a00f4b2c82291ce25aaca4d965d13ae59bcaab41a3a60a0ffa0bec0010086202411c8007034639c49ca877106de05f20d1c0010086202411c80072b5220dc386806b272a1f9c3b8817c81f708ac0034001900a0004003863129e627744e583f101f60f5411840fb800e18c4a7980fb13950006003863129e6000452f86310b3a167c98e96f30639000640281e50472001c318859f0b3a53cc2ad83ff272a5d340f4811301fa093c137827713aa08cc0d581a50002068c8ac911701f211a40a484ae846727540898233048200048989187028e47e423485ec84832664a4b4239800e0fc41d74233806e00e48964231807a08ae3e2849a82a75bcc3e281528453025cb5592f6841718648f541eb88e619e415341b58af2014c3e0817d03c9054ec1c8152834700dc01c913e831b0aa417982b880e707cc0fb83fb00e5047e3e2811e81071604272808280e71f149a4811f0f1601ca0bdc7c502f505f604b815282f7025c9ca8153acb21d1204fc63f013d047ea80934881f74e541f140d1840a082a05cc1a30319028677b876a8137119c40f4093a87604d4a799334810b2c74681408388de14c2039c58129360d5a021c0070ffe572cbb987bd00e65ecc021807d0a825fac3964073ab961ffca4387bd07f61cb4042949b2f61010eb79983903ca521c9ca97730f7a596401e82412bf60b3200ac7b906c1001e00a8803000e08844028014800f001c02185c50bae38d2003c073000e010c2eb8e3e80e75bbc0134007808602e400a87fb0086001c03985d71bed01ce021807309fa175c71e40738c2216840218015000e024c38680d100e6224c2eb8d611c8629d471e83c1064a17d438f96c908be020c09181eb129a0f7c3f18ae511ee306c95686f31c724fd44b9868f1c75024e021804b8bb6175c6d74043823e010c02588ee8087005440180150ff6047c02583a9023e012c00a8043012613f42eb8d0a812718442d087b30b1617bc26080d10bae278c68880831a1501ce1fa923c809700543fd80150086047c003809b009602fc03986e702f6175c05040738f2e1ecc308845f1296)) (q (ReplayFast.packedGroup 6 0x13b472d84cd0ed6307c13d80b10602218c1518be30d0e083c9a78e52899b05c4aba44839b66107c64d87211bf618340648483094e395c27d84d911825f0a253c8030c2d107e25386170a42129c72d841f00022e5cb988e5d1a1205c46b2828f099a395c323894112724fe49528331092a51f472a8c1f0f6a230cbfe8e531bf61c2424b45218026129e0b88d6507ae05c495a8d64883f05c4a4f8d6482e3107c0b88d0906520e4c9a48220883f107c72b81711a1215842538c1f2aa6394c34a876a894f2e5c2908e5d07d205c468484a7083e395cbc5894925824b4a2b0cb970a4239741f481711a12129c20f8e572f1625349fc87150ace307c0da8e5b0ac21daa2b3c5b12aa615bc729820f0c961e4c3b544a78c161814253456182e234241ee85211cba107c72b8b9707d2580c4a492c112961ebc19485b11176394caa992d3183d14860b885c11a11107e35b87e90d721f7c1ce85b107921dac54987910fc224fc49c88e9254a05c468483290ed61ebc20f8b972d7a0fa44a944a79c6e0bbc7224171867605c40008b9682e305c472d87fb100639743b58e5707d25074b01417182e216c4acc8939254a129c72e83e90ab1129e2d8959912724b94bed8c9b078605c43fe8e57094e148460f44a7894e36cc2b093b91bf505c6192833b0b6239140b885671cb627941e195992fb6205c3658941193609f472e8903183e1ff43b593b12fbe2c5472b45679c8a1fec72e83c10d9515863b584fb0e2e0f0c4d5868f290e39522acd37b271239546fd88850fe238da20fc44f04410f369ca822081431dac0478dfb12724a944a089030ed6023cb728001172e028420f942681431dac04780a1290e38dc68a8e5481431dac04787fb1cb62a043de96c70cfa37ec05087172b76307c1e694872952395418c83011621151e37897428097148c6e48805009514d63ff804a8a671e443d793028a4b1ebc57696028a471f7ca6e8dae8a430c9413e98268097012c6e1451fa9fe4f4a1c5c2fd0761000e0a5800307150ec61c9831c86270c4c1d845179062039a1dcc6fd0fc10c561dc831517a914560d981ab2e35144e3d88b0a801f03b4267800e87534cfc1d48d828a1b57d4279872f2dad141e9cf94b92811111e85491cd031e47f218ac315088d0ee618a83b9175513be46880148773182c2fe8bb6862b18143058e82837f145c0df831480ef49041dc924100ee17f43028b8689d71c74c04803089d3122c27093c2877f0efc37f40558c1a015214cc16b05310ee603b83b889bb2e143038b9289b7181426bc601171d05be0b5816f16e50046008979c859b004416640438022010a0bec01102f90d66008835889ab004448344d180221852266c0112ef9131e008874a86ff00441bf429f80220a7a052c0110149130600895b0897b004432a42ef80220bba03ac01100e912be0088810895b00449c944ab8022384a253c0112f5d126e008955c892f0044ac8448b80224aaa175c01105d512260089584890f0044a7444738022251a237c0110dd110963d8842488ab5b94000444fae9e000221cc7150e363bfa209c01108710c4e1e483d117fd0b1e3958312856b0ad41638b44856b000415a423f916e08fa0e9c1d311710e8e1d18412888f3b2c2ff8ea48873600cafc443787a61642215c16b02d23602213c1c7232d105e1e88416883f1ebcbfe44198e361a2cae8441787922cea209ceab0bfe3b42207cbaf0bfa2eea1dcce090c162e221d8cd9f078a31521d7cb5307ce359a1d4c16b12b1087e10f971c8747181469843a18e6e2d42193c713064d0d161a29723039207148654345a91248320e9c1d30a350c5628b83451592266c8bd41d38396077c18a90da837f072c56441bd837e06f48de81d321c506fe1d081bf0cce46da0dfc1bf039243421d0c1bd24090e261c989ec870b0044afc415382a642b207ec94501f905e6287817886e3059c38543618c222aea10cc149043108be3be822e868b06fc36842fd87b627ba167c79114ad0976a2289668433070c10c422f8a921e7a100ca31096506d637e864082cb0fa44ad40c180720802008c0c100225f3425f40c18182004412e84110c5e26fa060c0110c5a004431e863f0742596c400862f29de1aac1d880111e5e06bc0ce8f692b1a3ea2008c25d082218f431f864300220304037805100a60bf40b28f051f962b8457b9635045e596c209416581820cf4060806d00e200442d5838906c2188454040c184ba10440da89bf018211ec00885ab02ca58720dac011036a030400885a12d56526c6cb8fcb059e40ccab38a052576200c6e542cf84ba129c31185b68183004431e863f01820d142eb80c10746200c00886e10f0e16d400941b58c7e18f41a285d70bb60ee2060c74f04ba1044060842b137d030621580112c3e16dc256861718ae0302008c77b0f0e06d42078011288a3a3a008c2fd00a6184412e863d202a00442918419070a231c16785df082e200458242cf803e007431e878f152a1a2c542401185fa014c028825d08221dec36c83af07521e041678011074614342a88fe511390046545801104ba00ec81c8f8506e240aa207c1b504ba10444df840f083e594c256441f8c7a18fc5208a390d1628d220cc05305fa40541c288c700a218fc5208a390772161c7f2440f809e014c277825d082226fc17e90331e96) (q (ReplayFast.packedGroup 6 0x741f78021015a008a010c021008d01ae00f8053009e13f41a682ae80a318440278053003e13cc022832f158e17bc53840218a8a000200fc12d00da01ac037807100a202c4298834f004207fcaa495dd003e23ea010c021025a02c41a7870d00a20dbc00e96f3284225ec00487e680a30144058c8050041014600e838f004204b40008051295a0d3a028c0010c2248cc0134021808e00840fc96f2808f0074011c22d13090086096806b00e214c4ae5812d1011007e036806b00a6013c0ff800110f251ca00ec01d003e06dc036806b03fe0d1200ec01f0042288402981b700d6007428380bb067a18bc0d0401f80422884029804f036e007c00e8023008e2bac0c2862f0375011e00e806b00a606dc01080230a0e0dec2bc80471456178453a404780a600740db802100d6008c283860b148e178454e40238042014c1bd8579025a079c011860b0be62bca011caa50bf22b1a010c05306f615e40db806d00d6007c00e804f004207fc0dd8183088a01ac038812d004214c403681b703fe014c1bd8579064207bc552805114a900860108071025a01ac2968023008e0144512801d01760dec0db801f009e0dc42ac813322fe41a40c180b12b76265a099c37b00a6013c0ec919280a30dec029804f0b460abc2b2910d03b21562023c02300e204b403580210a5a014c1bd8579009e28ac5268ab1055e13ec88881d92821008e010805306f615e402387f9004614d42f28abe804700843048a2500a60dec2bc80470ff21794534402180a60dec2bc8021004601442ff860914a1014652686031541008e0db804f003a007c010818500460144095d17f21a607644c3405182d605a45074023836e007400f8021030a01ac036801f003a57f4970813325ee2552010d4770f161df4aed801f036e00740c1846f068a01ac3ba833d092604b4010802300de01c402886b30c5e0fd41fd947d0aea0db40954051825a014c028806f00e2101c3414345867a014c1bd8579009e0d1410f81a50aa60ec2237c05306f615e4222c445008d0ec653a92070aca4632023c1b7008d0dee1bd807100da0ec4aa485a6876306dc036806b003e00740278185076206ea1bdc37b00da01ac0db83b18c5a07fa1bdc06d003e04c400e804f00d602ec50d4047808e29c43048ac68643014c903918d241a0c849f9432f86f6023a14ac67300810686027832f043e0684af0412d900e04b42ee847c8503071486e422d8bc625a2096c803050256ec3fe804f0502312c010812d00020f4c1d8412d965e2cd402782811896276439089b100a20084037898507d611bc1988381128a2c6c3b887c507060e4c55f89fb045a182cc298797129a4fe4aeb8b05144e04b2140c52300a2007c00e804f00de01c44018a1f165e276414a89b1063e159c0c1898502d21ff42378b1b050227ecaa98b050d621a2c51691c685032cbc1408b348acf200c14a89b10a46008400083db07610a5640182950726251214ac06b003a0a5c97b8a1f078a01b400f813307c600040c182948ac31c54517455980a649e48d1856524fd1516028853f8f7e332a248c4911299148e028804f203d147e16a87af0a3d0df6402880716410d361a6928e8467013c02984f314ca298452a806f00e2296435a869523625fdc1be9299252a603c2b2823289eb014c03680710b5615e402785f50b4613d454a858b14e913d6c078585156d13ae5588585151d12f63768ac288df014c02887252a21111619887bf27b50b7e38b915a85274b240c0817f09321f6c394870108de12f416f8293088a13ac51484f4886718343018ed084d7533c9bc826b0f821cbc34294eb19e2027c2a2859f0865148647381e48417187410541e7809e014c51092fb069d03660f39343122e0364290971504f25f2a290c6370e261a3c0f388ff2686243448b8481266d0e6e1ed94a728d2510c1cd92ae89db17cc90644d38e42614a071c4c901c6134a26ccd0d0bc6175c9b244cd83ae07448cd44b5a0ce06bc88c44a78e6e4d2a241c1ef02d20f048de83f52399029607f88488087010c052447d8bc6010204fd38b013d107e9d6929f0522112443e440787021f0c35943598cb2101c1ac43cd86be57ca066d56d01990e1e0a49512858b0b144e689d10d510d0623e8924809b098c02642af8682433205ac2af01690d4e31292608657187430d925c854709ec1808a76854307f40fd808682e3148c2ff8b8281435364772408f8ed6023c020409b88f6551204cc6fd0772250c1504041813239743fd8041099a307a020c0991cba05c46b280410e4e395a020c41f19360c0472d83d1013634240b88d650132397413d86472ce62504729886f11ee5c9c02088631b66083c34387090cc61dc446680a0813705c4b728d64813302645cb8171079a359204cc0990136395c40180128137026472281b702e2359404d83d32af6174472d83e106a613e4195409b9a1202647228605083e326c1f587210fa205c46b28a7b14fe1fcc4a6894b27f2174472d8c0b0ed6394c3d784b516ea2f8c9519677070e097c29f8305013502661518e5b02e2359404c8e57083e326c1f585591292204c32396e51a110a8e15181711aca0f5c91e409982e23594add88031cb6107c64d83eb0e4216c460f83d10ed61ebc04c42a3894e120c4a88e571b66107c64d83eb0b6253144a6886f11ee) (ReplayFast.packedGroup 6 0x31dc3d7974b2ffa31c401e8b48825f31ac63692bb0b9631c2093c51f18d9048e63685c918e255242ef8c68823f1ffc63d40fb824e0002068c8df2d8902de0c08132816b00040c380771475027e04f8805016e5ac4a5682a5016a0f0426540b9946606f205bc3df2b7620146c78d6f0b7e48f46c140b580020e7415280b5030e4cfc1ef91cc813f092c04f880507be02dc0ba96b0816f4aec143409f8496201405b809f07be1f5c24d80b900020bf418e40b987f6048a04fd5bb0fae126caa487c5013e02e41fd97eb03ca048429040b9823e526c07d40b787be0a443e28fed017220143eb849b013e024c73895bb07be023c91e81870bf21ddc4aa84b3016e04bca4a83fd01a20de2148c80507be0a1ea9881230ee21ddca5a40b9900a0f7cadd80b90b420b4c91e81870bce475c0cf927481731f147f695bb07be48f40c3809f0f8a1f5c24d8739012648e435583f701720feca4a80fa8497092c132c5d701b1092e40285b6848b0a1c4028dda845b099455741e78bce055e3e28082808f011c8f991f10c3247d2093c7c5053d037e870861921c5036606c8dbf0ff603646df8add0ffe010206cc12707260ddc0938dbb02ae31f406f8b772e9e36bc3d787d1042a092c6db868f1072369439b8d57180e1bcc06c40df82ae31f46dd8127293e352410a83e92c06253448180df046e092cbb68db6824f36ec3d7815718fa085438a8ced024e352414792c5092a4afc1de8db71b7a1744585868f134a02cc025866f0709055e6dd821502ae36f411686870d2a36d40f394a7180e258cb728d4883cf08540ab8dbd19da079c1e7853282af08b410a8dbb0d2a36d46058156845b085438a822d048a35241f3829107ba0f6c6de81b5180d0a461168329048a35241f382150e7236ec3d79603129a252c47b8863180e554c6da967d11750916b72822d9b7608540f3822d1a921c543d78126845b0854add8c070de60c0451b87af1b75079e1f581e6842b36e410a8807008108564018adc83cf00045bb4157998e35246dd87af024e1c544018db8824f33b419283c100024f1c5bb40b38166049c11640b383ce049c01180b31ac5049e726806f8ff639443d7802300de0ef46b18157008208546838343024e326210ac3dd00dd055e7288157183a01bc10a83dd1a0d08560118d630676000454b8b9482af0f7c037c15700de08b20abc15703cf1ffc728415780de008c6b1822d0167049c059406f8ff639440378805008101be4018e4b1c9a48e472386950dda1e4c0118d630faa29e43d781571a0e0c94037894d12964fe447b88e908865684325939d1f82375420182150a0a140c2c9897c80df008c6b1960300de0fa45ca406f8046358cb0182d507ce01ba0abc6950f261c543d78329060e146410782d503ea1864122406f993217c40f34023adca008c728806f2db9008e0008b95004632641f587211a0e39340ab8e4f065e0a420abc02319321c840008b9507d639343d79351129a4fe46838c0b1c8e200c725849d052101be1e98d0707ae393c0118c9900de394439083d5183a00045ca83eb065e3932037c7ff07ae08b2011c0230dce4ad472780231ca201bc1ea8c1d3062008c7288e4d293e341c3ce92c7127e23a43ff815680df008cbb98e5080471fa40118b9500025acc1ec8e4f272a17740564023851e4afc1ad80412ff20a3c95f81b7092a39243da871b2b76307472786fd28e6341c3ce93a52d064ad41de86472baa250449f860d3036240c47b88e91bf21f1439b8e4d004601bc4b5433d8be24e8ca7f93aa852356ec60e4157808238d40ab93a2824f201c4028e4b1c9a393c38a86ef0f220a440fc81268523201c72588051c9e39343c88157067a1ebc3778715073a0a4472497df0f86092c60e8ccb15ae0ee44a088f718c50cf63778933125a23dc40980170cae612417f8d07077a2b62148c7af0f221bbc38a87cb0706318c48b93431bae5db20abc6870d1e055a093c9f7172902ce7278c9907ce201c4b18e4b1c9a02cc60e86ef2c06049c4a68d0727f215bcaa9820f2e16391a135c44b04d615e20f3ce350bea079c6fc422d9c9e1774020407180e24a7ca6b95830ae611243bb8785052208b2197c7970f5e152a135c44b04d502be057984886572a348f680f120fd05e6438817885271ffc047401d803a0a4a193c01d083d0a8600e82a0856f007415b4123803a048a190c01d0d4d09ce00e82728563007415842af803a10b213ac01d2dd108ce00e8274845f007498d422d803a12ba105c01d0fed07fe00e95d883cf007421f41a1803a10820c2c01d045d04ce00e875c825b00743ab40b1803a1d4a043c01d0e8101c600e873480df0074206406d803a1be2035c01d264100c600e803080a7007404340519326493a027c99324a1011e195835324bd0116022927f0c4a49f2022c61b3065008e389868f064e573439e40218de60a8a00fd1ed041647a200ec0210ff6011400e804f00a6007c2798a4d158e008c27a808e803b00840278053003e13cc0238a71100a00740278053003e13cc4b2812d00020084022832f07ba48e4119404780422014096806b164e023c028804680d7011400f806d00a6013c038860700d601bc04780b10b52168a058c045025a13aa037c0210fbe0df2035c60700422014023c04500da01c404785a900d5008e4028021808a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a441a884d03e218444b0400d82be02c47f5847f1eee00ec1178925200600347ef403b8c7618dc0848f1f00763f7c16d8517047500ee0848f1f1eee015c33c803b0a3a0a9a01dc679290a114c017855b03e60b4422d8140801700ec7bb88ad114a21949eb805d1f66002c22b806708c6118423284592026403c80c900d00c23fac0448f5b00d2040c0848f3f1e3e070407396bb05a20b6c2648fdf290a00bc0f94089907e3ddc024863b0c720454077880b036e070404480dd1e7d01a631d863702be24940ea40618016119480c8461201e118c809805d1f6602c40af805e801701747d988a5107e22b442d8f770156002c072806101d5002e07a8f5b007622bc00590131eee012402b8f0f00d2032c7f5825f04a6051480140cb9eee012402b88af007601a4127800b202603d47ad815f114a22c4157900f01963cfc0808357027503ae1c38f928197002c80980f51eb6057c02e8fb3114a22c401d80cb201a03ac0838f1f031e59fc7c940cb8c7218dc06540f580ba3ecc05588a5107e03beb228f768197133c21d40ab9eee02560e19006801701747d9805f0c6e3ddc45288b101de403401d88af00ba3ecc04a8f93107e4f5c45688a710b6012402b80ab00f60574801806520320184034825b04aa097c7e78fdf1fd608140f982d105da401c79f81c30852002c06540ef8aca1002030c63b0c6a018407a80ef1fd63c7c41b84a5052e086c7e740ab914a01747d980952a863e4a04ac83f1eee015c1cc405d915a219401d80a9012a017480985551eb6056caa1814b1f2501764568865015222a441388af114a00ec7bb804900ae18ec31c80ab201e0584072810b01fe04140348feb1e7e3c7c02e825f04b257040458fdf20063f3c14b880b079a04547ad41618156403c0b188ad10ca02a445288b100763ddc075813ba01a0d8c80b40eb915e22b47bb804900ae18dc2388357049e01a407c8feb04ce09b47ef8e9b1f9d02ae0b1847b0c5616aa054c63708c6118423284592026403c80c900d02c604341a08bc11fbe09447e74095915e20f444d88c5114a22c401d8f77009218ec31c863702763d6c08a8a8310160cec0448001012a3e4c0758f1f011602ac0548f3f21de03fc264843b201a037480b900f0a12184430c94ab202503ae09d88af107a3ddc7ad863900762294024863b022a202c541833b000202547c9889b11aa015c78784c110763cfc0bd816120060d247e782b31fd6097c075806882f702547c98a1309423c3c2608f3f0c7218d49f5861103c2404c3159017201e03b40bd41e1a7d618447bb80570b2a06962b19016812b3d6c7878167032a024478f80951e7d04ee452883f00763ddc02480571e1e18ec31c957902260464405813b1f25052e452883f1eee012402b8f0f0c7618e408b880b027702440468f3f1e3e12240db813a82931f1c235823f00c9051e31d8635069208720a1c4790c660d6413886590729019631b86350f8e098c235869e80bf06947ad405d84a6095c7f582332031015e02b8fb302923dda02bc057202605347bb405780ba015c0328f0f0c7618e431b8f77028e052c7ad900300be050c7ef823d10be21540f08f93022e2034048808d1e7e122478f41e18c7618d498488fd03cd050e7bb814b2006051c7ad8f0f0285017e7bb814b2006051c7ad8f0f00be05167ef814386ea01d202fc1b70296400c02e805700ca051431d86390c6e18d411e885f10c2219442a882d108e017c79f80ff03c2405c7c98117101a050c044808d0ad23c7c80696d306ae0a5c13786991f9d017e42a814b2006051c7ad80650c7618d402f809101163e4c78f930925fa079e19d821d1f9d017e0db805f2d42401a0eac23d1fbd06f68b2911903b642e20dad26b2336076c87c4173991e06940d891f6826704cc0b981c50392419c24490c882e70cb424490ac826748148c4907903b6122486e412f825e07540e890c8825f43440ed917a824f01d42bd411f8dda2bb2039c3e9036900862ff982a802f005c3738023100a171414a40178dce005c4028672802f04bc1eb80210b7e4ad409380170dcd00862df83d7256a04bc5dc86e7024e1c543fd8ee900421fb44a688f710e601ca010c12f0ff63ba4373812707ae1eb42df8bb902e64e8408f95bb0db632fc4a68c3907d60082097cc0b07ae0cc4af683b528fa13e40004127900a200c11441238bd6023a051c0010bcd005e3d783d72b761b6cb7280a3181624d40918695002e245c4748126814756ec1eb86db2dca302c09187af014624cc093cdd5100a603c01140a3ab760f5c36d96e51816048c34a8793126a4b1413c94df014657b438a87e90fa24fe447b8cab0c923f04251841109ee292c15f8805106e20ecb5581e70979048e49a87af19722ed446d83eb15ce0c044a68a3727f21a3c09187c30545048e61a8d23093a3ae2039c715197e4afc1f58279051201cc61c8c0b05ce0b8c4318ebd1c3208dc34386892a9a3b0a08fc2d5298a4e8465f4055af8e0fa4285403d807a31cc2eb8c6c807b00f44038c74807b184401e80271692201463c8c6f023e237cb76403d807a31ec09187fb18f100f601e8123100631e201ec03d0246201463c403d98ee31d401e8d670d1e04bc63985f5024d00f601e8c710b9631b201ec7c1026625340978c752a9200f49dd8c6916921b7402a4133825e) (ReplayFast.packedGroup 6 0xfd41c440ef81de0b741db40efa1ee42f41a490e881ab0354851819f20e103560d980d480d71f742708103095a01aa076c2e121da0b648784097aa9212643ed87092bb651dc5ef82f10a1e130cb4c80970242108c24381a1029e0a34b3140eb8666601a074c12f03ba077c0eb90be81cf2d343008b5081cb0bd4a7882f681bb061c877809d257204840c140cd850a0b2c36982c48137026c0b88dd281971e9c18a40bb8a2a2a1a05bd71d06ba42d40e2821e81634c14a25811b076902aeaf6869a80d3201c3fe805707fa0c7c1f982010eb220cc18580692cfe08c2022c0452406383490240a98746103c5ed409b8096182c2fe8b78812b17942f180d8805700940158156812356cc000408d974a024404683a2812320142f3408d811a1794025408d8bce201c74480770bce02342f3807705e23a2418a850f091e0254397844101225c4cb3191ae812b10bc74093312a062f7c34487091cfd024624a8e89062a179c5d28d71100a3a141d183c90a6502362878ba507d60fa46548d71123a1254add958f0645022e045808d0c0a182c615408d987a17fc618408b968e2d042fe8b3e81130c0c182939a810308e42da406d9d92178c059406b81c21ca423940698ea2131a033c001056901963c98ee680c701b405b4061866a24f202fc7bf01010176043825c80af0a54b584053836a06f40d690ad2082076c833404984820a640b48d7e80730c245a24037806e46748e681cf24d500de26691cb03ba45e2019c1dd03be431a017cb6b024617d45b492bb16c900b6188899d1ae50036215800c805301dc51f400f87e20dda006c16f1775002e0058f1f001e06bc7ad400b8016402400683910052003400584e32011003e007815f01360032007d013005a003c78f402d812a003400590091eee12dc9898a2315f640347d98f9308ba033402e400f80663f3c01b80331f9e002c8048f0f2006003c01690192a821964017814315dd00b604a805702921884abc8fb2801f003c00590091eee012431d8639005a044c08c95411f264064046880f00c900de1af961a8067002c804800d08ea00cc12c825b1fd6400c0878272806700cc3108fb32b1a06747c94033812a003402b8033203211ac0a49003006e235c2cc862f03523eca01bc00f0016402400684751eee012402b939b111a03941398fea8067003c006800b20123ddc024863b0c7218dc0d48fb3021a056cac688f91f263f7c08b808d2eca0942007c00b2012003401b8f5b00723f3c01a8f1f001e404c08484b70c6e208c23a8f772626089c50b9457201a01acae290190aca400c3e38ab2801f042423a815f044e014a006c033001e3ecc02f800d2cfe404a019c00f1f66064c7c9400f80164024006901308ee403c0b1800f1f2600cc78f8035011a018c79f80ff00a601840ca8f5a80c73ddc08b81cd00c5018631c863b1eee003c7c9811700663c7c01a8049011a203442f900f01e6002c804800d202611dc02b807d049e20640348469203100ce006901302c6002c80484771e1e041413a80331eb604dc11280e900ea0ac43bf4033801e06647c9400f80164024006901308ee3ddc787800f0ab6405c2b4900d2b025b2ca188709029e1304b94400f9eee002c804958d1eb6045401b900f009218ec31c800f12362104422880d00664034ac096cb0e1201840338f1f2e52022c8778f3e80cf002c804800d202656347ad803708ee403c7bb804900ae3c3c13a84c1049e3cfc076939a80c3002c8048f77201e0034809958d1eb6003c019900d2d961284202891b10822094423885b0c7618d40338469203208ccaa08feb1f9e086c155829710763c7a019c6390c6e0eea007cf77202e0774803400d801e3ddc019800d1f66003c0308f9301123d6c78784c1035e3c7a030c0611eed02267bb958d1f2601860e8901680673cfc0ec9006801f00347d9900f00c23d6c7bb800f022e0222007d00f001a3ecc0308f5b08ce002c8048f771e1e003c79f80ff012a00cc0488845116a563402e8f93201a0234ac08f1f2472137c244409182b6002c8048f77009218ec31c80331082211440688b5007200d402e8fcf01523c7a007d00f001a3ecc0308f5b02b6119c00590091eee02440318039006a3f3c78f8105012a00cc422800f01530894236900c812b06947bb406381da002c8048f770092015c31d8639101a018c42084c9099e04f4806855b286102460308f5b01220226ac68f9280c3018480b40638c7618e441540619eee045423385630c32154c756400da01e07b42c186310019017631c86370aca10f2006c625011d002e31c86350016003480984630aa21072006c00b0c7218d40068f5b26660174807847b00c23ecc0b1810d00a6093c0068f5b08ca11640549019201a217c15b8bc110aa400c0a38fce80c3003402f405d801a3d6c00586390c6a155c4b7400d80163c3c31c863502be003480c84650836128404d900f09523c7c0988075004a02ec3e2897080772364433400d82be003404d900e801b00ec80686350c72002c006841b0942057c7bb84a91e3e288caa18fb31f265adc0dc8f3f02a25b8a01dc15f1e1e551c03a400d88fe057c31d863500ce018c2308459201e40340588feb001a3ecc054810d10be014c5e088551f9e087410d833b052e0a6c0c48f1e801b3ddc04a847f00ae003479f810309ca)) (q (ReplayFast.packedGroup 6 0x896004834a843f002457f421d80122b4210dc0091605082600494968407002430941f380120b3a0f8c0090bb107b6004972483cf002410441e1801228620eac0091439062e004818a83a7002478040138012004a0e7c00928d9073600493a883930024a8e41c58012524a0e0c009284906e60048982835f00244bf41ad80122ca20d4c009165906960048cc083430024668419d8012319a0ccc009175d06560048cb2832700245c7418f80122d5a0c4c0091be106160048e2e82f70024753417580122f5a0b8c0091b3d05b60048ee482c70024766416180122eea0afc0091b0105760048d3e82af00245d0415180122f6a0a7c00916e5052e0048bd0829300247814147801233520a2c0091e19050e0048bd282830024649413d8012336209dc0091d4504de0048ef4826b002471641318012334a097c0091e15048e0048d9a82370024764411580123bfa089c00907c5043e0048b62821b0024694410b801237b2084c0091701041e0048be6820b00245a240ff8012314205fc009179902e60048e76816b002473940a38012153a030d1a31ef206dc03080b52b1a028a05acf79036e03a48bd8489033a419a030cf79036e446425a81b1091201848cd40a3826606a48c44061a192468c0e483f52311017e00087ff0f7e521c05188cd0172521c3df806100be02d419880bd2db902d600481bb0d5a1b7c367800110a602d41f183f307e20b242a1837680bf512c02f40b9a88e06fa05ac1bb10a6074a051d49507f6080a03cc079138224e495280a32dda1022051c5e3169d01e6004871519662d5c63387b70c16059401e807919aa1fb44a588e92e02329203cc00919aa0024b72800116ae182c1c182d5129623a4652800925f21a3caf78cd080a3002403c401f897e00264028008802f007c00b861b00a1020eb418082813f13bc9a0408d864a0fa41d3402f805e461486c81d923dd01fe26a828d2ffd01be0db860b0c0a023202dc18508a216d202bc0570866386c26d8e3280af2eec26b8bda8007015c3b580030bba2f5a02bc057100a2f5a02bc5e3173d013e1f5849109a50086010852f30a5010e160808e805300a4312861d222500fe1b8812a805f26540e08426805b00244044029a222186c8874017809e47b2004c00907ae005c96289c90259002601f87d7011e027c03783df005a002401487e50e72000402b830b161216e42da869b2c825bec3c5877d0a92150402d941500865fb448087370e5e0932004c09f000200fc0478187001217e405c802987ea01ba004c06f07ea00a43e2803f013e000404780090ca2061c0498a3a805300fc04f806f000200240c383df0fd20fd4014813501690026037809f0002061c1ef803f0fd2002405183f5147e04d451d40098f8a027c0378001030e024c016800907be023c01f87d707ea277451d830b0c3e0dfc2f5802f07ce0e82016c07f013e01bc047800107be000c01f802d100602fc68540f58bb6099203fc03f1006210c6b4406f811e1714037808f01ea48f403f40f580de02ca05fcb9d152e308a04fc03f052a52b4037807f8bb60362037c843007d015e00485a0807f00fc3fd880500ad00fe2ed803e809757d4c2a8aea807f1fec1228805007e012c02b85ad02e9012e02588050bae015a025c00300de399ca568001247220145d183f5011e07bcaa485a106c213b4721403f8ff6200c122803f005a39d201fc645013e52b4373803f005b201413b4003900a1dac0828003017e17146e74003820a03d4402876b0dc6041403f84d9005a01fc26c8b7d0096041407f80f507ba200c6c5880507263fb43be87ad26a6252496080bf1a9e303475983c502ce05b492a952900060d1c294919e817f20142ed876a809720143b585db009500b61ee83890e1e0e2c188802d144652f2025c07f09b20f741c480bf100a1dac07a80ff020a1b8c5be8d4f07ce32140258c0d0e1e0a1418892df144600b2025c8031b1620143b580ff020a01fc26c80f5017e1b8cba7804b2d8a25347f687c31bce18dc5be8d4f0efa1c5474584810b69041603f94ad09b103fe03f84d9295a1fec40281050ed503d607a807f09b202fca56880510061fecb72876b01fe17e42f982ef1d5103fe0b3876b01fe04162ed8df281ff362c3b587150bb60f846a78c0d078a4bb43b4893681eb01fc26c94ad07ba03d41f084b310ae08c207ac805017e06dc03f84d907ba52541fd83e1096248e436a88c906d102fe40280bf0ed501fe402876b00fe171407f407f900a0cec000880301ea0f5c3738c0b2e2248f4b20807f16fe17845cf407f867600046c5876b03de17e403f83fd292a284c08295bb046a102a03fc51b2a7a2bec083807f1491041619d80011b161dac1fe938d292a0fec98595bb0d6a08d46068a3d0a02255a07ac805067600044018d8b0ed61fec07a810503de04246d085f902160ef491e8d4f2c8235ac280812922e25b0489c410b867659046b5812902150426402876b10061fec07a810503de059c19d8d8b07820c9408489372c8234f4085d13907ea4572084c76b0bf217cc2fb8ea9257638c2082c33b00022f6419d800110862e7a07ac805067600043b587fb2bb61b8c3b58105090603d2082c5f90be617dc75492c91c6103fe402833b00021dac3fd8017030e3ba407f8483177103fe00b8d7e81eb35ac2e98d4e81e7) (q (ReplayFast.packedGroup 6 0x362205ac0a1001e04c4027812f0276017c0a1860b0f6e1e8c091893b032502860078131009e04bc09d805f02860fac05081232dca057430580b52c8204a48b240a1801e04c4027812f0e4204ec02f81430c161edc1f587f512924b0404f8237073a1e8c497844d02ba030c1de839313da09a4ac680ba80bf087c056804f809e1efc0a18fed001e017a04fc09f025e14fc3df800107020cc409187ff02da04ec3df88cd026a02840078131028602e406483e503520becb7f80e1153e437204fc13b0fd2027c2f885fd0c1605b408d81630285027e09d87b7001e04c404f866901a200040ae81430f46532c1f58123129a252cadd811127f2220407f8d8b0ee2575c09b80db2b760ddc1c18397260a0fec06e87092b52504a06ec15d1b161e5c0e29621041e0d5409480b481b756ecc23935d0dae5b7c1cb837681a3027c334800f02621c8409d87b70fd203440a196e52996048c4a6816925da21ec9fc890301fe1d8c2b79553041e04dc1138d8b0c9635f409c982f0c9a1bac085816d026a10445ef409f822a1f0c66581150f860444091800f026204ec3db87a302b9003e09d81010286036c0ae9731025e182c3db800f02460fa404f81152fbe03fca3797c6813f050c0ae871b02c9003e0c9813b0202050cb98812f0c16036c24a95bb274a0a3c08a8d8b01ba003c11b80b50b0e027c09a84970e121784085400f801e4ad206ec0ff0286182c0ae80dd06e64fdc508823481bb04dc10b82270d5648c206dc0dd01b5040e1ed810281bb047409a8737075a08e409d81010286182c08a87b92dca048c1f487f512924b04b72812302860fa41d6839302d24b4c07f848d07b60c44a5d82270d560ffc06e91d4823b0eb411c813b0202050c30581150f725b9409183e90fea2524960894d120624c4113955302074b4c07f4101800202c4013814501b7170409740b1a93e0002025c73300950276bb887ff002501f6090888906ee212c965403185ae08b44dd4025804a0ef4244823113e6027408c80ab0061009603e84890366563401283bd033e41cc06a81dd00a101f6244807d2b1a06cc0cf9060804b5634abc8025023a54a4bec407d891206cc0d59062805b0644016966301b60404add83ff2dca070c058851a805b169406d81012cc6040c03e944707fe0e0cadd92c527065b9436d86d7040e102c59b8105168e2ce45a187210f3a1ebc56787ed0d0e252c3ad88e9005a1f342c1863083230724b31878d2cc6111cb3181a7032241ca0e4d6632da2046428d41c3a33a49ac0e191fc835b08942fc8202835318b42d0419380da06262e585d1016902c6058818c82a306140a840d3862e034c253418585261844004417baeee052a0b8cb850bc6064a073c5ad00a101c617780508073000c2c181570f2a1f1401c818f00e2043c19494d7039a052c057d75528b501c601c818f0006055c3ca814f02861ebc2cf859d0b060c9403881cd02961f2431b8933125a1f4c47b81612a924aec0848547032500e600181570f2a050c38a814f0fd2160c16883e7015e59dc11583bd017e0e0c0738329288600e2073c14f0782043a057c003048a1ebcba78171015e063c0a78343021d02be38a81f30f5e160c98186ef015e165c49f88e90f921a3c1d7826b01ce55240ea83e70bc62d9a073c17b07ce039a0bdcb670b922da20b8cb5516de5bac5b040238bc6174401141638c22000417780ac82934e5405641458c221fa401641398f261a2c19e40b989920b44881944729da0daa00cc90311ee5db4b8a823705fe0062039c48512920f0ca8a93af2561013e2e08000807702e401d973d028900ee03980b9052e1bcc39c804f047600ec2e3824710d21ea40c4802d0c22051c00184b90d9605ecaa4816280770a5c027823b00e61c6405c86f302e204e4308814700060fac2e8803b1afe1364177830f06ce51aa0a3c44f015904e605c80998e7200b2027c07301725b9426c83cb0002000c1f5803b009e05ec18081390c1a18140a3403b84f61c6418086f3258e1e74b39894101324c0c43988f70422084c3da82e310c61d0c52e803b0479051e0c292bb02c504e692583f324d5013e39c800100060fac26c83cb04f61c6418086f3009e182c3db9853268e15840168a3724da25344a581ad0352061423486110d0e08dc12b886f119e553461698130292089c0c488bd0cd6025c09c81c90ae1034612580ac80e702e4039803d049e24e49528cd70e2a051c06896e500f2174465f95492f0903469ca817b09ce02b2039c0b919ae1c540a380730006113c05680d102f5093e4e081468497184401640b98172051c3ff876b0baa328a05cc5c101720c043ff876b0bba05c4000800309764e0cb6e83f507e6511c4c640b98ffe1dac12585c109b202e418086f30cae250447b95cb05be380a125c7ff0bae1daa123c27f07ce1c843f7417b886a05ea122c245177a05445d195490bbe2e0a122cba30b92054204dc09b0151076e0ed828081b3061c1868119086d00e620b8038808703645c2936317390026004804280af002402b40a9801202a2120c009285508fe004828a80cf0024033406d801201b2006c009001900e6004803881430024050423b80120c4a0c6c009031905be004816e8473002421c42338012091a117c0090551021600480848453002467540ad801202b2113c0090539) (ReplayFast.packedGroup 6 0x1640a587c302ae14dc2b6945f2e024be407d97e3022e10bc21893bf08521a1c3989753108a063c11b8089009a031c27f92a105c9016602c8151033200640b8935b129a240c0ba8d1500890196add814e80b307c40ab808f002a059c2e995db021100660f08019017e06640ba818502a2055c2c3805902c202a48ee97f7129623a407d8065029501660ab8019017e06640a887db00b2252c273804f011d01660ba858702a21ebc47492f91baa1a1c04d80c2803306640a881750f5e055c0288097011e17c4273894b119e23a497592f9085e1a1c56580bb00de02d200ac051002a053c02c89492582252c0cc815102ea1ebc3e887db00321e5c19283c1082a0eac0c786c504fa0414bef814b0abe1a1c05d80e30201006602c894b11d206640ba810f01d62ccc05d804500110056add8059129623a406680cf0296233c4a6819902ea041400c810b0d0e0114047858b022205c400a8156822308bc03480c2821705d447480eba5f2055a072d6e5021d00660a588f7120605d468a80bb0de605c4431818f0e6e0062067c19902ea05442f8808f02ae011405d92f8819b01640ba81991296055c4749701070657ba02cc15102ea1ebc02c814f019a4eac3f6814b0e4212540c740cd82a206649ad8171030a02a42f8808f0143013c0f04059815e02840ab80af02a205d43d797f1031e0e740cc8059019a5f7c11240cd875a0162057c325021e02bc0a881750f5e5fc40c793ab075a052a057c1510332061405485f1011e05449ad817102ea055c2c38325021e1d8c3d797f1031e0eb40a58045017602bc3be92b8814302840a881750f5e5fc40c78199112a0eac13e81052fbe01640ab40a1833205440ba87af2a5a063c0ab88e902ea05443e887950a6e4be4a60817a80b314dc0ba879502a21f440a58637019e26842f880bb008a023a007c7db01d6016404e400b82ea0fc4005810504fa0fec087832502a20e0cb758797031e003c49692c110fe0eac1a88167024a12ca007c10f0f2e05443d787cb0d0e55640508045117e055a005c175021e0c940a887d52dd6063c142810f0f2e002c0a8838307f25f7c066814b01ca1c6c11b96db0216011403f800f1296023c24b888b02c1042e0a887af0a9a055a081c06f0a1e0262011c739004500e639c803880871ce4021400faf9e003a080c2c7001d01ae035800e81ff2394007401d803a003a07dd7ad001d01a6034800e81c713a400740e182fa003a06fd751001d037639c81ea81b70c8400740d18ee6003a065cc4b001d0326268800e818b4f0400740c39156003a05dc73903cd006e00d800e8173602c00740b59b52003a050c7390399027e255800e813b122c007409b85d6003a04ac755001d0236395800e80ff1c1400740798e02003a03bc527001d01be288800e808b201c007403b8ffa00ea011c04500ee01e4011818f034a18342a092b90281008e1ce806f004501e6302818f0b922d3a03bc03b008a01dc661813d0b92329a03bc03b027a01beaa48094808b00ec0378045027901be037860b008a0652037c18f008b00ec03785ad0b9a179c03b8045013501be037800f2dca01e2037c03b19862d6465a85f30c12333464a8ca7009e177c6444045891e143c17897352cc613c43979331236500ee3ff87bf119a00eca4382a712c2003cb6e83f50492011201dc2c300de572c04e800f0ffe5b741fa83d5011e01fc01d8be480ff521c3f485dd02a205040d081ef0bee1a3c907407384360c62022c30b011d00a602282dd0052037c86f406f80de57b419b822280df1efc08882d1290e57ec53e406d83ba076a02dd6ef00b5008e0118b6c80bf1f14996405d8fd201ba020c79308310086000823e801f0624020806d0042003caa485e504290106010800f00ba01046c587ff00be01fc5ce8e3d1cea32846b483e90c16536c03989491a160e9419483ad184639a41cd83db0a56398203fc05f0ffe362c1ce96e52b76032c010800f1cea32846858c23092a0f3c37e93d11cd1017e3ff800f1b1600845ce8e3d1cea0fac3d9860b2f6a2524960805f1ad25b94add8d0b268e308a02fc829001d010610f80210081017602a821f0441015630880c4809f025c0bc40218bc6003e0c9800f0042050c027805502da1ffc097860d257604d202ac04f0042050c00785f90bee04bcb638134809f017c09a804f025e00840a1805502620174091893b0302038a02ec02102860154098800f05de0574027812f064a05a443d87af1b15015600782ef02ba013c097805f026a00840a1854100aa16ec9d284930246042c1f483bf01fe15042dd849f0dba1b543e297df00fe017202ac00f05de0574027812f00be04d438f80210286023407f809f00aa048a04fc02100b50236add80210286013c097812307d2059c00782ef02ba5f7c08a887512924b04104808c80bf4aec007404f801e1ffc0b687bd295204c401081430d5a1ccc76b8135288e032488283e502465b741fa81ce8043003c2a087db01f5003e09d800f0262027c11b804f025e1edc390805f02860fac30587f5129a21cc0508021026a032449782e9024609e49ae40218142003c098804f025e1c8409d805f0286182c3db83eb0fea2524960894d27f2087c0b680b502ba5b9409192d302d20ab408180ff0ec60c1caa9820f026e5d8408d80210b9e1af4085864f0822)))) (q (q (ReplayFast.packedGroup 6 0x1df47f68008804b572c0b1401fa632004200ec187003900460058040801b0034001801103ae074403040118006004401e80368023000c01f802f091200340cd8197004a4172006c02f003a007c001862d03f607f41fe803f09120044004833b07260ddc02191c522fe475c00290732392053401a80f1071a5f9c00691d880870fd406a803703ba06cc830403d87ea0072017c7dd00120cec3ed87d90ef2007400f8003005e40847d383a902d605a41f58a0d141200f466583930c5a0ff41219005206e3ffc150815908ae5f9c07c862f206100be3ee87db0fb21e0c3bc801d003e000c01781d7075205ac0b4805d0c1a355431680490aee33c42178d672e8a0112017c0031f3607747b640118fba000c9ae93a50dae1b7c00e8011007d007e00f801c8017002c017403f81d200fa020c02b065900e60e983eb00e500ce196802f80da0182010c3db004100ae19f89ae80430f54004401d837e0794001400f801e0f3c1e58106801f2f741e8819c801b115c4924009801a0fd400683fd00020024357800f031a007429c84c105890076007818d001a0ff4004930907f60004b97818700060074042876700565254017802100a601f4429402fa90e5b1c025402b801a0ff4007818d003a02143b38009261200040c380030ffe013c0108a1300a500760078001000600742fb860d03161ffc114401d801e003400493090002000c00e81b103790076007800d00124c24000801d0362446a00ec00303b206c485e400f801a00240008003001e43bc00dc1b5006646740ec90fc801f000400683fb0012061c24c8080801b006c0008009001a0fe400789cb0402214c18d831100f9006e0008009001a1abc00183ff260a078c244801b035606c4b8e401b8d5e000c4e5817309122604ae99186801b003c006800100060066a098015a82a07740e58a66801f5904004400d8002002408982bd0d5e122413480a7052e000c1f8802f000604cc05b800b0d760d244d781c704324332005c06d0396077c8604009800200240df8002801300241fa8001006e000a004c001077a000c0048231067212240dd4009803e1ffc0fe83fd031a0ef4004800b034616e2005c9d10b7100261148001000600240068605001606cc839400d801a2b8c086400d879e0f040af400b8002000c7d3848902550026001816902d600341e78ce0800f0ff404f808d00fe0fd46c24003830a002402280190006014405080088007000c00780e7002a05c438a87af000e1bbc3c88b5d0166002c4d28533027e2504303890311ee2e4c21295491736010c1938b4f11e20c0400d400b96ba001c00583c316cd006e5b395bb1679003e00180190012003c1de80450f5e001c3c8800900e204fc02881e10bc6013c26e400f8012005402296e516ce0c1c1078329000e01c45c9801b1732554c59e8963078e2d3c289800e80371bbc3d787910f9e18d408f869503ea149448788bb2d52157449f88f310420e7cc244019974600562f18006801f0eb45cd400bab76019a003c15102ea1ebc00c80070fda00540c2800b00ae552408485e102ad002e00a92bb0016003c00a826b06621f14ae182b88017003c00a87c502a200640ba87af000e1fb400584c9073a18449a8855b05a24e9406983ed113e228430785ad2b864d9c00d80d7010e020c2c080fd0b3e221a00dc737256a0fcc9a5400f802a0544005800f007200ac028854113124ca2007c045001705440ba87af0032001c9a887ed002a023c0e0845f0fb60bbc0b892c90932003c0a7821d0e6e006c04e8069035a0be4005805f0305006e0c28098801f061404c801502a200640ba87af000e1fb40e08385011e117c0b8801d0145001e007814f01ca0164022800700b201a4007814f066200543e2808f00361a1c06880bd2589006e4a588e902a205d43d793d302ad001e02c804500ca016400d818f009a0414034800f029e0cec3ee80150f8a01040358007024d01ae035893b03e101ae19d8a292df603b4af9840b07e203ba020c08f00b2003c0a7894b11d2253448180150f8a05d40a885f5038205c42a0804080cb013408283cb001e053c0ba815100b21f744a588e9129a240c00a87c500ca023c03585411276049cb7d80890bea05c4020c885003a052c02080be811349ac1fa815280d70cec0a8804d020a01941e5800f029e01643ee80150f8a070493583f501c2024c0a9406580b2011200dc00f029e0cc48178105001e053c24a814b00b2253448193f902ea0544b7280cb00d2043c00d95d7046e02fc49380790d0e01ac06f4059801e053c198894b11d2253448180150f8a05d402c849502965db411b837907065b94bb48797021d0166007814f129a23dc00c8015031e56ec08281ed0de6218c3a186870176533c0b884fb02125524028404d80ca003e028894925820544026801505de043c19282ad031e05d43d7879712961f441e083ab0d9209f41418923020a5f7c0a5815707820c944a58881129a240c3e284c5307e14f429d83830182017cbb6800e809b00540b3804d26520582026c39d02dd006600a81510e421c7c38d818f02e24e2c0a5401582ae054400c871b02961c840c795590d0e00540b393a5029e1b040cc81750fa24be44d0892b254a02ba00cc015033205440ba87af037206bc00c817104824d6c4a6894b10e6230447b88cf11d2) (ReplayFast.packedGroup 4 0x1ec106400b836e00340db96e50016003c01987dd09125904a09400fadca4c24add883b0016003c42c8538801f0fd4029400b88aa000c007800b007600e2007c00b002200ac00685390006006401d83f507f656ec06c801b04660fac007401180560034001800b003e0044b31802307fe0f4c00a40238056000c008800b001a007c022802507e257b401695fb03960774011918105b2268a017c3d3000100ae308803b02910096308803b004a0114015800103fe02b2015c003004a57bc005803b07f60fe4add8011000606fc00c802d288e072c0ee802304d6460c180808a804b0fc4af7401f803e000a005d2b507ea4e94add80b1293e002c00ac0032c820052005d49f0002000cac7800b293e000401580028033011401780090032009402a800d2b1a03ca017c02500aa00340bf833100320fd409683b2804b006417785410f8a55240048385066256ec051862d07f6104c1bc96cb2be6037433286d50b6900663ff8163004a00bc006952f000600dcb688119003100de0b1800d004a00bc02d9446805f1ffc0b180110005009601297612d324ae43c5802f2b1a0fec1fa80ab06da018c004402f804a013cb4c976125721df401792bb0fb600dc01e86310a1a25c4a28403d80062bec5148a1a806f000c03a863114520042017d2b900b6)) (q (ReplayFast.packedGroup 3 0x16002800f0efa000c00583f5003a00642da84930029003e001800b00120ca405e400587e60fc41fa8021000200bc048833b0652009c308801b001e1de43ec87db10665a7c04c8103004619ec76c8095200a3ffc79690370656098481e803508d60014436400f805e0fc404880270c22000400f83f1012200bc01386110b42006c00983f506160084070820b01920fd4007807700de5eca007c3f307e20fd407b800f002d008eac781e8803f170404c401b805e0fc404880f5004d005607a808e80230024000800b0005003e02381550042000419d8329057600a47f681e500620ddc3e181772a860d9432e824d01fe) (q (ReplayFast.packedGroup 2 0xddc1168099040a0c7400489bd000e004a004c15b00f2036c05c80df279a55e2001c003002200040028389014a1704b72800d0d360b341fe83930132031418e400380225b940068019030d000600086110ffe051cb7280190039000600280010006002c007800880030014000800f87260ffc03482f30131) (ReplayFast.packedGroup 0 0x280112df20e4c1c483070002000c0fc81f70b82)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34138 : (runProg 6 (evenMask 217) (s34138,get4 s34138 0) p34138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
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
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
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
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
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
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h64 h75 h78 h91 h95 h96 h106 h111 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s34138 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3304 128),Z6486,(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4380,(R Z7455 u95 95),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),Z5113,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2415,(R Z5713 u106 106),Z2415,Z2415⟩⟩,⟨⟨(R u68 Z171 68),Z3566,Z6791,(R u68 Z171 68)⟩,⟨(R u53 Z1041 53),(R Z4564 u106 106),Z7797,(R u53 Z1041 53)⟩,⟨Z1871,Z5250,Z1871,Z1871⟩,⟨Z2661,Z5791,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z366 68),Z3787,(R Z7003 u95 95),(R u68 Z366 68)⟩,⟨Z1186,(R Z4684 u124 124),Z1186,Z1186⟩,⟨Z2044,(R Z5370 u124 124),Z2044,Z2044⟩,⟨(R u117 Z2780 117),Z5865,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z645,Z4114,(R Z7189 u75 75),Z645⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u95 95),Z5000,(R (R u91 (R Z1393 u75 75) 91) u95 95),(R (R u91 (R Z1393 u75 75) 91) u95 95)⟩,⟨(R (R Z2241 u75 75) u111 111),Z5564,(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,⟨(R u121 Z2939 121),(R (R Z6222 u75 75) u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3357,(R (R Z6592 u95 95) u111 111),(R u65 Z26 65)⟩,⟨Z897,Z4418,Z7526,Z897⟩,⟨Z1744,(R Z5151 u106 106),Z1744,Z1744⟩,⟨(R u46 Z2467 46),Z5734,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u65 Z214 65),Z3613,Z6833,(R u65 Z214 65)⟩,⟨Z1098,Z4592,Z1098,Z1098⟩,⟨Z1924,(R Z5273 u106 106),Z1924,Z1924⟩,⟨Z2693,Z5810,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z431 65),Z3835,Z7058,(R u65 Z431 65)⟩,⟨Z1231,Z4716,Z1231,Z1231⟩,⟨Z2068,Z5390,Z2068,Z2068⟩,⟨(R u53 Z2821 53),(R Z5994 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z663 14),Z4164,(R (R Z7260 u75 75) u95 95),(R u14 Z663 14)⟩,⟨Z1450,(R Z5019 u106 106),Z1450,Z1450⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5585 u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z2955 57),Z6270,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3424,(R Z6722 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z945 91),(R Z4504 u124 124),Z7645,(R u91 Z945 91)⟩,⟨Z1797,Z5174,Z1797,Z1797⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5759 u106 106),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z280 u78 78),Z3684,(R Z6902 u75 75),(R Z280 u78 78)⟩,⟨Z1121,Z4617,Z1121,Z1121⟩,⟨Z1973,Z5290,Z1973,Z1973⟩,⟨(R u53 Z2726 53),Z5828,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z518 u27 27),Z3877,(R Z7086 u95 95),(R Z518 u27 27)⟩,⟨Z1293,Z4913,Z1293,Z1293⟩,⟨(R u121 Z2121 121),Z5414,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2882,(R Z6066 u95 95),Z2882,Z2882⟩⟩,⟨⟨Z710,(R Z4216 u106 106),Z7330,Z710⟩,⟨(R u14 Z1506 14),Z5038,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u46 Z2350 46),Z5672,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u121 Z3039 121),Z6329,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3501,(R Z6748 u75 75),(R u4 Z153 4)⟩,⟨(R u4 Z989 4),Z4540,(R Z7724 u111 111),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z5199,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2607,(R Z5775 u106 106),Z2607,Z2607⟩⟩,⟨⟨Z332,Z3738,Z6941,Z332⟩,⟨Z1146,Z4656,Z1146,Z1146⟩,⟨Z2007,Z5332,Z2007,Z2007⟩,⟨(R u117 Z2747 117),Z5845,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4074,(R Z7139 u95 95),(R u68 Z589 68)⟩,⟨Z1329,Z4948,Z1329,Z1329⟩,⟨Z2194,(R Z5542 u106 106),Z2194,Z2194⟩,⟨(R u57 Z2917 57),Z6145,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z733,(R Z4274 u106 106),(R Z7408 u111 111),Z733⟩,⟨Z1544,Z5066,Z1544,Z1544⟩,⟨(R u46 (R u14 Z2366 14) 46),(R Z5695 u124 124),(R u46 (R u14 Z2366 14) 46),(R u46 (R u14 Z2366 14) 46)⟩,⟨(R Z3180 u64 64),Z6410,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 (R Z3311 u124 124) 128),Z6537,(R u1 Z11 1)⟩,⟨(R u65 Z845 65),Z4389,Z7474,(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5130,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2419,Z5717,Z2419,Z2419⟩⟩,⟨⟨Z175,Z3582,Z6798,Z175⟩,⟨(R u117 Z1058 117),(R Z4570 u106 106),Z7806,(R u117 Z1058 117)⟩,⟨(R u53 Z1887 53),Z5257,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2667,Z5795,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z373 68),Z3800,Z7010,(R u68 Z373 68)⟩,⟨Z1198,Z4692,Z1198,Z1198⟩,⟨Z2052,(R Z5375 u106 106),Z2052,Z2052⟩,⟨(R u117 Z2785 117),(R Z5869 u124 124),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z649 u78 78),Z4120,(R (R Z7193 u75 75) u95 95),(R Z649 u78 78)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5004,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2247,Z5568,Z2247,Z2247⟩,⟨(R u121 Z2943 121),Z6236,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,(R Z6642 u111 111),(R u65 Z30 65)⟩,⟨Z905,Z4478,Z7540,Z905⟩,⟨(R Z1762 u106 106),(R Z5156 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u128 Z2497 128),Z5745,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u14 Z230 14),Z3635,(R Z6845 u111 111),(R u14 Z230 14)⟩,⟨Z1103,Z4600,Z1103,Z1103⟩,⟨Z1937,Z5277,Z1937,Z1937⟩,⟨Z2705,(R Z5815 u124 124),Z2705,Z2705⟩⟩,⟨⟨(R u14 Z459 14),Z3854,(R Z7065 u111 111),(R u14 Z459 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4721 u124 124),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2077,Z5395,Z2077,Z2077⟩,⟨(R u117 Z2835 117),Z6010,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),Z4174,(R (R Z7275 u75 75) u111 111),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1471,Z5023,Z1471,Z1471⟩,⟨(R Z2293 u124 124),Z5659,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z2981 121),Z6286,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3430,Z6732,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z958 91),(R Z4514 u106 106),Z7650,(R u91 Z958 91)⟩,⟨Z1805,Z5181,Z1805,Z1805⟩,⟨Z2581,(R Z5763 u106 106),Z2581,Z2581⟩⟩,⟨⟨Z301,Z3696,(R (R Z6908 u75 75) u95 95),Z301⟩,⟨Z1125,Z4622,Z1125,Z1125⟩,⟨Z1977,(R Z5295 u124 124),Z1977,Z1977⟩,⟨(R u53 Z2732 53),Z5833,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3882,Z7107,(R u4 Z551 4)⟩,⟨Z1302,Z4923,Z1302,Z1302⟩,⟨(R u121 Z2128 121),(R Z5522 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u128 Z2893 128),Z6082,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨Z714,Z4226,(R Z7350 u111 111),Z714⟩,⟨(R u14 Z1510 14),Z5042,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u46 Z2354 46),Z5678,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R Z3073 u64 64),(R Z6340 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3527,(R (R Z6761 u75 75) u111 111),(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),Z4548,(R Z7736 u95 95),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),Z5223,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2613,(R Z5779 u106 106),Z2613,Z2613⟩⟩,⟨⟨(R u4 Z339 4),Z3757,(R Z6956 u111 111),(R u4 Z339 4)⟩,⟨Z1155,(R Z4662 u124 124),Z1155,Z1155⟩,⟨Z2022,Z5338,Z2022,Z2022⟩,⟨(R u117 Z2752 117),(R Z5850 u124 124),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4084 u106 106),Z7152,(R u14 Z602 14)⟩,⟨Z1335,Z4971,Z1335,Z1335⟩,⟨Z2207,(R Z5547 u106 106),Z2207,Z2207⟩,⟨(R u57 Z2922 57),Z6162,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R (R Z756 u75 75) u95 95) u111 111),Z4282,Z7428,(R (R (R Z756 u75 75) u95 95) u111 111)⟩,⟨Z1569,Z5074,Z1569,Z1569⟩,⟨Z2403,Z5700,Z2403,Z2403⟩,⟨Z3211,Z6442,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3327,Z6546,(R u1 Z15 1)⟩,⟨Z869,Z4394,Z7502,Z869⟩,⟨Z1712,Z5140,Z1712,Z1712⟩,⟨Z2454,Z5724,Z2454,Z2454⟩⟩,⟨⟨(R u1 Z186 1),Z3589,Z6818,(R u1 Z186 1)⟩,⟨(R u117 Z1065 117),(R (R Z4577 u106 106) u124 124),(R Z7824 u111 111),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),Z5262,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2672,(R Z5799 u124 124),Z2672,Z2672⟩⟩,⟨⟨Z384,Z3823,(R Z7024 u111 111),Z384⟩,⟨(R u96 Z1210 96),(R Z4698 u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2059,(R Z5381 u106 106),Z2059,Z2059⟩,⟨(R u117 Z2789 117),Z5954,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u14 Z655 14),Z4142,(R (R Z7224 u75 75) u111 111),(R u14 Z655 14)⟩,⟨(R Z1420 u32 32),Z5011,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2258,Z5572,Z2258,Z2258⟩,⟨(R u57 Z2947 57),Z6250,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3388,(R Z6664 u111 111),(R u65 Z34 65)⟩,⟨Z914,Z4490,(R Z7564 u111 111),Z914⟩,⟨Z1770,Z5164,Z1770,Z1770⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z5751 u124 124),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩⟩,⟨⟨(R u14 Z248 14),Z3642,(R Z6860 u111 111),(R u14 Z248 14)⟩,⟨Z1113,Z4608,Z1113,Z1113⟩,⟨Z1954,(R Z5282 u124 124),Z1954,Z1954⟩,⟨(R Z2716 u124 124),Z5819,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3861,Z7072,(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z4726 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2081,Z5399,Z2081,Z2081⟩,⟨(R u117 Z2845 117),Z6030,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u46 (R u14 Z671 14) 46),Z4184,(R (R Z7290 u75 75) u111 111),(R u46 (R u14 Z671 14) 46)⟩,⟨Z1481,Z5028,Z1481,Z1481⟩,⟨(R u46 Z2302 46),(R Z5664 u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u57 Z3001 57),Z6306,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3472,Z6736,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z973 4),Z4524,(R Z7675 u111 111),(R u4 Z973 4)⟩,⟨Z1815,Z5188,Z1815,Z1815⟩,⟨Z2598,(R Z5767 u106 106),Z2598,Z2598⟩⟩,⟨⟨Z316,Z3721,(R Z6923 u95 95),Z316⟩,⟨Z1129,Z4634,Z1129,Z1129⟩,⟨Z1986,Z5305,Z1986,Z1986⟩,⟨(R u117 Z2738 117),Z5837,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3886,(R Z7115 u111 111),(R u4 Z560 4)⟩,⟨Z1311,Z4929,Z1311,Z1311⟩,⟨(R u46 Z2147 46),Z5530,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u128 Z2900 128),Z6110,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z718,Z4239,(R Z7365 u95 95),Z718⟩,⟨(R u14 Z1520 14),Z5049,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u46 (R u14 Z2358 14) 46),Z5685,(R u46 (R u14 Z2358 14) 46),(R u46 (R u14 Z2358 14) 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6362,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3534,(R Z6770 u95 95),(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),Z4552,(R Z7751 u111 111),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z5227,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,(R (R Z5783 u106 106) u124 124),Z2639,Z2639⟩⟩,⟨⟨(R u4 Z346 4),Z3763,(R Z6979 u111 111),(R u4 Z346 4)⟩,⟨Z1167,Z4670,Z1167,Z1167⟩,⟨(R Z2027 u111 111),Z5356,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u53 Z2756 53),Z5855,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z615,Z4094,(R Z7160 u111 111),Z615⟩,⟨Z1339,(R Z4976 u124 124),Z1339,Z1339⟩,⟨Z2215,Z5551,Z2215,Z2215⟩,⟨(R u121 Z2930 121),(R Z6178 u75 75),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z783 u32 32),Z4298,Z7438,(R Z783 u32 32)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5084,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨Z2407,(R Z5705 u124 124),Z2407,Z2407⟩,⟨(R Z3234 u64 64),Z6462,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3351,Z6561,(R u65 Z22 65)⟩,⟨Z885,Z4407,Z7510,Z885⟩,⟨Z1734,Z5147,Z1734,Z1734⟩,⟨Z2459,(R Z5729 u124 124),Z2459,Z2459⟩⟩,⟨⟨(R u65 Z207 65),Z3596,(R Z6826 u111 111),(R u65 Z207 65)⟩,⟨Z1087,(R Z4584 u106 106),(R Z7840 u111 111),Z1087⟩,⟨(R u117 Z1911 117),(R Z5269 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2680,(R Z5804 u124 124),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z418 65),Z3829,(R (R Z7044 u75 75) u95 95),(R u65 Z418 65)⟩,⟨(R u96 Z1217 96),Z4703,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2064,Z5386,Z2064,Z2064⟩,⟨(R u53 Z2810 53),Z5970,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R Z4150 u106 106),(R (R Z7245 u75 75) u111 111),(R u46 (R u14 Z659 14) 46)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5015 u106 106),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2267,Z5579,Z2267,Z2267⟩,⟨(R u57 Z2951 57),(R Z6258 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3413,Z6682,(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z938 u27 27),Z4496,Z7633,(R Z938 u27 27)⟩,⟨Z1787,(R Z5169 u124 124),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5755 u106 106),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z3649,(R Z6892 u95 95),(R Z275 u78 78)⟩,⟨Z1117,Z4613,Z1117,Z1117⟩,⟨Z1966,Z5286,Z1966,Z1966⟩,⟨(R u53 Z2722 53),Z5823,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z500,Z3873,(R Z7079 u111 111),Z500⟩,⟨(R u121 Z1280 121),Z4905,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),Z5407,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2859,Z6050,Z2859,Z2859⟩⟩,⟨⟨Z706,Z4198,Z7301,Z706⟩,⟨Z1498,(R Z5033 u124 124),Z1498,Z1498⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5668 u106 106),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u57 Z3013 57),Z6318,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3493,Z6742,(R u4 Z146 4)⟩,⟨(R u4 Z982 4),Z4532,Z7695,(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),Z5192,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2602,(R (R Z5771 u106 106) u124 124),Z2602,Z2602⟩⟩,⟨⟨Z327,Z3732,Z6935,Z327⟩,⟨Z1134,Z4648,Z1134,Z1134⟩,⟨Z2001,Z5312,Z2001,Z2001⟩,⟨(R u117 Z2742 117),Z5841,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3935 u106 106),Z7131,(R u4 Z566 4)⟩,⟨Z1322,Z4936,Z1322,Z1322⟩,⟨Z2160,Z5538,Z2160,Z2160⟩,⟨(R u128 Z2905 128),Z6122,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z722,Z4248,(R Z7395 u111 111),Z722⟩,⟨Z1533,(R Z5055 u124 124),Z1533,Z1533⟩,⟨(R u46 Z2362 46),Z5691,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6390 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3548,(R Z6784 u95 95),(R u68 Z167 68)⟩,⟨Z1023,(R Z4559 u106 106),(R (R Z7779 u95 95) u111 111),Z1023⟩,⟨(R u68 Z1860 68),Z5233,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2649,(R (R Z5787 u106 106) u124 124),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z353 4),Z3780,(R Z6992 u95 95),(R u4 Z353 4)⟩,⟨(R Z1179 u95 95),Z4678,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2032,(R Z5363 u106 106),Z2032,Z2032⟩,⟨(R u53 Z2760 53),(R Z5860 u124 124),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z639,Z4106,(R Z7178 u75 75),Z639⟩,⟨(R (R u91 Z1389 91) u95 95),Z4994,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R (R Z2237 u75 75) u111 111),Z5557,(R (R Z2237 u75 75) u111 111),(R (R Z2237 u75 75) u111 111)⟩,⟨(R u121 Z2935 121),(R (R Z6200 u75 75) u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u96 Z794 96),Z4307,Z7447,(R u96 Z794 96)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5104,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2411,(R Z5709 u106 106),Z2411,Z2411⟩,⟨(R u128 Z3293 128),Z6471,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R u96 Z3305 96) 128),Z6493,(R u1 Z7 1)⟩,⟨(R u1 Z819 1),(R Z4382 u106 106),(R Z7456 u95 95),(R u1 Z819 1)⟩,⟨(R u1 Z1668 1),Z5114,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2416,(R (R Z5714 u106 106) u124 124),Z2416,Z2416⟩⟩,⟨⟨(R u68 Z172 68),Z3568,Z6794,(R u68 Z172 68)⟩,⟨(R u53 Z1043 53),(R Z4566 u106 106),(R Z7800 u111 111),(R u53 Z1043 53)⟩,⟨(R u53 Z1874 53),Z5254,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2663,Z5792,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z367 68),Z3789,(R Z7004 u95 95),(R u68 Z367 68)⟩,⟨Z1189,Z4686,Z1189,Z1189⟩,⟨Z2047,Z5371,Z2047,Z2047⟩,⟨(R u117 Z2782 117),(R Z5866 u124 124),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z646 u78 78),Z4115,(R Z7190 u75 75),(R Z646 u78 78)⟩,⟨Z1394,Z5001,Z1394,Z1394⟩,⟨Z2242,Z5565,Z2242,Z2242⟩,⟨(R u121 Z2940 121),(R (R Z6224 u75 75) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3359,Z6622,(R u65 Z27 65)⟩,⟨Z899,Z4470,(R Z7528 u111 111),Z899⟩,⟨Z1750,(R Z5153 u106 106),Z1750,Z1750⟩,⟨(R u46 Z2469 46),(R Z5735 u124 124),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u65 Z218 65),Z3620,(R Z6839 u95 95),(R u65 Z218 65)⟩,⟨Z1099,Z4594,Z1099,Z1099⟩,⟨Z1925,(R (R Z5274 u106 106) u124 124),Z1925,Z1925⟩,⟨Z2695,Z5812,Z2695,Z2695⟩⟩,⟨⟨(R Z436 u75 75),Z3837,(R Z7059 u95 95),(R Z436 u75 75)⟩,⟨Z1235,Z4718,Z1235,Z1235⟩,⟨Z2070,Z5392,Z2070,Z2070⟩,⟨(R u53 Z2822 53),Z5998,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z664 14),Z4166,(R (R (R Z7262 u75 75) u95 95) u111 111),(R u14 Z664 14)⟩,⟨Z1453,(R Z5020 u106 106),Z1453,Z1453⟩,⟨(R Z2290 u106 106),Z5586,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2956 57),Z6274,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3425,Z6724,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z948 91),Z4506,Z7646,(R u91 Z948 91)⟩,⟨Z1799,(R Z5175 u124 124),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5760 u106 106),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z281,Z3689,(R Z6905 u75 75),Z281⟩,⟨Z1122,Z4618,Z1122,Z1122⟩,⟨(R Z1974 u110 110),Z5291,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2728 53),(R Z5829 u124 124),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z519 u27 27),Z3879,Z7089,(R Z519 u27 27)⟩,⟨Z1296,(R Z4918 u124 124),Z1296,Z1296⟩,⟨(R u121 Z2123 121),(R Z5415 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2883 u64 64),Z6074,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z711,Z4218,Z7333,Z711⟩,⟨Z1507,(R Z5039 u124 124),Z1507,Z1507⟩,⟨(R u46 Z2351 46),Z5673,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6330,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3503,(R Z6749 u75 75),(R u4 Z154 4)⟩,⟨(R u4 Z990 4),(R Z4542 u124 124),(R Z7730 u111 111),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),Z5201,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2608,(R (R Z5776 u106 106) u124 124),Z2608,Z2608⟩⟩,⟨⟨Z333,Z3739,(R Z6943 u111 111),Z333⟩,⟨Z1151,Z4657,Z1151,Z1151⟩,⟨Z2009,Z5333,Z2009,Z2009⟩,⟨(R u117 Z2748 117),Z5846,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4078,(R Z7140 u95 95),(R u68 Z590 68)⟩,⟨Z1330,Z4950,Z1330,Z1330⟩,⟨Z2196,(R Z5543 u106 106),Z2196,Z2196⟩,⟨(R u57 Z2918 57),Z6150,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z752 u75 75) u95 95),(R Z4276 u106 106),Z7421,(R (R Z752 u75 75) u95 95)⟩,⟨(R Z1551 u78 78),Z5067,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u46 (R u14 Z2367 14) 46),Z5696,(R u46 (R u14 Z2367 14) 46),(R u46 (R u14 Z2367 14) 46)⟩,⟨(R u128 Z3197 128),(R Z6414 u95 95),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3317,Z6538,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4390,(R Z7476 u111 111),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z5131,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2420,Z5718,Z2420,Z2420⟩⟩,⟨⟨(R u1 Z176 1),Z3583,Z6800,(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),(R Z4572 u106 106),Z7810,(R u117 Z1059 117)⟩,⟨(R u53 Z1888 53),(R Z5258 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2668,Z5796,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z377 68),Z3801,(R Z7013 u111 111),(R u68 Z377 68)⟩,⟨(R Z1203 u32 32),Z4694,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2054,(R Z5378 u106 106),Z2054,Z2054⟩,⟨(R u117 Z2786 117),Z5871,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z650 u78 78),Z4122,(R Z7197 u75 75),(R Z650 u78 78)⟩,⟨(R (R Z1417 u27 27) u32 32),Z5005,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2248,(R Z5569 u124 124),Z2248,Z2248⟩,⟨(R u121 Z2944 121),Z6238,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,Z6646,(R u65 Z31 65)⟩,⟨Z908,Z4480,Z7544,Z908⟩,⟨(R Z1763 u106 106),Z5157,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2498,Z5746,Z2498,Z2498⟩⟩,⟨⟨(R u14 Z237 14),Z3637,(R Z6850 u95 95),(R u14 Z237 14)⟩,⟨Z1104,Z4602,Z1104,Z1104⟩,⟨(R u46 Z1939 46),Z5278,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R Z2713 u124 124),Z5816,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z464,Z3858,Z7066,Z464⟩,⟨(R u121 Z1268 121),(R Z4722 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2078,Z5396,Z2078,Z2078⟩,⟨(R u117 Z2836 117),(R Z6018 u111 111),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u46 (R u14 Z668 14) 46),Z4175,(R (R Z7280 u75 75) u111 111),(R u46 (R u14 Z668 14) 46)⟩,⟨Z1472,Z5025,Z1472,Z1472⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z5660 u124 124),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6294,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3452,Z6733,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u91 Z961 91),Z4518,(R (R Z7657 u95 95) u111 111),(R u91 Z961 91)⟩,⟨Z1808,Z5182,Z1808,Z1808⟩,⟨Z2582,(R Z5764 u106 106),Z2582,Z2582⟩⟩,⟨⟨Z302,Z3710,(R Z6912 u75 75),Z302⟩,⟨Z1126,Z4624,Z1126,Z1126⟩,⟨Z1978,Z5296,Z1978,Z1978⟩,⟨(R u53 Z2735 53),Z5834,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3883,Z7108,(R u4 Z554 4)⟩,⟨Z1305,Z4925,Z1305,Z1305⟩,⟨Z2138,Z5523,Z2138,Z2138⟩,⟨(R u128 Z2894 128),Z6094,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨Z715,Z4228,(R Z7353 u95 95),Z715⟩,⟨(R u14 Z1517 14),(R Z5044 u124 124),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u46 (R u14 Z2355 14) 46),Z5680,(R u46 (R u14 Z2355 14) 46),(R u46 (R u14 Z2355 14) 46)⟩,⟨(R Z3074 u64 64),Z6342,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3528,Z6764,(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),Z4549,(R (R Z7738 u95 95) u111 111),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z5224,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,(R (R Z5780 u106 106) u124 124),Z2623,Z2623⟩⟩,⟨⟨(R u4 Z340 4),Z3758,Z6965,(R u4 Z340 4)⟩,⟨Z1158,(R Z4664 u124 124),Z1158,Z1158⟩,⟨(R Z2024 u111 111),Z5339,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2753,(R Z5851 u124 124),Z2753,Z2753⟩⟩,⟨⟨(R u14 Z603 14),Z4086,(R Z7155 u111 111),(R u14 Z603 14)⟩,⟨Z1336,Z4972,Z1336,Z1336⟩,⟨Z2210,(R (R Z5548 u106 106) u124 124),Z2210,Z2210⟩,⟨(R u57 Z2927 57),(R Z6170 u75 75),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R (R Z757 u75 75) u95 95) u111 111),Z4286,Z7429,(R (R (R Z757 u75 75) u95 95) u111 111)⟩,⟨Z1573,Z5079,Z1573,Z1573⟩,⟨Z2404,(R Z5702 u124 124),Z2404,Z2404⟩,⟨Z3230,Z6453,Z3230,Z3230⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3331,Z6549,(R u1 Z18 1)⟩,⟨Z875,Z4396,Z7506,Z875⟩,⟨Z1720,Z5141,Z1720,Z1720⟩,⟨(R u46 Z2455 46),Z5725,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u1 Z193 1),Z3591,Z6819,(R u1 Z193 1)⟩,⟨(R u117 Z1067 117),(R (R Z4578 u106 106) u124 124),Z7825,(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z5266,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2673,Z5800,Z2673,Z2673⟩⟩,⟨⟨Z387,Z3826,(R Z7028 u111 111),Z387⟩,⟨Z1212,(R Z4700 u124 124),Z1212,Z1212⟩,⟨Z2060,Z5382,Z2060,Z2060⟩,⟨(R u53 Z2807 53),Z5958,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z4143,(R Z7228 u75 75),(R u46 (R u14 Z656 14) 46)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5012 u106 106),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2261,Z5573,Z2261,Z2261⟩,⟨(R u57 Z2948 57),Z6253,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨Z35,Z3390,Z6666,Z35⟩,⟨Z915,Z4491,Z7568,Z915⟩,⟨Z1771,Z5165,Z1771,Z1771⟩,⟨Z2507,Z5752,Z2507,Z2507⟩⟩,⟨⟨Z251,Z3644,(R Z6875 u111 111),Z251⟩,⟨Z1114,(R Z4609 u124 124),Z1114,Z1114⟩,⟨Z1957,Z5283,Z1957,Z1957⟩,⟨(R Z2717 u124 124),(R Z5820 u124 124),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R Z490 u106 106),Z3862,(R Z7073 u95 95),(R Z490 u106 106)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4730,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2082,(R Z5400 u124 124),Z2082,Z2082⟩,⟨(R u117 Z2846 117),(R Z6034 u75 75),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u46 (R u14 Z672 14) 46),Z4186,Z7295,(R u46 (R u14 Z672 14) 46)⟩,⟨(R Z1495 u95 95),Z5029,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2321,(R Z5665 u106 106),Z2321,Z2321⟩,⟨(R u57 Z3002 57),Z6309,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3488,Z6737,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z976 4),Z4526,(R Z7679 u111 111),(R u4 Z976 4)⟩,⟨Z1816,Z5189,Z1816,Z1816⟩,⟨Z2599,(R Z5768 u106 106),Z2599,Z2599⟩⟩,⟨⟨Z317,Z3725,(R Z6929 u111 111),Z317⟩,⟨Z1130,(R Z4638 u124 124),Z1130,Z1130⟩,⟨Z1995,Z5308,Z1995,Z1995⟩,⟨(R u117 Z2739 117),Z5838,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3907,Z7122,(R u4 Z561 4)⟩,⟨Z1313,Z4932,Z1313,Z1313⟩,⟨(R u46 Z2149 46),(R Z5532 u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z2901,Z6114,Z2901,Z2901⟩⟩,⟨⟨Z719,(R Z4241 u124 124),(R (R Z7367 u95 95) u111 111),Z719⟩,⟨(R u96 Z1527 96),Z5052,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u46 Z2359 46),Z5686,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6366 u95 95),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3540,(R Z6776 u111 111),(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),(R Z4554 u106 106),Z7754,(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),Z5228,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2645,(R Z5784 u106 106),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z347 4),Z3775,(R Z6983 u95 95),(R u4 Z347 4)⟩,⟨Z1174,Z4672,Z1174,Z1174⟩,⟨(R Z2028 u111 111),Z5357,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u53 Z2757 53),Z5856,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z619,Z4096,(R Z7164 u111 111),Z619⟩,⟨Z1340,Z4977,Z1340,Z1340⟩,⟨Z2217,Z5552,Z2217,Z2217⟩,⟨(R u121 Z2932 121),(R Z6182 u75 75),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u96 Z790 96),(R Z4302 u124 124),Z7439,(R u96 Z790 96)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5086,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2408,(R Z5706 u124 124),Z2408,Z2408⟩,⟨(R Z3235 u64 64),Z6466,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3352,Z6562,(R u65 Z23 65)⟩,⟨Z887,(R Z4410 u124 124),Z7516,Z887⟩,⟨Z1735,(R Z5148 u106 106),Z1735,Z1735⟩,⟨Z2461,Z5730,Z2461,Z2461⟩⟩,⟨⟨(R u65 Z208 65),Z3606,Z6827,(R u65 Z208 65)⟩,⟨Z1088,(R Z4586 u106 106),(R Z7846 u111 111),Z1088⟩,⟨(R u117 Z1913 117),(R Z5270 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2681,Z5805,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z421 65),Z3830,(R (R Z7050 u75 75) u111 111),(R u65 Z421 65)⟩,⟨(R u96 Z1219 96),Z4704,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2065,(R Z5387 u124 124),Z2065,Z2065⟩,⟨(R u53 Z2817 53),Z5978,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z660 14),Z4154,(R (R Z7248 u75 75) u95 95),(R u14 Z660 14)⟩,⟨(R u96 Z1431 96),(R Z5016 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2268,Z5582,Z2268,Z2268⟩,⟨(R u57 Z2952 57),(R Z6260 u95 95),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3417,(R Z6702 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z940,Z4498,(R Z7640 u111 111),Z940⟩,⟨Z1788,Z5170,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5756 u106 106),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z276 u78 78),Z3651,Z6895,(R Z276 u78 78)⟩,⟨Z1118,Z4614,Z1118,Z1118⟩,⟨Z1969,Z5287,Z1969,Z1969⟩,⟨(R u53 Z2723 53),Z5824,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3874,Z7080,(R Z514 u27 27)⟩,⟨Z1288,Z4907,Z1288,Z1288⟩,⟨(R u57 Z2091 57),Z5410,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2878,Z6054,Z2878,Z2878⟩⟩,⟨⟨Z707,Z4206,Z7302,Z707⟩,⟨(R Z1499 u95 95),Z5034,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2346 u110 110),(R (R Z5669 u106 106) u124 124),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 Z3036 121),Z6322,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3495,Z6743,(R u4 Z147 4)⟩,⟨(R u4 Z984 4),Z4534,(R Z7715 u111 111),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),Z5194,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2604,(R Z5772 u106 106),Z2604,Z2604⟩⟩,⟨⟨Z328,Z3733,Z6936,Z328⟩,⟨Z1135,Z4650,Z1135,Z1135⟩,⟨Z2002,Z5329,Z2002,Z2002⟩,⟨(R u117 Z2743 117),Z5842,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3959,Z7132,(R u68 Z583 68)⟩,⟨Z1325,Z4938,Z1325,Z1325⟩,⟨Z2189,(R Z5539 u124 124),Z2189,Z2189⟩,⟨Z2908,Z6129,Z2908,Z2908⟩⟩,⟨⟨Z723,Z4250,Z7399,Z723⟩,⟨(R u96 Z1537 96),Z5056,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u46 (R u14 Z2363 14) 46),Z5692,(R u46 (R u14 Z2363 14) 46),(R u46 (R u14 Z2363 14) 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6394,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3550,Z6787,(R u68 Z168 68)⟩,⟨(R u53 Z1027 53),(R Z4561 u106 106),(R Z7782 u95 95),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),Z5234,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2658,(R Z5788 u106 106),Z2658,Z2658⟩⟩,⟨⟨Z358,Z3783,Z6995,Z358⟩,⟨(R Z1180 u95 95),Z4679,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2033,Z5366,Z2033,Z2033⟩,⟨(R u53 Z2761 53),(R Z5861 u124 124),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z640,Z4108,(R (R Z7179 u75 75) u95 95),Z640⟩,⟨(R (R u91 (R Z1390 u75 75) 91) u95 95),Z4995,(R (R u91 (R Z1390 u75 75) 91) u95 95),(R (R u91 (R Z1390 u75 75) 91) u95 95)⟩,⟨(R (R Z2238 u75 75) u111 111),Z5558,(R (R Z2238 u75 75) u111 111),(R (R Z2238 u75 75) u111 111)⟩,⟨(R u121 Z2936 121),(R Z6206 u75 75),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u96 Z803 96),Z4308,Z7448,(R u96 Z803 96)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5108,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2412,(R Z5710 u106 106),Z2412,Z2412⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6474,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R u96 Z3306 96) 128),(R Z6524 u111 111),(R u1 Z8 1)⟩,⟨(R u65 Z840 65),Z4386,(R (R Z7458 u95 95) u111 111),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),Z5127,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2417,(R Z5715 u106 106),Z2417,Z2417⟩⟩,⟨⟨(R u68 Z173 68),Z3570,Z6796,(R u68 Z173 68)⟩,⟨(R u117 Z1053 117),(R Z4568 u106 106),Z7801,(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),(R Z5255 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2665,(R Z5793 u124 124),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z371 68),Z3797,(R (R Z7006 u95 95) u111 111),(R u68 Z371 68)⟩,⟨Z1192,Z4688,Z1192,Z1192⟩,⟨Z2050,(R Z5373 u106 106),Z2050,Z2050⟩,⟨(R u117 Z2783 117),(R Z5867 u124 124),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z647 u78 78),Z4116,(R Z7191 u75 75),(R Z647 u78 78)⟩,⟨Z1409,(R Z5002 u106 106),Z1409,Z1409⟩,⟨Z2243,Z5566,Z2243,Z2243⟩,⟨(R u121 Z2941 121),(R Z6226 u75 75),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,Z6630,(R u65 Z28 65)⟩,⟨Z901,Z4472,(R Z7533 u95 95),Z901⟩,⟨(R Z1760 u106 106),(R (R Z5154 u106 106) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2472,Z5736,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z219 65),Z3632,Z6842,(R u65 Z219 65)⟩,⟨Z1100,Z4596,Z1100,Z1100⟩,⟨Z1931,(R Z5275 u106 106),Z1931,Z1931⟩,⟨Z2696,Z5813,Z2696,Z2696⟩⟩,⟨⟨Z440,Z3839,Z7062,Z440⟩,⟨(R u57 Z1242 57),Z4719,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,Z5393,Z2071,Z2071⟩,⟨(R u117 Z2833 117),Z6002,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),Z4167,(R (R Z7269 u75 75) u111 111),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1469,Z5021,Z1469,Z1469⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z5653 u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 Z2977 121),(R Z6282 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨Z88,Z3427,Z6725,Z88⟩,⟨(R u91 Z952 91),Z4510,Z7647,(R u91 Z952 91)⟩,⟨Z1802,Z5176,Z1802,Z1802⟩,⟨Z2560,(R Z5761 u106 106),Z2560,Z2560⟩⟩,⟨⟨Z290,Z3690,(R Z6906 u75 75),Z290⟩,⟨Z1123,Z4619,Z1123,Z1123⟩,⟨(R Z1975 u110 110),Z5292,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2729 53),Z5830,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z546,Z3880,Z7090,Z546⟩,⟨Z1299,Z4919,Z1299,Z1299⟩,⟨(R u121 Z2125 121),(R Z5416 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2884 u64 64),Z6077,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z712,Z4220,(R Z7340 u111 111),Z712⟩,⟨(R u14 Z1508 14),Z5040,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u46 (R u14 Z2352 14) 46),Z5675,(R u46 (R u14 Z2352 14) 46),(R u46 (R u14 Z2352 14) 46)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z6337 u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3505,(R Z6754 u75 75),(R u4 Z155 4)⟩,⟨(R u68 Z999 68),(R Z4544 u124 124),(R Z7733 u95 95),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),(R Z5205 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2609,(R Z5777 u106 106),Z2609,Z2609⟩⟩,⟨⟨Z334,Z3741,Z6944,Z334⟩,⟨Z1152,Z4658,Z1152,Z1152⟩,⟨Z2010,Z5336,Z2010,Z2010⟩,⟨(R u117 Z2750 117),Z5848,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z592 68),Z4080,(R (R Z7142 u95 95) u111 111),(R u68 Z592 68)⟩,⟨Z1331,Z4968,Z1331,Z1331⟩,⟨Z2198,(R Z5544 u106 106),Z2198,Z2198⟩,⟨(R u57 Z2920 57),(R Z6157 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R (R Z754 u75 75) u95 95) u111 111),Z4278,Z7424,(R (R (R Z754 u75 75) u95 95) u111 111)⟩,⟨Z1567,(R Z5070 u124 124),Z1567,Z1567⟩,⟨(R u46 (R u14 Z2368 14) 46),Z5698,(R u46 (R u14 Z2368 14) 46),(R u46 (R u14 Z2368 14) 46)⟩,⟨(R u128 Z3199 128),Z6430,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3319,Z6541,(R u1 Z13 1)⟩,⟨Z859,Z4391,(R Z7480 u111 111),Z859⟩,⟨(R u65 Z1703 65),(R Z5135 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2421,Z5721,Z2421,Z2421⟩⟩,⟨⟨(R u1 Z180 1),Z3585,Z6801,(R u1 Z180 1)⟩,⟨(R u117 Z1062 117),(R Z4574 u106 106),Z7818,(R u117 Z1062 117)⟩,⟨Z1893,Z5260,Z1893,Z1893⟩,⟨Z2670,Z5797,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z378 68),Z3803,(R Z7019 u111 111),(R u68 Z378 68)⟩,⟨(R Z1207 u32 32),Z4695,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2056,(R (R Z5379 u106 106) u124 124),Z2056,Z2056⟩,⟨(R u117 Z2787 117),(R Z5872 u124 124),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z653 14),Z4126,(R (R Z7199 u75 75) u111 111),(R u14 Z653 14)⟩,⟨(R Z1418 u27 27),Z5008,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2249,Z5570,Z2249,Z2249⟩,⟨(R u121 Z2945 121),Z6242,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,Z6654,(R u65 Z32 65)⟩,⟨Z911,Z4482,Z7552,Z911⟩,⟨(R Z1764 u106 106),Z5158,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u128 Z2499 128),Z5748,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u14 Z242 14),Z3639,(R (R Z6853 u95 95) u111 111),(R u14 Z242 14)⟩,⟨Z1108,Z4606,Z1108,Z1108⟩,⟨(R u46 Z1942 46),Z5280,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z2714 u124 124),Z5817,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z469,Z3859,Z7068,Z469⟩,⟨(R u121 Z1270 121),(R Z4723 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2079,Z5397,Z2079,Z2079⟩,⟨(R u117 Z2843 117),(R Z6020 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4178 u124 124),(R (R Z7284 u75 75) u111 111),(R u14 Z669 14)⟩,⟨Z1473,(R Z5026 u124 124),Z1473,Z1473⟩,⟨Z2295,Z5661,Z2295,Z2295⟩,⟨Z2999,Z6298,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3469,Z6734,(R u4 (R u1 Z92 1) 4)⟩,⟨Z966,Z4520,(R Z7670 u111 111),Z966⟩,⟨Z1813,Z5185,Z1813,Z1813⟩,⟨Z2584,(R (R Z5765 u106 106) u124 124),Z2584,Z2584⟩⟩,⟨⟨Z303,Z3716,(R (R Z6914 u75 75) u111 111),Z303⟩,⟨Z1127,Z4626,Z1127,Z1127⟩,⟨Z1982,Z5297,Z1982,Z1982⟩,⟨(R u53 Z2736 53),(R Z5835 u124 124),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3884,Z7112,(R u4 Z555 4)⟩,⟨Z1308,Z4926,Z1308,Z1308⟩,⟨Z2140,Z5528,Z2140,Z2140⟩,⟨Z2897,(R Z6102 u75 75),Z2897,Z2897⟩⟩,⟨⟨Z716,Z4230,(R Z7359 u111 111),Z716⟩,⟨Z1518,Z5045,Z1518,Z1518⟩,⟨(R u46 Z2356 46),Z5682,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R Z3075 u64 64),Z6350,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3530,Z6765,(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),Z4550,(R Z7739 u95 95),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R Z5225 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,(R Z5781 u106 106),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z341 4),Z3761,(R Z6968 u111 111),(R u4 Z341 4)⟩,⟨Z1161,Z4666,Z1161,Z1161⟩,⟨(R Z2025 u111 111),(R Z5353 u106 106),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u53 Z2754 53),Z5852,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u14 Z605 14),Z4088,Z7156,(R u14 Z605 14)⟩,⟨Z1337,Z4973,Z1337,Z1337⟩,⟨Z2212,(R Z5549 u106 106),Z2212,Z2212⟩,⟨(R u57 Z2928 57),(R Z6172 u75 75),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z758,Z4288,(R Z7431 u111 111),Z758⟩,⟨(R (R Z1574 u27 27) u32 32),Z5080,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2405,Z5703,Z2405,Z2405⟩,⟨(R Z3232 u64 64),Z6454,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3337,Z6550,(R u65 Z20 65)⟩,⟨Z879,Z4398,Z7507,Z879⟩,⟨Z1726,Z5144,Z1726,Z1726⟩,⟨(R u46 Z2456 46),Z5727,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u65 Z202 65),Z3593,Z6823,(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),(R (R Z4580 u106 106) u124 124),(R Z7830 u111 111),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z5267,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2677,Z5801,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z389 1),Z3827,(R Z7038 u75 75),(R u1 Z389 1)⟩,⟨(R u96 Z1213 96),Z4701,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2061,Z5383,Z2061,Z2061⟩,⟨(R u53 Z2808 53),(R Z5962 u75 75),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u14 Z657 14),Z4146,(R (R Z7235 u75 75) u111 111),(R u14 Z657 14)⟩,⟨(R u91 Z1423 91),(R Z5013 u106 106),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2264,Z5575,Z2264,Z2264⟩,⟨(R u57 Z2949 57),Z6254,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3397,(R Z6678 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z916,Z4492,(R Z7575 u111 111),Z916⟩,⟨Z1773,Z5167,Z1773,Z1773⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5753 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z264,Z3645,(R Z6884 u75 75),Z264⟩,⟨Z1115,(R Z4610 u124 124),Z1115,Z1115⟩,⟨Z1962,Z5284,Z1962,Z1962⟩,⟨(R Z2718 u124 124),Z5821,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3866,Z7076,(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4732,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2083,Z5401,Z2083,Z2083⟩,⟨(R u117 Z2847 117),Z6042,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z673 14),Z4187,Z7297,(R u14 Z673 14)⟩,⟨(R Z1496 u95 95),Z5030,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5666 u106 106),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u57 Z3010 57),Z6310,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3489,Z6738,(R u4 Z144 4)⟩,⟨(R u4 Z978 4),Z4528,(R Z7688 u95 95),(R u4 Z978 4)⟩,⟨Z1817,(R Z5190 u124 124),Z1817,Z1817⟩,⟨Z2600,(R Z5769 u106 106),Z2600,Z2600⟩⟩,⟨⟨Z322,Z3726,Z6930,Z322⟩,⟨Z1131,Z4642,Z1131,Z1131⟩,⟨Z1998,(R Z5310 u124 124),Z1998,Z1998⟩,⟨(R u117 Z2740 117),Z5839,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3911,Z7126,(R u4 Z563 4)⟩,⟨Z1314,Z4933,Z1314,Z1314⟩,⟨Z2151,Z5534,Z2151,Z2151⟩,⟨(R u128 Z2902 128),Z6118,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z720,(R Z4242 u124 124),(R Z7368 u95 95),Z720⟩,⟨(R u96 Z1528 96),Z5053,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u46 Z2360 46),Z5689,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6377,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3546,Z6781,(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),(R Z4556 u106 106),(R Z7760 u111 111),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),Z5231,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2647,(R Z5785 u106 106),Z2647,Z2647⟩⟩,⟨⟨(R u4 Z351 4),Z3776,Z6986,(R u4 Z351 4)⟩,⟨(R Z1176 u95 95),Z4674,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2029 u111 111),Z5361,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2758 53),Z5858,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z637,Z4098,(R Z7170 u111 111),Z637⟩,⟨(R u91 Z1376 91),Z4978,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2223,Z5555,Z2223,Z2223⟩,⟨(R u121 Z2933 121),(R Z6186 u75 75),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z791,Z4305,(R Z7441 u111 111),Z791⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5087,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2409,Z5707,Z2409,Z2409⟩,⟨Z3237,Z6469,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3353,(R Z6577 u95 95),(R u65 Z24 65)⟩,⟨Z888,Z4414,(R Z7522 u95 95),Z888⟩,⟨Z1736,(R Z5149 u106 106),Z1736,Z1736⟩,⟨Z2463,Z5731,Z2463,Z2463⟩⟩,⟨⟨(R u65 Z212 65),Z3611,Z6829,(R u65 Z212 65)⟩,⟨Z1090,(R Z4588 u106 106),Z1090,Z1090⟩,⟨(R u117 Z1914 117),(R Z5271 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2684,(R Z5808 u124 124),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z422 65),Z3832,Z7053,(R u65 Z422 65)⟩,⟨(R u96 Z1222 96),Z4706,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2066,Z5388,Z2066,Z2066⟩,⟨(R u53 Z2818 53),Z5982,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),Z4158,(R (R Z7254 u75 75) u111 111),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1447,(R Z5017 u106 106),Z1447,Z1447⟩,⟨Z2273,Z5583,Z2273,Z2273⟩,⟨(R u57 Z2953 57),Z6262,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3420,(R Z6704 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z941 u27 27),Z4499,(R Z7643 u95 95),(R Z941 u27 27)⟩,⟨Z1789,Z5171,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5757 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z277,Z3661,(R Z6898 u111 111),Z277⟩,⟨Z1119,Z4615,Z1119,Z1119⟩,⟨(R Z1971 u110 110),Z5288,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2724 53),(R Z5825 u124 124),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z515,Z3875,Z7083,Z515⟩,⟨Z1290,(R Z4911 u106 106),Z1290,Z1290⟩,⟨(R u57 Z2093 57),Z5411,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2880 u64 64),Z6058,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z708,Z4210,(R Z7304 u111 111),Z708⟩,⟨Z1500,Z5035,Z1500,Z1500⟩,⟨(R Z2347 u111 111),(R Z5670 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u121 Z3037 121),Z6326,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3498,(R Z6745 u111 111),(R u4 Z149 4)⟩,⟨(R u4 Z986 4),Z4538,Z7718,(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),Z5197,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2605,(R Z5773 u106 106),Z2605,Z2605⟩⟩,⟨⟨Z329,Z3735,(R Z6937 u95 95),Z329⟩,⟨Z1137,Z4652,Z1137,Z1137⟩,⟨Z2003,(R Z5330 u106 106),Z2003,Z2003⟩,⟨(R u117 Z2744 117),Z5843,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3971,(R Z7134 u111 111),(R u68 Z586 68)⟩,⟨Z1326,(R Z4942 u106 106),Z1326,Z1326⟩,⟨Z2190,Z5540,Z2190,Z2190⟩,⟨(R u57 Z2914 57),Z6138,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z724,Z4258,(R Z7402 u95 95),Z724⟩,⟨(R u96 Z1539 96),Z5057,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u46 (R u14 Z2364 14) 46),Z5693,(R u46 (R u14 Z2364 14) 46),(R u46 (R u14 Z2364 14) 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6402,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3563,Z6788,(R u68 Z169 68)⟩,⟨(R u53 Z1032 53),(R Z4562 u106 106),(R (R Z7784 u95 95) u111 111),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),(R Z5248 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2659,Z5789,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z361 68),Z3784,(R Z6998 u111 111),(R u68 Z361 68)⟩,⟨(R Z1181 u95 95),Z4680,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2038,Z5367,Z2038,Z2038⟩,⟨(R u53 Z2762 53),Z5862,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z641,(R Z4110 u124 124),(R Z7183 u75 75),Z641⟩,⟨(R u91 (R Z1391 u75 75) 91),Z4998,(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩,⟨(R Z2239 u75 75),Z5559,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u121 Z2937 121),(R Z6210 u75 75),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4310,(R Z7450 u111 111),(R u96 Z804 96)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5111,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2413,(R Z5711 u106 106),Z2413,Z2413⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z6482 u111 111),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u128 (R u96 Z3310 96) 128),(R Z6533 u95 95),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),Z4388,(R Z7471 u111 111),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),(R Z5128 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2418,(R Z5716 u106 106),Z2418,Z2418⟩⟩,⟨⟨(R u68 Z174 68),Z3581,(R Z6797 u95 95),(R u68 Z174 68)⟩,⟨(R u117 Z1056 117),(R Z4569 u106 106),(R Z7805 u111 111),(R u117 Z1056 117)⟩,⟨(R u53 Z1885 53),Z5256,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2666,Z5794,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z372 68),Z3799,Z7009,(R u68 Z372 68)⟩,⟨Z1195,Z4690,Z1195,Z1195⟩,⟨Z2051,(R Z5374 u106 106),Z2051,Z2051⟩,⟨(R u117 Z2784 117),Z5868,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z648 u78 78),Z4118,(R Z7192 u75 75),(R Z648 u78 78)⟩,⟨Z1410,Z5003,Z1410,Z1410⟩,⟨Z2245,Z5567,Z2245,Z2245⟩,⟨(R u121 Z2942 121),Z6234,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,Z6634,(R u65 Z29 65)⟩,⟨Z903,(R Z4474 u106 106),(R Z7537 u95 95),Z903⟩,⟨Z1761,(R Z5155 u106 106),Z1761,Z1761⟩,⟨(R Z2479 u64 64),Z5737,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z228,Z3633,Z6843,Z228⟩,⟨Z1101,Z4598,Z1101,Z1101⟩,⟨(R u46 Z1935 46),(R Z5276 u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z2704,(R Z5814 u124 124),Z2704,Z2704⟩⟩,⟨⟨Z456,Z3841,Z7063,Z456⟩,⟨(R u57 Z1245 57),Z4720,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2072,(R Z5394 u124 124),Z2072,Z2072⟩,⟨(R u117 Z2834 117),Z6006,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u14 Z666 14),Z4171,(R Z7270 u75 75),(R u14 Z666 14)⟩,⟨Z1470,Z5022,Z1470,Z1470⟩,⟨(R (R Z2292 u106 106) u124 124),Z5655,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 Z2979 121),(R Z6284 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3428,(R Z6728 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z954 91),Z4512,(R Z7649 u111 111),(R u91 Z954 91)⟩,⟨Z1803,Z5177,Z1803,Z1803⟩,⟨Z2576,(R Z5762 u106 106),Z2576,Z2576⟩⟩,⟨⟨Z291,Z3691,(R Z6907 u75 75),Z291⟩,⟨Z1124,Z4620,Z1124,Z1124⟩,⟨(R Z1976 u110 110),Z5294,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2731 53),Z5831,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3881,Z7093,(R u4 Z548 4)⟩,⟨Z1300,Z4920,Z1300,Z1300⟩,⟨(R u121 Z2126 121),Z5417,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2891,Z6078,Z2891,Z2891⟩⟩,⟨⟨Z713,Z4222,Z7341,Z713⟩,⟨Z1509,Z5041,Z1509,Z1509⟩,⟨(R u46 Z2353 46),(R Z5677 u124 124),(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨Z3072,(R Z6338 u111 111),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3506,(R (R Z6755 u75 75) u95 95),(R u4 Z157 4)⟩,⟨(R u68 Z1002 68),Z4546,(R Z7735 u95 95),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),Z5206,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2611,(R Z5778 u106 106),Z2611,Z2611⟩⟩,⟨⟨(R u4 Z335 4),Z3756,Z6953,(R u4 Z335 4)⟩,⟨Z1153,Z4659,Z1153,Z1153⟩,⟨Z2016,(R Z5337 u124 124),Z2016,Z2016⟩,⟨(R u117 Z2751 117),Z5849,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z599,(R Z4082 u106 106),Z7146,Z599⟩,⟨Z1334,(R Z4969 u106 106),Z1334,Z1334⟩,⟨Z2200,(R Z5546 u106 106),Z2200,Z2200⟩,⟨(R u57 Z2921 57),(R Z6158 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z755 u95 95) u111 111),Z4280,(R Z7425 u95 95),(R (R Z755 u95 95) u111 111)⟩,⟨Z1568,Z5071,Z1568,Z1568⟩,⟨Z2402,(R Z5699 u124 124),Z2402,Z2402⟩,⟨(R Z3209 u110 110),(R Z6438 u111 111),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3325,Z6545,(R u1 Z14 1)⟩,⟨Z864,Z4392,(R Z7486 u111 111),Z864⟩,⟨Z1706,Z5136,Z1706,Z1706⟩,⟨Z2423,Z5723,Z2423,Z2423⟩⟩,⟨⟨(R u1 Z182 1),Z3586,(R Z6803 u111 111),(R u1 Z182 1)⟩,⟨(R u117 Z1064 117),(R Z4576 u106 106),(R Z7820 u111 111),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),Z5261,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2671,Z5798,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z379 68),Z3806,Z7022,(R u68 Z379 68)⟩,⟨(R Z1208 u32 32),Z4696,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2058,(R Z5380 u106 106),Z2058,Z2058⟩,⟨(R u117 Z2788 117),Z5914,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u14 Z654 14),Z4134,(R (R Z7212 u75 75) u111 111),(R u14 Z654 14)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5010,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2254,Z5571,Z2254,Z2254⟩,⟨Z2946,Z6246,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3386,(R Z6662 u111 111),(R u65 Z33 65)⟩,⟨Z913,Z4486,(R Z7554 u111 111),Z913⟩,⟨Z1765,Z5163,Z1765,Z1765⟩,⟨(R u128 Z2500 128),(R Z5750 u124 124),(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u14 Z243 14),Z3641,Z6856,(R u14 Z243 14)⟩,⟨Z1110,Z4607,Z1110,Z1110⟩,⟨Z1951,Z5281,Z1951,Z1951⟩,⟨Z2715,Z5818,Z2715,Z2715⟩⟩,⟨⟨(R Z487 u78 78),Z3860,Z7070,(R Z487 u78 78)⟩,⟨(R u121 Z1271 121),(R Z4724 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2080,Z5398,Z2080,Z2080⟩,⟨(R u117 Z2844 117),Z6022,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),Z4182,(R Z7285 u75 75),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1479,Z5027,Z1479,Z1479⟩,⟨(R u46 Z2299 46),(R Z5663 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u57 Z3000 57),Z6302,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3471,Z6735,(R u68 (R u65 Z115 65) 68)⟩,⟨Z970,Z4522,Z7673,Z970⟩,⟨Z1814,Z5186,Z1814,Z1814⟩,⟨Z2585,(R Z5766 u106 106),Z2585,Z2585⟩⟩,⟨⟨Z315,Z3719,Z6917,Z315⟩,⟨Z1128,Z4630,Z1128,Z1128⟩,⟨Z1984,Z5303,Z1984,Z1984⟩,⟨(R u117 Z2737 117),(R Z5836 u124 124),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3885,Z7113,(R u4 Z557 4)⟩,⟨Z1310,(R Z4927 u106 106),Z1310,Z1310⟩,⟨Z2145,(R Z5529 u124 124),Z2145,Z2145⟩,⟨Z2898,Z6106,Z2898,Z2898⟩⟩,⟨⟨Z717,Z4238,Z7360,Z717⟩,⟨(R u14 Z1519 14),(R Z5048 u124 124),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u46 (R u14 Z2357 14) 46),(R Z5684 u124 124),(R u46 (R u14 Z2357 14) 46),(R u46 (R u14 Z2357 14) 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6361,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3531,Z6769,(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),Z4551,Z7749,(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),Z5226,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2635,(R Z5782 u106 106),Z2635,Z2635⟩⟩,⟨⟨(R u4 Z345 4),Z3762,Z6972,(R u4 Z345 4)⟩,⟨Z1165,Z4668,Z1165,Z1165⟩,⟨Z2026,Z5354,Z2026,Z2026⟩,⟨(R u53 Z2755 53),(R Z5854 u124 124),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u14 Z609 14),Z4090,Z7158,(R u14 Z609 14)⟩,⟨Z1338,Z4975,Z1338,Z1338⟩,⟨Z2213,(R Z5550 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2929 57),(R Z6174 u75 75),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z762 14),Z4290,(R Z7435 u95 95),(R u14 Z762 14)⟩,⟨(R u96 Z1644 96),Z5081,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2406,Z5704,Z2406,Z2406⟩,⟨(R Z3233 u64 64),Z6456,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3341,(R Z6557 u111 111),(R u65 Z21 65)⟩,⟨Z882,Z4406,(R Z7509 u111 111),Z882⟩,⟨Z1729,Z5146,Z1729,Z1729⟩,⟨(R u46 Z2458 46),Z5728,(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨(R u65 Z206 65),Z3594,Z6824,(R u65 Z206 65)⟩,⟨Z1076,(R Z4582 u106 106),(R Z7834 u111 111),Z1076⟩,⟨(R u117 Z1909 117),(R Z5268 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2678,Z5802,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z398 1),Z3828,(R Z7043 u75 75),(R u1 Z398 1)⟩,⟨(R u96 Z1216 96),Z4702,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2062,Z5385,Z2062,Z2062⟩,⟨(R u53 Z2809 53),Z5966,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u14 Z658 14),Z4148,(R (R Z7239 u75 75) u95 95),(R u14 Z658 14)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5014 u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2266,Z5576,Z2266,Z2266⟩,⟨(R u57 Z2950 57),Z6256,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3412,(R Z6680 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,Z4494,(R Z7615 u111 111),Z917⟩,⟨Z1782,Z5168,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5754 u106 106),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z270,Z3647,Z6886,Z270⟩,⟨Z1116,(R Z4612 u124 124),Z1116,Z1116⟩,⟨Z1963,Z5285,Z1963,Z1963⟩,⟨(R u53 Z2721 53),Z5822,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3868,Z7077,(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1279 121),Z4904,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),Z5402,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2848 117),Z6046,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z705,Z4190,(R Z7298 u95 95),Z705⟩,⟨(R Z1497 u95 95),Z5032,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5667 u106 106),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u57 Z3011 57),Z6312,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3491,(R Z6739 u95 95),(R u4 Z145 4)⟩,⟨(R u4 Z980 4),Z4530,Z7691,(R u4 Z980 4)⟩,⟨Z1818,(R Z5191 u124 124),Z1818,Z1818⟩,⟨Z2601,(R Z5770 u106 106),Z2601,Z2601⟩⟩,⟨⟨Z323,Z3729,Z6934,Z323⟩,⟨Z1132,Z4646,Z1132,Z1132⟩,⟨Z2000,(R Z5311 u124 124),Z2000,Z2000⟩,⟨(R u117 Z2741 117),(R Z5840 u124 124),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3919,(R Z7128 u95 95),(R u4 Z564 4)⟩,⟨Z1316,Z4935,Z1316,Z1316⟩,⟨(R u46 Z2154 46),Z5535,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z2904,Z6121,Z2904,Z2904⟩⟩,⟨⟨Z721,Z4246,(R Z7389 u111 111),Z721⟩,⟨(R u96 Z1530 96),(R Z5054 u124 124),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u46 (R u14 Z2361 14) 46),(R Z5690 u124 124),(R u46 (R u14 Z2361 14) 46),(R u46 (R u14 Z2361 14) 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6379,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3547,Z6783,(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),(R Z4558 u106 106),(R (R Z7773 u95 95) u111 111),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),(R Z5232 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2648,(R (R Z5786 u106 106) u124 124),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z352 4),Z3778,(R Z6989 u111 111),(R u4 Z352 4)⟩,⟨(R Z1177 u95 95),Z4676,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2030,Z5362,Z2030,Z2030⟩,⟨(R u53 Z2759 53),Z5859,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z638,Z4102,(R Z7173 u75 75),Z638⟩,⟨(R (R u91 (R Z1388 u75 75) 91) u95 95),(R Z4992 u106 106),(R (R u91 (R Z1388 u75 75) 91) u95 95),(R (R u91 (R Z1388 u75 75) 91) u95 95)⟩,⟨(R Z2236 u111 111),(R Z5556 u124 124),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2934 121),(R Z6193 u75 75),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u96 Z792 96),Z4306,(R Z7444 u95 95),(R u96 Z792 96)⟩,⟨(R u96 Z1649 96),Z5103,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2410,(R Z5708 u106 106),Z2410,Z2410⟩,⟨(R (R Z3263 u95 95) u111 111),Z6470,(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3355,(R Z6581 u95 95),(R u65 Z25 65)⟩,⟨Z895,Z4416,Z7525,Z895⟩,⟨Z1738,(R Z5150 u106 106),Z1738,Z1738⟩,⟨(R u46 Z2465 46),Z5733,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u65 Z213 65),Z3612,(R Z6830 u95 95),(R u65 Z213 65)⟩,⟨Z1093,Z4590,Z1093,Z1093⟩,⟨(R u117 Z1917 117),(R Z5272 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2690,Z5809,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z430 65),Z3833,Z7056,(R u65 Z430 65)⟩,⟨(R u96 Z1223 96),Z4714,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2067,Z5389,Z2067,Z2067⟩,⟨(R u53 Z2820 53),Z5989,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u46 (R u14 Z662 14) 46),Z4162,(R (R Z7259 u75 75) u95 95),(R u46 (R u14 Z662 14) 46)⟩,⟨Z1448,(R (R Z5018 u106 106) u124 124),Z1448,Z1448⟩,⟨Z2275,(R Z5584 u124 124),Z2275,Z2275⟩,⟨(R u57 Z2954 57),Z6266,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3422,Z6716,(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z942 u27 27),(R Z4502 u124 124),Z7644,(R Z942 u27 27)⟩,⟨Z1796,Z5172,Z1796,Z1796⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5758 u106 106) u124 124),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3683,(R Z6901 u75 75),(R Z279 u78 78)⟩,⟨Z1120,Z4616,Z1120,Z1120⟩,⟨(R Z1972 u110 110),(R Z5289 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2725 53),Z5826,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z517 u27 27),Z3876,Z7085,(R Z517 u27 27)⟩,⟨Z1291,Z4912,Z1291,Z1291⟩,⟨(R u57 Z2095 57),Z5413,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2881 u64 64),Z6061,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z709,(R Z4214 u106 106),Z7305,Z709⟩,⟨Z1505,Z5036,Z1505,Z1505⟩,⟨(R u46 Z2349 46),(R Z5671 u106 106),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6328,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3500,Z6746,(R u4 Z152 4)⟩,⟨(R u4 Z987 4),Z4539,(R Z7720 u111 111),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),(R Z5198 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2606,(R Z5774 u106 106),Z2606,Z2606⟩⟩,⟨⟨Z330,Z3737,Z6940,Z330⟩,⟨Z1143,Z4653,Z1143,Z1143⟩,⟨Z2004,Z5331,Z2004,Z2004⟩,⟨(R u117 Z2745 117),(R Z5844 u124 124),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4050,Z7135,(R u68 Z587 68)⟩,⟨Z1328,Z4945,Z1328,Z1328⟩,⟨Z2191,Z5541,Z2191,Z2191⟩,⟨(R u57 Z2916 57),Z6142,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z725,Z4266,Z7406,Z725⟩,⟨(R u96 Z1541 96),(R Z5063 u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u46 Z2365 46),Z5694,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨Z3158,Z6409,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3564,(R Z6790 u111 111),(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),(R Z4563 u106 106),(R (R Z7788 u95 95) u111 111),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),Z5249,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2660,Z5790,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z365 68),Z3786,(R Z7001 u95 95),(R u68 Z365 68)⟩,⟨Z1182,(R Z4682 u124 124),Z1182,Z1182⟩,⟨Z2040,Z5369,Z2040,Z2040⟩,⟨(R u53 Z2763 53),Z5864,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z644,Z4113,(R (R Z7185 u75 75) u111 111),Z644⟩,⟨(R (R u91 (R Z1392 u75 75) 91) u95 95),(R Z4999 u124 124),(R (R u91 (R Z1392 u75 75) 91) u95 95),(R (R u91 (R Z1392 u75 75) 91) u95 95)⟩,⟨(R (R Z2240 u75 75) u111 111),(R Z5563 u124 124),(R (R Z2240 u75 75) u111 111),(R (R Z2240 u75 75) u111 111)⟩,⟨(R u121 Z2938 121),(R Z6214 u75 75),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z806 u78 78),Z4374,Z7451,(R Z806 u78 78)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R Z5112 u124 124),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2414,(R Z5712 u106 106),Z2414,Z2414⟩,⟨(R u128 (R u96 Z3300 96) 128),(R Z6484 u111 111),(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34138 ok34138)
