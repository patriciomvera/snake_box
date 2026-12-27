import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s35721 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1139548161054703804) (lf 7969840197942238478356) (lf 286725)) (node (lf 55528357437477) (lf 1026932871938015239) (lf 104459913527358) (lf 55528357437477)) (node (lf 103916399665325) (lf 15301804132) (lf 103916399665325) (lf 103916399665325)) (node (lf 52232909938767) (lf 1044959920871243838) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 7379454317793767374980) (lf 3227941) (lf 855766398881218582) (lf 7379454317793767374980)) (node (lf 11745452171) (lf 1035940071326973980) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 1080981566367072342) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798886) (lf 6789095450437302304780) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14161240211) (lf 3277145) (lf 6494001599448057430048) (lf 14161240211)) (node (lf 62125695688749) (lf 8855274920576303972398) (lf 62125695688749) (lf 62125695688749)) (node (lf 113813011087502) (lf 1044959917650018318) (lf 113813011087502) (lf 113813011087502)) (node (lf 8389501005) (lf 6493929531958414721038) (lf 8389501005) (lf 8389501005))) (node (node (lf 15944730714125) (lf 8053293063) (lf 855775194034716710) (lf 15944730714125)) (node (lf 101717107957911) (lf 1026920778652483638) (lf 101717107957911) (lf 101717107957911)) (node (lf 1108004270019068102) (lf 1022425977802244128) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2023635) (lf 7969849201842958352398) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597579) (lf 8523849825) (lf 990873288190951444) (lf 1597579)) (node (lf 56628003282983) (lf 119855693889626) (lf 120952588042320) (lf 56628003282983)) (node (lf 8523341879) (lf 8265105227498765598796) (lf 8523341879) (lf 8523341879)) (node (lf 6510338137) (lf 15234482256) (lf 6510338137) (lf 6510338137))) (node (node (lf 42334217805837) (lf 3244337) (lf 7969714100451206758426) (lf 42334217805837)) (node (lf 103915728511147) (lf 1135026961187029020) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107537483) (lf 1035953266674679908) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498697) (lf 720652912501719052) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5838659603) (lf 3408231) (lf 8117396142730743578656) (lf 5838659603)) (node (lf 1080961229026295952) (lf 819754096281436212) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 6107619411) (lf 1022401787874983958) (lf 6107619411) (lf 6107619411)) (node (lf 7584211023) (lf 693632413309550606) (lf 7584211023) (lf 7584211023))) (node (node (lf 85837127663781805736280084) (lf 1008901980485435399) (lf 8117423173124600873008) (lf 85837127663781805736280084)) (node (lf 9076653868811560468630) (lf 8265123232001670463546) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 124805576261668) (lf 15101272265) (lf 15101272265)) (node (lf 2072821) (lf 5903633724897170210836) (lf 2072821) (lf 2072821)))) (node (node (node (lf 188423) (lf 3178761) (lf 7010483406417541988374) (lf 188423)) (node (lf 2751782949) (lf 1144052852877934716) (lf 2751782949) (lf 2751782949)) (node (lf 14161633475) (lf 1144026463994839116) (lf 14161633475) (lf 14161633475)) (node (lf 15101296856) (lf 6936615359831718608908) (lf 15101296856) (lf 15101296856))) (node (node (lf 927820697673220230) (lf 3473723) (lf 7231952423892539605018) (lf 927820697673220230)) (node (lf 8707709974640019669132) (lf 95669054717996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 1022418279878557708) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 7969822179145682452492) (lf 909421) (lf 909421))) (node (node (lf 3825410069) (lf 3219847) (lf 882793494203629600) (lf 3825410069)) (node (lf 1482805) (lf 8486430114392524308532) (lf 1482805) (lf 1482805)) (node (lf 14161584277) (lf 137998776385558) (lf 14161584277) (lf 14161584277)) (node (lf 17114718383) (lf 738668410522861582) (lf 17114718383) (lf 17114718383))) (node (node (lf 6375563287) (lf 963872580610506759) (lf 7969840217733447778360) (lf 6375563287)) (node (lf 101716906541208) (lf 13691191372) (lf 101716906541208) (lf 101716906541208)) (node (lf 9224362949183415074970) (lf 1022424879364341808) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114783975) (lf 7969687075554907602964) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 598057) (lf 3211543) (lf 8560081966206000955414) (lf 598057)) (node (lf 15637749925) (lf 1144016568389681180) (lf 15637749925) (lf 15637749925)) (node (lf 56630151012419) (lf 8855473096552094679118) (lf 56630151012419) (lf 56630151012419)) (node (lf 107598678076773038304280612) (lf 666609716973174796) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 10805715087) (lf 3440975) (lf 8560181047596826542106) (lf 10805715087)) (node (lf 105015240155279) (lf 8043744281021662281772) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062970472097464460) (lf 1022401787338113038) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056431) (lf 1044912086343876620) (lf 2056431) (lf 2056431))) (node (node (lf 1269787) (lf 125353386082309) (lf 846766896207855652) (lf 1269787)) (node (lf 6936804533563976614036) (lf 117659958689846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1022435873004388378) (lf 1761367) (lf 1761367)) (node (lf 132506990739632) (lf 6936804512115580141582) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10805772432) (lf 15436128358) (lf 8117540271112959230008) (lf 10805772432)) (node (lf 9224227824150620029098) (lf 138552827412566) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 139103322218715) (lf 1022438074040942648) (lf 139103322218715) (lf 139103322218715)) (node (lf 1040507) (lf 747678908312502292) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 286727) (lf 2089087) (lf 8117423157731438084116) (lf 286727)) (node (lf 88255274378863047984037892) (lf 112159246712908) (lf 891820484667686980) (lf 88255274378863047984037892)) (node (lf 103916332548268) (lf 138553901154406) (lf 103916332548268) (lf 103916332548268)) (node (lf 6376087631) (lf 1022438074846249028) (lf 6376087631) (lf 6376087631))) (node (node (lf 10403029131) (lf 3227943) (lf 990874387568263190) (lf 10403029131)) (node (lf 1417261) (lf 963883575726948380) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 9372081014206750490710) (lf 5973352521) (lf 5973352521)) (node (lf 135805324288199) (lf 7969687071156861091852) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 29139004497941) (lf 3391835) (lf 6936768493214165762080) (lf 29139004497941)) (node (lf 11216124826914795094032) (lf 119858445107246) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1071970524325265550) (lf 1022407285298987028) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16980517101) (lf 7231799294908138962958) (lf 16980517101) (lf 16980517101))) (node (node (lf 51129237069837) (lf 11543814188) (lf 891803991993270310) (lf 51129237069837)) (node (lf 101717107859607) (lf 119859250413626) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108004270018969750) (lf 1022438072430329888) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2056371) (lf 882783597659455502) (lf 2056371) (lf 2056371)))) (node (node (node (lf 7158066364012550996100) (lf 8389599345) (lf 6789095455934860443670) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 1035953267681312868) (lf 1044956066809102428) (lf 88859811120682653817520134)) (node (lf 140200551866543) (lf 8486484170782192386124) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338081) (lf 124809066037336) (lf 6510338081) (lf 6510338081))) (node (node (lf 112711552835723) (lf 3473717) (lf 8117306067439661121562) (lf 112711552835723)) (node (lf 103915728511141) (lf 1080987063388209180) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698520779) (lf 9298240003512342544486) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642341) (lf 738667311011233804) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 118209782145171) (lf 3359083) (lf 846764696245076000) (lf 118209782145171)) (node (lf 3959857203) (lf 9371783757939645825076) (lf 3959857203) (lf 3959857203)) (node (lf 1728707) (lf 1022408384944848918) (lf 1728707) (lf 1728707)) (node (lf 7449927727) (lf 8559982882616152113166) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214813719) (lf 12080021509) (lf 8560172052492199690288) (lf 2214813719)) (node (lf 66524279136297) (lf 9298167921729048674362) (lf 66524279136297) (lf 66524279136297)) (node (lf 52233044189211) (lf 1044959919126413348) (lf 52233044189211) (lf 52233044189211)) (node (lf 2007221) (lf 7010438369321756573716) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1237127) (lf 3293449) (lf 8117288050842128351254) (lf 1237127)) (node (lf 3288670245) (lf 927837185984806940) (lf 3288670245) (lf 3288670245)) (node (lf 55530505183301) (lf 8412679181188222074958) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101264032) (lf 639588119208902668) (lf 15101264032) (lf 15101264032))) (node (node (lf 1187857) (lf 3547567) (lf 828747000140202010) (lf 1187857)) (node (lf 26941189316623) (lf 102266124582956) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 1022424876948422668) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909387) (lf 846753701128798220) (lf 909387) (lf 909387))) (node (node (lf 5973155865) (lf 3441021) (lf 87967239110688) (lf 5973155865)) (node (lf 31339638464533) (lf 8855401024664405458996) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443449541) (lf 1022407285701640218) (lf 16443449541) (lf 16443449541)) (node (lf 7584194609) (lf 747675608838094862) (lf 7584194609) (lf 7584194609))) (node (node (lf 4228046863) (lf 13691297868) (lf 7231979461982978293816) (lf 4228046863)) (node (lf 94905178124558541550665754) (lf 119860592590926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 1022438073504071728) (lf 68725987057755) (lf 68725987057755)) (node (lf 16577781943) (lf 6051252713483388846100) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1384583) (lf 3375389) (lf 828744800177422358) (lf 1384583)) (node (lf 1400875) (lf 14630469660) (lf 1400875) (lf 1400875)) (node (lf 118211393167559) (lf 1144027563506466894) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474179749) (lf 6124994649384040972300) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879587985) (lf 3244369) (lf 1044919782925271066) (lf 11879587985)) (node (lf 105015105904783) (lf 8265123224305089069100) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523139655) (lf 1022407284896333838) (lf 44535523139655) (lf 44535523139655)) (node (lf 1859755) (lf 8560280119092047478796) (lf 1859755) (lf 1859755))) (node (node (lf 6107389979) (lf 95666571690012) (lf 972867685774458916) (lf 6107389979)) (node (lf 9002857884217955877012) (lf 126456051843126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232641372183) (lf 124804905287706) (lf 52232641372183) (lf 52232641372183)) (node (lf 974947) (lf 7969822180245194080270) (lf 974947) (lf 974947))) (node (node (lf 123156108083344) (lf 16107233392) (lf 855787289602146364) (lf 123156108083344)) (node (lf 9224227823600260169882) (lf 131956025983066) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 1022425979681292348) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 8117360107336654782484) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 140204310388927) (lf 891794096388620308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1008919575289135182) (lf 990899676470018116) (lf 125906229436579)) (node (lf 1564735) (lf 139654083887216) (lf 1564735) (lf 1564735)) (node (lf 8523604055) (lf 1022435875957178438) (lf 8523604055) (lf 8523604055))) (node (node (lf 11476787339) (lf 3457325) (lf 990874387702579222) (lf 11476787339)) (node (lf 33538393350157) (lf 1035941170838618140) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270279) (lf 9298239996915272777818) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394310) (lf 6493974566855176880140) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10182836931263069331460) (lf 3539291) (lf 7969786161343779700768) (lf 10182836931263069331460)) (node (lf 132503030849705) (lf 138550143057966) (lf 132503030849705) (lf 132503030849705)) (node (lf 44535523155985) (lf 1022420479438716948) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906676941) (lf 675618015739559950) (lf 15906676941) (lf 15906676941))) (node (node (lf 51129505521685) (lf 1026915279751708679) (lf 7010591507102250238000) (lf 51129505521685)) (node (lf 105015642742935) (lf 131953878499386) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691792317210438467608) (lf 1044959918857977888) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9224480056518695862450) (lf 891790797853736974) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 303109) (lf 1729451534196801632) (lf 693636811356061718) (lf 303109)) (node (lf 127005875298467) (lf 125352379449351) (lf 127005875298467) (lf 127005875298467)) (node (lf 139650796044470) (lf 9298167931624653324364) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510321745) (lf 138003474006108) (lf 6510321745) (lf 6510321745))) (node (node (lf 918828891447050372) (lf 3178809) (lf 6789194537325686030362) (lf 918828891447050372)) (node (lf 103915460010125) (lf 1080989262411497500) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197963) (lf 1144052852273938552) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404901) (lf 6936768482219049484300) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 963870386017198214) (lf 3285391) (lf 8560136014899087638560) (lf 963870386017198214)) (node (lf 12550840499) (lf 119858847760436) (lf 12550840499) (lf 12550840499)) (node (lf 14430134419) (lf 1022420479572934678) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 7010483402019495477262) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214780943) (lf 981883680853491719) (lf 96763332132912) (lf 2214780943)) (node (lf 11511308765289750265880) (lf 1135009369001230394) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 104576584816600607743361050) (lf 1022424878693253158) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147479) (lf 675621314274443284) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 139271) (lf 3326221) (lf 7305658333195195957270) (lf 139271)) (node (lf 7046832169) (lf 1035926877187244060) (lf 7046832169) (lf 7046832169)) (node (lf 11953940561512800755716) (lf 9298122896727891165262) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 843875) (lf 6051198665889813790732) (lf 843875) (lf 843875))) (node (node (lf 5435957263) (lf 3342661) (lf 846761397710192666) (lf 5435957263)) (node (lf 91277957943850287122169894) (lf 117659287601196) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793849485) (lf 1022438071088152588) (lf 121509793849485) (lf 121509793849485)) (node (lf 614443) (lf 8560136003903971360780) (lf 614443) (lf 614443))) (node (node (lf 14563877015) (lf 3383707) (lf 990879885260718112) (lf 14563877015)) (node (lf 103916265447603) (lf 1144013269855305780) (lf 103916265447603) (lf 103916265447603)) (node (lf 16443482261) (lf 846761398985261082) (lf 16443482261) (lf 16443482261)) (node (lf 7583965233) (lf 6789194530728616263694) (lf 7583965233) (lf 7583965233))) (node (node (lf 10551960982613844508694) (lf 14630821978) (lf 8117450199120411656248) (lf 10551960982613844508694)) (node (lf 105016045559987) (lf 138552290541646) (lf 105016045559987) (lf 105016045559987)) (node (lf 68725718605853) (lf 846777891659677752) (lf 68725718605853) (lf 68725718605853)) (node (lf 8121131097) (lf 7010483405318030360596) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 1384581) (lf 3473695) (lf 7010609507207108591638) (lf 1384581)) (node (lf 3020251147) (lf 16107044892) (lf 3020251147) (lf 3020251147)) (node (lf 8486430125394151096454) (lf 981902374564741206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229124) (lf 7010438364923710062604) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10134659219) (lf 3408215) (lf 8560280126788628873242) (lf 10134659219)) (node (lf 131404458745999) (lf 9298239971626505338924) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028331806735) (lf 1022420479036063758) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023323630321834) (lf 6789068429939049660430) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 119857170497674) (lf 229383) (lf 8560081975002093977638) (lf 119857170497674)) (node (lf 34638441930775) (lf 139650191573046) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511432038389123694614) (lf 1022408385615937568) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 679987) (lf 7010609502809062080526) (lf 679987) (lf 679987))) (node (node (lf 11208532131) (lf 16912523388) (lf 103360401899580) (lf 11208532131)) (node (lf 68723570860085) (lf 125359358771296) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135030266232520908) (lf 1130524465366270012) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8389566557) (lf 7010591491709087449108) (lf 8389566557) (lf 8389566557))))) (node (node (node (node (lf 1138823) (lf 140204511707326) (lf 1044916484390387732) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1026938371845161046) (lf 972886377472131142) (lf 8412526037914533249156)) (node (lf 4228341807) (lf 8043708269816829296716) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051153) (lf 1044959921408114758) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 7453250302387237781643) (lf 3440943) (lf 6936696432321592819738) (lf 7453250302387237781643)) (node (lf 90673421238059478307651596) (lf 981902372551442460) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638143177) (lf 9372081016405773746266) (lf 15638143177) (lf 15638143177)) (node (lf 9076870067985174806694) (lf 7231844329804901122060) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12147957909) (lf 3375461) (lf 6936804522011184791584) (lf 12147957909)) (node (lf 797232803100295312) (lf 9372026949020989390894) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553310987325458780586000) (lf 1022435872601735188) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 6789095451536813932558) (lf 15906480301) (lf 15906480301))) (node (node (lf 33537050976269) (lf 11678031918) (lf 8560118009296671146032) (lf 33537050976269)) (node (lf 9076653869361651925158) (lf 918836586618650682) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384969) (lf 1022420480512458788) (lf 14564384969) (lf 14564384969)) (node (lf 8389566565) (lf 972855591146553358) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1351813) (lf 3416479) (lf 8559982887014198624278) (lf 1351813)) (node (lf 8486322021408760414342) (lf 1144046255204073479) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4765294659) (lf 9298194953222417596492) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 5534662810227242549260) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5301985295) (lf 3309881) (lf 792718203121172506) (lf 5301985295)) (node (lf 6936768500368374268044) (lf 131949449314332) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 1022401787203895308) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 792710506539778060) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214797335) (lf 3252619) (lf 855771896439357472) (lf 2214797335)) (node (lf 12282388643) (lf 12080578612) (lf 12282388643) (lf 12282388643)) (node (lf 14564352197) (lf 124804636737558) (lf 14564352197) (lf 14564352197)) (node (lf 17114718439) (lf 8117288046444081840142) (lf 17114718439) (lf 17114718439))) (node (node (lf 6375612431) (lf 12214919222) (lf 1044931877553291312) (lf 6375612431)) (node (lf 833265998702641304) (lf 117661435084876) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 121510733373595) (lf 1022438072832983078) (lf 121510733373595) (lf 121510733373595)) (node (lf 8523800631) (lf 6789095454835348815892) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 204817) (lf 3277077) (lf 6789194535126662774806) (lf 204817)) (node (lf 12416524455) (lf 12482723868) (lf 12416524455) (lf 12416524455)) (node (lf 15369609413) (lf 9371927887421373104206) (lf 15369609413) (lf 15369609413)) (node (lf 1859747) (lf 7010429357724455305228) (lf 1859747) (lf 1859747))) (node (node (lf 3288604689) (lf 3375437) (lf 8117423161029972967450) (lf 3288604689)) (node (lf 105015240155307) (lf 131952938975276) (lf 105015240155307) (lf 105015240155307)) (node (lf 130306960629901) (lf 137998105296908) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056429) (lf 882782499087351820) (lf 2056429) (lf 2056429))) (node (node (lf 12416458905) (lf 3539327) (lf 792723700679311396) (lf 12416458905)) (node (lf 103916265447589) (lf 8264979114614571089974) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269854691476) (lf 1022424877887946778) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1085498367919587504) (lf 7969786151448175050766) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1318945) (lf 15033171975) (lf 891813887597920312) (lf 1318945)) (node (lf 103916399583387) (lf 125358687682646) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718491165) (lf 124806918438968) (lf 68725718491165) (lf 68725718491165)) (node (lf 8120901689) (lf 8117288049742616723476) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 1646737) (lf 3244321) (lf 8117414151631694954518) (lf 1646737)) (node (lf 12550774955) (lf 927853678659469340) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 9298167937122211463254) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 675616916227932172) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403111059) (lf 3539287) (lf 6789140497428692369440) (lf 10403111059)) (node (lf 8781505959783715651726) (lf 98967723868206) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100949364644899552838074382) (lf 124804099866638) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194605) (lf 8117234003248553295886) (lf 7584194605) (lf 7584194605))) (node (node (lf 18143888236565) (lf 125353386082332) (lf 8117396146029278461990) (lf 18143888236565)) (node (lf 93696104730989123407855638) (lf 927841586850152502) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 1130506871300915232) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007251) (lf 8117414147233648443406) (lf 2007251) (lf 2007251))) (node (node (lf 12013854883) (lf 17046741118) (lf 990895278423507004) (lf 12013854883)) (node (lf 33538661785629) (lf 138553498501216) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338139) (lf 1022424880303865918) (lf 6510338139) (lf 6510338139)) (node (lf 114852565098911132447113276) (lf 828743701605318676) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 548869) (lf 1139548161054572732) (lf 8117414150532183326740) (lf 548869)) (node (lf 55528894308389) (lf 1080976068271767559) (lf 972881979425620030) (lf 55528894308389)) (node (lf 139100906021045) (lf 139653278580836) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451415) (lf 1022425980218163268) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1006739467) (lf 3260709) (lf 8560145016600784257046) (lf 1006739467)) (node (lf 12550758563) (lf 112158239719452) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 9298239994716249522262) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563297027211302) (lf 6936669403027247153164) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7748434236364146507923) (lf 3293529) (lf 6936723457217891975200) (lf 7748434236364146507923)) (node (lf 11215841098488869093392) (lf 837765196256067630) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071970524325265550) (lf 1022399588717477908) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389500973) (lf 6789077437138304417806) (lf 8389500973) (lf 8389500973))) (node (node (lf 33537051025429) (lf 138546786828295) (lf 8117423167627042734118) (lf 33537051025429)) (node (lf 105015777091751) (lf 1035927977907241014) (lf 105015777091751) (lf 105015777091751)) (node (lf 972895731106496662) (lf 124805307826208) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023603) (lf 8117423154432903200782) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335443) (lf 8523817073) (lf 8560280123490093989908) (lf 1335443)) (node (lf 56628540203047) (lf 1144034160575987719) (lf 1044956066809086032) (lf 56628540203047)) (node (lf 8523341871) (lf 963882478497087564) (lf 8523341871) (lf 8523341871)) (node (lf 53332690018337) (lf 16845094992) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 80999653353768227677749252) (lf 3309873) (lf 8117288053041151606810) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 1144034160575987740) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107553867) (lf 9298194966416557129828) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642343) (lf 8560009903114404757516) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5838921751) (lf 3424615) (lf 828750298675085344) (lf 5838921751)) (node (lf 1080961228892078224) (lf 102266661453876) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6107586627) (lf 1130488178931875862) (lf 6107586627) (lf 6107586627)) (node (lf 7584210991) (lf 7969687072256372719630) (lf 7584210991) (lf 7584210991))) (node (node (lf 85837127663781805736280076) (lf 1080959577006932014) (lf 855780692532379696) (lf 85837127663781805736280076)) (node (lf 1515577) (lf 981886981401952314) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 1022435873675477028) (lf 15101272217) (lf 15101272217)) (node (lf 16980549813) (lf 6493929535256949604372) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 319495) (lf 3211529) (lf 7231844335302459260950) (lf 319495)) (node (lf 3288670247) (lf 837764092583575580) (lf 3288670247) (lf 3288670247)) (node (lf 8338874188302428700867) (lf 9372081008709192351820) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709823844512) (lf 639588118269378572) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 7600842263877932630150) (lf 3506491) (lf 828746999200677914) (lf 7600842263877932630150)) (node (lf 8707709976289488437388) (lf 98967589650476) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132727140365) (lf 846753702403866636) (lf 51132727140365) (lf 51132727140365)) (node (lf 893027) (lf 8117396131735627300876) (lf 893027) (lf 893027))) (node (node (lf 5972893717) (lf 3375485) (lf 891800693458386976) (lf 5972893717)) (node (lf 33538930286643) (lf 8855364995867386429492) (lf 33538930286643) (lf 33538930286643)) (node (lf 14832836805) (lf 1044959918186889238) (lf 14832836805) (lf 14832836805)) (node (lf 16040714415) (lf 6789149494732342476814) (lf 16040714415) (lf 16040714415))) (node (node (lf 4228079631) (lf 981886979388424199) (lf 8117414170323392626744) (lf 4228079631)) (node (lf 1531963) (lf 138552156323916) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 1022425978875985968) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17114783959) (lf 8117261028144852451348) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 79791760605869320014184452) (lf 3227927) (lf 6936804516513626652694) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 13690830876) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 1035941172046774350) (lf 56630687948871) (lf 56630687948871)) (node (lf 130307766132933) (lf 8559955859918876213260) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11879456911) (lf 3457359) (lf 972862187813601306) (lf 11879456911)) (node (lf 131404458762415) (lf 8265105209906579554348) (lf 131404458762415) (lf 131404458762415)) (node (lf 8707854107422429315212) (lf 1130488178395004942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 8117540246923703418892) (lf 1958091) (lf 1958091))) (node (node (lf 3959660571) (lf 126452897726469) (lf 855774095462613028) (lf 3959660571)) (node (lf 9002857885867424759972) (lf 119858981978166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52232775721031) (lf 1130522264061280282) (lf 52232775721031) (lf 52232775721031)) (node (lf 958563) (lf 7010591488410552565774) (lf 958563) (lf 958563))) (node (node (lf 123156108083344) (lf 15435874311) (lf 972878680890736696) (lf 123156108083344)) (node (lf 9224227824150620029082) (lf 139652339056726) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853197) (lf 124806918553656) (lf 14832853197) (lf 14832853197)) (node (lf 1007707) (lf 6789194534027151147028) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 548871) (lf 8523735135) (lf 855765299369590804) (lf 548871)) (node (lf 88255274414891845003001860) (lf 1135019265344110668) (lf 8560181070686570725444) (lf 88255274414891845003001860)) (node (lf 138551150198964) (lf 139653412798566) (lf 138551150198964) (lf 138551150198964)) (node (lf 8523604059) (lf 124807723860036) (lf 8523604059) (lf 8523604059))) (node (node (lf 11476770955) (lf 3309863) (lf 82469680971798) (lf 11476770955)) (node (lf 26941055131685) (lf 981897974504865820) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047094345) (lf 8486511200076538052698) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288167) (lf 8117261023746805940236) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 83417800140907063963435012) (lf 3440987) (lf 7010555469509138186272) (lf 83417800140907063963435012)) (node (lf 11216124826914660876304) (lf 123156980039726) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 44535523156041) (lf 1022408384810631188) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175177933) (lf 675618014800035854) (lf 16175177933) (lf 16175177933))) (node (node (lf 51131384569883) (lf 11543085063) (lf 91265773994022) (lf 51131384569883)) (node (lf 135802102669463) (lf 123157785346106) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108003719927611542) (lf 1130524463487221792) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859795) (lf 8117450176030667472910) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1089541) (lf 8389599329) (lf 6936669408524805292054) (lf 1089541)) (node (lf 100617059377319) (lf 1080989262411497479) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551833775) (lf 981896877006602316) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332555800657) (lf 138003205570648) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 774698310208405636) (lf 3506485) (lf 738675007592628250) (lf 774698310208405636)) (node (lf 97318390243469) (lf 123153356161052) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980235) (lf 1135033558257041510) (lf 13758980235) (lf 13758980235)) (node (lf 62129454227529) (lf 6936723446222775697420) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 819738705199775878) (lf 3391851) (lf 7969840204539308245024) (lf 819738705199775878)) (node (lf 3557187603) (lf 112162266251316) (lf 3557187603) (lf 3557187603)) (node (lf 1728659) (lf 792716004433461270) (lf 1728659) (lf 1728659)) (node (lf 8523735119) (lf 6493974567954688507918) (lf 8523735119) (lf 8523735119))) (node (node (lf 2214813711) (lf 12080685108) (lf 891809489551409200) (lf 2214813711)) (node (lf 66524279136281) (lf 9371954898024021098554) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961290) (lf 1022413883576811558) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023543) (lf 675621313334919188) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1368199) (lf 3326217) (lf 720658410059857942) (lf 1368199)) (node (lf 3825541157) (lf 1080959575597105180) (lf 3825541157) (lf 3825541157)) (node (lf 11953832472922519257092) (lf 8486466157483194499150) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123709823844512) (lf 5534689831825006821388) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1140973581) (lf 3195205) (lf 8560117997202043240474) (lf 1140973581)) (node (lf 34637904994319) (lf 8043618180232095678508) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939107644646129676) (lf 1022425976460066828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909355) (lf 7969840193544191967244) (lf 909355) (lf 909355))) (node (node (lf 10268893333) (lf 3473789) (lf 1044923081460154400) (lf 10268893333)) (node (lf 33538661720085) (lf 8855419039062914973748) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564237461) (lf 1022408385213284378) (lf 14564237461) (lf 14564237461)) (node (lf 7584161873) (lf 7969741115451901263886) (lf 7584161873) (lf 7584161873))) (node (node (lf 6375530511) (lf 13690830855) (lf 855785089639366712) (lf 6375530511)) (node (lf 94905178124558541550600218) (lf 123159127523406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 96763667791920) (lf 53332555816989) (lf 53332555816989)) (node (lf 16577650871) (lf 6493974571253223391252) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1646727) (lf 3490077) (lf 7969822184643240591382) (lf 1646727)) (node (lf 3154485291) (lf 15033171996) (lf 3154485291) (lf 3154485291)) (node (lf 118211393151171) (lf 9372081009808703979598) (lf 118211393151171) (lf 118211393151171)) (node (lf 134706081079461) (lf 6493929530858903093260) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1204243) (lf 3260753) (lf 8117540254620284813338) (lf 1204243)) (node (lf 105015105872015) (lf 981879284820557868) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232238784583) (lf 1022408384407977998) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056395) (lf 5534689832924518449166) (lf 2056395) (lf 2056395))) (node (node (lf 120409073868947) (lf 98959536390151) (lf 6789194543922755797030) (lf 120409073868947)) (node (lf 9002857885867424645268) (lf 131953610063926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151174) (lf 137999044821018) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974899) (lf 8117396132835138928654) (lf 974899) (lf 974899))) (node (node (lf 123156108083344) (lf 1089656) (lf 7969885255928744820796) (lf 123156108083344)) (node (lf 1548349) (lf 14630715482) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 124807186874428) (lf 16980386013) (lf 16980386013)) (node (lf 2056411) (lf 792714904586289172) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 1138821) (lf 140204511772910) (lf 972858889278717972) (lf 1138821)) (node (lf 125906229502117) (lf 1080977169327194190) (lf 990900775847329862) (lf 125906229502117)) (node (lf 34638576148527) (lf 16912449656) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523604047) (lf 1022438074980466758) (lf 8523604047) (lf 8523604047))) (node (node (lf 13624270987) (lf 3506477) (lf 1044917583902130198) (lf 13624270987)) (node (lf 33538124849165) (lf 1080977167783411740) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 9372026973210245202010) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394278) (lf 6789122472035066576908) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 99516071190675) (lf 3342685) (lf 8117360113933724549152) (lf 99516071190675)) (node (lf 132503030849681) (lf 139649654702126) (lf 132503030849681) (lf 132503030849681)) (node (lf 53331750412361) (lf 1022424877485293588) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676909) (lf 8559964868217642598414) (lf 15906676909) (lf 15906676909))) (node (node (lf 33537319477261) (lf 1080958476085460999) (lf 7969822198936891752496) (lf 33537319477261)) (node (lf 135802505322647) (lf 12483231802) (lf 135802505322647) (lf 135802505322647)) (node (lf 103972048137830297584074776) (lf 1022408385884373028) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8389599349) (lf 990869989521752078) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 565253) (lf 3162371) (lf 7969687076654419230742) (lf 565253)) (node (lf 127005875364007) (lf 1080990363466727526) (lf 127005875364007) (lf 127005875364007)) (node (lf 139650796044462) (lf 8486529206778466173004) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332555735073) (lf 1044959922884509788) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 918828891648401540) (lf 3211577) (lf 6936768489915630878746) (lf 918828891648401540)) (node (lf 130304812884133) (lf 125352379449372) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698504387) (lf 1022395190134030348) (lf 14698504387) (lf 14698504387)) (node (lf 132506789404841) (lf 7231916387398939181068) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 963870385950048390) (lf 3482023) (lf 855771895499833376) (lf 963870385950048390)) (node (lf 12148170915) (lf 123157382692916) (lf 12148170915) (lf 12148170915)) (node (lf 14698569923) (lf 1130507970141470742) (lf 14698569923) (lf 14698569923)) (node (lf 17114734831) (lf 7231844330904412749838) (lf 17114734831) (lf 17114734831))) (node (node (lf 4228128791) (lf 1144013269854748679) (lf 972874282844225584) (lf 4228128791)) (node (lf 11511308765289616048152) (lf 1144016568390189114) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 104576584825607806998102042) (lf 1022425978204897318) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147447) (lf 8559964871516177481748) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 204807) (lf 3178773) (lf 747680006884605974) (lf 204807)) (node (lf 7046897705) (lf 1144013269854748700) (lf 7046897705) (lf 7046897705)) (node (lf 13758931139) (lf 9371909873022863589454) (lf 13758931139) (lf 13758931139)) (node (lf 1876195) (lf 6493920523659648335884) (lf 1876195) (lf 1876195))) (node (node (lf 2214731789) (lf 3162439) (lf 7969840201240773361690) (lf 2214731789)) (node (lf 91277957943850287122169870) (lf 119858310889516) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629957) (lf 1130524462145044492) (lf 130306960629957) (lf 130306960629957)) (node (lf 109412288176133264657432618) (lf 8117423153333391573004) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805780629) (lf 3408255) (lf 8560280130087163756576) (lf 10805780629)) (node (lf 101716973740181) (lf 9372080995515052818484) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443285653) (lf 1022420479841370138) (lf 16443285653) (lf 16443285653)) (node (lf 132507192074417) (lf 6936768483318561112078) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10551960982613844508686) (lf 14630469639) (lf 891813886658396216) (lf 10551960982613844508686)) (node (lf 105016045559979) (lf 139651802185806) (lf 105016045559979) (lf 105016045559979)) (node (lf 68725987057741) (lf 1022420481854636088) (lf 68725987057741) (lf 68725987057741)) (node (lf 8121131065) (lf 7231844334202947633172) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 1646725) (lf 3490079) (lf 7305757412386998288406) (lf 1646725)) (node (lf 3959808043) (lf 983068) (lf 3959808043) (lf 3959808043)) (node (lf 8486466154191170060422) (lf 9298140915524447191126) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 675616915288408076) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10403094675) (lf 3424599) (lf 1044919782925385754) (lf 10403094675)) (node (lf 7010555477762724118670) (lf 1135001672419835948) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104501263) (lf 1130507969604599822) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 6936642382528994508814) (lf 1941613) (lf 1941613))) (node (node (lf 119859250946194) (lf 1105948) (lf 6936804525309719674918) (lf 119859250946194)) (node (lf 31339772698647) (lf 918834387595395126) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 1022413883174158368) (lf 119311441748167) (lf 119311441748167)) (node (lf 111830139851395718072385586) (lf 7305757407988951777294) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476967587) (lf 16912449543) (lf 1044938474622943292) (lf 11476967587)) (node (lf 33539064438813) (lf 126458870415456) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690034775) (lf 124807186989116) (lf 53332690034775) (lf 53332690034775)) (node (lf 8389566525) (lf 828743700665794580) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 1204359) (lf 1148555360443678910) (lf 8117540251321749930004) (lf 1204359)) (node (lf 8412526040113556504708) (lf 1035945571099918422) (lf 990900775981645894) (lf 8412526040113556504708)) (node (lf 69823216705583) (lf 8265069198701746569292) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510338141) (lf 124809065988176) (lf 6510338141) (lf 6510338141))) (node (node (lf 1155085) (lf 3457327) (lf 7010483408616565243930) (lf 1155085)) (node (lf 90673421238057828838834188) (lf 1144031961552699420) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 8486529217773582450784) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 720652911562194956) (lf 1908841) (lf 1908841))) (node (node (lf 810731505810817156) (lf 3424613) (lf 7010591498306157215776) (lf 810731505810817156)) (node (lf 1080961229026328744) (lf 1144009971320422446) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 101553901283135817486237712) (lf 1022438071625023508) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1957999) (lf 6936669404126758780942) (lf 1957999) (lf 1957999))) (node (node (lf 51129237020685) (lf 11677319175) (lf 846773492338098224) (lf 51129237020685)) (node (lf 9076653869361651925142) (lf 9371864826031473524794) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384921) (lf 1022421580024102948) (lf 14564384921) (lf 14564384921)) (node (lf 8389566517) (lf 990869989656068110) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1613957) (lf 3514795) (lf 6493974572352735019030) (lf 1613957)) (node (lf 8486322024707362447494) (lf 138547525812344) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13356277955) (lf 9298239989218691383372) (lf 13356277955) (lf 13356277955)) (node (lf 6510288929) (lf 5903597691702104670220) (lf 6510288929) (lf 6510288929))) (node (node (lf 113811198713999) (lf 3359035) (lf 8560081968405024210970) (lf 113811198713999)) (node (lf 8707709976289488486564) (lf 138546787581980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388921925) (lf 1022405085738827788) (lf 44535388921925) (lf 44535388921925)) (node (lf 1049465172316979368) (lf 8560081960708442816524) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 3825410071) (lf 3424633) (lf 8560145022098342395936) (lf 3825410071)) (node (lf 12282388627) (lf 138550545711156) (lf 12282388627) (lf 12282388627)) (node (lf 14564352149) (lf 1022435872735952918) (lf 14564352149) (lf 14564352149)) (node (lf 16040911055) (lf 720654012013346830) (lf 16040911055) (lf 16040911055))) (node (node (lf 6375858209) (lf 1080963975187660854) (lf 7010609525898806263864) (lf 6375858209)) (node (lf 101717040857256) (lf 119860458373196) (lf 101717040857256) (lf 101717040857256)) (node (lf 1126020867820241098) (lf 91266109653030) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 7986798679) (lf 6936669407425293664276) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 335889) (lf 3293461) (lf 7010555464011580047382) (lf 335889)) (node (lf 15637749927) (lf 1008908577555300380) (lf 15637749927) (lf 15637749927)) (node (lf 8412634141899923931268) (lf 8486511193479468286030) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876069) (lf 666609716033650700) (lf 1876069) (lf 1876069))) (node (node (lf 5436088337) (lf 3440973) (lf 855768597904474138) (lf 5436088337)) (node (lf 97318524510351) (lf 11543707692) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062970472097464516) (lf 1044959917515800588) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1941707) (lf 891789698342109196) (lf 1941707) (lf 1941707))) (node (node (lf 14563942553) (lf 3244417) (lf 8560081973902582349860) (lf 14563942553)) (node (lf 103916265447573) (lf 9297996782744185028662) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098997070428668052) (lf 1022425977399590938) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1085498367919587504) (lf 8117360104038119899150) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 6509830173) (lf 15033491552) (lf 972878680488017976) (lf 6509830173)) (node (lf 105015911276715) (lf 126458199326806) (lf 105015911276715) (lf 105015911276715)) (node (lf 12839366271999406604316) (lf 972878681226281016) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 66527500640313) (lf 720657310548230164) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1384601) (lf 3326241) (lf 846759199626461206) (lf 1384601)) (node (lf 11611234443) (lf 981896874993221660) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 9371954913417183887446) (lf 4899528773) (lf 4899528773)) (node (lf 1892455) (lf 8559964867118130970636) (lf 1892455) (lf 1892455))) (node (node (lf 12013723795) (lf 3178841) (lf 6936714450018637217824) (lf 12013723795)) (node (lf 8781505959783715618958) (lf 100067235512366) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 113813078204559) (lf 1022435872199081998) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501029) (lf 666610816484802574) (lf 8389501029) (lf 8389501029))) (node (node (lf 18143888236557) (lf 126452897726492) (lf 828753597209968678) (lf 18143888236557)) (node (lf 93696104703966975552176150) (lf 8265123229802647207990) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 135804250415255) (lf 1022421579755667488) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007219) (lf 846754801579950094) (lf 2007219) (lf 2007219))) (node (node (lf 8338730055520019054755) (lf 17046683655) (lf 8560280145480326545468) (lf 8338730055520019054755)) (node (lf 68723570810925) (lf 139653010145376) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338135) (lf 124807321092158) (lf 6510338135) (lf 6510338135)) (node (lf 139104664395965) (lf 8560117993903508357140) (lf 139104664395965) (lf 139104664395965)))))) (node (node (node (node (node (lf 90119) (lf 1139548160517701820) (lf 846758100114833428) (lf 90119)) (node (lf 55528894341157) (lf 1080976069815566412) (lf 1044939574134685758) (lf 55528894341157)) (node (lf 139100906021037) (lf 131956831289446) (lf 139100906021037) (lf 139100906021037)) (node (lf 6376087639) (lf 124807723745348) (lf 6376087639) (lf 6376087639))) (node (node (lf 1812045835) (lf 3309861) (lf 882787996645490710) (lf 1812045835)) (node (lf 12550758539) (lf 1135019264605519900) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 9372026971011221946454) (lf 5973286981) (lf 5973286981)) (node (lf 131407277777095) (lf 7010456379322219577356) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1220629) (lf 3342681) (lf 747685505382268960) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 112161863598126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 130855776895118) (lf 1022401787740766228) (lf 130855776895118) (lf 130855776895118)) (node (lf 7315497005) (lf 6936651389728249266190) (lf 7315497005) (lf 7315497005))) (node (node (lf 51129237069845) (lf 139646432673799) (lf 855775194974240806) (lf 51129237069845)) (node (lf 105015777091735) (lf 113262180548666) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108004270019068054) (lf 137999447359520) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056419) (lf 855762000834707470) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597587) (lf 8523817057) (lf 5903651740395191353366) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 1080987063388209159) (lf 127550328914000) (lf 88858040197222780681601030)) (node (lf 105015911309487) (lf 9298122895628379537484) (lf 105015911309487) (lf 105015911309487)) (node (lf 6510338129) (lf 127558583386192) (lf 6510338129) (lf 6510338129))) (node (node (lf 81000833945388945089052676) (lf 3375413) (lf 720660609083113498) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 1026943867054456860) (lf 103915460059301) (lf 103915460059301)) (node (lf 13893214411) (lf 9298240002412830916708) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243913) (lf 6936714439023520940044) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 84023517546404981246148614) (lf 3457383) (lf 7010609512704666730528) (lf 84023517546404981246148614)) (node (lf 1466419) (lf 7600896326860307644468) (lf 1466419) (lf 1466419)) (node (lf 1761491) (lf 1022405086409916438) (lf 1761491) (lf 1761491)) (node (lf 8523735143) (lf 8117261024846317568014) (lf 8523735143) (lf 8523735143))) (node (node (lf 85837127663780156267462668) (lf 95666438078510) (lf 882802289357127728) (lf 85837127663780156267462668)) (node (lf 31339772813353) (lf 9298140900131284402234) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627905540248) (lf 1022438072698765348) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2007269) (lf 6789077440436839301140) (lf 2007269) (lf 2007269)))) (node (node (node (lf 581639) (lf 3227913) (lf 720658409120333846) (lf 581639)) (node (lf 3825541159) (lf 11543085084) (lf 3825541159) (lf 3825541159)) (node (lf 1613893) (lf 8043744299713359953998) (lf 1613893) (lf 1613893)) (node (lf 123709823844512) (lf 7969633027961332547596) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 927837190414786694) (lf 3522875) (lf 7969822186842263846938) (lf 927837190414786694)) (node (lf 1433647) (lf 8855247897879028072492) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 1022420478901846028) (lf 51132458639373) (lf 51132458639373)) (node (lf 893003) (lf 828739303558807564) (lf 893003) (lf 893003))) (node (node (lf 3825475609) (lf 3391869) (lf 972865486348484640) (lf 3825475609)) (node (lf 33538930286629) (lf 9298086853637220974644) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443482329) (lf 1022405086678351898) (lf 16443482329) (lf 16443482329)) (node (lf 1974385) (lf 6936723447322287325198) (lf 1974385) (lf 1974385))) (node (node (lf 6375563279) (lf 1008908577555300359) (lf 846777891324133432) (lf 6375563279)) (node (lf 34638710399003) (lf 139651667968076) (lf 34638710399003) (lf 34638710399003)) (node (lf 1810525) (lf 124806381568048) (lf 1810525) (lf 1810525)) (node (lf 17114783927) (lf 693635712783958036) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1187975) (lf 3277079) (lf 7010591492808599076886) (lf 1187975)) (node (lf 15637815465) (lf 13825064988) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 9298239990318203011150) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132901) (lf 5682272791614206427148) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10805715085) (lf 3490127) (lf 990876586591518746) (lf 10805715085)) (node (lf 131403519221903) (lf 8855401020266358947884) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062970472097415308) (lf 1022405085873045518) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1958059) (lf 972854491634925580) (lf 1958059) (lf 1958059))) (node (node (lf 6107144219) (lf 131950455947269) (lf 891802892481642532) (lf 6107144219)) (node (lf 9002857885867424759956) (lf 123157516910646) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 52232775720983) (lf 1022438072027676698) (lf 52232775720983) (lf 52232775720983)) (node (lf 958547) (lf 7305739393590442262542) (lf 958547) (lf 958547))) (node (node (lf 15033704600) (lf 16107217008) (lf 990893079400251448) (lf 15033704600)) (node (lf 9224227824150619963546) (lf 123159932829786) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 1044959920468590648) (lf 16980353243) (lf 16980353243)) (node (lf 1007675) (lf 6936768486617095995412) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 155659) (lf 8523604031) (lf 8560145015501272629268) (lf 155659)) (node (lf 99517413499043) (lf 1144026464598868044) (lf 107758448410692) (lf 99517413499043)) (node (lf 138551150198956) (lf 16107110512) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825364418639) (lf 1044959921273897028) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 13624254603) (lf 3375405) (lf 1044917583902015510) (lf 13624254603)) (node (lf 33538393350181) (lf 1008919572671741980) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047159881) (lf 9298167939321234718810) (lf 7047159881) (lf 7047159881)) (node (lf 128108608413863) (lf 693631314737446924) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10182728842672787832836) (lf 3473755) (lf 7231916398394055458848) (lf 10182728842672787832836)) (node (lf 97318524526761) (lf 131953073193006) (lf 97318524526761) (lf 97318524526761)) (node (lf 53331750412365) (lf 1022413882368851988) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177901) (lf 7969669057857863204878) (lf 16175177901) (lf 16175177901))) (node (node (lf 18143888187405) (lf 11543830572) (lf 972868785286086694) (lf 18143888187405)) (node (lf 105015642841239) (lf 125356808634426) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 124805307940896) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 882783598598979598) (lf 1859763) (lf 1859763)))) (node (node (node (lf 106501) (lf 8389533793) (lf 7010456384819777716246) (lf 106501)) (node (lf 100617059360931) (lf 1080989263955099748) (lf 100617059360931) (lf 100617059360931)) (node (lf 105015844192430) (lf 9298140910026889052236) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510321753) (lf 1044959922616074328) (lf 6510321753) (lf 6510321753))) (node (node (lf 918813498284261508) (lf 3424567) (lf 8117315074638915878938) (lf 918813498284261508)) (node (lf 103915728511117) (lf 1135030259721961500) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198019) (lf 1144040757646000230) (lf 13893198019) (lf 13893198019)) (node (lf 66527500738601) (lf 747674510265991180) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 963853893275631750) (lf 3457387) (lf 8117414157129253093408) (lf 963853893275631750)) (node (lf 3959873587) (lf 113261777895476) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 1022413882503069718) (lf 14698602707) (lf 14698602707)) (node (lf 8523735087) (lf 6789122473134578204686) (lf 8523735087) (lf 8523735087))) (node (node (lf 4228128795) (lf 12080021511) (lf 972874282441506864) (lf 4228128795)) (node (lf 11511025036863824265240) (lf 9298239979323086733370) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357961242) (lf 1022420480646676518) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523817079) (lf 7969669061156398088212) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1630343) (lf 3195149) (lf 8560009908611962896406) (lf 1630343)) (node (lf 7046766629) (lf 819754091852234780) (lf 7046766629) (lf 7046766629)) (node (lf 97926681079912863791333380) (lf 8855401038958056620110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 5682263784414951669772) (lf 1859683) (lf 1859683))) (node (node (lf 2214731791) (lf 3260741) (lf 7010609509406131847194) (lf 2214731791)) (node (lf 25841409253391) (lf 8855274919476792344620) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849541) (lf 124803965648908) (lf 121509793849541) (lf 121509793849541)) (node (lf 811083) (lf 8117414146134136815628) (lf 811083) (lf 811083))) (node (node (lf 10805780631) (lf 3506557) (lf 8117540257918819696672) (lf 10805780631)) (node (lf 93091568025198314593337380) (lf 981883682867068980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443449493) (lf 1022413882771505178) (lf 16443449493) (lf 16443449493)) (node (lf 7584161841) (lf 8117315068041846112270) (lf 7584161841) (lf 7584161841))) (node (node (lf 6375858199) (lf 13825515598) (lf 8117423177522647384120) (lf 6375858199)) (node (lf 94905178115550791936065562) (lf 131955220676686) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718605901) (lf 124806381682736) (lf 68725718605901) (lf 68725718605901)) (node (lf 1144050110474928310) (lf 6789122476433113088020) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1187973) (lf 3522845) (lf 828744801116946454) (lf 1187973)) (node (lf 3020251171) (lf 15301640220) (lf 3020251171) (lf 3020251171)) (node (lf 127008023109831) (lf 8265123247394833252438) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307497435301) (lf 6789077436038792790028) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1543675923) (lf 3293521) (lf 972862188216320026) (lf 1543675923)) (node (lf 131404458746023) (lf 9298140892434703007788) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523106831) (lf 1022413881966198798) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056363) (lf 5682263785514463297550) (lf 2056363) (lf 2056363))) (node (node (lf 120409073868939) (lf 100059182235655) (lf 8117360117232259432486) (lf 120409073868939)) (node (lf 1499191) (lf 12214796342) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 1044959918455324698) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811091) (lf 828740403070435342) (lf 811091) (lf 811091))) (node (node (lf 2617548835) (lf 983047) (lf 891816086621175868) (lf 2617548835)) (node (lf 33539064504365) (lf 138553095848026) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218701) (lf 1022435875286089788) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056379) (lf 8560081965106489327636) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1204357) (lf 1148555360443678910) (lf 990873288056635412) (lf 1204357)) (node (lf 6641602578041397330052) (lf 1144027564110495822) (lf 108857960038470) (lf 6641602578041397330052)) (node (lf 4228341815) (lf 17046683768) (lf 4228341815) (lf 4228341815)) (node (lf 1843297) (lf 124807858077766) (lf 1843297) (lf 1843297))) (node (node (lf 11476885643) (lf 3359023) (lf 6493974574551758274586) (lf 11476885643)) (node (lf 90671650296583557193433100) (lf 1135020364117164060) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564270277) (lf 1135026961187274842) (lf 14564270277) (lf 14564270277)) (node (lf 8781695141208057757862) (lf 6936696424625011425292) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10268876947) (lf 3318163) (lf 792721501656055840) (lf 10268876947)) (node (lf 132503030833321) (lf 927837188803641390) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192783) (lf 1022425976996937748) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484301) (lf 5903651735997144842254) (lf 16980484301) (lf 16980484301))) (node (node (lf 51129505521677) (lf 94566926450732) (lf 8117396151526836600880) (lf 51129505521677)) (node (lf 135801968320663) (lf 138550948364346) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691900407449987383320) (lf 1022413883442593828) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8121131109) (lf 78071634460686) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1155205) (lf 3195139) (lf 8117261029244364079126) (lf 1155205)) (node (lf 6715398561535624495238) (lf 126451891093509) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139650796011694) (lf 8855473095452583051340) (lf 139650796011694) (lf 139650796011694)) (node (lf 6510321697) (lf 127558583386206) (lf 6510321697) (lf 6510321697))) (node (node (lf 1171471) (lf 3227961) (lf 792718202181648410) (lf 1171471)) (node (lf 130303739076749) (lf 1080990361923141660) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698504331) (lf 1022398488668962828) (lf 14698504331) (lf 14698504331)) (node (lf 1080992019110461640) (lf 792710505600253964) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1253401) (lf 3359091) (lf 7969849211738563002400) (lf 1253401)) (node (lf 12148170899) (lf 125356405981236) (lf 12148170899) (lf 12148170899)) (node (lf 14698569875) (lf 1022424877619511318) (lf 14698569875) (lf 14698569875)) (node (lf 16175194319) (lf 720654011073822734) (lf 16175194319) (lf 16175194319))) (node (node (lf 6375612439) (lf 12214902838) (lf 990888681353740336) (lf 6375612439)) (node (lf 101717107974313) (lf 9372080998813587701818) (lf 101717107974313) (lf 101717107974313)) (node (lf 121510733439179) (lf 124805710479398) (lf 121510733439179) (lf 121510733439179)) (node (lf 8523800679) (lf 5903651739295679725588) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 335879) (lf 3195157) (lf 8117315072439892623382) (lf 335879)) (node (lf 11342766245) (lf 12214255644) (lf 11342766245) (lf 11342766245)) (node (lf 125907840311491) (lf 8265123242996786741326) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892579) (lf 6789068428839538032652) (lf 1892579) (lf 1892579))) (node (node (lf 3288473613) (lf 3260743) (lf 8117414153830718210074) (lf 3288473613)) (node (lf 91277957943850287122137102) (lf 123156845821996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121509793800333) (lf 76972458491916) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958125) (lf 855760901323079692) (lf 1958125) (lf 1958125))) (node (node (lf 12416393365) (lf 3441023) (lf 1044923081460269088) (lf 12416393365)) (node (lf 103915996995749) (lf 102266795671606) (lf 103915996995749) (lf 103915996995749)) (node (lf 1098999269854691524) (lf 1130506870898262042) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 132507057856689) (lf 7010555459613533536270) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10551960982613844475918) (lf 15033171973) (lf 7969885253729721565240) (lf 10551960982613844475918)) (node (lf 105016045559963) (lf 119861129461846) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332555702301) (lf 1022424879901212728) (lf 53332555702301) (lf 53332555702301)) (node (lf 8121032793) (lf 720657309608706068) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1253521) (lf 3522847) (lf 846759198686937110) (lf 1253521)) (node (lf 11745468587) (lf 16912449564) (lf 11745468587) (lf 11745468587)) (node (lf 8486466157489772093574) (lf 9371927891819419615318) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8707908163813707907236) (lf 7969669056758351577100) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 12013707411) (lf 3473751) (lf 6125057710773940551712) (lf 12013707411)) (node (lf 8781505959783715651750) (lf 1144008871808794668) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465414) (lf 1022424877082640398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194661) (lf 7010429358823966933006) (lf 7584194661) (lf 7584194661))) (node (node (lf 119859250946186) (lf 117656804573212) (lf 7231952430489609371686) (lf 119859250946186)) (node (lf 34638307581975) (lf 9298077847537477845046) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748119) (lf 1022418281220735008) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023669) (lf 846754800640425998) (lf 2023669) (lf 2023669))) (node (node (lf 12013838499) (lf 16912539772) (lf 972880879913992252) (lf 12013838499)) (node (lf 68723570860077) (lf 131956428636256) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690034767) (lf 138001326522428) (lf 53332690034767) (lf 53332690034767)) (node (lf 8389500989) (lf 7969822183543728963604) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 1204363) (lf 8523849849) (lf 972858889681436692) (lf 1204363)) (node (lf 8412526040113757855876) (lf 1080981567373705302) (lf 990910671452045392) (lf 8412526040113757855876)) (node (lf 8523341883) (lf 9298086866831360507980) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051105) (lf 138003205521488) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 42333143932939) (lf 3522863) (lf 7231844337501482516506) (lf 42333143932939)) (node (lf 90673421238059478307602444) (lf 1008926169741606940) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302231115) (lf 8855464099248444571744) (lf 5302231115) (lf 5302231115)) (node (lf 62129454243941) (lf 7969714092754625363980) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1237015) (lf 3457381) (lf 828750297735561248) (lf 1237015)) (node (lf 8855234388183685070992) (lf 6863008549512073887796) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 101553901350691461298454544) (lf 124804502634516) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584211047) (lf 7010456380421731205134) (lf 7584211047) (lf 7584211047))) (node (node (lf 51131384569877) (lf 918829990421299246) (lf 846773493277622320) (lf 51131384569877)) (node (lf 9076626847213796245654) (lf 9298086856935755857978) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509769) (lf 1022424878559035428) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852564533) (lf 1044913185855619086) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1105927) (lf 3547567) (lf 6789122477532624715798) (lf 1105927)) (node (lf 8486322024707295297670) (lf 139646903238776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624729795) (lf 9372026965513663807564) (lf 13624729795) (lf 13624729795)) (node (lf 6510223393) (lf 6493893502061884063756) (lf 6510223393) (lf 6510223393))) (node (node (lf 113811198697611) (lf 3391803) (lf 6936804518712649908250) (lf 113811198697611)) (node (lf 8707655931444491223180) (lf 139646433427484) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 42336231399437) (lf 1022407284762116108) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110232232) (lf 6936804511016068513804) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5972893719) (lf 3449251) (lf 882793493264105504) (lf 5972893719)) (node (lf 12550824099) (lf 139650057355316) (lf 12550824099) (lf 12550824099)) (node (lf 14832787653) (lf 1022438071759241238) (lf 14832787653) (lf 14832787653)) (node (lf 16040911023) (lf 8560009904213916385294) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812127759) (lf 12483338298) (lf 7305757431078695960632) (lf 1812127759)) (node (lf 101717040857240) (lf 123158993305676) (lf 101717040857240) (lf 101717040857240)) (node (lf 1126020867820241050) (lf 1044959919260631078) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 7986798647) (lf 7010456383720266088468) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 598033) (lf 3326229) (lf 792716003158392854) (lf 598033)) (node (lf 11879653541) (lf 1080966172666970140) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 8855446074954330406990) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 7969660049559096819724) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5436219409) (lf 3457357) (lf 882790195668746266) (lf 5436219409)) (node (lf 105015240155303) (lf 138550008840236) (lf 105015240155303) (lf 105015240155303)) (node (lf 990904631520952460) (lf 1022398488803180558) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941675) (lf 990868890010124300) (lf 1941675) (lf 1941675))) (node (node (lf 14564139161) (lf 1089543) (lf 6936804524210208047140) (lf 14564139161)) (node (lf 101716973625493) (lf 112162400469046) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269451923604) (lf 124804905173018) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 132507124990128) (lf 792711606051405838) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 6509830169) (lf 15301910628) (lf 990893079265935416) (lf 6509830169)) (node (lf 105015911276699) (lf 131955757547606) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305051) (lf 1022435875017654328) (lf 15101305051) (lf 15101305051)) (node (lf 113643491687329514818043960) (lf 8560009907512451268628) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1646745) (lf 3178789) (lf 855766397941694486) (lf 1646745)) (node (lf 11745452195) (lf 1008918473160097820) (lf 11745452195) (lf 11745452195)) (node (lf 5436416071) (lf 1026938370838528086) (lf 5436416071) (lf 5436416071)) (node (lf 57731273252903) (lf 5903651734897633214476) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14161207443) (lf 3211609) (lf 8117306070738196004896) (lf 14161207443)) (node (lf 8781505959233624260750) (lf 7896026214343152943150) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 124804099981326) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315693645) (lf 5682272792713718054926) (lf 7315693645) (lf 7315693645))) (node (node (lf 33537319477275) (lf 131948911755271) (lf 8560118003799113007142) (lf 33537319477275)) (node (lf 93696104730988573316399126) (lf 9298140897932261146678) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 118211661586583) (lf 1130507970812559392) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056439) (lf 7305766415188206534670) (lf 2056439) (lf 2056439))) (node (node (lf 1351717) (lf 17046757502) (lf 891817186132803646) (lf 1351717)) (node (lf 68723570810909) (lf 126459138850916) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338127) (lf 1022435875420307518) (lf 6510338127) (lf 6510338127)) (node (lf 139104127525053) (lf 7010609506107596963860) (lf 139104127525053) (lf 139104127525053)))))) (node (node (node (node (node (lf 155655) (lf 9335178535360133824700) (lf 8560136008302017871892) (lf 155655)) (node (lf 88253503491431971867082756) (lf 112159112495180) (lf 891820483728162884) (lf 88253503491431971867082756)) (node (lf 139100905971885) (lf 15436021862) (lf 139100905971885) (lf 139100905971885)) (node (lf 69825364451407) (lf 1022435875822960708) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 9597722763) (lf 3162407) (lf 891795195900248086) (lf 9597722763)) (node (lf 6862972516324592599178) (lf 1144026463994478620) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028805) (lf 1144031961552978006) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777063) (lf 693631313797922828) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 29139004465171) (lf 3359067) (lf 6789194540624220913696) (lf 29139004465171)) (node (lf 11216124826914795126800) (lf 117659421818926) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130855776862350) (lf 1022405086275698708) (lf 130855776862350) (lf 130855776862350)) (node (lf 16175177957) (lf 7010438366023221690382) (lf 16175177957) (lf 16175177957))) (node (node (lf 33537051025421) (lf 783720902088310828) (lf 882796792738512934) (lf 33537051025421)) (node (lf 135802505339063) (lf 117660227125306) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 1022435873407041568) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056403) (lf 7305793436785970806798) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597603) (lf 8523751521) (lf 6493947550754970746902) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1144037459110920199) (lf 1044953867785846872) (lf 88859811084653856798556166)) (node (lf 140200551866551) (lf 8265123241897275113548) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 1022438076188426328) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 81000834017446539126980612) (lf 3424565) (lf 8560009910810986151962) (lf 81000834017446539126980612)) (node (lf 103915460059277) (lf 1035951066443415580) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980291) (lf 1135032458745413732) (lf 13758980291) (lf 13758980291)) (node (lf 66527500754985) (lf 8117306059743079727116) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 118209782161559) (lf 3506535) (lf 7231970441589584003104) (lf 118209782161559)) (node (lf 3691421747) (lf 8855274923874838855732) (lf 3691421747) (lf 3691421747)) (node (lf 1794259) (lf 1022407285433204758) (lf 1794259) (lf 1794259)) (node (lf 7449927759) (lf 693632414249074702) (lf 7449927759) (lf 7449927759))) (node (node (lf 85837127663781805736230924) (lf 1144009971790233646) (lf 8117450194722365145136) (lf 85837127663781805736230924)) (node (lf 66524279136309) (lf 9371927876426256826426) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 124805576376356) (lf 1794139) (lf 1794139)) (node (lf 16443547829) (lf 6936651393026784149524) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1171591) (lf 3260681) (lf 7969714098252183502870) (lf 1171591)) (node (lf 7046766631) (lf 11677319196) (lf 7046766631) (lf 7046766631)) (node (lf 55530505150531) (lf 8265105228598277226574) (lf 55530505150531) (lf 55530505150531)) (node (lf 15101296800) (lf 8117206980551277395980) (lf 15101296800) (lf 15101296800))) (node (node (lf 927837190347636870) (lf 3350935) (lf 8117396139432208695322) (lf 927837190347636870)) (node (lf 34637904994343) (lf 9371756731943835041836) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947140) (lf 1022421578413490188) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 892971) (lf 7010609501709550452748) (lf 892971) (lf 892971))) (node (node (lf 5972959257) (lf 3416479) (lf 990879885126402080) (lf 5972959257)) (node (lf 33538930286613) (lf 8265105214304626065460) (lf 33538930286613) (lf 33538930286613)) (node (lf 14832836757) (lf 1130491477735243802) (lf 14832836757) (lf 14832836757)) (node (lf 7584210993) (lf 7305658328797149446158) (lf 7584210993) (lf 7584210993))) (node (node (lf 6375858203) (lf 1144016568389681159) (lf 8560136028093227171896) (lf 6375858203)) (node (lf 94905178124558541550665770) (lf 117661569302606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817037) (lf 1022435874480783408) (lf 53332555817037) (lf 53332555817037)) (node (lf 16577781975) (lf 8559982885914686996500) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1253511) (lf 3326231) (lf 7305739397988488773654) (lf 1253511)) (node (lf 15637881001) (lf 14362001436) (lf 15637881001) (lf 15637881001)) (node (lf 98531217821735768226848774) (lf 1135020364117508174) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 134705812644005) (lf 5903633720499123699724) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 11879456909) (lf 3211601) (lf 84668704227354) (lf 11879456909)) (node (lf 96218744414351) (lf 9371909854331165917228) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 1130491476929937422) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 990868890144440332) (lf 1859787) (lf 1859787))) (node (node (lf 50031738724379) (lf 95666437472284) (lf 90166262366244) (lf 50031738724379)) (node (lf 9002839869819446395028) (lf 125356540198966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106488855) (lf 1130524463084568602) (lf 48934106488855) (lf 48934106488855)) (node (lf 958515) (lf 828740402130911246) (lf 958515) (lf 958515))) (node (node (lf 15033704592) (lf 16107044871) (lf 1044936275599802424) (lf 15033704592)) (node (lf 9224218816401005428890) (lf 125358956118106) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139103053766861) (lf 1022424880169648188) (lf 139103053766861) (lf 139103053766861)) (node (lf 2072827) (lf 792714903646765076) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 286739) (lf 115457101795695841518534718) (lf 882786897133862932) (lf 286739)) (node (lf 125905692565667) (lf 963883579015348302) (lf 1044942872669454404) (lf 125905692565667)) (node (lf 138551150149804) (lf 138554572243056) (lf 138551150149804) (lf 138551150149804)) (node (lf 6376054863) (lf 124807857963078) (lf 6376054863) (lf 6376054863))) (node (node (lf 10403045515) (lf 3440941) (lf 972859989193064470) (lf 10403045515)) (node (lf 26941055082509) (lf 1026933971449659420) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512069) (lf 9371954915616207143002) (lf 13490512069) (lf 13490512069)) (node (lf 131407143297191) (lf 8559982881516640485388) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10182836929063844724740) (lf 3490139) (lf 792721500716531744) (lf 10182836929063844724740)) (node (lf 132503030849709) (lf 11677925422) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434573) (lf 1022418280415428628) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484325) (lf 8117243010447808053262) (lf 16980484325) (lf 16980484325))) (node (node (lf 33537319477269) (lf 918828887084204039) (lf 6936804530807277813808) (lf 33537319477269)) (node (lf 100617327796375) (lf 126456320278586) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769431) (lf 137999447474208) (lf 66526963769431) (lf 66526963769431)) (node (lf 1728691) (lf 8117459183229922230286) (lf 1728691) (lf 1728691)))) (node (node (node (lf 172037) (lf 8121098337) (lf 7231817313704694988822) (lf 172037)) (node (lf 127005338427555) (lf 125352379449349) (lf 127005338427555) (lf 127005338427555)) (node (lf 1144019321196298414) (lf 9371927886321861476428) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332555800609) (lf 124809334472796) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 7527046280383705464964) (lf 3473719) (lf 747682206847385626) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 1035953265466703900) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698537163) (lf 1135039055815180400) (lf 14698537163) (lf 14698537163)) (node (lf 66528037642313) (lf 6789194529629104635916) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7896026202252887867526) (lf 3539307) (lf 846764697184600096) (lf 7896026202252887867526)) (node (lf 12282405043) (lf 117659824472116) (lf 12282405043) (lf 12282405043)) (node (lf 14430134467) (lf 1022418280549646358) (lf 14430134467) (lf 14430134467)) (node (lf 7449731119) (lf 6936696425724523053070) (lf 7449731119) (lf 7449731119))) (node (node (lf 6375612443) (lf 927840488345157684) (lf 990888681219424304) (lf 6375612443)) (node (lf 94300641405253634983526424) (lf 9372026955618059157562) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825608357357895706) (lf 1022421580158320678) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8121147495) (lf 8117243013746342936596) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 57349) (lf 3244301) (lf 738672808569372694) (lf 57349)) (node (lf 3825606697) (lf 12080021532) (lf 3825606697) (lf 3825606697)) (node (lf 11953940559313576148996) (lf 963883578008715342) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 827491) (lf 5903624713299868942348) (lf 827491) (lf 827491))) (node (node (lf 3288473615) (lf 3293509) (lf 7305757414586021543962) (lf 3288473615)) (node (lf 34637770711055) (lf 9297996777246626889772) (lf 34637770711055) (lf 34637770711055)) (node (lf 112713566560397) (lf 1022435872064864268) (lf 112713566560397) (lf 112713566560397)) (node (lf 811051) (lf 846753702068322316) (lf 811051) (lf 811051))) (node (node (lf 12416393367) (lf 3539325) (lf 972865486751203360) (lf 12416393367)) (node (lf 93091568025198314593337364) (lf 9298239976024551850036) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832672917) (lf 1022418280818081818) (lf 14832672917) (lf 14832672917)) (node (lf 62129454063665) (lf 747675609777618958) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6375858191) (lf 13825064967) (lf 855785090578890808) (lf 6375858191)) (node (lf 94905178124557991190806554) (lf 13825409102) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398229021) (lf 1044959919931719728) (lf 51133398229021) (lf 51133398229021)) (node (lf 8121147481) (lf 6936696429023057936404) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1253509) (lf 3408159) (lf 8560117995003019984918) (lf 1253509)) (node (lf 3959791659) (lf 15435874332) (lf 3959791659) (lf 3959791659)) (node (lf 7896134315035445444742) (lf 8855419057754612645974) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705543946405) (lf 6936651388628737638412) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1812111379) (lf 3342673) (lf 990876586725834778) (lf 1812111379)) (node (lf 131403384938639) (lf 9371927868729675431980) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232238784527) (lf 1022418280012775438) (lf 52232238784527) (lf 52232238784527)) (node (lf 1663147) (lf 5903624714399380570126) (lf 1663147) (lf 1663147))) (node (node (lf 102264984453258) (lf 1089564) (lf 792724800190939174) (lf 102264984453258)) (node (lf 34638441930791) (lf 138550679928886) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038939215052822) (lf 1022407286104293408) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 811059) (lf 8560117990604973473806) (lf 811059) (lf 811059))) (node (node (lf 2885984291) (lf 1106040) (lf 972880879511273532) (lf 2885984291)) (node (lf 33539064504349) (lf 139652607492186) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980353229) (lf 1022438074309378108) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 6936804515414115024916) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1335429) (lf 140204511772862) (lf 81370169344020) (lf 1335429)) (node (lf 8412490009117514285188) (lf 1008923973335646294) (lf 1044943972181082182) (lf 8412490009117514285188)) (node (lf 69823216705591) (lf 139654889193596) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690051161) (lf 138001997611078) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 13624369291) (lf 3408175) (lf 6789122479731647971354) (lf 13624369291)) (node (lf 90673421238059478307651620) (lf 1144027563506122780) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638012101) (lf 1144034160576233562) (lf 15638012101) (lf 15638012101)) (node (lf 9076843046387410583718) (lf 7010483400919983849484) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12147925139) (lf 3514795) (lf 8560081971703559094304) (lf 12147925139)) (node (lf 132503030833297) (lf 8855446057362144362542) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192781) (lf 124804502519828) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980484269) (lf 6493947546356924235790) (lf 16980484269) (lf 16980484269))) (node (node (lf 51131384602653) (lf 1135001672419213319) (lf 828759094768107568) (lf 51131384602653)) (node (lf 7010591510958326464662) (lf 139650460008506) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272279) (lf 1022418281489170468) (lf 15101272279) (lf 15101272279)) (node (lf 8121131061) (lf 1044913185855504398) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1220741) (lf 3227907) (lf 693636812295585814) (lf 1220741)) (node (lf 8486285992611741450374) (lf 126451891093511) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1144019321196298414) (lf 1035940072535146572) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510288977) (lf 5460875833932270125068) (lf 6510288977) (lf 6510288977))) (node (node (lf 5301739535) (lf 3277113) (lf 8117360110635189665818) (lf 5301739535)) (node (lf 130304812884109) (lf 126451891093532) (lf 130304812884109) (lf 130304812884109)) (node (lf 8043708269824413548682) (lf 1022399588180606988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080992019110461608) (lf 8117360102938608271372) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1677910037) (lf 3424627) (lf 8117423164328507850784) (lf 1677910037)) (node (lf 12550856883) (lf 131953475846196) (lf 12550856883) (lf 12550856883)) (node (lf 14832836819) (lf 1022425977131155478) (lf 14832836819) (lf 14832836819)) (node (lf 16175194287) (lf 7969714093854136991758) (lf 16175194287) (lf 16175194287))) (node (node (lf 4228128783) (lf 12214255623) (lf 8560280138883256778800) (lf 4228128783)) (node (lf 101717107974297) (lf 113263388508236) (lf 101717107974297) (lf 101717107974297)) (node (lf 121510733439131) (lf 1022435873809694758) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523800663) (lf 6493947549655459119124) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 598023) (lf 3227925) (lf 747680007824130070) (lf 598023)) (node (lf 11879653543) (lf 1008906378532012060) (lf 11879653543) (lf 11879653543)) (node (lf 13758963909) (lf 9298140911126400680014) (lf 13758963909) (lf 13758963909)) (node (lf 1859779) (lf 6936642381429482881036) (lf 1859779) (lf 1859779))) (node (node (lf 5435957261) (lf 3342663) (lf 846761398649716762) (lf 5435957261)) (node (lf 91277957943849737030778894) (lf 125355869110316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886822541) (lf 124803965763596) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941731) (lf 8560145011103226118156) (lf 1941731) (lf 1941731))) (node (node (lf 14563877013) (lf 3506559) (lf 6789149506826970382372) (lf 14563877013)) (node (lf 103915996995733) (lf 7896044233139708969014) (lf 103915996995733) (lf 103915996995733)) (node (lf 990910679371776148) (lf 1130507970409906202) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507124990184) (lf 792711605111881742) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10551960982613441822734) (lf 15033475168) (lf 8117459206319666413624) (lf 10551960982613441822734)) (node (lf 103916399648923) (lf 123159664394326) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057693) (lf 1022425979412856888) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121032761) (lf 7969714097152671875092) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 1384593) (lf 3211553) (lf 7969840199041750106134) (lf 1384593)) (node (lf 11611234467) (lf 17046683676) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489704943750) (lf 8855446079352376918102) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003056068993060733092) (lf 8117243009348296425484) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14161191059) (lf 3490135) (lf 6493992592248802672672) (lf 14161191059)) (node (lf 8781442908838841073806) (lf 9372080991117006307372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465358) (lf 1022425976594284558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 7969660050658608447502) (lf 8389533805) (lf 8389533805))) (node (node (lf 981886983751221386) (lf 123151744991239) (lf 828753596270444582) (lf 981886983751221386)) (node (lf 93696104730989123407855654) (lf 9371864823832450269238) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415303) (lf 1022420480244023328) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007267) (lf 7969840194643703595022) (lf 2007267) (lf 2007267))) (node (node (lf 11476983971) (lf 17046683653) (lf 8560262131081817030716) (lf 11476983971)) (node (lf 68723570860061) (lf 15033368672) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701915) (lf 1044959920737026108) (lf 69825498701915) (lf 69825498701915)) (node (lf 8389369917) (lf 8117396136133673811988) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 1335435) (lf 8523849841) (lf 8560262109091584475156) (lf 1335435)) (node (lf 1368103) (lf 117656804851798) (lf 118753564754000) (lf 1368103)) (node (lf 4228309039) (lf 9371873843126332932172) (lf 4228309039) (lf 4228309039)) (node (lf 53332690018385) (lf 124809334456400) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 42333143965709) (lf 3211569) (lf 720660608143589402) (lf 42333143965709)) (node (lf 97318390292645) (lf 119854821228572) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996995) (lf 8855473106447699329120) (lf 5167996995) (lf 5167996995)) (node (lf 66527500755045) (lf 8117288045344570212364) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5838675991) (lf 3359079) (lf 7969822190140798730272) (lf 5838675991)) (node (lf 1080961229026328720) (lf 100067638165556) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901350691461164236816) (lf 1044959918052671508) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523751535) (lf 7231817309306648477710) (lf 8523751535) (lf 8523751535))) (node (node (lf 51131384569869) (lf 981880385204600878) (lf 8560136023695180660784) (lf 51131384569869)) (node (lf 9076653869361651826838) (lf 8265105217603160948794) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509721) (lf 1022425978070679588) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980549861) (lf 5682272796012252938260) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 122887) (lf 3383707) (lf 6936696430122569564182) (lf 122887)) (node (lf 1384489) (lf 139647037456504) (lf 1384489) (lf 1384489)) (node (lf 14161600707) (lf 1135019264605880396) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 6789041407241773760524) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 783705509597364358) (lf 3440955) (lf 7010591495007622332442) (lf 783705509597364358)) (node (lf 8707709976289488486540) (lf 1144052852273938460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 51132727140421) (lf 1022408384273760268) (lf 51132727140421) (lf 51132727140421)) (node (lf 1080992018976014504) (lf 7010591487311040937996) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2214797333) (lf 3187075) (lf 7969876233336327274528) (lf 2214797333)) (node (lf 12550824083) (lf 9371864822732938641460) (lf 12550824083) (lf 12550824083)) (node (lf 14832787605) (lf 124804636852246) (lf 14832787605) (lf 14832787605)) (node (lf 17114718415) (lf 6936714440123032567822) (lf 17114718415) (lf 17114718415))) (node (node (lf 4228079639) (lf 12482723847) (lf 846777890384609336) (lf 4228079639)) (node (lf 101717040758936) (lf 131955086458956) (lf 101717040758936) (lf 101717040758936)) (node (lf 1126020867820175514) (lf 1022418282294476848) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 7986667575) (lf 693635711844433940) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 335897) (lf 3162391) (lf 792716004097916950) (lf 335897)) (node (lf 12416524453) (lf 1135009369000722460) (lf 12416524453) (lf 12416524453)) (node (lf 47834058006599) (lf 9371954909019137376334) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280644) (lf 8117234002149041668108) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 9731956877) (lf 3539277) (lf 891797394923503642) (lf 9731956877)) (node (lf 97318524477583) (lf 139649520484396) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062962225558880396) (lf 1022399588314824718) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958115) (lf 76972122832908) (lf 1958115) (lf 1958115))) (node (node (lf 7969822190145161576596) (lf 113258757996549) (lf 8117396144929766834212) (lf 7969822190145161576596)) (node (lf 103915996881045) (lf 113261912113206) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854576788) (lf 137999044706330) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 132507124957360) (lf 8560081961807954444302) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10625756950164750401552) (lf 15301640199) (lf 101161378644024) (lf 10625756950164750401552)) (node (lf 105015911211163) (lf 14362280022) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890977997) (lf 990893079735795768) (lf 123709890977997) (lf 123709890977997)) (node (lf 1024123) (lf 6936723450620822208532) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1646761) (lf 3195173) (lf 8117423158830949711894) (lf 1646761)) (node (lf 12550791339) (lf 1026932871938015260) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 1035945570093285462) (lf 5973286983) (lf 5973286983)) (node (lf 108203214782563847118798918) (lf 6493947545257412608012) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013756563) (lf 3227993) (lf 738678306127511584) (lf 12013756563)) (node (lf 1450033) (lf 102266258800686) (lf 1450033) (lf 1450033)) (node (lf 130855776895174) (lf 137998239514638) (lf 130855776895174) (lf 130855776895174)) (node (lf 7315693613) (lf 5903633721598635327502) (lf 7315693613) (lf 7315693613))) (node (node (lf 51129505521691) (lf 8926461980) (lf 846767995719483430) (lf 51129505521691)) (node (lf 105015777091763) (lf 9371954895824997842998) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804116066455) (lf 1022424878290599968) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023651) (lf 855761999895183374) (lf 2023651) (lf 2023651))) (node (node (lf 55528357404707) (lf 1008918473160097799) (lf 972881979022901310) (lf 55528357404707)) (node (lf 68723570745373) (lf 131956697071716) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523620447) (lf 138001460740158) (lf 8523620447) (lf 8523620447)) (node (lf 1139548161054703836) (lf 846758099175309332) (lf 1139548161054703836) (lf 1139548161054703836)))))))
set_option maxRecDepth 524288 in
private def p35721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18946c748459272211403153978a3a4dce9b98062a72b0b7411b485f927e217a9bfc15926fd4e4e2b38a0e90ab250442a5387a70e077a9c8d38310854e3e43c81dea71b054409552bd916a2282426d2bd10994e2e2398508915b24f445653898f3a24de49e89370ee523fe49c88fea70f23fc49c8878a6df4e1c9b78c72a70f180c3068c56a70b239c9c1c94110994e060ad937f81d202029bec595108f018c4238900a6f7018c28f9373a6e621129bcc489028e18e42ca93778a3e4dd647f9373927223a29b8c3170101220649c888082eb0574040417382ea00740b9536f8c0e31429b6c30f26d71cdc17c536987964d8c2d953678a5a10fc237455f87420e6407c814f0259155e2ab87790abd4d9621f843b0aa94c163f4874126094d8e46288c912214d863f487c10e7220521bec7bf06f94b763f592dca5b71f9c96d48f3927a23ca915c5272455239648b88e4a4e31f940b385cf24e14d7e46488c4a6bb22bc492c93312494d6e9318942a6b314842f985aaa6af1f940b485f90b5d4d5603f8322a6a74bb437852e18ca24b829a8c23305ed4d3e07180c0a69b1b9c3c585c086fb048c1be534b88c619fa9a4c7091001497e2ea87050142497a9a3c26307814d1624b8080a46f12a429385e30b8148ce3f6923307ce48dc19e833f25f14d0e4238062a4671fb43778283050a48ca9a0c879116b24e445a533f84c21af2481c9031173245445c456d8a4215b2993c597264d4cf63f6842910314cee34686ba907f20fc44653398e161d5a99bc7370eb94cd649686d2a6671ccc40953318e1a12bc987532f8bc2200c3bc85baa5eb1fb43c7833d067e4bd42e149458a6600a241cc83912894cb638684e0a65709fc378532988b2136a993c5250b094c963bd878f0ab14c8e3f6827f08521d041f087831035241e4a88906a6431fb4142816d07cd4c7e03c807d03c54c7623681e6a6371cd43ab53198e66206298bc0b91f354c5607c8132a6271e842ac53118a5214ac014431f84ca0c6218dc31f00ee0c6a2c4c70d081d160e2c487810b054c3e39a86f0a61b12c425680288d071944341530b8caa1cec23687c70d314c2625292e8a60f1f0c409530588522052981c42b10294c0612d82550ce54bfe32a8659046d24a641f89290da524ae36982d11256251c44b52fd8ff2243e369894312a224a241dc83b121d4bee4a38908a5f312d497a52f7812e05ac97ac4b300514bce25584a7005149869308908a5e300940b84441812e11040808028a5df1a7434052ed8cae196401448dd9266237292ac5ed24a94bae37c850f093a028426452e98e324a62973c6550db61e9433952e58ca61e7c3878672913b194c3899298907b20f444e48998d022264971c93d12450ef61de86d2a5c3118c34152df84e60cb41e752d98dbe1b5496c52dd8f4217943ff52db8bd61e843ff52d98f3e19ca96bc90712a2236296ac15d07814b4e3a8874b23714b4648389511285226e499889aa59f031c062801d00ea04b2966c2350e7a08e2965c04b046a1cf493c52c9806a4ae408d52c78762018c45b88479262211a962c33b0f2203f41cd52c3887611c21b5c03904aa07c410c436186c21dec1b552c181d207aa95fc04b04ae0b7411a40ab806a0ab405552bd928221da95dc52d0b794ae607b80f50f214ade19883e0a56b04ac3e5812ca5671cdc05980ab0e16023414086f0a5630cbc1cd52af806e0cbc19d811a83cf1f240f352ad8f061e3c2c052ab8c6e1d4428e52a9806e0554040528b8d1a124c94552a78caa1a3c37852a583e2085a951c7a906c94a86026843d094a11ba94fc6530cae116a94ecd8108fa360a94dc48f09b54a663f682790de14a5e39d84a50de143d6121824921e94a2e025928aa52b03cc08d5293885a1d042185291849e0eb2947c0f302aa046a946c4a90de14a2e11c802708e54a260ac81e0a50f01342498080a2971d343a8914aa50b04042938170a50719543f487c10f214a0693d80ad0e320aea93fc3d502dd49f607281e0a4f700d4055487f928221fa93cc25524f107a60ac81e8a4f3012c0f88238a4ef0b7493ac04b04ae08ea469c93f11a51d963ef86c50b5e0f244838767107e250c3fc46c58fbe22ec461883f1076250c48785ad0b5e1d9436287f8a4e7106405c81d2a4bb1f94250816724ba20fc45d890724e30f343b885b0a4bb21a446c925d034549be3f3870f0f3e2002936c7e10f72108440746c38d861fe44a1883f117624d41e386cf0ee51b0e36186c70ee60f1c935c937127a22fa934c5270bba49363f5924ca4cf1f8420e9253248a203a932c29b0da2132a920c52d0fd649042e184b308e1498e4a888baa4c320e44a9525f8a1a12742645231a462170a14dc7050535497631e84c8a4b70cc41b446718ca619c292cc7cb0f21495e0fe82ff052d495638a8804a4a71f8420e816307e609bc1e5525182d20f3a927c7eb0a5a493625785baa4971fac92052498426491e32984590cf149164a988bd928e22f214dc0a10535490e19483c6a48312bc91fc52d0b8548f63698953077b251c49543bb877a01ec1dd523b865a0f3291cc337067a08e291bc5c10f1e0f9a91ac0a1034548ce2e092318a6614d401441e78caa1cf4119869883cb079403a81e6a45f10f423b522d8f8a206a915c5e50b751ade03a807b06451ad635a807f0d6d) (ReplayFast.packedGroup 6 0x1604298812aa6b314b42dd534b84e60f3a99ac2650d794cbe39f881291c32384479856aa607038c06252ef84d62412280c6e30a0120ce21d847282430ef4490411f823e04844198836a4bb173c92e52df808a4fda967c7e526d11b0e3ef86c2a593011c9fa52b38ca64f7a955c019271549c625092708abf4f242af528182a64b2293fc035256548c63f59230a4a300d494042d58ca20b52921c0db26f149063dd934aa4771fac9974fd389124aaa4a8c04d248125063f29250927f1fa47e9493d8fd24c0a49dc19127ad24e63f693a6925b063c49649358fca490a499c04b272924c6131937e925f1f8c9ac491f80924b3a48bc41325bd2456044927e87971f941e5465f8c9e197a085c02f021519fe328867e841300c4104420b8062082a103c031040d1136019844c889700cc225444f8066113a053c02d014d028e01680a2814b00b4052412580820492087c02f021d089e02182268453010c114422580860892088c02f022111460198450821b00bc08649138fca48ea232c04508c9119e02284668d031944340477392a21dca475c951123d233649888cc910724c444148d5926223aa464c93111a9004649c8010911324e444448639272218a42bc93910ad21d6464887490db232443648f7922e23da439c91710e521ae48b886a920b24cc99a48ef927a24ea453c93d114d231e463891291a3231c46848d7918e2412465c8c711dd228e46388d6911724544514887922a222a442c915110920d64a08834909725044654833927e20ca424c93f110d1dce49a87728da724bc36940639096018a421c84900c521064218062906f21040314011906e004241ac8350021231646288c912b2203a4a3c71d0ca24bba484c60b083a05a41e487710fc20f2c368876b0d96203c4a98947121216ca1e3c7e5078d0f3e3f283ce87931f941e443cd8fca0f323fcc7df0ff1203e3f0880e8b5f1f8c2d745b38fc616ca2d5c7e30b5516b63f185ac8b631f8c2d846618c9e19829f3c04d27cd4f9602393e4a7bb1c349ee538d80924e3240ac7e910294d3e023934ea74719549d153fd8e164eca9b3c04d26cd4db613a936ca6331fa498c53498fce4d22999c7e926654cf63a0933ca60f1fa498352b580924ad2965c25525954b3602592cc8157039c05553018ca64c02961c04d25854c560249314a4ab1f9c92a523f8fd648fa95dc7eb25754ade3f692b6a54b0954952528f806e4a3a945c25b25154a5601b9294846b012c11a4237809608da11cc04b047108f6025823c88e701342394477809a11da238c04d08e111be026846e88eb013423a522f809a48ba40bc7e9102d20663f4881890271fa4409481b8fd2206a916c7e9245908ee025823a842f00e410b5239809648e22dfc7eb0b7d16f63f585bc87d31fb41f445c38fd6170a2ddc7eb0b7517063f585c0a4571fac91548038fce200a058c035016102b601a80ac83f719640fd44438cae110a08dc0370235030e02380c2818f011c06346998caa1a62096c049025904be024812e826701240994131809204c2062c047018902fe02380be8183011c06040af806a02ba059c035016504ae024812a8ce7194c33946778ca619da34bc6550d2d1a5632a86948d27195434946918caa1a4210ac0390429087601c821c843300e410c421b8072086a22dc03b08b50f863f683e087c71fb41f143e58fda0f921f3c7ed07cd19d632986748cf3194c33c48078fce201a402c7e7100920063f388008fff1f9c3ff52378fd648da48dc70d12354d363f5934ca5ff012c97f529f80764a7a419c83300214fde06e93f6a7f7037496353f991d2147a9fbc47d272d4fd605f809127e7024c37853f1981e2c441808adca7df11cc32b843f0f214fb6374828505061e449f5c52f0a6200a28f7d1ef225218dc89551ef8c7a18ec8f753e98dd21b9c04c92eca7cf10f423853e58126030214bc6ff040a0a5a9f1c5ff0c1632329f0c04d0b054f7e32c86e904320af29eec31727654e2e01084b127154f6e292855aa26f3b4c804818d226d4f660ad81eaa7af05e40c68e8aa7ab1cd49e9c4a50a094f46604846317c14f3e9e78191032a39829e7d021031a3b9a9e6d0ff1fb60d2489153cb9d2e3f440cd9136a793012402583a09e673ccc82181bd21394f1e7938efb030239229e2d0a3209206f479c53c38032006c0b853c197f2076c53a53bf8ca21ca43de82230d0122ee0a092c6907f20fc45d53bd9d323eea448c93311214eee0c08d44a77342547e581811d214ede39a8506a48709cc92153b58e621d5a9d9c7350eb9403639887589fa7109c40a48e39266238a76bd00d1dae063489d4e99925a3a540c09098925b05e40c68e828ae700dc01a803b1fa63a640c0909c897b15cc3c844bb8dfa1e7432787e504e60ca41e388bb118225444998919125a197c36984bd097633329d8c7e504e6104c1e353af8c7e4b0248ec34d123a24cc454491b806a00e418782750579223e48d893d111d4eb6372875ca4d7226c4604899a4d61dca16ac7290f7a088c44c82d4912b254444a53ab840a36629d4c2411b794e469c88062a74f0b6c17083e8a74b1cdc13f842505f945d60368071063120563998814a2af00e401d915722fa19748ba53a38e621a4a491c923127a23829d0c33707314e7e499891ca73b1fa43f682e108654e6e2108b54a733)) (q (ReplayFast.packedGroup 6 0x4ad49578790ab47008c00f80e1029a02fc116812aab4303840f0559f82a215e4096559d81da043a272c6d50dc6137a26ec4e50db61372acdc4d909a21bc2accc33d05060f9aacbc10b075a22e442d5595910a233aac9c0db11d214642739554ab23212411282c5017d1a26344857708e5563e069802d008203b442088552b15563636e86ef09c1562e0c6810ca70f03bc0bc810c80c3018402f805b270e1642ac4c4990d76561c33c556b892e1c2cab555878d7a561638386ba8a0f1e9c33c45018a02141aac1c0450082421a468c84311160c12428c8d110a1560635e957f80f61692abec0750b4953fe03d94fea81712a4a0553d38e7e4f4aabdc7750f021562abcc6d50dc61382abbc71929a155d60ad85a498ff1a7463f557380fe0c82ab8c7c5102d55be3e4873d04661a4a1cfc04b029603c4040822b02550e5e1cf8783072d55b629c85490f2155ae331845aaad303fc3c8556781da0432ab2c6670431558e085838b801a028a1c0c38b07021e42ab0c0890159557e04a8170aabb20744128bf8aab71f0c40d55599056305aaabcbcf179620945e95555810e037c06055538f1a1dfc1ce5551895e170aaa7c25d043155369869510aa97097c10b55498b9a174453e422983da082c114865b0cf61aea9a2c03b2689551e244863901b64e5aaa2c52d0b09550e3d493110ab5550606780cd221d54fe0aa835b078154f606d80d11e5554ee2448e24aa7305541b455379c2236dc33e8e2caa6b038c170939d259154ce1c28130aa630e140a783beaa5f1e0ca96c78f0b0920ce2478832aa5707b410355298556085aa93c3f3149d5496a9283ed07de2912a92cac907f22962a91c2e101c60c62a90c3fd1489547613c951d29e949663f6833724b1547e13c83e4aa3b1dec1f354fd866e53f2a8dc33f07cd546607280b2aa2f0534098551581c20312a89c73b04621a62a88c73b0de1543e0448170aa1b023c0b8550b81be02caa84c4230e5a203aa83c1bd1e6154163d184030662200436e83e6aa0709349a15501866e109ca7694eea9ff01d419054fd884a09fc1f454fb8942132aa7cc90710d153de32792eea9eb1c5c2028800a70b4e1405354f381f204b21bcc32706f153c60b9909aa9df1f14213881aa9db1b941f454eb8e2e2002a74c3370f21539e40e8c0ca9cb1ea43c846918e761f1c2368690a9c708143ce8660a9c30c9c49b54df8da20f3a49ac3f1126953763d18800927b1f143a0893ca9b71ebc49b54d9883209cc4a054d78d8e0f32a6ac275057d534e13a82f8a9a309d437854cf82d20f32a66c4a30e5e13e2a65c7bf03a218ec2b654c987ae1e42a63c82b181953160b28a70a9670cb420a94b2a98712849ab5499a9320742a60d30d0de120f605c849d05ae20f436954bf911623b2a5ed3ed07cd52ee3e38790a8bb1ceca2e54af8f361c0ca5754ad810e00a24aac725295a255493654498f365122484c3f70d8a2422a5cc72b24d952de3809420a96b052c09554b3922220ec9af895712821b2c93654b18f7a088c9df935da6ba0ddaa57c3fb0ff152b632887bd126d4bbe39792eea9570a141f252498f4a4922a54c0b90e5e0b4aa53c7731285529637782bea947048c3df856ca943128c05c872f09ed527e19683c8a93b1b141e4549b82a204c2a4cc87512212d3e07284de964f2c9c5a783ef17592c9e1fe83f7164d525e3888216a92b096411d549380ee01ec0f154918d3619ca562cac507fa0fe45784ac5969e0ffc562535382da05ac1ef9352a91f01e422d548d8ab2155ca45c7a508b552262928558a90f05641df430ba57a0c2aa42c1630791520e1988364a9030f540b9547fa11e06c47cc547d85661bc2a3dc14d025551e63c88325079151de10994758e2619e2a39c403100d51c63a186f0a8df0f54218546d84f20f82a35c3310f2151a61f3827f0869519e04880c6a8cb09e495b546385060a149885461811649ea9d3c4a9274d517e2e785aea8bb11b427f545ba4561b6c96e54598f821ce440952358b8e059491a41f583ea0852a2bc43b08dd17b62f69416a8ab1ce43e086990d22096c35f54538a4a1552a28c45b0aa9513e095801d018d212e425844ca89b0fac400544b80fa14b492584690b3a16042c180f9256951261fe87f8a88f028475054458e1e1e7c3ff5443a592140aa0dc70f2835510604780bea5fb127497e543f81f250f60a7812aa877099c35e543989461484490892725f6239447b85b309f206f42b854379086221c112543585f20bec13e82388ad715aca19c8f3121550c64458842a85f055408d542d84fe0f82a15d4210b5d231620e88c5121150a619483c8a84f023c06352b9a572046aa12c84311160c228f3c7d90faa479a913d22723c5508e2f4864aa8434b443fc541f824a217c41b541d8f4a19c2a0dc79f0ce1506622c85250b2e1e942aa5329894a1c442f49328a82f1c543ff5415811e4d3aa09c08f0181504607c816ea81f129427f540d8b8e1284497540b8bc6502629385baa80f1d0498354058e82206291ac1db2469500e38887a508b219c2a00c7150bce1ffa9ffc70f25b54fde471890ca7eb1c5440053df8e7e4c1a9ebc7150bde1ffa913c7d7244d16ae29085cd094216aa9d3c5df0b754e563718812a5fb1f7c13983f725f94e2e25185aaa6ff03e409553799086222c18553698b06) (q (ReplayFast.packedGroup 6 0x34441a28d08ad0f0d1c1a48d98aa730eeca9c83be9b2709341238d92ad0b00cc0188d9cad07122c2438e04aac7558c0c7817d1a09558e68881791aa52aae06980db19992a9e5538aaa95032154ab14a7f95021a7c53f5681805e00cc689567f81c60b841905673ace633140c68d10ace7063cb39567d80320194056567b94da35b2b3cc35d2c4559de71286391c5959d604380c2ace7064c65a48d18e9e23426d5cdab1b9e090c6de4dab84a2091c6d556719a3218e468b4c6189d619f4630566f9afe05e46ac566d9b0605e46ae566b80ee01d41e0566980fa01fc1e056678e9e3722b24c1911a795856717817f1ad129b63298a6ca56704e409f8d3b14ae346264fc14d03c12ade36f86e709fe1e2c2dd8d3f1a6e13ac2b18c451a4216a469e4ab18d3a301a536cab715621aa45364aaf8d461aa45574b7b9202165255cd29500ce587252bc14b01e2046a195c32b09771c5c96d432b880e194c32a87172c2a592425d832b193e2ae46ba8d9114ae1aec24c87d91b0d295e25d8c9f0e2e101cb24832b157236446ba84050efe1e34034807100ee01ec12d82651ae24accb33961d0236351400e80f1015a34941ce923706e62dec5ac816714ad599e25d8717080e59241958c9f15723644b2986fd1665586623e88409573194c32a8659157258640f5807d00f6054c10c86bb2c7a2cca64fd6492c2a194c32a8bf30d3e2fc2195c4bb2c92585420386df0ca6195438b832b2cd23644b338c9b0d521d5c64f566789761c5c203832b2c2a59a46c896492ccd59a6329865504ce1aec03e83c0accf1b7c3298c9d0faa590c96a8d86ac47194c32c9622954f194c32a8aa70d3e2a92b22cde10fb6389ab18cc9d19361aa464f4c9d8d3e1a8c64e44bb89765924b0a84070dbe194c32a871714d6275c4ed8bf117e61a7cb0f963119b60ab43ac962d17e958c60c6817b1a3e35b42a3928f2cb112eeb248405080e0fac3bf86df0dce194c32a87170d361ad4b1886bb092e1d74156830f09be12ec40d841117e22ccc5f98b8b177a591458544bb8ca619545f88b3317e62e2c5fd8bbd16161c9420d84baac631c5c13286550ca658c435a5665803a02b2b31cd4f1a920d2468256618cba35fab2fc0d926f1596e02280411a6d5966b2d87d50fae3772b24d615080e1b7c32986550e2e59241958ab92c324f640f5807d00f61aec3ab96592cb737943ec8e2cacb31954b2c882f18095966329869f0d462ffab24d6150ca6195438b96472cbe1ad4b248d91105e596ab24c6550ca61ad4b2c9648acbf1b7c32986550eae1d7418a965d89321aeab2cd6590ca61954b2dcc050d3e2ffa558c6530caa2ad434f8ab0acb3194c32a86a30d522ff2b2bd6570c7218cc71356579c3e18bc70d56558da216c2b29c6530cb259461308218ac9f592c6bf564792d2591ab26c3170eb94a7e9eb929eac9718f470256498c7a3892b23cd830c6e361a468c2c911a125a631d863d1c35259e4b3896901015856b0a8a72ac8b1ca425d5615ac2a2fdab21c31504ce1d62b0ad615182a07940ed85ff1b19590638b87feac7f0dcc692561d806e5872b1ecda91a3e0d246f24ab980da01bc0f54ab78ca61954559cab315721a7455b563b8ca6195403580690d7158e67198d9102fe0644b0f8d6d1a3e019c94a5637ac6a33440c68d1aac6b06440ca8cb4a5671ba415e92b300ee01ec13081eb1b2158ce553869d15510cae195815900da07aab0fce3302fe587ab18c6df0eb958be11c82f4a86350c4181562d9c4a1d446e7562b86d60bd2b14c2370739589e3098c46ac4b0c3c3ae562384be086237ecd751ade0d24683449f9c2a38a42b38d3e865758640f44107820e0cac1a744478dfa111c24f84caac4313b496f561f9ada38cc0c881951a3e336cb0ec0f32c370224976561980ee03a407292b2ac2f1ddc3ff56158efe1b7c409561392224d7c1e45611894616bab07c79f100d4cee249933aac1b211c2c8560b8daa1b7417c56098e2619c2b03c1510af204ba99dc25b267523364668900ac0b12bc28256038afa15fc3c8560184b208e2affc1f104294f5e3d093d6abfb039c93d55fb866e1f241cd55f9867a0a0c1f055f78cf2098433855f582ae4a52af9cecf22c20a3c8ce55f181ce137aaf7c70b2bdb039427055eb9e76412c0e49138abd30384a2055e78952177c2df52f58f1e4bd2af2c6ef05060a1491855e384be0872af0c6550f8e52daaefc55b09aa1562a72c70929bb100ca6e54b78a4a53923b0c5ab0b9a52da3afc7610daa1d7a920c651248157760a6812cabb71f14a7455d9aaea01e49ec55d78f86205aaeac46d0d22572c2c58699271a096c0118234aba7053c09855d191d6250aae7c07502554bd62e184b525e957362968580ab9711b43e38580a71f21149c755c98e260afaae3c5ef1009571604483e4a52f195494b54e98fda53a2923c7a5248d570e11b8398ab8312bc27f55bf84ba0c62427c84f014556f606a830301464e0c44f55bb866e0f829dac6b1276956e63999306ab6f24a444655b5864e1dcaad9c7e90f8a56c61978790ab5f09bc1e355ad8f921e42ad5c1f10469492638c9248ab5312a4259845a83a321cc0e855a7895e5022a88c349040d4a86239846f25425442ad2c0fd01f61e42abbc08701be49ec0569555017e12943a19576a55f052c08d87a90256) (ReplayFast.packedGroup 6 0x3542369c4a10da624149af890d24e15e1644889050e8e0a62bc1c83b0b5d5e0604480b0aeff1c343ae577d84460ddc168977b913622ba0f3c23303ce0e841cc80252ef3053c096577784fe4adabbac0f102595dce254870b26a55dc613e822d03f55dbe17f875e8cc31bec3cc8660a5f31e3c19a92f90b855db62579352aed712d401457698a6612cc2dd5767aa720d8abb2c20d03f55d8ebaf81fd0cc21a6cb9657618e6a1412bafc70d04f20aeabaed74f2b315d6ea7786e52e854d76111935d2eb31a7c9df575784f256eabaac2750e1a1bc20f3c1e72ade5d4e249846e83a71cb430980b903a6203aba8c52d274d5d3e00f802302e150ae25085cd285548ee40286db247556de180826b2b6e0a62ba6c01f04ee5a72ae2c0b101165712ba5c32907de5212ad7c32907da56baba4c79d118222fc9cf88a70cc21f5c1a64229848208a241ec72f1079047e020811ead6f04fcb5b49038292240aaa6c6552a9952f63f694bca6a71fb49a9444b890a112a001c0450005565e0a09596aa8f051caa354398c1250e24aac7e112a94fb63f693eca7df01349f75731891a5cc2ad6d2ff2b59563e09c958ea55f03c4957558984ce5622ac0c4992b010e7e01b839e918b182c4625227a3ce489aba3c32d2e8d5cae246972a853b050414e468784b61a1ab48c2412d214ace0a392b2ad2f00d4b4b56438e1a590aac5c13f2b1554461259510ab0f1264ac3552787da549aaa4c5c92a9154861fd9520a967182ca594fd381ba3f4a2a9c2610aa55cd62499734aacb0984ab2570589565c12aa1c1172a855ad624b96b4addb096cb76552b848254aaaa7c17b2a9d490639392408d13126434453b58e0e4ed2a8ec4052a39544e3e49512aa530974a94554181a25502a9ec0dd2a7954ce0a79532a973184ca5c493384ae24ca48bc7e5122d24fe3e2893eae77037cb9d56ad810e5ab2ad5c2552b5559d606f9674a8ef1e9ca3b55c78e2a571aa2bc48f28ad4b2e0f892caa587123c96152a580724a92ba3c26f082e0f1aba2c1b1036a3db2ba1c4272b755c7e19a971eae8306347f754d5861e5352a50c60929415cfe3e29332ae7b1f2434c417584c605d2b77c25d0429565613286be88a31e9433b4209890e1974056927b09720a2422895950411154e24b96ee8a8315042a98790ae77021caaa8743017d5ce6a0996a18e865102104c2470cba07b410453f38e6a0c82428c0e301865a849f9444d90a21132b9bc28105de4fcab9ac68d08e15cce36d8504ae63094cb97c14910895cb6386875aae5705243ed8594ae53039cb84572781c651021c5c10d05120e2a426c84d03bd5156a2a86b4ae4b0ba437857238daa1b9415d5721812e0254378571f866600a22cdc59b0b095c760138216ae371cd4252870b0de123360b58028898f1c0425085cd098d112e466844aa8d71fb4a3553d58e1612949ea971985b65c5e07192c8a94f512419394a698a75c5c629860918e95c5e307860518b15c563f4874110261dfc378571382a60782abec70925b50bee03c957c85e70bec37282f285a71c8c169560f8e1e583a403c6dd100d21ce19b942c83a721cc0e9571181c2504a439c87312ad5c3e3bd839aae1b0fbc1e4570b81ca5c26044927aae0f1c2c132934509b55c16054827b01315c0e7cc921f09da4862ab3c1372acd5c060a7838502555bfe9a189010b255bf606d938eadf71dd42ad56bb88de5aec2395569820255a2b7cc6b5248f1c4492356f780f601dc0f056f583da0892b79c7d50b295b760c0808501ae4e44b6e56c582ba5b12161c4992de10ae615c86dd0585550e00e801b002a008caa156f182b65aaaad6c023046a08dc19d95ac8d0f1a1c11b87370d795bbe33486ba919b23342c856ed8d1a08e2b75c15d077d5ba62498472adcf0854b048218adcb1d2c28f56e389aa02b2b70c0e50159199e3d48666adbf039493d56dd81ae130405256db8f865aa2b6cc7070eb15b5ead2812cadab0e341c98790ada7124423756d190aa5b3e43b81dead9b021c06f80ac86ff0e1c1bf8790ad97098494356c98a4e16f2b63c73f10315b1613383c0ad87022492856c1802a006c0404a81a7062a02b5fc07500f214942d256bd84ce1aeab5dc73b0d254e1e09f9386a51f0d6c94756b98116023437856b7805e077c43b887910aa2114003810c9207165448183b2ad6b19a422d55ff84aa57fab46c02f2d195936386964cad6717acb58c7a110055abe0a894f2ad5b037c93d56ab806a03940405385890603442608083270a146ab54c73f10355a2628084a509fe55e43a1968885cb13ec27e86f085b70b6c17286f0853b03bc1a4810a852b0a54363829cad4f124c34693e68ccf199c1b55503806204f4020848d2a055a9607c938cad4708dc464c01f017d000e464934300061192b50c09105b6030a496c92d1c9a05f472b569f8f461e7c10c432b8e2e1ddc1958800ad3b0aec16080e701595a6e2b38d42ac67023c9764aa5ac662a92b4ccd610c723572b4bd67d2c355a56024804b2aa55a1eb438d971ba60d2c6875693819a33e2b41c74f1b052d0633e8b4097fb1a8c5fe53a9ad0638342418e249b27364c9d48da8ad230d2ca95568f828e04fc68c568da6862164086568b81be5a2604380beaa9f034c640c085014531fe32986592a9d31f63298655190231fc63e5687ad0e)))) (q (q (ReplayFast.packedGroup 6 0x59c250880b0eda16c2405c16704de1f9425087050da6202c2d757b78b9e5edac5bc46d0b1518363068bd4b16b1cd499c58b38e56181c40758b18e56183440758af8db61b8c3ac58adad9a0bdac55c925277d572613c95c8825f052c09758a98172184c7c254cd817253321bcc3a706f161c6c389306af1b09e418c483f84e60fcc0508301078e20fcbc658a78f02204ac52d55d17f54d6e139935aa9a31d0ca6854bb8caa52eac49d8930ffd600e19683cea8670cb43f181693132600ca194fe9895e3fa499758a381f604ca9adc3c726b61fe2b2ac7312ca920f620f8651107952ee29694bab1430fccba3564384be5c8cb2148bf844622fc4568376b13f008c0b7589d8eea4d22c2cd5a5026535466a888f4acab1c1cc2c483d844620f2a19d655079d15b6091860502ca15b4a1985acb037096c11d49418446606a44cc6d10d9a22644a0589b8dc62062c4cc415065a05a4bfd589788064adc36e94dc911f4d8435a42978dea0c04a71888f052d625604496e0a803208c5fd45e78952179ca0098938ef216eaba4d72102dd0fb619483ed2b5e0814ba458918f46200ac47d2a5072d623605a82fcb117498c48c580182d21f94a6c97fb117e60042d9555baab61b8c9ac588983723dc2c12c4a3304920563e28814b10f14449bc58858dca0afac41c7070ce1620638682bcb0ff08b41cc445588aa110abb5d7692ed616eac3ec70d057d1a0e3928682b0f721ccafc823699371aa464d587981c20302c3bc2570639603e19c980eaf330c3cbcc58758f461c5c2038800921f1274397890eb0df61bc7615873abae4c1c1ea98718dc648fac37c0b12f0202342e0586daf5e1d72c35c7c30f2160563f587c326b24aec37384b5302961a638487feb0cf1944393890eb0cb0d543c85863a6b21b8c9835775807200dc1b4510b82965dd282dd10b20b606c47aa492b8ca21ca4111892a98db184463656278c22589ac30d8610c26182c62a5861991e182462f532b8e6e4caabaac7372ea914be2c285830a5e11c2494c651094624a29ead3d527f9617e0b6816b25d955ce03c9572b0bb104440a585b84ca1d5ac1bd83707d16166358875aafe71c2cbf95857894a137aa48c1fd0f3e5242c2ac73f29dd611e2019846b0a7066473e5851866e109c202946cae8709e4ba1584f885250b2adac7b32b69534638b832b29a161363cf984b8e1e19e2c24c03b007219e2c23c4292eed61163e18580b087072c81451279d2a44a42609126b0831e9cc2054db8ca2536ac20c7070eb6495e92b8672b07f1cdc21a53ed8f964fb2c1ec04d27d6580c081583bad7202c2c1cc6e70f2160de13c840ea5f30ccc97c5835ae3e1e42c19c16902c62a8ac18c74f24095dc600f83392ee208b40f986e3095e5e52c17c3e907ca0cc4207582d83023a7ac15c7430a0960a607c8170b04f06f47cd52fd8e021cbc97e58258e5e2412c11c04b009a1a62c10c6ef0579607e03f8236b03b07c411b581b8e3a1a8c3d78680ab9b1f0cae6581980ea5992c0bc4af0b7d6056ab4816eb0271bfc32f58118a5a1e42494c7271251603e19d8028b01b1f24119839cb0170e0c17c58098e8613fa8e8c4c123a1601e48385b0b00b05e48635803917e16c4c00c6cd126d5ffe35b93caaf3309d4bcc979725960aeabb2c3332ec95ff639c87c10d255fee3f2890b122224dc9af86cf079d564e4229592a873118ca1c9240aff3455479e81cb20995d9613b9764a59f05a425192ceafef0084012816eafeb125432157f3894a1382bf8c02502ed4a36385928ca9c31ecca7057ef8372446abf6c7c727455faeb359288afd302843828298afcf01ec03a8318afcb127426557e3a0063b340c6912cafc3445484a81c120755f7e13183189e6f411c0e58f36afbb3cbc81f81cb225d5f6e07c9700afb306640cd912ca5bf13ac96f57d79e7241240e59150afab5f4483d97d383723c12be8c1b503623deabe7d745224640f40e58f2cae8b5d1483681b91e055f3684b9123038240f2be5d7c703325f267d08fdb03963bbabe3cea11c76072c73357c58306425abe1c279066210041f3546588025192be0c1b91e015efe03b8075077d579613f83e4a5eb579497a83e6995f32bc652869f19515ef63548caa9fd31e042e144d79fd242dc0c08eb6899f133c26b86f0af77431c890817b1d855ee6a7f91d49cc7063c0c98e62af6f12842d857b5ad7202b2bd9c18f03263952bd8d69d01120b02bd7c0e701655e9636a86e309b54f2e13183be900f201c1f35113a2265e940c893ca90e7109443957abaf564422978c02125e151a6a3483e2af5b42540c38e90af573ac40bd90b2af5301e4bd3c07d03c14f2ebd28185212944de89b93cb0322065472c57a59f6e05fc7e55113a2263fa40bc90b6af473fdc86381811d85510e37286e90dde510abd0c15102595e7e35b91d581d20782835d1e320d615a48ea579d811a49eabcdc09701121382bccc2bf2d9a0bcabcbc2bf2d9a534aadbc0a12b6d25163f683e90f2255a40b68944af2b0bd49a782fca6034c0411c52ada55a4e342c55793867a5d3c1f45791abee1af433852d9abfe1a1c96c578faf0e01fc24b82150ce55e3637c8298af170efc1b3432381c60c8abc4d5e525ea0fa2bc3c6792bee08526a8c9250d0514ce19b94fd0a5a05b4299855f045a00a2661ccc32f02) (ReplayFast.packedGroup 6 0x107c8e642cd893a07f41449195057a092404d84cb0992120cc4342038fda0db41018bef0bbe12a46f0932d2eaa55dc21a82ad16263dac8e682cb2329080e30a83fd064e1f7c4fd89f70bd2377c8ee82cd069e0d3408481fd248e300c37d8203294e14845f1859723c21224b0680d701ba3b0c1569194859b17a43ef88a5114e1dcc4a4852128922f8c37d941918050b0659e83fd064e63341b683bb0f2609a45cb88bf085e1b1c8e18adf058217a45e242c184f21c341fe91c31ba2374c3ef87ed13fa27e425c87010ff2252c4a488a7069a07f42ee975f2d3a0b04ba68bef061e0c5400e80872d724b3458994c11ec245cc166982517a522fe4158bfa8d8f1c0c1fe8327085e52bc8e1894b12922374453834d03fa08142f485dd18062f145f787a50e0e19e4050844529f510be4fe89f906da17142e885d917de2f14919975117c64c54091906284d30db41e1841714ee1b1c60b879311b22fec4148c11117e0eecc668b3d081609a456f88df0ba217645f7940b178909a653b83f7085e1cdc6e9870d2b1a09a2217c3c306da10bc5898413237509a653b83f7065a470c2f485dd178a2fbc38081670ff242f44a48943114e498c1a6891303fa09a4bd848df84de1c0c1fb9610917f105c3638c1711b22fec53b83f70f2622fc56f870304de237c5e285d92c231fe44a198d92c21237e38183f70bd263d49af894f0ff21744a058bee917f105c3638c171052304453b83f70f26330c5898413276222fc9af8c0b129e1954398958d0ff21bec38088deab1b1c342e285d10bb22fbc5e2928d0eba0a8cac658d982c2059c5f797858bba5b2246fcc0324922f1246cc4172ab21b1e20b8a77065a1fbcbc28bfb126e4f5cc6d8709178a4b745f781670d8e026c0508adf30ea633459e879711b2242c48888a726be0d349d8891303fa2c4c134830f0579236620b93d7178a29dcbc28bfb126e1c2496e8bef094217549ab46c78942059c2ea86c711b2237c483886d0b5e18a40d146c78942059c2ea98d90b5e2444436935f0346244c31e86c731c963660b385d50c5218940d198e510d21b1cb08d263122517d62e585f52c215e1620b8a770fca17acabe8c1131b24f5c96d9445178a1bcc38b8c0315be193c13798f501422304bc298f7894212745f7926917a553ee2e794fab1eb09bc1f9891302c2059cb648beea7234e44aa758ad8e6e09d418798ad057d63ce3008760a4af1c1cb2a86b124ad63c6385875cb1df155c294845ab1db03b4b4658eb89422412b21c3152c8524a63f18928a6571fb499557d9831a5f62bc9c2832f254a363f5928cb1631edcc5846838f6a1a0ac2bc70b30ad538e37f94e2a8771264a1d58e9808e1402a53c79b294d639e03b86beb1cb12842e384c8923b1bfca7182051239638e38b8804b1c304fcb4658ab90523042a48c8a711de0d34a4887dca79f4f3c8a88fdb03363a8245fc7b3276222fc46087d7315522fe19688bf2761624e2f098df0ffe624c3ba9394b1bf1b5436d98dd90261e042dd58db87de0fcc59e8c1730ea2b7ac6cc3eb07de624459e58d78daa4c1ac6ac82f17d1634e3078bccb1a31b8c2dd58cd874e2cf2c64c775102524de4178c10912f225c16b46cf9216244449b935f0d9e0f32a0bc70b0eae5c1c3ae47a38f46505ac63c8132526205ac61c733267161263879848a90b0cb420a948495f32cdc57c8301158562fe1d38af8a8671054a1953b1865a4ec2c5ecc030d523042c5bc7c7316d628638b98beaf3310ec22d507f917a4bec83f56098f4a5822b86c5272aa1530639a94c0ac4b1ea42aa855908ae6332a6fc1672e1953462ac855d0b42116a83fd4df0b6525663d19348922f1794b5844bb8fce534220bd8c9103a12ec5f6882517f2105c3d998c7122e4d7cc62895917c2630c2cb85252b963024392860b101d245ec64881d0976631c53a8823181e628448b8add1622330e38687372c4912eec688823103a6324607882517f212ec20b880907860db453a8431198612a42ef97512bde2f84a8b81e10246054c838907f033a3ea2661d8c9103a29d40b18823181e20945fc84bb06da330c38697991622245c9af895924d262f2c68c81d319220945fc85dd0c8d330e40e98c9178629d44128bf909761f9456e826f07e6628405087051182149c93485dd2d9216ec5e8816109361cac6618904b19f12542ae558784ce561ac66c1190101632e2cb8640b19312ec411882531925acc5fa58c98976534ac5fc7a11001534e3d09348a477178491d549f8e86534a639c61118e512ee25d955d103a208c25d8c0f103a12ec1f58417317e49a4a4f98bf103a12ec3d9926917da23044928735082e0f0c53a840d02ce1c34c6293b30eae2f84187869b0a4a165cae58b11277e3022c62d35f12b2230c41d85210c06203c36485b2b17f207425d83eb082e1eccc5f98c5293f527cc63cbed02ce29d2c62c81d26be2564c61cbd131662fb2c60c5850f8e4b0ac5fc3eb082e1774c5f949f02c25b22c5fc81d09764d7c4ac98bda9722f42c5dc73705ed62e629285970b0616143ba87c72586156a405c52510155d1e2f296c89017165cae544bb904620941f58417065a516c25d8be517ea4f5c3d08709177a1ffc25085c514d6059c1e488c31076182c2d744bb904612ec1f5957d15b22fa4ba393d711862efc538883b0b9e)) (q (ReplayFast.packedGroup 6 0xd3e071971727e603121a6c4950076011c0718174859b0ab4b9442c1880a638a0ffc153252907be19f83e8834702c405997812f5e546400e80750236444a08fc5770a01027653b809d182e09a45cb87ed13fa27e41b681a317de149c2f281ef0776633459e83270582101456f81ff2afa1c245fd82cd178a48dc25483d902da05ac976932b2e36047c5e942cd897202842ea986e83ff29dc2f281ff288a300a160c8052c1e1c240ff8c0283df179420198908347027460b8269172e068c601870f03de537459e412182424efa138c0b12f020a141f341ef813a305c9eb809d182e068c601870f03de09b696d8bfa844f007403a811a83df24dc04e8c170f4209a45cb81ef178a1e5c1d3832714ee0fe411381fd069a22ac4359234844f2f143828a7701420fe4144836d06820eec3cb83a7064e027460b81a318061c3c3d087b325ca19e434d86b1088a302ca7d88db25c652449df8b130c421cdcc368ec483471f8c53b809d182e09a45cb836d0c9e196c3ca81a30776633459e832703fe55f45fd85cb04062b7c1fc8205034e0d3434d869f1152229460588dd2b6a14845f197ed0d224a945e9915f24be17bc5e242038f4253d20ffc7950cb61e84c5e81a703df53d456f41a787f224720d1c09d182e1e841348b9708062004b598709126e2fea04ec09d14ed047e273836d162610d406380b9083e3d8a04ec09d3155027e13f9470813b1e4c3ef8269172e1fb44fd89f706da1d1404e8331117e027c5e287010bb2068c605865503de2b7c1ff80a10ff2252c4a4894d273e237444888ef10d6080c0d3826d1806193c3308447302607fc100844508921ea4af08be331ee13241608bd331e64bbc2888bef284a20dc2ee85272fd221242ae946b04e2089c16692af023e1a2c82a42cd9dd25ebc8db42c187fe49a45f786050ec109b605087070f4e1ac4136420381421a6c1018c030e0e1e9c136c6710ce611140fe926484071a6c05082030cba132c368976f2fd1080e050976f052907be3988655178a1c0419887ed13fa27e420094652f861c3413c929902c25ec4b9081fd0426083460192f717de57845f185212f6e24349cf86612ec61a6c95f8695263610f425b41a3813e02741348b9706da19ec0d18adf08025f0c38682792f6207f41099279180662b434f86611626246447597588347027c5e285d90e0222fc30a8269172e02743a2879313fa27e44fd89f70f660ffc05087f9129625244a6939f11ba224449288ef10d6080c5e9873503de2c4c1368c030d3e19841009813089249a45f784a10992069c0d19396834f1ecc1d587dd028e050c0d3426d84fe02843a287ed0ca61c1c3d3932b0936132c26484450906141c33881fd04221a6c14a829b29820374365827104da03ac28e867f11d210e400842038f26027c5e287010bb20ffc3fc894d10d6252c49288dd014222fc04e849d099611141608c030e0e080a160c69f24822f8c3d482c08407027c5e285d90f261c041ff87f912962374050849d0992144428584cb088a1f7c32892ef129a21ac4928891117e02743a287b30f52080c601869f24822f8c160c5970a4a156c2aa81050bba069414cc16517dd080e22287270cb6141c33881fd0d360a5433f868108c2090c22783091116233a083c5210c024e2a04fc09f0f2609a45cb809d020e22fa0f7c26b2eb24efc601869b3081041e56f83ff0e061c2c3ef87ef06da041c37286e30e361b7c39a87370e622f4c5898c0b04d6194411181ef04061d7c34d93bf124220e41de87f9094617145f787a926b2149c3e6946a8407026c13582ff2e520a64c17888d0822225416841efaaf207bc2ef87f917de24a44a1410795be0ffc381870b0fda27f499c875d0d36041c18982c10dce49fc0f787f912964e7c2f484dd088a116410142c18e161d74189933904ca4cac32a86530d7601f42f49416820f099434d8adf07fe1c0c38587df16260c6407381ef0ff2252c9cf8925020e4efc3778c0b2be21ac42228203b026300a0f7c5c50ba213842548bee820f1a6c3858925277e302c32a92970d621bc45e98c03093653da04fc70b013a09a45cb836d28ca027c3ae830f0869027e1b68269172e60fca32409d917e1fbc160840f319a0db41dd8269172e02742e285d10bb22fbc5e29751095249a491b8be3265a55541ea9315055a048c9b6905920ca3c0c1658b12813b09a45cb87ef0582103c59e83fd064e63341b683bb0f261ecc1018bc50e021fe44a58949129a2374453886b069e0d3408481fd059a2fbc2508107013a027c26481a381b605940d141078e1a0c9c3c987df04d22e5c29098f329c2536c5e9864f0c9a302c39a8c030d624b9c94c409d8f6663341348b970f260db41dd8b3d05821fbc2078203178a0ff438087f9129623744a488ef064e229c1a7834d02120b345f7842f115a18544fd89f717c6165c04e960d04820ddc1bd8165039a50aa04ec7b3319a09a45cb879306da0eec59e82c10fde103c1018bc507fa1c043fc894b11ba25244778327114e0d3c1a68109059a2fbc21781070e1a0a243a287df13f627dc3ee8ddb0d360934a53931b10824de42918bd323260c3c1568b131d82609404e81ef106910be3c9842f0fba122c24384c6885f121424484c6859b09e4386874513f627dc2ee926917a60b3418782ad16263b0c0c090c707aa) (q (ReplayFast.packedGroup 6 0x3c48ba97e70dd21e34329865707d20e7c6de93e92a464c0c03f82652fe6364466d8e3308b6587c70684c5150d36f637380e72f5e5ab4b838d911ada11a60d58d00873f03c436f86d70a8e153cb42839f01ce616c18c439f8caa196449991750e8a4fa4a919303047e09942738d911b7a38b402195471c4905b6a7e975901f205841369683274a0c4c0fe96950f1a1ddc207905506ce4bb41cf816d08d2305c3298c0317a62fbc56f8a770f32128c30485d10b5e4b449a954bdb0225d649b8c14d23a94c8617b843292333644ac68e0083fb09b436f86d703fa31fcb29875883fb07f401c96952ec609b43bf878d0ca619643bb97fb06ca6044bac825d029603c410b937125da0c3c97f83992ef610cca5e9321011e11a460b8c0302c2198448c890714ee2fbc5e985d125c3128c9705811afda09b2bfdc26d2cbe5fb636f86d70eb94eae37486d705762cf49d58adeaf6f384c3198e0ea6e3194c32c803904ba4dc410b578b8caa195c2bc8472aef75d643c6877718fe597c8858364aedf1dfc3c6830f062a0ab497f974d07314eae1fd93aaaed717a422d576384da1a6cbafc6df0dae1d5abacc77f0f1a195432c839b1266554ab30d6611add5d3637486d7057a0c3c219573d8692565ab99c0df0101599eb338e32ae2f194c32a86b4ad97096c97f426d98221b5ca73947104d95a0e3bf878d05c20b7c1cc5471905e51c2b2fc6530cb20aa4b19c25d042d584636f86e90866568417b560f9b225a0c6b956078c7e0792af0c78b0eee575624a8558a72335fc6648d5901a604fc9c855cd801a562a9fdc24f27f556d6b2c8c0cab1b06dc0d68d011ada557607c9632aab315e427f551389321ae2234c6df0dce01f409684690a05537e39d846d2e794876a6f8bfa9bbf1f2c6ef429784d60a5a8a6d14d0c7a18ec90e514da29a18dc8a354f78dba1b943ac54e7982e30444148c148fbb20743ee54e1a9be62945fb54dfa9be304c4108c14a9bf5574aac54dd81d25f7a584cb0906022b4a1f1d83707c5536e013823108e1535e36a9732a9ab20744f554cf8a4a1e8492c54bb82e605bc293801f2ed552be3ba877918ed486e9108f9b09da486aa55c7c30a5a31daa2fc735009a011c2528502a72b124427f43bd8e060ef2956cb91172a20a45c9523f80725b2a641c4912c0e15e4012846e82d705aca2d8c0e98ef0124026858a93d31e0c956416b82d6539c608416b972205ac25789e90bf648ac39f9307181a20ac64149e9a4d22fd20b5d4ab179a27a42fe860f18ee1f0c0b5923e98ef320cc498c7682d705b40b583dd084e1f0ca2f93950f42303a9cac04d0a5a1fac3c894bb0cae4bb4039847093d352ac5e6842716d610a43078bdd13d2279458687c3017229c4c3883d507ba05ac0b6942725da416460687a9166e0eec1fe83a71ec148fe9ca923ea957575ca5585fd0c1e52bc63b54b58dc610baa57d89b085d52aeb638bcc83a7108c0e954a9815a02cc38696b8a92303c4a5a5471904e305216bc37d2ef60b5aa2fc7c30a5a5734b52858aa8330ca4a6f5417843e62329fbc4a128bd0b4639482d0a7e71edcc62536da9ae51229a9c70307fe1fe29a5c60f0246421a9a0c4a3020e4fdc27c4ec7831a3b1a996c0bf288252aa98bc1ab1f090f3e3018521318a41fc1e7895325fb1b2c40752dd8e124b72977c7b70c22203a8f0c7bb23c14b9e3d487eb0dce12d4c1a52e38fd660e42e147b58f6a203a970c6090b5d4b363d087fe8d871db43b187690ede1b0a95fc6550ca61aea94bc5cd0ff149ae34c8693087a5d4a168c4132762088c93582d0a4ff098410b5273867a0a0c1f4526586c60964a9c525f8f520da41b2825f290d48ceba7821aa3c31c9c97051938bb21c04a24515f9fd21cfc1ea8818a2270224014469588021a5282cc7eb302141563d48039006e0d9a04ec09d16e13b0e3d48071007200dc037978a8d2b1ea419897750d29377e21388168023215c00880530215376e354869f1809374e30493169ba3092418188a11102211400482069aa320a45c846ff8fca1bfa652c82917b931665ea93df179122f634f9240914b05a4a6787710b5916ce29081690b65075e0eb85b28dff18240b484a3114a230448685138a2653620eec5fd083205a425188bd03ba23044868c588a271dc42d941dd83ba02e439784a3083209cc3f2864f1136238c45286ff29520b5ca5086f50486144cb2f48bd82d2128c939886f25f622f462cc5b30ee24d2a34ac6952f85075e488887503ad1bfe32786fe92931c34a6a4929854657f234ac69528c9248637784da9227163432048ef8bfa3162475d14f2a2a3e6246fc14d0b091bfe37f92ee91b711ac27f48d9828a077c9a083ac919f12bcbb048ab8e6e0c3cc7848a982e6558413c82be877b09ac1de48a7b16e11b4a2e951302524c32452c27330492256bfd85b2910f17e485248858f72203a435c6bb0ebd08a64438885045120d638697230eb915c66a885708fbb207c60647a78f7650e23cac5d925f91dce4168bf68d8f1cecaea469587be4d4cbd8820d25ed1a063aa86f08ce71c2c995467190463292291cbeb0d522f9a285c6a30d3a329a283cf112606422c3a8905e89971cfc27f44c7811e5042230c49108e5113e047816e889305948524447895e48aa217c5270bba16ea1bdc505095a5ba21bbc8e309f1) (ReplayFast.packedGroup 6 0x16c1208243048e36746e08e0d2cbe54a410f8cc8906f0db44308d35026e03b40928e0b0ac2195432b85650ad2381c2308e028d431a8467a80e305c251046ac81a9251235fa350c1b1090f35fc112c15923a9088602182471081087e0828de70332239c43b821f1afe05649a380e902b238143c686530caa1ddc1b496bd0d6a5c1c110923f09321d141878e031c0e18dc28e84e709da4c0c67a421f83b2593c0ef40019a260db4a4e8db10f1a19543bb83a300020d941118d9d06ce0d2452840cd81d203341b98c9f1a690336b1f80e9043e03340f08d9d07461e343bb8153029a344c1b3955306922c82066c0e9048a0e8c10f80430ca6196401c825d2a520d946648153005a03349638479090e0204aa989b8819b035c7024001819a2e04b1f8c7f000235fc0748153106d00065c08c7f2c7e1a8412280430ca619641d888b1116e2124112800103da4d0c6ce80d32a52332263fc135028a47546bf4b8380863674b4281ed286d2e06066836d06e6524469a48379c0a0e8c3c686530cb21ddc41b83412d96035c0688cc919ea54a4b1a83628d430e8c10f86530caa58fc2438d352aa60dcc63f8e0d17021a845c14c7f88f209b2066c3a306ca5d7c1b98d35019a121e23c848704da3832066c3a306ca5d7c1b78df918fe35fc0668d131b3a0d240a09681048a010c9a188b72c7e0eca066c0cd01a633d466482e1010e032405f57638d3e3832243c479090e12049b8d78b1c0531fe1d183652ebe0dcc9b88d3486cb1e343bb965f06ca31fabafcd13028209146ce81ed0692089442488b1075920de1228c7f1b3a07b41128849116220dc6bf975f2ec6344c0a083acaec731fc6ce88371afe5d7c12281ed044a21244588a571a6a04ecb1f83aeaebf0d248ea81531a2520de70280db028a36740f69685048a010c1128849116220dc9d4974d076158feb1f974d84da12643ec8e06ae0f11e413693a8ad9738141228043075e22c445b8849044a00040f693431b3a4ea423e803904ba4a1c7015695855a0c6ab30c0872bf958fe3eb8e0cac6b021c055561b9bf256be3bf86df2b1b382c40d880d02d9329e600882517e119c63ee8671194d551e34f869d181954ee0d88ce0a87350e4a5ec1a90356337a49cc9390819527632a865904ae08e26d6cdad1ae951260709712a87334940de8ce4a75f00dc32c8657011e03cc01453ab87aa102a9d2c1690bf21724a4e534d82b64eba968c18d1979487632a865904b608e26f4cde907fa0fbc5da4de9957e0fc45304dadac7e35c2678c6d725b5302e03e807f077d2a1e33e8e0e93ef27dc6c0448d950e12342458e1a950f54ec716467d9c4a19f46da49f79ae219f46c84487890e123470349198caa1964b00416d82da0272487d6611b21027604e8c148f5f50bc2f496648dfb538cc4595ae8c9b126413644e9950e06340bd8d0484db099495f42218ca61964b1942019992130c702416db0221934329816d0caa09b413286bb00fa1264abe8bfb2582591a0b6c78b0ca619543bb816d0c9a099c10086bb051654fc24c855a840309b436f86d70eba19340b682670caa194c35d84930dbe1b9c90e84e90402194c32a864d02da099c35d84990926305460b97630efe1e2c110858117c5088632a8c0b0e4e1ebca1c846317de1fdc2ee8e128403194c32a864d02da099c35d849300f2302c1368deb1bd208041878b132d9636b411086fd09ce13b40628cf08dfb19340b682670caa194c35d84991bda37ac03c89f713f609b43a295470df913a627f8bd2840309b43a28c170caa302c4fd89f70ca6300c37d87990c9a05b413386bb08f212646f58ded092637a490e863715be196493f8d99040201e4bef8873172e09bc27486fda51235da274c7df03b2036c0a395470c964e3c27485c530ce4d4a326d75f04d90a2e329865504ce0a2a2f1d5df08b50e7e6628de7098237aa145c4970d7507f610b8359057d05b614595530f1a1dfc1cd8a7703fa1ddc37e8367297a05b41cf96952ec609b4968840d172e10ccba6816305d6587417ccd2119c206c46a2428b94ee07f43c687770dfa0d9c60b94bd02da0e7cb4a86e90dae442c17c8d6f1ae60a2c6a2961d057a32ec1478ade85171f7c3298c030f321bec1f5864d02c2058c0b28b9717de1004a7e934d0bc6492c56f8b130b8a2f145e9828b121e1fe217cca7703b62fec17c816102ca2fbc2ee934c85f307f43c687770dfa0d9c4fc969501e24bb4a5e816d073e5d8c3bf86df0dd21b5c32a8659274a0af456f840d27560f54047839912320be49ddc25b046d4eae6a48d4d051e32e29d2d61d010e33840dc8d688dfb27e40fe94bd02da0e7cb4a97630dd21b5c59e840b081e0af49688a570dfa4e94b3180f92c354e9653b81db17f605e40bf81650356346c5f78cdd0bbe5b32968c77f0f1a195432c839b2aa60f54212823704b636446decd43035235b21cfc78d0ca61ddc1b18c032756305a0b6c1fd2eb205b41cf465f9ade35d41a28d76873f1ddc3c6836314ae5a1c59e416daeb252f40fe976304da05b41568315073e100452b865f16792a1e9dd8d068cbf1bf4b1e8a772c6a1e2c32987771806305c37d87992892252c9cf865f088a156c24c92be873f09b40b681fd2edd05b62069759297a07f4b4a976304da1dfc3c6877702da103c1b3839f07aa0e6412b92fe873f))))) (q (q (q (ReplayFast.packedGroup 6 0x29460a9877f0f16195432b910b14971604238807903c125ae3ab89338faa1d2c606408381060764324800c922b1dfc3c58049009a161a468c047295922de15e840e90ff540c5bd48778ca61954b18451d81e24bb2271d5490a3a138a42fc6530caa29fa424c633032a29f22e9c153258114762e585cf1861138eaa48aad0b8e2a12243caa10ba629ea1d7c5d50bae30b214ec6d72c2d0036373878b1c16003470485bb053a35642d483af1992062430d8a9c875f003437386d7075e136cb6643af8dbe1b9c2828cf51c160ebc2778e04875f382c0068e09053a35642d486e70f1616ec62a86191c090a76373878b001a16ec0008d13053a33241c5d3c32c390a760008d13019a026c37386d7001a138c67a8e091c161b7c7028505040218642778c1a84171e2c3bb8554819b011c9d7408595c6028461040838002151c689400d9c160004689877f0dbe1b9c3c586550cae00346bf8153263e078c0708cf50a0a07140e584711ab234d407985470b025772007c0e103c50036705800d035e3562006c0011a2600dc0da81b91a6a33d4024955c8003586c0068001001e35fc0c78de72cde0334664891501f2382c0da8d34801f07940078dc10106375436f86d7010a586c00680010dce1e2c704819d030a379c6ac83d50b7605ca066c00d000206346bf81e5001a00040cd8e09031a35fc0078dc10106375436f86d7010b18fc7028e070eba1d443ec8c0c801f003400080831baa050432a8659001e33240c6838b1afd003e0418dd502821dfc36f86550cb2003c0668db112662122007c00d000235fcb37818f059a379a006c0831baa0414127824b1b820d946ce40019c0a020c6ea8141000234d4076800f199202140858859001a220c06e88771b8236c4bac949c810b020c6ea86530cb20d041a483471b3a379c158821a801f000469a80ed008238140418dd50282041401786530cb2035c006810b06820d246ce83652ca6086c6e08e0d27520a243a79378801b03b40208e05010637540a0802f0caa195c429885910be4d0c23c93a908fa380c2398561024a0db41b9921d1b61000670280831baa0504082802f0f1a19543bb8049090e147445b885912d6021467a803f108221fc0068d9d06ce0d2414e810b1ab203ac007820704160884664828f1b82294400083af2e9a5d8a110c6590cae00d4889400d9c0a25ac0178487010637540a0808519ea00fc42093830a3a216402481050dbe1ba432986d70cb2195c01c83651b8208841a0810b01d6003407780291ab2022466480a3051249fc9528e0d0eb636c417b874f0592292a110c083020a0d946e0803f1baa050401786530cb20dacb29821b1b62383414488d0810b38144b5851d10b2121c02480831baa050401786530cb22c846e08b811b3a00e4aae8d5901de042c1a0834706d6594c10d8de71b62383414482b1044233249c180849703147442c8b211b8238144b584870092020c6ea8141005e0d2414e810b1ab2001c007955d108200d443f8cc9051e081a590c049010637540a0810506ca36741a4829d02163564075955d00de5c9cb41812a92d7020c6ea81410192037406880d701b6370467a8cc91afe03340438db105be02fa28ece051106147406e80d110ee370467a8db111cf095c16f92fe8a3b00bc7028487010637540a0851d268520deb668cc88a3b010c6d8800701063754329851d06d636741a4896a8a3b04143c686550eee0d041b3959706da49e2243c479091211f49b88e06810b021406a80a2871703346d889332c35087e17094408107087c43f802f106e36c402188770716370412180831afe04fc59082c5059233d4b45851d010620dc6d8838b1b82090c02188e7005e332424393908a3b0e2c6e088371b6200bc021821f10fe21dc12180831afe04fc70288e716420b2467a82c50ea22114474942709ce592c28e4b219c0a1d4447394248107586c0ac838b106e1dfc36f8083251203946648181033235646f383d510265842041c1590716370410f887f106e36c443b9383010649f466449b981ca4a22041c4870146020c67a86a181c24a22243c6530cb20a24147954b1b390e2e243838b19ea06dc6fc86a1035634d4bed8d588717087c43f88371b6221dc42a8047137236741128d7f027e0e2c01a808725da03acb1a8de70696063c085438b906e36c410f887f10ee26e447382251afe04fc42a9383199206341c58d9d0482038c13183192a460b146fc8b8306da0dd469a814f279526e60238263043e4e0c32986590072588c10b952906b20d041448cc91bce06645408c81026e3564aae8d3490ef3814329865901ba034406b8dc119ea3324b1a95292cc2379c6ce82892d21087e10f883792320e241c18d35137237e210fc02f1b62010c41b88771a6a04dc10f88e71082381406e80db1b8235fc131948691cf11e4329865511cd26e60e68e0a90ef21dc6e0814f106e4f2a43bcdb1008600bc36f86e90caa195c17f824310ee0bdc4dc8b2100f202ec07084711afe3814701813f2c312c860a788370dd21b7c17f887705ee04ac00e80c1026226e46d88243008600bc5908e07028621042448e0496431b7c373955893730374702487790ee37e40a788370dbe04c4983843491cf5af49d448b181ba1d441844877882256ba41bc77f0dbe20dc1c28849ab1a37e210fc6530cb2) (ReplayFast.packedGroup 6 0x25ae329865717064c7c4b58a7f08b52e0e53d864097031d2cb1649338dae1b7c3ab8e1f1c6624cc7134a7f8dce1b5caf64a7b94fe125494f85430a96219436f86e70dae19543ab84e11702165c217883309fe55543bf86df102605b453d8cfc970303949ec4b7b892e082a590c63717ed21de43b8bf695431dfc36f881302da1b5c3ab86530cae116c94f940b0ce12a46070877f0f1619544198585029a078a547c48f2ed519c632986550ce21f749b78e291c6a1f54aa38caa94ff125410546199a021b5c36f875719f624cc67c458b8faa3032100c2010caa162c000445d9c4a13b470c42018402117430c4a498dbe1b9c2824619816a000436f86e70caa29fc37386df016a140c32980010c32125c32a86bb016a1b7c374826504b6370c6d982f70592292230cc0b50dbe1b9c55085031c321b7c32986d70caa2a4430c8a8e95c704dcc76496b92d6078a55bc47f2e5d2a161c4891888bb080422e80b515092ab671385671a792a561fa87f8950b1b9c36f850314c921963c586530cae1ddcaea845a8c331a743ab8a928c2f29e405985cd06562a52274c0e52e25080605a80010dbe1b9c3c582010c2e35142748d830c32170443285031b0213b40b28bc890cb02d455046198a86153c2f1838a89d3351465d84e90312153c6c446178402000430c86170a9e000405a861715422a1455b86e70dbe140c55680010a862b8c0c08ccf199a219466b4ae38002150c68b8d1d1a3221962768864956f2a842a1877f0f161602556cccb03023452550c6df0dce195453f4a858002185c6ae80b51ab613b46ad86e700021b7c28185431ac21dfc3c585811ad221962b18bc68c2f02d401d8655150a4b0c432806b092e1254af093e901e21b5c37384e10dbe1ddc3ff87571542185c0c481bd196d185e3c5877f0b0e384c30b8e2695431e2c37385c11ab635746b284ed106d219637386530dae195c432496b80761e2c329865700fa01ec033807502b625ac22d4a858dce1b7c05a85090dce194c36b8657091e219230cc0b500021b7c37386550c3229fe28292c28c33080430c496bac4a1e2c3bb84570ab2054cb60811a906f20dc60e85d1183120de2e785d918ad1866000883712d629fc2a5854f038a1e2c3bf85810dce1b7c05a85031ac2356c6ae8d650ac618643208c4694ff00044b586e70dbe02d428180e514fe2a140ad81e0950b1ddc3c5855894ff1e343bb877f0f164b8c00080e50dbe1b5c2a184d50bc61604059832b10261d5c0b68a7b8fba4dba4b5c78d0eee1dfc3c592e301ca35a470a8e2112d637cc53d8d1d005e0614717854309aa178c71480b31c6a050c19582b1055a17c46d38dcd0c2a09243a7962094f735a4710877f0f16152c2a785811c5206f48858ab692d7060c0c58d1d0a9e38ba41bc6550b17139c961800c84171b7c32986d70caa1ad4136875c840302d400086df0dce1954100820b0a0a4b0c006877f106e08843c5865500021b7c37380b50a0a4b0c2c5828b2e160cac4b5849f14a3056c93e496b8dbe1b9c05a85050f1616ec6228c510ba238bc0e58d3c906f000437386530dae195c41b95e110cb138422d4837816a000436f86e70caa14149618837001b003471084ed1c2920de00085430caa4b0c3c5877f0b0218ac5e3849f893e20dc2b185651a6d20de70885691a7518ae0a694f28417080405a80010efe1b7c373878b0caa36342828d83258603442778d810416150c6c396470b02158c3248c468517194c32b808909aa523cb71420b8caa4b0c6c08d071b063634373878b0b7636240cd819d0c3232ec6bb82cd0416088469285692fea1954961929d1b02341c3c587770ab2165c145422180920882105c77f0f16082c508858b044303e4110451b805e194c32c8857108a043c11f8249068208646b7428b8caa312c3298c4901da04dc32b845b0972313c28d869f10b221946c8810f024a0a2c1d38d748a37360c329865511aa000c28d823f0d76583a2f1c78b0ca6195c3bb84970bc50e2e6c88d871b061b7c36b896a84030004100838a8c2f38cc69e87d50ace31f21c5c0f30a9e152c01f80b50dbe1b9c3c586530caa195c7148e2f0b763884282862b091203449618e1509da0e2c22d9697092e335c71a802d0986067c28c8df311d24a3cb988de2871703cc36b979b02e1080600082010dce153c05a86df0caa1414961800d0a961e2c3bf865525861604079803b0ca61b5c32b8e271c26158c6248c4b141e4bb4bcd845b092e38cc34f8c4e84031b9c3c585c50b760e2c100420b988e181462a42018dce1e2c2e285bb0002152c05a86df0dae195428284e12586003404182010c2e186470d42019836173c62a40838b8a1902006c4ef09e6383a000c77f0dbe1b9c3c586d70002344c00680831c12082c41b8cf514a235640798e0b0b76165c96d8e0509b6141440984ef2d2e05b4100936f1832174453c4a519c1620dc0e28cf4906f382c52880830dae1b9c26d80470002344c9d78d591c12062441b4a518106382402380011a264ebc6ac85a90dae1b9c26d878b0b825b341008a7a8417082c041c00d0c2a000468980831afe054c31f961b1c0e38142448a5101e2295c095970106820e446ea8db10fb209144814a5194a2356470581c11a69294600680831afe18fc70580011a261b7c37380cd19ea141452881cb1a69)) (q (ReplayFast.packedGroup 6 0x158c71040ab8402000401d878b0eee0e2c06480db01b22a8470f8dc5008e021c97680ab1bd6065c2e085591c4a011c01d808725da045422b8a6c8b83178c132811526890e2e3c5877707161562234c4691aca05e468d446982fe0644682445d9c3e064468b438b8716080436f86e708d20334110961d009a2454b3e85030972170430b8d0114f611745074617809a0884619848d2cae185c34e86a71196235c28f8e1b1c1e34e42b385908d4f00f432986ad0d3e1a9c4b080628d5b00f432986551452258c35680628d3b194c32a86a90d4628a230bc04d044230cc24696570c2e232c46b85951c3633ec70884ed0a31185e37386df009a140c025803d044230cc24696570dae195430b875b1b56018c4af896512c630845434617844230cc32986592a520b346c98c3700c6065c0188d988b832454026804b0ca619544bd897912ea54dc5438a7b0d3e1a749214469957200041c584692cf2170452b811b08ae320410092b3091a595c0ec8001007658e442986551ac235246908031049a0104b0685610ace20cc6ad45c188d208041ad85c118fe05fc0be8dee8b831b5c23496790f161b9c2e0800107161234100965700761b7c423875b04c6039c499887f028e30cc70d8e27009214749549625010e123c67d85031c2213b430b8a8a90ff1b7c36b80010eb6039c131967904022ad45528d9310fe011cb5692a9061e123c53f487f99d221fc6754aa584c6195432c88e704720e240d48cde926735b46b08d49028e00c4126887f1a96239c670803f271d21fe018887e908f0e2c423967a90ff010c9c7484787160804b2b81d90ca61954423864315491476024851c908f000401d86590cae31f402480f1156a00a40438d0088d300041c582010076196432b887f108e24cc6408a6d009203c46b68029010e11a2499c2010dbe1e3432986d70cb21ddc3a2875b2a520d8c05582ad010e5ebc25c8c4918963152423c87f07160004100803b0dbe1e3432986d70cb21ddc42387450eb654a41b180ab055a0064bd7961f097230d4624817f1c3e490c713484784020e2c423885382fe24ca423c87f040230641c5848d2cae35b46b08d5d1aca353c429819704a630346a9874f06be35346a480ab0062021c670803f108e5caa43fc20118320e2c55c8001091a595c329865914ae046c22b8c8110fe32ac10d82b118ff35940cb8d5288af007401d86df0dd2194c36b86590eb631fc05595292bfa115cb4e4cab840230641c5848d2cae194c32c887f02fe05f410d82b11bdd32065368c7c98ff007400d86df0dae1d6cafe80e7062a020263ecdbd04012ae6000838b091a0804b2b803b0f16194c32c86570eee01f403d806700ea04d422d96250ab2045425c8a57285e2ae410c8029010e21fc6258d6d18ab2ad46804c4b840229b43a28c49156a33e467d8cef0fb6490a624cd611aba214c921487f84020764000803b2c7230d461b817f1ac2352443f8d20986f389c6d2887f1a7930d6429817f2c890e2e32986570002125c22d84b90bc60804b2b81d90caa30d40a3838b009a4b0c419961d09ce190c2b0924b155a387c6ae817f153a16a62d48e20955b122428c93750b210e2e1008c35028e000424b85e32cae0e2c7078e1309124afc034823f04b60984b0e8db31b3e356c021803102fe4e3a1c5cc350002125c2f182012cae0e2c95f847f008a051c034823f04c258746a480312c1a15842b3910b1a410e2e61a847f008a08040a38001092e178cb2b8c3702fe05f46f7838b1b4a00c495f823f2c1a15848858aac986f11fc0228201028e000424b8c37257e08fc1308c491b4130de23f80450402051c32986570002125c22d84b90caa5c5c3a2851f11d223fc35d85530b2208fc2b08567108a442c0188d26986b194c32b8001092e116c2f182012cae0764373878b186a58742e08c371ac13126018938e986f0804713817f03b2190c54e85a91c5130d670d8047009a58eca2f8cfb1c2213b43258a108c5f2e0c66d8ccf19a232f40a3862f049a5832619c147027234ea618c5672c1930863a78ced09da370a60dc045008636ca60cc147028a37725c1c031005a32f255ac1ab04012a8606d9692952300bc0188d0894ff1b7c37384ff2ce929ee716969b1c3125ae3298655186a30dc3548c3290a735846b687db1a9d19c603381ea8c3335ec6b788e71ae207b4075808701be341c3bf878b0dd21e343bb8d2502060e841ba82cd2b2235dc1b483e110a621f41a5969102160fcc58e4259808e00ec37386530dae195c24a854302ba116cb9984e084030804000861904b2339228dc26725510e2e1af965284b32dec28d8d83008e00ec36f86e70dae196432b8d9107161d5c3a5854b092a150c68388651b12138431880df010e00a407582591ae60d346ba87d71819096625c8d831b22122c32a80dd0a3e23a442b810d2ace04d40a08d25010235d4bc5825913ee2ad228dcd83008e00ec37386d70cb2195c5bd8d910716122c3a5854b0a86341c4328d8909c206140ce84b90c62021c6a28d770052557416680eb1a4a35cc09b80dd0082146c9fc4619800219c45bd8a7b0c321dfc36f86e70f162a442c084ff263e2a82338c00112d629ec36b86df000229fc3ab877f102605b467886e70f16194c32b842f0bd2116c24785810ce129fe3298657092e5daa338c4ff0ce1) (q (ReplayFast.packedGroup 6 0x152c2348200800700045bd82010ca6195432c8003047e04540308e2d00c6094412682471b8e36dca94851908ae08da030c003047e0e2c00080ab04021b7c37486530dae195432c8061049a07f426a828b12320e0c11b8a8508ce588c10b952906b25e5a145c6530cb236aca948d9283fb000c0308247022a0e2c10081fd1b6a18e414541fd840204540018061049a0e2c11f825103fa1464542848c8a3359ccb2f92d11a1107f637486530dae19646ca81fd2c45123632a8659046e24641c1820108ae119e6cd81b31a4d115e3298659042e597c4a48a6c85170a2c6d58d290352352c0d881b319d60e8c6d7428b80be016c11f86530cb22a146858cbf1b26588c10b83410512063422b4061822a000c02f805b047e0e2c10086530cb259dc68f828b2c46085c1a08359051237dc0c7806119b6115e54096ce8747038c10f4061822a347c10080ab0716000c00096770516588c1ac8df7031e194c32c865709aa54a422d8dab091e2464030838914f50a2e1008d9312320e0c1c48e010366350a08ac0010a9e02aa031ce2d049a368a001c0010156153c0018d1904025a3c1c580630cfa00040558e1b01b6123434e8d61022a0a2c667411580060804000848d2d1e346470d80db0716018c33e869d1ac200bc42088550076563cac58d3b01d60124aae970119f606dc6fe406388ae080400080ab0006386c06d838b0746123432986550cae4b0c24784e708b6153c2f484b909aa5a3c68c8519199e178c0c688e912ee2112001c20103b2591c1c5848d0c5e185c10080030972018c08a867d028e0e8c2f185c0822b02ac000848d071618bc32b8653000612e42a7806308b601f403c867d0402051c14596cd015a007408a802f0d3a58346ad85610ace04b469041159a0a02960d58cdc80c7080455096cd1555000e00080ab0402119c0558001091a185c317800300c602942a78d14814b153c68b84eb1a39018e0558001091a0e2c30b862f0cfa08040a3802f1082018c9c188551196029435384d52c1a4df408a851f0e8a1a8c4b546a7adca3332052c201031a573405245e3805e00c401685e3196919f660d8a852cb5000e1008147000619f408a851911d223fcb794115822a383a34ec179108d19f6000820108cf03245508aab010e5b8a001c1470b2223ec469800301b603645508e0f1b8a119c473867c800716444808aad0006383a317c0010156080432986550cae4b0c247883309ce116c2b0854f097213542f484571556051c2c88aad11ae333468b802d031a25dc03146178402051c00086530caa195c712967701b6185c961848f1066139c22d856109722ab230bc201028e000405596770c2e336c71280db091a3864022802d108221541c5854f2c1a347c2b08a7b2b16053c075812c8c2f38640228201000202ac71280db2cee051c246854f1a3e00bc34e438b800202ac24682010ca6195c60c862f0c2e0e2c7168e2519b659dc06d854f09aa347c22d802f091e3864022869dac1a210453d885504424e1c6b6438b800202ac31786170402306424686530cae153c1c58ddd1bb23304687863901b61354017845b091e375c022960d1082159c42a8d2f270e08846a7438b800202ac2a7838b0c5e185c1008c19091a1a9c05580010a9e08043568e1b1a32333c06d828b0d3a2104b4c8855270d1ab605580010a9e08040ec87db0d5a18e4b388ccd09aa0a2cb66966d2d322a84423c0ef2d191ab605580010a9e080434e8bf701b62a842f496cd19990e2e36f86530dae19540178a911a320d943ed875b07151a9e00080ab0c5e185c36f86530dae195401f86a70fb628c451b87572a8d1a9e6678cfb09aa5b3234ec0ab04020004420806310aa235cb958d19199e4e1c1458d608c5f1a741288253049a36fc3178d968d3b3794127824b1b9e36a4317c54f06c9185e22b820101a60004055848d0c2e18bc2a796b71a3d18be1008001031a153c68f461781560804000862f0c2e06342a78d0e8c2f0004055862f08ae0804069802d1832123430b8dd7008a4e3a317c4570402306400080ab091a18bc34e854f1a311a7610080d3005a000432986570fb62fdc547854f26fa011468a462f84021b7c36b818d0eae29b230bc6530cae123c22d85e9154d115e4b48200871728d4aa38a2e815702ac10081d90dce1b5c270838b08ae389c66784c30c96212222bc2010716036c00086530cae1b5c05586e709c2116c247849708f201f44329657028e115c2c8890111fe21e430b869d0d4e06540bf8197199632e46628045252a0d7c31746a799a2384c016817b032601146b28def26864a3c1298de08d3b036c0ef46178402036c00086530cae1b5c37384e108b6125c035803b2c3e077a22bc2010716000432986570dae02ac37384e108b6123c24b847900fe21942b08457221629ea22bc6d70dce138422b8253049a178c30b8de1032a130c42f8a828c2f195432c96791b26367c11c85670712349a2f1ccbd2cf2330222bc6d70dce138422b96570ca619642f1802d170659e410c8cc106821f6c4814457808a384c6658457032a26022f1c14701b6595c2e0d34312025bca22bce1319960654261885e8717000432986570dae02ac37384e108b6123c24b847910ca0804b2b8e1b199a38947078147005a034c022838b022a58321c5c253049a3764b3c8da0822b) (ReplayFast.packedGroup 6 0x239c6b881ed00b603243c6877706820d8c089952b10fa56441b693ca814b00d432c865711a1017e02f80a501aa032c06b80c90efe1b7c3738cf91b8a011c4738e21102605b44068dfb05c202fc981843500264e540ba9552814b017c06580d7000211143c587771a7233e471081c10216357202fcccd01a232cc02f8ccb014a195432b810d0922165c239410d8002111466b8cb70f161ddc0e08cb9021703342ad40a580be332c0018cbb01921dfc3c580a501574f642c240a58efe1e343c286550eee4c7c9f7405f996e017c65a80ed19ae0294055810b039632ca085c569000210e40018cbb00b2017406495e92826139c23281cd1146331c43382eb024a32fc1b981e9198102ae0e08cb8814b000c65d8001088a1e2c3bb80630c7e1572031c001088a1e2c3bb855a80bf32dc66680d11966033465c81c119ad000e555810d01b603245509635008e021c4738deb1b6a017c0318d5d000606b46fd40638cb2194ca948da12c3a345cb4882892e51018613280350efe1e2c32a865705c229fcb74928702ae161202fc0db0cb2043432995291b422a844738db503da011c01a808725da03acb1a805900b603243bf86e90f1a21f4441885900c234e4ac8805f06da37ec170944101864cbc1f3843080c337ac01a82210a3a558c68b834b0215017e02d80c906ea564201ec78b0ab9000e17080be8003017c00080030a86080401e86291c5d017e031803d807a000400185430a96219437386d709c204440ef81fd00be38946e780a5049e379202fc1fd007a018402f825304a236fa030c1fd000219542458481022a383c43c804d01564b0a02fc0610222017cb5b820080c3077c08886d70002000c2a1854b10ca1b9c270820100be04fc017803d0972018422e81910442122c6e496671a7a094428f804126e507f636f86d7007a077c3ad81110002000c2a1854b10ca1b9c270820100be04fc01784b90caa07f411f80a5091621dc1268597032220ccb33867d26f5029602f80010006150c1008e33014a0644022847d051508fe01e800300021b7c37486550cb208fc6d582590472602c11b428b8402017c09f869d15c635b41108d42849b1b7c36b803d03be1d6c53640a58002000c24a82011c325e2c05241fd80061b7c36b803d03be1d6c00085430a96080422e8a6d1c49077e32986550d6a00f4bf641158222080402f813f0002000c2a1854b08ba077a088c03d0402043606d80d91b8902ae42b86d70002000c2a1854b10ca1b9c270820100be04fc24a803b0dbe1954419978b0ac2165c2828bf7010e4bb4075810d2c92080402f813f015606d46f140ab90ae218c08783a70249017e00080030a961254100805f2f1634740da8d0280bf080400080030a961b5c2a188650dce3454270805f00c208846818089097200f468680d91a2e11f468d86330156147c476888b0362337406f80bf2d5a0b14144830680bf000400185430a96219425c8201007a343406c8d151a2e11f468d86330156147c465887b11da222c36b86e709c2077c02f81390612340c16282211a0a06ac53f8cdc815700f400080030a961d44686403d8002000c2a1854b10ca1b9c36b803d09c1029671a81b51a85018e31a8200807b00f400080030a8608041268201000200f408a8002807b00f4166800100c6000c2a1854b10ca12e410080a501b6387c68b8d5d270e217446385a90bb5029601e82cd0002000c2a582010156341405286590ca654a400080030a9602ac6848d17007a0b34548854310ca12e424a820100761e2c3c68047010e239c1a692ed1a16343c081804304820514bc58d1508fa564a055c03d059a039c0008003092a152c01d86df0dce1e2c3c680ab008e021c97681032f1613fc06040ab807a0b3407386590ca654a40008003092a080401d80ab02ea04440fe81ab1a42196432995290002000c2a580e7007612540ba803d059a598c6ae878d0eee0d9c36f86e70caa0544bc580810a06099412b8d4b1ab635b42768b4083fb080409f8001000612546778ce119f233a466f824b2f1633dc022847d0d390446100811d022102ae100804901560446a5e953a8157080466f81ab1a4100f607386590ca654a40008063000612542a5820100761b7c373878d0eee0da40558111069a05d45508049009a140c01e81fd051634dc66f8d271a6213b41a589ae8517080409f96d12acd07f61458200807b0134025803d0092080455080010006150cbdb81fd051733e40d88d3883fb00040018543040218cc23e8da51a7a36e41208ae28223080400080030a8604440fe824d8c66189c71741fd840200040018111022b150c70f861d1c41044600080030156018c100813f0cb2194ca94854b2d0e044442d88b901ce045402d80db1542376404388e7075a36d41b780bf05c237ea08ac001000602ac0318201027e196432995290a965a1cb68811081570004001854b0cb2194ca948a9101ce018c2a18495040200ec68d8d170c66036c055804902a25e2c0ba80811a2a343c11f804508fa05149c740ab84020004001854b1a2e036c2a18d1b0c66196432995291a12018c68180ab2eb25a1c687949d0496342c1b988d88157080400080030a960d340d88cdc80c7000400185430a960804b1b8061059a018c68d81971a21018e00080030a8608040c8818f1bdd018600080030a86)))) (q (q (ReplayFast.packedGroup 6 0xfdc166840d123620a44f242cd806e00d49de4259806e00ec12c89d713e21e842f592db059a1574b58893d260a1c5c3c78ec3081111763c087c30b4a156a12cc06f00da18540f18035002a004c4f8896f0f42076c12c85e50bde27440b889c902ca15cc22bce7d0982427a12cc96f00de01b430a81e3006e0054009803b0aba149c4e881710b96096221cd3570da222921e2c70128550e2e0e281bd20950d3679d81c11dfd0c1e87c834b22310c0e3c7855c859b00dc01d82b58eea1e042ae42b3a136541c820428bac2616b212cc037006a09367ec982d214508fe72b8fcf02f63eea110c7c32a89087e3079226840f1f2c3d4832f20b108063cf984883ef012c02386ef0dc60bf2061c6110c26283a053c04d31d1013e021803f2b06415c78880c3009e029c73c820704021c2c38892a503ee413c8498221043e417a110c0e330ed0806061958304021c1c110908b0086415c10380c304021c1c952904f014e39e4260898f14020a3c32e905f0eaa424a100d08b047e424c100824c847f08fc10380a71cf2013c061803f1e22010c82b825b0cc61994842904f0982263c147905f01c60c72126c207014e39e44c98a03014225f211fc207014e39e402190572b064a940fb904f212608045158a030cba0934bcc9084840f029c73c80c30086415cac187190e1a1c4c0fb9093040e09341008a02840f030c38987192b065e64842908b2b06010c82b80c30e1a1c4c0fb90930e32029c73c82010982280a053c0c30086415cac180a70e320ad43868713209e07dc8498201047e28aa0fbc25b09261a3435c40a7807e5ab4788404f807e3c440278e7901be081a027c0a7051207dc027836d007e3c44021905705be417c061800b000e014c02b8055051e413caff92a506820d641af865b0cda41b47d890852522565c45980a11095081e0538289007e3c44043927a814f07dc061803f1e22029c73c80df010e0adc10380ae814f07dc027836d007e3c44021905705be417c16280c300120014028805300aa0c0cade88a1113e22d44409383014e09647d8818d20960384944906d252254441a0904f056657fa12cd08b09861304848854f21090936247908b098242120fbc04320ae013c1158233007e3c4417582df20be0b14002805520f661ec0fb824d1cf256f40cc81871f6240dc079844e849b010c82b803f1e220b7c82f81f72d9a081e0219057007e3c4416f905f01861c64385908b0ea2264a0fbc0c3007e3c44021905705120a34148904f1cf24a94388950a809f00fc788804320ae0b7c06186dd03ee49e4126804f0572037c0439250809f093406182b71cf21c5c38987190512081c021905703ee49e4827803f1e220b7c82f82c5009e0014028805300ae01544db89e71ba256f44ef89e313e6272c3de91932ba2251a126c04320ae07dc93c904f007e3c4416f905f13160a3cb568e78840f010c82b81f724f2413c01f8f1105be417c16280c30db60024002805100aa350469f87452eaa1c2c384950b1cf20a3c18289971142227c4409383040e028c1a083fd081e41ea0fbc04320ae00fc78882df20be030c36d95831a8234fc346909303ee5d543858707254a542c8278e79051e264411fc65d04434214104c48f2f3107deac1804320ae1a34849803f1e220b7c82f874d13cd030e01f8f110086415cac18d411a7e030c03c80e303ee0b9c17582ef0176420437896a727ce424c3ad956f26c208045b58421147107de01f8f110186037c73c80e320be01dc02190572b06082411a823b2b5607dc347868d209e0af4849875b043f0a3c1008992841300fc78880c32116038c03b80790086415cac18d411a7e087c17294db046e1a3c104421f807e3c4406180e3211601dc02190572b061b940fb823704131a3410f40c3807e3c4402190572b06350469f8209018613f4964421fa0be1d6c849874f13cd030e0618021003e024404992a7303e11c2104c03f1e22010c82b95831a8234fc173973705ca0302100c74b211507f63a7848b284907b658981eb883a2bfa0f4d32f28b211d20efc53b0a9a1e420bac7c5265d0456151946082270d24803411194ba20bc52d405f8ef21dd42ee98d11025016602c920d09da482202cc4f309de481a001c0590006017c06480010ca619646a18d3901a2037466f8d2d010e239ca948d290412349a02cc059021b126410540598006017c3bf86df0dce1e2c32a86571a72034466f85852dd213fcaaa400380b2000c01ec03d0001000e02c800301920004222878b0eee156c085c15b0c7e07aa030d68700b72cec40e8b3880b3000c0a980c903c1000e02f800301920004222877f0dce1e2c374878d0ca61b5c32c810d00b235146c180d101ba33946b98047010e239c05296cd2d5a54a4b1a8d710206136c1448d6f1aee0f9c08585471b0e016c13192a90412364403084931af60e846c08587078a0dd42b38b5680b735dcbac865f1b5a2c741fb8a4c80b3000c02c8d82807b11143bb803c80b3017c001805900b6032432986590221043602f800300b2016c06486530cb204346c1811181a203746728d73014a0334a94821f0c3104360018d4500be0324000877f0f161ba43c686530cb2360c06880dd19ca35cc04388e7014a5ab4a9496351ae2040c1958d6f1aee0f9c1048d9100c235ec1d08375078a2d6a085c0031ade) (ReplayFast.packedGroup 6 0x27a240dc3f731b51e9e38698ac8adb1efc2b646ad8dda1ab2234c09508d1027e3f6809e83d7108c0f5479f8e062a521d7c5cb075d1e76371926a8eb31c9c3d347558c0a528a390c825126d01be258806e891b1094246471184825bd237ec7a929051bd63d4946a8da71ea4ad943638f520d8a1b4c7a906d1013e020804e8d8f1ea4ab246b988326002359c7df294d15b6290856c8d5b1b74a2146a78f7a4d720f3c7c903cd1a763e386c68cff1e7448e467d884662a233ac013093209949c0466d8cce1a349f74663871250f2330c2ab2e510fee1ff83fb14a5197e2ff85fd17a50c8619083ff07fa2b0a327c3f729090e861d0839901fa5de2288c1ab1e1d13de4fe89db104a27ba05bc49d0a2202dc27b4633809a01240d8861da10e13b48454617836e06cc78845a9809a011c8a48f3b09da450a2b9c6350c62452224bc49708b21aea28cd3a72bce12a4ba8945726ce124494d84dd0c861c64b85448ba81e1404b9d9578890313a42ab446980260a0c46642db85b60d3a209d8b527fa099439a84a509fe4f5424992be880f0e343c843ed81f2573ca20403b80260134237930d00750f5e206840f07ae0d9e3d48366864b0cbc192434b8d664032192c7cb296d005600a8abb192a173c61f4015802a17642e68a9e86435484527431d80f201dc35e42d18f621c8423186a30cfe248c27a42a18906122c90542978026617c82c4201811e4aaa0d3c2cb0592460a089cf5b1e9a0b1c7c1407380425fc2038c17b109a553a037c281017a026201dc46f2d7611cc3428504807310f4b7440159506174461540138026005482a8783007100564f580150c2e27e4038806f2e7e0efa01cc9eb0c2e27e4100882926662792009c9eb002600564f28015105227c201bc79b07e24d6a01ac82d298d005e0db81c92075004e4d5861713f201c403783c10402004c23489dc802727ac009807100e6196ca2c86ba802700ec4ee86fb0072004c4de803730ba1c341f68988802700ec4ee80390e66004c00b8071006a27849d194ef046900d60098999002e01c433d8237052e00d201cc0131332005c03887c10f8a08dc4f08035936a0e9c01a40378026266439987e900721f043e289e1136a104c01b40398e661fa4c2e81a7006f004c4cc893504e600ec4ee803700721ca434f963d0dfa262437d864f0fbe23049cf89050cc2126c08986f1054253da01dc0390076146214bc7c5084e4e82100c01513e100d61119156802b00d44d59875131215cc3d480152eea1e0c31988010daa206c2088715064a00dc01c925b12b227944e489bd107e25ba036c06d0c6e18ec7ea406da02618f47eb40358682005410087a110021c5c384807100e61afc009899913ba26ac4c489eb13ca1aa418e4015806a005420189bc806b0fac3198013006a1a6c0368999136a4ec44608925277e069ea2c89e080db18cc100807100e61f1416840358c660054009840722ea187401a402b831a05e473f40158c6608040388073034e0d2c35d80150ffa10240158757006b197c4f2402b802601b401a803900e21b9439985a8802b005c0388013069608dc14b81a7137a0c84015801488bb1ffc38b8408805718cc9ef80130056266200ac6330f8a01c403783c1002a11743ff877b025a0e7222ec6330f8a0772190c01700e2004c11b86330f8a01bc1e0801530c604b41ce877b0ffe077636a88128057120410089d713ba27444e6802b12ba077214bc6330402004c00b807100e608d414b87c12ffa0b4699986be852f069c03883eb0c66080403986bb052e1c24399875905fe004c4cc89e1137a26d413982d0852f0a5c3fe801300da01c419081a70c66120401a803908ba102415e86e51025197e240865e852f004c036807106420fac3198201006a00e414b8717057a1ffc37298c88cbf27ac41789d6852f27ac4ee8ddb052d069e038806f078218cc0098017034e1f14a778337084e1ce4ae141a7880a08041a589eb13ba27844b789ab136a26243cb869f064e0e9c0d34297802626644ee89ab13120a5c4f24659866e0e821a5d4590c65044e08991c706963fea18ec01300da00e403882890602081418e915a853709ac10283f9053518ce30b89f880b301647c48f8d09d63e1a240c4810402004c037806d00e201cc31989a512ce55f435f865927ae267232cc0132afa268c3548617134e624c4cf80350b9e4b6c2f587171dd202844c34633aafa18cc3278c0d0dea1c8c30b8a3d312628843f1897f27ae4b6cb598a070e2e0fac25095b7132918ce30b896f27ae27e4c49807100e60804abe86bf002601b44e889c913ca0c842e786a925b617ac8db871706022622317c7e30da5187638487330eb1186639a95c08c2f53544f8861713ca1864abe89d68c3320944f54617904627aa2f1c4c32349176e1a583491d7917063d4925a82270d1408945a986420af22c3c799092915ce00989988abf3f6c80b8639203914663838674890308044ee4013802627ac40e89f1090255f44f589e51046004a24ac6030ec1123e020941e891b53f419b931d04661f242af448193d6004c41289d688d300e401d87a50e0e19e2233c64f2711119614891588027004c4fc445d80de00dc01d80730eea1172166cfd71d3a0604850425983b60594443401384b21fbc037806d002a004c0f0896f267a27ac4de816f02c6)) (q (ReplayFast.packedGroup 6 0x56c2c240ab9c4602ac3f587e70c2a20849f140ab9c4602ac3f587e911dd02ae71187eb0fd21bac370861509fe1414070897d150a1e1c3be80aa91df17e44774a858af2188470e4a83950618f49cc4a839c4618a46c24a8189065b7253fc6d70dce137a53ece9d030e4282536cea1214a061c89742518c4a38c2123ca6d048e0944121917c848f29b48b58247233129b61228253049e45c252ec2df14b7095c11a48d1866e2342529c58f0ea920fe19f883e925b08fc0c9892c949b1d3481c4a439e5e42640de903e947b060c0c38e4e847f3a6411f4a39a05a426c0d88f1c946f28dc0e181ad037e3bfa51bc2b3035606a478344078aea101a1c5c34d071606a40d78f10936f29640b48a68935f26bc4db434d946e0e2c1a64a379e2a40940e590a4946b2ccc0ed8a4e946313b476d4a2f898613047c54a2b9d5e3f8c0c090b0945340a47d281811cd9171e2e394c29443298c2e38a68941f114c0144a07858a10b216bc2230c1e118c16b4a0386622962500ca6b105a29d24fcca7114e615ae4178a6a820f14842b5810693e31ea432a87c92b6127ae43d92e893d3148430285ac93cf09d4457c6530e261bc2368c423148d0df63d4986486ef1bbc37298dc85af02e4397837d05ae22bc368837693cb04ec0768347021d278600e80be93bf19a4b8e96b4908f211c88549ddab4a57724edc7a928e50e2e0d5838a93af3c5c84a81b1204d0a1e011801d050d2746ba5924525dd27363db861124cd272e7de909b031a3a124e4c11d278a06a40d88f24937b059c14549b7a14a18f487349b598b6182464549af8c4a18a484f49aba1923f141a490aa934f05fc0bc9020934b438c31e90a0934706040bd8fd0933f038c040499d933a396c06a8fe6933b035c06e8e529333266452d8165174126660b1816915390a4e4be829318f618146474997932e3b9c73081851d19265e4cb90ef03363f124cbc181031240824cac04900960e5a360c16707de5e0c360499384de600a232c19903263f6a149c60b18d90a36af98465051a0a4c75c446588ca3aa24b3c60b0c262a2a4acc9591d2e44940cc8fd092b3259c0c78958932318f431d921e931f145c2868a9293172aa453e850f151926267679005031a44ba4bdc41d12f5261e5658165148526064c087510e9a43a24c0d0b50e9642ea4bfc74d236118be1f9862e92f725ec5bf497d8bfe17ec2fc8c7492f710545d5497992f247c4314912892f3189431e912e92ef232411a49758bfe589a4b7c96f0c7618f48ff496fa26a18dc899496ba06e06c4793462f84de1c1431748078f520cc4201880692d316e40b849679d8e3ff24b2c0c7018a007c03b823492c7109cab848fb896623ea2aac7910aaa1114000496181e605c24afc58f0ad92576802834922c125667e881931cb112360cc8e9285fb1cf413f8425046653f42469795011e0bf2497d2a5112649e244fc26104ce0d9a449c6b131052216c678558909f165c5fb480f84c6097c15c47b98e121ccc3ab401181de5cf2004c00b0012001c002818d0022213a28fc75101ba147a3b5c5eb0c811cb636d86e309a25ae4b7041fd84a207f2365c25d06c517de4128827181a25642fb86c88d83059c36046c98e124b32360c95711860f243b8876a8bef1b044ac85f712ae1b2c36487b90caa20945ef8b93161e533c396888516d91ee641287b5180d1b2e2fb8957104a1ed460389590d821b243d08957104a209c60687090fce19545ef89ef17261f1c29294cf04fe1e445b6833f067a1ee444f98b3179d1b263d08825104e303438487e7289a17dc4ab88250f6a230c5ef8c0714e61f1c292865502ce51e2360c9590bee255c4128827181a1c242e287b51126230c30a88090f6e1484c58880f0d961b04364872d125e242c6039557161e1e844008a7307d6257c4ae8b9292bf1c2440083eb0fc2539424694f516722db456d832724ae119c653495d82ce1daa4acc615101253823dac7250f691dae14583cb0ed64bf20eec1dd25b5251e12a981c928b1f2439d982329be08c4453888b09625172453c7c90e76608c4534933880224ca345c68b24f124de3f198ea926b046c0118214888721e422149338426492413c87132f625f0a498c2112b51248e044816e923b097c1dc491b8d364ce248cc4632695240e19394b0806700b401997e491c308ec11e807f004e11c227ac7bb08c61c9c30084a30a42238427a451d89c60ebc64640138026147247fc0132ab923ee00992e691db004cbc448e9802652ea453c013114d239e00994c091b3004c97a48d38026603a468c01327d92336009983c8a67004c29948cb80262512463c01325f122d600997729167004cbb648a580265c7a451c01328c5227e009954c9117004c9f5444180261102441c01327012206009893090ff004c986487d80264bda43dc01325e521e6009931090ef004c918486580264a1a014c01300510206009808090c71fb43f5817290bf04f461845e390be178c8d784c1234d178e26285e290bf3adc75a84bf1d6521762ec85cf17d9216e03381e090b3148405c81d690af1cccc1f44b7812e12da429c7e930d521363c587810f0e1de4c2c484bad3e2002424c62b108f14949574011805e0042319c1b90c6501c60698070806f0ca401b4845808a2ada420c60126810ef63ef83bc879f1edc1e7483f8f1e) (q (ReplayFast.packedGroup 6 0x5ae2647cd3b1a712a9e7998c8f035606a478449d793ae34fc69a8d37154d147628e8d0d1fa9351615697ae9a771d4469d4ccf999e26026a1c7450caa194ca898b808a3b14744e44d3f8ea2275a69ecf570e9a3e5a540c245150134ee3a591b69a7346bc3a692229a6f06ac0d487511e1534d63a88d2c93af275c69a81ab03523c0269acf2b037a40ea696d0451e6a06f484f4ccf8352423251ecb570e9e18c2126ca3d04992726872901502f2451a28ec19102fe3efa288cccf139214449e241a793022dec69681790e9a4062089c1a7022614748d04b81ac5a2e043a68dc49a5f60bc2064d2da16a3f9c0bc910e9a53405476e818121c92dee8a58b7a9a4f43bc0d490909a4b06440cb817f1f7534861aa81f49a3f05bc080924c8d5705c443f86aa9a07347c6818e5303263f9268fd1091d2206647e54ab39566142a68ed6ad0e7e14149e984b1016134162618e6e95272a4c6828f129a375da49784d03831a063c75844ab8956026267ac33104e133a66748cf51d9a05ec86a4cf98316067c73e4ce982fa065c6744c29a7ca170a559c0150ba217643518c28933f33e4559402b9a0600ac0bd8e528603103c9918a47081e29d45328a67148a0c843078301233911f64cf847c98eb31d468c8e5b02f63efa68cc179031a3a1a63ad09f1d36060463a4cb999723be268bc6d70dce136a664d7d12055283e664913089eb29bc5348a6509ea299a221c87b141e110a271c3d50819121e2718487153934565228301148d1476167916c875f0ebc28e85d90ba2309a689c7e92ad205c2688c27710ed343e0c190a29a1b061484f4d0b914a4a8a097c0f1025d342639f93951741341e49e96289a0b06d47ce4ccf939240d2039d76900e531fe63f81b5035242e251ec93b1f8605ec72f492d82a2333a11fc92d047e28f4c298fb49a0700ac7db4d019d0206347dc4cfb83b62e2a67cce631da206348034cf780fe55fa67ac19502fe3a0a1abc35703bd33c6389979086af0d5c65e4cef90660ad2676ca73149e0e9c52a4ceb87065efa674c1931d15339674f81872145338673b818d1f5d069e0d3811299bf0fbc1fe8b9499bb0d7c15e42a385460abc3784cdb8dae1ba415f4cd7803205ba668ccd119ae3b440cb8ee899af064c0ca91fa99a33a8c898819f22a5333e3f4812d29361f14ad24ccd9ffe05e48684cc7998e33340c78197204533368fd8191200d332eb3586d32f7d3326884874f2251331e8988fdd033a454a662c6db2949330636a9884976f33145db8cc11c9e067c7ec4cc5998a064c0c781971cbd3316bf18191032a395a660c19d2fb23a7a5dbce952fb23f3a559d1311fba06647514aaf8e8a2aba4c7d0f102f2408a09cc139176d262e3a2898b131e145453c4aaf955e2aca248c49108e90a96152947c997f060474d4cbd82ae4ae265dd4ff2ae6169265cc18d0322391a65bc41d273532d65e7850f178132ce3a082f69957007c048962e984342d46108f5699473dbc83781bd219530de36d98208887110c0144345a7a22f42183c3071f923f341a28fce8a17142cbde8ca297fb0114021803f1e8d1a9624c933e88f71c3cbc340d981b232aa150c6a50542485c23d920e976f30dc7d0813b1f992ac65588bfd18011ade35b8bb6933f2a4c7ce81bb036a420a186c0e3133e0c3405f80c50042024c5d0c4730995036606c8ba099572e8406e80d51d3532860178031005a394264dc1b320152ede17d93550b4928e651c81a9035e424a51cd039036a43ca357c50109223202355c08f0a09145e28a8517176d11f679e904d039244ea150c47d05411a9635586af0d4a32821bac375239641f41b9918086eb0dd4834836f20a50dd61b8837522ed0ace51c82b286071dec18149218dba2482558c6a91561325649e968a991f3c7c0d8902e991b06e477e4c8b8d7a1ad4130984a99031cfc256c5050a0212b42394c5b8082316a5c1c4f323a528de06c8b8285670acc51b8f1503924092554caa9170531fe81381af20bd31f60d481b3036a436a09fd06d035e40a209cc13f02712aa606e8aa898eb3f542a3914698db082421d92a098b701140219050860f0c1c1a3834921f5315629094329897443c85a81a920b93126313863923652646314899096ff2dfc5fb4c37828204fc09b903c933f011c4cf4a39946e28e40db81b31df930d649e81752a2930ce9499725085930c606580d71ead30ae3a59060984306f482e4c1b8da6631a60ccebb0e963ad25d0cba101a6036c75a4ba19d22035c8874145836206d47ae4139828a04e47d24b83aa8254f47ab4b7f8d46326a5bdd10f0e96445a5abcfed0e963f9a5a0c25d04c60d9a58ecf2b2076072c88a4aff971e2e149208b86947f12642d24a3b947e28ec4118a40956b2ad43b9c8290ee52ade3a28ab6947f1d143ee8829147d2b8e3d4889f25061af2565d3f110522ae656d8301161d2adea7387dd1046304a55acbf9105e304a555c50f17952aa60678f34954f3c84552c1b120612a8691281b521192a7e49e949a952b03b4092485f8082217a549c1b90362424a548c1b903623ec2547c1b11cf12a1e56a830116152a16175842c95071d4477046318ea24062055c0ab150509460a885a4815702ac31280ab04a218dc7158615150a4f62128c63104a12a163f586eb0db21f9c2f88543169d25f63c3877d029a) (ReplayFast.packedGroup 6 0xf454f815100561d14096801d015e039c51c80ac815f1d14a2c802b01be00f40a8812d003a02bc5c084f4815f353418e86a5015d037e01e8a9f0e8a00ac06f80ef2d2a03ac9eb94591a9a500c66340ef81be00f401580e702a20782075c02b01be039c01e81512cca04b206fc03d02a200aca2c87452d5e526cbd09571192a0e141c8802501d611845fe85ed0c8e28dcac085a50c622dec186824708f2638201ec02b0e8a00f449680ef09b2134406f8a398bd232ea077c03d28b21d14077802b007a039cab085ed28b21d1406c8d1913af126499a498f8a4e170a496c02b007a039ca2c898f13ae24b499749d78bda1d14a2c898f1a9a00f406c864727ae500c180498f805600f42f6874502ee039ca2c874501b2191cac095611a31037ea0282d92e2900f62f6802b007a51643f48745131e5554b9d80df2d164cbcb6382e90efe566cab0950b18321a962a186a4931f51643a289d7054202246a6831d01591dceabb8772807b00ac2f694590fd21d143239581007a55dc150492d99de5a22352c6a50d6a1514a3a4773a55602b2344c98f22a517b6528802a88fb103420582b106cd0c363188c8f030a2602077c0ef2d8d00ae015830d27ae17a455a430d88fa191c186447d82b64754015874528b23534aec863f1ada204c3ba85ed15010dd60e58d3c861b2aa401543018ee6142c08942a1828a1d34089ca932ff101ce039837516e60a840899213244242242b48afc854317642e78b7c80e71d440398f5b236a073c8d04073906e00542878829183900ae3a28b75005601cca4d893d0f8a32ec409892d0c8d01ce3a2802b00e605deb63945901df1abc170831b2ae653fc1864073805601cc06ccd35280a4c0a039d45900561d1406c85a1266a01cc2ee8b7501de05cc68c40ef8e8a01cc5ba9459005603642d093350bd6150c99e831b2c12346407783d51a7e3392077d459156211f206cc0730a861d14a2c802b16ea560465d86b7267a50141709609156a516c0b98a391562262c6ba407396ea191c015874519761adc99e893d318e2ad43ba9640805705dc015949b127a1f14997891e805701cc0bb8b7528b21d1406c802b265e1cfc3ba87830f0203bc24c86a50d6a2b8c2a185dd0bd619e4a3a86db081e13fc672868925e208fa077cb751ac205dc0398a4d01b100ae5ba817700e60364a2c8745092203bc24c86bd063a1a94a1d825b0a8617aca098ca118b600ac67240ef96ea05dc03980d90bba30640b9933d284d036606c94590e8a0bec67b95810a862dec3188d611832504ca20808f2d8e1cfc99e893d05d65bac12380ef2fee1182077c4ff18b61b6c2dc941d01de0a84c70407382ee2dd432382fb00e6526cbd0893d13c101ce5ba874528b2191cac082fb02ee3064a099441265e4cf43ba8781056a01cc6ae417782ee0c04a4d87c5102624b636f84f58a8a24b2180c17728b21abc5ba874509ea1264ac086bd0d6a096c2f585370a861514afb8cf10daa1b74409881919661e0c3e2842d15c60c042078d3e89eb2dd46b0817728b21abc2c684f5149b17ac67244f59ac22ad43a5945b09e905dea2c86af16ea1d143239581007a05dc49687a11add05de6478b7b0c8e2ad431a944516fe356455040ef81d603b40778177149a409a5bacb75184135d67cb908d037a43a209cc139102d30c606a8c30984300f40ad94590e8a57640f091d501c20c742438631191e066c672945b288a1e840ee892d0f0253449788b1d8e96308253ccb1d098629e26b9d1a90ea2483a6b8c45d0f42102a6b7c647156932d632382fa96eb18fcaec4b7396e620a45ba4b1d8a1e32d2540c4870c62323c0cd8ce488bb1174205413990321e0ca76402b827231fc5408751005528e651c8c7e828b051458e4d6d8c7e55e269fcd3f2f965f7269fcd3f0326063c5488e369a7f5f44be98988828b0514be0905e9a774f3c69d97d7036a338269dcd3b037206d40c88eea9a775f1c0cd97c88e971d2c3a892d320c2072c7af4a39947234ea279c4f31f2534661a68aa514731d2c51c4d018a1e2992540cd01150234fa680c7511f952a063a89101220e3a44540910c997f34040bd81791ca928f663f8751147931fe63f8fbf1a32427a63fcc7f1a3205ec72d4c7f997e3f5261cc3dd02e5309663f97e0983b30746128c2d0eb230e26b4c3f307ee2b72663cce51562331a6b0cd6116f5359624c94549a6f34dc82e4d61890e06343184d5d910a116ca228ab49ab71d2c3a8919e9ab318f4555403795822b7456480371585354e19e802885af107c16b4d3b8e9634ea6a7d0e91e5213b48704d4d89321af413096f89a97067469281852131352638c82a70de128f601593b8834f2dec4c081a702f228f269fc75121290be6a1c82f8927724ec126817f032a3932696c19b033a3a0a554d3d7156928de51b8aa8954b34b469f81ab154934fe79081a91e152aae5558bbc9a773cf485381bd209934e625f8cb5996a20a45e14c219302308469e874d037a423235cc5210d7134d6170930299cb34d453949c9802a20dc414850f1785147628e89c8999f2dec4c0817f191d312e6748ce5225930665bd898103523064615c751185530665bd8c4b0e9a333a541c3af191d121e60c874d15050ebe1d784869a6f1d348464b5780d6019c2d2463196ae1d343184d35905229d2686c0ad056e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d8c20b8bea963b402486c81811da52af655e8fdb1d42060485249358c5224d2427c41d109d2afe76f90170302439a55ecabd1f8a05ec7304abd831a05e4746493b8e6221aa08fc11f12752aee55d882b104a2afa55dcabb10422af2435cab310d5082e36f86d704161d5a390c72118192c66399977e960305749a34afda122609c8774ae3841259549614acb99363ec2559c4990ebd2abe5af83a7165900d601a8c0e85f3006c00c8047009205c417c4a8b8dc61d5a281d7190a0529e618b840e94033e6c0d590ee86230c441898080862f0c5418b808093af1b6c371875c9393007cc4f498b86520684434886d24c6253c9b6484f88462c022cccbaf08322c62057c745015e16644278ab506560c6cb2f877f0f1a0a74982893d0a8e1024bff8366909f213c0b64599940216624b5c82f14e516662cc8ab513921e8433cd8d70ffd166655a87a10a4a16643f380af0e8a17149a687fd0bde151c2a185e51a8a19e4a0d89c92bae214c61c896b061a31d24b5d45913162abc54592248cf309944eb95950f8e19e43c882a91a410b7617182dd0d3124d6312914685b30b6417186f0880f5f5c53c909103623e6a1c5c1c51e6102be1c58b810e8a101c1c585430eee1b5c32a80ae8717101c2a18545126a12643a28ab513925164645434d87160d344b581b519192aa65468d8f1a8e07146734a8d949a35ac0dc8ce2949b06ac0d78cfe909f208c413884e926b07942038aa90af614942a28a8d10c65a9449a8a4d064a17942054aa9953a2aa433b4aab83022602554c1e5036a2dea54ecc2b1a6d132e25284ca95032a046c78d47038e35f2203c745080e195432986b51701101e55a8a9d02a215ec3f387a1080e205c4e44a9f81f2543a54ecab5153e1f9c54e4a9f956a2aa40f28745288a14943d089c90aba1f0cc318209149a359460c4a9d953e1f0c4e44a8d96f626040d7867691a7234c1cd4a8b95162a343048a9c951717e42fe8a8a9543439c0d69200880f5694203812a953f0d5c0ef43a18f1e0e82453d7d52fb91a76453869c86af1dec1ab4461a92a118254ad407153d0e2e0b0838a907f0cdc41f40d38c125332004c0d3001114662ef85188c0f181c30645738c3615ca549c1372b392a0e09b8a9493bf09844ef472d8dd61cb222ac4a708a923fe02388fe919b008c466403180623742299c4250a6510e62fc843883fb03740fe4a81950206bc0dd8d56950337fc0d68d6a802f416c00b8f0103663caa53cc1b503723c3a526c93502e528e60d781b91e4928de65b8b7091df61842ff88ee83db07b40f58419172d1a96b5c86a494034f7c4e4d4712802213a4d3ca73104629da4bfcd2909de091a49dc501149212f249ac7ed299124b6733819b1f4123a671d819b1ddd22ee53485c914e91dcec0b93e50b7d1adebc292692e211a966a4927a86af1e243c683568cef4b4c4bf92248bdb323c318819b090d0e661cc92211dce130490844f5aaaa5a2cb6696ad094a12ea279d2013062468a262c4f509a213ccabb439987323b6425f8ede8733130c262920c83eb57fc0fa839889a313442f6817f032a3a322f6d0a503123a822a6c54d0bda19dc7ec817d1f8519de692818b1f6917b62a68d4b031e343a2a6c54d1f9e3494801454d9a9644b40bc90d48a2f145c2a690a5030a3f6a2a6c9a703223f1228bd0ef204205e48a844f5ac2a3632279cd8f1c6205fc6b544d19dce43bc0bd915088f311e40be81971acd11e66f8817f1aa91186ad5823d06660d8a1afc3dd08610c3628b8aaa849b093449d830d1cfa066c7da430d83120614727430194ee209c53542a1805e22ea123cef91c8e06047924201830a34b20bbc1771a4e06bc0da903482ef428c82481c122a103ae73e8e6703823a82039c16302ca2e92015c2a100e600ac2a3932f0eea1cfc0ab80eb0ffe1b6c9ca86470b4903ae039874502ee0a84039802b0a8e569c2a5932f0efe1dd439f910b28b21fa43a280eb0932353418e86b504021dcc678830119ca312c42e824686031d14206933d15963092100c20112c103ae15080730056151cad3932f0eea1cfc0ab86470b4a4e5436d84a50ffe03aa150c0730056055ca2c95a10d5d091e5e18829178101ce123802b0a8e442c32382470056151c2a6854b0e8a516403989d701b21adcb0496410601091e015807301d2055c0f040ef81e6543a039c0ef00e600ac3a294591a9a091caaa910b054103be015854700e6091c65a815728b21d140569561016603bc00e96c9023661d4075424780e613a401540df99ae23a2039c02b0a8e152c26e802b2216151c2a694590e8a01cc07780df2d621ffca2d86d51032520460c40ef8c8e560206fc0df0056151c36d940900e603ae3238a8281bf01cc01585470a9a152ca2c8745015e191c5bd8c8f090e065450040738056442c2a3854d02ae51643a295d903c2038418e80732d62624c3ff86d51032520458e40738e8a5164015815703c20c742438547191e01dc6a180e12bb21684885853b0a9a152c248807319e25e4433b98df126a037c1af8d3d19ca067c83a81cb23e101ce0f08ccb0e8a516418e8487191e0384032807719ca067c0c4898101e64a5447486d3267a08ec03983d5156235cc69c91f280e74cf4885945910321b8ca048ab300e5037e4e48a78815f1264bc886b4807b13cc909402b81be) (ReplayFast.packedGroup 6 0x2becc5f8b0e96b35e8c5ac8189030a39525acce8103363ee238acc4b19d233e45ac45778e2e1c54bc044bd8aee12f201ec03d09d613bc7c74e078a4a5bec9934df79cf606347d94ccd999a39740bd8fc0999b06340bc8e88890b37dc666448389064514242913c89071224241913e9bf744ac6fd90d29bfb37f481f4e0589124df26fccdf92255380e1f78b8a9c03010c01f8f44999b3334894448d891a3f326fecfa7031a39ba6fdc17b1d9531d674a8c75221137567dc817d1f990cae1958dd49bf340040c68eca9bef37dc0be818f1f7d37de84f81831fa937c61d38b649bdf470c88c81911fdd37a6891818d1d89379e5c983a716a914362a38584861b14341864de597820e9c5ae4de189125832557caaf179d377685e8fef02f244626edcef302f23c6a6ecc4890b252d164a18b449baf627499949bd865a26f26eac2790e2e330466286f09ba3149c2ac4dcfa3ea159c83d4dcda1ae40140c08ece822b039c08a959a9b9306048014dc78ab213342ad4dc582a64b043ae4dc382a64ae2338c0650ce137060c0901a937b14844de4dbf9ae25ac26dec82517dd36e64158bde973312445cc4cdf87e609bc050870524b932369eb8bc096a354946468b2296132c245f445d78bae172c5f64ac799be2c8c1fb8b3a87f72d441fd83fd158d36de9eb8bc48ad3158c2b49076987f30fc60b443f887e11da6dac823178136ce56d882315b135ee6bd8fea9b5f02c411380b28c07180c5e3417faf7636bc0ca817f1d0136be6d790969b6336c46d9819102fe3ee26d9d8051fed36c684b9121030a3f326d7c1891d2518363068bc89b5b5eb40be81931cfd36ae75e9741223136a612683d5226d161e6008bc10b0e2f7a6d2c6510e5224da6d1c02708e532c65988b63074e2faa61fc3fd16792e669b2847696a72fa44148bea8e4f30ec4118c3e89c31c2c27044f98e4e118c471892509f2505c8f04b5196a60fe457b488d8f262d443cd8cb08c5f208c5cc45b184de5fa4446890724c649c213ec4a10c5e0fcc3b185b0845f09f41174d0d865e0d9a657c73529525b34686450b8a1632ba6d0c7810ab500e69db94d700724c6a367ccc315a116c63b687690ede1b3c2d84d9f903a2faa6cecb971b3720745c94d99903a2f026cbc81d17bd365640e8c4e9b272f4c6c8c81d179d36365898d89903a2c3a361c3f70bb21b0a6c0d1ed23d615948394c879052321a64bd4e70fba2adc6074c6798ca208c6334b25992620a464b494387fa0fdc59247f98a421ec430084632716041c48689250faa4902366c11702051ace3cd83fd0ff21acc4a186cd300d1e563cd83c483ef12d425981f700510f3e19483ce8d9f1f9436745558efe1552267ccbf1b010236059927b2b36133c385808d09b51b0e36187949b0f09fcbc64d8589823922543cbf728022fd24e5ca8717e925764ae91c49347272c4d18e9702f239626c1c40b081a0ccc10683669b033f347498181212d262676f9017031a4522232c98908ca3a840c78e6085070a0c19e81fa9aff502cab080ad011a263a6b4c78f1ad10b3e16582cf22dd35f685c8eb903023faa186c30d17e935ee75c819b23692a2e36d8a8a9aef1b84686c6eb0a091a96b05933689b3136468680b289b313643524aab8c622aac2434cc7a132070481f4cb5996a331c89c4d7599c2426c0e690249ae73cbc0e29098932b2ad401a48d3932a234a6b7d5350e121c5c18d450d861a14326b6c7a9192a6162286cbcd0a1a2efa53fc001088a29fa6b4c8a307d1359614280989ac363bc9894d5d95622ffc6ed8c0c9ab3097c1cb45558eee1e343c585549a9b097c10a45db9cae176c7524d4babca4cb269fc35d078126464c88d3e9a7334e469b81bf1e2135264f382752c55350e12795bc932326443104d3f9322453c312914483e707ccb194d3da29e06b49014cd78c76335a69cc1c31a6d2dfea70947116fd12ae14084aa996b331c65a4d379f0a436c0de90809a5b13fcb5085009a4f04f40a181491f49349619792a28e4351c43904d1985b210ca688d19d1ef60b248bf4d0f858e090ca184cef99de06b498b4cefa1b606dc7934cc7998e31f481b81bb2059339e660972c8c4318dc310914899c307040e3904099af18dc84f4cd381f60e340994cc7835a06a48404cbb835606a47824baf8fd612bc6888bae95232a4477d4a8f9d422a3c72441b19f0a42040d891389973231c9514c7b81e6037a62fc97518f6183c62f4b599d2a062484c497b92f62eac2108b58996f0b2c1638f4a996b42940df904a99671df43c4839a99433d0482781b121fd2e761f78b9c965337a459483f716a5326e10c82b8909f01e4c734599909e166264ac7a92b6108be11782f6991f1b7417b4a21944217542e58bba991b5494a938ac298eb0a3c87d4c5b97f229ac1ff8ad498730ff45994c2ba8162ef2316c62d229930861908a7515ba0fe459d4ac9984235a456483ff1729308652c8a4507ea29d213bc277005118b630d862c8c6b1fac998462d8c5a18d48a74b7396e629aa60ecbf917160fc45994c19a016473c1a4916297fb3cec0e4904a975f1c349874ba5a1b6402c0c08ed48a071cd428193fc96ff61a43904b7d9b1605ec6694b7b99c24122268cabd0a8e13425bacb9102ce2fa25b9cbe50ba22fe25b8cc0d16d60e9c59b4b2d99723ce220bc09d1712)) (q (ReplayFast.packedGroup 6 0x5eba1b2c131303204ca1a5ca5b06950be62cb8e06853f058469c40158f02005214ec1af19c109b630d8934845f1e041d0420b8e7a08ba0f9c29f03e505b6082823e821b1f146834107995650d2066c7bb0ae10296249866c80c711fc42f40158a6a14ca008c601020d003620e89d08007092c00840018002000c68b4001801a000c000877f0dbe1b9c3c586530dae1954031810d0b76204c14e8757002a05b403084bf1c4a2074285400d814a000c3bf86df0dae204c14e8757001a05b2052c10d00c71e140018554801b195432986b50006029471940038efe1e2c001806b00c6003431f8c772ae9003600680630ce2000a006c5eb000601ac3bf86df1026082c51d800c80c7000c0318e9d009a012c024877f0f16194c32a8c7716ae127c50f8a171432286c34f967713ed018e00185dd05f1003648a8e9d009a01243298655143a28b4519954714f5000e00680030efe1b7c36b8777102611e2006c0cd00c6000c2e980cd00c63a94b2f800d0c52000cb2c8bf70dbe1dfc409816d000211143298365073e329a006c629019a018c00186df0ca61b5c32a87770d6a09b4249800d100219346e296468c9b1dfc3c585810dbe204c0b68bf72216127c40e8c78801b1b9c06686df04da124c27f877f0c521e2c2c0881302da01f4031800325823a94b238bf712ea0032314c54700c50e7e314890e86cb1b7c3bf881302da00043298e351b4e19746534063819a000c031877f0dbe1b5c40987570e41018e3268062819b000c36f86d70eba1b7c3bf88130e41004e539882b14d5003671487d91bc5000e001800d002502963ee850a80c31f74393400d8dbe19343bf88130dbe1b5c3ab800c80271dfc36f88130dae1d74006c5eb192d000e2f5877f0f16195432b864900c2000c0a68063001a23fc3158a4914950036009814d0dce1ba4ad08098800719240318153000603342ee86570caa1e2c3bf8585149211dc24f86df102605b436b91d5001a1d7462788231899000e324806100c6029430a86e90f1a0f9c00180a502a6475466d40a582a6475445b4003800629fc36f877f102605b40008445159237b46f5839f1be634c45e18ab7027a159440e8dd880c319240728c9f0f5e192407286df0efe204c0b680a52c3a1e3494492a317020d9403040a58c9213a405247af80c617a43d740a58f161dfc2c286df102605b4373878d0caa195c2e18103014a292423b849f001a36546284eab87ee2e4a754c81d14e53a96131953e916f2e041ad88b697031b7c32986d70caa1d7435a8b812b691ebe36f86530dae19546a2875d0d6a2e04606965906b659ac3d74d178002111468b48b78dd21b5cb1188b69b1709841b14cfd86b20af2006c00d0c0e33f22d8c3f30b6135e607c892285570aacadf4479900253820c5c4791b16351c0c58d789d4714fc1bf4e3b9dde066471d4031851e00c274ec06b00d24afa748c32f25623a441cb4e9b8e6639fa74cd3b51cfd3a5e0b2816317111d4e20683d72bf6251c1cb46818ea61a02749c73331e13a463e4981d06cd3a2638392a4875b55ac3af41a7909e069a184c24f06124af41d64e5f90562eca6e0c8790ab12dce7718dc121d5175e2eb8b729ca31ccc4ca43578f060d5a6d6cdad2f5537ee66082b9198a227410c4cd79cbe4312596c7072f0d2696a8d812a8b131ff42c448e9872e57ec11b4195965a0654474463799ae2692242c01f0032007413d88e680db12148f78dfb00da18dc7284aa78e1a1cccb2697b48b171d342c5430d861a31fa552c511154e12fc5524e879d0a1f648e34e858fae1f548e04a7da7ae29f26edcddb1e5d089e0638227018939fe3af95850eb939ee293948c9caf0d240184b218fb22c82100c2011cae06247dd4e638eba1d7c70cc7310d7537ee70c806c94fb1e84a2294508493093c124915c815f02bc015417d9bf629f40c9817d1d11397e88f817b1d81140ec2b84a51066140a72ec7cb073936863ba8da0914321e44504e518306428270fc631181a39443ec8e1e9a933524aff4d5b9ab647cc3a6919a9cb71d7c64b4c3b98761f7461e4df79bee413272cd00b031a44e26ecc48926ee376272ad1110c6e443a729cec5219206047fc4e519fea1f547fd4e4f8e6e0c443ae4ddd8a4a16026eacdd51bb92cae6f28b2a9c8f09fc9b54a878ebe1d74249873108e11c863908a868b271f642c94e3184f2518259dcc1316760e9c5b74e2f93da5bfa55ac7c3264d265655a899517e938b6adc94e0999b3ffc764818d2251228622c87a50ab50b3666682cc911322244504e27831a3b92711c5970c91388663f86370c7a0b3270fc7d7203d0d2e1a582349c3b1b749d64e1b8e6a535c3ae434b869608f270cc63d0c7605e48714e15a7ae36ba708c0e71c21384e709819302fa3992709ce67030e4092708c1152f69383e34693ba9c1b3fbc75e819b2385382e81081991dcd38266749488832b06540c88e369be32fdc6f88b329b5700bc0168e54891b36acbd9848c92a314b42c185850f8e25426eacdd5031e5f126f4cde91ff11236246911886df0dbc82b4e03819e03747ba4dc99d563f7c0c69102973b160c2c287c708e12d1676c818d201d090687a9101048243da4a1c943173a2d1215bce0316650a9e15382b70de12ae655c8c0c99f314c419f810299d31dd43bc858498973b346e490d495f7) (q (ReplayFast.packedGroup 6 0x1fbc1f58401064223fc30184d10ba65abc1ea94270ea60d64ac484511942195c2c3865d18050c8639a89350642038c435cb4106311e2e3f68737198621cc1888321081d12562a385e90bba05cc24a8a1f121d12562ee81730a8e17a43f78cc3081a2b2424a88ff047d0c86190875e8a672c943ee8c3d14350c8619789f1113e39fa146c6490bba0a342c685c5064200ac5b58c0d0fde29ec5a9856d19490c863f78c96851b0a343f686490b42151c2f485dd293614cc399945926324cf44de86af069a12dca4083df0de2229c386870706421e2c43585c104c21d7a4ded45918a601dc0718e9a8a6719242ee858d0b8a02746cf881d1d522db42b68bde851b19242f485dd0fde171414681730fde29ec5a989bd0a661814652428d8bba05cc2a385e929360a741b2834d0862215c21682e12666516458c875d0ebe1e0c5a2840d1592561c130889f0aaa25741468ac298a7031405f8021012634225a2cab31d35127e24f8bef0c222f5250dca1b0c1618446374959805629c249ac7350959127e305860517c50a7665a849f0539004623180108c1b2d144ac46038c06314a303c93516bd180e3068c530c0e180a6a8c7a92ecd321ea4895d325452a663868a9892575f9cb1993cb06c5236e35d8756913721fc46d80288f6735445c9412192561d3409042d38172226c47194a10ea20b4a1bcc7b306f130f63028c8693ef310c4fb8c3c9be7024c378426984d229ca6f6ca771bd729c44118a72954f1ccc553986c9bc75424135923c9b9f1eb4a8444498c1611226c0c40510975d7438b82792a3a5ec442588a980ee09744544b4d84e653643b7893695d727340068aeb30ea2d32631d0df206e159c8764b798bba05ca25bc5b925e212da58acb7918c6088c58a45699b0215a46e74dd98aaa435a6e2c40b04ea10326c7c52530892a360918b6e8a672f7c302853302462db21d8d7f709650c2e127830b076119b633687d92f9d29365468a4d1b1d2d163088613178d2c963ee8b2492b32f8c3078bd28f1b25643c684648ba72d148a0453386ca174c88585328243194413981208ecb05a43b24dc3864a102a6d3d0ed1b2b1f64864400180023a8a242c00109091a0600086808a0700042814aa780022a9a25ec0010979045600081149aeb000470842a780020a9a6b7c0011b8532be0008cae89b3000426c408d800202326b6c0011add2ebe0008bae9a730004b6a4d1980023462698c0011ad90a8e00082a28c6b000431a4c958002325268bc0012e910b6600082d89a270004b6b4d07800260ea636c00118d9332e0008cca99df000468942a580020a9265ec0011979306e0008c1a93d700044f5437d80020df2619c0011865277600089dc908f0004423472d80021cb2192c00106490b6e00082da90930004424409f8002027a339c0010ce50e06000838090a7000442941df8002077a103c001040d3386000971899bb0004a674cdb800241621a7c001069d239e00088e6999b00049844cc780024caa466c001119932ae0009720919700044654ca780024a32649c0012ea91506000854090a300044284c8980025c6a37ac0010de9321600096b898fb0004ab442e580020b921bfc00106fd31e6000960298ef0004a5b4c7380025692628c00129d1313e00095768da700043694c4d8002566a5d9c0012ad92e06000925896af0004a9a4b1b80024b22581c00125012b2e00092c49533000494c46f180021bc23c8c0010f212a460b292e0951b2a346a34a8988c629ba481c3a7120529fe5e78829179929ee6728a7094b70004aed449594ea29dc5348a6314ce12545394a4b8dba1b943ab4a49826604c400e8075018128ce0e6903c937b09f44148beb17262db45ef83f7082a26f213ec629181a1e4c5f4877f177d059e0b3827c945b09c411f44958f261252259c021004e12cc43b4a1f886607b450f478d839a37f2285c50b12b119c6338878c943f0e2cb6689a29437324c3028c84943312bcc0449f7905231023b8c771019927464f6937c92eb08fcb668dda926b2d845b1875916d123febc088fe84d329641348a54922b29d4487cea914ed1a56386869510ae51923cccd9f02ca20745e083c50f2a1e6402d9477180123feb6680b101660d3400e8075025922de2118b0e90bf0b343ec84ce8f5f10742118b0284eb1c3413a830f19ba25223c6cc890c0a3262355d74f0d551e2eba796330f15161e6cf881d0b0d1e2e00083310f521fb4a4085c106c6046475193ca8f0b3a1474391f682bf04640af477f82ca0f123bbc36d02464c54825445788ae4272393c1650f291ba673390450982410a373ca912f911b7e36f8a9b0c0a2a8a36fc60b0c222a6236bc7810f1e10c421982eb07391a7e37e8c3f114d19c63058c728cdb19b479b81b9036a3c32336d47f229d142e28584648caf3b5c6fb81cd0366455232acb1b08322eca329c1b91bb515c66668571133d1936257982a8c530fdc5c845d386ca2af22b8c74f1a05155666381af036a40aa14eccb5053a35d463e902c8a6740dc73c817b2095142e0dd81cf1c763cba25fcacb1fb5127e0dd8d7487170e2c24f81c70376073c78a449f871633bc85281c31e750e2e24f84bf0716426a25fc1af03723c7224fccef22710d96b668365069911fe00096d5086111e6309861115110bc617884328743396476a439f855e) (ReplayFast.packedGroup 6 0x329a242c70d0fd612145d747f3958e1ecc1f88a588f672b1c527428b82d2148419684150f661fcc145484b895e233c39a8ce127651ff62c18ce90a4a6304a294799838e07048384747a17a070483145c782d2171c9b189928d57048c30e45d3908e32f42c2458798022cd41d38b6687a329ac1b2ca77061b209453942b1811e229a0c7d07b035244ba0a2c2e11ad904e61a688470ba5021685290d7031e064c7e28e8d108e04e200bc01730ea021209ccc4f06990216a2d8139133205cc0f28017028a4f5c04287c30a4a306a042d0a511fe39f40428605184e028457441458272516c9eb8be515aa33ec4cc81730fce2ef405081670b621c6c1588e8d028a1c2468342b18c0a4c1c5eb417f9bb2426486b88470619051667d8ad5177a2f943a38bf48273079400b945b0f421f9c20198472b8e4d240a2831b139633d4681884702710516201884a8273079418d89cb19ea30940a28d032786509c08b873f0d55005e15881e50f424f5ca7a8963267a37c41dd879902fe4c64b6395d702720c6c4e59315284e005a0bfc1e50fce0f541e883d30d120d940bf84cf0ffa211c2a3834d2f9a335c113813f05ca161c5eb4799a8b2375c937831b13961ad46ae91988a7f51eca8b87c318e50e163cc857b29350ac6a2d899902e61e845fb87e703ca36fc1588547108e14fc14e83571b4e0e14be687d921410e160da813f0fb240ca158cdbf0bde0adc0f2945b133205cc15890d721320c360dc89748563516c0b989991b7e17bc1c281e508124ccc99782b1069a13d4186438583ca1f143e18df107760d9465f9096856351643d08bf70fce4cccc63932f102e31cc49e8d39070a14dc29285290a7a369c42f812d08ee247c4da82ad056201f4c268c8b193a26046a78c5c8e8f1d1c0b3c5cf02cd2b0e3d085e503ba5d1a552cc730aea5e82551c0f928f529fe24481491085259e4b38aa30c122a5a53cc4931c1e1a346d1491d8f522472530c70d0909166e09387cb0b3513b65308f6d23be13b48ec4a6194c23d942758f6694c313bc5c14a2d8b0e41aa30ec61d1e21287e31c91e28c4f189c31191da8ed702c43b54a1b804a29f24edc709198d0bde21a885705ed0a8e38584a50e6a4ff464282a32bf9273655e948108c90aae07382aa937b108420a8b9692b30a440cc95bc8e7b1d0c39e92c2921f41d46829078911b441431d918c86f3048c1bc48038e7e629c92647b38f7e315235cc6050d711e66639938c8a2705a430484a30a250e7e9ef802b0c9104566ba8115073d1e2e20292551b011dfe3c985d926a51d4e02493e08d3f31cc09946898a4a1e84429465d826603ec64344398b9210e2317d4671be6031a2f1c5250f2115debc2805f0bba077663d8dd0834f2ec44128bb4816355f42cb93d70c5e19743d085eb100602c420193ff2afa07743d087ff0e2e1b6c40193d70aee36bc0599519034e16fcb35884f181a36c43eb86890b9e2fa20eec5eb03ba191a1abc37f077507763d085eb10061ffc36a93d727fe16842d1859703c2516c07094d703ba346ca40845b1032180c1cc41dd8bd61e843ff865d100602c420185a303c20384a6b93ff2afa213cb35807728b6475438b86dd0b2e07742a5910b06ae046c1cc85e307d200940118603084e10a4b698235005651645848b710b9e47748eb917918c2328a0eec5eb0f421ffc32e88030162100c2d181e101c2535c9ff957d109e59aca2d91d50b2e2d644cb8aab0c0607743e28b70816317ac3d087ff0db65024058462f977e36d43bf40b18cba165c2f587a10ffe1c5c40193d727fe55f43f385a10b4605cc3178c4f1a8a02c4059951900420074427845b025a333c5528bbe8c5f19742cb85eb0f421ffc38b93d72afa18bc34f8753177e1dfe0158bc48ea705cc050875317d200ac5f747538b9e1dfa34fcad900562b7a317c5eb0f421ffc38b957d1b6619742cb85eb27ae55f434f8c0d0e3e1e643c5862e8d3f19742cb957d10462e445ee8be916ea1a7a317cbbf10121d4c317479997462bac638462f8c5e2e6a3c5c1730b9e02843bfc1651d15069e6a28daf016654640d347538e3e208c4e68c228d87086c00f80b08d3f494c20e93f28cbb55f42cb89592afa37b206fd4090db6149c2de95f501e6276c06f4657833e065cbe3448b82a60534704427ba65217a4252848b0a0a535c94d86e10dca31b4bd2427784f609da2e9c5d31fb63bbc0e28fb48ba7174c77d81ab1f89174e0dc81af1dd9161e2b3856523b10c8614e944f07150a36304860b18d109f614683210c921f14999802b181a1e4cab8841112c624f40ba87ef04fa177c53d8a7f0f662efc3618b0c84fb161c3e2933312c600ac3f785e904fa29ea2c3c7c5266600ac0ba8a7f0c1e2f72190c7ef0642325a2a1d83314c205945d3432186421922285ce1d05ed12563e4839c88a31264545939486430a342ee85e90b4212543f785a30a8e14dc3c583210a86243c19b87ed0a8a114428582792eae0c5cc3e837f1a725b34453869f07fa016a285d75d0fde28b461088ff165a5abc2328dfd0b0e2f140da912688a30a342ee85e90b4212543f785a30a8e14dc3c583210a86243c1f5840f0b1229e49d986030f3222345f7877f17890c862a1890f0a8a14dc2a38c510f920cdc3f684511a4a0e1cbab92b72b8a0c84a33850a88a331443e483370fda)))) (q (q (ReplayFast.packedGroup 6 0x2e4c46387e9097215640888709154e1fbc49e8741280a375c0a288030bca5202401c1e510060d320a2c709028a1d72401c1e50ac2442ca4d95d310be29623f7c5eb0ab104462ac85eb1726044400b882f172115665c988c7127a158425c8b5514b2048c3d0855930d22e444178017312605cc5c48e970b9e40d22b7cb930fde232c46385610ade22ec5c2874110261f04401827d07622864326847301765e9a2b7c8c7119622ec30784e70ac224f43a088130f822e3c9568b5508c6048c2b7892715fe22f434d8b8d0e0e1d5a2b7c7b111ee15bc2c680fe91972e4c0b98b351712231c49e88cb0b9a22ec4688b5514b216342b648d18ac224f43248b5514b2545c302812302ca40da465c56116b6297c5d481230b9e0594302856d206e1634a8b8648918f501c5c34559a216526c0998131109a15642ab802500fa522a45dcaeb1715191667b86450da64b5245ac1650ba227a20cacda9032a073c9e748b387de50a2452c41d1725145e0c1912e898b131428b81050271228e21994f091431dd4b87489b98fa248a445c2551ab10136026911f223a187c891469d8f96325214bc46d0d39005607c833718a20a5c00a812d00ea510200cc7eb2ed25b24a0485270f22025c00c43c7865a0f1a07fc5dd0c81006600c80fe910700644da44858032121213bc01904ed220600c889a90ff006472743b180320ec234ac0190d2909f600c827c89670064259487d803232e243dc019114121e600c8dc090ef00646b4431180320c4218bc019062d110e00c844290b700644f5429780320a5a234c01908d11d4e00c96f08ceb006433a451b8032146a373c01911f51aae00c88ec8c670064473461d803223622d4c01911a1005600c80148b4b006446545678032231a281c019116513de00c88a488c30064b5542c380320b0a220c01911450dbe00c888a8697006422042a38032220a12ec0191101078e00c887e82d7006443e40df803221ea061c01910f1029e00c887680530064014408180320202035cc492359019e1d08de906e20dba032cc49236101363138a1f23bd01262eb88ba808f011c20087330e161d743ab8265009203a499e831880931c2c399875d0eae0994023840129de4c64adc842907aa548cbf381310699011e7498331309e1ccca77870b008e5664be183e706965f9c49586ef27962c941b1825d063257c42a98756808f006498c87a90e161ccc3f48cab116a011c3e08cee808f00643f487330e160f7c37884a719560cc4c2794ef0f521184023976513d60c5422080f31a165bac6e3404780321c2cbf393cb25460d8c079825d00520c64108807911b5006e15185028033029c02680490032160c0338065008e078c00d806b1322285a035c60f0bf6284200dc065008e019c4b981e3009a012400c85830b52076c50b801b1421011e00c80470092216c1a686430bba4f0a025ce79037a392200dc01900ce0194026804700925c0c30e85671f2218cc0f091428033012ca05806700ca006c00c8047009205c40f0834c8097216c0238049069a4f0c0359269003600640248047069a05bc1e193c3009601340618baf295600ac50e8a1302d61aac4dd40c380ca01ac0248047069a4f0c2d28019015a13dc2a3854b01be1d4c4f780c3073113de0358973003600640248047069a05bc1e193c300ca02b40258d3b0dce178451d816a80d70124023834d2786019c03584f68b4b019c023804900d628244fa834d2786281427bc5a5295613da502c049008e28244fa834d2786012c5028a0d0bc2282a506c9730092011c50489f5069a4f0c00c804b140a01940568d3b01be282e4148a0a93eb012c502806700ca078c31f882310522834505802b295e19e24f7c047009a14044b98a41142a176401e498d839240da402c1df254516a602680492286412c8a785a927251b9e4b9801b003205bc0238049151e1b9c232818d07aa57aa400d14f1c4e4072159c1b51e61012e15989ef00950ace399804b12e6011c024931910b60acc61393c307aa229c1ff87f7080e26342dc8a988567216c023801b003201240b7834c809727d400d804b003205bc61e40698e661bc2025d4e500964b749e1404b8096019c03281e1008e0124159404b80ce1c24025804900d20f044028337073a1dd461e83d5100130f6032806703c2309e02380490699308e20283e6900b019c03281e1008e012442b834d0e121f9c9e183df07aa1bc42dc88049803423c0de8f98976b0b6421a4baf8f8a109c5d749fd8b9a1fe23b2c5cd0ec927be4fe881d13dd2ec61358da48a171cdc2854baf866e4f223a9c5970ea5216e032885a8f4b55eca4485570b021e9410440ff81fe354c0b7403d807a486a5d3cd9917892e6e30987dd18cd2e0e3098609193104febe6813f036a06a4864469d8d221264985825b0f8e1cecc118525316e0544040850101761a7259ac82b17292cb65398eab18252c9635897fc961333dc17d831895d720ac5c94ae990562db2419c4a5106526d63d488a50f2120ce38c86f0874f2cbc5b083a717bd191667b96ea899720cc26543458bba0d1222ec1b91de50d163f987eb2ed2200ca2c986308ee272c5f083450c8a00ac607933326321dd43c087c506ae2cec22e4645936a19124e5c5bf0b7a1b8cc5349b58c56102c2b4445d8fe611748de47f3958e1fcc53a48ff8e66) (ReplayFast.packedGroup 6 0x1e8c0f2821d03fe1aa210ed44509720872092c1250a220794354c7a32d62201c6b84511824a12e43d181ff288a08760f297a901623582092c7a10ffe1c2409285112d620f5410e80a1288a2b5c56c8adb0d52208c8a9888f15bd14463d1821d013601741268a570a210496092945b02e5049610e80a121465d1c092421d89721e8c364821d119a235a49cc7a3023600942958a7c91af3a7c0d18751228d2336a8c979f1d6e1d4476e46c380f201dc0748e6281675ebc059986d0ebe01e403b8e18843b12e43d19445043a1e8ca228b3715b208145ff421d8d865464b7b821d1d4d1b0e74f86c321f91e8e3d180b10c8123260ba842c8f471ea43ff870913f21ea43ff87090f4622c600b87208f471ea43ff87090db61b543d194450e42204ca2c87810d6a35742dd8a212452189491146ff92f61bfa433c7a906fe3492425c0c50e6a2c6a164d18523460b247c247658e0212843b240db8c72036a2b7c7cb0add012630a8048903f1fac4254345b1260d122e3c4150b8d047608e8a2c8ffb0db45b847af9b3e2fb2000c55100011cee6d48bb68d2318545bf459b90c6345a29fce97136d14263f4853e8917056c245432b8fda0caa236c5250b350a5e348930b04b611b414b858307221cec28482eb046a1f1c9b4807511911ace2e886b28f33010c68743ef87de262a333c6f51835195600e88cc834f069c4108e5e811b518404645938cea1902299c525045d135e3d7865484030804625448f8a6619c21ffc16502c62e8a1fdc3fb20f6435c0df91e887f71e6486681cd20550fde0e681cf1e090fce56283fb1046207c59c83f915e50dce1b983f707e62bc21b9cacd07fe2eb21b8c12b026214c407d88528647094c6b3424ba97e22c202ec05d0496313c129c7ed0fd63a5a125c05d1ace313a065c5970ff9017602e94490195091616f9302819701740658d670489032e065805d16fa09164238176824b058c4c340cba89201764cb824d00ba091c0e08faf030239da02ec24d01c2078412681e5026a09340a690351f863a2c06580ed0496049443388d702b62dcc0ac8b590332312c02e824506e1092e126815b16e605345039034848b01ec12782450496094c85b90ad215243c4333832280bb185402e859286e304d4126814d206a3f0c74580cb01da056c5b9802d091e122487243238552348419197e730d224e2123c0e1193d051ebdf92888197026c0828371048e032c0a34371820a026c0c0824d01c20db4b7b81e1251205345ac903506e60dc48568b1d05d625da0a3c36d0302359c082809b049a091c0a38b73132e072c4bf81cf206a2c7450295170af20e145ac85010f522aba0a3c105013606045058615048e00fc1268a09141a135c0a3903489af041404d824d028600bc0a68a0523aa2d6469484d71423093c6f04a0d848e2c740e790ee941707941264a098ac20db409195172069281e2b290ee828f072c87740ef81ca35fc07740db828e036c55643e1aabe0f82502d53100ee4a224fac0f90cc527be14780708f4b14943d249eb8c9229aa4ddc38f072a077a4dad00b1f8a06fc7d84973a3d241c40e58f7092570b7cb9348f7a39e072c7b146ff83ca1bfc535829d108e23dc4d142a181ba0a8409196fe91f73ea40c08e7091ef313c1c548ed83ca0e2a37fc7ed0fd61bfa473cd370ee31dc40e281c11e0d1dc678e81cb20591dbe5fd8423083a10845858b8b29fa2d9237fc9991aad1436aeb850d0a4a1bfc16287c30fd229ac3b787710dea109c0f283bb1be222541ee88e7091a5a2c04498292f9d239e42381df0b0922566ea8847027d1dc63b7850d14d6005c37f82c50fd226640b98895064a079460e87710109225650386fe8ee342646ec81b9108e3c6cb45823e8edf1434a408a6b0a4a005c37f82c50f861fa40f2876f0dea109c1e983bb1be204fc42384cf1b6217c47288c4c8edf370c216450da7be1fa43e198630a1a14945fb8a6b002e1bfc16281e5102e1dbc3b8823f284e22542168207183a229cbed8769091a15143ec8df8912b1bd421383bb1be212323b8c76f14d6005c3e1881703ca1fa4c31850d0a4a1bfc16288950dea109c1ea83bb1be2133a3b7ca6b002e1f0c40b86ff058a1dbc3b88895885a081c2054771b0e61dbe2928d7f199601d4a0596cd0f86205c0f2876f0dea109c30e8df126fe5f3a3b7cd7f01ce502cb668a6b002e1f0c40b81e50fd2618c28686ff058a10b41038c1d114e35e41c8817f1bb60714688450d8a4a211c286476d98722fe23b4cd3908591d8e6158be48dff1bfc3e1940726662c5a37fc74514d6005c4ca46798126170a300cd1514e115ae309860f153512762ab855b0a4e17c216bc2d70246183c231877085a333943d08a730ad617ac532849d1a0229cc4d3860128b219e453782d114cd180653289a70c0229a4c4985fd14d51806300867914cd05ae217816b2f0914d629a802888331064251860902d21bfc3b687630ed21dbc44a48db8e7e333246cca8914c9114e229827684335d7410c45b38c0a16ca468c2972b95201e9eb97a9100e1e8405887e711a235bc0a9811b0f02286a468d7a9016251146b048cb9b6a2f1213dc27b0c05231ea4d94912af522f6bf391d4915309e4bd8975d1152086245dc4a5013d200e70591f88fdf05949fb456f8b0a1e3c72e45598c0a318a088c56f172a)) (q (ReplayFast.packedGroup 6 0x432409d80c903ca185412786b72c0e439c74690ed1b4e00b470246b7abde43bc2e885cf17851ace81486850d66182c81b46b3982a305c3ec85d12066581c81a46af82ca5e14342c7af17dd02c6058868489db1dc40e681cf038e3bf2243c2892bfd0e6e3e5952d07350dd6218935108650aeea058e7a843f3c940e59034821b078407097a92dee11840f2858523aa516474d8471043e581c24381ff14ae046c07a80b113962ad4011854b0056124408684dd16d602243fe84ed02ca20dc863421f83ca19042f591d503c25ea4b7b94591d361af42c286af01c2118410f82bb03fe295c4c081c11539087e8ea81e12f525bdca2c8e9b0d7a1614070847103ca30341ba8963043d11c6a2c93df1901087ea2c821f1b1e2ad4238802528f50dd62058ac70f090aeea2c8e9b0d7a2aac15d840b2756258caeb813106e91a5e5a586050c122d249ef8b42890f5bdcbd491d528b23a6c35e84612c0e17b424393d701662efa243d7a903c24754b7b94591d361af423096070bda03840f285850b2e018464084910a92121c34b8b6b0ffa13b45e6469792c61f1400c8172890f272c2438b59132e540435a46858bd624e233bcc2102262b1a318c803200a066c767458b9df6066c7cd4585adee0f0226ac6d5191d121e2058ac704010dd633b8a9d0e960dd222acf530ea23dd215dc631090e06646ad421982e65c440478d1e81df0534077937f134903be1c895ba81531d7c3574089996214042768bc8807709e404483e7067e0cdc3c7877b0c3a5f0cacc86b302265bdcbd480ef00761c64054885b09aa0aec01488572dce086422a868519e100ee08980e50d664a2413c808907ce1dec3c181e102b603bca8e872d0f1e0cdc19f947b0b0a5ea43f68c4f2f862c0c30e9599015a00842ad845b0e26227415d885725965ad401d86af0d2e140430186b5264613b470f858b238243140c18a7a8b171adc2c587d5162a45aa35bcf6f039641ba077c27901120f9c3bd81130fda5f0c3c18b0301ca07840ad93248113044c072827903ca07840ad89b92d8603fc07281e102b603bc37e989501125d3c43d82188d6b2abc3048cb08d67044ca8f946d011262543c7833f02e24e9c0f246afa44e19dc6064219adee086228bce3f1de206647b0432ba38a418c0e58f60822709e4089987d0656325a089c27930fa331466095c92e861acc3c187810f861f041f393150226145c40794868a2f4c8caf486b50a2e14146ae821f0cee2a740e5874b1f2d087e6068bdd043e2f3228bc1e500561abc31f85bb1aba2f745e68be90eb23012089c27930fa1accae487c10d6a5d0c3e1832b0d6e044c6ae86fd0a2e19242a3802b19a229c235bc80f2dd619244ca41138d665d0c13c878307ce1f0c98a87c1264661f466295c90226510432b8077004e37ea359ccc11025195ea20942700f22e82089c6b51aba044a203c4070cae229a2abc7472389145e13c987d065626521b0c36106d20cbcb7543f38ae6101a034c7e900d10c0e4778abc856b19b45fb4287850e166a0f4ca4d010a04e40bc8516824b0664527406183ca155c0ad91d50d8a0ad42cb806113ae4ccc3ff40618d8a0ad4030801900be325a030c55714a207a409285570b2e056c8ea86c5056a0c0c1f986b702e60f5435b862b02c213743cf9289091e0e6c1cc8d7b177201846178c3b18862cfc62087490f622ddc29086b28d6f123c4cb43f38056205ca408d712fd6258c5b88b5883d304942ab85a10b2e056c8ea86c5056a0c0c1f993330056204c37197a5281207a40b9989512c6330461097eb16d61ff470643f3824a155c2cb815b23aa1b144478807281610bcb6492690d6e6254662862b07e622c45cd88cd121e072c7ba8a2f1c8123365dc860f183d22c61cc8d7b23e21d4461d488f8aae165c0ad91d50d8a275c3ffd4090ffd201e2ab8303056a1b142cb85a1024a07a40ad880724fa1372403d895091e0e641b9c06113ed07a60ad91d503d21fb41f386dd0dca387449082791026341c1f9820083d3056c8ea87ff26664cbc015881303d22c9c5ba97a521ae435486890cf09d620da092c5570b2e056c8ea86c5056a0c0c3d4855d00321e1c0928173100e4ccc997802b10261b5437286e30e82545444788052512039415f83730401223e0ad91d514a2103404c82bd041a030a403c15b23aa1ffa092c557056a1ea400c859702b6475436281250fff07843cfc0e501c2137464b89d72ec2180c1cc8767974e2f0a092c7a90aba1e1c2ab82b5003216842cb815b0d8a0c0c999802b102e51644b196f703c2303418e97bf0ea6201420084e316b21f5c092816517d11b162ab80b103c91aa647b90648ab305942ac44ad886610c43a1980d073a177c256469984fa191a349c6930c161844570469395de181457345df85d65a8a28ecabb14d510e610290fa802717bc53a85e900250fd64158a72879b09bc1fa85f902d21b1421c83cd10761d9c4a6879e8a231f643aa43778bbe0dda00dc70b003508764c88a6a83471a64ba98692824b43c47e3819b1d1d02ce0598717259902ce09281db03b212e43d185112f0238540d1851d0ea202cc10e8bf48167511438480b28a2304940ed81d90f46511410e8ad516662fc4050820528b62f942e781651d4e48cc745421d8162192a092c1250baa08743d087ff0e1222c40588648843b) (q (ReplayFast.packedGroup 6 0x7ce19881170ebe07cc0978e1d07ce275ca728b19127e01a4383828483e701fc03b81f3113d0a163d48331069e4c54324984f0d66009c00f92852506264432b8c5b114d04be08b875f06621ea4559812f02ae14ec0f98077050a4a0c74d4285825e151c32386ae83e7020428d8d8a825f045c55983311c3a4adc3af87a90fda4a8c44f815d010204bcb5f837e825f045c70e92b70fda04bc28e8866825f0cc408b875f113e5bac951411783e6045c2a394e50c8e38b432381f3022e055c19883b729ca0bec51f8a8b29c21cccc278a990631045e1988649025e18b453581172f860f9c38a82852bf9045e32494e529c21924097862d03e629ac08c811706620edc3d4984f127e0d3c0968d512e4e0aac203412f8c9207cc19883b729ca1b2c0238733127e17c46a893070d2a0d7409782cf13220ad2167c331076e038ca918d87256d07ce19892a3076e1ea40f98733309e24fc1f983bf18165f9c499870d059e1d5c94186ba87e70cc495183b72f865f9c1df41f386620da4a7281f307ce09fc155823f122907ce198836925460edca7287a907e6519495b97772fce0c643778a4b03e60aac0718669077e16a43628a3f088215742ee97610c06119448a43f38d960fcc19892a3076e1ea43f6852506fd0fce19892a3076e1ea43f686cb07e60dfc28ec5370c8d0dfe1bf96ea87e71b2c19892a32fb60e8c1b483b70a3a1b0c33083f28a3b0a4c28e466186624a8c0ae87ed077e14dc433451d86620da4a72866108ca1472365d4e50d8b1924a7046c3919e317c535866108c91ade5468be08d67085c6a842cf86621ea454c834b041a4994bb242c7859e3d3c1638f5c8d5f5394a70414b86620f9c95b97db02961bf22f6c2850051162e1da8e5c876f098c36543b5876a0edc040458582ca02122b4d4d30e4110e621c8b9702e6206c84c4517967a2fbc5fd85f902ca076c0f283eb0a2e15a45e28795182e10140b990a48ad34f5ca70451787d62b7c2078db70a1717e43f794f9246910e659e926f2eba300cc508adf04360fe421c43ef83ca26421bac3172efd0d3e292885285db1b6c43f40cb8bba1fac2cb92bb01961e944248642859710b440c42a18dea0ec4441428d8fda104a107d459156d043e42a810e81df0534077814d02b2054c0ad813500f6083c7258e751cda38e401781e50c2a39cc73c87d9038e39c407a8e6b049e03743a889ed04931224b7f860f272d083e0e081bf041e079207ad39d01ea548a107c04102b2054c0ad813500f618547728e611dbe3b147248ed5005e12243ec820f2a463ae412782a0841f336409a807b051203d475c824f01ba1d449bc40f5acfe0b84386834e81df06f40e28e7881930ce4c3f40b1a3aa5ea40f296f703c2118405880c901de17ac07a410d9afa1d4455f40f5a7ae5114059884f0bda2efa077c0c92afa0792064c0b1021a078407097a92dee11842c291d5192e03d40648e1b01de03dc5e7811b81722c3a07bc0f701722c4c40e8b1081ef2f4c40e8bd081df47542c297a92dee0784070810d0162118407a80f72c0e325c70e875f0d4a142c43f82ed19861c1c2c48e7f06ea308499d80ef046615a42c18b3b1b2e027207bd1d503c25ea4b7b8461021a02c42c280f5023603dc0cf8c9701c207943208e1b041e165c207860d0c6103de8ea81e1021a5ea4b7b84610162325c4eb80e11c36083c20780f71005083e64b91d51c3a1d7cbd496f708c26204bbf87310aa6018208dc0c903ca325c0708e1b02363b7477384ef03432f4c6c88bd08237038470d864113ae57bc2cb860d00c210bc76f8ae3146220da064cc9701c2079406489130236391470d8e490b2e183208dcc9713ae386c2c580f78c1a4d6434286090c162f4a064c0e10192079430a960701ee046c71b8e431c8a38f401784890fb2093c4e8411b81c2581c07b81e5156e032430a81d9005a046c0d087d90492103c10782891eaa3dfc127848913da4de2124c2490cee3bca124c7d9005a06647a98f75049e12244e8420f992e038470d8e1d13ae102c2078589275662043618d65278e083c053828d0d09068677b8f81033206047bb93ab1e45046e64b8e1b1c3a1044352813b0fb23bdc0cc8f77081e6204bbf87311eb2251c08d413b916e305208dc8eb196e203458940f78292050477b40f5992e387407080c91b5603d477885171ea238fc7b381810336102c2078f191ed60f5414498812efe330cb038f630e623da44a3848902861e647a140f581ea3b140e281cf1d023afc9d586771d7903d664b89d7156e032407a95ef01ee046c7fb84c30ecd046e07b8b591c3a1d7c0cc819b1c1a465420793ab31025dfc66191cd0e620b2c2a991d1160903de8ee819b1fe503d60f286152c0e03dc07a91df1fe607140e781992186472c9d591be81ef28ac8cb8fe3039e06648c893ab231d03d601f8dab01ea103c61091c11fde4714244814309de4e5c12182492bfe45ca07acdab1c3a1d7c144987d31025dfc6618731128e154c07a80f7038a13bc9c290c12756472207bcff9239e06049d590c881eb073c7fc91e322f612240a1879881635ea40f280b1023603dc07a8a5703fe041408681e12dee11842c291d50d5e325c4eb85c30d661a1464b8e1d03b204ec61f8b3d182e17441f781a1172e21a41f38907081e4b849ee8bd2827701044eb860b2172) (ReplayFast.packedGroup 6 0x429228ac5b10ed61f9c5f28b890a2a2b4c38b840514d2140c0f285e117de61441dd8cb10a4622542fe88a911b62f222f0c76b17d620945f24523877632c489145158ed62fac5f28dbd0ed62f9c5f585b117122f9428a8cb116c60c9c4178be90a4619fc1f594d28a2b24fc28a45238d36148c3dc8be88b632fac1e1876b0b622f945348bef03ca05cc29f85030bfe42922d8c5b10b671dacc6a8be48b630f0c3b5973f077632c4534850303ca05cc29f909686f74c6c1bd93b68b3b020c606451581062fa2289c64713ae164c54542d185a2298a0b3c5b102ce0bfc38d875c8a1f05943058e8c8a0f18443058bd48a0b2e4c5b682fd180d140e0ed8be4897b099cb7544939706315c3058c6a84b7008c00e84bc804f1d7c249868d04b65cd473f80270d0d12f663e80a687cb1fb41f28435066e0f9c36e86e50dde2c6c28243e587ca352c37286ef0a090f3e4eb8e1d0e1201a21cfc08314e10dce3dd8010868b10740b483ce865b081c06542d5a84e0172169c5d102ca50844f442c98bd2632a0d1c131026601ec0128023046a068a145c79706521ae2110d7a92dee1af2059d3d714c5020e0598745010620bc3b587210243005c53540b3810604840598adb0e2e3234539850f25b62fdc0f285fd044102ce090808314e602cc5fb81e50bfa1454110c1db229102ce53980b317d6323430485cf0fde4b5c97540b394e6178405985e7178104860908beb28b6020a090c1210c1618145e78c1527be2f7a090c12101061d145e78b9305164f5c5e084a10592305438f88a505a62f7c110883b2966255c5b687b5128a301a169c5b324c24bba164d3d7178212840b4817527be5b1c1cf8b6d17be10440ec8123293216ca145c1690e422fdc9ef932f2d8e2f7c3e284110a422db4196812320fe21bc47894ca824304843f185a701061d145e78c0728b21c8460a878b27ae1c7c56d88cb0df2128414582fd128a2ae418d8b0f17be372c3db8de285170a2c60a412181061d1409089630e4230549eb88cb1bd617ac0594121979e1c740418121267a4f5c04e88cb05172db4936895325f608863f78a7282432c3c2d38b6d0cf6020c3a2841f0446048439084350f162ae418d91a282431d14997877529ea2ae418d916f303649e48dc92e51561020e3a28c97132a020c414812105162db41648bcf27be5164b63839f17be301c99e951702462c3c25e82230442181482b981b24ee424c3a6905e8593020c414828b16da1d144ca8c9709ce0b24983940706e61ce45878221180e02e430482231c46195c6c7951511c23d3a164c08310522f7c3a28c970056139c1458b6d02422654091860f267a192458795170172141a145c1210e8a258c64b412181061bdc4148745132a325c090893d02ea1f1458782c9041f52d44094121810620a45c98745132a325c5b6812100562f7c1078bcf051608840ebc60503ad0a2e3a292691329083e30781d701fe2d4a0ebc7bf0fbe0a2c3f885a88243020c4148b6d0dee1f7c3a28995192e4c1c9ef95d7280e0dcc38d8739179e10445878221180e128c139812081071d144ca8c9701060d141108745192e020c9ef8c1317a2501c58880b9260e1ce460486a32bae10440eb92ad12c62dbc4a082d5124e1d4447294a083af083c460890d0a25020e3a28995192e00ac5f08083265e05d41cf8c130f56075c35b9517267a2dbc95687e501fe088430285a90fa2423a041c745192e5164041420f84e60b4a0ebc745132a325c10780832d8e0e7c21684bd03ae0882041cc1318121d1464b802b132a03fc5e8874517c2325c01589950442020c3fc41d78a061d144ca8c9718261adc5f08b6f162218140eb8bd128b20e7c60495170d46088c849981b20ad075e2818b1116de107c5f086050a421adc05c84a303ae059467245038e8a4cf464b44bda65e1e04b63873f2aa2140caf494d6868b032c1038ddf068908863a28b5317d9032e29682210d2a554406542218a5a1fac2ce80cb2aa249349ef843506be286411086490a8a12f2110c59d0a5a032caa893df086a19341d187432896234411096f71cfd088611097a90d6651bc91d8c968443088431f986281975d4406546b3a57618fc4a846af81c25c44614459d8bba388c1b9852d26b2493cbb4955b2dee5ea45ce82a30b3a1e8c4eb8c968b3b167c058859d0546275c5384643a0ca446c0da91ce86e7190c1b982210c82178455b4373aea2388c2cf863f30c6269c357874506e61e8c05846af81662ada321c5dd25762a8cb5286428d2b2a8cb5286488cc31f2c66d46578b2e00aa2d4c32d082a148444c85b30a4262622b1d5e92c090b265f58b9308322f3a163c2c705910a7e14f88e7131a3c9a08ec11d20d641b42b190668aeb06e484b41ab83563cb40d78f6c835706ac0e291228a3b07040e28f0e8a370cc492f44d59eda06f48364441adbe546400f94971909101e39b875b2e5a3a2426a42bf8dca1b5467e82be87e7057451f43b78aea1a721dac3831509004e00985f080cb019488a434f995625a437842cf836a399215ac5cf094217e42d7890b11e620bc5b58a5315c90a160ed888683ef07dc2e141f3a4de628410b415fb11e34320a5c1e5089104be5509148822f04bc0f9807500fa045c70e814b02be0ed495b885703e604bc08b807b00fa539473f94590d8907ce0f9812f0d95))))) (q (q (q (ReplayFast.packedGroup 6 0x80ea7283c883fb1dac5fd41a58ed60792059c0b3182a0a14a7281a50ed62fdc008945b03ca05cc1ff8636834b0a1498c95b929ca0f3c3b58cf72bb20484a2d83012a462a540b9834c8167202414287a901660044a2d876b17ee2fac34894e51726337c2f78bc08167048456d401180220484522401181660044a2d876b0fce08145358a6914ce293c53b8689064a280c52a93d70b8e298a059c30d03f901aea2d82051661019672a80650c4601aa008c76b28b629a41028a4f0166104453587a3312e171452c81a526c229bc3dd8a730b1e0044532873f245a111a059d45b14d2080c1cf826f0ed602cc535426f84de1dac1028a4f0f5229ac488883b26be17dc53b93490e660fac201922d14b20f1c52a426f824229141028a4f04de09ac52c8a03148e100ca1642038ed629ac10183030bee20ec059d40d01650c0ea2d8a688407516c1018a68860304843b58b088407080c0b08205149e541418142038ed629aca2d820327ae2882101c20314ee14843b58a6b0be616b4488935f121a04841028a59149e29143d4826f13260f2c52a83eb08564d245238a710e461be45a693f514c5080e1808a470406081452794e514e10c062148a76840714843b58a6b0be616b4486830102421d14162831b0c021c8c2b08427040a293c52a8a450806197409186f904d6571c695893714c50486c3a820308721dac0f2812128b6081459884c9165e17cc2d842c18e7e20ca142c20516710486c3a844502421deca2d828529ea05ca142c1210ef653acc3a81210ef61e0c3c7834f08721dac0f2945b080a0b042868303040a0a145984303a8b614fa160c4050ed60794a2d8303055a0b0419c88ef214a44548a4875116e90ce618184f50ed60794a2d833b293e1412181c76b03ca0c0c19d89a307f20ce40f6434f8fce174a19dc43308620ce625d83390676078a181d45b0ed60c0a160c4050ed6079438b945b055a4ecc27c41218d121dac1e8987508721dac0f2834f0a62516c3f387a102121e443e38259058232c46f8809d0b96182c22483c322a205cc89c85ef080a105c09042c18ed60eec21c81e528b6448c477873505821014a36850b0242333420bc43524f21e9a160c3bb08620b0488d434f8fce1e84084809d0fce1e840849875034a1dac12c843903ca0eeca2d834f224623bc3058a6102e2142c20b434f88721dac0f2871728b61f9c6588df10c16172c22483c322a2557c89c8857069d142e13c8c228a0b07b429f88a289f323bc2d844c98ed60814599447b8b6a1b9a223c41514a90b0610282c0888b081452742b7856e29aa21cc76b040a28d2160c2c107910fe64de8a368793081459e43c38842081458f409f886a027c218436583ca087212dc25b04ed0b0620e8b22856b49cc2f683e883a3230c09185fb02c6076c0e8429b865210741e442598ed61c82102c0af0ed609645fb8c1514e607940ed85ff010630341028bcf0e56516c5f585b10b9605940a584a30bea0f0c8a8974f121a20ec4ab85f724da104409d8b6d0a0a1cdc4ed827f10e613e41a587fb17022f7a102c0af04b21dac5fb8c1514e607940418c0d0bfe076c3f384131782516c5f585b11b02081456d42958bf217fc5f7428b935e2fd212cc259015e4b742ce42598ed60794057825917d629cc0b28dd7263252041428bf684b302bc2ce420587f2142a0fec76b14d506963b583d082431c5c160840504f217bcbd841098f96178a057d45b0ed602bc535876b015e4f5c12c83eb02420a2c0b282b506ca10145de8bfb15aa27644ea8bf10b9e128430580a10e0a08142d7890d12224e7c46e889110da538c264829b052a069408481fc86cb02bc145834127ae04846df81730b8a0d9215ac0af05164f5c09094450b8a0ad40b983658ed62ef45fd8b8b0ede128430586c0856b51142e2870f0ed602bc145816506824f5c12c81210f421f9c2028bbd17f62b5425087ad0c16028438285af121a20ec46e895729f65424411844516162fd423d87372e9e341c287428b8ed602bc5f2425982421dac2b441458ed6079453587e71a0e05143058bfa828b16142328cab12c104863b58121015f020c05783650682096496e95b914d20a2c676834106ca0964adc876b03ca534c39992dd015e17e414583bb26320514a4081ab21910a2e49f893d14ce291c3d8828b14b1096653880af856a09642fd85fd0bf202bc0ed876b03ca0d041b284390776111c89085e518b1111e6588447155d0ad612c85fb0bfa17e41b282b50bca2f54adc85b2856b1b242d987a1088e60545e34259815e076c3b581e506820d948a882590bca16c212cc1db0ed607942f285ef0a2a145c20289630a4609644b1816107aa5e04aeb93191d42028415a451783b61dac0f2975b1bae0eec891808316e114562f785e51776059485285152eb60eec59591228a2b0f5498c8083177d02be0ed876b03ca0d041b287e70b8a172c2ea861b098a02bc3d082c128b6148c28a974f084e53bc52d870f2f1e4b6429940af8ed607943f384c502e61dac0f287a10d92145c00c8917158660543bb87c5015e2daa28bc7a1281660545dc44398f42296cc2a8cdd0a4e31121b2c3650b8a1e84348436588721dac412836503b607942f08bee88731dac412836503b607941a085a702ca1dac28b84388bc317949159151095e197a2d8c1730a7e) (ReplayFast.packedGroup 6 0x57a41e697a908e1123e3e287c32a2e0b5c21480130f8a1f0404183cd16d63fa419d812301062d4c30294c5206d0f36041822285af4cf404196c700261f143e09319044509c6303891b080a2da45af8b6d16c627f45ae422396d62c3460282d7179900e627a931904e22fdc01c84f500261f143e0877508520f343f48b6517e62c2c16b8bcb08262ef409182230e66123c1b8807d00f65f9c73f448f95aa347473480a114d50f363e287c10f86525411e823b003e008c03b807b19ee524c09680bf0cd909c627a80130f8a1f043e1877504e210a41e6981b24ea1d7a01cc03904e10fd61fa83d0807300e427a87331532004c3e287c10f861dd4214848f079b17ec1e68b6d180e2c3c091822320ae1424a4d888c879b17ec415858f080a0f2c201859f0446415ca4d918c807313d43998a9900261f143e087c30fd209c42148b0b16ca2fcc16b8bcb14c24f7405f80388027004c3e183cd0d9e17521e6c0130f8a1f043e187e9079a204456885d50e1a2a64205862f245e123c5838b6117b62f1c11180b91e9e3d1c2758f48891f606c93a98ae88171c34b268b1b06f50f363e193190ba90bfe2e3942707d1004e3e1933d0baa1ccc3e287c116c22f6c583826b05fe107c00942ff8f821f0c5ed933d160e1ca41358651078e1c0c3ef83cd17ae299c5ef87c516c21e043998047177220f43bf8bc712962ec4482869917aa126c2b185c280272f7c5b083a7165e0c9c48180130d4e1a6c17f96d917b10f363e18db90f860f1a1ccc3350d990b5e111872905ad04a6012801d0252234a03cd71301c203a4072807700f2152c2a3853b09ba0e6404185ad177e51645a243998732020c1e6860d28b22d14c6985d4879b49342388e1b091d0f0e5de840b10422f12191c5c907990c862228083181a17742f485c528b2172c1cf85d50bae174c2b6975b02ea18a41e183230ff20c822b6c0830676020c5b585d5073e30342e28b5304fa15b411096f7290e18148f345d78baa0fac2e945d581062f722e9c0830676020c606879316a62efc38082d28b97052c13742b383960aca2e3c27f28cd124e0d284930c12364a2e0c2a90635057624c815d010116ceaef81a88b6318e453545af886219cc21a418f8aaa063c86b45358fd614d4441428185020262009c7290f7a5df2008c0110025124e0088492834300440d045ad80221d9a2cfc0110d6d123e008848e8b3b004472d456b802219da24ec0110939069e00881a68ad300443b64049802201222a1c0110f6514ce00887f28a63004459d45238022371228bc011165914560088c3e8a1f0044338450b80222452282c0111285140e0088c2089f3004456344f580222652271c0111651136e0088d82899300442eb44c58022316a25dc011159100d60088034806f004401b447d802211f2250c0111a5d0ebe00883ae88f3004427143e380220f8a224c01127550f5e00883d6888f004442e405b8022016a222c011192d10e6008982e882f00449e0440d80221032207c01115b9102e0088bc2881300444f9440580222dba201c01116210ffe0088bf887a3004453a43cf8022260a1e5c01118110f260088b94878f00445f043c3802231921bbc011182d0d3e0088c4286770044607433980222bda191c01119210c860088ca8863700442074313802230b2186c01115d90b3e0088ace835300442f840eb81d606a40d782ce835339e40d48e8c860700442054301867e00a2165c54d11362eda158c2b102dd021eb45822d2aaa5cec043888102590a16008829d1502211c1c58c4f047e0a1448a429588f215ac54b41f7825214b42e1977103ed0a2e48f80c70a5a19e2142d57107165b1c40c8741018a01d4190427180224c644ca426f8022388c2f84265aa66442c69242598022304a0a5c7c32b721494333814b073d0816afc89c88407247ca13829c83fb1cccc7882653185022e70e808b125107ce1bb88fe80e700442a18073103a0ffa08dc863064503de00880f702350696008868482cf1cdc38588ab31e2137426d83132f3903fe2cb80fe829702c42cf88de828b279c64d40b3872204aa057c73502ea330c165406b8022538200bcc732f41004603580b3015e100c008945b2eba1dac0d287a3028a151c4c88016828b02bc05984030dfa170412f81f2824343b480e81811dc902ce3b581e528b605cc059406b80d60962059c083002201aca2d876b16ea0a2a057c12128b61dac21c81e5016602bc5a88409028902be3b5806b0e421dac008806b015e005a059c0b30ed6004400b945b02e601ac057c0af0b39051629f9098816701ac10283c9166e209c26440af815e1dac0f2843900d60484a2d933d06362be488a882f0d2d01ae0a2876b002202cc0a594e526661dd4c3485c5127e56e400b80af165e2c7c4af806a82971dac0f281450ed6004400b81db0ed600440a295b9002e516c2d885fb0bf22f520a2c0b303fa1eb43f0870900220484a2d876b0296140c21c860b03b62b540b3817308060cc4ae38271177a0514050870509421c6c39b8cd51bc62c2a0b3c76b024200440a581db15aa07f4a2d85030c1610e40d287090fce13142c285ef08062ef40b38b8a829707f405988250ed607f40d280110242516c2648be515aa182c0a585b10806571cbc09447177907f60d2801128b607f40ed820302e6150c852945b0529)) (q (ReplayFast.packedGroup 6 0x49415e804f002a492c141892b0fd6313c12f96db07da0b14018826b057f2614210896c8507049413180152496023c02780f90a5a12bc3f58043008a462427e857f11021bd41028283054a0c6a15ec12504c60054925808f009e03e429684af0fd6010c02289f5287a0e048c4820709fa11ac4408469040a0a0c17282a50cd6578a131c015249608be263804e83d726fc20e89fa802b013c00a826282bb07ac4d94015824a013c0ae83952d520e2425787eb04be313c117862b2d5e53cc263892b00ea0054b9c94410f52352416286490062276413583cf10422612135c63b100100c6028805300ae3a8488a93cd006243fa117c7eb0d565544111877913ba2af20aec043231604942578043009e097c7f087eb045e313c2e18ead0c565abc8828649231a18e40c68a6a824b12bc3f5804f008609ac8858cd32a66098c1c983911fc2462c15e84252d163ab409283d5066642bc12380170302441432485b1231904967f0917b22fe4a8c0ae8124857b013c135826307221fac027910b00863f846278223098e3ab40c090ae84db13044ff426b809e12bc021924b04d60fb4b5280cb15460bac8c69105231618e44ec426b809e4d643f58043071a19841c881270aa23f8462795a11d5a4414133c18d12e1098e98a884d2aa1097e3f58846823b04740718e1c842709b41de420181f254320d3c1a7175505767f0834722fd018608093a6807b08940ae8061007a056c10084450b3a20d41ba96432d8a084c49d4201956611120aec22502ba01842ce415d807a126433a82672d8a12f4161815d06b20d4415f964d063a1afc3e494770e260af43768bb280c30184100823b029601e43f4803d04d6098c12f972310261dd43c1878106d20d5a135c2010476052c3f4803d02b6089401d8223016207843d480e51982204c3c0837e80c3056c8ea80612dee080411d814b007a056c111842708020ee2030c23b0fd200f40ad80b10f525bdc93e837f057e629a01ec03d04be056c1e094870102080431f836104d61b4c0a582230a720182135c15b03c203948ea826a86c300f412f815b07820d64a43887329ba0804bad808103c20394135c63f0b3a1114285851309c2277c030403d8402165c0a38079007a258cb7b97eb081a0d8201ec445007a0e1c03c82010c7e08942ce82672d8a057416183610f52006420594810a16180c4cb403d844a08ec01e82670b3900f6100823b04d601e431f815b07820d841e4875f156638744eb815d09425024af780e10816346c237830d0b5a111c01e81a084d7056c9e5826b079308ec222426b897a1d7a100c15b00d613d43f4820104d65b1419283f284034b043af408d8dc21bb499040859b3a0f22040c25f1a7d01fe1fd8dcd00fe1874aa886d7119d01fe03f83e5084a51a4a978507013901ce3f687eb10c601cc6aa407f8e6a01fc25d80810c92168c2d08374810301fc25d870d0e6a4f74661926903c2053421981ed02e6239c58d8d5700e6142a03fc07f24d205cc04297a9011a17a4100840b010205340a983fb086610c4661846d0a1601cc2d68dcd1d060284349440b81d2038470d420181ca32ba046d26902e601fc04297a93196088c32080790ea60802042d26902e619242cb850b00e6355424f808480ff49a40b9873500fe01dc03d96f706ea192425d850b00e6355404687150a8e08fa12ed66927660974580864887eb330c22243d18bd2597424b8649090213721e6ca43197633221dec57322a218f491043338f521de422485c28557103437a831a8113165c04441678bd2491c22c81670556137218fc013265d0c4e3c98b388447088c53342ed944e268420d89c484af091407182df04ae2514b514093803e024c1528214843f2bf428e821e85a30b448518f39038a4542168ca391401088e285822314e20b4418983f514d615dc21785a30b420bb2189ca6905a20f4452c87e5047610ac52a8a730f7e0c7a0fdc4190fea07ea168c22314e208ecb9f842c84470f442b08a5900561bdc4b58a6b0666291c189822314ca0b443078419017229a4a2c851911b23e42199c96b14d608ec2b0802b07a229642158a550aee075c534431f8f2616a212dc70d0fd2096c0344313919208ea186c50b102a0e7a16bc513281109c619a833309ee10ec221423ba80a08ea135c267290d08ee98c95d72ae24d84b6380d981060362111d5150c9107ee29092ce82d709ac1de889681b3088c5ee40898296192200dc3d5022e4a52009c7c300720224324802b0d320cec01c87c301121a641e887c10f8a00e416b84290f86022434c87e910220364205801b1a3a191c324949b002605ac08b83d522be03ac268860506260284186416b877614c42a3831b0919036616b80390f86022434c87c50c92526c21487c101b205ac1dd85312f9d05ae16b87c50f8600e404486492936045c1ea834c81b303640628077168902261388088823b387418f8a4a81130f3416b87c50f8610a4408803900261f043c196f72f5211c4a43823b2a2e39fc07a88bd126a09e4be1847507ce04742e08ced03f605ac2ac808884e30f3416b84291022104401c80130f8a1f043e183d52bd25ea449a96f72f5211c4a4381612a2e11d408e86411cfe22f40748a992e26126c2dc851b04e232c435a8aaf15f6048c42c4471854639fa1e6c2d70f8a10a400987c1091e) (q (ReplayFast.packedGroup 6 0x402c2be857f12b202cc8f4916324f209541be868d1a92024cc5798790c9225bc2798a24804b013ca48804305d60bbc00a82452aaa0094a3d812b00f601d4a0980c1157a041c9b082be804b013ca48804305d60b9c16280510012163400a82452aaa00140128023003a03e407d80fd018261e41f48077157a08e4324812f26c21f1c4bd80650c7201340558ea10062350c441848680a300242c68043002a0914aaa804f00a627d41c4814f0cc6574ca4889650046007407d82e705d65804c3c83e926c21f1c9b48649025e01444bd86390c4101466ff91a31daa436c89c896f0caa27bc48e91628013010c00a804f008a0024038836d07220e3c1c48395017602f402885790922079c48f4051809e011470b901123b2015c0288aa50f21015e02280152aaa3b6c0c0818d21be5c448a14051808a0054aaa8edb0086002c003800500a2015c02a959706924594aff836b0512196c337921501464824260844c817b03c44dd959f1c2d02ee027800914ae010c02780710712478c00a95551dca09148d9839106da0024003800500aa407405d9597069245a4aff82892b7a0b14a139515017902ee00a9555017502ce028805300ae0a3c72b40718012010c00a82452aaa013c0028055008a52444b282c500e2320c8d98ee5016645a414795bd01772004b8881208167013c00a804500aa00140219555048a00244b282c500e2320ca48901d23663b944ac91f51c560bbc12a95ff01260a24c3c88012b7901c6a4891ab2432404476d96a521be0604ade8289051e57fc8b24009808600541229555009e01143d480b30176259416282eb0012385c1c2921880131ea41a0804f000a015464191b3203a3b944ac91f5019a01c419a835506a251ec0189169051e0022066d3152a2e02f669e90ec81771ea40218015009e01141c8838f07120e5405d8071123e08cc21f84911c56325205dc7a91c2e486456583b72f4102ce3d4949122160e3c0388e17076e4862038c5791c5631e2021c01501665454021804f002a02cca1390af123e010c882804f008a46242bc918d231618e40219105002a02ccb3a8ead02c2013c05a828b035a010c6dd8053133610244e7807113a61cbc251816a816702cc0668043220a02ec8c2822f0179033602191050176461400a95551d5a01148c4804f04fe033417a873d230e06b485780f92b3e462c2728649231a18e413640cd808602ec8c28015282a02f60d690ae8177010c00a95551d5a02cc88280bb0086013c212949104ce3f8205dc04301660054aaa8ead009e02ec26390ae8177010c0bd91048167091c02740878af2526a00ac043010e049485780bb002a08f2043c04f010e0bac0594003a1be4764808800322c9021e05d8125002a013c1008389072a5aa4043910b017a3434066823303d50336027910b019a288c4d98257138d03360208043008a05a45c789c113861c9429080cc82d3107486d8c1902d226c212bc169135502f600a80bb017a08f64df816913a507aeb4581df01c22784aee41df957a088a05ec04f010e08041ca96a907120e3c1b680bb024a011486d90df1ad6432427e84fb014a02f416f81ec817b43cc8738d6b21b642e43a780bd0b321d6cb968e88817b014402982c51a920d041844087824a0804043804f072a436cb5480bb03d5021e02781df0af213f41008389072a04a412b8945010e220405e93bb0151032602880532346473c9018ed522c64814279828f0fb60c2a043c04f03be15e41008389072a04a4093808704ae5aa41c780bb024a014cad181f1019204bc0ae91a312de44e48b189ef1da90576027857d0af2192417680ab0c5a013463c869d0aa205742af93cd069218e48b441df809e049402290df23fa077cad1826a83bf0114027820107120e540948127010e3b6c8fe812521be095cb5480bb03c6077c1b780bd03d9077e022804f0712476470b8945072a0e3c1b685810d3a077c8088181000645944a387431a91080605d8045040247f409290df047a5b6c1fc423d808a013ca8b826a8403013c10095d3251604cca4d802314ba02a2100c4fb009e51742bc820100462974b7696010151080602785792db602eca3d864907f225bc4ec40bb824a013c10094fd017a09fc05d82eb24e60fa419f98a3005211ac41f40bb8402010c027812529fa52447f090af017608f48828179009e52440218fe1267a014402b8055081227ec41096b6847b327c0274201809e0804059824704bd02ce1c880b3017e007c00e84b1047a0a5c09940b3872201dc03a8235004602ca12fd68b024a010c8828ead008642bc0bdc17b12e10806092804f0402038405f8021003a097c15a4201824a080413187ed009e25c427d84fd05060a9cb564283908e2af2131c125009e011486f91fd04c609ae0d6914284c7038405f86ad003a0fa412fc33728f50806092801513a608043f6858512e10806092804f0082010c02280b503b203846a5841103aa21c4492831f13f60f9434194fd05d6278c9859516824b0054100804e802b1fac02780152496049462784af04be5b6c0228263202234b450c91fd1db60384161818d2285098e027801524960a0c49582bd0fd604941318c4f04be023c07c852d2db613f42bf857911021bd4ad181f10c9227644b7826b01920b0c40089890c724f34018842313650b0e368898484d7) (ReplayFast.packedGroup 6 0x2d1401a42c3aec200d2060c0c1006909d613a80348583330c01a42bf89c200d215ec3ad00690aee74d8034856b162401a42b38d0200d2153ce9300690a8673f8034852f3a6401a428b9c3600d2144ca8700690a0e723803484f7387401a4273b0fa00d2136c8ab006909ae545803484cf1a9401a426599ce00d2131c9d70069097e31a803484af0c4401a4255862e00d2125c619006909164498034847b24bc01a423790ae00d2119d3b7006908be4a48034845b18cc01a422b998e00d2109c4130069083e6538034840b233c01a4203992600d2100cc89006907eeb26803483ef55ac01a41f5a76a00d20f5d3dd0069079e9d9803483bf56e401a41d5a7fa00d20e8d319006906b6999803483471ac401a419f8e6e00d20c9c735006905f6399803482f71c3401a41758e1600d20b7c707006905ae187803482d30c5401a41558eba00d2069c757006902e63af803480af49a45578afb019602e404e843500ad02e611d842d00e3004c999807080af015c33e40b7810600d405b83a70c0a14c430a81551672016c58f89a9135a05a404e83a90756048c47a88f111f2004c99e8817063e238c97d887515f6104455780d3294222d405c845f2dfa07520aac3a70c0a020c01a85310f361d846f281551d26059c0aec5870df60b4c6764155810600d41d386050a621e6c3b08de50a42027440e8b6d064e25542f48c070e62191cc7885932671044629887f702aa0e9c29086050222016c0b4809d11e20c7c97d938b155d044629883fd19d902de0358013266500ce29885cd0b4e20243808615047610440888071063e4cf4adc8aaf0d6a2bec1d3872f0b5602e4486890b108223744718033016e057429888f3074e14843a285a70fbe05a41a1816b10622db44ad83a5108a1d520b5c8ad0f621f5c1bc846716ce4ed430341699672144458f415d8a621d843e9879b167104460aa80712b7204441d341558a62150c1f88de68223044411d412f8f360c4a088c4110a6210b43028765022104a62ee82d6824f2f7c04e881d078d04966c48402820f0cf418040f1884e0cdc1f140498992012453540d987c621dc37a4089a0be42e40de8f5c80e3020c01ac4f500e2022419d80350baa0c8430280f117224cf44b18013063e03645868b6b179a0e7c39c81230172174416a81a31e2103c601a8605067601c411d841103ae2dac49e8175161a2f3413981fa815f0c7c05740cdaed20aea064c32f0b1503161f5856a81831cd422840078fd2001a05ec1cd056502ee132865c8103055404040b38fd20b02054c52b073101ee13d829280bf05942e8860b121100d627a803516a60cea01ac44524d2177403d803506da083c02f87c1118e2e645ee8bcd12323012051c1d10c9d024e2a2838480f72fa403d808909e901ee19d8c11104203fc5fa403597d22dac01a807198221f7419d40358f8a083c01a8bf480cb1bac06f95ad0f39015ea8a820280a3015c0288f7b036e47a202bd1251e5e073c897405581f204046598397114256b2029c27d0a1d01460dd9888809b0c1c2ed818d08b901161a48f3e80870cc41b140399d22222c68640318e6263c2005cc4f031e002c11f40258016211ca24818e801751241f58c4f00161c5468d808f01e600a40b782050746044c32382130989002ea24800b011e03cc2a3896102de19242db899107d615a4150811700721c82005d44900160fac6278025135e00c40c98a6d213e035c2a785470906115c0be813d0aca0a142c88aad1202139c46a8d350a3e36b2018c84701d50096a248847189e061c075400ba892002a00ac24f01c261e405f84e7058a092c7e9400b87d6211c6278e130016023c079816f002a399c0cb8e770a8e192473a8623037639c41d18113098900861d18112802b211c6278e130326067c8248547208e192404780f302e2002c822861f2816153c3748bbc801739e40c9904a801308fc1114007a9361f1400b40059582108c56f4003809e0054021800312ca509ca8a839115020a14021804f002a000c4b28391018e007c0628077046e4d841c79467284e0fa448f9515001216340228005000e15f48fe864905d9001e021804f002a000c4b28391018e007c0628077046e4d84a8a9427025e0e3ca3383e9072a0db448f805100121634122955513e21604707868f0126057406440058086013c00a800312ca0e44063801f018a01dc11b93612a2a509c097838f28ce0fa448f805100121634022863912de450c2be868f02ba27c4049400380a200242c68043002a0914aaa804f058a0bbc1758025072a08b4001812702520014c3c836f0052160421e800700161fb437a92951a9200c432489d9009a163403286390abe3b7c0599166801708bc003c003001216340278043004a0e54116800506de160402882eb025200a421d801530f21584aaa800b00a653f40fb812f047a3a3486e90a5098218e4225400580a20094021804f072a000c004858d002a09140108ddd2e6a02a2001c043004a08cc115804f072a0db417582c500a200541229555000e001402a80452216015c010801d011e11dcaee8abd2356404476d91d91a86565c0018289068207d202bc04f2216009400a9555018261e403a94f329fa077a012c04305d60bbc16280510012163400a82452aaa013c0028055008a5244524802523fa37fc8e791a31daa)))) (q (q (ReplayFast.packedGroup 6 0x5747c280ff092505760d080f7066e0bfc0ae8f312fd65ea4b7b812f0c563d8c4748f81072e57eca6d87d91efa32b42318bde82bb01ac0ec837704fa3e0c0c885d91dea16b4afa9422824b258c0ae83f5024901564b187ed07ea01ac041833704f20fa4088805504be5e4a0aec9631626258c1fa414592c6142a088c401022200ec0a0c22523aa054c37e413782f60c02088c4010106045a085c7ed2a62211c37e40b589ce03da051c17b0fda0b0417640958b42168c12a408b8806373c12c407f8c2e2ff2030c7a9076e0e1202bcc4f157900de79d81791e4d009601b81e5004a00dc03f821900ae07fc0b9830309f202c40a6808b312a0184491408b8c62022c04a81cb1f4e066c73740959de6066c720408b9ef2072c83c407f96f20092028c97307ee41ec0e48f7a806f00dc181802500ae13e44318051089e131c62780f30f1900de181802510c6015c27c80371af2313c4534037810600da026c09505d25044453403780fe0c0c02b80250146119427c89c9009a37f445381b5011600dc36e86e505d20a1a045c3a309f2442474a80d51a9a0ed463a90fb1b920904045966b077610aca20408b886610c4162836d060a22243884037804a015c27c830302e6028c02688a7074611946fe81b522123a5406a8fcf026e01fc5db85b90b8a2724431848d006e10cc21882f1058a0db4378816f04360c1c1844037882201a4379816f001a086c2158c75006d013603f802500ae0c0c05184f9098e5044bed8095091a0134045800d072606b2045c43308620e44190404d80ae0c0c2468025012a05cc5db85b908ca272443196ef056601344cf87d7167101fe012817300ae0c0c0518bb70b7213e4bfb886300fe03e413b808b010605ec0348d1881170094bfb827702e6015c1818bb70b7227244318273011615c203fc02502e6015c18180a3176e16e427c97f71392218c45383a3057202d40bd822f00fe30cc21986c70f8a096a05ac303004a015c27c81730146229c1d182b91982113c2328dfd036a2edc2dc89c910c602d40a28433085a1f142b886c718f902d61308a0e8147015c27c8303004a295c07982b08117330415c88af2ca101fe627826480e724b45bd405f83ce509a013c0bd0376073c77f4025804a009c299830312f2017c1ff4025804e0094085853300ae0c0c03f80b5031e295c03987e90146313c329407380a6020c137849300e6022c100410b804e015c0858303047d042e0138a570a66042c181855482170c0c05ac0270a6644bc013853300ae02d411f81e91bea313a05ac07f004e151c32480b480ff009c29980570e2a15340c58a57189e0f32013c53300fe0444181802723aa05340678f1b03823c12067c1c5039640aa013c53306060444bf58027007e07140e590bd216640ac12780cf14ae3eec017814121a213bc3128751272e12240ae90d2804f14cc181811100fe05fc02b97eb1ec23d4c78d824f03823c1452b8ef3005e05040c08e0308aa3dd4720828b0c4a039496f810b1ee63ddc01387d91c020922088c533022201fc02b853306063dec0de907b018b0534058407f80fe14cc02b8303289237d46278dcc80ff020c0bf80e10216015cbf58533060607940628c9f2892155c0068c35086601cc1758c4f0ade01fc306417f80ae04bc32081e482bb015c097c15b016103162998057060602c40a683fa816b015c0ed805f082d00963f580572f0a48dcb868303050a04bc05a8c4f1a6a00940628974825f015c0f4812f056e17f4282412f83d235cc0d7817e816f024c2a28d388147015c2aa8d7314ae313c11f405f9716028c02f8be51716015c15b8b3317f6058c14d935f129e464ca0583c28147017c02b8b33047610440b188b326be253c8c9876280bf015c02f87e90146143415b812f0c1218146238b47173e1e6cb6380830822084ca0c8bb926be253c05b412f81460adc2d3817300ae0594088c30321ad028e02b81db09f2169c0b9805702ca0c0c0f2909880bf028c41080570146017c5c540a3814620b4a008bf68147069c59e805709c622fc1948bf7274a0c8c26b82c115e9015e285808303be088a02ac17b03ce0974116816900a9011e00985270de900ce0418046801b028c04e8033196201ac9348aaf0e5614c440e8b6d0106015c0cf80cb074e016ca5c89531072142c00691931b3616b413f820e8147020c1998531022237c4574808302fa4c1c1d3882b172610540518cec822300cc6588085810600d2019c531010a027402d8327010a0274019806b0c16016c29882c90b5a1c9c28540b78e024a5a042c0330106077a019c3a7022202dc019809d010a0d1402d4033822202dc1d38531006637c44158ae903ae2e4a019c111074e020c298812f00662cac153816702b90cce00981ac864f0ff42854129810605f201ac12900690c86c5d8034823b047401a407f80fe00d212ec25d00690c76205803482cf059c01a4031806200d2146c28d00690c5e2388034862b16bc01a425b84b600d200dc01b00690c4eb9f8034815f02bc01a41f383e600d2045c08b006907f60fe803486231d14bdc42218e8a0882187c37b00690c2e2038034804f009c01a43019cc600d217bc513006901a6034803485eb0bdc01a4117822e00d2176c84b00690b9ec618034808f011c01a42df890a00d216bc81f00690b56291803485a7) (ReplayFast.packedGroup 6 0xa4007884700321f2c3e2822305262af202bc033004a1ea40f28029001e211c00c8151070a01841118d13000e0e4c1498057071500ce00780290066024c03680a901560e1404380d9012a0ba403f406d866e01b406c40a983ca264404980a9001e00cc62781e50052211c535823f00420aaa049c0a9001e00cc62781e50052211c00c8775002602b40d480931b42134c05e8abd1c420a4c477876f170222ec21a89a2817b00a40078847015202b40198365012705442bd8093256a0beca7e89e0815b1dd4abd88850af60942055c77b066e0e12054c78f0f02036401480fd0ef2003c0198c4f03ca211c00c85250266005c2138293157a004653580110c5900ce0f2838b006601b6213806a80670794014800f0066024c10e8033001e079409c838b005201b4098884d00ea02a41e98e3102d902a600780190052024c0d481e5108e02a2036c00f003200cc0148093035207941c588470a4a01b4054c0950152577c55e406d801e00cc014809303ca0e2c42383d307b651a4036850c8153003c00c8029012606a40f28847012a156caef8dc709a61bc47108129013e618204ac77b0f52012606683e6806700640f2804905a1007601987a9108e0a4c47780610d3a1404a44855b025631e40d4801d04e100ce3d486d306e1003e3f486eb0dc21fb40148019015629ac4cc8d6b1abe0a4c477856109ce35dc27f85791ac6003c6a380db097206a41d7811a805300cc01280a90032079414e834d005201ac3f48c4f010605f40ba8b57012a103425d818e812b025406f820d186d025626f84530de100ce00c81e5005201aca808033001a0eec09f4029835200a2023c503031d00a61d781768033263c0f284af0fd6006404a8029008e05440988061004900662578019012b0a741a68d350106098a00cc99114d612a425a86e30db61fac4238019047e02b4683808303f5006600c804701f600a43f584af095212d42068025108e02f404a934f05522d041c5953106cd02f605697bf08f902564c88263147a29aa023c0e7008e01aa014c02901ce0092014c01901fa1fac01184af096a1b8c37784b30f5214d469c83952f2a031c47640198fd6211c25a84b3005202f400c8025040e04b4bd0807d029e025200cc0bd0d560e4c07387a908f60062073c61d019b008418d40bd8fd6211ca1e812b271a51ec03a8d7f07de29ac42f8bf6812b12a425a87a909ee0d9c498849c80cb05d42f487e9054e05f40f98065004209b404a88510c9610b4012817323aa054c0ac87a92e0a21e426d8d2480cb07f417382a704761fa4a9193d3017a0c6407380e90c92059c2f4965d057e13743e085390a922ecc3ce81f900c902f615381fd0476548c9e982e70fd205d416c84a72ea602f40b383d0817b1f0416e40a385e6180c1638d8d0805022ea8b95dd01fa1ea4315814d23aa022c3f697c31a7210e4041827a811705340f0824723aa545caee80fd0da618ac88582230116023636987a908fe0e44046408b81ca022c041831d04c6170c301408b974a020c13381ec801f0534007407f8dca1bbc27f9466804f009c05e8f070372410201dc4ed053d00de03f81b0804300ec088803707760034010827901ee033405180e10115033613c80370042044400683bb007603dc12380cd038e06ec84b83ed267a0fd2066c279006e0084088800d077600ec07b82470fda313c0668ff122363afc0d7818d217e5a9431389ea81ef03dc092815d2fde3d8a0aec1cf03763cb2092caa303de51ea07bc6a9039e073478140cd94ae028c0ff944909d9028e32181bb146501562678c4f035615d478c403b806e01c421a80830581008601d811100aa00dc3f6800d077600840588153029a3fe483680cd1eda072405191cf238a06740cc91e51d8a1cb4157807117690336b7b8c4f01ea0334729403b8222015401b87ed001a0eec01080b102a6053401d906d01463db46278e5308920336af4823b07e9028e0de81c9219211248e7408b8106028a010c111006e0eec00680550fda448c01081b703663db48368c4f14ae37a2010c11100aa00dc00683bb019a448c04591cf00421a54ba240cd819a448a045c3bb001a448c20b8a3503b60ff48e2808b239e1124066c13f2192295c0bc8ff881172d9420f842116164cf404e405580e2142a01bc0cd024a258c249811112c601542128125019a00dc1ea942702c2142c0a280f7034a068402d83fd0806096404587ad12a6074c97d8197152103de4b18055084a049401b83d5284e03da0a2c515092603de0d080f71ef500de4b1850b019a049402a842512c604443f68145006e02c40ae846d0c0505760d281a102ca03dc79340378fda04444b18055084a049406681450272057401b80b5816a06820aec0cd12c604942494145989e54541138493157903364b1850b028a044405880ff025e17740a997a90199051607f85dd0c8e03fa09dcbef0ba2173c1a7412581fe015421283370222020c0c9817b03ce07ac069825d02d22d5c280809510ca19240a6846d061e29e424a40ff92c601aa010c3d50fda313c0104055824a0b140a282792b760fac19b83e912c6044402a81a105fe19f407f815d0c1a2cf4162813b0f2e0ddc0d0806b010605840bf8035034905fe03583c50ba2374c2f485ac82bb01ac23685970162192207fc2c5034203dc19b82ff00d6)) (q (ReplayFast.packedGroup 6 0xd043d48001070e42ac857936504525aea02ac03f0012004401c8003001e18547e2805526fa165447e885500ba05340ac903721922a4c12789e5068226ac85c85c121ad017600880092dee47540f090b901c2093c12190c9215e0efc1c18389007501560088fc50b1a002401496f72f52003cbc2805523aa078423090e701c23a347938da70c82142c04187d10f9e06941df85e903320c742d681a1016a0f1405084f104ce0b0421282cf118a0ce202ac58d02b2369a01fc0110016050c09e8fc5108e40da01cc02f005a3f142748e8c800700fc0018f26805308ec038801128b20024b7b97a901060c4c0be8317290e369c28b801921ad0046004800f00520154008823b00e2052ca8b8083085a0b0400c84bb0071004602a80290012003c008814d2a2e4754065804181060a2c249401180125bdc014948700aa002c007803b002210c421a800d0f520cc40418041024e032c249811f063a5c4c198948706ce1ea4010858319f219049ed873d088217a439e820931720844037888080ab0024b7b97a90016003c070824703c2056c02a808300ba5e1424f84930b06202c0c9821309f60a84104816f05b5017600482472892003c17c802900aa0274308812680ab0024a24800b189e5bdcbd4800f0476516402b80f5057608845554047801203843b9806500aa0172014c0090052091c0248025018a03c42854029808e00a4024c00f065e1ea40418313008201240d084930c260cb45f1404981060c4c020800b040a0694305810917c50106041860f0c2218140d0820517dd00a60238009001e012431f832f068200a41b696f70016185462780e128921a8407a8c3503c20d9c09a8083017201042b0860f0c2218140d08bef2aa2092c3c080a5073901060208f9f206240cc8139029005e122406e824f0fb238ba020c04100da26747268fb71f723efc7e0802d142101b60768a83021e2182024c04700520024b7b97a90092038461a877300da01944b380c9128a177a036c00901c207843b98c3500ba122c02ac50f0a0e17445f74049808e0cbc3d4800b001e087c02a80492f0a0424a2c850700f604ea02ac32f0f52002c02a800e80cb1b7cc0b829480af01c40a5822280ab5e1408486df00e2088a024c21f008e0cbc3d480290016002400797850212141c024813b0f8a24f40d6822106222602024c07b27a6020c0324047804a00cc010831b0a0600e60678f1a8067009419b94fd0012038405f8091009100a600496f700761a841cb8029004a0f8cafd92388053002401d86a101c207840ad839b072e512411d800b065e34946868039256207c4a7e82ef0f02103400e8103054a078c301401daaa21aba008d8431e31002e0058d6b00221fac3f487890efa1fb400497a92dee007403a897d029a05642568602803b1fa43f68431004a1e1c8ea81e101c2023467181cb1a45002e129800a802300240088dff1ad6070c0df8cff048e3502008c0090022071c0e281c11a66091c67940118012355c0e681cf1a46091c671400b8fda1fac3f48a6914ee14fc3058d6a8013002455486e115021b645ab808302a90026007864900120e2c1a6800b004a04e4082807100220094010831b0a9a142a008c009069a0e2c29b80b6801705443d48061070a0e4c6894009801e00242cb801c8013002c0048847003a14ec01080110dea004c0048847001e0074627850b2f0a151c26881a502ee1744287401d8c92003a005c00f0c920024423801d0446002c2068025053a313c014843301060b52014c02b02fa02bc13a817b0c5d0076711800e8013003c32480090b2e003a00bc26f051a124a008c31b008d00266278009004a005c14e80eb0022063c005801d184a044c1488a44803b34d417080e3063e0f9200bc009004a313c008861d2b320a1411f8cd32a66293c1f386dd0dca0ba413c94671636140c18f80770dbe08544ae4011819a0092004c0090c8e003a004cc4f001e177400786990c92004414e801700e200ac00481ad0f8a006620682c10859005e2878abd0a15004600786990c921ea41c28017000e0e4c2878abd0619003e00c8029001e211c0f28033004a1ea402b801118e6007402a81a900da01fc627823f081a021c34f8d31127a14a448f82770165021e710850c80ff006402a81a90022015c01980250f520794014800f108e0e2c03f852527b631dc2d98769095609c203fc0250f5231ccb8088471a6202ec20684db2e0a030a036c055003a00cc01287a9001e00a40088c7300ae0794423801900da0e2cb80807f19a602ec149847d157901fe0d480250f5214949ed8c77064a16cc6e38271050210da036c01900aa06a400e801100ae00cc01287a903ca00a40078847189e2af414988ef0a4a4f6c63b858109a609c404882e480ab007401980250f52003c014801118e6015c0f2884705960934627838b2e024c9423e401d80ae0d92008c05703ca00a400788472af60874008878100ae00cc01287a903ca00a40078847003216cc1668abd003a31fc0a78b2100a90046014806d0726015c01981e5001e211c00c8c4f002209346d081a9099a134c619406d8f021e0c01980250f520794007838b189e01b403f822310a609a203fc00f03ca0e2c627806d0f021e0c02b8033004a1ea40148847003209346d081a91c421bfc286928309962922036c03303ca) (q (ReplayFast.packedGroup 6 0x258c45380f9153e567c23282330925008e3238013000a0f5419b88630c8204bc01e8d25100a1f2c03c400581060214ba78013000a191cb7b97a9004619040ad82a3007a568413388e88047218c062802d0c8100160428013066e218c01780050c92008c01680f906360f82011c0050c92004c041802f000e023c01480c72e4e510408e805f0326030403b95bb056a008c1504029810a0014003808f02e2040401796ad0026258c0d286490a8e16342e2808310c621cc17e831b0d3a014c13e84bf07420f2c1e38029081e0dcc75080a10342084c2d640058026020c01780312c0e5ea4b7b808525e2001443982fd033e0c6c15087a9044a095c1cd92b1072e054c23987811256057c119816f0456371c25b4005ae165bdc042974f12c657a445e88e9051609ec02097eb016a56ec7248f851eba0d64002828f1e8100c619b8863018a18ac3d48108805f008400080210025008e3f687c913e2196411880c28027008c001400180d6020c0008012805b0184b5740298366063473c4027a79e06ec0e68072804b0094404850a804b020c0078a76803f079400f8027004a00a419b8aa3067e0144015c0852a1900a6012942d28da22f2013c1e50282008e0428172803f03a49449713003e1bf49518d250f060d7c9498812803f00940748c9f25120e8c1958021001a21cc45e401d82ea064c2528ce103a900660a991d4802b2d0444f80b880270794004c1730011004604e8b6d103a1012007c071000205cc0014007804e00da000c035035a07443e180130f8a1dd4293817d0fd2001c0078131000216f4a048dd10db603cc2cd4001885a00941d8800103ca16e410184790976229c22782e118660af4aa1400f800e06b400987c503a210b401a940b0eea149c3f4807d001e00941d8800103ca04642dc855b0406116c23c84bb02de0134034400f835a004c3ba852703ba16f2003c035035a07443e087c300261f143c187750a4e05f43f495d9000e0bec322800f02ae0044ad385bd28121574a09826b0aa65f3c1b3800c8023009400092a306ce16e41528478801f149c51f826b0b76151c01280192545002e8e291bb039a418a001c0830003005400496f72f52000c00081c1038a003c005801d23aa098c00f85bf002100760a68153043e3bac0c2803e801700540148003000207040e2800b0012003c00e91d5029a054c01d8eeb009208dc08a80ef030200fa00ec00f002a00a400496f72f52000c00f802300760074045402380125ea4b7b801f017209ec13180150006008c01881a3026e546404c802b086a082c05380108057005401480490001008e00497a92dee005401480010542012411b401fa8b20aea00ac0092dee5ea400a823b28b203d415d4015800600a40078015003b0cb400840158012002c627800301c20784077815b0d42512412380292dee5ea400081c10046011c2b3801d10fa0d9c2da802b05ae0b7c36e816f081a10e410b80f5003e142c51481811f5a3e8c00a8faa8057313c0e381c1052a5454c3c88fb033e080c00f80f5052e085a014c025000600040e081c500160024bf5802100520c6c2818247006600343a34029804a5bdcbf580210636140c78295991ec2211c06282151de6011452740238dbe141c14c40118a1605940d24001802200ac0048001029a475400588472f525bdc123846100aa4f1c08680710516008ca7e80b48047091cb7b814d23aa545ca3d8435004603ec07e827f064200841f382390f8e0aaa008c003001e009400880090002002c423802b2f520534b7b8461140a00a400181631ca61f645c9402b80120004123802d001200040a6800b108e000c01581c324fa2e92015c02d001600044238009029a49f49e3400180560004016c23b0a1500ae0018001001600ec627802b00120604a2489b4805739e40df8ed48023088c196853e8003000c0058009001e00040088c4f01c207840778187007d00460008003001201540c1818700210006004800f000200fa008c04b09d2015a000c02b00125bdcbd4804f0052000c005800f0c2a000402580e509d211849448d2700ae135401781850fb2087c396801120f63c4484584d9091203440168089049e4df2008c72d01ca18540de8f7b09b200447ae802d85c60ab4bf340118fb200e2000c02b00125bdc01480030016003c30a802d01360604008805702a64754058808918620d043d4805d09aa0d741ad8353000254e202ec04f02921f6412783b3007222e453f908a80af3bec0de8fb080570024b7b804f0052000c005800f0c2a313c07094490d4203d40f08d2701de00b402a8e53030235f47d880d5049e2afc3ec848900550156004800f007f015c2854039849e05240de8f9509120374015d6ff02464fea014c0092dee5ea4007802900e2052ca2c8057004a022c01c82a300560b4a01cc0030016002401c908f024206f4a248f988053000c014800e80735bdcbd48461189e053460040298a160594bc281a48023000c00589970312211c10f40038012003cbd496f7002200a400190ed0c7e1d4c87790e71d1a130c04185ad05ee0afa001c011001600e400190e701a2035c7938c4f1d1900e6008848921cd000e01f858d0012004401c80032dee5ea4005800f0c2a01540a988472892078402e90370076210c9be960d00c6158409190df1b2a5fac1df808119d6) (ReplayFast.packedGroup 5 0x1280830002003c003400180021fb40018083000a00241ea83dd07be004400784350016004c00687a90dfa010ca24830b05ea1a2c2a0823c802700240028083001e009a006c5030026000c0048001000a00441ea8aa3001a0caa009c003001200040f2800b0106001428181ff001e00441ea8aa32e220214131809f25e202e40fb82f9001a069409386052389002e000800300120014041800f086a0f540a0801f02d6140a004c1e50002000c00480130042005c37e83d901060cc400a8367001603a443587a923aa056c0428083033e000401087ed00065e4c10b816f03ea1bc406985530696156a00bc00b00060c6c281801e801700140018aa3000200840058001004200a404180b900260024001833106ce005c93f80852e9d005e004801300020cc41b387a90006005c041800f04c609ec002816f042207d4980822b03ce1f34af485a50145005eb7b8083005202e40098009000a000c5518001010a5e4c010800b06620d9c10b866905f1004e00480050002020cbf58331002a521a008c005028d002600181532b4203cc0028aa30002020c00c81e52dee5ea4141800f010a5e4c0b892f1046a025c1618023014500060098000800f01ac0018083000a006c32480850a8e218c00486952e9e4bc4010801d000e00440478c4f02e2041c080800b0f52045c00a86f52dd60f5c10b816f03ea4c043e6801700cd002e002831b07760034281800a803b006c042800310c619242a38083000a520400e8c4f074627341318053062a09ba00ec0850012020c08b80050042000c34a8503114d006e001801d01e600ac00d801d000a5244003401b800a10c400e80030106006c0ab8648804f0b0421a401d8026000c0028021003a5efcb84873b287e009a00ec013005a1cec001801d011e009c00180f9010a05c2016c013004200b437e800308f20014b56970900ea4dfc003402d800a0eec006831b0a0637ba014c08303a201aa011c5970a4a2e72002c023000a00bc07f840c8047001403580052eb60002002c005000500760ca8bb6800b020c042974f25e2004c4b1833710c600bc00283d5084a008c00e96f72f525c2caf488bd051600a43d4810b0062153c08485e908de00b2018c7a9005e22f405c828b04c6581cbd496f710ce4a8c1b487812512085c332853d048a0a245a7852f005b180c0d080b50b5a01646c28f948053020c0098963000a109400e95e9005e22f414596f707aa0214ba797eb03fe140c10a81450082257402d401d8046004c002842507aa020c042896310c600bc32481170a8e140c01494272d5a0074232826f00a500a604180850026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35721 : (runProg 6 (evenMask 217) (s35721,get4 s35721 0) p35721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h79 h96 h104 h106 h111 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35721 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3206 u128 128),Z7132,(R u1 Z6 1)⟩,⟨Z877,Z4491,(R (R Z7784 u104 104) u111 111),Z877⟩,⟨Z1531,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1531,Z1531⟩,⟨Z2412,Z6594,Z2412,Z2412⟩⟩,⟨⟨(R u68 Z174 68),Z3491,(R Z7262 u111 111),(R u68 Z174 68)⟩,⟨(R u117 Z1065 117),(R Z4844 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1828 4),(R Z5811 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2635,Z6768,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z431 65),Z3729,Z7411,(R u65 Z431 65)⟩,⟨Z1186,Z5231,Z1186,Z1186⟩,⟨(R (R Z2025 u104 104) u111 111),Z6094,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u53 Z2761 53),Z6905,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z657,(R (R Z4039 u78 78) u124 124),(R Z7599 u104 104),Z657⟩,⟨Z1370,(R Z5496 u124 124),Z1370,Z1370⟩,⟨(R Z2236 u111 111),Z6322,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2937 121),Z7004,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3267 64),(R Z7167 u111 111),(R u65 Z30 65)⟩,⟨Z924,(R Z4638 u124 124),(R (R Z7837 u104 104) u111 111),Z924⟩,⟨(R u15 Z1572 15),Z5673,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u64 Z2460 64),(R (R Z6662 u104 104) u111 111),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z248,Z3547,Z7302,Z248⟩,⟨Z1104,(R Z4881 u78 78),Z1104,Z1104⟩,⟨(R u53 Z1879 53),(R Z5854 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2669,(R Z6790 u111 111),Z2669,Z2669⟩⟩,⟨⟨(R u15 Z506 15),Z3786,Z7440,(R u15 Z506 15)⟩,⟨(R Z1233 u96 96),(R Z5324 u124 124),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u57 Z2095 57),Z6170,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2809 53),(R Z6926 u104 104),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z675,Z4227,Z7656,Z675⟩,⟨Z1393,Z5559,Z1393,Z1393⟩,⟨(R u106 Z2279 106),(R Z6378 u104 104),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7038,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3351,Z7193,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),Z4732,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1703 65),(R Z5706 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),Z6721,(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R Z329 u79 79),Z3594,Z7345,(R Z329 u79 79)⟩,⟨Z1127,(R (R Z5060 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1937,Z5986,Z1937,Z1937⟩,⟨(R u53 Z2721 53),Z6834,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3868,(R Z7465 u111 111),(R u4 Z560 4)⟩,⟨Z1288,Z5368,Z1288,Z1288⟩,⟨(R u106 Z2171 106),(R Z6224 u111 111),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u117 Z2847 117),(R Z6956 u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z718 15),Z4387,Z7692,(R u15 Z718 15)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5595 u32 32) u96 96) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2346,Z6462,Z2346,Z2346⟩,⟨(R u121 Z3036 121),Z7063,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3424,Z7236,(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R Z4825 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1777,Z5743,Z1777,Z1777⟩,⟨Z2582,(R Z6745 u111 111),Z2582,Z2582⟩⟩,⟨⟨(R u68 Z365 68),Z3683,Z7381,(R u68 Z365 68)⟩,⟨Z1163,Z5157,Z1163,Z1163⟩,⟨(R Z1974 u104 104),Z6038,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2743 117),(R Z6872 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z599,Z3950,(R Z7528 u111 111),Z599⟩,⟨Z1335,(R (R Z5434 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2189,Z6274,Z2189,Z2189⟩,⟨(R (R Z2911 u104 104) u128 128),Z6982,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4450 u32 32) u96 96),Z7723,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1495,(R (R Z5623 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2377,Z6518,Z2377,Z2377⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7104 u111 111),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3211,Z7141,(R u1 Z10 1)⟩,⟨Z887,(R Z4504 u124 124),(R Z7800 u111 111),Z887⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5645 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u15 Z2416 15),Z6614,(R u15 Z2416 15),(R u15 Z2416 15)⟩⟩,⟨⟨(R u65 Z206 65),Z3501,(R Z7279 u104 104),(R u65 Z206 65)⟩,⟨Z1076,(R Z4850 u78 78),Z1076,Z1076⟩,⟨(R u4 Z1836 4),Z5816,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2647,Z6774,Z2647,Z2647⟩⟩,⟨⟨Z452,Z3735,Z7424,Z452⟩,⟨(R Z1207 u32 32),(R (R Z5239 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2029 u111 111),Z6114,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2781 117),Z6909,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z661,(R (R Z4138 u32 32) u96 96),(R Z7615 u111 111),Z661⟩,⟨Z1375,(R (R Z5513 u32 32) u96 96),Z1375,Z1375⟩,⟨(R Z2240 u111 111),Z6334,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2941 121),(R Z7010 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 Z3275 64),Z7177,(R u65 Z34 65)⟩,⟨Z941,Z4676,(R Z7849 u111 111),Z941⟩,⟨Z1594,Z5682,Z1594,Z1594⟩,⟨(R u64 Z2464 64),(R Z6678 u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z264,Z3568,Z7316,Z264⟩,⟨Z1113,(R Z4885 u78 78),Z1113,Z1113⟩,⟨(R u117 Z1905 117),Z5864,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2677,(R Z6803 u111 111),Z2677,Z2677⟩⟩,⟨⟨Z535,Z3801,(R Z7447 u104 104),Z535⟩,⟨(R u57 Z1242 57),Z5339,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6182,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2819 53),Z6930,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z4261 u32 32) u96 96),Z7665,(R u15 Z706 15)⟩,⟨Z1403,Z5570,Z1403,Z1403⟩,⟨Z2299,Z6394,Z2299,Z2299⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7044,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3357,Z7198,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z982 4),(R Z4773 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1724,Z5719,Z1724,Z1724⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z6728 u111 111),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩⟩,⟨⟨Z334,Z3620,(R Z7350 u111 111),Z334⟩,⟨Z1135,(R (R Z5102 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1948,Z5998,Z1948,Z1948⟩,⟨(R u53 Z2728 53),(R Z6842 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3876,(R (R Z7476 u104 104) u111 111),(R u4 Z566 4)⟩,⟨Z1302,Z5386,Z1302,Z1302⟩,⟨(R u106 Z2176 106),Z6238,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u64 Z2874 64),(R Z6965 u104 104),(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4422 u32 32) u96 96),Z7697,(R u15 Z722 15)⟩,⟨Z1470,(R (R Z5600 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2351,Z6478,Z2351,Z2351⟩,⟨(R u121 Z3040 121),Z7068,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3451,(R Z7242 u104 104),(R u68 Z162 68)⟩,⟨Z1023,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1023,Z1023⟩,⟨Z1796,(R Z5751 u124 124),Z1796,Z1796⟩,⟨Z2602,Z6751,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z377 68),Z3691,(R Z7386 u104 104),(R u68 Z377 68)⟩,⟨Z1169,Z5165,Z1169,Z1169⟩,⟨Z1978,Z6046,Z1978,Z1978⟩,⟨(R u117 Z2748 117),Z6879,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u15 Z615 15),(R Z3984 u78 78),(R Z7558 u111 111),(R u15 Z615 15)⟩,⟨Z1339,(R (R Z5438 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2207,(R Z6282 u111 111),Z2207,Z2207⟩,⟨(R u57 Z2920 57),Z6987,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4456 u32 32) u96 96),(R Z7738 u111 111),(R (R Z809 u79 79) u96 96)⟩,⟨Z1499,(R (R Z5628 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u106 Z2385 106),Z6542,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7114,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3255,(R Z7155 u111 111),(R u1 Z18 1)⟩,⟨Z899,Z4528,(R Z7812 u111 111),Z899⟩,⟨Z1553,(R (R Z5649 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u15 Z2420 15),Z6634,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨(R u65 Z213 65),Z3531,(R Z7287 u111 111),(R u65 Z213 65)⟩,⟨Z1090,(R Z4854 u78 78),Z1090,Z1090⟩,⟨(R u68 Z1853 68),Z5833,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2660,Z6781,Z2660,Z2660⟩⟩,⟨⟨(R Z466 u42 42),Z3741,Z7429,(R Z466 u42 42)⟩,⟨Z1215,(R (R Z5245 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2034,Z6130,Z2034,Z2034⟩,⟨(R u117 Z2785 117),(R Z6914 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z665,Z4167,Z7634,Z665⟩,⟨Z1384,(R (R Z5517 u32 32) u96 96),Z1384,Z1384⟩,⟨(R Z2264 u42 42),Z6342,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2945 121),(R Z7019 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 (R Z3289 u32 32) 64),(R Z7182 u104 104),(R u4 (R u1 Z38 1) 4)⟩,⟨Z958,(R Z4683 u124 124),Z958,Z958⟩,⟨(R (R Z1602 u79 79) u96 96),Z5691,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u64 Z2468 64),(R Z6692 u111 111),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R Z279 u78 78),Z3581,Z7332,(R Z279 u78 78)⟩,⟨Z1119,(R Z4890 u78 78),Z1119,Z1119⟩,⟨(R u117 Z1913 117),(R Z5872 u124 124),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2693,Z6819,Z2693,Z2693⟩⟩,⟨⟨(R Z544 u79 79),Z3823,Z7451,(R Z544 u79 79)⟩,⟨(R u121 Z1268 121),(R (R Z5344 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2125 121),Z6194,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2833 117),Z6937,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u15 Z710 15),Z4283,(R (R Z7675 u104 104) u111 111),(R u15 Z710 15)⟩,⟨(R Z1419 u32 32),(R Z5584 u124 124),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2320,Z6418,Z2320,Z2320⟩,⟨(R u57 Z3002 57),(R Z7050 u111 111),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3380,Z7220,(R u4 Z144 4)⟩,⟨(R u4 Z989 4),(R Z4794 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1738 u42 42),Z5723,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6734,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),Z3641,(R Z7356 u104 104),(R u4 Z341 4)⟩,⟨Z1151,(R (R Z5118 u32 32) u96 96),Z1151,Z1151⟩,⟨Z1959,Z6014,Z1959,Z1959⟩,⟨(R u53 Z2735 53),Z6846,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3881,(R Z7483 u111 111),(R u68 Z581 68)⟩,⟨Z1315,(R Z5416 u124 124),Z1315,Z1315⟩,⟨(R u106 Z2181 106),Z6253,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u64 Z2879 64),Z6971,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4438 u32 32) u96 96),Z7708,(R u15 Z728 15)⟩,⟨Z1474,(R (R Z5606 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2358,Z6493,Z2358,Z2358⟩,⟨(R u64 Z3064 64),Z7073,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3464,Z7248,(R u68 Z166 68)⟩,⟨(R u53 Z1033 53),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1814,(R Z5793 u124 124),Z1814,Z1814⟩,⟨Z2607,Z6755,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z415 65),Z3718,Z7393,(R u65 Z415 65)⟩,⟨Z1175,Z5188,Z1175,Z1175⟩,⟨Z1987,Z6062,Z1987,Z1987⟩,⟨(R u117 Z2752 117),Z6890,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z3999 u32 32) u78 78) u96 96),Z7576,(R (R Z647 u78 78) u79 79)⟩,⟨Z1347,(R (R Z5442 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2215,Z6298,Z2215,Z2215⟩,⟨(R u57 Z2928 57),Z6992,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4462 u32 32) u96 96),(R (R Z7756 u104 104) u111 111),(R u65 Z840 65)⟩,⟨Z1507,(R (R Z5632 u32 32) u96 96),Z1507,Z1507⟩,⟨(R Z2398 u78 78),Z6556,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u64 Z3170 64),Z7119,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3261 u111 111) u128 128),(R Z7161 u104 104),(R u65 Z24 65)⟩,⟨Z914,Z4600,(R Z7824 u111 111),Z914⟩,⟨(R u15 Z1567 15),Z5655,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2456,Z6646,Z2456,Z2456⟩⟩,⟨⟨Z225,Z3539,Z7297,Z225⟩,⟨Z1100,(R Z4868 u78 78),Z1100,Z1100⟩,⟨(R u68 Z1864 68),Z5837,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2665,Z6785,Z2665,Z2665⟩⟩,⟨⟨(R u106 Z482 106),Z3775,Z7434,(R u106 Z482 106)⟩,⟨(R Z1229 u96 96),Z5309,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2052,Z6150,Z2052,Z2052⟩,⟨(R u117 Z2789 117),Z6921,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z669,(R (R Z4202 u32 32) u96 96),Z7641,Z669⟩,⟨Z1389,(R Z5529 u124 124),Z1389,Z1389⟩,⟨(R u106 Z2270 106),Z6362,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z2951 57),(R Z7028 u111 111),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3331,Z7186,(R u68 (R u65 Z64 65) 68)⟩,⟨Z967,Z4719,Z967,Z967⟩,⟨(R u1 Z1663 1),Z5700,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,Z6714,Z2472,Z2472⟩⟩,⟨⟨(R u15 Z301 15),Z3586,(R Z7340 u111 111),(R u15 Z301 15)⟩,⟨Z1123,(R (R Z4898 u78 78) u124 124),Z1123,Z1123⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨Z2715,(R Z6826 u111 111),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z551 4),Z3854,(R Z7458 u111 111),(R u4 Z551 4)⟩,⟨(R u121 Z1276 121),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2164 106),(R Z6210 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2843 117),Z6942,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z714 15),(R (R Z4320 u32 32) u96 96),(R Z7685 u111 111),(R u15 Z714 15)⟩,⟨(R Z1441 u96 96),(R (R Z5589 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2330,Z6434,Z2330,Z2330⟩,⟨(R u57 Z3012 57),Z7057,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3417,Z7227,(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u106 Z1755 106),Z5731,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6739,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z3671,Z7366,(R u4 Z351 4)⟩,⟨Z1157,(R (R Z5123 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1970,(R Z6020 u111 111),Z1970,Z1970⟩,⟨(R u117 Z2739 117),(R Z6860 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z589 68),Z3886,(R Z7509 u111 111),(R u68 Z589 68)⟩,⟨Z1325,Z5424,Z1325,Z1325⟩,⟨(R u106 Z2185 106),Z6262,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2907 u128 128),Z6977,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z758,(R (R Z4443 u32 32) u96 96),(R Z7715 u111 111),Z758⟩,⟨Z1481,(R (R Z5619 u32 32) u96 96),Z1481,Z1481⟩,⟨Z2368,(R Z6510 u104 104),Z2368,Z2368⟩,⟨(R u64 Z3071 64),Z7078,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3471,Z7253,(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),(R Z4838 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,Z5800,Z1818,Z1818⟩,⟨Z2611,(R Z6761 u111 111),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z424 65),Z3724,Z7400,(R u65 Z424 65)⟩,⟨Z1179,(R (R Z5195 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2003,(R Z6078 u104 104),Z2003,Z2003⟩,⟨(R u53 Z2757 53),Z6897,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z653,(R Z4028 u78 78),Z7584,Z653⟩,⟨Z1364,(R Z5461 u124 124),Z1364,Z1364⟩,⟨Z2224,Z6312,Z2224,Z2224⟩,⟨(R u121 Z2933 121),Z6997,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4466 u32 32) u96 96),(R Z7763 u111 111),(R u65 Z851 65)⟩,⟨Z1517,(R (R Z5636 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u15 Z2405 15),Z6570,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3183,(R Z7125 u111 111),Z3183,Z3183⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3207 u128 128),Z7133,(R u1 Z7 1)⟩,⟨Z879,Z4499,(R Z7788 u111 111),Z879⟩,⟨Z1533,(R (R Z5642 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2413,Z6602,Z2413,Z2413⟩⟩,⟨⟨(R u1 Z176 1),Z3493,Z7263,(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),(R (R Z4846 u78 78) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),Z5812,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2639,Z6769,Z2639,Z2639⟩⟩,⟨⟨Z436,Z3730,Z7413,Z436⟩,⟨(R Z1203 u32 32),(R Z5232 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2026 u104 104),Z6102,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2762 53),Z6906,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z658,(R Z4043 u78 78),Z7601,Z658⟩,⟨Z1372,(R Z5500 u124 124),Z1372,Z1372⟩,⟨(R Z2237 u111 111),(R Z6326 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2938 121),Z7005,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3269 64),Z7168,(R u65 Z31 65)⟩,⟨Z935,Z4647,(R Z7838 u104 104),Z935⟩,⟨(R u15 Z1573 15),(R Z5677 u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2461,(R (R Z6664 u104 104) u111 111),Z2461,Z2461⟩⟩,⟨⟨Z249,Z3550,Z7303,Z249⟩,⟨Z1105,(R Z4882 u78 78),Z1105,Z1105⟩,⟨(R u53 Z1885 53),Z5855,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2671,Z6791,Z2671,Z2671⟩⟩,⟨⟨(R u15 Z512 15),Z3787,(R Z7441 u111 111),(R u15 Z512 15)⟩,⟨(R Z1234 u96 96),(R (R Z5327 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u57 Z2100 57),Z6172,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2810 53),Z6927,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z676,Z4238,(R Z7657 u111 111),Z676⟩,⟨Z1394,(R Z5563 u124 124),Z1394,Z1394⟩,⟨(R u106 Z2281 106),Z6382,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 Z2979 121),Z7041,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3352,Z7194,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R Z4754 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1706,Z5707,Z1706,Z1706⟩,⟨(R (R Z2502 u104 104) u111 111),(R Z6725 u104 104),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩⟩,⟨⟨Z330,Z3595,(R Z7347 u104 104),Z330⟩,⟨Z1128,(R (R Z5075 u32 32) u96 96),Z1128,Z1128⟩,⟨Z1939,Z5989,Z1939,Z1939⟩,⟨(R u53 Z2722 53),Z6835,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3873,(R Z7471 u111 111),(R u4 Z561 4)⟩,⟨Z1289,Z5369,Z1289,Z1289⟩,⟨(R u106 Z2173 106),Z6226,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2848 117),Z6960,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z719 15),Z4391,Z7693,(R u15 Z719 15)⟩,⟨Z1447,(R (R Z5596 u32 32) u96 96),Z1447,Z1447⟩,⟨(R Z2347 u111 111),Z6466,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u121 Z3037 121),Z7064,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3425,Z7238,(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,(R Z5744 u124 124),Z1782,Z1782⟩,⟨Z2598,Z6746,Z2598,Z2598⟩⟩,⟨⟨(R u68 Z366 68),Z3684,(R Z7383 u104 104),(R u68 Z366 68)⟩,⟨Z1164,Z5158,Z1164,Z1164⟩,⟨Z1975,Z6040,Z1975,Z1975⟩,⟨(R u117 Z2744 117),Z6874,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u15 Z602 15),Z3954,(R Z7536 u111 111),(R u15 Z602 15)⟩,⟨Z1336,(R (R Z5435 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2194,Z6276,Z2194,Z2194⟩,⟨(R u57 Z2916 57),Z6983,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4451 u32 32) u96 96),(R Z7724 u111 111),(R (R Z806 u78 78) u79 79)⟩,⟨Z1496,(R (R Z5624 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u106 Z2379 106),(R Z6522 u111 111),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7107,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u64 Z3219 64),(R Z7142 u111 111),(R u1 Z11 1)⟩,⟨Z888,Z4508,Z7801,Z888⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5646 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u15 Z2417 15),(R Z6618 u111 111),(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨(R u65 Z207 65),Z3505,(R (R Z7280 u104 104) u111 111),(R u65 Z207 65)⟩,⟨Z1077,(R Z4851 u78 78),Z1077,Z1077⟩,⟨(R u4 Z1837 4),Z5818,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2648,Z6775,Z2648,Z2648⟩⟩,⟨⟨Z461,Z3737,Z7425,Z461⟩,⟨(R Z1208 u32 32),(R (R Z5240 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2031,Z6118,Z2031,Z2031⟩,⟨(R u117 Z2782 117),(R Z6911 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z662,(R (R Z4139 u32 32) u96 96),(R (R Z7620 u104 104) u111 111),Z662⟩,⟨Z1377,(R (R Z5514 u32 32) u96 96),Z1377,Z1377⟩,⟨(R Z2241 u111 111),Z6336,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2942 121),Z7012,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3276 64),Z7178,Z35⟩,⟨Z948,Z4679,Z948,Z948⟩,⟨Z1597,(R Z5684 u124 124),Z1597,Z1597⟩,⟨Z2465,(R Z6680 u111 111),Z2465,Z2465⟩⟩,⟨⟨(R Z275 u78 78),Z3569,(R Z7317 u111 111),(R Z275 u78 78)⟩,⟨Z1114,(R (R Z4886 u78 78) u124 124),Z1114,Z1114⟩,⟨(R u117 Z1907 117),(R Z5866 u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2678,Z6808,Z2678,Z2678⟩⟩,⟨⟨(R Z540 u79 79),Z3803,Z7448,(R Z540 u79 79)⟩,⟨(R u57 Z1245 57),(R (R Z5340 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6185,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2820 53),Z6934,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4262 u32 32) u96 96),(R Z7670 u111 111),(R u15 Z707 15)⟩,⟨Z1404,Z5571,Z1404,Z1404⟩,⟨Z2316,Z6402,Z2316,Z2316⟩,⟨Z2999,(R Z7047 u104 104),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3359,(R Z7199 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z984 4),(R Z4780 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1734 u42 42),Z5720,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6731,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z3633,Z7351,(R u4 Z335 4)⟩,⟨Z1137,Z5107,Z1137,Z1137⟩,⟨Z1949,Z6002,Z1949,Z1949⟩,⟨(R u53 Z2729 53),Z6843,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3877,(R Z7477 u104 104),(R u68 Z574 68)⟩,⟨Z1305,Z5393,Z1305,Z1305⟩,⟨(R u106 Z2177 106),Z6242,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u64 Z2876 64),Z6966,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4423 u32 32) u96 96),(R Z7699 u104 104),(R u15 Z723 15)⟩,⟨Z1471,(R (R Z5601 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2352,(R Z6481 u111 111),Z2352,Z2352⟩,⟨(R u121 Z3041 121),Z7070,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3456,Z7243,(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1802,Z5752,Z1802,Z1802⟩,⟨Z2604,Z6752,Z2604,Z2604⟩⟩,⟨⟨Z387,Z3692,Z7388,Z387⟩,⟨Z1172,(R Z5169 u124 124),Z1172,Z1172⟩,⟨Z1982,Z6050,Z1982,Z1982⟩,⟨(R u117 Z2749 117),Z6884,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z644,(R Z3987 u78 78),Z7567,Z644⟩,⟨Z1340,(R (R Z5439 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2210,(R Z6284 u111 111),Z2210,Z2210⟩,⟨(R u57 Z2922 57),Z6988,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4458 u32 32) u96 96) u124 124),Z7749,(R (R Z810 u78 78) u96 96)⟩,⟨Z1500,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1500,Z1500⟩,⟨(R u106 Z2386 106),(R Z6546 u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7115 u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3258 u111 111) u128 128),(R Z7158 u104 104),(R u65 Z20 65)⟩,⟨Z908,Z4540,(R Z7819 u104 104),Z908⟩,⟨Z1564,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1564,Z1564⟩,⟨(R u15 Z2421 15),Z6638,(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨(R u65 Z214 65),Z3533,(R Z7290 u111 111),(R u65 Z214 65)⟩,⟨Z1093,(R Z4855 u78 78),Z1093,Z1093⟩,⟨(R u68 Z1854 68),Z5834,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2661,Z6782,Z2661,Z2661⟩⟩,⟨⟨Z469,Z3749,Z7430,Z469⟩,⟨Z1218,(R (R Z5246 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2035,Z6138,Z2035,Z2035⟩,⟨(R u117 Z2786 117),Z6915,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z666,Z4175,Z7638,Z666⟩,⟨Z1386,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1386,Z1386⟩,⟨Z2267,Z6350,Z2267,Z2267⟩,⟨(R u57 Z2947 57),(R Z7023 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3317,Z7183,(R u4 (R u1 Z39 1) 4)⟩,⟨Z961,Z4696,Z961,Z961⟩,⟨(R (R Z1603 u79 79) u96 96),Z5693,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2469,Z6694,Z2469,Z2469⟩⟩,⟨⟨(R Z280 u78 78),Z3582,Z7333,(R Z280 u78 78)⟩,⟨Z1120,(R (R Z4891 u78 78) u124 124),Z1120,Z1120⟩,⟨(R u117 Z1914 117),Z5954,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2699,Z6821,Z2699,Z2699⟩⟩,⟨⟨(R Z545 u79 79),Z3830,(R Z7455 u104 104),(R Z545 u79 79)⟩,⟨(R u121 Z1270 121),(R (R Z5345 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2126 121),Z6200,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2834 117),Z6938,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u15 Z711 15),Z4311,(R Z7679 u111 111),(R u15 Z711 15)⟩,⟨(R Z1420 u32 32),(R Z5585 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2321,Z6422,Z2321,Z2321⟩,⟨(R u57 Z3003 57),Z7051,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3412,(R Z7221 u104 104),(R u4 Z145 4)⟩,⟨(R u4 Z990 4),(R Z4798 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u106 Z1743 106),Z5724,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6736,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z3642,Z7357,(R u4 Z345 4)⟩,⟨Z1153,(R (R Z5119 u32 32) u96 96),Z1153,Z1153⟩,⟨Z1967,Z6016,Z1967,Z1967⟩,⟨(R u53 Z2736 53),Z6852,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3882,Z7484,(R u68 Z583 68)⟩,⟨Z1317,Z5417,Z1317,Z1317⟩,⟨(R u106 Z2182 106),Z6254,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2892,Z6972,Z2892,Z2892⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4439 u32 32) u96 96),(R Z7712 u104 104),(R u15 Z729 15)⟩,⟨Z1475,(R (R Z5607 u32 32) u96 96),Z1475,Z1475⟩,⟨Z2362,Z6494,Z2362,Z2362⟩,⟨(R u64 Z3065 64),Z7074,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3465,Z7250,(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1815,Z5794,Z1815,Z1815⟩,⟨Z2608,(R Z6758 u104 104),Z2608,Z2608⟩⟩,⟨⟨(R u65 Z418 65),Z3719,(R Z7395 u111 111),(R u65 Z418 65)⟩,⟨Z1176,(R Z5190 u124 124),Z1176,Z1176⟩,⟨Z1995,Z6068,Z1995,Z1995⟩,⟨Z2753,Z6891,Z2753,Z2753⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7578,(R (R Z648 u78 78) u79 79)⟩,⟨Z1349,(R Z5451 u124 124),Z1349,Z1349⟩,⟨Z2217,Z6302,Z2217,Z2217⟩,⟨(R u57 Z2929 57),Z6994,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4463 u32 32) u96 96),(R Z7757 u104 104),(R u65 Z843 65)⟩,⟨Z1508,(R (R Z5633 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2402,(R Z6558 u111 111),Z2402,Z2402⟩,⟨(R u64 Z3171 64),(R Z7122 u104 104),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3263 u111 111),Z7163,(R u65 Z25 65)⟩,⟨Z915,Z4604,(R Z7827 u111 111),Z915⟩,⟨Z1568,Z5656,Z1568,Z1568⟩,⟨(R u64 Z2457 64),(R Z6654 u104 104),(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z228,Z3540,Z7298,Z228⟩,⟨Z1101,(R Z4875 u78 78),Z1101,Z1101⟩,⟨Z1871,Z5838,Z1871,Z1871⟩,⟨Z2666,(R Z6787 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R Z487 u78 78),Z3778,Z7435,(R Z487 u78 78)⟩,⟨(R Z1230 u96 96),(R Z5311 u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2053,Z6154,Z2053,Z2053⟩,⟨Z2806,Z6922,Z2806,Z2806⟩⟩,⟨⟨Z670,(R (R Z4203 u32 32) u96 96),(R Z7646 u104 104),Z670⟩,⟨Z1390,Z5531,Z1390,Z1390⟩,⟨(R u106 Z2272 106),Z6366,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z2953 57),(R Z7031 u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3337,Z7190,(R u68 (R u65 Z65 65) 68)⟩,⟨Z968,(R Z4724 u124 124),Z968,Z968⟩,⟨(R u65 Z1689 65),Z5703,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2473 64),Z6716,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨Z317,Z3589,Z7341,Z317⟩,⟨Z1124,(R (R Z4901 u78 78) u124 124),Z1124,Z1124⟩,⟨Z1925,Z5970,Z1925,Z1925⟩,⟨(R Z2716 u124 124),Z6827,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z554 4),Z3860,Z7459,(R u4 Z554 4)⟩,⟨(R u121 Z1277 121),(R (R Z5350 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2166 106),Z6214,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u117 Z2844 117),(R Z6943 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z715 15),Z4356,Z7688,(R u15 Z715 15)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5590 u32 32) u96 96),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R Z2342 u111 111),(R Z6437 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u57 Z3013 57),Z7058,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3418,Z7229,(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),(R Z4819 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1761,Z5733,Z1761,Z1761⟩,⟨Z2560,(R Z6742 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u4 Z352 4),Z3674,(R Z7367 u111 111),(R u4 Z352 4)⟩,⟨Z1158,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1158,Z1158⟩,⟨(R Z1971 u104 104),Z6022,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u117 Z2740 117),(R Z6866 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3889,Z7510,(R u68 Z590 68)⟩,⟨Z1326,Z5429,Z1326,Z1326⟩,⟨(R u106 Z2186 106),Z6266,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2908 u104 104),Z6978,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4444 u32 32) u96 96),(R Z7718 u104 104),(R u15 Z762 15)⟩,⟨Z1484,(R (R Z5620 u32 32) u96 96),Z1484,Z1484⟩,⟨(R Z2370 u42 42),Z6513,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3072,(R Z7079 u111 111),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3475,(R Z7254 u111 111),(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),(R Z4841 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1822 4),Z5801,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2613,Z6762,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z427 65),Z3725,Z7401,(R u65 Z427 65)⟩,⟨Z1180,(R (R Z5209 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2016,Z6082,Z2016,Z2016⟩,⟨(R u53 Z2758 53),(R Z6898 u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z654,(R Z4032 u78 78),(R Z7585 u111 111),Z654⟩,⟨Z1365,Z5481,Z1365,Z1365⟩,⟨Z2225,Z6314,Z2225,Z2225⟩,⟨(R u121 Z2934 121),(R Z6998 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z859,(R (R Z4467 u32 32) u96 96),Z7764,Z859⟩,⟨Z1518,(R (R Z5637 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u15 Z2408 15),(R Z6578 u104 104),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3203,Z7126,Z3203,Z3203⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3208 u128 128),(R Z7134 u111 111),(R u1 Z8 1)⟩,⟨Z882,Z4500,(R Z7794 u111 111),Z882⟩,⟨Z1535,(R (R Z5643 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u15 Z2414 15),(R Z6606 u104 104),(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨(R u1 Z180 1),Z3495,(R Z7269 u111 111),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R Z4847 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),Z5813,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2645,Z6770,Z2645,Z2645⟩⟩,⟨⟨Z440,Z3732,(R Z7420 u111 111),Z440⟩,⟨Z1205,(R (R Z5235 u32 32) u96 96),Z1205,Z1205⟩,⟨(R (R Z2027 u104 104) u111 111),Z6106,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u53 Z2763 53),Z6907,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z659,(R Z4047 u78 78),(R Z7602 u111 111),Z659⟩,⟨Z1373,(R (R Z5510 u32 32) u96 96),Z1373,Z1373⟩,⟨(R Z2238 u111 111),(R Z6328 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2939 121),(R Z7006 u111 111),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 Z3270 64),Z7173,(R u65 Z32 65)⟩,⟨Z938,Z4659,(R (R Z7840 u104 104) u111 111),Z938⟩,⟨Z1590,Z5678,Z1590,Z1590⟩,⟨(R u64 Z2462 64),(R Z6666 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z250,Z3563,(R Z7304 u111 111),Z250⟩,⟨Z1107,(R Z4883 u78 78),Z1107,Z1107⟩,⟨(R u117 Z1900 117),Z5858,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2672,Z6796,Z2672,Z2672⟩⟩,⟨⟨Z517,Z3789,Z7444,Z517⟩,⟨Z1235,Z5329,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6174,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2817 53),Z6928,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z677,(R Z4242 u124 124),(R Z7661 u104 104),Z677⟩,⟨Z1396,Z5564,Z1396,Z1396⟩,⟨(R Z2293 u124 124),Z6386,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7042,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3353,(R Z7196 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1712,Z5717,Z1712,Z1712⟩,⟨(R (R Z2503 u111 111) u128 128),Z6726,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R Z332 u79 79),Z3596,Z7348,(R Z332 u79 79)⟩,⟨Z1129,Z5084,Z1129,Z1129⟩,⟨Z1942,Z5990,Z1942,Z1942⟩,⟨(R u53 Z2724 53),(R Z6836 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3874,(R Z7474 u104 104),(R u4 Z563 4)⟩,⟨Z1299,Z5371,Z1299,Z1299⟩,⟨(R u106 Z2174 106),Z6234,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2859,Z6961,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z720 15),Z4395,(R Z7694 u111 111),(R u15 Z720 15)⟩,⟨Z1450,(R (R Z5597 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2348,(R Z6470 u104 104),Z2348,Z2348⟩,⟨(R u121 Z3038 121),(R Z7065 u111 111),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3427,Z7239,(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1787,Z5748,Z1787,Z1787⟩,⟨Z2599,Z6748,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z371 68),Z3686,(R Z7384 u104 104),(R u68 Z371 68)⟩,⟨Z1165,Z5161,Z1165,Z1165⟩,⟨(R Z1976 u104 104),Z6042,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2745 117),(R Z6875 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u15 Z603 15),Z3958,(R Z7549 u111 111),(R u15 Z603 15)⟩,⟨Z1337,(R (R Z5436 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2196,Z6278,Z2196,Z2196⟩,⟨(R u57 Z2917 57),Z6985,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R Z4454 u32 32) u96 96),(R Z7727 u111 111),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1497,(R (R Z5625 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u106 Z2380 106),Z6526,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7108,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 Z3221 64),Z7143,(R u1 Z12 1)⟩,⟨Z895,Z4512,(R (R Z7805 u104 104) u111 111),Z895⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5647 u32 32) u96 96) u124 124),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2418,Z6622,Z2418,Z2418⟩⟩,⟨⟨(R u65 Z208 65),Z3527,(R Z7281 u104 104),(R u65 Z208 65)⟩,⟨Z1087,(R Z4852 u78 78),Z1087,Z1087⟩,⟨(R u4 Z1838 4),Z5821,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2649,(R Z6776 u111 111),Z2649,Z2649⟩⟩,⟨⟨(R Z462 u42 42),Z3738,Z7426,(R Z462 u42 42)⟩,⟨Z1209,(R (R Z5243 u32 32) u96 96),Z1209,Z1209⟩,⟨Z2032,Z6122,Z2032,Z2032⟩,⟨(R u117 Z2783 117),Z6912,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z663,(R (R Z4140 u32 32) u96 96),(R Z7624 u111 111),Z663⟩,⟨Z1379,(R (R Z5515 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2242,(R Z6338 u111 111),Z2242,Z2242⟩,⟨(R u121 Z2943 121),(R Z7013 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 Z3278 64),Z7179,(R u4 (R u1 Z36 1) 4)⟩,⟨Z954,Z4680,Z954,Z954⟩,⟨(R (R Z1600 u79 79) u96 96),Z5685,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u64 Z2466 64),Z6682,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R Z276 u78 78),Z3575,Z7328,(R Z276 u78 78)⟩,⟨Z1116,(R Z4887 u78 78),Z1116,Z1116⟩,⟨(R u117 Z1909 117),(R Z5867 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2681,(R Z6815 u111 111),Z2681,Z2681⟩⟩,⟨⟨(R Z541 u79 79),Z3806,Z7449,(R Z541 u79 79)⟩,⟨(R u57 Z1248 57),(R (R Z5341 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z6186,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2821 53),Z6935,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4263 u32 32) u96 96),(R Z7673 u104 104),(R u15 Z708 15)⟩,⟨(R Z1415 u32 32),Z5582,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2318,Z6410,Z2318,Z2318⟩,⟨(R u57 Z3000 57),Z7048,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3373,Z7200,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z986 4),(R Z4784 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1735,Z5721,Z1735,Z1735⟩,⟨Z2507,Z6732,Z2507,Z2507⟩⟩,⟨⟨(R u4 Z339 4),Z3637,Z7353,(R u4 Z339 4)⟩,⟨Z1141,Z5111,Z1141,Z1141⟩,⟨Z1955,(R Z6006 u104 104),Z1955,Z1955⟩,⟨(R u53 Z2731 53),Z6844,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3878,Z7479,(R u68 Z577 68)⟩,⟨Z1310,(R Z5394 u124 124),Z1310,Z1310⟩,⟨(R u106 Z2178 106),Z6246,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u64 Z2877 64),Z6967,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4426 u32 32) u96 96),Z7701,(R u15 Z724 15)⟩,⟨Z1472,(R (R Z5604 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2356,(R Z6482 u111 111),Z2356,Z2356⟩,⟨(R Z3050 u124 124),Z7071,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3458,(R Z7245 u111 111),(R u68 Z164 68)⟩,⟨(R u53 Z1030 53),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1808,Z5789,Z1808,Z1808⟩,⟨Z2605,Z6753,Z2605,Z2605⟩⟩,⟨⟨(R u1 Z389 1),Z3694,(R Z7389 u111 111),(R u1 Z389 1)⟩,⟨Z1173,Z5170,Z1173,Z1173⟩,⟨Z1984,Z6054,Z1984,Z1984⟩,⟨(R u117 Z2750 117),Z6885,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z645,(R Z3991 u78 78),Z7574,Z645⟩,⟨Z1341,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1341,Z1341⟩,⟨Z2212,Z6286,Z2212,Z2212⟩,⟨(R u57 Z2926 57),(R Z6989 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z7751 u111 111),(R u1 Z814 1)⟩,⟨Z1505,(R (R Z5630 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2388,Z6550,Z2388,Z2388⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7116,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3259 u128 128),(R Z7159 u104 104),(R u65 Z21 65)⟩,⟨Z911,Z4552,(R (R Z7820 u104 104) u111 111),Z911⟩,⟨(R u15 Z1565 15),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2454,(R Z6642 u111 111),Z2454,Z2454⟩⟩,⟨⟨(R u65 Z218 65),Z3536,Z7295,(R u65 Z218 65)⟩,⟨Z1097,(R Z4857 u78 78),Z1097,Z1097⟩,⟨(R u68 Z1859 68),(R Z5835 u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2662,Z6783,Z2662,Z2662⟩⟩,⟨⟨(R u106 Z470 106),Z3756,(R Z7431 u111 111),(R u106 Z470 106)⟩,⟨Z1221,(R Z5265 u124 124),Z1221,Z1221⟩,⟨Z2038,Z6142,Z2038,Z2038⟩,⟨(R u117 Z2787 117),Z6917,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z667,(R Z4178 u124 124),Z7639,Z667⟩,⟨Z1387,(R (R Z5519 u32 32) u96 96),Z1387,Z1387⟩,⟨(R Z2268 u42 42),Z6354,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2948 57),(R (R Z7024 u104 104) u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3319,Z7184,(R u68 (R u65 Z62 65) 68)⟩,⟨Z964,(R Z4697 u124 124),Z964,Z964⟩,⟨(R (R Z1604 u79 79) u96 96),Z5698,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u64 Z2470 64),(R Z6702 u111 111),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z281,Z3583,(R Z7337 u104 104),Z281⟩,⟨Z1121,(R Z4894 u78 78),Z1121,Z1121⟩,⟨(R u117 Z1917 117),Z5958,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2713 u124 124),(R Z6823 u104 104),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z546,Z3833,Z7456,Z546⟩,⟨(R u121 Z1271 121),(R (R Z5346 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2128 121),Z6202,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2835 117),(R Z6940 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z4318 u32 32) u96 96),(R Z7682 u111 111),(R u15 Z712 15)⟩,⟨Z1422,Z5586,Z1422,Z1422⟩,⟨Z2326,(R Z6426 u104 104),Z2326,Z2326⟩,⟨(R u57 Z3010 57),Z7053,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3413,Z7223,(R u4 Z146 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1744,Z5725,Z1744,Z1744⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6737,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z346 4),Z3647,Z7358,(R u4 Z346 4)⟩,⟨Z1154,(R (R Z5120 u32 32) u96 96),Z1154,Z1154⟩,⟨Z1968,(R Z6017 u111 111),Z1968,Z1968⟩,⟨(R u117 Z2737 117),(R Z6853 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3883,(R Z7486 u111 111),(R u68 Z586 68)⟩,⟨Z1319,(R (R Z5418 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u106 Z2183 106),Z6256,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2898,Z6973,Z2898,Z2898⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4441 u32 32) u96 96),Z7713,(R u15 Z730 15)⟩,⟨Z1476,(R (R Z5617 u32 32) u96 96),Z1476,Z1476⟩,⟨Z2363,Z6502,Z2363,Z2363⟩,⟨(R u64 Z3069 64),(R Z7076 u104 104),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3467,(R Z7251 u104 104),(R u68 Z168 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1816,Z5795,Z1816,Z1816⟩,⟨Z2609,Z6759,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z421 65),Z3721,Z7398,(R u65 Z421 65)⟩,⟨Z1177,(R Z5191 u124 124),Z1177,Z1177⟩,⟨Z1998,Z6070,Z1998,Z1998⟩,⟨(R u53 Z2754 53),Z6892,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4016 u78 78),Z7580,(R (R Z649 u78 78) u79 79)⟩,⟨Z1358,Z5452,Z1358,Z1358⟩,⟨Z2219,Z6306,Z2219,Z2219⟩,⟨(R u121 Z2930 121),(R Z6995 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4464 u32 32) u96 96),(R Z7760 u111 111),(R u65 Z845 65)⟩,⟨Z1509,(R (R Z5634 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2403,(R Z6560 u111 111),Z2403,Z2403⟩,⟨(R u64 Z3173 64),Z7123,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u64 Z3265 64),(R Z7164 u111 111),(R u65 Z28 65)⟩,⟨Z916,Z4608,(R Z7833 u104 104),Z916⟩,⟨(R u15 Z1569 15),Z5661,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2458,(R Z6656 u104 104),Z2458,Z2458⟩⟩,⟨⟨Z237,Z3543,Z7299,Z237⟩,⟨Z1102,(R Z4876 u78 78),Z1102,Z1102⟩,⟨(R u53 Z1874 53),Z5839,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2667,Z6788,Z2667,Z2667⟩⟩,⟨⟨Z493,Z3780,(R Z7438 u104 104),Z493⟩,⟨Z1231,Z5313,Z1231,Z1231⟩,⟨Z2055,(R Z6158 u111 111),Z2055,Z2055⟩,⟨(R u53 Z2807 53),Z6923,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z671,Z4206,(R Z7649 u111 111),Z671⟩,⟨Z1391,Z5540,Z1391,Z1391⟩,⟨Z2273,Z6370,Z2273,Z2273⟩,⟨(R u57 Z2955 57),(R Z7034 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨Z88,Z3339,Z7191,Z88⟩,⟨Z969,(R Z4726 u124 124),Z969,Z969⟩,⟨(R u65 Z1698 65),Z5704,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u64 Z2474 64),Z6719,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z323,Z3591,Z7343,Z323⟩,⟨Z1125,(R (R Z4902 u78 78) u124 124),Z1125,Z1125⟩,⟨Z1931,Z5974,Z1931,Z1931⟩,⟨(R Z2717 u124 124),Z6829,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z555 4),Z3861,(R Z7462 u104 104),(R u4 Z555 4)⟩,⟨(R u121 Z1279 121),(R (R Z5351 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2167 106),Z6218,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u117 Z2845 117),Z6944,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4370 u32 32) u96 96),Z7690,(R u15 Z716 15)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5591 u32 32) u96 96),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R Z2344 u111 111),Z6442,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u57 Z3014 57),Z7059,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3420,(R Z7232 u104 104),(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R Z4822 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1765,Z5734,Z1765,Z1765⟩,⟨Z2576,Z6743,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z353 4),Z3675,(R Z7374 u111 111),(R u4 Z353 4)⟩,⟨Z1160,(R (R Z5125 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z1972 u104 104),Z6030,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u117 Z2741 117),(R Z6870 u104 104),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z3923 u32 32) u96 96),Z7512,(R u68 Z592 68)⟩,⟨Z1328,(R (R Z5431 u32 32) u96 96),Z1328,Z1328⟩,⟨(R u106 Z2187 106),(R Z6270 u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z6979 u111 111),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4446 u32 32) u96 96),(R Z7719 u104 104),(R u15 Z765 15)⟩,⟨Z1485,(R (R Z5621 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u106 Z2375 106),Z6514,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3076,Z7080,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3488,(R Z7259 u104 104),(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),(R Z4842 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1825 4),(R Z5804 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2623,Z6764,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z428 65),Z3726,Z7407,(R u65 Z428 65)⟩,⟨Z1181,Z5213,Z1181,Z1181⟩,⟨Z2022,(R Z6090 u111 111),Z2022,Z2022⟩,⟨(R u53 Z2759 53),Z6901,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z655,(R Z4035 u78 78),Z7586,Z655⟩,⟨Z1367,Z5486,Z1367,Z1367⟩,⟨Z2230,Z6316,Z2230,Z2230⟩,⟨(R u121 Z2935 121),Z7002,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z864,(R (R Z4468 u32 32) u96 96),(R Z7779 u111 111),Z864⟩,⟨Z1519,(R (R Z5638 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u15 Z2410 15),Z6582,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3204,Z7128,Z3204,Z3204⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3209,Z7135,(R u1 Z9 1)⟩,⟨Z885,(R Z4502 u124 124),(R Z7797 u104 104),Z885⟩,⟨Z1544,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1544,Z1544⟩,⟨Z2415,Z6610,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z202 65),Z3498,(R Z7275 u111 111),(R u65 Z202 65)⟩,⟨Z1070,(R Z4848 u78 78),Z1070,Z1070⟩,⟨(R u4 Z1834 4),(R Z5815 u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2646,(R Z6773 u104 104),Z2646,Z2646⟩⟩,⟨⟨Z446,Z3733,Z7423,Z446⟩,⟨(R Z1206 u32 32),(R (R Z5238 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6110,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u117 Z2780 117),Z6908,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z660,Z4122,(R Z7609 u111 111),Z660⟩,⟨Z1374,(R (R Z5512 u32 32) u96 96),Z1374,Z1374⟩,⟨Z2239,Z6330,Z2239,Z2239⟩,⟨(R u121 Z2940 121),Z7009,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u64 Z3272 64),Z7176,(R u65 Z33 65)⟩,⟨Z940,Z4671,(R Z7846 u111 111),Z940⟩,⟨Z1592,Z5680,Z1592,Z1592⟩,⟨Z2463,Z6674,Z2463,Z2463⟩⟩,⟨⟨Z251,Z3566,Z7305,Z251⟩,⟨Z1110,(R Z4884 u78 78),Z1110,Z1110⟩,⟨(R u117 Z1903 117),(R Z5860 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2675,Z6802,Z2675,Z2675⟩⟩,⟨⟨Z529,Z3791,Z7445,Z529⟩,⟨(R u57 Z1239 57),Z5336,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6178,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2818 53),(R Z6929 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z678,Z4250,Z7663,Z678⟩,⟨Z1398,Z5565,Z1398,Z1398⟩,⟨Z2295,(R Z6390 u111 111),Z2295,Z2295⟩,⟨(R u121 Z2981 121),Z7043,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3355,Z7197,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1718,Z5718,Z1718,Z1718⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6727,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R Z333 u79 79),Z3613,Z7349,(R Z333 u79 79)⟩,⟨Z1134,Z5087,Z1134,Z1134⟩,⟨Z1945,Z5994,Z1945,Z1945⟩,⟨(R u53 Z2725 53),Z6839,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3875,(R Z7475 u104 104),(R u4 Z564 4)⟩,⟨Z1300,Z5383,Z1300,Z1300⟩,⟨(R u106 Z2175 106),Z6236,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u64 Z2868 64),Z6964,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u15 Z721 15),Z4419,Z7695,(R u15 Z721 15)⟩,⟨Z1469,(R (R Z5599 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2350,Z6474,Z2350,Z2350⟩,⟨(R u121 Z3039 121),Z7066,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3430,Z7241,(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1790,(R Z5750 u124 124),Z1790,Z1790⟩,⟨Z2601,Z6749,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z372 68),Z3690,(R (R Z7385 u104 104) u111 111),(R u68 Z372 68)⟩,⟨Z1167,Z5164,Z1167,Z1167⟩,⟨Z1977,Z6044,Z1977,Z1977⟩,⟨(R u117 Z2747 117),(R Z6878 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z609,(R Z3982 u78 78),(R (R Z7554 u104 104) u111 111),Z609⟩,⟨Z1338,(R (R Z5437 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2198,Z6280,Z2198,Z2198⟩,⟨(R u57 Z2918 57),(R Z6986 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R Z4455 u32 32) u96 96),(R Z7730 u111 111),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨Z1498,(R (R Z5626 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2382,Z6538,Z2382,Z2382⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7112 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3237,(R Z7149 u111 111),(R u1 Z15 1)⟩,⟨Z897,Z4520,(R Z7806 u104 104),Z897⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5648 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u15 Z2419 15),(R Z6630 u104 104),(R u15 Z2419 15),(R u15 Z2419 15)⟩⟩,⟨⟨(R u65 Z212 65),Z3530,(R Z7284 u111 111),(R u65 Z212 65)⟩,⟨Z1088,(R Z4853 u78 78),Z1088,Z1088⟩,⟨(R u68 Z1848 68),Z5822,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2658,Z6777,Z2658,Z2658⟩⟩,⟨⟨(R Z464 u42 42),Z3739,(R Z7428 u104 104),(R Z464 u42 42)⟩,⟨Z1212,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1212,Z1212⟩,⟨Z2033,Z6126,Z2033,Z2033⟩,⟨(R u117 Z2784 117),Z6913,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z664,Z4143,Z7633,Z664⟩,⟨Z1381,(R (R Z5516 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2248,(R Z6340 u111 111),Z2248,Z2248⟩,⟨(R u121 Z2944 121),Z7018,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 Z3281 64),Z7180,(R u4 (R u1 Z37 1) 4)⟩,⟨Z956,(R Z4681 u124 124),Z956,Z956⟩,⟨(R Z1601 u96 96),Z5686,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2467,(R Z6690 u111 111),Z2467,Z2467⟩⟩,⟨⟨Z277,Z3577,(R Z7329 u111 111),Z277⟩,⟨Z1118,(R Z4889 u78 78),Z1118,Z1118⟩,⟨(R u117 Z1911 117),(R Z5869 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2683,Z6818,Z2683,Z2683⟩⟩,⟨⟨Z543,Z3809,(R Z7450 u111 111),Z543⟩,⟨(R u121 Z1265 121),(R (R Z5343 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2123 121),Z6190,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2822 53),Z6936,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u15 Z709 15),Z4272,(R Z7674 u104 104),(R u15 Z709 15)⟩,⟨Z1418,Z5583,Z1418,Z1418⟩,⟨Z2319,Z6414,Z2319,Z2319⟩,⟨(R u57 Z3001 57),Z7049,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3375,(R Z7212 u111 111),(R u4 Z143 4)⟩,⟨(R u4 Z987 4),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1736 u42 42),(R Z5722 u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6733,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),Z3639,Z7355,(R u4 Z340 4)⟩,⟨Z1146,Z5113,Z1146,Z1146⟩,⟨Z1957,Z6010,Z1957,Z1957⟩,⟨(R u53 Z2732 53),(R Z6845 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3879,(R Z7480 u111 111),(R u68 Z580 68)⟩,⟨Z1311,Z5413,Z1311,Z1311⟩,⟨(R u106 Z2180 106),Z6250,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2878,(R Z6968 u111 111),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4427 u32 32) u96 96),(R Z7702 u111 111),(R u15 Z725 15)⟩,⟨Z1473,(R (R (R Z5605 u32 32) u96 96) u124 124),Z1473,Z1473⟩,⟨Z2357,Z6486,Z2357,Z2357⟩,⟨(R u64 Z3058 64),Z7072,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3462,Z7246,(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1813,Z5792,Z1813,Z1813⟩,⟨Z2606,Z6754,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z392 1),Z3696,(R Z7392 u111 111),(R u1 Z392 1)⟩,⟨Z1174,Z5171,Z1174,Z1174⟩,⟨Z1986,Z6058,Z1986,Z1986⟩,⟨(R u117 Z2751 117),Z6886,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z3998 u32 32) u78 78) u96 96),(R Z7575 u111 111),(R (R Z646 u78 78) u79 79)⟩,⟨Z1346,(R (R Z5441 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2214,Z6294,Z2214,Z2214⟩,⟨(R u57 Z2927 57),Z6990,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4460 u32 32) u96 96) u124 124),(R Z7754 u104 104),(R u1 Z817 1)⟩,⟨Z1506,(R (R Z5631 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u106 Z2391 106),Z6554,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3158,Z7118,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3260 u111 111) u128 128),(R (R Z7160 u104 104) u111 111),(R u65 Z22 65)⟩,⟨Z913,Z4596,(R Z7821 u104 104),Z913⟩,⟨Z1566,(R (R Z5652 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2455,(R Z6644 u111 111),Z2455,Z2455⟩⟩,⟨⟨(R u65 Z219 65),Z3538,Z7296,(R u65 Z219 65)⟩,⟨Z1098,(R Z4858 u78 78),Z1098,Z1098⟩,⟨(R u68 Z1860 68),(R Z5836 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2663,Z6784,Z2663,Z2663⟩⟩,⟨⟨(R u106 Z476 106),Z3763,Z7432,(R u106 Z476 106)⟩,⟨Z1224,Z5294,Z1224,Z1224⟩,⟨Z2044,(R Z6146 u104 104),Z2044,Z2044⟩,⟨(R u117 Z2788 117),Z6920,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z668,Z4183,(R Z7640 u111 111),Z668⟩,⟨Z1388,(R (R Z5520 u32 32) u96 96),Z1388,Z1388⟩,⟨(R u106 Z2269 106),Z6358,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z2950 57),(R Z7025 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3321,(R Z7185 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨Z966,(R Z4699 u124 124),Z966,Z966⟩,⟨(R Z1605 u79 79),(R Z5699 u124 124),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u64 Z2471 64),Z6713,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u15 Z290 15),Z3585,Z7339,(R u15 Z290 15)⟩,⟨Z1122,(R (R Z4895 u78 78) u124 124),Z1122,Z1122⟩,⟨Z1919,Z5962,Z1919,Z1919⟩,⟨(R Z2714 u124 124),Z6825,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z548 4),Z3837,Z7457,(R u4 Z548 4)⟩,⟨(R u121 Z1274 121),(R (R Z5348 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2163 106),Z6206,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u117 Z2836 117),Z6941,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4319 u32 32) u96 96),Z7683,(R u15 Z713 15)⟩,⟨Z1423,(R (R Z5587 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2328,Z6430,Z2328,Z2328⟩,⟨(R u57 Z3011 57),Z7056,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3415,(R Z7224 u111 111),(R u4 Z147 4)⟩,⟨(R u68 Z1002 68),(R Z4806 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u106 Z1749 106),Z5730,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6738,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z3651,(R Z7359 u111 111),(R u4 Z347 4)⟩,⟨Z1155,(R (R Z5121 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1969,(R Z6018 u111 111),Z1969,Z1969⟩,⟨(R u117 Z2738 117),Z6854,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3885,Z7490,(R u68 Z587 68)⟩,⟨Z1320,Z5422,Z1320,Z1320⟩,⟨(R u106 Z2184 106),Z6260,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z6976 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4442 u32 32) u96 96),Z7714,(R u15 Z731 15)⟩,⟨Z1479,(R (R Z5618 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2364,Z6506,Z2364,Z2364⟩,⟨(R u64 Z3070 64),Z7077,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3470,Z7252,(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1817,Z5798,Z1817,Z1817⟩,⟨Z2610,Z6760,Z2610,Z2610⟩⟩,⟨⟨(R u65 Z422 65),Z3722,Z7399,(R u65 Z422 65)⟩,⟨Z1178,Z5192,Z1178,Z1178⟩,⟨Z2001,Z6074,Z2001,Z2001⟩,⟨(R u53 Z2755 53),Z6896,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4023 u78 78),(R Z7582 u104 104),(R Z651 u79 79)⟩,⟨Z1363,Z5453,Z1363,Z1363⟩,⟨Z2223,Z6310,Z2223,Z2223⟩,⟨(R u121 Z2932 121),Z6996,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4465 u32 32) u96 96),Z7761,(R u65 Z849 65)⟩,⟨Z1510,(R (R (R Z5635 u32 32) u96 96) u124 124),Z1510,Z1510⟩,⟨Z2404,Z6562,Z2404,Z2404⟩,⟨(R u64 Z3174 64),Z7124,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u64 Z3266 64),Z7165,(R u65 Z29 65)⟩,⟨Z917,(R Z4612 u124 124),(R (R Z7834 u104 104) u111 111),Z917⟩,⟨(R u15 Z1570 15),Z5662,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2459,(R Z6658 u104 104),Z2459,Z2459⟩⟩,⟨⟨Z243,Z3546,(R Z7301 u104 104),Z243⟩,⟨Z1103,(R (R Z4880 u78 78) u124 124),Z1103,Z1103⟩,⟨(R u53 Z1877 53),Z5843,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2668,Z6789,Z2668,Z2668⟩⟩,⟨⟨(R u15 Z500 15),Z3784,Z7439,(R u15 Z500 15)⟩,⟨(R Z1232 u96 96),(R (R Z5314 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2056,Z6162,Z2056,Z2056⟩,⟨(R u53 Z2808 53),Z6924,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z672,Z4222,Z7650,Z672⟩,⟨Z1392,Z5552,Z1392,Z1392⟩,⟨Z2275,Z6374,Z2275,Z2275⟩,⟨(R u121 Z2977 121),Z7037,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3341,Z7192,(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,(R Z4728 u124 124),Z970,Z970⟩,⟨(R u65 Z1700 65),(R Z5705 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z6720,Z2493,Z2493⟩⟩,⟨⟨(R Z328 u79 79),Z3593,Z7344,(R Z328 u79 79)⟩,⟨Z1126,(R Z4903 u78 78),Z1126,Z1126⟩,⟨Z1935,Z5978,Z1935,Z1935⟩,⟨(R Z2718 u124 124),Z6830,(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u4 Z557 4),Z3866,Z7463,(R u4 Z557 4)⟩,⟨(R u121 Z1280 121),Z5362,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2169 106),(R Z6222 u111 111),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u117 Z2846 117),Z6949,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4371 u32 32) u96 96),(R Z7691 u104 104),(R u15 Z717 15)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5594 u32 32) u96 96),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R Z2345 u111 111),Z6450,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u57 Z3015 57),(R Z7062 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3422,(R Z7235 u111 111),(R u4 Z155 4)⟩,⟨(R u68 Z1010 68),(R Z4824 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1770,Z5737,Z1770,Z1770⟩,⟨Z2581,Z6744,Z2581,Z2581⟩⟩,⟨⟨(R u68 Z361 68),Z3679,(R Z7380 u111 111),(R u68 Z361 68)⟩,⟨Z1161,(R (R Z5126 u32 32) u96 96),Z1161,Z1161⟩,⟨(R Z1973 u104 104),Z6034,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u117 Z2742 117),(R (R Z6871 u104 104) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z595,Z3930,Z7518,Z595⟩,⟨Z1331,(R (R Z5432 u32 32) u96 96),Z1331,Z1331⟩,⟨(R u106 Z2188 106),(R Z6272 u104 104),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R Z2910 u104 104) u128 128),Z6980,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4447 u32 32) u96 96),(R (R Z7720 u104 104) u111 111),(R Z784 u32 32)⟩,⟨Z1487,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1487,Z1487⟩,⟨Z2376,Z6517,Z2376,Z2376⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7097,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3489,Z7261,(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),(R Z4843 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1827 4),(R Z5808 u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2634,Z6767,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z430 65),Z3727,(R Z7408 u111 111),(R u65 Z430 65)⟩,⟨Z1182,(R (R Z5222 u32 32) u96 96),Z1182,Z1182⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6092 u111 111),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u53 Z2760 53),Z6902,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z656,(R (R Z4038 u78 78) u124 124),(R Z7594 u111 111),Z656⟩,⟨Z1368,Z5493,Z1368,Z1368⟩,⟨Z2235,Z6318,Z2235,Z2235⟩,⟨(R u121 Z2936 121),(R Z7003 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z871,Z4487,(R Z7782 u104 104),Z871⟩,⟨Z1520,(R (R Z5639 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u15 Z2411 15),(R Z6592 u111 111),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R Z3205 u128 128),(R Z7131 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35721 ok35721)
