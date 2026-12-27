import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s42290 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1711436585663037500) (lf 101165404979226) (lf 90117)) (node (lf 34636696870927) (lf 95666438078510) (lf 34636696870927) (lf 34636696870927)) (node (lf 11511025036863824265240) (lf 8043600170231632674868) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 972895731106496662) (lf 15234940950) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1646745) (lf 3211553) (lf 17181212708) (lf 1646745)) (node (lf 88859811084653856798556166) (lf 15301640197) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551866551) (lf 963870383869182006) (lf 140200551866551) (lf 140200551866551)) (node (lf 811075) (lf 1022424879901212728) (lf 811075) (lf 811075))) (node (node (lf 14027202705) (lf 3375437) (lf 118761215164496) (lf 14027202705)) (node (lf 103915460059277) (lf 1144040758115811430) (lf 103915460059277) (lf 103915460059277)) (node (lf 7047094345) (lf 126458467762266) (lf 7047094345) (lf 7047094345)) (node (lf 1941675) (lf 738667311011233804) (lf 1941675) (lf 1941675))) (node (node (lf 10805780631) (lf 3424633) (lf 10805780631) (lf 10805780631)) (node (lf 12550824099) (lf 7527082324569524437036) (lf 12550824099) (lf 12550824099)) (node (lf 14027432081) (lf 1135024762164019286) (lf 14027432081) (lf 14027432081)) (node (lf 2056371) (lf 6789194534027151147028) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1204359) (lf 1153061709118619838) (lf 91270202834976) (lf 1204359)) (node (lf 720663361889681550) (lf 1144013270325116980) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 34638576115739) (lf 8412634130898297126964) (lf 34638576115739) (lf 34638576115739)) (node (lf 103972048137830297584074776) (lf 124804905287706) (lf 103972048137830297584074776) (lf 103972048137830297584074776))) (node (node (lf 11476885643) (lf 3522861) (lf 140748629196838) (lf 11476885643)) (node (lf 3288670247) (lf 17046683655) (lf 3288670247) (lf 3288670247)) (node (lf 13624713411) (lf 12483035194) (lf 13624713411) (lf 13624713411)) (node (lf 134705812644005) (lf 1022431477373730878) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 14161240211) (lf 3490135) (lf 14161240211) (lf 14161240211)) (node (lf 34637904994343) (lf 9371756724247253647390) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107521035) (lf 16912449656) (lf 6107521035) (lf 6107521035)) (node (lf 1941677) (lf 7231799294908138962958) (lf 1941677) (lf 1941677))) (node (node (lf 10404224882845061103626) (lf 3408255) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 101716973740197) (lf 8043699245025388494892) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698602707) (lf 1022399588180606988) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 84672461881366) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1220741) (lf 3227913) (lf 107762877497376) (lf 1220741)) (node (lf 2617548835) (lf 1135007170581987382) (lf 2617548835) (lf 2617548835)) (node (lf 9224227823600260169882) (lf 1135006070466150452) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388194831515674) (lf 1022408385884373028) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 81604190059559036492267526) (lf 3408183) (lf 7969876246530466807864) (lf 81604190059559036492267526)) (node (lf 12416589993) (lf 117656670437462) (lf 12416589993) (lf 12416589993)) (node (lf 125908377182403) (lf 9298140900131284402234) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108013067185963174) (lf 124808529166416) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 7822230218758660702340) (lf 3490145) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 96218744414351) (lf 125354929586206) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124496039062568972) (lf 112158239883340) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17248886993) (lf 6789140487533087719438) (lf 17248886993) (lf 17248886993))) (node (node (lf 120409073868947) (lf 86870344859678) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638441930803) (lf 7822239238048180518958) (lf 34638441930803) (lf 34638441930803)) (node (lf 12544308436063486509076) (lf 1022405085873045518) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7986798647) (lf 7010510428015306260502) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 335897) (lf 3195157) (lf 7231916400593078714404) (lf 335897)) (node (lf 95119098552483) (lf 13690830855) (lf 95119098552483) (lf 95119098552483)) (node (lf 16980091061) (lf 12214796342) (lf 16980091061) (lf 16980091061)) (node (lf 69825364451359) (lf 1022435873809694758) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 5435957263) (lf 3195197) (lf 17181409340) (lf 5435957263)) (node (lf 11745452171) (lf 1144034161046044762) (lf 11745452171) (lf 11745452171)) (node (lf 15503794375) (lf 119860995244116) (lf 15503794375) (lf 15503794375)) (node (lf 1049465172316979368) (lf 140753059471464) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7895918115861830975622) (lf 3359083) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879686289) (lf 963857189729648670) (lf 11879686289) (lf 11879686289)) (node (lf 14027382927) (lf 1035944469373648980) (lf 14027382927) (lf 14027382927)) (node (lf 1007667) (lf 1044913185855619086) (lf 1007667) (lf 1007667))) (node (node (lf 103364428988556) (lf 918828890909671468) (lf 103364428988556) (lf 103364428988556)) (node (lf 101717107859607) (lf 138550143057966) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317923927) (lf 1022418280415428628) (lf 65427317923927) (lf 65427317923927)) (node (lf 13872496543862660726840) (lf 882787996645490710) (lf 13872496543862660726840) (lf 13872496543862660726840))))) (node (node (node (node (lf 155655) (lf 1153060609606910140) (lf 1153025968546758682) (lf 155655)) (node (lf 52231030431759) (lf 837768495663366196) (lf 52231030431759) (lf 52231030431759)) (node (lf 101717107974313) (lf 112162266251316) (lf 101717107974313) (lf 101717107974313)) (node (lf 1108003719927611542) (lf 140754333909014) (lf 1108003719927611542) (lf 1108003719927611542))) (node (node (lf 1006739467) (lf 3178789) (lf 7231952430489609371686) (lf 1006739467)) (node (lf 127005875314855) (lf 15436128358) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015642808479) (lf 1026920777310273590) (lf 105015642808479) (lf 105015642808479)) (node (lf 1859779) (lf 15235219512) (lf 1859779) (lf 1859779))) (node (node (lf 3422724115) (lf 3244369) (lf 127557845188696) (lf 3422724115)) (node (lf 103915728511117) (lf 1144052852743716988) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564270279) (lf 15301640288) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 792710506539778060) (lf 1663147) (lf 1663147))) (node (node (lf 12416393365) (lf 3539321) (lf 12416393365) (lf 12416393365)) (node (lf 33538930286643) (lf 819749698234925100) (lf 33538930286643) (lf 33538930286643)) (node (lf 14027432081) (lf 1026940569861783642) (lf 14027432081) (lf 14027432081)) (node (lf 9224480056518695862450) (lf 101165002326036) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1335435) (lf 17249059068) (lf 96767761055776) (lf 1335435)) (node (lf 855771350710796430) (lf 12214902838) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178115550791936065562) (lf 7896161325630509187124) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311374647496) (lf 1022413883174158368) (lf 119311374647496) (lf 119311374647496))) (node (node (lf 9887652990688889487364) (lf 3522863) (lf 103365904662576) (lf 9887652990688889487364)) (node (lf 3825541157) (lf 1135019265209892940) (lf 3825541157) (lf 3825541157)) (node (lf 8338874188302428700867) (lf 138550948364346) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8707908163813707907236) (lf 140750239850558) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 46732801155093) (lf 3277145) (lf 46732801155093) (lf 46732801155093)) (node (lf 34637770711055) (lf 8412535039611866890270) (lf 34637770711055) (lf 34637770711055)) (node (lf 13758980235) (lf 8412670172889455689804) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 8559964868217642598414) (lf 16980484301) (lf 16980484301))) (node (node (lf 12550660251) (lf 3539327) (lf 12550660251) (lf 12550660251)) (node (lf 103916265447573) (lf 8412670155297269645356) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569875) (lf 1022408384273760268) (lf 14698569875) (lf 14698569875)) (node (lf 16443547829) (lf 6789122477532624715798) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 122887) (lf 3178765) (lf 114359947362336) (lf 122887)) (node (lf 12013838499) (lf 12482723847) (lf 12013838499) (lf 12013838499)) (node (lf 68723570860077) (lf 9371981916323250487348) (lf 68723570860077) (lf 68723570860077)) (node (lf 137453652033690) (lf 1022421580024102948) (lf 137453652033690) (lf 137453652033690))) (node (node (lf 96217938927759) (lf 3178809) (lf 12348801080) (lf 96217938927759)) (node (lf 1400875) (lf 1035945570965700694) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 9298185936127558189114) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 118753900347480) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 84023517438318590189256710) (lf 3424613) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855780697969082510) (lf 139648580960286) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 112713566560397) (lf 9371981929517390020684) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753327947984) (lf 792711606051405838) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 12684894363) (lf 86870479274014) (lf 12684894363) (lf 12684894363)) (node (lf 34638441930775) (lf 102266258800686) (lf 34638441930775) (lf 34638441930775)) (node (lf 119311307415701) (lf 1022418280012775438) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783927) (lf 792716004097916950) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1187975) (lf 3326229) (lf 7969822192339821985828) (lf 1187975)) (node (lf 125906229436579) (lf 14227767303) (lf 125906229436579) (lf 125906229436579)) (node (lf 34638576148527) (lf 8043699250522946633782) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690018337) (lf 140752723427366) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 3288604689) (lf 3350935) (lf 1153040264614051902) (lf 3288604689)) (node (lf 1417261) (lf 126452897726560) (lf 1417261) (lf 1417261)) (node (lf 127008023044291) (lf 14228062292) (lf 127008023044291) (lf 127008023044291)) (node (lf 893003) (lf 6789041407241773760524) (lf 893003) (lf 893003))) (node (node (lf 1253401) (lf 3506539) (lf 1253401) (lf 1253401)) (node (lf 3959857203) (lf 8412697169198452523038) (lf 3959857203) (lf 3959857203)) (node (lf 13960298638) (lf 1026937271326900308) (lf 13960298638) (lf 13960298638)) (node (lf 111830139851395718072385586) (lf 6051252713483388846100) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18144022454287) (lf 94566926254124) (lf 18144022454287) (lf 18144022454287)) (node (lf 7010591510958326464662) (lf 954858786567913518) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232641372183) (lf 15234924564) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007707) (lf 972859989193064470) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 286739) (lf 69826438225983) (lf 17181130778) (lf 286739)) (node (lf 105014166282395) (lf 918833288956182580) (lf 105014166282395) (lf 105014166282395)) (node (lf 101717040857240) (lf 12080382004) (lf 101717040857240) (lf 101717040857240)) (node (lf 53332287348809) (lf 828747000475746330) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 5033385995) (lf 3162407) (lf 7010609516003201613862) (lf 5033385995)) (node (lf 127005875364007) (lf 983047) (lf 127005875364007) (lf 127005875364007)) (node (lf 860289795624386718) (lf 1026920778652483638) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 64328477483077) (lf 140752723574840) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 10134659219) (lf 3391829) (lf 2097246) (lf 10134659219)) (node (lf 130303739076749) (lf 95668115193886) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012101) (lf 17046683744) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 9396011020) (lf 7315693645) (lf 7315693645))) (node (node (lf 14564139161) (lf 3391869) (lf 14564139161) (lf 14564139161)) (node (lf 33538930286613) (lf 117659287601196) (lf 33538930286613) (lf 33538930286613)) (node (lf 5704933395) (lf 126451891093600) (lf 5704933395) (lf 5704933395)) (node (lf 8121131093) (lf 103364025614356) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1597603) (lf 3293443) (lf 101165807632416) (lf 1597603)) (node (lf 1297054836638023696) (lf 954863182198259717) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105016045559963) (lf 9298113875234985246772) (lf 105016045559963) (lf 105016045559963)) (node (lf 119311374549144) (lf 1022424878290599968) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 13758472331) (lf 3309873) (lf 17181311024) (lf 13758472331)) (node (lf 7046897705) (lf 1026937272199315540) (lf 7046897705) (lf 7046897705)) (node (lf 55531042054213) (lf 954865382027067450) (lf 55531042054213) (lf 55531042054213)) (node (lf 65427989127239) (lf 1044959921273897028) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10268876947) (lf 3473755) (lf 10268876947) (lf 10268876947)) (node (lf 91277957943850287122169894) (lf 8043618172535514284062) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698504387) (lf 9371909871923351961676) (lf 14698504387) (lf 14698504387)) (node (lf 7449927727) (lf 1153006176531857422) (lf 7449927727) (lf 7449927727))) (node (node (lf 12550627467) (lf 837756401035460638) (lf 12550627467) (lf 12550627467)) (node (lf 103915996881045) (lf 963864886311043116) (lf 103915996881045) (lf 103915996881045)) (node (lf 48933972369429) (lf 1022425976460066828) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523817079) (lf 87970996813846) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1171591) (lf 3293453) (lf 127554087092256) (lf 1171591)) (node (lf 8338730055520019054755) (lf 954865384510095418) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399665325) (lf 8412553067204515938358) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690034775) (lf 15235055652) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 10671480971) (lf 3309881) (lf 104466221613116) (lf 10671480971)) (node (lf 3154468899) (lf 1144031961552699399) (lf 3154468899) (lf 3154468899)) (node (lf 8412670172895966150788) (lf 119860458373196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500738633) (lf 140752723837016) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 100615985504407) (lf 3359079) (lf 100615985504407) (lf 100615985504407)) (node (lf 26941189365801) (lf 9371864810638310735902) (lf 26941189365801) (lf 26941189365801)) (node (lf 1062963875027697860) (lf 8412679184486756958292) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 140753059315888) (lf 104463134605326) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 10805747853) (lf 783720902088310828) (lf 10805747853) (lf 10805747853)) (node (lf 93696104730989123407855654) (lf 112161863598126) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 972894631594852500) (lf 1022435872199081998) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 66528440295513) (lf 1153022669743390742) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1187973) (lf 3277079) (lf 7969840206738331500580) (lf 1187973)) (node (lf 6641602578041397330052) (lf 14630469637) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705583) (lf 7896161326730020814902) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738332016672) (lf 1022435874480783408) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 10805715087) (lf 3227973) (lf 108864805060676) (lf 10805715087)) (node (lf 33538124849165) (lf 139646903238752) (lf 33538124849165) (lf 33538124849165)) (node (lf 4899528773) (lf 14362083414) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 1153003977374351372) (lf 909387) (lf 909387))) (node (node (lf 5972893719) (lf 3391859) (lf 5972893719) (lf 5972893719)) (node (lf 92484965266054652776169490) (lf 9371927861033094037534) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750395977) (lf 1144030862041350228) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007251) (lf 720657310548230164) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121431) (lf 1135001673023848492) (lf 34636831121431) (lf 34636831121431)) (node (lf 9076653869361651826838) (lf 95665565466670) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215052822) (lf 1022405086409916438) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056411) (lf 140747555454998) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 1204357) (lf 14093884496544365527102) (lf 90170691190816) (lf 1204357)) (node (lf 105014032031895) (lf 1026919680013271092) (lf 105014032031895) (lf 105014032031895)) (node (lf 1531963) (lf 138550545711156) (lf 1531963) (lf 1531963)) (node (lf 66526963769417) (lf 1022425977399590938) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 13624254603) (lf 3375405) (lf 118758396592166) (lf 13624254603)) (node (lf 8486322024707362447494) (lf 16912449543) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1144019320927797406) (lf 112162668904506) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 107598678058756990325784612) (lf 12617277500) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 10403111059) (lf 3539285) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486540) (lf 6862999530218191224862) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1663051) (lf 139653278580836) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 81373390077966) (lf 7315497005) (lf 7315497005))) (node (node (lf 50029859659787) (lf 3506557) (lf 50029859659787) (lf 50029859659787)) (node (lf 93091568025198314593337364) (lf 126455380754476) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 9372081021903331885156) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 114359142055956) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 172037) (lf 3547567) (lf 104464342564896) (lf 172037)) (node (lf 1297089471455625232) (lf 100064484393014) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224227824150620029098) (lf 963869284357554228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909840411) (lf 15235022880) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 112711552868493) (lf 3424565) (lf 103366441533496) (lf 112711552868493)) (node (lf 15637749927) (lf 1135023663390621780) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115941660810297348) (lf 963872582892437562) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214755541699262988326) (lf 1044959921408114758) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 12147957909) (lf 3318163) (lf 12147957909) (lf 12147957909)) (node (lf 97318524510351) (lf 116558836432926) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535388872717) (lf 9298140910026889052236) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906709681) (lf 7674566188674247294990) (lf 15906709681) (lf 15906709681))) (node (node (lf 120407194820755) (lf 10604306462) (lf 120407194820755) (lf 120407194820755)) (node (lf 9002839869819446395028) (lf 8412526041208705155118) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544182333624451366932) (lf 1044959917515800588) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800679) (lf 6789140491931134230550) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 139271) (lf 3244303) (lf 1153049058693939232) (lf 139271)) (node (lf 55528894341157) (lf 1026922978548154426) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100906021037) (lf 119858981978166) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690001951) (lf 1022418281623388198) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1187857) (lf 3440955) (lf 114361826410556) (lf 1187857)) (node (lf 12550774955) (lf 1035947769988956250) (lf 12550774955) (lf 12550774955)) (node (lf 12027736542807803314182) (lf 13691191372) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257865) (lf 2097251) (lf 15638257865) (lf 15638257865))) (node (node (lf 118208171532435) (lf 3539303) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526737) (lf 9298113863140357341214) (lf 97318524526737) (lf 97318524526737)) (node (lf 1062962225558880396) (lf 9371909876321398472788) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958515) (lf 118756785979406) (lf 958515) (lf 958515))) (node (node (lf 846764701211852940) (lf 11543085061) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 101717107957911) (lf 11677728814) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098997070629994644) (lf 140752723230734) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 13872496543863466164312) (lf 846759199626461206) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1253521) (lf 3244315) (lf 118758262374436) (lf 1253521)) (node (lf 8412526040113757855876) (lf 786437) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823216672799) (lf 954863184614424630) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401054597152) (lf 1022420481854636088) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 11879456909) (lf 3227975) (lf 118760544075846) (lf 11879456909)) (node (lf 97318390292645) (lf 125353252028516) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436416069) (lf 138552827412566) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 720652912501719052) (lf 614443) (lf 614443))) (node (node (lf 3825475609) (lf 3539315) (lf 3825475609) (lf 3825475609)) (node (lf 12148170899) (lf 1035914783767707678) (lf 12148170899) (lf 12148170899)) (node (lf 1513262256791060496) (lf 117655798022230) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2023635) (lf 90169885884436) (lf 2023635) (lf 2023635))) (node (node (lf 52231030448159) (lf 11677319175) (lf 52231030448159) (lf 52231030448159)) (node (lf 66524279136297) (lf 100067638165556) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804250415303) (lf 1022418280549646358) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675347516) (lf 87971265249306) (lf 14020088513050675347516) (lf 14020088513050675347516)))))) (node (node (node (node (node (lf 155653) (lf 1153060609606975724) (lf 828747000140202010) (lf 155653)) (node (lf 52228882915343) (lf 1135002772669693998) (lf 52228882915343) (lf 52228882915343)) (node (lf 94300641405253634983526424) (lf 8412535051706494795828) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1108004270019068054) (lf 124804636852246) (lf 1108004270019068054) (lf 1108004270019068054))) (node (node (lf 1646761) (lf 3244321) (lf 6789194543922755797030) (lf 1646761)) (node (lf 88859811120682653817520134) (lf 15301910628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911243935) (lf 8412697182392592056374) (lf 105015911243935) (lf 105015911243935)) (node (lf 811043) (lf 1022431476971077688) (lf 811043) (lf 811043))) (node (node (lf 1204243) (lf 3457357) (lf 13959413840) (lf 1204243)) (node (lf 103915728511141) (lf 1144040757645852679) (lf 103915728511141) (lf 103915728511141)) (node (lf 7047159881) (lf 14630715482) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 6789149493632830849036) (lf 1859787) (lf 1859787))) (node (node (lf 12416393367) (lf 3449251) (lf 12416393367) (lf 12416393367)) (node (lf 12550824083) (lf 100067101294636) (lf 12550824083) (lf 12550824083)) (node (lf 1712329) (lf 1144031961552978006) (lf 1712329) (lf 1712329)) (node (lf 1859795) (lf 6936768486617095995412) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1335431) (lf 140754603163838) (lf 1153012774809681952) (lf 1335431)) (node (lf 855771900802187414) (lf 837769590141796357) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 94905178124558541550665770) (lf 8486421107193269551156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297449857048) (lf 1044959918455324698) (lf 103972048137830297449857048) (lf 103972048137830297449857048))) (node (node (lf 13624369291) (lf 3408175) (lf 6936804530807277813808) (lf 13624369291)) (node (lf 3825541159) (lf 17046757502) (lf 3825541159) (lf 3825541159)) (node (lf 14161584323) (lf 125356808634426) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 972881979761164350) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7748434236364146507923) (lf 3178841) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189316623) (lf 100066161770526) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679563) (lf 17046683768) (lf 1679563) (lf 1679563)) (node (lf 16980484325) (lf 7305586271203111387150) (lf 16980484325) (lf 16980484325))) (node (node (lf 10404368998033136959498) (lf 3441023) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 103915996995749) (lf 918828888426643500) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134467) (lf 1022401787203895308) (lf 14430134467) (lf 14430134467)) (node (lf 16980549845) (lf 1153006177068728342) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1351813) (lf 3260681) (lf 882793494203629600) (lf 1351813)) (node (lf 3422855203) (lf 1135007170716205110) (lf 3422855203) (lf 3422855203)) (node (lf 1548349) (lf 1144013269855109172) (lf 1548349) (lf 1548349)) (node (lf 104576584825607806998102042) (lf 1022413883442593828) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 9961376916589078724614) (lf 3424567) (lf 1153030368606601272) (lf 9961376916589078724614)) (node (lf 15637815465) (lf 117656804655190) (lf 15637815465) (lf 15637815465)) (node (lf 117111747322053) (lf 1026922976333529146) (lf 117111747322053) (lf 117111747322053)) (node (lf 1044962122311188646) (lf 1044959922079203408) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (node (lf 105015105904783) (lf 126454441230366) (lf 105015105904783) (lf 105015105904783)) (node (lf 12249124497688531337228) (lf 1026932873280389196) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17248886961) (lf 738668410522861582) (lf 17248886961) (lf 17248886961))) (node (node (lf 8043618172539877081226) (lf 86870479077406) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 31339772796967) (lf 8043600166933097791534) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311307530389) (lf 1022407284896333838) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 91269531746326) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 598057) (lf 3227925) (lf 792723700679311396) (lf 598057)) (node (lf 99517145063587) (lf 13691314252) (lf 99517145063587) (lf 99517145063587)) (node (lf 16980091053) (lf 138550679928886) (lf 16980091053) (lf 16980091053)) (node (lf 69825364418591) (lf 15235072038) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 2214731789) (lf 3244349) (lf 108864402407486) (lf 2214731789)) (node (lf 12550758563) (lf 1144034161180262490) (lf 12550758563) (lf 12550758563)) (node (lf 127008023060679) (lf 14227865684) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 5903597691702104670220) (lf 909421) (lf 909421))) (node (node (lf 7896026202252887867526) (lf 3391851) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 797232803100295312) (lf 9298122870339612098590) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 13624729743) (lf 116556286394452) (lf 13624729743) (lf 13624729743)) (node (lf 811091) (lf 5903633724897170210836) (lf 811091) (lf 811091))) (node (node (lf 103364831641740) (lf 954857687928700972) (lf 103364831641740) (lf 103364831641740)) (node (lf 135802102669463) (lf 139649654702126) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 1022420479438716948) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496542763149099064) (lf 108861718052886) (lf 13872496542763149099064) (lf 13872496542763149099064))))) (node (node (node (node (lf 548871) (lf 1139548161054703804) (lf 118757591285786) (lf 548871)) (node (lf 86441664369572614550765582) (lf 12080021509) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 101717107974297) (lf 116560312827956) (lf 101717107974297) (lf 101717107974297)) (node (lf 1777753) (lf 1022405086678351898) (lf 1777753) (lf 1777753))) (node (node (lf 1812045835) (lf 3195173) (lf 101166210285606) (lf 1812045835)) (node (lf 100617059360931) (lf 15436144742) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551833775) (lf 100063611977782) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859747) (lf 12349038648) (lf 1859747) (lf 1859747))) (node (node (lf 5570207763) (lf 3260753) (lf 17181638744) (lf 5570207763)) (node (lf 130304812916909) (lf 1144052852273938439) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638012103) (lf 15435874400) (lf 15638012103) (lf 15638012103)) (node (lf 1126029664382959786) (lf 1153022669072302092) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 14563877013) (lf 3187075) (lf 14563877013) (lf 14563877013)) (node (lf 31339638579237) (lf 102266124582956) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728595) (lf 9298194960918998990938) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 1153022669609173012) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597579) (lf 3162371) (lf 792721501656055840) (lf 1597579)) (node (lf 1318945) (lf 12214255623) (lf 1318945) (lf 1318945)) (node (lf 94905178124557991190806554) (lf 8412670159695316156468) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 977398781112287384) (lf 1022418281220735008) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 9887797105876965343236) (lf 3211569) (lf 114361021104176) (lf 9887797105876965343236)) (node (lf 7046766629) (lf 1144026464464650316) (lf 7046766629) (lf 7046766629)) (node (lf 1613893) (lf 139650460008506) (lf 1613893) (lf 1613893)) (node (lf 9003056068993060733092) (lf 140754334236734) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 10182836929063844724740) (lf 3359067) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 61027123585063) (lf 8486322015906839314462) (lf 61027123585063) (lf 61027123585063)) (node (lf 1663171) (lf 8486457149184428113996) (lf 1663171) (lf 1663171)) (node (lf 16980484269) (lf 1153003977508569102) (lf 16980484269) (lf 16980484269))) (node (node (lf 14698143899) (lf 95666437472263) (lf 14698143899) (lf 14698143899)) (node (lf 134702859493557) (lf 8486457131592242069548) (lf 134702859493557) (lf 134702859493557)) (node (lf 8043744303020015894674) (lf 1022413881831981068) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443416757) (lf 7010483406417541988374) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 188423) (lf 3195149) (lf 118757993938976) (lf 188423)) (node (lf 11476983971) (lf 12483354682) (lf 11476983971) (lf 11476983971)) (node (lf 68723570810925) (lf 1144013269855305780) (lf 68723570810925) (lf 68723570810925)) (node (lf 137453651968154) (lf 1022425978070679588) (lf 137453651968154) (lf 137453651968154))) (node (node (lf 10671497359) (lf 3211577) (lf 127555697705016) (lf 10671497359)) (node (lf 3154485291) (lf 1035945571099918422) (lf 3154485291) (lf 3154485291)) (node (lf 7822338331541218279556) (lf 1135009369001230394) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 57731273498665) (lf 124809066037336) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 84023517546404981246148614) (lf 3457381) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855780697969049742) (lf 8412634118803669221406) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306155323589) (lf 1135019264605880396) (lf 130306155323589) (lf 130306155323589)) (node (lf 140753327947952) (lf 101164599672846) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 10403094669) (lf 1134993976576671774) (lf 10403094669) (lf 10403094669)) (node (lf 31339772698647) (lf 7896044228741662457902) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 1022421578547707918) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781975) (lf 6936804516513626652694) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1253511) (lf 3162391) (lf 101166076067876) (lf 1253511)) (node (lf 99517413531813) (lf 14228185172) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148511) (lf 8486421108292781178934) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332689952801) (lf 1022418282294476848) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5436088337) (lf 3547567) (lf 12751454270) (lf 5436088337)) (node (lf 33538393350181) (lf 8053850117) (lf 33538393350181) (lf 33538393350181)) (node (lf 15503909063) (lf 138552693194836) (lf 15503909063) (lf 15503909063)) (node (lf 892971) (lf 639588119208902668) (lf 892971) (lf 892971))) (node (node (lf 1677910037) (lf 3285391) (lf 1677910037) (lf 1677910037)) (node (lf 3959873587) (lf 8486484145493424947230) (lf 3959873587) (lf 3959873587)) (node (lf 13960265870) (lf 1035944470581657684) (lf 13960265870) (lf 13960265870)) (node (lf 2023669) (lf 6789122476433113088020) (lf 2023669) (lf 2023669))) (node (node (lf 34636831121435) (lf 1026915281966759980) (lf 34636831121435) (lf 34636831121435)) (node (lf 9076653869361651925158) (lf 963865985822670894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1044959918052671508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1007675) (lf 10067099670) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 548883) (lf 14093884496544902529118) (lf 140747823890458) (lf 548883)) (node (lf 88521357582479) (lf 954862085975212084) (lf 88521357582479) (lf 88521357582479)) (node (lf 833265998702641304) (lf 125356405981236) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 66526963769431) (lf 1022418280818081818) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 9597722763) (lf 3211559) (lf 103365233573926) (lf 9597722763)) (node (lf 6715398561535624495238) (lf 1106040) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1144019321196298414) (lf 9371972910223507357750) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731139018789) (lf 1022425979681292348) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10403094675) (lf 3424597) (lf 17181769832) (lf 10403094675)) (node (lf 6936768500368374268044) (lf 7527055295275178770462) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14564335817) (lf 126459138850916) (lf 14564335817) (lf 14564335817)) (node (lf 7315693613) (lf 17181016076) (lf 7315693613) (lf 7315693613))) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339638464533) (lf 119858310889516) (lf 31339638464533) (lf 31339638464533)) (node (lf 6107619411) (lf 1135033558256894048) (lf 6107619411) (lf 6107619411)) (node (lf 8121131061) (lf 846758100114833428) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 828750298675085344) (lf 7158066364012550996100)) (node (lf 10625756950164884619280) (lf 954863185486839862) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105015911276715) (lf 9371900851529957670964) (lf 105015911276715) (lf 105015911276715)) (node (lf 119311240331416) (lf 1022425977802244128) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 112711552835723) (lf 3195187) (lf 7010609525898806263864) (lf 112711552835723)) (node (lf 11342766245) (lf 1035944471454072916) (lf 11342766245) (lf 11342766245)) (node (lf 55531042086981) (lf 954865383637680186) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 1022435875957178438) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 12147925139) (lf 3490139) (lf 12147925139) (lf 12147925139)) (node (lf 91277957943850287122137102) (lf 8412553054010376405022) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698504331) (lf 981896875395989580) (lf 14698504331) (lf 14698504331)) (node (lf 8523735087) (lf 6493974567954688507918) (lf 8523735087) (lf 8523735087))) (node (node (lf 14698111115) (lf 10603446277) (lf 14698111115) (lf 14698111115)) (node (lf 6936804533563976614036) (lf 94566053838892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 46734814781461) (lf 1022431474018287628) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147495) (lf 720658410059857942) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1237127) (lf 3326221) (lf 17181179936) (lf 1237127)) (node (lf 1351717) (lf 963872583764852794) (lf 1351717) (lf 1351717)) (node (lf 12685107381) (lf 112162400469046) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701915) (lf 124805576376356) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 11745222795) (lf 3326265) (lf 107764756545596) (lf 11745222795)) (node (lf 3959808043) (lf 119855693693018) (lf 3959808043) (lf 3959808043)) (node (lf 8412670172896167501956) (lf 13690994764) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500738601) (lf 811102) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 118208171548823) (lf 3408231) (lf 118208171548823) (lf 118208171548823)) (node (lf 26941189365777) (lf 7896161313535881281566) (lf 26941189365777) (lf 26941189365777)) (node (lf 936861435992506508) (lf 8486466160781729382484) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974965) (lf 1153025967741452302) (lf 974965) (lf 974965))) (node (node (lf 12684894357) (lf 810742499852582956) (lf 12684894357) (lf 12684894357)) (node (lf 93696104730989123407855638) (lf 116559910174766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098997070630109332) (lf 15234875406) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 66528440295481) (lf 7010609507207108591638) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1253509) (lf 3326231) (lf 103365099356196) (lf 1253509)) (node (lf 8412490009117514285188) (lf 14630821978) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705567) (lf 954863183003811894) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457315872) (lf 15235153968) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 11879456911) (lf 3342661) (lf 118760409858116) (lf 11879456911)) (node (lf 90673421238059478307651620) (lf 139647037456480) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416071) (lf 125358687682646) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 1153006176397639692) (lf 909355) (lf 909355))) (node (node (lf 2214797333) (lf 3424627) (lf 2214797333) (lf 2214797333)) (node (lf 12282405043) (lf 1026907583170740254) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395921) (lf 981902372954128470) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007219) (lf 6493992585651732906004) (lf 2007219) (lf 2007219))) (node (node (lf 52229017165847) (lf 810743599364210734) (lf 52229017165847) (lf 52229017165847)) (node (lf 9076653868811560468630) (lf 1135002771931267118) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038389123694614) (lf 1022407285433204758) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056379) (lf 6051252716781923729434) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1335429) (lf 115457101795695841518534718) (lf 738678306127511584) (lf 1335429)) (node (lf 105014032031887) (lf 1035926879268028468) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638710399027) (lf 139650057355316) (lf 34638710399027) (lf 34638710399027)) (node (lf 66526963769369) (lf 1022431474957811738) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 10403045515) (lf 3391789) (lf 972868785286086694) (lf 10403045515)) (node (lf 8486322024707295297670) (lf 16912539772) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4765294659) (lf 116560715481146) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076771388835266596) (lf 15235252284) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 12013723795) (lf 3359063) (lf 12013723795) (lf 12013723795)) (node (lf 8707709974640019669132) (lf 98966650126366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107537483) (lf 15436021862) (lf 6107537483) (lf 6107537483)) (node (lf 1941733) (lf 666610816484802574) (lf 1941733) (lf 1941733))) (node (node (lf 50031738740763) (lf 3539325) (lf 50031738740763) (lf 50031738740763)) (node (lf 93091568007182266614972436) (lf 11543707692) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698586323) (lf 9372081023002843512934) (lf 14698586323) (lf 14698586323)) (node (lf 7852564565) (lf 9932881940) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 303109) (lf 3383707) (lf 1153025968949411872) (lf 303109)) (node (lf 10805829785) (lf 1026920779524898870) (lf 10805829785) (lf 10805829785)) (node (lf 9224227824150620029082) (lf 9371909858729212428340) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696389844703002698) (lf 124805307940896) (lf 12765696389844703002698) (lf 12765696389844703002698))) (node (node (lf 13758734477) (lf 3473717) (lf 846777891324133432) (lf 13758734477)) (node (lf 11879653541) (lf 1144030862511161428) (lf 11879653541) (lf 11879653541)) (node (lf 125907571876035) (lf 9298122885732774887482) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563297027211302) (lf 140752723689542) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14295441557) (lf 3375457) (lf 14295441557) (lf 14295441557)) (node (lf 105015240155303) (lf 117658348077086) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124497688531386436) (lf 9371927886321861476428) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17248919761) (lf 87970459942926) (lf 17248919761) (lf 17248919761))) (node (node (lf 102815008776331) (lf 918821194462494750) (lf 102815008776331) (lf 102815008776331)) (node (lf 9002857884217955877012) (lf 9371756733043346669614) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12544308436063486623764) (lf 1022398488803180558) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8523800663) (lf 90170020102166) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 204817) (lf 3260687) (lf 6789149506826970382372) (lf 204817)) (node (lf 88253503491431971867082756) (lf 1144016568860000314) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16980091067) (lf 12214599734) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701855) (lf 1022424878693253158) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1140973581) (lf 3473723) (lf 118759872987196) (lf 1140973581)) (node (lf 11611234443) (lf 1035947770123173978) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821732469624815622) (lf 138552156323916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257833) (lf 2097379) (lf 15638257833) (lf 15638257833))) (node (node (lf 118209782145171) (lf 3260777) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702701) (lf 8043744273325080887326) (lf 11879702701) (lf 11879702701)) (node (lf 1062963875027648652) (lf 8486484175180238897236) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 974947) (lf 972855591146553358) (lf 974947) (lf 974947))) (node (node (lf 87971266199692) (lf 11543814188) (lf 87971266199692) (lf 87971266199692)) (node (lf 105015777091751) (lf 125356003328046) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 1022399588717477908) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 104463671476246) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1384593) (lf 3277083) (lf 972867685774458916) (lf 1384593)) (node (lf 1368103) (lf 1089632) (lf 1368103) (lf 1368103)) (node (lf 69823216607263) (lf 8043744286519220420662) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859683) (lf 855785090914435128) (lf 1859683) (lf 1859683))) (node (node (lf 14026940557) (lf 3260743) (lf 972886377472131142) (lf 14026940557)) (node (lf 103915728511147) (lf 1144039658604183652) (lf 103915728511147) (lf 103915728511147)) (node (lf 5973286981) (lf 139652339056726) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 1153009474932572172) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5972959257) (lf 3252619) (lf 5972959257) (lf 5972959257)) (node (lf 12550856883) (lf 9298194927933650157598) (lf 12550856883) (lf 12550856883)) (node (lf 1513262256791027728) (lf 1144031961552781398) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2023603) (lf 1153011674492731412) (lf 2023603) (lf 2023603))) (node (node (lf 17044242358287) (lf 11678048302) (lf 17044242358287) (lf 17044242358287)) (node (lf 66524279136281) (lf 7527091336166825705524) (lf 66524279136281) (lf 66524279136281)) (node (lf 119311441649815) (lf 1022425977131155478) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756220) (lf 1153009475872096282) (lf 1711436586065756220) (lf 1711436586065756220)))))) (node (node (node (node (node (lf 548869) (lf 9445872513900345131196) (lf 1153022670011826202) (lf 548869)) (node (lf 34636696838159) (lf 1144009971790233646) (lf 34636696838159) (lf 34636696838159)) (node (lf 11511308765289750265880) (lf 102266661453876) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076770979996205891734) (lf 1044959918186889238) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 7379454317793767374980) (lf 3277089) (lf 8560081975002093977638) (lf 7379454317793767374980)) (node (lf 88859811120685952419553286) (lf 15301640199) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 140200551866543) (lf 8486484158687564480566) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876195) (lf 1022435875017654328) (lf 1876195) (lf 1876195))) (node (node (lf 1543675923) (lf 3490125) (lf 17181573200) (lf 1543675923)) (node (lf 97318390243469) (lf 138547391594616) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 138553095848026) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 7010510422517748121612) (lf 1859755) (lf 1859755))) (node (node (lf 14563877015) (lf 3473785) (lf 14563877015) (lf 14563877015)) (node (lf 6863008549520194945170) (lf 7527091331768779194412) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712273) (lf 1144034160576036954) (lf 1712273) (lf 1712273)) (node (lf 1859763) (lf 96766955749396) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1597575) (lf 140204511772862) (lf 7674638256163890004000) (lf 1597575)) (node (lf 855771900802187406) (lf 837769595174993974) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 94905178124558541550665754) (lf 918833288083767348) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 119311441764553) (lf 1022407286104293408) (lf 119311441764553) (lf 119311441764553))) (node (node (lf 7453250302387237781643) (lf 3440943) (lf 101166881374256) (lf 7453250302387237781643)) (node (lf 7046766631) (lf 981896874993221639) (lf 7046766631) (lf 7046766631)) (node (lf 14161600707) (lf 126456320278586) (lf 14161600707) (lf 14161600707)) (node (lf 9003074085041039229124) (lf 124807321206846) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1220629) (lf 3211609) (lf 1220629) (lf 1220629)) (node (lf 34637770743847) (lf 7527091324072197799966) (lf 34637770743847) (lf 34637770743847)) (node (lf 13758980291) (lf 139654889193596) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 82472901722126) (lf 15906676941) (lf 15906676941))) (node (node (lf 10671579283) (lf 3473791) (lf 10671579283) (lf 10671579283)) (node (lf 99517816152213) (lf 918828890037256236) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1022405085738827788) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 6125039690877872898070) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1613957) (lf 3293449) (lf 108862389141536) (lf 1613957)) (node (lf 11208532131) (lf 12482723845) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504365) (lf 8486529193584326639668) (lf 33539064504365) (lf 33539064504365)) (node (lf 120410684874907) (lf 1022418281489170468) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 9961448974183116652550) (lf 3473719) (lf 114361557975096) (lf 9961448974183116652550)) (node (lf 15637881001) (lf 1026938371710943318) (lf 15637881001) (lf 15637881001)) (node (lf 125907840344261) (lf 102262635233338) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108012517094375590) (lf 14496325720) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 47832447049751) (lf 3375461) (lf 47832447049751) (lf 47832447049751)) (node (lf 855780697969082534) (lf 10604183582) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 114912724082885) (lf 1035940072535146572) (lf 114912724082885) (lf 114912724082885)) (node (lf 15638077617) (lf 6789194530728616263694) (lf 15638077617) (lf 15638077617))) (node (node (lf 10805797013) (lf 1026907585385365534) (lf 10805797013) (lf 10805797013)) (node (lf 31339772796951) (lf 8486322024702932336686) (lf 31339772796951) (lf 31339772796951)) (node (lf 117112149942421) (lf 1022408384407977998) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114783975) (lf 1153012774138593302) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 79791760605869320014184452) (lf 3277077) (lf 7231952429390097743908) (lf 79791760605869320014184452)) (node (lf 99517413499043) (lf 14227767301) (lf 99517413499043) (lf 99517413499043)) (node (lf 1135011022429913260) (lf 139650191573046) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12913288357932668993566) (lf 124805710594086) (lf 12913288357932668993566) (lf 12913288357932668993566))) (node (node (lf 3288473613) (lf 3277117) (lf 118760007204926) (lf 3288473613)) (node (lf 12550758539) (lf 125351037239303) (lf 12550758539) (lf 12550758539)) (node (lf 14430036163) (lf 125358553464916) (lf 14430036163) (lf 14430036163)) (node (lf 893027) (lf 6051171644292049518604) (lf 893027) (lf 893027))) (node (node (lf 7896026205551489900678) (lf 3441003) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466419) (lf 9371909846634584522782) (lf 1466419) (lf 1466419)) (node (lf 13960298694) (lf 1144030862041153620) (lf 13960298694) (lf 13960298694)) (node (lf 811059) (lf 7969669061156398088212) (lf 811059) (lf 811059))) (node (node (lf 1302559) (lf 963864887183458348) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 918829989548884014) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 1022425976996937748) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 114359276273686) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 155659) (lf 2089087) (lf 972862188216320026) (lf 155659)) (node (lf 88521357615255) (lf 12080685108) (lf 88521357615255) (lf 88521357615255)) (node (lf 833265998702641304) (lf 117659824472116) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287348821) (lf 1022407285701640218) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 2885787659) (lf 3260709) (lf 8560118003799113007142) (lf 2885787659)) (node (lf 127005338427555) (lf 983045) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551833759) (lf 1135007169977778230) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 101161714303032) (lf 1876069) (lf 1876069))) (node (node (lf 1812127763) (lf 3342673) (lf 140751984640088) (lf 1812127763)) (node (lf 130304007577741) (lf 94568603549726) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399365) (lf 983136) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 104463000387596) (lf 1941613) (lf 1941613))) (node (node (lf 12416458905) (lf 3219847) (lf 12416458905) (lf 12416458905)) (node (lf 31339638579221) (lf 112161729380396) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839167571) (lf 1135026961187274842) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 7674692292762348781588) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1335443) (lf 3195139) (lf 6936804522011184791584) (lf 1335443)) (node (lf 53328528793625) (lf 12214919222) (lf 53328528793625) (lf 53328528793625)) (node (lf 105016045559987) (lf 8486457135990288580660) (lf 105016045559987) (lf 105016045559987)) (node (lf 119311374647448) (lf 1022420480244023328) (lf 119311374647448) (lf 119311374647448))) (node (node (lf 9887797121270329483268) (lf 3244337) (lf 118759067680816) (lf 9887797121270329483268)) (node (lf 3825606697) (lf 981901275925528660) (lf 3825606697) (lf 3825606697)) (node (lf 55531042021443) (lf 918836586618650682) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074083391570215076) (lf 1022425980218163268) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10182981044251920580612) (lf 3391835) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 61027123585039) (lf 819742001653530654) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794251) (lf 954875279242330188) (lf 1794251) (lf 1794251)) (node (lf 15906480301) (lf 6789095451536813932558) (lf 15906480301) (lf 15906480301))) (node (node (lf 12550627475) (lf 774706006386376734) (lf 12550627475) (lf 12550627475)) (node (lf 101716973625493) (lf 954857687056285740) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1022420478901846028) (lf 1744981) (lf 1744981)) (node (lf 1135041811574325428) (lf 7231844335302459260950) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 319495) (lf 3244301) (lf 972865486751203360) (lf 319495)) (node (lf 12013854883) (lf 918836587491065914) (lf 12013854883) (lf 12013854883)) (node (lf 1423171021246464044) (lf 9372080995515052818484) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1126020317460381850) (lf 1022431475628900388) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 11745239183) (lf 3227961) (lf 17181376568) (lf 11745239183)) (node (lf 3020251171) (lf 1135024762902249558) (lf 3020251171) (lf 3020251171)) (node (lf 8412634141899923931268) (lf 116561923440716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 1044959922616074328) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 84023517546408279848181766) (lf 3506533) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 855780147877691534) (lf 8486421095098641645598) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 9372081008709192351820) (lf 114912724033677) (lf 114912724033677)) (node (lf 129757943038128) (lf 828740403070435342) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 12684845205) (lf 1144001175697211422) (lf 12684845205) (lf 12684845205)) (node (lf 34638307680279) (lf 8043618181331607306286) (lf 34638307680279) (lf 34638307680279)) (node (lf 134704470204565) (lf 1022425976594284558) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 101165136543766) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1384583) (lf 3211543) (lf 1153022670682914852) (lf 1384583)) (node (lf 125906229469349) (lf 14362386518) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216705591) (lf 918834387595395126) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 1022425978875985968) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5436219409) (lf 3359043) (lf 17181425726) (lf 5436219409)) (node (lf 26941055082509) (lf 138547391594592) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466154191170060422) (lf 139652204838996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909411) (lf 6051198665889813790732) (lf 909411) (lf 909411))) (node (node (lf 2214797335) (lf 3482023) (lf 2214797335) (lf 2214797335)) (node (lf 3959840803) (lf 981871588239163422) (lf 3959840803) (lf 3959840803)) (node (lf 13557612686) (lf 9298194957620464107604) (lf 13557612686) (lf 13557612686)) (node (lf 2056437) (lf 6936696429023057936404) (lf 2056437) (lf 2056437))) (node (node (lf 52229017165851) (lf 1035922481221517356) (lf 52229017165851) (lf 52229017165851)) (node (lf 9076653869361651925142) (lf 8486484154289517969454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 140754333892628) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072827) (lf 17181098006) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902529086) (lf 6789140497428692369440) (lf 77978150488493595035746308)) (node (lf 105014166282391) (lf 981883683739484212) (lf 105014166282391) (lf 105014166282391)) (node (lf 101717040758936) (lf 126455917625396) (lf 101717040758936) (lf 101717040758936)) (node (lf 53332287348761) (lf 1022420479841370138) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 10403029131) (lf 3227943) (lf 104464745218086) (lf 10403029131)) (node (lf 8486285992611741450374) (lf 16912449541) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1144019321196298398) (lf 1035927977907241014) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 107598678076773038304280644) (lf 1022431477239513148) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12013707411) (lf 3473749) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 7822203200455068467230) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15638077641) (lf 15301804132) (lf 15638077641) (lf 15638077641)) (node (lf 8389501005) (lf 5534689832924518449166) (lf 8389501005) (lf 8389501005))) (node (node (lf 1269787) (lf 3441021) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 11543511084) (lf 33538661720085) (lf 33538661720085)) (node (lf 6107586627) (lf 139646433427552) (lf 6107586627) (lf 6107586627)) (node (lf 8389566565) (lf 104463537258516) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1089541) (lf 3416479) (lf 1153022670414479392) (lf 1089541)) (node (lf 1297089471455674392) (lf 963870384741597238) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 105015911276699) (lf 8043744285419708792884) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794139) (lf 1022431475360464928) (lf 1794139) (lf 1794139))) (node (node (lf 11611021453) (lf 3375413) (lf 7674692312553558081592) (lf 11611021453)) (node (lf 11879653543) (lf 116557159006292) (lf 11879653543) (lf 11879653543)) (node (lf 97926090784102505085681668) (lf 8043744288718243676218) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 15235334214) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14295408787) (lf 3539291) (lf 14295408787) (lf 14295408787)) (node (lf 91277957943849737030778894) (lf 837756400163045406) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 8486484170782192386124) (lf 1679437) (lf 1679437)) (node (lf 17248919785) (lf 6789122473134578204686) (lf 17248919785) (lf 17248919785))) (node (node (lf 14698373275) (lf 10604290078) (lf 14698373275) (lf 14698373275)) (node (lf 9002857885867424759972) (lf 6715425586424339398702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 15234859020) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147479) (lf 8560009908611962896406) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1368199) (lf 3162383) (lf 1044923081460269088) (lf 1368199)) (node (lf 55528894275619) (lf 981886982274367546) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021045) (lf 116560447045686) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690034719) (lf 1044959919126413348) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 11745353871) (lf 3359035) (lf 7969885255928744820796) (lf 11745353871)) (node (lf 11745468587) (lf 119855827910746) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 125358016593996) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 1859678) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 118209782161559) (lf 3424615) (lf 118209782161559) (lf 118209782161559)) (node (lf 1369121227842846736) (lf 954849988864278558) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 8707800064226900869260) (lf 963886876543598676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958563) (lf 882783598598979598) (lf 958563) (lf 958563))) (node (node (lf 12684894349) (lf 819749699107340332) (lf 12684894349) (lf 12684894349)) (node (lf 93696104730988573316399126) (lf 117659421818926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9002984002601856041108) (lf 124804099981326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528305946681) (lf 7305757412386998288406) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1384581) (lf 3162395) (lf 846766896207855652) (lf 1384581)) (node (lf 8412526037914533249156) (lf 14630469639) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 34638307647519) (lf 8412670160794827784246) (lf 34638307647519) (lf 34638307647519)) (node (lf 1585320401457250336) (lf 96763667791920) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 14026940559) (lf 3162439) (lf 13154107460) (lf 14026940559)) (node (lf 90673421238059478307651596) (lf 1035953267547095140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286983) (lf 126458199326806) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 6493974566855176880140) (lf 811083) (lf 811083))) (node (node (lf 3825410069) (lf 3473779) (lf 3825410069) (lf 3825410069)) (node (lf 12550840499) (lf 1144001175227203614) (lf 12550840499) (lf 12550840499)) (node (lf 1513262256791060552) (lf 981902374564741206) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2056439) (lf 7674584206371291693076) (lf 2056439) (lf 2056439))) (node (node (lf 34636831121423) (lf 837765197128482862) (lf 34636831121423) (lf 34636831121423)) (node (lf 1515577) (lf 1035923579860729902) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1022408384944848918) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 6789122479731647971354) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597573) (lf 141304358953151) (lf 6789149504627947126816) (lf 1597573)) (node (lf 105014031999119) (lf 98964972961844) (lf 105014031999119) (lf 105014031999119)) (node (lf 34638710399003) (lf 8043699249423435006004) (lf 34638710399003) (lf 34638710399003)) (node (lf 103971162662587912732344344) (lf 1022435873004388378) (lf 103971162662587912732344344) (lf 103971162662587912732344344))) (node (node (lf 11476787339) (lf 3440941) (lf 11140841510) (lf 11476787339)) (node (lf 1384489) (lf 17046683653) (lf 1384489) (lf 1384489)) (node (lf 97322144410151951708749891) (lf 117660227125306) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130307766132933) (lf 1044959920737026108) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 14161207443) (lf 3408215) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488437388) (lf 8043591150937750011934) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5167996939) (lf 138553901154406) (lf 5167996939) (lf 5167996939)) (node (lf 2072813) (lf 6493929531958414721038) (lf 2072813) (lf 2072813))) (node (node (lf 50031738707987) (lf 3359103) (lf 50031738707987) (lf 50031738707987)) (node (lf 93091568025196665124454420) (lf 138550008840236) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14295916739) (lf 1022395190134030348) (lf 14295916739) (lf 14295916739)) (node (lf 7852564533) (lf 17181081620) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 565253) (lf 3178761) (lf 7674728328156437577760) (lf 565253)) (node (lf 10805829777) (lf 1035927978779656246) (lf 10805829777) (lf 10805829777)) (node (lf 9224227824150619963546) (lf 981883681256456244) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696389844703002650) (lf 1044959918857977888) (lf 12765696389844703002650) (lf 12765696389844703002650))) (node (node (lf 7527046280383705464964) (lf 3506485) (lf 104465953177656) (lf 7527046280383705464964)) (node (lf 12416524453) (lf 981902375437156438) (lf 12416524453) (lf 12416524453)) (node (lf 117111747289283) (lf 981886979791339578) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608413863) (lf 1022435876628267088) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117110136316053) (lf 3408225) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318524477583) (lf 119857371365406) (lf 97318524477583) (lf 97318524477583)) (node (lf 12248998395249496195084) (lf 1026932871938179148) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17248919729) (lf 8560009904213916385294) (lf 17248919729) (lf 17248919729))) (node (node (lf 120407194820747) (lf 963857190736281630) (lf 120407194820747) (lf 120407194820747)) (node (lf 9002857885867424645268) (lf 100067235512366) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974708232082422267924) (lf 1022399588314824718) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800631) (lf 738672808569372694) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 335889) (lf 3326223) (lf 6789194542823244169252) (lf 335889)) (node (lf 88255274378863047984037892) (lf 13690830853) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12685058221) (lf 125356540198966) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 1022425978204897318) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 2214731791) (lf 3506491) (lf 972880879913992252) (lf 2214731791)) (node (lf 11745452195) (lf 119855693889626) (lf 11745452195) (lf 11745452195)) (node (lf 12027736550504451858438) (lf 139651667968076) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638241481) (lf 2097403) (lf 15638241481) (lf 15638241481))) (node (node (lf 118209782210711) (lf 3309929) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702673) (lf 963857188119035934) (lf 11879702673) (lf 11879702673)) (node (lf 14027415751) (lf 981901275053113428) (lf 14027415751) (lf 14027415751)) (node (lf 974931) (lf 9530228750) (lf 974931) (lf 974931))) (node (node (lf 103364831690900) (lf 11543085063) (lf 103364831690900) (lf 103364831690900)) (node (lf 105015777091735) (lf 126455514972206) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106587159) (lf 1022405086275698708) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466033208) (lf 8560145016600784257046) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1646737) (lf 3359007) (lf 11006623780) (lf 1646737)) (node (lf 56628540203047) (lf 786439) (lf 56628540203047) (lf 56628540203047)) (node (lf 105015911309487) (lf 8412679167994082541622) (lf 105015911309487) (lf 105015911309487)) (node (lf 827491) (lf 1022421581366280248) (lf 827491) (lf 827491))) (node (node (lf 11879587985) (lf 3293511) (lf 13288325190) (lf 11879587985)) (node (lf 97318390292621) (lf 1135033558861054054) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028805) (lf 14630518874) (lf 7047028805) (lf 7047028805)) (node (lf 1941731) (lf 6493992581253686394892) (lf 1941731) (lf 1941731))) (node (node (lf 5973155865) (lf 3375481) (lf 5973155865) (lf 5973155865)) (node (lf 12282388643) (lf 95669054717996) (lf 12282388643) (lf 12282388643)) (node (lf 14027432137) (lf 8486529212276024311894) (lf 14027432137) (lf 14027432137)) (node (lf 2056419) (lf 6789149498030877360148) (lf 2056419) (lf 2056419))) (node (node (lf 34636696870935) (lf 954858787440328750) (lf 34636696870935) (lf 34636696870935)) (node (lf 66524279119913) (lf 7822239241346715402292) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804250415255) (lf 1022431474689376278) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065690684) (lf 6789140494130157486106) (lf 1711436586065690684) (lf 1711436586065690684)))))) (node (node (node (node (node (lf 90119) (lf 1153060609606975676) (lf 855768597904474138) (lf 90119)) (node (lf 52228882882575) (lf 819754097153851444) (lf 52228882882575) (lf 52228882882575)) (node (lf 11511308765289616048152) (lf 9297996781644673400884) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1108004270018969750) (lf 140752723296278) (lf 1108004270018969750) (lf 1108004270018969750))) (node (node (lf 1138699) (lf 3293473) (lf 6936804525309719674918) (lf 1138699)) (node (lf 100617059377319) (lf 15301927012) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200551866527) (lf 981884782378696758) (lf 140200551866527) (lf 140200551866527)) (node (lf 1892579) (lf 12348842040) (lf 1892579) (lf 1892579))) (node (node (lf 1812111379) (lf 3178833) (lf 14496284760) (lf 1812111379)) (node (lf 130304007577765) (lf 138547525812344) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027399367) (lf 139652607492186) (lf 14027399367) (lf 14027399367)) (node (lf 2056363) (lf 1153012773467504652) (lf 2056363) (lf 2056363))) (node (node (lf 10805780629) (lf 3506553) (lf 10805780629) (lf 10805780629)) (node (lf 1482805) (lf 8043600165833586163756) (lf 1482805) (lf 1482805)) (node (lf 14027432137) (lf 8486529214475047567450) (lf 14027432137) (lf 14027432137)) (node (lf 1728691) (lf 7674674278363839266836) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1204363) (lf 17249067261) (lf 7969786161343779700768) (lf 1204363)) (node (lf 855771900802154638) (lf 12214255621) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 94905178124558541550600218) (lf 9371864822732938641460) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441764505) (lf 1022408385615937568) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1155085) (lf 3457327) (lf 8560118009296671146032) (lf 1155085)) (node (lf 3288670245) (lf 1035940073407561804) (lf 3288670245) (lf 3288670245)) (node (lf 14161633475) (lf 12483231802) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 1044959920871243838) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 46732801122323) (lf 3227993) (lf 46732801122323) (lf 46732801122323)) (node (lf 34637770743823) (lf 8043600158137004769310) (lf 34637770743823) (lf 34637770743823)) (node (lf 14698520779) (lf 954875277631717452) (lf 14698520779) (lf 14698520779)) (node (lf 15906676909) (lf 675618015739559950) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671579275) (lf 3506559) (lf 10671579275) (lf 10671579275)) (node (lf 103916265447589) (lf 7896161321232462676012) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569923) (lf 1022407284762116108) (lf 14698569923) (lf 14698569923)) (node (lf 16443547861) (lf 6493974572352735019030) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1105927) (lf 3326217) (lf 7969930276531855818784) (lf 1105927)) (node (lf 11476967587) (lf 12483338298) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860085) (lf 9371972909123995729972) (lf 68723570860085) (lf 68723570860085)) (node (lf 137453652033738) (lf 1022420480512458788) (lf 137453652033738) (lf 137453652033738))) (node (node (lf 9961448981879765196806) (lf 3522871) (lf 118759604551736) (lf 9961448981879765196806)) (node (lf 8560118009301034123428) (lf 1026938369496236039) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 125908377215173) (lf 8486529196882861523002) (lf 125908377215173) (lf 125908377215173)) (node (lf 1908841) (lf 15235481688) (lf 1908841) (lf 1908841))) (node (node (lf 84022336846697872777953286) (lf 3391845) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 792729753094504590) (lf 138549069316126) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 114912724082829) (lf 9298194953222417596492) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248690353) (lf 7674638246268285353998) (lf 17248690353) (lf 17248690353))) (node (node (lf 10805797005) (lf 1035914784640122910) (lf 10805797005) (lf 10805797005)) (node (lf 34638441930791) (lf 819750797746552878) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771141) (lf 1022413881966198798) (lf 134704738771141) (lf 134704738771141)) (node (lf 17114783959) (lf 6789194535126662774806) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1106053) (lf 3293461) (lf 7674674287159932289060) (lf 1106053)) (node (lf 125905692565667) (lf 14228168788) (lf 125905692565667) (lf 125905692565667)) (node (lf 1564735) (lf 7896125297933001785398) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 1044959919260631078) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 5435957261) (lf 3309885) (lf 972881979425620030) (lf 5435957261)) (node (lf 6862972516324592599178) (lf 126452763508832) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15503777987) (lf 126458065109076) (lf 15503777987) (lf 15503777987)) (node (lf 1007725) (lf 6493893502061884063756) (lf 1007725) (lf 1007725))) (node (node (lf 7896026205551422750854) (lf 3457387) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691421747) (lf 981871586628550686) (lf 3691421747) (lf 3691421747)) (node (lf 114362766901390) (lf 8486529211176512684116) (lf 114362766901390) (lf 114362766901390)) (node (lf 679987) (lf 675621314274443284) (lf 679987) (lf 679987))) (node (node (lf 18144022454295) (lf 981879285692973100) (lf 18144022454295) (lf 18144022454295)) (node (lf 135802505322663) (lf 7896161322331974303790) (lf 135802505322663) (lf 135802505322663)) (node (lf 65427317907527) (lf 1022431474555158548) (lf 65427317907527) (lf 65427317907527)) (node (lf 1040507) (lf 118757322850326) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 548875) (lf 69826975227967) (lf 10335535130) (lf 548875)) (node (lf 88521357615247) (lf 12080701492) (lf 88521357615247) (lf 88521357615247)) (node (lf 101717040857256) (lf 119858847760436) (lf 101717040857256) (lf 101717040857256)) (node (lf 66526426882133) (lf 1022408385213284378) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 1812062219) (lf 3309861) (lf 1153022670817132582) (lf 1812062219)) (node (lf 127005875298467) (lf 1089656) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551768223) (lf 8486529194683838267446) (lf 140200551768223) (lf 140200551768223)) (node (lf 59930430971941) (lf 1044959920468590648) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 3422773267) (lf 3375445) (lf 15570108510) (lf 3422773267)) (node (lf 103915460010125) (lf 6715398556030482104350) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270277) (lf 16912449632) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 118756651761676) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563942553) (lf 3375485) (lf 14563942553) (lf 14563942553)) (node (lf 33538930286629) (lf 116559775957036) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107603027) (lf 1144034160576233562) (lf 6107603027) (lf 6107603027)) (node (lf 8121131109) (lf 7969840197942238478356) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1597587) (lf 3227907) (lf 7010591498306157215776) (lf 1597587)) (node (lf 53328528793617) (lf 918834388467810358) (lf 53328528793617) (lf 53328528793617)) (node (lf 105016045559979) (lf 954862085102796852) (lf 105016045559979) (lf 105016045559979)) (node (lf 977398781112287384) (lf 1022421579755667488) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 11610988683) (lf 3260721) (lf 11811930160) (lf 11610988683)) (node (lf 7046832169) (lf 116557158809684) (lf 7046832169) (lf 7046832169)) (node (lf 55530505183301) (lf 9298077849736501100602) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 15235317828) (lf 1892455) (lf 1892455))) (node (node (lf 10182981059645284720644) (lf 3440987) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 91276186993368266130636814) (lf 102265185058846) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1663115) (lf 9298113888429124780108) (lf 1663115) (lf 1663115)) (node (lf 8523735143) (lf 84671925010446) (lf 8523735143) (lf 8523735143))) (node (node (lf 14698111123) (lf 819742002525945886) (lf 14698111123) (lf 14698111123)) (node (lf 134702591025301) (lf 8412679162496524402732) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972369477) (lf 1022421578413490188) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 7969714098252183502870) (lf 2023543) (lf 2023543)))) (node (node (node (lf 581639) (lf 3260685) (lf 10738188320) (lf 581639)) (node (lf 12013887651) (lf 918836583665713159) (lf 12013887651) (lf 12013887651)) (node (lf 1423205656064114732) (lf 102266795671606) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 1126020317460381850) (lf 1022435873675477028) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 96217938911371) (lf 3277113) (lf 140749837156408) (lf 96217938911371)) (node (lf 3959791659) (lf 1144031962022789206) (lf 3959791659) (lf 3959791659)) (node (lf 8412670170696942895236) (lf 117661435084876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500754985) (lf 140751984681048) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 84023517546408279781031942) (lf 3539301) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1450033) (lf 9298077834343338311710) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 8043744303011894837332) (lf 130306155323533) (lf 130306155323533)) (node (lf 140753327751344) (lf 103363622961166) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 12684845197) (lf 1144001175831429150) (lf 12684845197) (lf 12684845197)) (node (lf 34638307581975) (lf 9371783754641110941742) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070630109380) (lf 1022431474152505358) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16577650871) (lf 828744801116946454) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1646727) (lf 3227927) (lf 7674692301558441803812) (lf 1646727)) (node (lf 125906229502117) (lf 14362402902) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576082975) (lf 9371864823832450269238) (lf 34638576082975) (lf 34638576082975)) (node (lf 1585320401457315920) (lf 1022431476434206768) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9731956877) (lf 3195205) (lf 140750239809598) (lf 9731956877)) (node (lf 33538393350157) (lf 138547525812320) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646665) (lf 119861129461846) (lf 1646665) (lf 1646665)) (node (lf 1007727) (lf 675616916227932172) (lf 1007727) (lf 1007727))) (node (node (lf 3825410071) (lf 3359091) (lf 3825410071) (lf 3825410071)) (node (lf 3959840787) (lf 9298140884738121613342) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 9371981933915436531796) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 7969714097152671875092) (lf 2007267) (lf 2007267))) (node (node (lf 18144022421519) (lf 94566926450732) (lf 18144022421519) (lf 18144022421519)) (node (lf 9076626847213796245654) (lf 981880384332185646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 1022401787874983958) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2089211) (lf 1044917583902130198) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138821) (lf 14093884496544902398014) (lf 6936714450018637217824) (lf 1138821)) (node (lf 105014166282383) (lf 98964972765236) (lf 105014166282383) (lf 105014166282383)) (node (lf 101716906541208) (lf 12080578612) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769429) (lf 1022421579353014298) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 11476770955) (lf 3309863) (lf 855775194974240806) (lf 11476770955)) (node (lf 8486322021408760414342) (lf 16912523388) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1144019321196232862) (lf 1144014369366933558) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678076773038304280612) (lf 972880880249536572) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14161191059) (lf 3490133) (lf 14161191059) (lf 14161191059)) (node (lf 8707655931444491223180) (lf 783713204634501150) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15638143177) (lf 138553766936676) (lf 15638143177) (lf 15638143177)) (node (lf 8389500973) (lf 5903624714399380570126) (lf 8389500973) (lf 8389500973))) (node (node (lf 50029859659795) (lf 3473789) (lf 50029859659795) (lf 50029859659795)) (node (lf 93091568025198314593337380) (lf 125355869110316) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107586579) (lf 1135032458745413732) (lf 6107586579) (lf 6107586579)) (node (lf 8389566549) (lf 1153025968144105492) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 106501) (lf 3514795) (lf 103364830920736) (lf 106501)) (node (lf 1297089471455674384) (lf 981884783251111990) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 105015911211163) (lf 963869282746941492) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909905947) (lf 1022435873407041568) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 13758505101) (lf 3391797) (lf 7969840217733447778360) (lf 13758505101)) (node (lf 12416524455) (lf 116556286296071) (lf 12416524455) (lf 12416524455)) (node (lf 97926681079912863791333380) (lf 8412679170193105797178) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 124807858077766) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117110136283283) (lf 3162463) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015240155307) (lf 112160789856286) (lf 105015240155307) (lf 105015240155307)) (node (lf 42336231399437) (lf 981896877006602316) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906709713) (lf 7231844330904412749838) (lf 15906709713) (lf 15906709713))) (node (node (lf 102815008776339) (lf 10603446279) (lf 102815008776339) (lf 102815008776339)) (node (lf 9002857885867424759956) (lf 98967723868206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308436063486623812) (lf 124803965763596) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8121147447) (lf 1153009475603660822) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1630343) (lf 3211535) (lf 140748226543648) (lf 1630343)) (node (lf 55528894308389) (lf 102263507648570) (lf 55528894308389) (lf 55528894308389)) (node (lf 12685107373) (lf 117659958689846) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701911) (lf 140752723410980) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 6420178585566483398790) (lf 3391803) (lf 891816086621175868) (lf 6420178585566483398790)) (node (lf 11611234467) (lf 1026940570734198874) (lf 11611234467) (lf 11611234467)) (node (lf 12027664485213765386246) (lf 126457528238156) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257893) (lf 15571116136) (lf 15638257893) (lf 15638257893))) (node (node (lf 100615985488019) (lf 3457383) (lf 100615985488019) (lf 100615985488019)) (node (lf 1369121227708629008) (lf 954849990474891294) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1062963875027697804) (lf 9298122900026426048596) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 958547) (lf 936826794127523854) (lf 958547) (lf 958547))) (node (node (lf 12684796045) (lf 837764097616855084) (lf 12684796045) (lf 12684796045)) (node (lf 105015777091763) (lf 119858445107246) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098995421161226388) (lf 1044959917650018318) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66527500640313) (lf 7969840199041750106134) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1646725) (lf 3195163) (lf 855774095462613028) (lf 1646725)) (node (lf 8412526040113556504708) (lf 14630838362) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216672815) (lf 8486457137089800208438) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944728738332016672) (lf 1044959919931719728) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 10805715085) (lf 3211591) (lf 17181474884) (lf 10805715085)) (node (lf 90673421238057828838834188) (lf 1035953267681312868) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028807) (lf 14362280022) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 87970325725196) (lf 811051) (lf 811051))) (node (node (lf 5972893717) (lf 3506547) (lf 5972893717) (lf 5972893717)) (node (lf 12148170915) (lf 8486529181489698734110) (lf 12148170915) (lf 12148170915)) (node (lf 1513254010118275088) (lf 9371927891819419615318) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 2023651) (lf 7969732111551181389844) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165839) (lf 11678031918) (lf 52229017165839) (lf 52229017165839)) (node (lf 66524279136309) (lf 1135002771931463726) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441748119) (lf 828744801452490774) (lf 119311441748119) (lf 119311441748119)) (node (lf 1711436586065756268) (lf 7969714100451206758426) (lf 1711436586065756268) (lf 1711436586065756268))))) (node (node (node (node (lf 1138823) (lf 140754603163894) (lf 7010510433512864399392) (lf 1138823)) (node (lf 7010483411371519295630) (lf 1135006071070359604) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 33539064487963) (lf 918833286473154612) (lf 33539064487963) (lf 33539064487963)) (node (lf 103972048106303450790821912) (lf 15234973722) (lf 103972048106303450790821912) (lf 103972048106303450790821912))) (node (node (lf 13624270987) (lf 3457325) (lf 17181229094) (lf 13624270987)) (node (lf 2751782949) (lf 17046741118) (lf 2751782949) (lf 2751782949)) (node (lf 13356277955) (lf 119859250413626) (lf 13356277955) (lf 13356277955)) (node (lf 134705812644037) (lf 140752723607612) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 12013756563) (lf 3424599) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 8412526032412612132894) (lf 1433647) (lf 1433647)) (node (lf 6107521091) (lf 139653412798566) (lf 6107521091) (lf 6107521091)) (node (lf 1941709) (lf 6789077437138304417806) (lf 1941709) (lf 1941709))) (node (node (lf 50031738707979) (lf 3383707) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916265447603) (lf 139649520484396) (lf 103916265447603) (lf 103916265447603)) (node (lf 14295916691) (lf 1022398488668962828) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 6789095455934860443670) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 1155205) (lf 3211529) (lf 7969876233336327274528) (lf 1155205)) (node (lf 88521290481808) (lf 1035927978913873974) (lf 88521290481808) (lf 88521290481808)) (node (lf 9224218816401005428890) (lf 9371927873127721943092) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696389844702937114) (lf 140752723378208) (lf 12765696389844702937114) (lf 12765696389844702937114))) (node (node (lf 1171471) (lf 3522869) (lf 1153025970560024632) (lf 1171471)) (node (lf 15637749925) (lf 981902375571374166) (lf 15637749925) (lf 15637749925)) (node (lf 125907840311491) (lf 981886981401952314) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108013067185963206) (lf 15235416144) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 14295670933) (lf 3440993) (lf 14295670933) (lf 14295670933)) (node (lf 105015240155279) (lf 10603986974) (lf 105015240155279) (lf 105015240155279)) (node (lf 12249124497688531386380) (lf 1035940071327137868) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906513073) (lf 1153009475066789902) (lf 15906513073) (lf 15906513073))) (node (node (lf 120409073901723) (lf 981871589245796382) (lf 120409073901723) (lf 120409073901723)) (node (lf 1499191) (lf 7527091332868290822190) (lf 1499191) (lf 1499191)) (node (lf 12544308434414017740820) (lf 1022401787338113038) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986798679) (lf 6936723451720333836310) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 598033) (lf 3178773) (lf 6936768495413189017636) (lf 598033)) (node (lf 88255274414891845003001860) (lf 13691297868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139100905971885) (lf 126456051843126) (lf 139100905971885) (lf 139100905971885)) (node (lf 52232909938719) (lf 1022431475763118118) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 3288473615) (lf 3522875) (lf 12617236540) (lf 3288473615)) (node (lf 12550791339) (lf 1135026961925505114) (lf 12550791339) (lf 12550791339)) (node (lf 14430052551) (lf 117661971955796) (lf 14430052551) (lf 14430052551)) (node (lf 15638241449) (lf 127558583386206) (lf 15638241449) (lf 15638241449))) (node (node (lf 6715326495144419672198) (lf 3342697) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879686313) (lf 8412679154799943008286) (lf 11879686313) (lf 11879686313)) (node (lf 14027415695) (lf 1026937269984690260) (lf 14027415695) (lf 14027415695)) (node (lf 974899) (lf 17181032462) (lf 974899) (lf 974899))) (node (node (lf 103364831690892) (lf 11543830572) (lf 103364831690892) (lf 103364831690892)) (node (lf 135802505339063) (lf 11677925422) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232775721031) (lf 1022407285298987028) (lf 52232775721031) (lf 52232775721031)) (node (lf 113643491687329514818043960) (lf 1153025968278323222) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1384601) (lf 3178785) (lf 127554355527716) (lf 1384601)) (node (lf 88858040197222780681601030) (lf 1106016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015911309471) (lf 8486466144289054965814) (lf 105015911309471) (lf 105015911309471)) (node (lf 843875) (lf 882806688678707256) (lf 843875) (lf 843875))) (node (node (lf 14027071633) (lf 3342663) (lf 17181491270) (lf 14027071633)) (node (lf 95119232770189) (lf 1144040757645852677) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973352521) (lf 125358956118106) (lf 5973352521) (lf 5973352521)) (node (lf 1941707) (lf 6789140486433576091660) (lf 1941707) (lf 1941707))) (node (node (lf 10268893333) (lf 3408249) (lf 10268893333) (lf 10268893333)) (node (lf 12282388627) (lf 98967589650476) (lf 12282388627) (lf 12282388627)) (node (lf 1712333) (lf 1026938370838528086) (lf 1712333) (lf 1712333)) (node (lf 2056403) (lf 91269397528596) (lf 2056403) (lf 2056403))) (node (node (lf 52228882915351) (lf 1026916381478387758) (lf 52228882915351) (lf 52228882915351)) (node (lf 66524279119897) (lf 7896026217641687826484) (lf 66524279119897) (lf 66524279119897)) (node (lf 1108004270019068102) (lf 1022435872735952918) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14020088513050675347516) (lf 6789194537325686030362) (lf 14020088513050675347516) (lf 14020088513050675347516)))))))
set_option maxRecDepth 524288 in
private def p42290 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a3e16b8032a51b06a489bc457226d4a2e1c183810a494a263f4836b0336453c31e928791be23ac49a52858fd611b44a051cd8fda4732941c0fd047d49169228820923f260c48f52818b36191a93fc101010949f647588dea4f723144abc96d12ad475637d91d511b547463f5846d23a149e63f5836b08d6108a4cec99d11aa20563f388150ebe108a93bc93d0ce549d68b7898ea4e71de441252718b26194431d526f8fd6066c32a863ea4db1e14385526ba3da1c2a934c9931279499e3dc872f1025499638187830c9947be41d91eea4c712f401952618582105a92fc57f0acd49762918550a4b7144404252598fe6494c21f911b07020e0c8fc525788b61fcc38e911ca2c71fcc40388090ee6458a43ac98b10e9495644291bfa37e0192929c7f30e120b8c1729118919b25ec46652518a2e0212468c93911a1493e2c985eca49b1fcc2428822a4971af4370524982a20212923c71f0e9149163bd843892cf259c37d52438e424906296870aa47f05147f851f78f8e207a327c7f30f0e0e041c191f70c9d48ee3f9923b0c9148f63f981b50c961924384923b8f0e110291cc797185d20d641a8990a46f0dec8ed51e58fd2146c38a91e4a46b0b7c38552338a4648c606a8568a43b06a490e52118bd6204c908891ea45f1fcc16f848508721dec41252298e5a48a2916c60b0ba548ae16c8457245302ec18c492b933e24aa8f7c7e90c7e18f437891ee90331f9c40c522789d6445a912c7a3100d456e3f9915a92831ef440b483b8fca26744d0883b106a263c4969224906f20dc4a052258c7e18f437487570fed488e08c8166a4431e8c2e9521f8c1a17b290ec7f306f611fc21d462d90524442314c629010218b290dc59d0b3e00ca90cc7f3090e209290bc0cb06c5485616183629f83051423a827d1f8144b63f981bf2259181e3e7815d07e5180630387790c01484e39987e70f7a11dc40a52119306268a907c52f0a5600ca906c7e70fee4764905c7e70f721cbc40a46bb8cfe1aea904c68709d61f2c36252078a46479a400c7150f2e2002902c8271041480e2458820a4030ae415986a6a3ff1a1c345829492c320ec4b086fa92c71bec19889631326228a8fec6fb131e267c4b04933906e24ca8fdc993125947e629991f78a6200ca292c5290a4a00ca8fac81322d345a449651f38f1247c605184a7024200ca4aac955134547be3ae8812a3db1a243458032a3d7265c481c96d120547a63948808a3cf1cb48d151e5934220d4496899d1076263c3fb87570c75478e3f38814a3c31a143d087230d4d477e06a82df09060d228eec6850e4e468a8edc7cf02ba0fb28ecd1c5133922a63c38608907320e445448a58d6e22944aac98312a9104620886faa3af1bec49891d592da259a8e9c0bb063547461b58422a39f0b4c1b5842a90271f9c40951cd8f46200a8e5c63b0a7e24ac4cf8900a393064420b51c7925647164cf898e914f25b445351c3914e25b44d251c182220502202c40500ca233c8dfc96b1085152602280990a9202f21dec0430566091413a43b387661dcc1de51bd80aa0ad419d8292a37705cc083812b046a21848dcc98d110146de0718230822b045c08a8788a36b0dd421c51b386e60fb288bc7cd222d46c63bd87870bfd46be0208189010946b61228272a3571a1434484cca3530ad41598314a34f092c17351a58a0a141c2a851a38fe60b6438551a18a461c2a8cfc055056e02128cec2ad0801466e16a872d2333149c3855197931a22aa8cac0570a1602128c9c6870fde1f143c45191838a07241dd518f83a207541dd47618eca1d843af86fb0d6e258c4c9895291172634445518980aa46228c5c2b3231546360c6823ea31701541228296a3130a5c00d8084a30f015415a82988003003c003800100ca135c41e88f5931623d28c2c7e5230218fc212892b0eb2460e41d87ff931e1ffa8c0c7e511aa237441d8837131e24cc31e863f0eae1ba43ff517f8fda1c8c3d08804a2fb1f9c3de8479103545ee28a8084a2f345dc3ff898f107623544b784230dee1da28bbc6e50dd61da4211917592e6260c46c51738b3645263f89148a2e3163430685eaa2df267c46a516d8fce0dac3de842b228a20528b5d14d0cdd45a641a89a0a2cf0574114516581aa0d2289ec67d0f3a1c4c89e51638e0210e28b0c15d0c05457e1ba83baa2bb183433746a58d0a1a928adc43b087a1dcc380880aa2b321bc4bd8858a2af1f3c3c4515584a60d3c17951538fe2149c3265151827e07728a7c19b0855453688f893aa2971fc42d091498a5a191a897c7f1225d451e34284c90d5945063cc871708961fe289dc7e7228d235e3f391411076263c89d88d7106a26848a3c81710321d4c37187f8a27710943ac913aa28b26848a1c99311ad45063f388d5133a10943af8816a27f0da4211513d84b21a6a89dc4270dd61fe289cc7e7125624b441d8835131e26843fb86e3102544de16c843ca26b066c169863d0ece10aa899c37b093144c63f38817134220d4496851b0e3244ac3b1863aa25f14b4896c5a10c9d44ae3f3873305962054894c6fb134210464c98962881f104403f840ea24f1e3438a87f8a24b0dac21451238fd2163c31d51218fd2066c213511f933e267288ec7a31015446e3268787087d446632685a70b5200ca88bc68705221b1288ac7c91049) (q (ReplayFast.packedGroup 6 0x213e4b5884e921725ac4ad48af92d622ba42dc96b10b523ee4b5890a91f325ac47d482f92f620ba478c97b11e122564bd889490df25ec437486392f6218a475c97b11f1231e47588c6917f23ac45f48a191d62282490c9431241245e4a18916920b250c482495f92da259a4a4c983130122e64c188b89227260c48948f393062522474c8e911e52576474895e921b23a448648ff91d223fa49cc93912b9239e49c88e6916324e445848979272225a447c939111d0dc64c68370905b263441648ef931a23ba470c98d11c121de4c688769057262c4154937931624da448c98b11211da64bc876891db25dc3b448b392ea1da2423c96f0ed11bee4b486fa908b259437d449d91da12721b8c8b306e101964238064907f2114032483d907e0192419c83d00c900564198014906320c400a482f905e0052416c82d00294d6625987110f361504053831b04a61a6a46fc8df11d626a440d492d8cc211cc0cd84250ece1f9c21386f90ebe1bcc40d89a1132624b432144238fd6108a215c7eb085510963f5842488531fac21447f78fca1fda3fec7e50ff9449e3f2912690371f9c40d463f8fd218fa321c7e90c8518ee3f4863a8c7b1fa431e46418fd2190234bc67d0d2d1a6633e86988d3719f434d53358e424cd2965c05325954d5e2bf932aa6471c7c991522b8e5a48aa89bc7f3226d4a363f9928ca5370b5494d51f78fde47da912c7ed244948063429200a38301048e0522380a6488a8f4c7ed23d146d63f991b4a35b0acc8d6429380aa0a4a14ac05505290a5e02a82968537015414d44ed80ae13b2410c7ef1041208e3f78822903f1fbc40f48258fde209288ac7ef22290a6602a829884e7010c139464b8fe2192a324c7f10c9111063f984408c8f1fc4323464d8fe21932940c7f12501201e3f6880684a31a2c12844a98d1212a2362c6870d890586029816082c7014c0b1416780a6059a0b2c05302c9035e02880d6817b00fc05e4141808205020afc05302bd1a9e34286a68d571a1435546c38d0e1b0a360c6870d811afe34386be84e3010c1384279808609e213ac04304e909de0218276899b011426644cb808a132a268c04509a1133e02284ce89a7011426944398fe610e221dc7f3087510f63f9843c887f1fcc21f51418fca4502354c6850d511ab634286ac90171fb440548098fda2022402c7ed1009200e3f68802a67b1f9499e532980864ca297ec72125f949963f89264a3ff01548ff51ab808a46aa9aac44903364604890535383ce19ca415c82b00294b8e07684f325c5027e06b809d013e1c2a9a8c0650256218441f48d591aa267c4be87d8a69f13b434484a50f114d363c48123268d4d2e38282e505c61e249a4c5a30b4a00ca9a3c7050e0602948f65345804e16aa9a1c1e303ba025405e53418e5e1ada99fc2d501ea03ec1a3918b062d4cf63f487eb1981470e8e18334a6771c4c12c82f2a6730dec23f8606a66f015c300533586c24b1a999d10f20fa1a4c87a5019a0821a4c80c533185b2115c0e38318a65f14bc996c0d101494cae2918568a65301b40118274a64f014c02a83f2a64b3fe47d881fb1e754c8e2bf874ea3071f948c1531d8cfe1cc43e0931ca6431e5498dc2d324d311c498d4991a4d2264298fc6c70e954c7613e86b6a6371ccc4cec7e513394c660ba84048fff1e5438787e50ffd4c5e3ca870f0ff31f943fc531585b20c5a989c8bb113f25b444f531187ea0eca987c2d9063521d643a81a08ff71f943fd513f85a644fa986c27b069e0cc2985c481104147162c9865d0c7926763fc91c513394c2632e8812a307460c46a53078ab2297a982c5f50f114c0e3f582d308d2108a976c03f00864bb2980c04100860dd422983baa5ff0e5c4a5c94b12da22ea97ec03f00860d6c16a8316a5f725244c1889c92e7260c2c58972a2eb45d43b448a58e621f0413e88a506654be612c8e46a5ef0a7c73352d380ca4b4c05652ed85b24bb297ac07100ea0d8a82dc043008a416c846869321114bce02080450bad4bc62cd85d6a5df0dec1f552ed88ae0c6a975c96d12952156024898b10aa030a974c7ef0fe60cfc24b52e7965e11e462752e58e5e1ad2420c97b10820192971c57b254b4a9403252e1962211c459752df8f2a1c3c33e83b9076e094c22186970ff24b764a4898313294b6e0c18084a5b30cec14a486b931621aa959c18d256525c64c989710ed14b5e96b8b8b088e2dfa96bc4490896301296acb7d08922f22421c84300c94aee95d886ea32f2494430c98d10c1212e425919706ad4b4e95b883e924f249c4bd92d1910608e2967c10502914b3632e8cf0a59706140af52c9919a22b28dcd1b91095230e4c188c2a58f16143a752c58f3a4b0e4c1897392e61da2960c397116f264c45b52bf90fe4af64c58854a57725ec44152b981aa125295bc98d10954ad60c792b381fa0212958c0570acd274e224844713a54abe07f8084a55b02d418c52ab895616da954c90f0b754a9e8a188c09087210c096896b10c94a96420897b12114a8e07a8084a5430644042529f9a2e1c5c5cb529d859e1124213529b86b60d2294cc16f02fa17b294bd1230f2e1ba43fb511d8fda447294ac427250e190a2ecc3f307d604640c181608ba317443b885d8a5271fc429688250ef2191a939c7f124e61922948d2650c9a1c2c2d485a705b6) (ReplayFast.packedGroup 6 0x53263998818a98f1e5c3fd49818f922602a62c7b32585530e1be8294a98311bc169899ea97f0b5418c54bd8f521e22a5dc2d50e1502b607180aca973066c21454b784b20e5aa5ac58f0c7952ce2428824a96312cc34d54af84de0eeaa56c45306ea505ca5454ab88a646d2a54c45328f5529e1ba934b236950fe09f943ea94b146c93754a3a41e1c2a9c7c7a9271d52863fb91d9102d527e9a5843ea93b148ca00549b8f521a92a4cc6f50c75525e13e83d0a92b024c01954938e2e1fdaa48c26f0765523e0a2948d8c1e17b2a45c715271147be89c91eea91305fc0af548784de1a9aa42c27d0661520e3e586c0a9031f0413e931d24f749ec1e8547f8a024a92a3ec67f0f824b0aa3dc375087551e641d8816a8ef1eac09f85d4a8e751cc9bd547585ca10f2a39d3a10bd951c60cd842b0df249baa37c7990ff551b6167844924f151ae4a487dca8d31b943fb546782ce488c08d843aa8cb211c4c75255a4aa08c2a31c84110b15186041807f0c65517e0a287c3243f163490f545d8f1a4dcaa2dc145249d51663848318a8af05143e1924ea8ab0dac2125453830a0592a28c2b70531513e36386a6a3e720748f991a2a89b063c319944b80fa08faa24c6ed1025511e3d5813f0ba551162e985d10f4e1332a21c5990ba551068e3863ea87f1eac1db543d831a1052a1dc5e521f950e6499899926e54b269648356a86f0dd41db53af88ae4ebaa1ac18102bd4f262c693c8a86709bc39386aca86301e4319542f8f2e4dcc8e39204a85b06d492c542b8a4e4fe2a14c72b284f118c405542587ea1f72a11c58d0b6d50863dd860d102e4534339541f8bae063c2878630a83b0b6421c541b86ea1e22a0cc7970c1a1fec4c8c9910ce5505e21f82df093150564898949258616ec1c687dca827140415892a5a54a15daa08c933134e205aa07c7b10f1a4fdaa06c70f0f2a1fda8adc45b22b54d4e41b85ed26a618f2a05c2d923695026171940785ca486aa02c26506294fb62c793eca807149c323540189d615929ffd3f30ce54ff625184caa7f71f1440f53f98e5a02ec2ab53f7a27218ec37486f10fee476440953f58f3e4b0a9f6c797270644e431d89a127d94fce49e893b106a447c9f8c7f70dc6204a9f7d11f0c764fb63788812a7d74bac34a53e98d8e135435f53e7926618f29f2c6c727c7182c3ec53e1a3b21fe29efc24904e14f7648b8998a7b30da422393d8a6bf4d7c4cc53db83ce17b2931c13f06ee498c2eb53d98ff249d421253d7896616dc29d890312294efe49088eca7471e343da93a30c1e448c26a892f277e1afa9eac78f0b26183c9dc53d38f8a142428b86bea7a316642e753cf85720a4a9e6d1fb0c754f2e25a88e900c94f2630785eaa78f1c8c3d08802a78b1e3c34a53c38fb24f064a1897ca77f252436387d8898b1c9426286a4a77b25c44d053bb926623b29dcc4b3267d4ede04d80d6a76b20d44bf53b3832218ca9d8c78f0d921f6a9d7c2d9087d4eb63069277a70649da9d5c949125d4ea6229843ea74f1e3430b938312fe1f729d2c34906960b7414b53a38b26183c89185eb2743247c497539fa6ca268a9cec2df08714e6e9c4863ea73311cc46f892ca72f0da4212536f8e4a4dba9cac83f272722c41aa53918d924a76388929ca67f4cfc902538f84de0ed29c6c9a1271747ec9025389a38e1fe29c3c7170ff14e1615882a313194e0e8fd8835227d4e06259860d0b1a1e6c2db537f829621ac419537d8a4615929bdc51b12d14de61b4842aa6ef1a549bac5b7122e25329b9c7150fed4dc639287a726df1324352536da4de471c3fd536b8f1a4da638a935b26cf471c3fb536586d24b0a9b1c61322194d8630b866ea6bf20dc337535d8e52200a9adc59326ab146c31d53419e7e07c4795533f8b6e4c2e489892ea5cb04640af52e38e2e483296fc7910c2e1f6296cc51b0c7d4b4e41f88b106ad4b3e38a920ca5671684323529d89661a5294bc6130fb14a56169842aa523247c2f55289893e13b2938c6c90fb1491630787d8a40b146c8915203809e4b8a8e9c03725a5473e3f292dea3971fc494851c58fd64a528bcc7e9239544d62379134a2ef1f948bc516d859e4d5204fc051013d0d661ac933ea29f11ac94445d9a64e176289fc7e5252d44663f891188dcf1b9c8bb48a58cfe2292892c7ef2489446e3f9911a933f1fac8a7499388da45b24c6c67f2681262e3e7916093071fbc98549818fde480a4bdc7eb227d25e602592ce92ef19fc972497580aa4b624b7c2c1256525b63f391c492d71fac94e49698fd249c24b3c72d23a525963f7920492b711a48e749418fce250235cc67f0d71109e3f584268d2b19f434a412b807204aa35ac67f0d69097601d825c84bf00ec12f425b8076096a25bc03d096d12d601e84b4897300f425c40a9806e02a2055c037015502b601b80ac8297012c0a54149809605220a7c04b029d0536025814c828f012c0a340c180920302062c0490189030e02480c2818f01240634281809a0a02141c04d050509fe026827e825f00e40974285809a0a12096c039025925463f5912489b3013c26c44db809e136a26bc04f09ad137602784dc902f1f9c40b46b78cfe1ada44dc993113524464c98910928f264c4a34847933e211a24ec99f0939250e4cf89509237267c48d487d933e21f2446c96b1119))) (q (ReplayFast.packedGroup 6 0x1c7c19b874d058a148c2b2850b0ad20e84a97840d0dc2155c2a880ef099246540c68d1b1a16339c30b9107220219ac8254911922225fa5e7c9490fb510362bf85230ad21c7c5e7870b0aca0cdc3a6850b058a1b1c02b84eb09ce1b5c2ab840d0aa154e64908986aa671974a0753eb973611246534bbb8f6a184c32885ea881b02741a180ef01ae086c8d7871f2a5e119c1fa84ab099e192c20688292a7244742e98443060210bc2c5921b048e11845dd93eb1a1234645ed8cf3194633fc60986130ca61ec44bd879306d23b2446c87e725854fae9f58b9f1a2233ec6838c1b0c26194412c907aa7d71e3c3d887db130a25f4975911f0d2a363e37191e297772eec60b8d2317be33dc68a8ca706d21e743dd867d198745d44bd4bbb8fd21f9c6c7440d86860274164846707ea209c5dd848d090e1eac99e85d30b161e1c90d824705ae0eec221840d19f2318c6908d0f1952345c3da836b0c2619f43c787dd108e25f2206c40d19861e343f1897f106a4c5c94f87f8881b1034661cca719ee318468a87950f862ebe1b59176881b1e342068baf0f6a184c3ed8cc3130a1c3c9f54baf975e32dc3fc92dd0d2910363c6840d0c262ebc3fc8995131e25248b787db19131d7c211440d8f1a33c43da87db12fe450c41a8423262e0dac64443378afe148c2b48565179e1c7c3a182c101e654c4aa7870b081a0b5c2aa9533066e46f440e86c12a8954ce2bf85230ad203cc2b2871f07be54cca9d9288aa9f1fb43f78828aa670f7c1ed86c0a04b037c06e9024a6fb06241d48416a34b023c061457981d6038479945758aea017c2bc4bcf8a461c7c2bf86870d0a2f3c3bb86870d1615fc38f85232a5e1d34160937d234a0144a9880d1043a1594aa592892a6554b639982d3133946962bf871f0e9a4df434387770a46159c8d2952caa6f13fc761537da6fa148ca9b8568aa7b06241dd55378eee1df4343852301e60cfca9d80d72512024c2aa43a18afe148c1d08564a5d33acc73086b31d992f3e16286e10a2215424aac3dd02c91036160953c8743015c35785230e3e15fc206874d0d8e0b1428586e10d0a15a44aa87ef104e2074385809d06862eec3d48bcf25124d3c1d086ac979f54dc04e834317761ea402b84d50a4654bc301954b0f0e166497482472a9e12345e7554f8f660fd420a81890776110caa795510fb61e446755551930a255c35a873117c1553e3d9878d0fb626144bf8957106a1ad437187f8aa6f0f740c18414a5d302741a18bbb0fde148ca9784670ee2162c3c3859926924d2c1238bcf019612348d783bb088631846538d2119d20dac3cb87c122ed2f3e06b80ef0aad2eee2078417091a01e406b495588ce13542bf871f081a1d3436389550a461abc28582c50dc215a434280572a5e0fd497483df07ae20a43f687a12a6e1c2c3c4934b0686162c2cc849701964654205954f1a4619fc3d987db130a25fc4ab86b50dde1cc44b88bcf06d22eea855d029215a19b4855554faa9e312c3cf8d70aa9f1e443c98c32aa9b4ed43fd554ba692180a4aac7b9241625544bb52e98a4615a434280572a5e103c20a87a900f2060c0c4954709ca4ba43bd95498f0e180a974d2e90eea1de4385809d0686027c249821b05c654d60918032a5d3180c3bf870b06864d2c249440d8afe1c7c29195350e861abc291871f0afe55142b4833f2a92103424c92e907be54ea206c2c10a4615a4a98833f081a124c1ef898b0efe54ea206c5230819552635785232a8f4a242a8440d88fe10348d155458582148c3f7881d0ad20cfca98953b2512155417e80930e16035ca96848d2a7f020420a52898a0a4a22a9dc2c100ae148ca9784e509be02140c186030ee21e1c3c185992a7654fc2678554aa8725244d1440d8eee1dbc291840d067e15a219bc70b066e124c8d1836284b7090412d5541860a09caa9fc70b0ad254f617e9530aa77015c34286a70e161e241238569013a4d22a9cc7a30f42133c2a85537a5121542a9ac0f90aad54ce05d8554aa630cfc0798362975f1c3c38b8baeaa5f011401f8554881b0b0402b8523092612643f9840d2a5a1c2c8f38433085e10dc1b1934f00e2527aa96c6890f0613b42b4821d0c051036160805700ee01f4040850506c610342aa91a305b211441ba80b3060a47b41dd8113087d54ae40c914d0ce949b63f982df24da10faa94c7170ff9549e3f9837b22ad54963b9843eaa030deca8055238b1a16eaa90c18102c9547e14786c4aa3b04aca8dc86110d95466399881aaa2f22e41cc55158f4a11541ba88050e0210faa89c36728f954461bd83eca9db1834a76921eaa1f0b7ca55550d8f1a1feaa85c58d291d54263cb9386aa0f0dec240843aaa0b1c44a585503909e2192a80c47d29ff0b7c22054fd894a16aaa7dc51b0a8153d68df94f4a9f31ec440b54f7832a10faa7ac9290c3d53ce14883f2a9e31c543fe54ef82320582a76c673123624eaa75c75d0de218eaa74c36707a5539e16c8457087153964d389991032205c37187530fed260e3e48982a2430b4c89054e386f61e22a70c7b12941537e3d58788a99f24d4499927d134e533aa6ec7cb09d61afaa6dc2590f3a1a5aa6cc4791281535e1b392c2a9ab1be421554d3833652d2a68c47b102d533e2398819102e1bcc3af842aa99311eca6454cd8cfa4b0aa65c44712f5) (q (ReplayFast.packedGroup 6 0x1a9aab4c16b020a07fcab4400591f246fc00284d6875f0ebc20b517b820245eab50c08f01815a7e3d287a104e95a7604d91ecad2f1c14b4b569b80a60154aad52e7a5ce32ac632846b16914b9e973846d08e62c8a73cc46d18b5378e2398b1a9bc3378c7228e79072a3782b4cc0dd1b9d5a5e18d95550631509e395876f284d5a560b59693820a051ab48c7770f0a085c10983f2ad0b0f1c20052f7ad0a4bdc72a425b872a096a1f0c7052d1a1e0c3c286850d0e1a2c3b7805523520a5c1de91ed076e0f84091568f81de024c06b568d808600fc18d568b811602a2aaac6850d165552b44c0ed01be373ab43c3951855378eb438de3071e377ab43c3910726391aa9ec40f2a7a1052b42c2ab054a39026aacd55107936ce07180eb1b653556430812e9aa7354c6aa5683875a594ab40c1910a1218cab3fcde50bca376ab3ec95f11b610a2b3dc07b00f2105ab3cc0810106105a695cd2d1a561b2469456779816304c2598c08aceb21fc4358146ace71a1434382c50dc2020420b56538d0a1a2cb2956719d121f5c76348b5a2de22d2718c6931c6159be0b68148acdb013c0258dfa9aa71a143438d530d923542b35c7770f06180a748cee11da21f5c74856698a2e1b82b33c0cb0ad1599671c96639d7e19b476356618df21902b2fc6850d160afc13a53778e2212cc9bb565d8ca2164c31e565b8a1a1332b2cc3cb1be15936020964cacaf39546f583931d1d595610983ec9d0339143498e80aca70af413a4ecb9d6e3b2c2f28e02aca3086c2b6564f86b61d2ab26c113012a47b2b25c827103d59262338824ac8f118cb22c7a11015590e0d981af0065521e3d49486a497142c92556418e020d221c2c24d070958fe39386a4a4970ae4925563d893e133ab1dc52d0ad158e6430812aa38305fc8e05637848a09c25ddc593177558d61bd87cd07d958ce13a83bd057e1b02b18c38105c610e2b17c6c5279e1afab16c6ad057e1a92b15c725097e1ab2b14c0f902021552b13c0f70aad453630b87b1229a19cab12c0f1276d588e39f870aac17014c02882288c9f06fc327960aac4324e4433561f8a4e192ab05c1bf2c15193e3c3864eac3b120488a55d989665762b0dc5230afe5002ad7d5af12f9586641391f6ac2f0af413c56158d0e1f2ca6f561390b621eab08c61724ed537e2cc94deac1f25f43ee548b8f76164c9fb535ba9164d6ab06d3e11025582e9298440ac13471c32056078f6a184cb02c7f72c074ed43ec560186ce1f0c42355ff8d6a1f6426a860b0bfd57f627594dd2bee182436292cb057200b414955fb830605924a1c943131d193e32685330c9d57e62d085feabef13ac3e585fea6131eec98452d190824b428d0c6872341538e3f994e2aac30b5c16d9560abeb49f44d491e2a28f1e9c8a355f3837e1922af8c827100957beade8696abdb0aec1b155eb82ba1802af4d5bd0fb1579e1bc8115077557968f186f3084516c645c894925860e642d887dcabc70dec21c55e18dae1d22aefc95f11655776aa191e2abb74bac49855d98d2a14ecaebc9051299575615f8278aba7144426955d186ce211aae7c93313321ff2ae6c7ef0f92572e1b98788ab930b3c21155c78d8e4dc2ae2c2450525501e3c395a1280e10faae1c5270a621332ae0c3b10ba156fe137872706294dbe264936f0ba2175c28b85990c6156f64a3897eab7703fc11f55b9827e175aadbd11f23c556d61bc8133076d56ce18e831904ca0b6c01955b18b36511aad7d11f102556b63cc95ab888e1fe28a6d14d1025521e3939486a94f1fcca5355a98f2e1fdaad3c959118e0f52ad2c1fb2ab9568e0b19581823a046c3c4485d8a4656022adc8ff10b9154e2ad86ff0aa5004e00984b6ab430e04171843eab3f04ac20088d110cd55fe278849b025a55fc25a4927858a249aacec6b30501566e13387270d4d22464358891028e09fc0f2831f01ad566601b80e71065565e07180370096041442152518e021c242ab49278046006c0c8925080c71cdc385406180c6018402e89270c39565628b86e12b2a1ab234ec5110e3e1a72acac71b0dc1564e3d486ac90e723fc4395591824a0e4c2da85d5077230aaac7c4b511d2214aac6c07f0c6154fe041953eab1701e43185589828e004413f55878b3656160d58648ab07149c9404bb18ed61de42e94bad891e208a5d3cbad0c2e184c5d34bad975a18345d855818e5a52eaabfc8e910d155f60c7863090ab023c42a48a98f9e05744548606aaf71f3414886c0aaf31bfc3848314aaef1cacabac7a51015153e2a3854f0e150fc602a817f02220214143815e87d30fc43bd83e8aae7148c2ab557192ae22ca34ec69d099946560779194823f047c3c4556f820a04b2ab6c24904e91a86350827487b30f8c1ec8788aad7041c096556992f2559e436956590c204b2aaec0892ab9215e95b8856aac704aca8d8148aac30de4019555d8186557442b555f821a068c0a4886f10f1557695b80aaaab71e143bb83ee902b1fac3ad895f11b6269440a475b8eb61d94aacd1e32aaf45142115555857609d2aa9c7ab027e0edc1dd82bd04e551e63299478aaa303f48c6554590b221bc0a4525b808a496aa9dd1bf00ca21c447f814b0026135aa97c7f30fda4ae696b8c19173a11146545195812602f219bd54f066d103629193f887434ae424943378afe) (ReplayFast.packedGroup 6 0x32c2b557b982220582bdbc35b0e421d2c18a86c704a65ebabdac2dd05160942bd9c6f323c55ec63d887bd18f15ebe38787950d2d47e63c3837923f21932bd6d7a92c86192432585a90a6600cabd5c28f04a15ea62d397a78a62191abd2c52701765e8e3968558a3cf149c8f357a1808601d40208073082a0ecabcfc51b28825032bced53d07695d6601980572eb15e6e01884a52eb15e661328250af2f1f340ae84eb28021824a8f85a5241d5e563c1870aaf271264249979183525e3e1ba93aeaf1b5e343c38646af1b192c32387710b4e0ed41329642af171fe493a9278af131c8416c8314acfb0b4c39887eb2cf949ee13e927b2f0f1b2498e578585aa0d6c3908345077a0c52ba4d3e1131e1bccba4578385b2578abc0c2d52eff1c8438551c58cc2066c40c88170de61bc43ae91c4aefb1fe48ec94d8aef745048ec94c8aef31c8429691a2aeef1684a01539b8a364e6a9f0d3e123c55dd6ad69275299557261b484452b915dce1fb87b70fb55b0e33f96c2aee31a1ca5140038096000aa4fc7f3293d5d5e3f397568c3f05dc30f56a7854a5a9a002c04f00090f8637e83e0ab3f05d4acf536f8f4e4dbaa10c6572841523e3e1948ea6971fcc9a5534f80ae4d3a8bcc51b22f144d63f59134abeb1ef4afa562b88ba58aaa11c797284524960fd8924ae171ec4b8555a581b65692acbc16d2b2d565616295948eb71bb43ad550b8f86542a1f8c04107e14eb632893aca73319849cc533f8b1e4cfa9dcc79b277146ee01c91baaeb70dacbad57518e3a5d4225ac50309694abe02992aeae2b118cb8a56bb81c24692b54c4fd2d7552f634294bc853f05c4b54425b853e096a1d7c189075d5dbe0b9812cab3b0a94ace576d8cb653629d8c7b327611276340849cac8f1c94b2345cd857e1732abac4612ae91a8615f86a0aed7063cb6657098a525c22b68c17f2da15b0628896c0aed31f1ca5957678e46591ab4bc6fd2d2d578638d95e0aa3f1f34a8f554185765502812c0e1204915e6076857892ab060c4aa53858f724e124c6c7b9131925e60b5897892ef1ee44bb4975856a25d24adc7eb12b5571615995c4aecb01247af563d8a0a58f2bb1c48d22295d863e28824a8671ea4a19575f8e5244728d6c04323595d7606a834cabeb11b4afa91d0aeb70b3c2368422aeb31f14b1757578cfe44a4905575583de07cc7a657538902578ab95c3792e554a2e292928b035a10fa947c82722fd472e0ca93aea32f05dc8cb44bf81761a1429391cb0ab21c2c0d781b3097e4a3aa5fc35b297d5d46231882710115d3e2318808ae9b49f44cd87faae9708f411d8084ae9345bc21144c58dba1312b15c7a904de259cb1582db05ae00cc1bc813307755d1eb7386beae8b4a1c2145169a2d2206aba1c6e30dd65562ba0c7cd0d895cfe28b8632a5430b0495056ef857609c2a9dc97111820f42438c7291015173628896ee8b8b17142e68788800754ec002800310e2052ab9ec271293609cab9dc74d2e731bfc2b446238e421d3225ac17d0fae188a005c03d11e2210400584b4ae6f03cc9db57358e1215b28dcd1b9236d5cce1a1870aad4307a4b505731804a1332b97c5f50c515bfe07d96fea2f70b0c8bd40a381460284385572d8f4e5c02b95c37700655ca60188272ae4f148c38f870a8383070401957258e2a146c29d52af83024aba953c36b07aa4a9c211541b8fe6506ab91c37706f2483ab90d3af23465c7e0d881ad23d95c7638f852326ae5c6eb55971981e6027a8e6c71d23992496b5f810d1249562e03e958aae2f11fca5456458e465912b8ad4e70e561dcc405571393522062b88c37b27395c3e3448685099d5c363b983ecae171e34b06570981660b6c0525567820a559ab83c2110c9555be0b5956eae0b060c1ee815eae07132cb7384a10ac95c0638d86a6adff153405e411f8242047ab7dc0892df5451e3929146adfb158430456fb81b602aab7cc2ff0e152156119885510fd5bde2848084adeb2164061431d8afe1332189c3130e020c72b79c14b2acb21cc26d48f990e223e426b4925a2b2051a30fc61f2aca2492b78c7ab0ba55bbe35186e0addb064420a56eb8936135ab74c511099d142e28584ecac7f09c4b1f8274aceb59d41185639ac7223daa5ec37329795b9e24f850509955b96073853901555b8e04580aaadc31f1c41256df858a0212b6ec59b0c995a4e0c780f1047d559e0b595672d25557606d955cadb70834a7756d98112036c06156d7ab020582b6ac88104615b4e4408238ada3044410e816087af0f7c1eb878890431f2441049cf8b3619224e6c9cf139a0212b67c2c5082d5b362898630ad9700640108084ad93005c00f8084ad8f01e403e86310b3218cab62c4a109995b0e4b889530d7555ae16286e0813305ccab54097812e026438556c18d461332060c329018158de1599636a37b0f948de56bf83f64692421c03910855af601c817709fe210ab5dc49b0d661362b5cc21b276d5ade0c294eead6b166430456b3807e03dc04256b18abe1c2aabbc78d0ff1117e22f9576ad5f128c2685651aca2208ab56c5630e155aae19c870aad5317940a4454781f6151c04c80bcad0b0a8cb42483f907e234420056a7809a13dc359883f0507225c1415197825a465c30e56a582324b2aa25c18f289655f212fc29f0482097ab51c2c5057a)))) (q (q (ReplayFast.packedGroup 6 0x467ac93c4532e215d36ba6897aae2f06a4b8b59258f62648e33093ecb2431dc4304591f856a0d8ac8ed71d264561be30186010efe1e0c2d285a300ae61bac8dd323067e4d5ac8cc1b52951645e2d88994b2231ca4c885915890e208ac89c7a526b9644622d8808b21f06d4929590d816e0d8ac85c487037e603ac84c7c7243149ae292926ab20f613cc82d8ff30624d5ac81c45d2451454e293915324ca64062d385a930df61bc38558ff8e3e15fcab952338afe48cac7ed287296963ee1ba845331d961464c7892b132a244c4cb89030b1e6024259819530a253eac7cc7a908a61f1cc1440b38afe02cac7bc57f31eb148c2aa522986b60b54914440d8afe1032945c45d06ea0b64b90896704ca4a2ac79c125032a0772c78c19b3011513e12987a1289d5476082816b2a3963be22d9710b1db12149ce55d18f6e5742c75c3730272102c1db54bb8e56509ca5d58e98a1e134ac73c56f0ad563963e398d2b1c71e8439186acb1bb011402186acb0531a14c6e57f7afee60a2c70c4873155637e11581d8b1bb506c1ba85a3293e60a40d882692691636e3e385feb1b303c404f58d7890e4a32c6ac6c729b9634e2478824b1a319549dcc58f2771633e31491db276759e49d958cdad4a3dc2c65c3671d1560f62c6983cb193094c1d958c78b1a5232c62c71f0a4e155ac61d2dd296163060da82df275162fe0da845303bd62f60ad85a5024562ee36b957aa98b19fca6251558e361d348aa86a6b173183cc5bd245316b625c2db585584de564cc2a94aeb167244c3cb87e50cfa4a7425992c30fa216dac58c77706f611fcbe481bb264e06dc8f640b38a461c7c2b293572c7a02cc2aa40b98f9e4d2a059c0b30172035ac57c1a9093162b6a4387432d4562ae0d494a8b153471ca0658a78e061e22c48c36b0f2e62428fcc37723f162960d59870b14711749c758a1ae561e22c4fc58d308962462c69890b13b20ac42453a986ea4ea2c4dd039086240dac4cc1bf2f91625e36384ab0d49625616f843d890610f2c49c3752f8d62463e19176b11f015402b86c4975f1edc5d758898f6e6222c46c7153117146c29f588986ce16c2c43c1b52f1d62160ca8640b10760240f69204b10309141f7587f848a0a52c3ec453285957e63e395f8b0f71204a0558798e4e1aa2c3bc1b5225d618e1b39862a57f4afc119551daa3a051a49bc039007a16fa483c90911e212da332c665126e241ac3ac4672dc1611633f9844b0e71efcaef57b586fa5ed2c38c52d0c9561be17082dd006561b62969230b0d7163c2df54f3891253ca0c9c1250b7505460a88192b0d31c4c34a5249844a088c0649248abaf575ca7d5867926e1992c32c5b7122e23b2c31ce870b6161862d08788ad4711743d49433290e09bca57938f2d46144418980b5235d617e1bf8032a48b1e4492257958a5a5eb416e9794b0bb1be421357f38f225fcac20c7913081616e14883ea9223564c2558910b0b31f3414883eeb0af1ca4aba5855895604942df49118f221a9c1dc86c7024a2442922c7b52489244648885bcb0a712ac2b78550b0a316fc053812503c1613e0d5961eae8b5d14c04584da32a076ac25c8d90c82612637a92c2b08f3a2cb0758458f7e4b0ac21c27b07ea0faa939c1ab24e5610633f87b32fa95e661bb9798b07f1f14360583d8c1e16ea0a0c113028160ee3f5892f126a4b0c93e86f7085516c63c885b0a3af143c26544a1ac56128282ad62b30593ed628d91d69e7b415479e82071f695e6616b9798b073128cc1544a18d0a1c9ca1984a1305560de16e828d04a160d60e1811303c560ce2459114b06302dc05880d6b05f09ec3605829ab2660a4353582da866521ca5e84a3305152363da948cb05750cca4398298a22132ac13c02f0385609608f81c2a95f1ea4a5758238626072c1d958218906543ac0fc6ff0e99466638f9198a9af1edca6b56cf83065b3ac0ec07f00f20d8ac0dc0f90179475e8eb9808b033072c18d57558e32257a7d6c2c106c53cde79b82071f5940ce08c97049e773cec7d88207209d3dc67b890331f52081c79a4f71aeaa3f3c0fb8f1e9e2f3d8c7b882071e2d502e228940ab02f01ec03c8414b02b1214c09c2df08796046324864b0f0e1c2421f580f88821c24412980d8ef21932a7fc48529fd602e33f87c104fa54eac04c58f30114d66975890326b1602628d8640b00f211c4a25805ae0a057c09c83b689431284385580389421342c00c2c108295ffe28784ceaffb12ac2a857fb84d20ed2bfcc1e301f24d0abfbc26900655c4623e9710a82f505c21d57f589065ef2355c6a70d56141424f872509955fce3da860f0fb95fc636397ef84a61a9abf6c18b02815fae02b84e900655fa61bd91db26725f9e15b8294afcb475c32054f38f9a53cabcad7950c8d3a2e7458e87108d5f8e2c78640afc3014c0288226922324443ec57df894e16aabeec1bf247748ec384864aafb74b2c304462f8c5e06140c883e8afb306a421e57d7835210eabeac7e90b1e25c2be9c41507715f460d497c8af9f094c35557cd81aa0892be5c6ad2c5a09c2be4c37b08fe1102be3c2df090611029e6d3090b2619749e689a0af8b1c843a757c385a60dac13e83d10662229c462530d8e9a4c34360540585ae5012be0c18302c15efe14887cd2af60fac36383f50fb55ef616f91b4af77) (q (ReplayFast.packedGroup 6 0x1d94669851b0fce16b4b519747172a342c16787190e5e5d5c2108fb494fb24442c78a7d14f264943d887e70f224d9459f93990886118c2308b9518220da49358d0922c233c4c97865d08e22f64c5d8d0b298a268c933526b86d20b3c3d887e70cfa1c4c12c88b30ed24bac44f88bf24fa536c99d82f7072e108c36986d101ca0ffc2389394a2c31e4448899250f62163c9b28b3f02ba1f3c9cc846118220da42218a7f14f61f9c2d687a1325e11c45ec98bb1a1619fcb6198410ed20fd49d9967b2cf225fc45f87db2a9249ac8b083970d8e4ff4be753998b1e1ec43f389110f2216b4cac96450ed61dc43b987a51a12633c608867d06d225c448e897f13424584678860f0cba49142f592670d8e135435f8d0aa6cb1f9c2398661273e110c230892d2732304446c86ed26c94e7e3f399592c8a1e946848c110cfa4e7c40b5949a2de2512c92cd1112221e4488a8467324a668c678858d0f6a1fac38e88272ea266949e38b9518223424ae483693291669e0cd87eb298260ec46c98490c8566963d284611009668eb0c8910b3431b5c3a5599f8fe21c7c8a9496b889225aca84592589023282488c9111a1d4aee95d814ca5234a444d157078b1e6532a96c0eb056249528bbd59f0b7524464889177324a119ca96837b08fa34445ec87b10e66478c4d088352d0230448a0998317295a0653f8a7b30f954b6c9289112e0e1e4468887b12d02119c6508b3f18221224223836917b25d0ca9656818f621e44650968118215c1ec92917712221e4468887b1333e119c6508b3f035612245ec873323c6268441a9373330a334c5ca852708ba02ecb8381deb33f244468885ad333e176c30786630c5220a4886599f83ca2444c928d110f62667c4d088350f224dcc650849719a66614c818b94b33f119c8f1920b320f1cccc838cf0b33b1c6c352599b8e420c5accbc28b07d56496c92999722ed6666414910ab32f629459f4d8f9b1e1fdacc7c5ad0c5220a4ccb8cf0b24b663cc92917733320dec0da998319e252a4a808b950cc63044bbd8bd8b333663cc9289110b5a18a4650882919e211ccccbc60f21d166560d985330c99664ea6e93e52bed663e8a59176b24b244468857498e420c628bbc91122ee5d2423f8cfd1a22649459f574992225d24cc759918d92536acc7ccfd0b1e3444966940eae9345dc4888cfd0b1e3444a07866106f629ec59f933902ba476cb8b81a9044659ecb3c823b233d49a622482cf0e2e49a25aec65d16b95a06239844706d25d0cba495ac89af20b447b84d6a2ef24443c88ca119fa34442c787b127da653432e8b3f19e245dc60887b114fe29ec3c885ad2d02119c2448bd90e66478c4d0883526e65034cc28cd31a1258ac5ca51778f621f9422383690ff645dc4ca8471298a641e5ec92271a155a063e7815d14fe29ec1b991b307e6415413d8771238608a411381a7232209149a451c3817e03545ec84710e660b4c8e191e29223587448854bd89025b8282ac6032d021822488c79120aa4454233848b1942343c5ec89112e9a3042488c48b1a1e1f243f7879106e6452c678860f0f6a641c6699373132a244c4a494232fe6491425983f50d8e342448894bcb31b1ed4307858d123e25242f593e924893a5e3c8858d0c1e1ed474b92c2b30b1124a8450558f921fbc3c885ad330a4454233848d0916328453d8a7f1a1e33f459f8bd903365d34608905533195d36223974cb31b343c2d68d09281a263c49598090166334acc5c19b23024482cc4d16f2971661e2379774acfb19fcb3e598599422e546878cfd089254244c7916f30662f648909763167d44862379120b30706d49d7585f86fa617acc0d4270e561fc416a9240b2ff268c4a0597d835644bab51c45d06e64e3ca19872730561ea4c6e8409081612ec012808506c25a8acbdc2d52f6d574eae984d332f314343a645318e1214c4299968d006565de3d086a6b2eb1f1c3c459738e3a209c401597184a60e5a4b5d27512d55fdec6e97f687470e8c3c4596f8a1a1592488c58b0ee216b438d891131ba1a9413493fd00de5eb2cb6d96d282f1dcccac512d836a0dd49d494170e1244b2cb6d96b0ee26562cb5c1b5087e1c243265969808601041dd59678f4a572acb2d88911b1658e1fa84b30f2223cc48994b1253a094c3eb83b3024a1702bdcc17f2f71658627587cb2c5d657e3979756a71b4e3440b4ed99db21f9c23f97c921da0b24408895eb2bb1104cadc77b1049258e33f873104fa258acacc71d101553de2c787e9132a263c961892b06ca53dcc04595789761d04b8151f5a3ea4812c2ac72730a9655636b94dca2cf12248b3595389d65374ca8c7410ad55d1e36b97470d49653e06a834ab29b066c33094cf0c7935ce3318d72b29724cc90259498cfa45d2ca3c1bf2f8d651613e86bab2874b0cca0d1fb293164fe2bf874cb25f1f9cc97593d88b64872c9dc65d27d964e639991e2b2034994c80864cb26f1224bdf59358f9a1b02b0fc1b52c3d64ce1598294ab6f56dc4c75931891246ca8cdc7f1233549ae0ae87cf0c0e0adc145919f235e063493581a72a9549ae39487ed03b6087c05883412692048c93556c38e5e05743d887e70f9e476c1f483650f0e09ecb6184d50c1164b646c992cb25f1d6c3b492c324fa64b64d195e4b257482cc2089a08eb71bdc3ad59298b12) (ReplayFast.packedGroup 6 0x591438e8d090fda29fc53d838b0b5a06ac8a99575225e64046698c11081e18a4678980309660fdc30790c0b38334441b587b70842119c3c88d0f10523a8c5ca82d5338234243428727338a33f4ce4c7f12481671eba193e0b38b163cadb59c186d6119c7518b950e1e6704221931727c2670e4c786f322de4742ce0c2d5281a66fe4cb92eb2f6d66f616999b6abbf4764a06531f86d610aa3b0c73104fa19fc4b195df069e4c7c3b059bb8f6e183c32f945ab0970dac3f4819b3076612c8b1580d8a5a603440f59b98e421d2acdbd183084566d63f8852d225e49041a182dd0ada1394b21580f8892460ca3650bf8cbe42faadbd80f0dca1bb4adb87f6b367268c76792c2b2ff5f64331891f32fd66c63f2879107ee111cad6978b132a1bdcc4459af8f8a60bacd6c8b9072d66ae38f8045007e63dacd4d7eb0d8966960a98632b07b1e44c1e58638f6e0fdcc3159a384fa4262a32c67d28ca5032cd0c4e50951667ea8b8994b31f1f2cc17596d88ee64e2b61c60f0f225b0a3adc3f708da0dac3d887eb325a1d6cc4459438d921c4cb515925859e57d2c83c27d11b2230c1e857d98cc6542a064c07b01924e92a4cc5a1316e44ba11bc995131e4b0c4959498846b08d402d8236acc31f2c2d086090bfe1afca9dc1532e7d529e38d99a0a91b06acbe6539f835662da8bac2d52b7d458eb30842a9d534a14c3989a30dda4b0a751c2cf0892661493a842288433aa49cf936508424e7c754845b22c5108667e858f0fd20e2c62d87b70f2216b48ba8d11294e10843148cf10c1e197475189411346247c4a492c3291a0f14bf954a7a2ea34449cf8ea90716316c23c8477167e2f6473dc2df08b65f62210ccfd22ea34449cf8ea90716316c3db842122ea34442c787e9273e3aa41c58c5b0f6e29fc53d87913256342c3e594a71822103c1fb8e7b2a765f5413d897f0d821b1cbb9442188b60d941b3939d087630445ec81a930ae2cfc2108cd2a59b14b42b6526b8b1e0e2c62d8d1108da0dac3db87913256342c93592cd23871f2c27594dd0d8a1d0413d91c30ad549ae236836b24d54e463c89390b16f1f2c27595f72d4a18229cfcca1316e34441c58c5b1d521c742369906a4d749ac9cf59079d520e2c62d95751822103c1fb90bcb16f3aa44138822a2eb209c75450bf88d60dac3f5858f033660ec32190558df21bd48ba899e9d5329fc53d90551a223aa485f98b70c9e2cfc331987719e162de85f8ea920aa3444414838b19fa198459f8c5b035252a4608840f07ee433285fcea91a1e4154688838b18b61edc53f8a7b27da33f485f864f167d42fe687838b18b61edc82a8d1127da33f4754882908f25a04608840f07ee42fa754cd0f20aa3444414838b18b61edc3c88ca106d611b4754998f229633f42c7980f8fca25c496189a1132a363a82acd0f0716316c3c896e119e2163482a8ca1301e33f4c5b865f104a5d8459f877b1a1619fc3f294e731c22e546089141319f57444c758b7b01e33f4b708cf10c1e16b43148d0f0716316c3db8791270624744bf924f316e439ac07d055194220943bd81b5301d4156b708cf10b1a343c3f2838b18b61edc3c8836b104a5d843bd8d0b0cfe51f482a8995024a6614a0687fb172a34242218447295e3042c5cd37319a562de1e487dcb07711ac1b5819b3075625e9a497eb0c0a5cfc35f491182ba1f3c3b887731221529e3d28455294d61ce3f488131346650c4d05841a5f64ceabe7c7cd0d7d5d5e2c698b8ae0f252448987910b82625c3ec56c3908e243c4be98b6ad470964a6d894b0739556623d91e2aa9358f42a848b586d20b3c12c8429116a0e729fec4732b914e663e6998ca397537414a45bd8c1e16343c889131292472c2de52a9904e260a8fac4710e660b4caac51cbb12e491282ac7910b1a183c42392a8922341548ed44218e6619848fa438ba732163c21099250f622444650845b06f65c44c9e8bd9167e1984a6889a123f65914684838b0dd21c4c32191cb17290e2ec9287e70f621e442c7891108423284c9e8b3f08b65c445ec866129a2268c4d091fb240a334cb228d090cfa4b0c38e880b0ed655d46088949134a4bac1c58d0b331a33c42068b9531aa536a1c5c6c927620e2c34b53998842244467e8ca126cb116ccb644218842244438e957518220da43c899250f624e64684867d0fce4d9466984b30e22452c678858d0c1e211c4a2890f12fa52c42de83932fe54d9638e957518220da49fe844326c94ff638e880b0ee2500a9ccc71d14fe29ec3f387ed2ece59145ca844308c20b3c608836926ca334c38c939908e211cc5ec8b3f317606accbe8d0b320233c433f872f0a321634c395399b25e16348a58cf0a6cb29fc53d936508e211cc5ec8b3f0356667a9b2d92f0b16500a985d2c3125e18ea7dac5bb261618ea53ed2310e120d22210ccfd14fa119c2c799250f621f9c3c8842118220da47da8d090cfa25c44d087b13256205c8f1865d320d3ed61b4858f324a1ec43c88fb524d7110cc974fb5ac8a2442210c91108ce64943d887e730ae334c28d9707271a2cfc32e848919e22f643e7873305a6478c4d084211a1219f4388841088432444c2b8cd30a361c743d2858f324a1ec43c885ad08423ed28b0d3c71a1129f653e8cfc9f6b334c3f396a32e8e2e5468582cf0e3219fc39795de8843))) (q (ReplayFast.packedGroup 6 0x59828e2c443111e2eac687492d925a45148e2574385aa0d6c1a25681a4fa26a446e89330b26197440d86f10c85465e22e8b9c97571edc3c694f6974f194c9aa488f88c22e9c447879317552e9e44787930f1e110cbad927d13524a1416795f50e5e11845d34d6799ca339ccaa8cde974f304c60a86d729ba304432b8c0c911f110c236836b0f6e64b44a488b9325e162c5d387a3111e0fdca8a8398911f223c2308bab88c62dfa447c443059e5d6cafa927d0e5e26a4942888f175630443298c0e97574a145d3844306d61edc8fa87ed1756195c32d865317532f5c6808b3d14ee29cc5d48cee97572e9c22187b708da0dacc9791f50fda33f453d8bd91a1629fc2c991c519e22cfc5d4d61509d60354b91856c911f110c3db846d06d65664c974281912e223c14093b104b92e9e221846d06d61edcc9688c32d020fdc1e8827b12925dcc3ee91970c2622e41cb82530d8e1d6c38e99771ace118c5d48ba72762520c5d54d67859e0964afa8d510e5e520c6b3568188c21d6c60555158fba0494916519788861edc236836b325e64b44a488c311721d6c1fb977307321f741e981050a0617748cb475b8eb6110c3c895150f6e0dac236992f0b1e3414accc58b22911d6e2308791088611b43db836b325e1d6c2c7858d181e452c606557189d61822a66cc0f1826163ca6655158f6e53de1b5846d2e861fe4ce199c6a9d30b541a3430785f20c1c385546daf6610aa9c5c67f2ae24c72271c6d90f96138c35f526b8cfa12ccc32524188f265fa708c0b10a52155a452c17f02c50e2e1c5842118b51d863c8975688431d844528e110842342422d917e8843490467e84210ec249ac2438b3f114a38449c58cf10c1e197c9dc991119a54e2e9358e1123ed49ae452876108b6490467e858f1a221f9c4528e110ec21edc210879122fe56646848b3f0cfa120c5ec996d1346535c60881a92a29490645293650ec143061fb94e8914b490468888a50886343c3c8926b19fa43043fd526b8ec21084452843124823444708980ca48322942218d0f0ec21edc2108791248233f49f687fb0cc2263c59f911f090665b45ec52418ec2108445284310f6e119c920996d12822f642418b3f225e198c6785241914a110c68787e50ec20e2c4d196811822103cc31520db376197c9c5891ca2c30b641b150c188421d842438b3f1c22265448f9160914b229468890c124814586cdd91f719e1229668787610f6e1084233838b0f222294669871526e648344ca898f1a16247c88f996d23c62f6437682df090653dc59f8cfd2fb2526467848a59c221d8453f8a7b0f6e1084452942d19f9229623393ed0cba33c4991857f26ae586cc8d871f069e1d2405f8d0b17b21b1c4524e118ec249ac22d876124d6114c3c88d0f22c2334c9b98995118610843b08829090e2cfc3f2926b0862110c3db84670716304420783f706ce62241e98e8d03fe38428b0c761084220a42428bd9090e2cfc687926b086210bc3f9946d22c233f2a36d1990a4e1e0c326526ba4d6209c93590c119fa34443db84210ec2566459f848317b265b44d189a50e66163c3f4846707161e44a3681a919a656849c6851b0cba33c4cb08d0b0cfe64ac1b2843f275e0b24baa8b94ab33163c3f487b70842119c3c88661102e4e344d18cd328db615c4388c110f42535c33e8d08a4d7430441492418ec210842428bd9090e2cfc67e8d0f0b1e1fa453f8a7b07161e442d6916119a61c549b99851132a263c684891f0e3666ec67898f91822103c1fb8e872ba145862c787e90ec21edc3c8916128ca342434292412926481c5ca52418fd2265411b947d0cbe342cb0d8cf0a2c31c7c3b08a7f14f61084233879106ce30449458b950596524c4cb8995114e247ccdd85230afe4d5c6789401017e342c13e8731066943063b08a7f14f650b274bc71b0f525fda3b0d0c108863a5c3b08ca106d61084233879108c611845ca8c1107ee572446c88b9072e09648b051f990565662860ce9722a61d8274bc761104e43023b0c7611d2e110c21091f91a1e4304650846723ee62446784baf8ef2207a3b0d1f91a1e430465087eb14fe29ec3db842108ce1e442478bd905a6490467e858f175e111c2248c11172a49ac684962b290e334c38a851b0e421b5c3b08d0aa4d7343c2c78ca106d61fac3db879128c949060d5980c9d2f32843db842108ce1e4459f8e9719fa163cc254e9788420e2c2488b3f23f2343c86087ef19421edc3c885ad23ee18a4678858d1d2e2e5416a926b1a121a1438d92409d2f0dac3f5844928da3a5c46c526b86d61fac33e92c3108e23644a2946d32f62e528fccd0f19420dac21084671d462e5486087eb071647e4221845d1822103c9358b3f091e2f64a65986311b149ae1fb87eb33621bac372996524f147e6650836b0842119c7518b9521821fac53f8a7b0f6e1e442d6926b091e2f648fc8cfd0b1e5194ba68d091822521ca19962b0e821b74b8151f9891e2f642338ea3172a1c843f58a7f14f606acba68c1123f262b468494650b161922935cca106d610842338ea3172a1c8486087ef14fe29ec1c587910b5a2cfc24882d506b648a418a8cd304a61c549b999b1132e304497584a12a0a3422860cca108420e2c68884950926670486084430eb6118460850c1b38243048a9c71d10114306ce0926b19fa) (q (ReplayFast.packedGroup 6 0x1fac5d488db11b249f497592c31336162c34c93112292359a988c6530fee343a6b3cd0517ae65ec67f469986d61edc236826d250a65b44068829175249f44cd87eb23c61bb446c92c31292482c346869919c6195c6b346998b162034414846d0f6e09b4cb6920b250a4f8c8b986990ca662e46874ba9a3c61bcc90595e508560654988987119c2341467e84470cb6195c6078edd17514c4632986372b6e343a34ccd0117ae133e1ad94a684db133c3c5869904d9490638e9574899f133c13687a50d330a04cac44cf88da26848a184cf06d61edc14089a304da2d6434c894908425ecc30b87dd07ee2dfc60782cf085665640ca87710c912d6638e911c8d332e3cae48c0a899f09b422f826d0e560a04267878b1015133e34c8635099e268c4a488c3134211b43db836b0fd62d6492094cd32565f541fb97730cfa0f44bf986c719e6663c68952419292230c23687b706d61fac6058ce507ee5dcc33e93b107a21b1c9618ce704f6164ca418cde96b309b414096448d33133c4d189490f6e1a646708c0f07ee1f7430b8cfc8d3309b43958281101617763b89148899f09b43958281223912fe4a488c30f6e0f4c1e887dd0fb64ec42ee827b0d8e3404a418cee84db268441a828108da1edc1b5841904da1e345d597d9097e4b5c2678b8f338a4dcc5c98b8d2eee613c5c892411619133e3c689a312921fac09f9311172e133c5c99851171a13249b893e50ba1133e3c689a1106a268c4a4859b27c64dcc5c644bf8d3209b43c6836b0f6e11b425f8b59099e6714672870f31f2338a267cb59134220d4267940d19fd133e5ac84cf16b21e344d0883526e6503466a4b598f1a268441a89a3129211b43db836b0f521c9ca4398dd0d8e1f6c1fa8b59271e6144ce28a6b2c5633325acc28116b14e3e3d4872731ba29dc9b9962b19a12d669c787872f4e500cc1544bf8d3209b45d584470f1a268441a846d0f6e0dac5068a0f181667149b98c0f18121fc439684bf099d1a66136878d050211b43db836b0fd61a645ac985128da04fc9888cd5017607840ca94791a1152462c98cf2a8db1edc236878d0d322eac2238c130e1e63e46084b5984da1a643c689a312920a043db836b0fd62d643d5813f262233fc5418a870b3656c42eb860b0a1e1f74ae183f52f194c463c6870f26212d6613686991756111c4d28281101a10641df8c13181e19f4387859b2fee2edcbc2958509291a665d584470f1a268c4a4828108da1edc1b587a70e4e637434c83f528da283c5ac98511812451c26480bb27c6099c2ac852924352d66140836b0f6e11b45d584470d320fd45ac946d827e52425acd173181d1a663d3872731ba1e344d189490fba1f6c30586c7290e1a9c9b886a5141e099c60484c10e2a51b4607859b2c86174cbf7864c84db1a641368b58ad67127c26646998d32343aa6ad14323f6535234cd7fb04da33e432e8a952d661eac09f89a123f6268c48f82810f6e184c9bd99c328b6336c1fa992d076e345c3c38698ad670efc207826d2ff6268c3db836b0fd633e460c85930cba0fdc3c98e8d258509b613697fb06d61edc23689a119d61e44c9597d51a3a19f4caa8d1684db343ccd9813f2ff616644d09143050211b41b58a9b152a66ec0f299c707ea0ecc34c8d1704da09bc5ce82cf085606543d5813f0b32174c0ee81e10c4a189cb5946998ca60dac3db846d1346230cc4889a7106e25244d292eb05021e3c34c59c7aff666cc09f87ab0ca616643db922d338726848fd89a312921f743f087570f1e1b1c9aa8d1726e2336ace0c60b288d66ee40688290ca611b420c83bf092a43bacd9c80d10525fec32983bf081e30641fb90ceaff73414cd989a322e6252414087b706d61fac54b8a9b19f233ac3c897f30b1a49041fa83f725862d1c60c867d2f5a561468b83770ee25fea5acc80d105233e45ac8ceaac9f1c84b2759b3a2963412cd8c195225d65fec0b918cb19307ecaaf57ef826a14c28cbc7a72fde166c3d395148d3304fc1fa98c932ca465c3058699095651daa8ac8b9129254541cd59658f6e1f648cb87dcb25b1ea409f84c926de175c2e881910f0e0eda988c7ab027e19f44d289a325d62524961858b288e175c30584ab2621465e3eb86730cde03ac28091969b1f25fc4be8835223e363ac88c4c92f494f8e3d3937109921b1c9f185ceabeb2524afa53118d361f741299310899f149ca1597a50a1a133c2518646b1f3194ca505891809a012c1ea54d5a9aa190ababc67d0e225d5ac44c793072d619626685d6b0a31c54a36d4a126e656dc31b898f223e45bca3657f7aeae146432357d988922eaabd9c7b70f223aa2babc7eb0e660b4c4af48078f4a201abaac78f06d60fdc12c95c9088a66b446c55f58c2e658c3ee51c58f265dca8cbc3fb07f24952754c36b0fd6194c2c78ea8a257146c895499388da0dac3f5842b1326191c46c86ed12e535b630585ce96b30e2c30b87910f6e0dac3f585db0cae163431499b32509223e28785d68eb712ac2eb42818886223c5d5875b0502465c60c4549ab1615223adc443238a2eac447875b059e5d6cafa927d0e5e26a494286570cb6194c5ac8d048503110c236836b0f6e64b44a488c3117247d43ad83f70f265dcc1cc839707a60f44152828110ce55ba140c24105012d6629692811ada355c5ac966189d6) (ReplayFast.packedGroup 6 0x33b460d85992581624613697d518363464c238b9eb0a3118c914584b84da347a960d14727c6094c960897eb08f1c4c36494db2b7a4ec2c07cd2508865d7c676544f917225241cb944f0fbd5fee1b5990726055f663bc8646a3ab0b4c8ea93028d33110c223844918361a645cf57d587ee306abd3c26d19b95d3e395974eaee71f1435f575584da3464baa8b9e8def24bc49a92c324fa1bdc21456c38afe1592accc717301d500e2338964989b1e94cb946ab9a4a615c66e44bfab8a1aaa210c4210b1a163c25f959919dd264e125829a91d30cecc8f4421a38612fc2d686291d8a10843c888e9238631343db87eb06d6519425f92c312e224bc4ca891d26e6524c3fb97730e1a1ba4a4789692f4e5b0c4c987711812500c60757a799fe3354c278b40aee733cc5368a6f181a333cb158b9093271c6cbd348e9a38612fc2d688e90c523b12474c38b097e23a467c8a99152a470c3c887b706d61fac9618971127e24744bf8993291e34145a3984f0356336c93586491a2e1dc438d94cc91d323a4b30d9732ac71dacb2551c38c2e0e2a403c461100d23a613684bf11d2163467d48e991d212fc3c8826d0f6e0dac3f58cfb19ba183c8e195632cc23492ab1c71b04da12fc67d860f0f2231349b997731835523e32c948e93271edcab1865132c923a6bec826d097e5f541b589930e3e14d43c887b70fd63494a328c4d1a32306c47487a9330a5fbe3b08994afb309b425f8cfaafab183c67d49938f221edc1df985719f6103c60d860f13255ece8fd8968af4f1ea4a66c6170f2225c4a66578d809e012c2f75773932a1ea43b0c91312921d82b30c26d097e33ec2c687b706d61fac1df87a10e465b0caba840f18360fdc74351b1a3625032b10c72331b957d636b86a8ab871b249c89571ab7a4b7a8d8c6c9236150c603e9430aa9b03542b6549b8dfe202a25fd14b097d4e3e49e866e901349d49814681906224ba25fc791293620242108617189a1a043e385ad0f6e0dac3f583bf14ee29cc607957117ae11a47518b9308ba4e3c67f9465281a1c3c4a189952bea34044618949097e334496f83f50d8e1b0413d95c507aa259c1d9814305ae0b6c09c8133312d4e3e3c8938f290e55344ca557190121a043c8949b0842185c6268c0f14e629dc3f785ad0f6e0dacc728b3d08d63a8c5c982d508ba640c2508cd119fe1c549b995f51329526e404868129355536363894925bd526eb0c8d04a783023cc6451b1a76a4b7a4a1d40d12865e1a8b1d3c125bd24e605d831292171fbc3e387890c1246c40c2958102bd20c639187a10c2e1e44489894928d91a063db87910b1e1084ab1861706d61faca4d8c4d28ca1a0458d8b410f521c6c6cd867f0d0765545a146818f221edc2c787eb06d6519430b8c4d0f8e176cc72882508ce3a8c485867f0dca1a0434187f7132a263c48988c3129224ac8b789370b6e624496f87dd22c613f41fc819f033a1b5449c883092171edc3c8858f2ac6185c1b587eb2faa4b0c42388c112fe2364497890f25be1f748b185b70b761b1c1fd83f9033a13f4402812b07aa219448586d504fa2edc5ed948716f9526e2c787910f6e558ca4d9619168d526e3e391f731ca209c4128be10842119ca4d867d0cfe345ccaa8d1ca937185c3db87910b1e558c2ed836b0fd65f5442388c112fe243c96f87dd0b761b1c1fd83f7100a53741ea827d1a39366e30b858f0f225f54a664d9987ee2eda626c7b707ee111caa687dc901309b44048d070f221edc1b587eb0b1e108430b8c4d28ca366433f86e50dea1fdc4ca898f1226252449585bb0b6e4b7c3ee97e309fa0fec1fc83f7033a1b54b10812a9b331e443db858f0fd60daca32861704da5f54961897f132a1f749b9949307ee23a2626c26d189a19f433f8d9932aa366a626c7b70f22163c30b826d06d61facbea884712fe526c96f8d9b0d92366438d8c4c91d32a7c5518d1919ba306cb158b9e90d323a4434812aaac711acc25549b8f6e25f4c6a92dea6070dac9814c4d8b1e1e4413687b706d61facbea884712fe243c3ec87dd0b6e1b1c1fb84ab29363132404c42104da341c30b879104da0dac2c78808a99b211c4bf890f28db62d496f51c39a3249ac66e48098e3a1edc1df95751012306a4c9c3f7308d20261fb87dd12fa103c7454805820a558a267c2d308450a063e5957084db133c38e826d250a201421089930f6e65b4236920b050251b440448059326133c23687b704da65b4905928505022eac3d1871d100a51b467e8d0b0cba198467891c3167d51b632d86530cae2cf46808bd719de0354ca94bab99c6194c670499384da11b43db91e30de62eac3c88992975709b4942846d241645cc6738ce30cb6195c59c966119bd133e23687b704da478c371996d05020dac267879128da53345d597d9088e67145c98bd7181e0b54c81872106b6334418a95bf26e6094cc618cfea99b51b413693e5250951b6267879104da11b43db91e30de6264a988d6612931133e267931104da4a149f297d9172a194c5c953e59a1e194c682531184da11b43db91e30de64c443c68992a62345cc6754d67a5ba1fda4c9d8710a5a06544c94ba986b6188a34cc35b22e9133e3db826d32da11b4905880d10521a643c6878f1a3a2f842678d168d332034414846d0f6e09b48f186ed0dc665b4942828106d6))))) (q (q (q (ReplayFast.packedGroup 6 0x5c942b788290e914b0636387a90f56346467686c92581491e22986c71292244c8d58ced248e1ea468c86c932c64b0668f97f324db537467d5247a35633b41ba8453076a0edc1298125296260f468c8cfb0e361a9489684ab30d6341a916c78d234233749b989951292032465587b7238a1f6c60d83f5235633b496f8d10a357114c09f87ab286d46863fa8829019232ac3c685232356468436391dd8afe491a8d5d493281a2e7c8ee8d18a3431e345518a9f019232ac3db8997132a4bac4ab8949238a1f643ed8c1b0c160fd422991ab173e4684380872527523464bd782530766072c87082f11e2546860648cab238a306c22985230fe62a8c54f91a105be49b4b8f870aa343471460d80c919561fcc5518a9f077e2f8c98e8d1f23420b8ccb08cfb248a33b4a049446a3571cb49455197af5e4b74a0649898a362a72373d147099257021acc4ab024a175a064c26d01920d643c68be30dce26245cf8717089220243fc46e788d210841368ced0f1a0dac3db985118364c0cbba88d90e1e1b9c38a89491a32162c9f18cdc931303241368be308d22a8c54f842119da0d643c687f5077e106424987b70f5604fc22e86991a32465c1fa83b3076e094c3c389892f5e4bac4c2922d0fb126266768a9f15461a6468c86c91312347a8cbc35904da10846768a9f15461a6468c870f0cfa04fc3d580c917c611a43c687f5077e1064249836b0fd61edc93d8d1f13121f6c4c2897f25d625c434a858b0eb526266768a9f15461a6468c845d027e1eac1c38aa10d8e1b4c368898906be465cc00943d02d2060c0c88d11105243a43098f9720763f7c402822f0c6d465e1d983b72b8a1dec36049898e421b96414874a8d33117409f9433131252bc26095608c6f04144214359819209b41b584210f6e33b46928be30f46603c23498b932b25f5460d844312f65d54bfd88d91a3e22e436b91e104a66222064c26d08320efc06487f50c6e103cbea985106b2119485c435984da18dc60d80c930a25f542108ced0f1a0dac3f587b70e420d6467d86990f4e1b94c4885931a0e644466e9127132a25248cb86c723891b9633f86e51a3e1fe436b8995312e1a9a34cc26d06b233ec31b8c1b019261442108ced0fd6346434c8593153b45cc683435986b61c8413680c915462a7c2108ced0fea0efc2cc8a9d1a321e9c414874f0e96529c36f86dd06b2021409d86270ba52a76136863718360324c2897d5262e26544a491c527621b1ca6e8d1e8d331e3433e98cf262d18de136842119da03243c6836b0fd61edc3d5863719f61a6454e8b9f0e2e0b3c3fc8997132a263c481889f22de25440ca91ab0b1662d28d5c847298a19f437a8d1f1a321b5c38d86a522aa4dc4255856f0a76337254ecaa3153e1e34390835b08ba22ec54e94050b265eb46834699827e1eac5518a9f0fd6110c2248699173e1c8416a835b32060c64a0280af24362a742c98d070fe256c42eb850f23564b0254ed4651a3118de210826d19da2a8454e80c90f1a1fd41b587eb0b323444414944f2b7e2e7c38b82cf0ff25e2c4ca898f13322d244a4916f106e65f44a88d072f6e3464c64863733826592c64c78d0ff22654a6299551a3d5ede064826d084233b4688878d0fea20a4a2795bf173e1c5c167978b169265f468387f9131e45bc4a88999106e26544a48599027e1eac5508a9d06d61fac3db94650c6e48b4cb255bf85aa1174c8188bb19ba3464cdf9126a89f110c2248699173e346416a870f1ace5eda45dc2d506b61174adf40c9863e09b41b584210f6e0efc6768d250f46603c38e98b91a2265645cf88032faa306c22182cf0f2622ec0648d1919f6184c3ee944f12fe236445b95c924f20e5c2338b4904a6478436f86d70e8603549d258c38a36257ac5cc46116b162d62c986491a0d62c68f096370d8162463c9876912e222fc4bf9890b12f22e4cb85891872e5fc43ed5851888e306ac25d3b5262d24b6239892caf571c4ccc852358fe648d2bd3c7ed32cd52c63cd94b0a3331fc48cc548b8ca6522aa82c79b2a0958ce3cb9372ab231c7cc7b54bb8fda52eaa8ac70531614a763cd929ca9b70df4bd5549b8e26536a88dc45b036a10fc3b9949b2235520e1fa9590a3e71fcc8f954158f265052931c77324c54b06b629780819309b496080c91a492626393845d027e50cc137831b295e1304057972a819303248e697a681935e9c2cc87a3063e09b43db836b077e1c74cac957508865f54b1982cf30a226243ed897f1546306c68c9143116e572493c83970732119c5a48253024a65dc35685d30e861b5c36f86270192496a4c4c719059e09b438e95752faa1e8ccac8443301e16643db836b0d8e612c5508a9d18363464cbb82532c6e54541cb9483113a22fc68f82f305ee262436686cf01ca4e5430d87dcb0a30b3c13697d5063e1edc1b5984b11772a8454e88bb1835612e1368d10ac6709b4c078b9ea5ff1c4ca6d825925fd4b06960826d2c663372c07c4630e56447245dc71304b20e5c45d88bf25d6227c4c494db26760bdc3ee86d30da2039430d9394ac6709b469297a7301e1fb4c2b826d30a25e9c3d187cb0d0e16643c483bf081e5f54b198b9eb01f1b5c9b856339836346412c906b049258cabd3c42104da33b2960d7a7084209b4c078d25084209b43db836b30ae5f54c28984b3122) (q (ReplayFast.packedGroup 6 0x2d2c4bf88352c66238c67f864f19452d2e1c580b30cae1ec4c83954b0c2e004c3d4878b0ee61f745a583f516be33fc327ca871506193a5afcc5123b632da5a5cb5f16531e2c3b89992875711f4b8883ab120d02ce059838a90d31e2c3b593a3331a1ba44ca87f6816702cc3d485dd19fd12dea6e8741280102ce43486170026658cc8387a90f561dc4bb080b324ee4eb432a84b72ec6221c65b842118f9221ea6e95f72a760a0225bc7710ed62ca2059d96310d2641c3d487a50f5612dcb1995a9110e6444c198cd501664a7a471cb5f2c362d2a25bc01332c65d844348617320e1ea41c3878b0ee21dac25b86550ca2238c594cb2916be13ac14083e50d89238ecb188690f52221ebb19910896f263c49584b690d3658cc70990710d2263cad494c7088658cc00999630e1a1dacc4787a90f4a5874bd08cd525164a7a434c01332c61ea43b8876b10d252ccb0e88870caa1944afe8b5e90d324ac30b99070f521e943b7996b11c6185cc8387a9070e1e2c67f84b78b1e4e0c89f94b5240a18ec49e89950a3e19bc48985b70b7613e4083817310d212da542d809238e58ca483c7730ed6616a009cc9300261ccc3d887a9120e263c88f921323c6317423d847116825c5c65149078f52641c3d2878b2c6633543fb840d253d004e009996291e34b248ce48e7807200f42e046cf89ca1822009c38b1926641c3d487a500260b4c68986cf2c6656a466a929f0f521064c88831f0f565d8c05946cf8f661ea420c991115022a142108617070e1e2c3b58995131e2664489894922de20dc96f87dd0d9e1b3443a88252ec6119c5a086550cb233fc679912f032a10ac3b3836f22ed21d6339866f02f203ac41f40138026185cc8387a90f4a1dbc3b58ca311c648645a0865510e9238e93b867319fe24f441a96332b5233548f3929e8027004c3d48ca3110f1ea443ad96b19fd004e3d4876b0026195465192191681004e30b9907070e1e2ca179383127a4d840758875045a221ca17858f298e524c89f844d125e238c489886311e216ec2db812b09f2004a443c58f132a263c489892b0b6e448c27c85770a3e241a43ac58f110e265448985bb02e621d2443c58f298e524c89f892f122616ec0b98231089a239c443596b8ee61dc4229996a90eb163c4ca898f122624ac2dd94b52246041c095809110ea217acb3d7430e420d6c143874b0e9e145437059538e3e48d2c88d9111945324e649838aa3371dbc8cd4b33968211cc6514b2996661084594592b8f522f6a649c7a917b664acca98c9332c71ea468c4c9399261e2cc8387b30f521dbcaa5996732c6499acb3c65b0cae2a1c5418b410c0e33cacb2d1d9298d324e3c599070f661ea43b78c932a961cbcca3881332c7268441a96332926466e5cb8cff23363352649c6ab1925651e32d8657320e552c3d487731682658c2108ca3328e33facb1cc8332fa31f2ca9c7a91a2564b62108ca4b2571ea45ed98330f522f6c62e842131f6328ac88c42118b9643ec0e9282a2d303c406b496d8cba45a44b659078f521e9468b570b88925c2ac73d63d0acd637690295db2a094ffe3cb86170f624ffa2acc7a30e525d7c2eb81d70ab135b66b6866eb1ab4e5415682af0fb54d9e38a875d0ea64d9c9aa54e5a3ca539440b89330eba2e9a956c721255960960519824b19f184c88558cb85624b42b6fc5152dbd6326296954cb16f19bc26a98e6b16b194488358af8ef24522c4bc65d26d16246363949ab1131e9c35358858e36148c26494b0abd70b74ce4554b8ca64fb253ec3670f3e25c24b7c24b07dd181e0ae87cf01aa12248b3822714fa181c14582871152552caf586030142137c3c3834912de0fb2454c18f010a1424289856a8c0f122445486072eba1394170985e94fb035407f80fd14f961ae26f856aafab163c2dd57b78c7e119ca0855898e9a1d4438e8828912b21bc44a9588af17143c022805101e64a82baac1ff1f995af60d497c68dcb1c7c37255c1a53a12ccaeb55bf8b1e16daab0c523296315fc2a8541781d64a929ddc66721694b063f4937b0b264eea355c9891a4a0324655845b0d562d6467646ab819232ac54f8aa31312349488d8d070b1e116ca0b81a92c8a34643c783bf29621aac66e97d5258221c44be87712fe64ec467d98b71a3d52c60648cab153e2a8c4c48d252236341c2c7845b282e0654b228d190f1e19f43f49809125e535ca27c71d2aea306aa0bc0c919562624692845b2b42513ca0b843ea89f262469280c91956116cb228d19077e1c0416c9575173e09dc20797d518360964835511bb21e446a21ec2df035210f2960c7b7077e103cbea98cb1835491e09f87ab077548b60da9870a34345042258259335a2652896d4e7315e4eba745c65f26d126263c691a119ba4dcc4ca89491172265c481898f0fca032465587b7077e48b43638989081e5f5460d87dd06ce3a2c67d94dd1a3e4ec436794c51a321c6c89698771a0d44b638a8aa10a36163c2cb8ced0f4e1a9435384ab04a65c942a0839b01ce5af2745c60f19da45cc68385931d1526263c69373131e24ac4ca8949132e4bac38a8aa3153e114c92383f50fba182c8968cfb0c1e33b48b989891a0e511c2c99885280d44b63c69373132a252438a899725d6491c1fa92c108a61b1c48187f529ba44b468f8d072762346438d86a50956) (ReplayFast.packedGroup 6 0x4b2458a873308e2478cbfb89a4962b2c54331914b17cd4b2664987ab32d6326a94fc64f19271eac67092c9253e0eac31687b100261eac3c587710ed619749d1815d0c060a04649860b19ce13549f7c6c9278625da9d1c7ab19bd4b263d5862d2592198459c52c98f56338294fc7ab18aa4a7c2df80132bbe484a94fccb10f562f4a93bc7332ab132c618f862d0f564a7c65883bf19c2198432e9277167132c61d587ab196209b462a4cb1a53e18b43d58ce119361984c108b3898e732c41368c72a53f18b43d5864f1672198c8a58cdea5171eac67152858e3e148c06a857f2a92159a93bcbd318aa299c535860719bd480e17b80e505e5479e36982a92f5d46768ce867501d2038c17a519d81da039c17a4f4f98b23d3c677519ba62232927a7c78b0ee61dc47a751778f161dccc9b516d92564fba89ad24b07dd3d3e8ed83f50fba262e305898a9917577c9334c7998b2526462b4bf589ca15925d9d1491a092d7e8a48cd09697452459e4b35a2923382488d1e529b1238e3b7876d2e4d234e8ee98ff2646103407c92148c5b1e94406862c915743ac0fa8f5c8b7f1eac3d28cea8757234c47180131e9e16fc98b898f12561c3c3d5878b12222d2c1d5977d1156244465348abb1820b7c22993a92e22065463c94b5190d0eae4718f4f002616fc98b898f223e2d2c93388ab11a60c7c59a83ab2a1e2cb42338940969722ac7a78b5f1a1924464558d0d1e9e244432d8b44922322ac47180131e9e16fc98b898f22de447c6448473168922ae46988e3002634347a785bf262e263c8b7911f0f16608465388ab2916194c93392851912119c67b87ab0ee2221c4888c9491a7238c0098f4f0b7e1c3c3c588d31916238c0098d0d1e9e4c5c4c7911f17be2d2c5afc65b226a2cd2469c8e3002634347a785bf262e263c88f870f0f561e2c3b888d324ce322c5af8bb329162fd44438bea99174c6c5ef4bb38e662064233919b0352329a469c8e3002634347a785bf262e263c88f870f0f161dc432988d326362d7e8a48c8b197d234e8a48bee8b7f238c6868f4f00261c3c3d5877116be234cad4898f223e16fc5ef8ca70e6611c440c920b0cb6195c68d8bb3168944fe32d94c88b7f2d7c65388e300261c3c46995a9132e4bac22185bf0f4a1124414997b17352d7e3d58ce90886238c009870f1e9e56a44c7911f16be5c5c21e8bdf242631825afc8e300261c3c7a795a9131e447c89a8b5f2e222d14a6c8c60a26b3d3c686865b0ca665ac5b650a98e1e56a2849c60d2a453d3e2df8d229b231124a7b4d7988e220626b1d0a91e9e0c8c8494d41859e11cc2134cc5850213aca00951f02b6483a645c4532e2e10f4643921317dd322640c88170de632225f8c7090ac60d322dfc5bf11552fa629681b50c9916fe3d58ce90b1e1eac47187e500261e2c3b8876b281a26542df92192ec63184653836b28ca51f43e18d1b1767221c67b4aeba81a265448989971206163c259942f2e4a199c2db45bf968a1eac47180130f5216fc57598a919d2066c3c5876f0eda52d4bf186550a3260cc64597812b322eca575c19b03ca3aa4a06898f12562baca5a8a850caa334a575d16f1256358c5f48655226916fe3d58ce91af2079447187a90f561dbc3b698752dc216fc6628655285e32b4b938ea906864d5a2dfc1e511c61ea43d58485090216fc754942f19b116fe2c78d7903ca1eac47180130e1e1ea43c587710ed619545758bf119163aa4afe940d1a8236444cb899509662a1439887c104fa4bac48188a712ae244c34a97250b7e16dc10186bb06661b2c0bb92029af3238c3c58d7911a645b48bb913f08ce524c4c7892b296a06548cdd4a9194d45b62c78d7911c645b4009517791a635e45cd8ca700261dbc3b682d91a1a33dcb93860d277233628b6c19b315218f289fcd7911c645b46bc87ab227e33a26bcc6550cbe35e289fcca731f6238c0f287a90f561e2ca49898f125648147548cd8a247139425498e92bf142fe3e190be9d5315fc29193570aca60c4b1e959098fb163463e4cb78b1e12cc2df4c938ee21dac3044c7d8c1a16da628c4b32bae54125bcc7710ed65f6c2ff49118f5624421d5cb3516f20eac58b4b5f97be2d2ea648b44958f537468d495d8f7a3aa2478c7bb3275238e3d28d2091a71eac67448ab8bba340a386d29d25ba1fe236ac4e72c5d193e3b8958480271ea40098d1486631ef4a7b40b3925645bc89a40138f56004c3d48ce480cb26544a4899712ae1ecc3c587730ed61adcc2187da80270cc43d48bdb320e02cc1c580130f16524cb1987a90f62552c8cd401381661ec4c83838b2a961ea467f8013066264aa009c78b01661ec4c83838b0c2e26544a487dd25be0ac4363891311ce266441b80130f521abc3d5876b2af6651c9ff866f331a05e407585010daa25740329311158d0cc6c8380b307161ccc3d8864f23c6268441a95a90e1a1baca63878b2926269c41b89a5114e185c6c787dd25be0ac43638013070e1dac4558421261a1b042b7827b0cf20cc40bc80e911e122ae15886c7070e1dac98686c10ade09ec33c833101d20d5c45588e10899193e05987330716185cc8387b100261abc1c3878b08ce11ec23884770c9e4ffc40993f3134619bc4a492df0fba0ac428081790daa10044ae88d28c9f02cc3d899070716552c00987a90cae))) (q (ReplayFast.packedGroup 6 0xeac1c590a9132a252413f8a310f560e1c3c58771178219545948bc5110e2c3a594c5bf07561edc2108bcb194921a600985bf07560e2c8548995129209fc12183870f16639465d8aeb178219544348b2b0f6e10845948ca49657586c5954cbb8b7e0eac649cc590842327a5f6c24331f6004c2df83ab071642a44ca827f04860e1c3c5990916222fb45e08bd697db1dc43b586552bfa2fb2638c7a517c2090c51885bf07561e94c7d8b4d995210846314a31875616fc518838a896312c436886949463004c1d585bf169a09fc1218a310ee21dac40f85dd19de29dc5398d011a7653725b1d1f719dd2d3651887a519263412518c2430ed620941218a31306619542df858f0756185c00987a90f4a1eac3c5848d169a2d8c7548b4f26ee4f943648b7a969b16fc1d580130f521eac3c5827f15d62cd6754886990d22d32518c5bf04860eac00987a90f4a1eac1c3878b14622cd4a068bc113292cd6245848d0c2e4ee47548cda946328c42df83ab00260e1c3c58b351783185c2c789130b6e12c42dd93b9281a58449c1898f02e624f44959361296a03ac083812b10ca23ec2bb4b3584861e94b708cf8946316fc12180130f4a24bc4ca94b52152065435c96e116c6066ca548cba8d735d8c12145bf84861ae4bb183ab0d721eac3b885bf0f661ed46a445bf8b7e004c1d5928b166a50344cc8837131e24ac4ca8949123e1c3c3f287ab0f162f0432886130b264decb038d310cde19cc3ee978d25321b443698a31282d2f062df8013075650344ca8949132e255c35c82430f561e2c3b891230d921f643058bc12f0e337cc728bd2978331c4c728bc131b613542f751238d721eac3b88d4999be221c67346b98f56338c3d586b9167134ee3a08cc48d7316fc0098b35281a263c8b7892b0d72090c3d58c9b0caa066c937863d0df21d9c2c9899f30ea337a698c9951292247c3db86130b26493c3ee83c5046d24e622e8938966b1eac3b88b3496a3066ca5c87670c79190e2c9819b0c8524de93a931691c7195486448938a5a448a41fc43724a51ae6cb586b88dcb47dc66f46b98f5633843d287ab19d61dac12198fb31c20eac00987ab070e1e2c3b88a6514d22f4c59c8ce30d72337cb0e95fd18aa250c67346b9a81a266441b89951292247c32a870f0f6a581c30986d10da6516c43a87dc8c5b1ed494b42438f5618b41218cec8d6b11245cf45ef8e621ad21e1c721297d0dc6116822f107d09fe3d991b08487177437287e511c624dc2f7862d0756004c1c3878b0ee21daca068997132a263c9758957129224ac94e97af248a2d444348d3b1a6235242c787b3276253143ec91e70486182c2ff84d50d6a1ae43788731078609fc32088930336065c1b84f4fa53a4bac4c2861725be1d749bb4d6f848e0b9a471c57f11c61c2438f85ef00261e2c372870f281a265c97597fd0d2931be3d995fe96070fb457fd859092d24de1d591c30dca004c38795a90bde265c975878b132a244c4a487e32f5e1a5425587d90eba1edc2dd825307ea04941d98443126e2b4638f9560954b33744c5cf4f253924de009870f0bde18b41d5878b0ee21c344348c6f1a9255dc3d98995129249143ec898b1a6117be55285ef0f161eac00983ab0c5a1b9457f8869070e33b436986d10d8e163cb1992c9132a244c49b926d29ba2b4257fc6d30d921b441c38d4916062bfc6b7926d8966163c3879633150a265c4ca92eb1206244cc59972529f632dc2db810f01ce05dc9a84aa58bba18b46834a4f8e3e1dbc3b6857f2e4e56443a6824b012e0bf417345ef8dca1b1c31687ab149e33b42f7926c949f004c1d586c90c5a347a4c4c7b527912326079833d323d1b9631687a51a4917be31683ab13121f942c687b50c1e004c3d283870f161dbc3b6876b281a51944cb899525d6244c48f8949307a4914bf9817502121b1c94f88c90dca1afc43584d50bde051c0f2971c90d318b466e80098f563334434976300122cda434c86929ee0eaa004c3ab00120e2c9d140098f56333400486550cb2548c66840098f16508c1d58617002642a44ca891311ce266441b898f125621a41c3876b331a19cc337822f045a548c00486d10da64a9455294d3149d002630b90a9132a244c4738999106e25244cb92eb0e1e4b7c34a97af0fc61d743db84b1055216ec43a80092b3d548e8a58ccea9ef314c2108c98a8471e9466d48698f4a336c3168cdd2ec2121c242848110d24fbe3b8876b2bf921a624393ef27460eac59b8ccf0cbe21a29f7d96b19a14e8e3d58ccc9927452c67c462d8ee245243164b1588e211dc627462d8756324c3168b150cb60e2a649cc9327462cf2964c60f27b9324e9d192c90756004c3c587710ed6324c4c5815d0c1213549f7877102ba0a046804c93a7460eac649826d18b14f76259963327ba508aa4cc62933314b2696483ab162a18b432b838aa5930eac58a862d259233ba9ffc7a519f14fbe3d893eea7cb1e2c3b894dd2bee1b1c305937699272c5431683ab2592324a5e5cb291795324e64f982119262f5c9d1c3ab162a18b4964c65307154a7e8f384009e9f4b74b194cb18f4a3412649cb150c5a0eac00987a50716194c32b8c9321524f92649c7330f6226544c78949223e484c8f184671e9d2f9e88f9212962b18b41d587b1002619f43d58771196216fc3878c93253e) (q (ReplayFast.packedGroup 6 0x1e14343868b052a0fac8cd8496ab4f1ddc3c2833f067a0faaac2c6850d160c0caacc2bb04e5555e38187850dfa5c82aa4c3690f3a0b3c12c933b26260e5aa9dce510d263abaa99c7030f061a1437e86890ede143428785570ba61342006c00d2edd4f0e08c969c8d6f1ecc3c786c927861adaa93c4eb2e8141ce1c8839320e553de1b383d09acb35946864c4b8d0a53da624c5151a69311e6258c470d923122a92c7010e9535961c58d64aa470e2c67153a3a46e4e8aa7bc5990f4e549aa69c5130c654a8e28992a2979f2f3c4ca54bf87163432a44d053220a19ac88853398b321e8ca93523780e64ce423f9237056e5c5c20b545b8a225c0aa11c7b10ca61e448e1916d2c1d505e8e187dca74711fc3e7837b264e06a4be393a2a823667c3fc53ff8caa18fa8abd85f22ad4fd62c99532a6a701ac03786310c661f1c2cc9352a71f4e3c9f7d1fb106a4d543ab9372a4bf015c028852324bd49c63d99270a7cb1f14c475217a462485a9ead23122c655329e4cc6308d22f829d1c15d08fe5f2463282e52fd24d24140539f8f66570a9a9c05300ae18229a8c7cf06fa1e2298cc4ed0a0e58ea988d95b3215299e5338a6b01094a7e0889488a533015cb7b52978a461534596c49f0acd2c5e596847908ee2c5a596cbc708f62cb2945c72b101549ae3cd926aa4db16849cf50d3a1a63e442da90daa3a326848a189a31172269444f92eb0e260b3c1b484450f3a0964a4d91d105e60e5c901839d0d3613f41579318a4a7164cc224333b0ba4612197c3330de60cba8f3d5a70d75478e22482cf08e21ccc4ce51b18f765a0273dc4831cf511660d4872b08b20b64a92880aa3370fac10c83eea3071b5ccbb51638a0e13b2891c7590ff114ce00487f10e0614ccc5050a98fe2629c3264d958b1a1eecc974d8b8f72206a2a4c54903b5360e3e097fa9a93163c9fa43858d0e1f2c27582810f121b140ae95810709351e29780d10ad934ee33e870f23fa4c5a2a1d183085114f62a186e90a7934d634386850dc134c6230995897cf2f9c4c74cbbac664b74a824cb1a5d6526a4cec99d19621d64aab4cb1a3c61d4c4ce4c93934e23741b587bd2bc931e638887950ff125460ca895098e30afc1394c6587020b8c2204bed876a2f3615b953c978300241dd83b7057a50f25bdc4c10bad2dae31f863d0de21d7440d4b358f765832595c5930cba1eec9fb4b29b01a10c44114a4f812a00ca518d4110c7d237e3f8986090d305747f647ab8ece1d7423888df25291ea68e18d950c1a360a3d2c009008601041dc476d8b02599a35cc1a9275116fe3558c648aab002403a8043008201ccbe944d9965e12fe2108b22896364b462f40138f8a004cbb943ab8dae1afc009c4bf0d8100261c3878b00260eac43485bf0f6a163430780090fd21554387940d28ca265c4ca92eb1226247c4a484b10b6e16ec3ee87d9095a04240ba86c90d721364328838a89b317ac92784d9078a21cc0a346b98b1a197c2f5963909b1155600483ab0b7e21a4307858d0f6a1ae43d2878b071619445a385550fb225fc4be898723f6246c9a945558b7e00241d5838b002621a432893d528461ae42bf871f0ede1db4363971d0e99090e26a8bba801317741d585bf10d2163435c801319622cf40048c591656523c1c5400994621abc00983ab0b7e21a43078cb127ba002438782430f6a1eac3d48555165225fa2aac5230f161dbc3b587d90d8e5dcc360957b0e3e15fcb1e8289149e15543a6920732192cae387891d165320d4ad44a31875616fc43486b900261e943c5838707162ca46c58b6b0cb228c2594c3ab0b7e0e2c00987a504fe341235cc5dd075616fc434824300260e1c3c5876b16521ae490c838b146219446494b29875616fc12187a50ed64864bb18b4c946316343da860f0fca1c3c8549465132e26544cc92eb1226247c4a488370962239cbc685ed248a5fcc36983c510e921a62df82430756004c3d587710ed62cac1c58b7b04fe2ca421088692432221c652486996562cd4434831f14624fbc00983ab0b7e2dec1c58b29084209fccb58ca4966b2cd41d580130b7e0e2c5bd827f165621a418f8a3127de3402004c243001234d259ac3ab002616fc1c58b7b215226543c5827f10d20c7c3d487ab070e2bac5e0865516692ca65f68bcd00260eac2df838b16f609fc5188b2897db2f3400983ab0b7e0e2c5bd90a9132a28c41c3878b178219545914bcd96561eac3b8888700260eac2df8a3116f60e2c13f8c5e9787148cb614b7b94622dec3d28c6296f7090c3b58b7b24322f0a5bdc013075616fc434838b179a28c43d28b7b16992f363db86c922c65e1a5bdc3ab0b7e470c1c58b2b10d20c7c51880130f521e943d593ef16f63aa4cb58d4731a2362a5e5d1a905312f0e51885bf07561e945a64b2b965665ac6778bc327fe004ca0689950b7e0eac1c3878b07162cec32a8bc09787090cc708b2b946216fc1d58b0f96563272434ca310b7e0eac4348b0f1657108462b4b0f90d2090c3b58c9d29662f52434c01318e216fc1d5838b04fe28c412187ab0ed621a458798e529662cac210919a9657004c2df83ab071609fc5188635165331e462f4b0f802616fc1d5838b04fe1eac587931117892c3e2df83ab084265ac5e4486998e228c42df83ab17da21a45878bc308422f32587c0130b7e) (ReplayFast.packedGroup 6 0x2162b2cc7850ede56141db9554acab085c94155ff8aa24652afcc1730255569e0d391ecaacf33fc12c8b929d3b3a3c72a838f1d39556e0209680aaaf2a0ca4d89daaa6b54d40f381e91b79554e1e78df8aa6f1a1c34582b5052d4cb69968e2aaa6b37c40fd8dc08227010434586890136044c0195515859e66daa58d2bd26fb21fc1184df59bea38143598dfaa65b596471352f98f821cc423497c2a4a7074c2e94f4f9e9e38ca8cdd19b0a06140475e519baa6e3b327a7ce270d6638f2758c5d32e1d3ab638186fd296139de75686931c95393e72785b51bbd04ce0998b0098f3202c4144c719c6238f2580c5bf1a452a9638287852ab5232610b918c9007526cca495c88753145c1d4470d858a31221d4c2c31a6904ce09994270d0a1a2c69186871a325b0c1d4880318e22e7c3868c1b04b23942386c1331a221a1468c8d230f1e1a1cb6194270f0a1a2c38648038d0e347c3d986851a321e3c0999427173e1c4c73b88c90c161f644c292eb2936200c34b48c98266509c342868b1d9a470c67688c91caa62e413b48c9a84e2e7c3428d1904b2200e175965518351c3623098572aa633747a78cec87530ea434386851a325b0c76b43a982661bf43b78743100504ce69286850d0e232409982c52dee1c0c3c186fd0ede1b846248e9f0a2e173c2a88aa4826734941d488c92dee1a1468c8b9f0266594caff41338d0e347c3428d19075204cc46483f50f0a1a2c3b784091a4609cc1dd93b10886612a1d4c7030f0a1bf45518a9f2e4204cc46483f52dee1e1434286870ede346468f83a91a464ec44c2897f25d620d4bd7931704a6110c1dd43a999565bdcc288e9d0752388c0e78b0087535bdc65598511d3a0ea471e81d516010ea6b7b81331bd6041c0ca8e9d1192594c3428d190f2a1c3c54f8aa305d20efc0b983a91692466c7028c792ace051c758870d10da36e495b80aca3372a7c55187030e0a1a2c3448157006602bc99643a983d6079c75383dd1c0904ce8cd88c902665bdc1d496531caa1a1468c8c1b04b22e7c55180412aad466e46481330752075c5804133adee1c143c28e9d0266466c0e5843f237b3494c288caaa3375bdc46496531caa3a7438286fd233504ceb7b8e9d11921c1437e83ad1a4a3954099919b9b720c6c1788b9e82672a8c02087050f0a1a2c344964d087e32ac2248b9f026602bc0194e9f8d0a1a1c1628e9e9d6303e418481cf08ca54047d64e9f8a221b82580c8c92dee0efc3bb87050f0a1bf4b2996732cf22c0418d83172cce0b04930835b26fa06440c18deb1d9a0fcc702849703ca559c2d685b51d612c062328d2525ae3a7252dc273074e0c62464d7d31192296c3c2876f16020ee422e81d72fd22e7a723c2b905292c0660d8a9f0d0a3464be98e9f1192296cb4d8b0118f211945cf95152e3e09645a48e251be6079c7064c798f061c143c286fd0d161a2418b81d7015e073ca9a4b01983634943f286851a321e5454f86871a3e5f4c4648a5b08865a6c38286fd0d161a2458083170176115c0578cdd1956359c01983691a0e056c63c8cfb1613494c4ca4b01983634943428d192dee2e7c57dd49b155723cc4ca914094b71e14342876f076a346497c8d2491935f4cb4d87050f0a1a1437e876f12ea23241da8d191a4a2a7c60d8de1022247b452d8e4704b22e7c057831a94b7306c54f87030f0a1bf4c28844b19565c845cf4a059c4a38ac1c78e2c9193232422b8a049443145c69a4a058f0a1ddc46497d30612599c1f5846706b625d438187830d0e466c24b87a5161228845808a0514b605743f2879929960da43238acf11b2494c57048c992ea5f4cb4d87770f0a1dbc55584650f4a0ee40e6813303ae4d1cad388c92d3a0faa555caab25ea25d474f969b2dee1c143c28afb088246f41b1953101f24d1c08881daa37b0b0c76b4afbad361ddc3c284312e3e0fac038991e9557110cb4d96f70f061c14342876f08fa5404a5581cd2e3e66ac0228b0914422bec55585d70f321c3c3868aba9d3f5f4c343868b2bf25dbc15a829506b63a7c8de81c92a0146f63c2876f08ca074c1dc4e9fabf25dbc343868b056a0a541ad8975237a5f4cb7b87050f0a1dbc1da95e31a4a4b5c74e87431d3d5dbe3c295f90eee0fac4ba81812edd5fee03d807f047d5fde03e807b1a6957e641495f8954b33b45528d18abf31ddc3c286fd0e9e03fcbfd97f707de0604afc57fb8eee1e141f597f78d0a1bf4343874f0e96145415c86e0afd339cc72882ed1b695f6e15482ad1c855f4e12996f70d0a34648cb8d24a5f31c1437e831518364be45cf577d8a9a13322fdc6870d1217ec276576f81fa57e272dce410d26396ab81c5c92bc9466eb4d87770f0a0d6c1af830923fe466c1f552f988964be2b7bc6851a321a1cb61cd1f0d92348aaadd71f087d25d63bb87850d0e1a2c1f689752ab55a7610e84969c6338c4712568183a207149a3519b8eee1c143c286fd062e599c1ad835f07de125c8cd8157043a4d1ab33c7050dfa0c5c1ad835f23fd499601d82a925a1359e345868924c91a566b38694acab118474e563986d2111c1cb562f86d2211aaffd5ff1835583e37e876f03aa202aaffc2591ca957e610a823ea4cb590c93255e58a1e5c3a758d70f1d61577e3bb8785047e085cb2a55d78ca2341aae1c1cd026a075c9a3519b8eee)))) (q (q (ReplayFast.packedGroup 6 0x100c381823302f605b46ff8053176908ce1048eaf1b9612d42018ddf2336598c381885504664bdc02a8bb484673abc6e584b504660124104966325a108ce01d8d61110a072c70640c78412100c6ef831d1d5e372c25a919b2cc6375c7668e55009205ec01d88551c46384c119887f11064af44208581063e031a709c1e503de07d470290331d4d38460bd803b1c212ed67098bb488070824b3184031a193876027804d1cb9100e104831d1d5e01445da96630806548a70ad4bf19c5100e3c194472cf10c767578dcb096a0c742014dcb810601b45da44b58e061e0c342868b0d1209cc13a93f9288e1342201c2091bbe39648cd96631d5e100c6eb8dc91b860ac401d92d1058f013c02382c71b99100e6e582091bbe39648cd96631d5e1c0c34286fd0d12012442a84031d1239f470e8e231c1a0ac401d838f237e385449481d7096a155c71f4e7da336082472c8ddf1b96598c7448403009207340e58e9d110a632a72cc17b02f23a12201cdcb0412377c8cd96631d5e1c0c34286fd0d12215420181cb0aae1334709c5050acd384615592d0910b00ec01b8da690ab08240f488548b030a748ff92f6880701247118e130b023834158803b237e233c442840304660efc0f281ef253e37ba6f2c1e9257e5a826efc0eb2d31372e34287031d5e1e0c3b785d331cd358601c803b1bbd357e6b086c91abd0c76757831d1b7f1c0c2b24d399cb2554c73e4bb5808a1e0c34286fd0d121dbcb8784cd0ba6384409a91ec863b0144163c0450eee1e0c34286fd0d0e1a243b78505251258f426686030ba63844b6142099d5e0c7471c8bb504120b1c6df8dcb030e074437e87030d0a1a2469c85571bca1344041813f082d34e6022805103a2044c0c380f10e0a1a2c344850d2e1e08fc09a8d38858f4d1c345805101e236fc6e5818703a6074475886851d3e09dc02286870d124d34b878085026a0b1c019823f2bbe033c14d534da68e1bf4cbc53479b7e372c3a38de503a60144078818703a23ac437e80450e061a143458689010614341b1855709a204d406980329d63011438187830e0a1a1437e868906320c6cb4b82bb288e0214268850d0aad3a7e3c187850d0a1a2c3b79447076a5c3c04182729b9736fc38187830d0a1dbc2e9970f2c7a65ba6dfc0f1031e36fc11f409b8126026c0f04dbf80a20114b8187050d161a2410796fd2b8634e699780328b03387471187d71c25082671c82091d5e36fc74f8dcb008a1a14c1880570a0a58f469c85812efa4d1a74fc7830ede02040c78eb09b971a14344807d2ed536fea99850d2e1e4d34aad4bb59c720c747579705176a1d04a994bb59d5e082418e8e392e0a5dbc28887431b8e3a7c6e486890d0a5ba42d684cd0e0a1e14343876f2e06063cabe8dbb2c4e1b842e685db0572370c1dc8347072608fc5da8215042236f46df95691ba92ed66e28dc90eee1e146e583eb06420f1c5da57059d5e14443428689099a38e402287030dfa03c4c1e98432e0a063c2ab96fd047d5c167578e39307a5c12c21c5112e063792c1ec741063938fe2d684d081df38bc712833d1c4e0904081809301de37743c187851be2048c1e781cf112238b442f95fe863b082418e8e3eb0430b148d7576b899a589e38186fd01fe589ab7ec68b0d120144049983c863b3abc18e982101fe063cbb5823f1bb21ddc3c182132df9608628797032fa6011438186fd3042155ac1ed5c30065608638187830f0a1a2c3448dd900a2024c01981c7024617ec2b255c38f061e14109820f02450c7675795c32e0a1a24342851106395c162888de4ab875694ae14de58e061e0c34286fd0d121dbc6f255c38dfa1d22ad2ceaf2abb1434342868906394d360288dd29c571ddc3c1823f1bf7084c3044de5ae1e13342e981d10aad36962368132940b05ac40248cd8e2611249904581ab4e08fa104c0bf1d5e01143c186850d161a243b7983d1bca38cc02b85052c7a133429a98432efa16046d28e3b268e5becaae82070412569c4268df11c5e23342fd81191c6e174ca2397050276570c94f969704ee38ac04283bf140a05f414e84009bcb3abc342868930861434bbe970f099a14d49a68db12aba07942d680ff1bca37ec0c0823e9bcb5bec42688632b4a55bc70c81c51bc94d36286970f2efa03fc05f804530424d1e02b87770f061e143be876f268e04d42e985fb2699608602b98212b4f0694ad35843817e34e2a99c1d12a6518de0b58636b07b02fc26a98318e0615b2c10c7830ede08fc0e2818f0ba55ff622487f8afa71e0c34286890ede1344266850f0ba554ce38186850dfa1a242ab84d1099a01bca99955b826a556abe1c86f053d5df634286890a1a5df2765ced51d6a17a470046958f2a1c3c34a4eb39d963acc2ef85e31bf53ace75985e91bfd5b6e0c096da949f014c08c8a4eaedf1e0c34286890ede174cb74485781125b6442b80a89a731c0c2b44caf8a1217ea5a7cd39195e066c5a757218eee1e0cb8fc05300ae1812b7bc06d00de34d2a4ac05129294df6435937cad8704448f6411380a2044ab4ec6870d12458a30ec61d23861882527c68b0d1200fc527433d856a0cf48ff569b811603940545681867e5ae2afcc1072bf157fe1ca812a86131c0c37e83092bfd59ce109823eaccf0134152883c912b014c088955b04264a0a42cc0c7112a) (q (ReplayFast.packedGroup 6 0xfc04991ed01b21e0c3c28e1b0246079c0a4886b10fe08d409880850a2e598a0a4c0eb018e003434580990d0a5504726825d0d263b0c6ef8051007e024c8f6810300b61a1c34481490bb6142c6df425f81d6031c006868b01321a14aa08e4d04ba1a4c7618ddf067a397c1208051007e024c8f6810309560c2402d805d01b21ddc38287851112223443282851bfa224412f83bf1d420cfc3a196b9103e10fc1d042859d2a00fc200425d81d61a2c04c86852a82031c7268ddf067a397c1208051007e024c8f68103001a12ac1848e9500b61c143c282851d4210e412e8889111a219412f8dfd08030c74aff8de684bf016c02e80d9079e224212ec24100ba0364342876f04be0974174844b088a02f44388cc8850b026414282c101d61a2c3429541018e39346ef833d1cbe0904028803f012647b4081805b00ba03643c18785067e0b1ca9896b901ae36fc6fe812305d207948d7825d1d8214244448ebd10d6178c0a44285818e03ac04c8ddf067a397c00684ab06123a5434586852a82393402d805d0f0a1a1c3b78e83076a0e3c622825f1116232c200968504fa3a8419f8bb884130154a9b92a112e904be02d805f0411031e06e8dd3025e0144527803f012647b40818e011daa07cc0634239872a2012119c00d095639dc3598e5a825f02643a2812f0e8e3b82097c68b01321a14aa087450126014401f91ed020604bc2b0823301b20a140f68238850b0cf400687770e0a1e143438e0f1c1a37bc70c96a904820b1c35988fd104a110470b8ca5112e04cc238959c84731a2c04c86852a821d140498051007e47b4081812f0ac208cc3c2876f0eee1e0c854833d00ba036400684ab0e0a1a1c70082c7104a110411c813301ae0c7c2ba8e5b0d2639dcb548e490d6623f4652889708da0a122bac68516d2194c5b942c7843a0cfc06b423981aa02640498051007e47b42b087850ede1ddc3c190a904561c144128223088204cc0ab82390e8e3aea11cc051007e024c8f6810301320cf434586852a82016411c87471cd108e6006849b0d0e1accb548ca511ee08e4724847108da2f1211cc00d007a1a1434382410d2620b40cf8d8684671e143b787770f0642a404c833d00b20364006803d0e0a1a143438e651ca638847018eb71dbe0904119849b0d261accb548b771b0e23dc10e882d0882067c663423383ca07ac06b833f1d4904be0498051007e47b4081812e841323e40a4412f9c3e079c063c14300b6017c00685611d963ad40a4849b11f102660748e72801b3abc104812f001a2214163400d841221540b9809904623abc06382092bca16b4b8197d30a6a215411c8db50466387c022800d1c02014c9e18ed503ee374a006ceaf018e1c3476b8575047236d442a95e50b5a0824acb81f309ee0032386ceaf018e5c0cbe982390dfa1c0c2ab85fb8e823b6a2baceaf018e04bc73986fd2e065f4c38182390aae16042ba870d1dad160614e82af05620aac2c08e6a801b082475780c72e0608e4006886d0dfa5f4c381855710aa14d4af285ad0d0e22c42fd81052ade07bc432966f109e176cb7d92891b6117ee75780c70a1e3adc2fd8e0284733abcbbe823904122ed475f48838d0a1a2c14e82a704ea394204cc881001b3abc06395e50b5a2154104886101325c0cbe98535001a55bc6da8e1f149e380211cd5a50471003695b8861001a02aa2bac29d1d5e031c28782ad1a6a3a3a11cc6fd025e1d3475780c70a1e1a1434386e100da082442a8173025e3abc06397032fa614d452d8883121215d473780e90471296e43186fd1d5e031cb8197d30e06155c104885502e657942d680450ad2024c8f68103025904be37e8eaf018e5c0cbe98703025e15fc2ab48b19baa158475b423381c60264a8196e2825f3abc06397031bd204bc0e78eaf018e57942d682091162296c6e98e1f0132217c95e8232916308240b9812f039e03e4757977d018e57942d6850f2e0601143c1878500a2024c19e91ed0206048c0c285fb010a387475a829d058622c442184f309ee3b0a097c0f91d5e5df4063850f008a1c0c097978b25624a82097c209025e296c5dac66b1da9296e757977d1d7d22c67578885aefa08240758ebe825f3abc06395e50b5a215410481730d161a14aa097031bc204bc430888110ce234407c977d110a01740758ddf1d06024c19e82350802397c0f283c701ae0cfc75048859d5e031caf285ad10aa08240b9868b0d0a5504b818de1025e2184b6948559d5e031cb818de88b031c1434286fd0d16390c52d965289eb4564b4a44b581e65a02201c10710850c7602996c285db1e74b51423383d25aea063ceaf018e1444119977d1b9634d2119c0c70d123abc3428511099a1c0c37e85570e8a39cc6da8209018e3abc28886fd0d0a1a2426687030aae1d1416387832dd2511cb2f876f0ba604d429a813b008a1a2c201823300a600cc04380ab10a222c4b2f83570e820bb472b42339d5e011406385110d0a1a2426687830ede5ba42e9813b288e597c37e87030aae100c6da82090e8a0b1c29a86872cd608cc944831d0e823b42201c7452fb60a9c1508e453252390218ec31d05da394218ed66d23a613d475a40c79d5e557406342c781d2038c6d5423382f605b46ff40c784123abcb31919b1b9612d42018ddf018e08cc6e88dc3058e3842119c2091d5e) (ReplayFast.packedGroup 6 0x79c0b6967481330dfc09140938f92207a02fc7112bb100460088e0080bb39cc06f8dd28023004400a805d03a238e202ec011002a01740e38e3880bb017400a8e3880bb1e0c3c2812300ba004402d800d09561a14345876f031e07542eb805f01c2037c75f85130c56176c73995411bd2387c74d8e5103f608e202fc0991ba50176049805d1ba61e14008809300ba031c06c81d50f061c0c326876f0d161a14aa0918f2c1e038475f8ec70d16004434295410f060034255876f0baa029cb35969d0e8a37a400684ab0d0a16d402f8eb91d26392c73b968680bf04142f2805e81b3005402d800d1c6e37746e08e0b0b6a04140709535025a38d442f966b2d3a21ac14f8e32818f1a2c34295410f060034255876f0baa00543c281c7039e38dc6ee8e251b8238b41dd85b5072a03846158e350e8a31c202ec68b00221a14aa0803f002a016c02e80d90f061e1402880990246071cad393b7067e03ba049c783001a12ac3b785d50022029c00a87850dfa024c7148e371bba037c07681051b8238d42b080992cd638cc09181af0bca073c405805e8127004438187830f0a071cb07864d0246026406381031ba2179404941038bb6038406f8e6f1ce25a742f28e6c818f031c04980df1ce5024e6e38dcd01265a22063c783001a12ac3b785d50022029c3bb84d50c0a39cc06f8dbb020a3744076805e813300fc34586892929017e02d805f001a1a142da957f1aa2187c6ab8d4f0e221e3c3fb91eb311900466da80e51ce6040c04c966b2d3a36d406d801501b2003425586850d0e1d140638011077e54dc0a48df11b8238dc71e8e271e9e38cc1e785e51c5e35f419f8e312d725614b4181d8802336d406d8113018e040c3a280992cd65a746da80db002a016c02f805d01b2003409881491c6e389c7a78e330936179426d96f311fa00441414149831a46343a398012d223762098c0c702061d1404c966b2d3a36d406d801501b21ddc3c286871be236f46fa88c907e63acc63f40c7820602646da80db002a031c4ba87452cd65a743a38e911d663202063c9752a6e4cb406381310e8e381c1e58e68826325d4a9b8dc92caa34e2063c9752a6e1d140c3966b2cb25a740638131001a12ac3c187850d0a1dbc6ff8e051bb637cc6fc8209290504c63c1800d09561dbc2ea81310292053473383cb1d1d05367598d52829300343428e4f0b6a470c6f5967f0d2635fa098ce8507963982063c783001a12ac3b785d50d0a1a1c0a48e4f02624ba40638ecc82931e143b783b90d0a1a1c63a8c7717fa08ccb2b4131801a16d48e1967f1901040e04c8db501ca036c073801501b238d46fe8dcf1cde0cf472f81311d0625d41e58ebd1bfa1ddc3c1810282630cf472f8ebd1bfa1ddc3c1878511923a841f983cf02073b0430185e318ad02666da80e501b6039c00a80d90eee1e1404c8e351b9e39bc0c7833d02060b0446483f30829040e3bb87850ede040c3be86870a124d3c2ed8db501ce026476080e51cde036c6e7833d1cbe37f474189750796039c00a8e35031e036c6e7805b01b21ddc11f81e5042e083c0a68ea1104a386c4368133021a022caaf88770ca639e40d04103813236fa063c693191d026604c8db501ca39ca04ccdb501b6036404c80c70ac2374a063c1030262031c089c33d1ba5031e3a280c7022504c6081874512ea54dc0a481139bae37343598dc482071d142898103022605240984209801a12ac3498e5b1d020f2c6f94149831e144c715957c826325d400686850d0e36f46eb8dc51b920f2c51f8c8f147a1a4c95a82bb1b85040e00686850d0e0cf41048dd70086040a089c747018e3762081caf50d26370a063c18f047e0b04b48943c813336d407280db002a37047148561002a1d1419e8f4f1c7a38cc0288df10a26036400684ab0eee1e0c34286871c7618242f48d7d159238c495082bb2cb2062c9514093acd65a7200ac05f001a038c06e8099012636cc6ce8745067a36e46d485611b62126c35980151b42031c6d1810d03ce040c26d88732cdd040e2b08db10bd236da063c00d0ac236c424d81131b3e36dc0f985e900b355944bc401581c6024c04c8db30e8a36e406e8d9d067a36a42b08db10d66016402893c30029016600686850d0e010c0638af4802b024c071809901ba367419e8da91b661d146dc85611b621acc028800d0eee1e0c38287850d0a1a1c6d18015008205fc02c8dad087e329420e8daf043a5b442ff8db7254607b415d8b77018f1a4c6d340598126038c04c80dd1b3a0cf46d48db30e8a36e42b08db10d66003434286872b0a369c3498d12802b038c0498da3013203746ce833d1b5236cc3a28db90ac236c4359805101b200343bb87050f0a1a1434398df2b0a369c349801515ea0b1c8f68daf088207ac6528b7702ae20946d28c8e802b024c071809901ba367419e8da91b4e09040068db30e8a36e46cf81070ac236c424d8059007a021c00a88ff2d51024e04c80eb00b6036400684ab0d0a1a1c345876f007e55040638ddf061239340288093067a3a548f68e5f020609743498ec304be052470d8131063a0b1c1428de71d42219c1ca81eb11a246ecb428e832b2a598a0a4c68b0d0a5504726800d09561c0c37e964d1bce096c1748551017904c607580c71bfa0264006868b0d0a5504726825d0d263b0c1618ddf00a2))) (q (q (ReplayFast.packedGroup 6 0x2a9c364830890eb66ac12f888b11320974517826d149a1554508889115520d9c1fb878f23424bf44f0439787ee0d9c1cb485580964dfa34bd49b2b7a47122aac3750aa90f3657e89ed15f6286a12fc25f10fe29ca184d2670f1e010402289a31292223212fc07300ee2264445825f079a18c42cc860b0e221e3c12e87b110aa1f644c2897f12fa4bac4ab8835223e1a5c9b98aed0f460c2457386870f96489c51c92fd04da27a452b82592836285a184c25d24ce482c4bb898d0cc2119c26a827b0612270242ac6c70d92537457343cd808201142e8425f90aa0974329889911161ec40398041008a01dc44b825f08ce205c4d289a313424bac4a491fb174e162c47c86c70d920f342ea88b10c610f363d18a9684bf225c42a851b1132222c3c7825d0f621a34020804500ea01dc46588fd079a1b1c370887511be1f643ed860b07ea23442ea80090f46241c12f48d184ba1ec43c385992f7e234246fc25d0ca6222c3d88899101a01cc020804500ee26144bf897d130e4bac8fd916d106e526c31f858b032a23dc2ea860b0c6219cc913822b2f9a4b9a43ad37b275618b21e6c8fd112e097444c888b0ca621543c787b10cfa1f9c01a88ff174e45b44978933127625f448f92c3134e499c544957b11be184c9278bbb0c5a1f74337978d079a13cc3698a2506d221d247fc25d11161ec444c858b0b26237c47f897524ce2a224bac9a513464bac4a488f891ff222c44c86c9151123f644b825d1132222c32988550f62205c4d289a313424bac4a491fb174e4dec2c588f90d8e1b2446f8a8891f31e3c020804529361f6430585d511ef00243d18a1e91bf0974a6e957b11a3294c1368a349197232c16f825d0ca6146c44c888b0f1e1ec40398041008a01dc4d189a1129247ec5d3863f0b16065422087730baa182c31887d90d8e1b2445848cb912e215412e86531132222c3c787b100e60104022807724ce2a2446587730f0e0dd42ea860b0c62537436387d9130a4baca4d8a0c91974e7422d8a968bb30b7ca80837b244e0a443e6975d0bb1225e42a92fd112227c242ac25d0ca62264388888b0f1e1ec49b491e531f25e7c9338467032a215497e888b04ba27b44f2922713aa09b444b89d690ab226412e86532f3e06549f7897f0e22222c3d8878f31f24794933940f26d2215453688d1119609b4224892d135e489c4e348d188ce225a465c25d24ce32944d8922729b2289244bc88b04ba0b7c2208773112e1b1c458d4dd1511215644c979f032a162c12e91e524ce222c3c793690f6201cc020804500ee2154523826d116218c45648a3522ee1752458c0d522ce28a242ad7c70ee62152445c25d101a224441480432102226497e89ef04b2222c50e489991122a0a44bc7b1008201143c6945d132a263c4a4892b0fb218b430585d50b16166c2cc8ba7157922463d18854911b1f6430585d09117002442ac0730082011403b885525e5222602180450f4e221638d86ac90ff01cc020804500ee17448a5863090e700fc022872931ed219e33e92c48a17164c9df945688030bbc831425d84ba2a7c28589b50802634a42ac59910a9219630987b50fb9215631885d0909f010402292f08a1707940398071008200fc00c8017008a142c54b823f0f46076c0f185d708b6166c0e1450b8fea010402281e500e601c401f8019002e08fc0ed81e30a16070c2cd85d700124bf42324805a4de1be45a8470d8e2a4e6a101c20303f63eca30fc2092f4115d680a83952059142ea598401808201143b587790bad0e863c385d4867f4064828425d84ba2a7a184c0d52e6a5d7212eca8f04ba0a7c5238421306628a212ec25d053f01dc039807500e2299a12ec29f08b62a5c14f8a9f090a0b7ccae845708861214a87825d036a208c0ca807500e6105424282df00e2007403b83090b1e531c4c7892b0c821464a5997610f8e462427683450e8e1592184c7e5146e285456e89e730c62654a84429fa45e2a7a141c78d2c0d097e5208a1f07ee2c1212ec7c906f65c44a80848500e6006403a84530352105c1f6976902c1052638b9514826360cc0988085008a01040a4848904be03541418abb04ba05748b38599044e072410485d7082e1dcc8ed425da2e660cc567825d15c10a0e098808502920c24141829e867b2b1432e8ad6863b19f44b0889926750c260a480d504be1224098808502ba459c11381ab0f9e057402080450392082418485990bae105cb864309955a194c55742c78f364dda12fc25f029203548b3848902ba089c09880850b5a010c3e7815d0c66180c3b887872322105c8ed4285a9361114c20425f829204c4042983304b6097c142829f853e195c32e8ad2853f2af43298ac0850b04c404281490507096c00e84ed3191097e00e84ed159e0974c648ae084bb1944578425b891255ec88b829117e203549188745069505260988085029226d20a6c7cf00120dcc46f4149826202140a68148847312cc89e414d829a198c32d914b158108d63d0962084671184104c00906e665a20a6d833153d05260988085306629cc54f8661136904c6c19805100ae04c42b6852d02922b8c24489cd0caa2bca0a4c05500a21c241a6413180ae0154028856d0a5a5cd41a68489026226fc32989c28263198432d8ad482271414b594103836e0e0cbe340ef97c603662398bc8818f) (ReplayFast.packedGroup 6 0x97c11940658f3a52da01ac71d0e95007600b9661153d0066004915e802f005c54b801d003201cc020803f008601d401a844305d60bbc30f8eed141a105c1c88efe806b08d4541871d0032225c039807100ea01dc54787b1006a283420b825900ce291c22d911d111a299a00ec01900ca110c00e82350c3e0824174813100e60104021807525ea2a0c20b825920ba0e447b9425f8082010c1c783911ef508ce020804320da0e547c5420980ca110c30f8a0c80cb005c0328a9680cf0da48fa406580ca225c00c82cb0e661f9c38e823505d204c401f8043008a4bd45068a830e26096418e8efd20c2146429b930680cb007401ac4610c3d006600b8019152e1c7401a88fd13b500d644b82d308e2006430f8041007e283454783690f6264e44d09143085606540f04019802e006454b401d802e2a5a00cc46313b5005e43f871504be04c402180450612005c47c80190d1a222438d86a91132222c55a89fd13c61ab43638ab3089645043d8873327c2119c23b80651465006644b830913b60c2400b825f11f2006443f8715003a222c558844b2282263c88f80350f622be201ad21314761cccb069277138a48dc119833c803b00742258a0c803b0b2c399887f04be1f9c98b8d3b132e146c975801d0a6e44f450991731429007698b8997113e21fc165871505ee0964506401990fe1c5400c803513ae007452c403593a64c6a00ec67d0e661c543f382cb10ea49a44cb8a0925d6227c4af844b04b244f429b82f6803321fc38a8131006a26ac4f989d113fe27d447b844b22820964167829f06d2265c4ca92eb113e22e44a4913d29360bcc9019639073a12bc158817531aa101200bc13113ee0c2443f8535002e18dc38a8733003227ac52c82cb0892234200cc25f061221fc29a80170c6e00644ed87950cfa002438a9269003a110c1048a25109e1ef423b912b14a900763ca926905961ccc00487e71a76146c4278a54803304c44fe89e315622334528401780ce006400b801d11123a5a465c7b10fb90c26020804306120024465845122bd232e18488cb148e0114a19887f0e2a04c4541932113ed232e221861e861321fc38a8309112e232cbba8a0c91fb5a3416c8a469197232c52348f98f2a1e6444548f782621ec4500430990fe04c4184847113ed0c26390813106124bb44fa43098e6611dc23d8309148d237e3dd86572c190c2616c8a29136a4e8cc4c8a6d061229ca468c471133922c6224899c9117284c4448a1890e71c6c44c425f911628a412f879702622a3c4fb8a470f6249a423889db327226848a194cb141a1174104425f86f6097c10487a508a2110c1fa879702622a3c4fb89db0f621ccc38b950927c2265423d8949136a5fcc91b8a6c84bf2a3c506825f2c6645044ed887305b25a3422194c684bf1ec409889f7008601144ca898f1292447c93b89b5246e29b412f88b12489232e39092ec84bf00fc0228a8314da56444788a5f14e612cc12f800d2ef2276a445c131111627da44cc043008a57d244bc13113ed222e90989a1106a58cc43fd9ab14bd21ce38f872113c118de00493008b6351f465245af86ce219a2aac7970e2a4e24902425f8966097a209c15d07d10f3612c865331b90a7e3de8d9084bf450496e913c84bb012c31b42338b3657ca098c29f04be21cc12e8233151e1ec40398071007e011403a8077082604c444c8c8b27da265c97583cd0d8e55ec56c9591154e12cc964800d227a2b240a68a1a879b09741198a8f00ea01cc0388077082604c43d88899131e447c40b8467132a25244cb92eb04be1e34645867d10e60ba43fa87e730d21f6c3ec83f50b5e4b0c1b297bf0f4a0f32209c25f046621cc54784130aaa2894cc289970b6266ac51745b1a5d64b244c59391146a1b1ca6e8a3c8aab104c12f8873046600fc0228555140e096465d9591145d104e12e8a8f04da222c1198a8f04ba1ec412f867d0fce21cc506914108960fdc1b3991684bf21cc12e8233151e1e343d8825f0fce01cc0228075112e232c4ca894911a2104c43f8ab1147628641fb844b0b621f7243fc043008a21fc44845b191720fdc1b385b1073216d473f487f919626544a48233151e1e3412e87b10d8e1f6c44b887f141a234644b8a8f04be010c022855511a21c6cac948d1956228ec2108a58919708cc4398717151e1e343fc84430c3e08cc4399141141922c63638890912f0974039807100ea01dc0988899131e447c933889731762a2244bca8f1132225c36389951292097c5588af5248a489c5624899846621cc38b8a8f0f1a1fe42219711041221d244bc043008a55ec57a88918e361aa2439d2fd13b508ce54b823310e6297a446c0730082010c03b863323863ddc838839120d108ce54b8235150608cc547488b8aaa291a119d2fd13b60a7c03a8073046610540208043111611841d9488b896601d40398415141a010c022825920ca21fe1fb8a28853f097c14f423384be0a7c119807500e601c403b8131046a01cc03a84170082010c022907d1f3643d486484b30726286243ad1410ff2112450443098a364f3212fc041008a01d403b99ab11321a34445825f06121b1c37092fd13c217443c7825d0f6201cc03b860b0c621f649138985145e4bac136949b149a15545084309b356097c44c888b04ba1ec4039807100ea01dc43a81312af6)) (q (ReplayFast.packedGroup 6 0xa3c27587cd311e2abc2ff828102b606145128ac10ad92b8e3bc944695c31144bc782d906ea52bc393826f30312b763c795ef0fbd2b663f498c2806f1c5401b469b807600f4387869a95af1cbc9844533af5214ca569c46729952b3e1b39480806f00dc01e94fa95930e7498982f68d371e5434d4ac59932111c6044017802e569a560c01725452af600b8d669577005cb7e4533802e14ca55ac0172e952ace00b92989563005c8ab483f802e20fa557c0171989181e00b86069153005c4544aad802e446a34cc0170d312aae00b94a29553005ccda4aa7802e66a2552c01730bd2a7e00b99008173005c05c4a97802e61ba547c01730512a2600b987c9507005cbf54a7b802e5fe2539c017249129b600b97948943005c2504a67802e5e5a52fc0172eb1296e00b97ac94b3005c9574a57802e5c8a52ac0172c55294e00b972a94a3005ca164a4f802e590a526c01722f5291e00b95b29483005ca044a3f802e501a51ec0172ee128ee00b949e9473005c9a44a37802e47ca51ac017269528ce00b9342945f005c8f84a29802e4962512c017241d149600b8524943f005c90d4a1d802e47b250dc0172231286600b919e8067005c0194085802e02124b6c73312d9285e17792d2942b0bbc1758ee48eb71e0c3ad800c94271fbccba4781802e1e041c1838105b2528a47bc67d0f3a0d9c4b843df802e1144552940b06ea1fcc004813f11ee46ac00c85d30f120af41ef96ec9423005c289927e83eb4d0410281f51f6d051e0b78146912716844494a0d8f362baa504c7e91a911e960c687a4818f04340634895830e2252503c38b18e525b63dd896c939b194ca7242ed8f2a27320e0c71305d9028605081c081b311ec06c4285859e0a12500c4452a9127fe38b97fc919303c446449fd88da324a4fbc68b26a11eae39987aa8edb148c3b649f58f3632da4f9c7112b8127c63888c5093df197ca2b49ed88d2360a45ac445116927ae0049190801705ac00545d989e25baa039c52f00e511f623e85d8806b209c01a49e9890e4c422d1c5a33341279e1bf98bc93cb0024c7549e3801250da4f0c0092835276e00495b493af0024ae643b580120ed21ddc00907750ede00483b68f5b00243d649d5841e5892350c0090d41274e23799a693a30024c0249cd8fca51924e3c793328527163cb99c4846f1fa411b49c38e3662b24e0c7c124f526d63e595fc936300248e749af8012463a4d5c58d291d26763ce92fe916b1e7445a498d8f325d32298c6ff0a6125d638d9746926f1e4cae849078f26535a47fc45d304504ae00495e68037194c9fb400b820a04aa003c539001621340558007001e006a47ecb47165e112458648f9906a450c1b495ad0dd6108a47bc0172f1e1144004813f0362457c132921a91ab2f9c9b9411d87e60fac08e97c091a33fb47af81ef20a523360cd94cf24dd226622d9644912f1bfc2b348918ed61dc4302488d8a724102445c17b02f21f72444d2052bb64a720e0c01705c6070243fc00d09563ab243ac0c9168921ce8ee9323058615fc38f852331fe154407c84ab001a481c91a8362877300241dc484f807203a40f592548f4b59ec11f47358e6a470c686860d16c11cd65aa8b530c262d5a30fc3730c3d1b1636d874a8d530bbcb4d4637802e5b7a30fc7cf29bd170606e8de48b731a4c2da8c2a880b17240c5850f0c65100e3f983752c290e7e1f494c307d9056600b87cb09d61b14aa68d47051a483c9a481590c110cf69288553062e1a8c311431d8f1a1e5c6ae43098f1a1e6491c429f9292230c3db83f7238a0f4436399ae84bf53745a14233888a0b3c1b482590f3a1c4c4cb8995131e4bac44f88b922de44f417992032c720e7421484fd055a05d4201413186ce0fdc032407782e205bc8634075843240ca039c2e101a60292038c5c10eae16e2022c8dd24fa24cc4cd86410dd21ff2021c72b06260c6412382748083005c02992da807f1e5c9c497e2803b005c09f8009076e56d43c39262803700f429c84f92795005e01f801b026227dc52380170f4a0d941b9804308d228a200bc017153e01cc03a8415003a1d7c02184672229007600d861f0886007402087950e1e1fe44ca89490036187c1cf83f5151e005c54f801d00821e54004807300e201d403b8a7b27621f7454491c30c26464c533859914d9010e00d861f088600fc523813113ee0b4c00e8041126e108a020c01b008601140209593150508269819275224d010638d8a82807f18dc00dca0d002e2a7c03a8073082e04c4038801b0086011403b801d0fca1e644fb8a8f04661b1c01f8a8311121c6c43986ad14ce0a54544876b0ee61ecc0208a29046a0fac52384672996470c46a40418f660104022836707ee4e2c13e90890b663df201fca8f04661b1c03a80770d1a1b8412f8a4704121d0c39a803f13b62aacaab403f807e010c98a420984661b1c4c1820914524c5c9da91c484bf1f14184423384660a7c523423384be2a0c18e8131003601d41198a890d8258741494233826227dc00d80750d5e0a5411a8232863b04c44fb801b00ea1f143e48295151208ce51483f704650a7e09889f7063a1f245148469053d0c7612f8a8306131c3c09889f72c925dd214fc13113ee532c223825f126e2a0a12fc043008a224211ac7c909024bba00ec01d152d08ce13e905a8413) (ReplayFast.packedGroup 6 0x12c4673411182222292721c7b50f6633d2720ce23072a0e4482e4e3f9fca384ca8e8f989c7b34846748cd91316345271dc265006538de1e588588093012c0244e3583e63d82719c377077138bec1b8e2e9af735ec7d04e31810656325bac2c316e938bea6d84909c5b3ec481c81fd1ff138ae29197a2861b166cbd4958330c90bf617e830d0e150c6637e8705063105860b0976302c52dee37f94588fc7287c5bd47e18f32305a3a9c7e10ea61f8a714cb9b170603245c54b7b8f4e2dec0194e27ad965b240e14e2588962e32711d05f21460e4c7c14e218902544270ecbf908962e0a70dcfcb21660f3c8434e1986225be270bc24d053515d62ba8f691ed60e3c7b64e139c2e384c7c6839320dd08266028bf91832305c5db82091811385e7098391071e3dd2709d0671f0e0e5485a4e11aaaa0aec18193df0f1100b6014802c9bfb58fcab68dfc8093013c0244de19b9e3d840fc81f31fb9355601598268a1315ac2848e0a855735546f042a985560aa4158907e8eb71dbc3ad4e0f87920f3c8454e0d87920f3c80e402d805a070a50ec12314390bfe18882ff04c22aaa705c5690ad614ac276457981d215e2703d76130664e92702c3c71f49375e6eb85789c07079c0f881f3200d379e02b856a846305b495d82309aab35546f381f71f9110b63f7881d085a1e226ebc0ed1bad37fe05180328493092413b8dfd8d161e226fcc2eb172d29e653c92d0855741ac15590ca8aeb15d41c88393202d37d607881812ce535566f38f1c83eb07d47a9903b03de3f7a01cc0391aa92d5e27c8b5696eb01445ba4df38bae223cb9880849be35ccc2484def944a15b26efcddf1e66036c77a4deb9ff63cfc0fd8fb69bcf07bc0f98f488af340942bc8f469bcb2cbc2368b489bab04fc6ea943e9bc33ccc7d382072055377e07180dd1dcd37768f597249bb70f24a8e4dd996c22c0252fc7ef0146297a6e3c1731b8d375e06f8f389bab0af41dd4dcd80aa3732024c0491e45374606f80e51dc5052e082814a9b9f07dc0f78fee9b9b294c01982450775372e0fb81ef1ecd37260f78eee9b8f05dc0b58fae9b8b52c40614dc382da05ec7b24dc18232058a6dfc21924452d9e1e580e9018d2d765b38b5c9b7b18c431985db0b5a36ee4bc951b2add36e60c286309b6f00f49e545d9aa9e3b722add6bb0ab617626d9c009074a1e22151c30530350a861518db3055e0a848464db38546420c15290a685470a8c15882ad210936c681082a32061153e2a780bc9b5f05e49324dad8a0e1afa15ac2b5052536aea3a803281730dec05c4bbf8c2627ba592c58f28452c4e5df8b2508ee2c4a5dfc47b08f22efa6d4c58f16a5369e3e586049ac30fdc13e8d609b4b0fec1e981710fb92166191885884074c9410181e703da3c9a0bac1751085368e8828f130a7243da003c4f9000d36862c7865316d261ca6cfc88b24a9367622482cf0e2e448c21148cd8caa146c4664d95831a03fc31b4d918b26197c31e4d8b85aa1a14393870a91630b3c45843a380120e8a6c3c71723c53616123827086170bec18596ac9b071a8cb9496c09aff163c578c79115e1080e0f482029afb00b401382e69af7050c99281e703de3cba5bac0f3010910065ad840116ea35ec32f8d849aef014c02a83e89ae724ec3394d67a44e3292621c655033663f4a5c4c3f80aa0ae40424c3d822665bc2694c3b920a622a124c24904ed30de167931e986b1bfc02880570ad92d9e5b386530cae30d25b3cc3d0cba30da5aecc43187e194461d4401880235cc5b344018cc22d72178c40105d60bc4784440188023c025b8c7c32581252e032894b22792d961788693172d2d6e5ad865b0cb219546bb4b5b96b62dc43288b6496b7195c3298b5a8b730e542dc4d618f7a0f426abc71915b1354e1a196b09aa31ba43ab863a9a9321fcc8e43318f32111c1984d4786ee09ca4aacff112aa433a69dc00908aa656269cc7890b9e12ac00641b7870606dc21d4d358e626512664c791282d331e7c9839320e933161fb87b70fb932de2c7851b09665414c6e8c93129a199c482853a992712cc9ba9504991f1fa4bf24c8b8f3e0da46ca4c7fa54e17a435d4897857e0b141dc435d8b0a0d7406688970e9d31de38a95cf26f531d611282290476058a639c13326cd31c62248b8298a30da44334c458dae6672447c88f0ba52ff607180c697cf0b0415e8312978b1c7441387488a9b15342654bb98f62194c4094bb5887e56843c28383155523e622388f896ef16848978aaf24d92dce07587dd0fb2222ca094b698de21bb49854b61962a2ef42368bc896af5b9429c958e96ab04340fd81a296a72bec32993e696a32bec329994a9033194c57d8817103224cca754b0586e60ed242cc2a110b12bf6238951894fb0aec1da481b8f7a2bec49986530fce163c31d86f10dea206c53e89a095f7194c4d394f915f2346c40c8733102e1eec4a08bdf18c2489c67b4af98e5e362a57ac51b2c124dca099c13315ea5d8c34386550ca2018c59d4af582661954bb18b4295e716ec3ee812507ea0eda099c6530266347a578c61728d92bb6159987e8267194c328813295d74564b6c4ae7812e02f2144c2890db664d2560c2db015e069c9974133826633ec031c7cd311e549c27594dd051e2abc3bf8a390a5e50042b6809d00c52abea6e95270572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ec05e4ead8f2e1e543cc8c2a8a1b072c2e845078a1a141c2544cb18e2e32c2753c70b012e35ba6ffd04b1fce07bc7ac4d718f1a5382628c701068d30963d895af0fb529463c787da945330943648c22837f342467184b319a5025604a81bf083f2d6470a43cd8cfa1fac1b49807227906fe1e68095083e06fc5ac8a2919de33ec66f8cf70ca6185c8834a29837e2d6479d910712db195caeb41bf837e28a220fc095083e2d6c5ac8d7119be3d1c883441f94a20f3604a8ead314a0f3220dc7eb18a10f36b2283cd193e32746558ca30fd2164c3dd8b59193618343cd8ea721b61ca44058009194e30146d0838928450f36b228b59079a1ca4405878b0012106c3d48c1b21b611142068b9e88371fac20d8cef181a337c67b83690f62368220dcf3b250a195c3dd87eb1e9e164c6ff867d1e7e368486d8369083e106c4b68bb69e7f1fac6058bd306d23cfa6ffc7eb182637fc6724f4f8f761fac67f8c0f19c22f5c33e83690b1a3cfe9de8afc879b59141e68cfb1a32341c66e8ced0ca218349dc43cd879a0024cac43cd9e9e591479f8cef19e62e446678c0d079a337a79fd64532b21e2c79f4f4fac8a4a2c22f878b1e7e33bc6798ccf19be33dc329861727713cfe3dd8f3b1e9e3cfc9bd8ec512664b0457d841b21b53cfe3f58cff181e33841b48f3e9e9f1fac6688ccd1bfe30227a4cf3b19be3d1e30b8cf69e7f16349354f3d993e4dec64c4f31981e4dec6044ead812a1c7488e8f311e7a33ec6778c9d16763ab466f4f3d9e6202546b8c71d223a2d6c79d91068f531ea46ac86130c1a35c279dc6130c1a33a2798c0950bba656278ecb8f0892326a04acf1d14a20252793c2dd233136768a188351b3902567988f271a1e32847848449172a025470a4f39a316091c1a582e69e67436c81b866d21b13cc64148f288b131624796cf2d0cd219ac8804589a096413c33390488b0f16242c380849e5f0b5c0194f2da20619b48834f2b8fe2490a794d053221619a48884f258e7603ec5734e3b981e112c5c94095a88e04fc8a887870b3e16740f183bb012a38ea78ecf251e393c9e41490e09e4b3c9467d8829319e348a792cf2319de20a4c678d029e4720a47584f1d9a1a33c467e8d1127ea343a784cd0f1942111c6084f018dfe1d3a761c57f1d864c8a77ecc5b0192328243acb2310ea2cba77acb01193e31641368d029ddf196c2398ee29ddb0574773c48907d13b964d188b9134a4bac12c8359a27a0d641ce4ee3ab924514a7c4dff86d236826aac73b0e15153e07d854e823300b46aa81191bfd3b867cf8f2d03de3fd2716c7171c593b7e28b85130e9938b616785429c0738b47018fa103d63f6a154c4f309f243c2074c0e901c63c22150c2a92c6e0a82768c5170a261d4275cc00d09fa13c475c46db8db65372766c7cf32613b2e3c9879118613b0eb8d85669d8349f4b894de780a2379a147c28f00653af62c78fb49d7728942b44ea7993e194c7534eb786be0d840424eb18ca64442757d5c917253ab60cd84731b513a9e64c93b9194535463fe8d510ff53a969338cd69d43607c2b24e9f8fce1ee49de92669d3b1c7cc9f4e9789ca2f0a74ac4ab15a13a4e8b6893a9d230dac1b48c009d1f451457e4e8588ee206a658c70f172d2c860ca85428467265c1198cb096332c846f18b189d07063c9414e6b9e7639ac7f581ef1eb926464c887fc9d033a040fece8303fa08047954e839e6208147d14e819ea63f7c0fd90089a4f34341c58d2681df414c0778f5e9cff444482981f31fd939f655283ec8f031e143c0400781ce001a08ec787023926d655789b49cb7514472d4e7981fa57b21a0c09d0681052e0b5814a9cef1f247104e718a562fd26e1c1731b85360e38e9182951f0afc6c1454d8a1a15322d1c52b0b4529ce2298a8e946f10d451b4727891229ca19ec7270679201632a88049cdf1e64a084a9f8fe22a7a536c7f114d9128634c84a0954f1f2c5534e6da222414c0f6901091573d7c82981e9202107e64558f3b03f207cc7ed4e6b83e607dc79248ab9156413a077c1f72221036607780d908de32aa734cded140a3822733c463232935963e38825043a5ad2503cd0d140e3592575cf131f3a3d7c7f68aeb12f12d560478b549ccb0f241e38fc286830d048d34e618cba33f272fd63727be0faa72ec0eb01ba3d5a72dd5c505360ddc1da4e599f223e241c78f78911b223477b4d479a8e09e271bce591c6e07b40f98fa09cb33fe47d881ff209d377e6ef8ffb1f6e07fc82b4e4181ea4eda6efce4103ce07b47f8496f92de3cf26a9cd53013d37466e88dde9c833e8c0f990129c4739047114e579b0a1c2a72ac7a70e4e6092294c2dd0a51394e5be8b9d17165dd45bf4e4fa06a3edc1e590228947128c2d54e4d84960a4a725cb11165e2d1c4c68b1a9c8339047c0838f1ee537460748dd09baf05b40bc8fd08af315e46eb485981be2162724cb95089630424e9c59313a537ae037806b0c6135ee6f58d7b1e6207bc7d14d7b83d2079c7954203840635ea71bd00f03ce3faa71ac91d27b5373e6028c0b17f2108460b496f9b9e38d4794470382de38da05ec095017914a624882e706fa25ba052c5290149154637e87030aa1351e6a383b69b5758c40db8daa9a8f351c1d94e45969a33aa50ec7850f06287250dc2d71435229652983b68963) (q (ReplayFast.packedGroup 6 0x38e400a800d09561a1434383a92fee145c5108e732ad630fc14e82bf1d12398c0bc84f915a20a5a27cc00d09e213e475a8ebf0ac232bc7358dd30e06380214bce63009a39cc006803d25a64e5417497e9232a412a0b4ce39002a06fc34286870c5250c4a3085db14423b5c6af8169010a144c81b4169801a288476b84fd007a1a1c3458169031606440c28de91d12380408282b110aa0efc1e582971cc517ee00686850bf612cc6cb942f1b1117ee00684fd007a1a143438d451a861b2c95241bf8d0e1df46178685037e357c71c8ec70cd23b520dfced70bf606fa565d7212dee015c02a80530d0e3b5c7318eb51d662b2a47dc8fb0af526be34286871a551e163c286850d1609dc82383b6829311240a447059d1200343c28685076e37a4b2f90732ced16e600687850d0a1a2caa081d1135e39442dc8de8862f1c1434286fd062e5fa45cb504b9ce6398c1918dd29bf31c1437e8315001a12ac3428e9b1ce63b5c728953b1bf141261d88276837f59943be8c2f037d15466508b950892343a1d3c00d09561ddc3c1877d0d0a1dbc15e83a71bf906fe00684ab0aa21a140df5047801a12ac37e868b057a5cf281eca4b141e111c54d50379daa3afc3358e389d4f0afc1da4e199c323a9a182c3052bd9357e686838b1abd40d63148094a0671c74af8502f950e2a4c3648a8aa05b46cc58283e90f9a64ca565c6b3159540a615c83ee9c6757147198292a04b166ca0f8e56a0472d148e18b389f532d1459d8613167d1a7638d871f0d3a596c3a84f359ade38cc17343e7892e12541f394e89e3f1c6cbe54ee196362d141fb8b228d3f1a7cac841e99dc207a479a81fb1f5107a60f481e71e3d3e0e7c183ec852b0fa4b1a8294a03f40bc1e5901e805300a400f802705b62aaa810c60d1901407615f999d04ed36ae3e783ee8bab1dac2ea4da789d6369a0ddcdab037600ca80dc7b12bba1f727b1cf6316013e3e7c78c089cfb1f3c73e4fd388ee2f4a70dcd2118320fdc63143c98792386c7e983cb2121399673282929f7f1c043a74e658d8a0a6a723cfed213e433485887031ebd181630281130b9d0f2670d83c9078e3efa35ec6bd1c8d383e7078e651f99405e4929442a027343480b8c109ec71ec43de8c60992b1ec43de8c949c2740546024dc78f0e18126e1c5990c090e7e3e7839e8633370c18c46cf806628e436749258ed61dc4301407780ee03844924d99977a36645ef4c958f7232522fcc5f926090c666e3831902e23d8a663ccc7208e13ec81e4cc789fe13e481f43939c26331c33383932025406617396ac80c71a1c0314e059c0a3ea27ecd4271fb1405e1fb8c5aa02b329c1fb8c4e9f1f33641fb8c5287273e3c1c990709fb30b643958b7b0e15395e2cd85d28bcb43742f28fd88e4b575415f87251cad404e9dd90b6a01f432486386672189402612c871305ed401e036806b082e35da6b9d16d1ae5356e6ad842119093b963ce8ee49313183c4c495390fbd0a0e316828312fe1ba4bd94ffb8e1e33fa04cc15701313fd62388ec1099d08de2c98651046d33163c98cc49fdf26345eb4fe592922dca7f1d41513450c3e2649147061e38aa7ebc0d525352dd65ba85688bbf177c2f48fd69fbb164c2c78cde9fab302c67483f718a93f2e7e58bd094330fcc1f6967914313f2e66e847718a53f2668f8cdd1f8719fc3988ad89f7b303c62c83f71a0535d63dd8d74851f1f34be786c109ce0a3a7d2c71517192e96a94950d29e22e926bac7bd1f49353e12d8ca4961f337c5878cf698f731ec6a784211ae93ede62c8ce10842340a7dac67d19853a7e33f8e9e902b0b4c23888149b830dcc1dc4227844e370411245d58ef217527d9cccd0842314a61ed8031879138636c84e09f4f1e343ec4fa58f623202659c7970f1a32ca7d1ce451a41330e3f583690f3e330a46ac78d11a93e868ec950c9f3f1ec4c9c4f99869e66e27c9c195017e050c11445e3a1ae43542f18fd49f23178c2ef8fe29f1b56449448bc29f171e9ccce429f86ce0a7a7c3c7251f0d3e263cc870c9f0f13243d397ca9413268c4d0994114113e0ebf383f28def1fac37b4c2f8eee30ba4bbc7a7098212a4cce84d50d8e25da311c7cd0db236b43114f818d8e094cb8044e189c25f3a7bec37307e53dee3c696032a193dde16f91609eeb1f0c1b592c29ee70d9ca8b4f6f86b65f12747c4711d1e25ea663ccc721751c0e06f87029edb3284688847117b134e637f8748987359043a743199b86371c7b74313863236cc1894c2f8ede1e143c18d38985330a430b860d187130a66148613185d3c7678e8cea942f0ab450b4f6b81ca0ab435446df8dbe1b74042484b848e5562091d5a108660b94091803283d741340f590e68d530bbc42586a89ed303fc8c640a585c202927b3c0d916c22d227b2c373076d3d862398c988aeb0e1c2ba82a385460c1401496ee9a5b184c3068d2c96ab2d54b0996be94371fc42968a1b2efd3d5e07c82fd15cd3c6e58d8b47088e2cba775cdcb1e35372677c8dc91dd5150e3cc83690a853d4eb22845f00853d3e8858fed0bca43fa075c0eb018d3d0e7a18fbd03de406a6c2d6371b0a5d72787d0af215a19a48144ef79e223c3c3348ef6815b46e4056486390c604b27a3d0c9221e1f5c8834f3b9e7643aa79fc0092b95371606e8dc49e7743943349038817b) (ReplayFast.packedGroup 6 0x550c96f4dd38dae62c26e6c733203536d62f2893326f503ae499883712425974339866f01d6493a6d9c2150b112ed61bb8bb49b5f292c54d844913bd36963dd93090cba164c9484d9787ae103a6c4c1870302405a6bbc1a932b92f3ebb096e109d9152e5e78bd285b70b6c79745458a9615143444d6b8f1a58126b4cc9f193a4dac64c4d61993e11245c94d5f8e2e3e9235ac6b5195535763638fa6956f2adc6ef4d5588d632aa6a9d0ef207607cc7ef4d458ee60faa6a1d40f19b108ce6728c0b14d2326c1198b8e9a5f111c6074d2b80125e72694c449189d32de94f95fb076d32d6390868a995f6074aac98010769324e6e78447189d2fd65128bf500652446330891098ff3f4c62a4c7b98b22f5c98e8d0098931c5c38a8ba0987f05cc8964c2f9f6e327a5e7cbc9177a10845ef4bb584ca0ed2422c67f2a2621125b4c47117ad2be622989e295ef5004afb84eb2a3e16945124ae78f6e430201fc19b0f2e0da422387f9007e263c37c998895cb11ec5e84acfa82a2652565cc991f66336237dd0bf18c1178e3d085e28bcb19fc39886fa8bc71f344ba45df8bc6177c2f24abd8b32636a55dc14518c52ade9db88d09563269c57c402983364612003c00700512aae00398d88e4b001c39245f9800e17e2554c007203129ce0038f569437001c50d4a5f800e36ca51bc0072bd528860038f26943b001c76142fd800e0bf250bc0071aa9284e0038f2a9413001cbbf49e1800e3cfa4ebc0071c3126be0038f248233001c08c454f800e153a486c0072dad242e0038d5291eb001c72a48b1800e568a17fc00705fd10b6003842c912b001c52f43a3800e0e8a441c0071be10c2e003830a90ff001c573461f800e187a430c00732a50c1e003830687b3001c1ec485d800e284a0a6c0070299215e0038ab090ab001c99c4853800e6092427c0071215212e0038aaa9067001c5544815800e481a3e1c00724691e6e00397a68147001c0514789800e5c623c2c00710b91e0e00399c88f03001c8cc477d800e5e023bbc0072ef1171600385c48edf001cb93475b800e5c72385c00713c1025e00380968e0b001cb55411f800e047a1ebc00707ad1c0e00396228dfb001ca6f46ef800e5602365c00729c504ae003812a8d53001c4eb4691800e28da04fc007013d045600381148d17001c8d14689800e1c2a343c0070f111a1625597248cf70b4c9bc466598f632d22fdc3f7159d16e64be8b728b6b28248be457b8cca15ea2c0c7010e91156e5eb847718b1150e39786c918dd14e66908c63019232a20ddd6310375142e23d8bde89f71c8416c804689f33734bcc44db9dd63c5a1f0cf7112de1f5c6ff43cdaaf632921d8c47918c50ea63d88bce874f407413842b5856a399218bcd771cf90be62238542857f195c9b142a58e66205214ec7331fe90a5e3ce83cc809b0d9c026427581b6215a12ec15d1d9906fe32c945e82e71c843c0411d8ef204720b8c78d1d9505a617c884a82af1f0c63f41378f86142a096c00914e504263db8da480bb00f4c39404d88ee3582023c7f3176900f63778b68802f1e6c65b401582e6213a008c717116100363cd8c92800f001c037806b002a18cc3ad8deb0bb65bdc02b8eb900a6004402a8047001a00f425586850d0e38047318eb51dae0a9424d86b315ee136ca9d88f52d0620cc0b78e88802b2b2c003c015001a001c0268ed709fa3b6c00b81d3038a074470f8db500ba022c3a38ebf0a72039cb728853121a15da00bc007002a063c00687770f061bf43ad943128c218cc3148ab329a63b7c2ed8eb51d7e4a0c0f280171c3e156c6fd8dd2809b00540c786850d0e0ea428b973f1ce655ac3ad8e8903a607140e88e9b1c3e3dac6da400790fe2af4763877d185e005400686850dfa1a1c3b780071dae357c02681d3038a07444058e1f1b6a3b6c02e8747112a3afc0088e010a72199c0258171135e470c2fd405d9b6a3a6c739858102d10136343877d185e1a1455e80071dae357c0068ec709f600f433d8de90b6a05dc4d7804d1b6a14e475f8edb0e8e39cc2c0831701ca0974700805d2ce22adc6b58d691aba53d442186910f7e0424960405d802a060437e86892ca60af420a9047074e56ec0ab8a46809b3b1c6f48177001a16d476b84fb0efa30bc00a803d0dfa071c0ea804d1c3e1d346fc81070f0a04b40578861143a0f840c08e632cce017455d95ba800f3b1c00a800d000e074c0e281d11c3e36d404581bf1d7e14e407396e510a6243409b41bf9d361d146248e73053a05a607286a8800f1b1c763877d185e003434286fd1bd216d40bb81691b6a3b6c3a087431d7e39cc29c80071a52220c1539575232e34ba0b4c77d185e0054b0781d51db620a438297f7002a1a14343918d2ad65d8ca9f4137801a13ec2bb404d802a07542dc8e9a802b00543428687205e0054b7b8ed6802b06fc0b4875b03160a5c342868b0d120afc0268015026a04fc0eb80331bf202bc13b404d8e8e3b6a00acdb5001a06fc0b4875b03160a5c76b84fd1c72005401e86850d1639cc2c083172d063a240bc81370566398c02692d3142e0ba48248e9a826f1d6c34286fd0d161a2413a8273026e0ec45234317801a12aca9d8316857f06fc0b4875b03160a5c71c813f206e003476b84fd002a12ac34286fd0e9a5554930953b1ca23a245728dae852f))) (q (ReplayFast.packedGroup 6 0xc414d90988197439418f81e5230e0aec160835f20f2403c0658693070e376c03845a9a3ee16b4bb185a8800f16b4bb1800723ee16a6314910b0757470c8108d0c800f0584bb18c4f000e16b418f81612ec61fbc62d8c61185e3174296871b0d1249cc233881d131a373c00483ab18be19fc3d985a92296315a2d4ca2d0f2e1f942c694cd06ca1a1c2d385a905b62e0c22497ef270d001e3cb81612ec61fbc62d8c611456289c62e91c3000e119c41296e10f5e315c9d68651285e294e9c1893d12fe2dcc8ae40078e3628b463085ad131a373c6bb8ea31706270c0039433290e2954cab8a529aef002438d8a2d0f2e0d943af89c3170611249c389951923244c4a48d7e901320243fd4bef889266f2463c731118d2e260048a530d0d09d613a833492b75dd425b99bc92b3314c62b938118a9231e3e0827d23cd21160b08ca8907331dc5f743c786d611a4169895312b2450c41c88c712b60cd47c983d482c3121c1e381612ec6638490c877b2ec264244f498d7035253fccae82c917c2336c6828c6319f234746908b9d18321c6428d87e90b261cc43c98844878f121cbb099090447148c2bf8bc30e3e551a0b0d2190ef21dec3b584873212058411194bf0352338c21d81d3111e55f45d84223890e6424bb198d70352088c11281113099058690c877b17120f1cb5e848710461d1cc8498d703526074cae8223044a1c240b092170aca00bc0418bce878f0f1cc8489e91db648643bd922f03925f1a5c4c3c7321227a48ef8eda878f635c18f848731c248643b588232ec264244f497630196264c6bb40cb881e3c347de80cb0ca20ca66068c5707ee33da065c31f081e43ac84e8eeb06520f1c3a18f5d01960d8c71882bb1e8e5c0483e8c17171209646484f0d863e422c85e832906423d2c85280cb0e8e0d8c718900e9dd743ac84e8321215d3b6e5ef8bd517a23b6c5eb4edf9c625bb276dc65126d53b5e3cf989e8bbf5b6c0e485de9dab106c4d14a1b8e421fc40038a1a9cab561cbb18fa295eb4b2465140ada07a02b2477c65b24cd2206390835b29d2091418a472da072071c78644b7941e003c60780ada572284c16b8a5a801f003c6028f1b18324ae47848c170f1a103456294392949003e0568f09180a306495c8443001e3034396976331ca2edc169840d158a1c545db91f70e42305ca2e89971f86305425b99612412537438482450e860c52396cc191e466142056cc191e1230141848c0b0b1e02b4c288b2b0036257460687b917f2018c60a44b98caa02ca056cc0b0b1e30641848f09180a4ae460b8dcf23865d8c78d819b0caa52d457a892f1812244c05d92ab2b21003e7848c0518324ae432880ad18261e54a069369131e3024495872d01765974ab9819b0ade003a056d2b9183219447158e551589003e32886351dae18543068c0b1daa24f433a80ad0c221e540078c12815b194431a8ed70c1a302c76a893d0cea08ac30a860b05d24da460480ad01763bda007cc0b0ca2164c31a82e90d1a38ac5628f310e2a45e449891b701c6240c4409725256e23bc054800f097138ae05d8e2a9dab47ec41a8f31281a02ec76a4ed7a71e19bc604893d017620d49c1940d18163b566098e2b899238aa766c58f0a364f5a765c8db134a32220f7d0431eaa07bc7f04c37833652949438c369d8f196491f4ec388862d6275fcd1518260fdc62e4073812e01ca75cd28729493ad664f8eef17253ace33f872f24ce146c38c9128955f07740f080f781ee08fa302c5990c0916d63cf858f0f7a0d9c2da4385870a4824a6e8aaf06ee4f3a6f7c0d50906040cb1881bb09ca37ba756cca1125a344274dc7ed0e3a212a377d4352a421f1c3774e1f9c3e17f4a2940b18d8e3e62052c0b1014913063d3803309823c7a69ccd390ac93a269be89788b87170c34340c181b603022adc55b1a0d157eb47855f0efa4652689c721000d2dc666b8d011a2633d433e8b7094230d7c5084e7d91a22cfa739c383035a4eba732c1c9245d398e26a8bc29cab4dac60b4e27aac640ca6f2c71d0f85355638a8ead0ff10c1610181f9086e389a07cc0f9060913d66f284791aa9030610283cf09ea03023eac3d30faa17b2728c14515cd2ebe5d7914893a7197c4e94e398caa0dac169914f0eae19540cd80b3252a263c46e87f712661ba49374e1f8dde4b2a70cc053266d38269d79133226d3806bb98aec9bdb11140334da9a432121c3bd845b2fad16d601e85b496bf1fac8ea4aad8dae1b04b1b9700940b187c7048a05027e37b21e2cccf16be16b41e28e1519b21c7432b860f0f221634aba8c091c022cdc5568c991ec20da4a7c8e9f13464e6466b4aad94c6116c55698ef19a22b946d44e018e3a55d460487910f761f9cc9e8c9906d23684c528cd096bf0f1466787bb19b233343d1980f171a334ccac86570886118422d8c0919321e4c77783691d1e2cdc5e88b5f04b6335a5afce9f0b16164c5af43c599b2333c6298a63101a032464c8aad19a2380466687910cba1eec3f38d27164a36841e083c515f6248490f4e01901a33640649257193137ee30680ea851f5f3c02b828e9b531eec32b88171346244c2c994211b5216ec11598f29bf353e4cc689a29b0b3614b1b82bb329d32de0b3811b196d37c62c78d738ca635ca6f5c5990d0d37a61678369088a310a6efc7b129f2) (q (ReplayFast.packedGroup 6 0x5852009cca128ba26544a48997114e263c96a8b8b05961edc5248a450fca4ae40048f1d1976332496f8ca307f61b1c009824d09610bf6b30816125aa357c95c800306d60b4c2248b8d173610845c791731ac22e5417cc78d00061edc00487ef28ba265c11b8fc317222e643e382098dfa02462cc83848003123c233966102c2000c0008be117be2f245be8d5f0f1a0daca8a40018002082404882e7a2e63852104d66102c23952048c0012cc20584001976301224c0c93e899b2b0e2b2ca2e880119d102466af80012cc205845c5835305960d44048997d193902460b08c99194e51744ca8949132e229c4c7878d00061edc5248a450fca123c233976303ca184c31687dd198a1b1c1fd820900120934652809100262bd464d424d8cfe1cc413e86cd12c20cd4420851d2de90006b30816100060004126827b174a263c495916f05cd09ee6548cdb1a0a4c0c943937a849b59840b0824d00050006b30816100060004126cd0f1a1a037c4c7916f02df4c0c65040df9abe55da000c4672cc20584001976300021f140028ba5173a3e8c6548d2119f20b2c2cc87b7241213ac304827b02864a9a002c7c5091e119c0b080032ec61fbc4ca898f22de4c0c6548c9d1932329ccaa99612412537414f8ca3049a1b1c104898b0dfa326a000d33d03ca00046548c99194e32945c58c9f1abe146ca2e867f0e620b2c8fe4001869e0dac98182d311b6236446e927d114e255c461883713360be43e08731263a09f44f683d50d8e0ac435d833502de135427b80df000a3a8400082fd119e15bc6e28387080e1f5c33c42fda60649f44cd8ba51c350be668e950d1a350b9e9818f3c85530094015802f00620b9c74d429b8d0e2e241bb86d48373207c3b5935c829f62bcc6941478c2619449bd892f1256247c49d98b71775000e001976318c601dc097c827175902fe9ab85230fde4774411932323ee0b0ca9882fd1f1901debb1812f0f5e1f1c03b88271c4e208c2338487239a110c05f8c4f0a96315c62f8c550cfe1634661846117f104be00197632c96318a065d839286502fe9fd882700ef000cbb18c6280075d8c3fa8003177a5d8c630976318b61fd42478bad31a61f143bc9233017e01dc0b0976318ae035494d8c4f18e21e3406a929b0012032c4ca898f1332247c4a4892b106e18b48a480ed0d8e4a6c0658997113e2e1c6428c49059e1b24641970122aa462c3a3834a817f01dc3fa81612ec602fcc69848f01aa48cc3bc87af25364b5c0a3812f189d051e6408c6d1a1a452463b8c86825f032c5c18c5b059e1c5c3c6812f06d20be40ca8c570c9208dc62c412f97fe2fec8a48c771801032e3c69387224e2e1205fc7f500065d8c5de40778fea000cbb198e51779000e0b09763000601dc05f9763189e5b8423385990f8e5d8c18f87e50fde0b4c4c68c6117f21e3400486fd06ca0e140a48c5f028e19fc39887150a3647f49b94077aec601dc0b080cb025e053c62b865126d631820a7cd29028f2e0c2068c52825f01dc065976318c2315ca8687b50c261944075899881db184c3288bbb12d219bc26a85190ade1592065c0032ec602feac38c5881235d849fd87c52ec61fbc29689cf043606e42b492cd0e821cec50b84e70d82092c44a4003aec6000c62a4077aec6316a003c6c927620fd44d84003a97e01dc00385a90b5a0584bb180030e8215fca6e914b012209fc6528d5b141a31aa048cc6d141a321a001c00700ee5b843e381612ec61fbc738800323863182001cde70e1e56a44ca891308ce16b434687ad0f2e000c79680cb0a4614bc04880bf0d0d02462c585b70966314a001c70f2b52266441b89951226176c34687970b5a079433c80912ffe000c35794dd110e13ac363973f0b1617dc1548695031e16ec2568fb100b24112001c5ad0d1a5ffca3096ed28621c3cad48999106e19e46f384670bb61eb43cb831f03ca0a6406580ed0ad60aa410b821b043a40c46d890411f6241147fc816f095a0434097800281db14bc34684df0bea158c3708b89115237f419f40cb9bce15942b485f50bf2034405fcb8906ca324ccde8c4e812302fc0488569042e1622048c68d0b5a148cc01809121e502fe2758db30c0101de18f80070d1a16a42d687ad0e1e1e5cbb18629075652fcad48997132a26644538913106e01dc3e2976101963cb433c8673017e14b4291980321e612cc634865118cd02fe233868d0b5a07942b285692c7a02fc10b821b043a40fc6638faf1fee12cc086814701da15dc484886f029e5a548494147a04e0cbc3a1982e81971f14bb187ef0ade1d0439d86790d825dcc11584e70aba158450b824b1c9a01fc4588221023e225203bc0070e1e52fcad4899512265d8c2d680770afe256203bc0070b521c3ca5f95a9133220dc4ca8913132e16b431487e500ee1622048c4b318da09fc6354077a97e5d8c1d585ad0d1a1eb411586790ce65d8c1d585ad0c5202441088215042e402c7f38e0b1eb254fc03b4091aec60eac2d686290cfa439404885691eb21464193832d12bd0246bb183ab0b5a18a48728de7297e19f418f81e513aa37d48058fe701222ad406582c3057242b419090988123043418f80832a7e0a648079099028e0c94195886d12be21dc31c80910345032e2d68629221243949498de7297e0c7cbb18ab501963a848568bcf0642) (ReplayFast.packedGroup 6 0x516c37f8a25051a091404f8e330d5a01643a1816f3212592c03b80132af2110c71e8fa30f6e3dea0b7c5650dfe15ac414880b1cce116c0ed84931bb2281c0ca8b01217a2d4c7de41578b325374357961b32aa1d0426985db00b33e7487b90ff1cfe3fb4278849b00b1053e009848f1fad04be99e814e816359840b080df0026000cbb1881f104647dc5d6877b0ef2119c8a4933d025e02c4686814f9a4233646538cf717be346c681871505a6146c6da40b1829e1e340a3836b088e12dc0b780b11db62f62058c157016105be6858b7109622a2c34c4147828e32820abc44307ea0fdc25b943f1cb612c43148e151e92668a0a7c4431952391468e8be101620fd4a1f8e1a81630dac97c80b1290104be0978d0f19f209ec5f0412f825e053c93e899b2a19053e0a7816f17b1053e0978edb2606051e64f8d690ca23272097cd0d025e051c9818bf717ca20e45f54147995a32e46658c77197d04be46e8933025e352c6c0937b1b1904be93e899b11ba24cc3fe94f10dd2333c4b48d3681bf103400940bf8dae60fa009c0bf104e004a05fc00127f602fa009c00126ae03445e187ef0ede1c7c919876d2ec605845548031049e004c06f8fad2a7e3a749918bcf124e0cda06fcd6f076a3cd40eb98fe8027058400980010afe4d5cbb1840f08ca4ae406f812f104a085c70a86291e6504be000923326ae03443f78bc30e3e2aa4018876f068235f400197630f8a02fc276881d0102058c1e440df8026000411187c502c211943f780010ede48cc9ab80d117861c7c554824f104a085c10d8ad10b8a0772009c00126ae03445e187ef0ede1c7c91980032ec647dcb7087c73212586c4138467043a0d04554824f0026119495c80df0b32217430185c715a1037e2078fa30a96373c4c69015194a09f48434013a6ae085c5e1857f00121bf42fc85891c29001634294768003001400988450026000406f8da91931037e09780df000636a45c58c9f1792209c38c87e90a360b2c9fd8823194a119c4b140df93d2209c8fb8bad02ad004e009814f0026106400280df028e055e296882705524fec411980d04364c64b2841478832395206fd97d002759840094091904e4732009c7eb0832001400080032ec62e7466d8d05059e1c6428d8d211f46037c009809119f21e4c60c813f02ae2f844b18d0f1a3a09ecbb084430412051a0abc1571a41037e690976308ce4f24b7080d501be33e2048d76308323e8c690851b173a1c6416787eb002633e40488be102af035406fc1471a1d02463f58b9d059e1c6428d976308323e8c0098cf9000634843db836b063e343c309865125823b2473a8e312b160d8a009c00323ee5b84c72859917c2258c68e828109d6537410e9950800b000c3fa81611abe00141b5801301221e3421080df02ae209423381bd2b0e05245be8b8d1726394c16982f8837b05245c7415781be000c002809108421e34009836b0fea357c0b087790f8e093423482d3337a256c2248f1d22922e3417c8b9281bf000c002809108421e34009836b0fea357c0b087e52ec6634cc72848f175a0354119876b0ef21f143a3986d2462382c2b5850917e214143fb918b110a26545b885cf298a3f747db4091802600140018cd9173611245d2898f22de4c0c5ef98d331ca1de467b914918ee340a009cd0d000600141b58d5f0fca1e3400998d331ca1de43e28b951a1633c48a4844901be2c2467e401380060dac5ec8b9508d22fba002c7f502c22e2c6538c991abe00040018ca128ba265c4538013193a5b84c7287c708ce2f241658157000a32943989484800b1f1cc7296e102c21fbc002888701224ae20abcc990ee216842cc8c9f19363f0c5068ca512ea328a009cc9928ba266441b898f125626544a4891f12261e3430980ed0c5a331464f86c7180a00248a491730b16326c2db93dd09566674651400180061fbc1a7966102c20004b7088252ec21dac3bc87af0026357c17e8c99194e328464e8ca528ba184c4ca898f133235ac48f8949125620dc36386c901da33146518c9f02ae1c6c353852d0c9a1a240de8d6e85fb004c00088250ef25b8400182fd19b22e6c67b8d0d08920b3c63b8ba51a06263c296864d22de254217ec00306d6004c6af80012cc205841a7878d084208cc17e832506422f62119c8250ef21dacbb096e101aa0d24b20994f1c0e055cb9a8e3124020e1cad692890b9e08ca192c00306d6004c6af8001104a1de4b70966102c2093417e832188d266f2126cd5f25aa2df476d82cf0a5a2c843264157904a1de43bd876b2ec25b84bb180d50692381c38482e11e725cd403f8e3127aa4a24113802f18ea173c4f58dce8027000441287af0ef21dac41197612dc259840b080032ec61fbc6548cdb1a1e348467c8d1d0c26004c5f080d5028e2eca009cb9d059e0d3c18f84690e6209f435b83c71a2e4c7438d86c70e9a1a9c4d795c5212e3c1417781568003123cb3081612ec61fbc0008443257236bc0098be1173a3e8c6548cdb1a1e348472a82ef05961c6409f87eb1a0a146c104814719f21f1c37e809114ae34742b485e50ade30ea104d195042e086c0ec409180120822009d661091e058400092b90012119c001976303ca1fbc6af92d505fa32646538b8b06a60b2c1a882eb194251744cb898f1256004c8b98d611f864dec6528c9d0122)))) (q (q (ReplayFast.packedGroup 6 0x5c04129839b024a174a028c71f0fde58740289219296601acc0b809f26ad01be000883f0f0101ae02894b3243201ac03793572d1e3e32037c05129662094385961d0fde5e6c3b7800106ea002417282e3085e00cc08a83b680d70004028837500121fbc51a876e80af015c706901e80af38147d540518f8e0144b0e8ae31c625bb48d5405180a22074a5580510f8e3854314857f103a1c7c38485570b12071ca5440559e9237fa028c45300a24c8a029cf291c290146000837531da260c38f80512b425e3c21f82b5303a32bc3849801017e0ed415d83630b0e58a42e6874880a3208c3f784370edd009629187ef26e2451c18786e70e49008e09f8df280433a4c337400180020154011871d04364472000c02101120002011ca6b004601540008021145a1ef453f8025141e0d9c3f3879f1b4261c453b40218046379c035805100a6015cadd802080af08245458055004a015a036d16b1025015e53f802300a2014c110900708ce08ac000872f314a29dc00086531bce15bca9540559536379c0118001101a20a409780511ebe01b4035806f082e015c02a805313722a4c50787b10f1a01dc516833107ee40147e8908f2186023c1e7810d1b1e068466297c310f101de507806d00d6105c02a8053200e3b9c233847f13f62634525406f8002008c4068de700ee030441480db018604bc0378a4b13722a4c24487b113f664e46c389a113be20d4a2e940d14c62a1ca43826f0e8a24e2037cde70046000440680c1105204bc1b9805500a62bbc5838105029a36ac3e78adf07ea01bc592971f0b322ae2082cde7000220344148b0715de01acb668105159904be035805100a60794add8d7a80df0e1c035805300de18c431985db027e39a437e4105857e0002061c0db0002014440680c110520dcc0118de700d6014c9938e810f5e1f3cb6690e901860c8206dc001101a0304414837300460144029846703fa2a6c99387af0f9e030e01180011bce15bc028805314fe26e45498a6f043e1e34309865704564fcc3384089811228b2060c077000228b4525808984da2a4a03bc05700464ea4028973480d3073472b4025986a55d2011c05100a6008c735802303ca01ac034823e804701ac0348023045607140128077042208fa03bc05700a2014c3968f9521d63f6c8718f510112036c082816b0bd255140614025804607140e3800100aa014402989b9035629fc53b8653213a3fac7ae8f111f3602240604023937206a452581ab032a5f84233802524fa26a40008de700ee2b549058adb025e008c888412f80aa195c9048abe80ef49f44d48055236201dc3298ac32412482c5744077a4fa26a446e893316d50096bf084670002379c02a805100a629dc0128077025e07dc84e8feb1eba413c0b688590e8e42ba0fbc1f7000104be03b80011bce201c9e39329025e07de3298a7e825f015c02a805100a642747f58f5d21fa413c83e816d01ba00ec12088592d4e42bc3a2910e80ef00043de826d06d610ac37c8a310ca63432012c46700ee00941368b0680ef29fc40c8653107500962338aef14862d4c32984890f56280a011c05700aa1d04361400180022a8a00fc4691c710006000801f05f1008610189b8803f209c00f802326a63864bb1802108ce123c54d8a4b141e26344fd4021a07a01ac02b8051044e582c2ef8a6e803f209c6f3856f00ae0144012935300423864966801e80430094009401f80d601a4010801f047e070c0fb8b3f1396272447e89ad137e26f438b86510c2606f2012cde70e8e01ac036845d004609ec20a8233004a1e1c097807726a65bc203bcde70e8e008c035845d046600943a0882729a6093403b412f8f0e1dec22e87ef00a2014c1d2831311fe0744110407784663854193948727ca497c03b812f15362a2c4fd8943150d0096036806b04f610543f78de71a5650fc1db94d3004a297c40e960b038a5f82012c0570042009402986010b5509ee02a80530f9212347be402380d601a411f80570042007c02892cd1372070c0fb40018fde0be46f3806b004601b4140800131c20dd4229873b0e8e1d0420a8d2b15f209ecb9e82d92f1e072cba4427b88a60dd4a1f806b00d208fc6f3802500a2014c036806f0a9a132c2a298bf060a26e2000c8271536379c3a08747050201ac034805700a2014c000922b31ae08fc96693530c020cac4de8b3f137e194413d400180d601a402b805124be4b34000823f137207dc53b819514fe283c53186551f12112c4ef432b80da01ac20a805100a60f84549432780aa0144a7443258e223b3217cc2f915450c865778acd0c262c1a17cd1f706424f9405882f913790c866f385db00d65b3402b80531e9d0bf62558ddd26e50be60288de700d6014cadd88d085031f24240828085530b2c7e1428d8eba164c40b91e5199d0a061bd932684f727244dd936b137d093602b80530ef6371a119c05700a24b3210dc45b1495082602b80552e8107de0288053040506f69af87fc82df06d44e741578f8234d2066cf3703ee07cc7904059a9ba145c90482b90f96623c02c8281030a02140ab856b2f7603344da415780b20a040c294dd0f96623c28b9209057216140424059a9ba1664b9f85f70b3216943bf858b0ee2537428b86c724120ae43e5988f00c62ddc2ed860b0d5e01e40c8818b031e055c2b2856b293a) (q (ReplayFast.packedGroup 6 0x62c0c2803105ae0df41f583ef06b61d1c3c4824512ce478418d91d71cd60c5c118866b1c7d08c67f58e5d04610c5e2ba833f163d06160c58191301e5134314882708c61fb40f180af021a061418b80c19ce6030465a43178f9e18242ae84e50efa125c18b4185b01e18a405780bb0f9e518439587ed0e9a0d6c5398185092e0e7c18b84e90d7d061673980c080870d14036980f08c61cacba788270e86010c31494612e7e06143e7819107d60d5c7a943eb85ae0df4c40831486af02bc05d980f0c521f3ca30810d06ae0fac3b9942887d7603c231872b0fda1a1c1f787a10d42492cae9957909510d5e08687cf0fda0c841a5831700660fbc3d08e73249659a488b84968087117c0214119892e40b2021d74f0e86209c1a2806d02320d5c1f58579301e118cbb383e12ff6071c02143ebb01e118c1f5857907c25fec7a997fb08c602d411f9767251602043b5877316061b822bcc7cf08c64a2cbb38773226a22421abc74106ad0faec778e0886af1e942c44119ad9e5d3c3a18741104e0d14036980f08c61cac08c9365285250ac3b587710ee61e84cc095d3092e0fac1de924b2af20c54254864d05ae087a08cd80f23825d3c03684630e561fb41ab81190af20604557457980da1fb4395974f301e47041ab811908c607721abc7430e82209c1a2806d08c60ba43fa87ed083263bc7048fd92d1e071c79990ab0af20d5c227d0c5218e19b48184357855a113c1ab88af11c90d162e2880d00da603c231872b0bba0b54a5d83c3068a39cc02380c1038e220494583e10ac62de21a2c46306b652ecabc82d50e5612541a291a9048a1796b4f94288bbb103403685c5101a1264b8a806d0b8a203424c980f08c63d9c43a8acb0b8e152c89f942908be43444d287a1081e373c97590bd1d7e0e3ca8245c5aea22c022c8c2d31f8509ae204826b1609161e0ac8ca488b31f3c4f0426783520b64023406daea2099c03685871a0d01b603685871a0501b6036864f285101b603686570f621164c9e83bf301e1cac6708c9f19de470c3c885cf081a17140318b6919a21ccc680993920364e7c4d289a319fe255c3d088312e0e4e143b385912b3e0e448fa406d8f620794c0785e50e66204c4d189a7129220dc2c38ce114e229d42ee91c30f224b7c20682b119a201b433985730ae2367a2f2c4590b8b173cc528bd684cf17142c787e908b264f4ba8980f0e561fb456085cf081a137c6918cdd1956470c3c885e504ce4cfc2db86510266243c67d867f0f664e7c42387cf1a320da4c168c1a84cf12ac2598d1904ce638a2f2c51b0f22470c2c785e51266245cc0489690b76065467d81250f9e05744f383de8bcb1e442c787e9130e1794328813319f619fc3d987cf021a23b43cd8369183517963c891c3240a4ee499f892f1a3212ac48987a11afe31143d98d1e89bf163c32984df16a248144978933134e177c5ef87b1238620c49dc8bda8bbf1ccc2388bb9194d137e64c8bd119b2298452e873309be1ec48e18791229a268c7f2806c8b8b1164c9e9751301e326c6768ac10b9e2f4c2388afb1266177c16b85e50b8a103466645e59582603c3f687a12c8e33345d3858b1fba0d2c3e7815d005e0f7a2efcc9b08e22bec49987ed0ede2824666852b0b8a2e9c3d0858b06963f722e7c2d506b612248b245c5863e11c42e2445988b2173a2eecce11992340a2e7d7510b9e629477a45cfb01e5d442e38b010b9e2d442068aca8b9f119c7eb8b608b8f315464d80c919d11716329851b16a2339464d8bd319d25d5c4d294f88b530f1466e44bb8f8e50ccc1580cb2dce12ec30499a531b5161e2ee94288aef51343d290c68acb139c10f4557830256ea2a6c0f51215151641389808a6765343b3847328e114c60ae94f28a4b5e6408643fb9f7e0feca92451d8e4232d41ad9405018114262c180768a0b195c316954324cd13ee23f928c80b313ac02c40e981d240ac0728ef889e31c0407a809e89bf1ccc6bc429b888a3a3a141c78d050501ae0358b368003000414d44d380022e22265c001143513060008a10896f00046f744b18002130216dc00105b512b60008bf48943000457b4493800230fa215c00109f506ee00081ba880f000475d43fb800236521f0c00120690f7e00086ce8247000409143d580021b7a04ac001012904660008118879f000475b43c7800222921d5c0010fc50bfe00082fe808f000402343a580020f7a0b9c00102e5028600080a0803b000400e4159800205621cdc0010c6d0e16000982086a70004299435180022ad21a5c00110ad0cd6000883e865f0004303432d80021a62195c00110950c9e0008832864300045524313800214c2182c001153d02e600080b885f300044e1412d800204b215ac00115110a06000872684f70004536424d80021282120c00114cd08ce0008a5a844f000452b42218002295210fc001149d086e0008a4c8413000452341fd800229020fbc001147d05b6000925a82d7000451e412f800228ea086c00114710416000869081b7000451a40c3800228ba060c0011449023e00085248113000450f4085800246ba019c001006501de000808480d71edc1fb945d132a25246648b3928ba26544a48cc51f5201aca2e89951292471436383f716824ec412f406b8b3251744ca8949238a1b1c662860b11720d9c1fb87930f4e) (ReplayFast.packedGroup 6 0x95e23c83bf1601095622d84f4837733c43318d10836f344423d847308f22f64650950118b505de14891170a620d3427480cf064104a62c68ace822b1cbc894926681cf06dc0dd40a981765d0c1de80a880771a3401d8ad12c7a2f0a054c35b05aa666a01dcced07da00ec22b82d919ba146c580837b275e0654c0489310e424d62046c195085500ee01d8caa80bf147c290882a80770fb402f83eb0f3a04543478129131e00ec01695ab1a9900ee094898f121e240402f81150d260fac12b868f00760da41f682e90f3a1a3428d840719da163ca7d89f502ee16dc29d80e7072a140c12a883d256e5a2c054808d2e8909560168b0a825333b41f5805f07da045466e851b12561a4c12a868f00760da4174879d0d1a19f43f4858f240a6024423819d033e0fcc09485e70bc2127419285b7122a244c481899529f6101c073968b16166272094c3f307d6017c1f6811519ba24acc04819f033a0da43ce867d0fd2163c423851b0d260954347803b05d21a3409483250b6e140448a891312062654a7d840701ce5a2c585884d11d620bc24e86b109b904a61f5805f06d20454347869319ba24ac902879d0cfa1fa42c7884707e663c428d868d0fa204a429d8903132e101c692412980be140c1f5836908321e741fc812902ee05f448c88bf237a0e621fcc6670c42619c49143f3805a0fb208ac11507d60da43ce867d0fd20fe41f9884687f30fb41f5894507f254146764407888e35521fcc3f9005a35321fcc4470ffd0fce66e892b00be146c3888ced0966005ca8289f131ba63c4006894d0a061784482853b01ce15ea1f6ccdd19da1c441f58b9f04b2005c68842c78cbe190a0d0c0592bed049e22b978880bf33b466e858f07d61e7433e87e90a3627cc444929d058e017c4a2894d09fe199c4958917301227d40bb808b024e0fb4494887b0c3a197c2f0962f03410fb607388fa82ef163c25989f502ee16da1f5cc3307d6309c2c7868d0c6a4ee41638b5d0d8e537462343eb9866470c60b43e19c2a195432c866487a7514c94f8bb0875f116c1d743d18b3e0e0c34343af8e3a4474026cd3b0099056e0ca815a809b0ebc676845b009a5c446f282df0e3a3384bd88ce30ca61464023852b0a5e06540d680332f6e58c2026cbd3075e33b4026993d08b6338c016871d19c21ccc6058ce9171e2ce45dc82cb08f6202c4d2876b0f424bac4538ce50cfa1c4cbd5949b15b2339c3638ccd0afe4c32026c3af1faa338c6768c0b19d23d8c5d58bd318aa31fc3c9873332720d9c80d8c2513463d2436388c3009a0f44cc78ce6875f338422d8ce3104e4aa4819928f23d21e2c6668c0b19d2315467287b706ce19f496086e4873f63342274353b0ae3332193c5230f850c3633085b48417194c3308b3e83cf4ff42398ec0828f10cc06d4005800a209c1a940c5805a004a002cca91942001464f9833189e329ca2e89951292051c3e388250fde14d48b98c9b0c2e33146028327061a1c6c4494005b066313c5248a45194e51744cc8837131e21f449589951292230c4cb89030f1a051c3e3882508ce0e7c3f7831f0a361954a1793550c7e326c2c587670332042406281e715ce301437e837906ee00149c7856f080e034c25640058c1619b400240c58f6e19d433985730ae2182c301814304160f4c06283f928c5051e0a38c9c873f051c64e98e5165d0c362d0999509a5051e65385db0a6a32840a3861328ba2654c19891f1292053c6278b2f198a26ac602830d19350d4e1a98ca9103e1daccb943538fea2ebc6538ca9075e053c1cf878d06a50f063c6936b1d16194459f43af873e053c2ed853519822cc465e86591ad10e7e8fb8c9c86a73a2c597430d827e166c004888f2b624a04119830d06a60ddc13487c7073e0ee215fc629057d0e7e7188edf0d5247221a2c7910f7a1f9c6d083c116490c5e2c9865d1d3d0bfe8a58cfa84c32d142398ca682d71b5416d816a815f00ac01380af0411061e670937b1ab106161ed8b0482b752d431f851b199904562c78cec816b60d40ef406d830e4a0a021c115023e0762016c02d301e3852016c34500da603c231872b008600b40c2815b02aa0bfc2ab915308be5d9c3a391c1062e02ec05a80af2ba60d5c16b831504c214221abc5a300650c5e23181e285ff0554395874d06b60f3c3f6872b0f1261aa118c0d925c22d220c2c02d008601b439581850e9a08c4143c181250508c65e2980f08c60f820c2c02d00da603c2318583030a5d441f04185aff62962016c46322a6010c1a2806d08c61cac3f68827005a0d7cac481850a9a0a1c24b82311fb10a1e14394e884630d7c73982ff2f110616231826b00fe01eca14876b0ee62862016c06d068a010c0c282312852209cc0784630ed61dcc00487a1073e0c5c1f983ed2f0a0d5c1d783e103ba452c01691ca873f209cc07846331de38240e3892507c10c5e18b882708c61cac3f6849705aa0d6c18a95890abe22042f2423180da0d144138463078608c21abd5511ed2562219fc37b0d960fbc12280c28463118c395845f25165d9c3b5877304620fb41f78497077a4c3a118c7a504610c5e413846330ae02ec4389229102a1dac3b9849707da1e945f38231875e078a0c2d80f030a5184314943115661f3c231992125150616c0786290f9e176ca2683bf08c61cac3f689e50322))) (q (ReplayFast.packedGroup 6 0xc84363828280b301645a080b7168e2d143c6871b002e1e9c2b7815f167a47dc2bf8741166e0bf43524059816e15bc0af8b470c162cf4a0689951332252441b866f0ca22cec5a2805907e62d0a05bcb4704be1b1c05b8b410f2a50344ca894905f2159459d42f9968e02dc5a0940d132a2524387825f0d8e182c5a28d6b07e61edc5a183eb164502de12f86c702be2d1c17c860b167a005c36b8b4516860a0c3d98b3b1ad6189c38a871707aa2cdc58680b7079e0cf212fc7ef05f2005c1e08b3b0b32189c3e3825f16821e9c38d93710d4a62243a685c907460f3c7418a7a84bf2d1c1e08b3b168a182ca06899512920fcc12f43c1968e2d14190c15f167a005c14183c1166e4dc45a0940d0d9226545a1891f04865dca17cc15f167a005c03e80810c4a144c28b832116762cfc5a28b4105f24f4c5e28b43168e1b2414142f9802e2d14040807d06422d043c78b3f02be2cf43128b3b0ca2143c28b80831692522c5a3802d317209e499942d789561a52145c59910b9057e8b9801680371ee400d401785f22cdc59c849d09662d045a2801716760a2c3d98682802f057c17c8b37167e005c5a38b4528ba263c495937b05ae2cf2145cb45167e005c17c8b37168e51744ca894916724b7c363815f093a12cc5a084ab20461f94a6e8b4305ae667433f8b3d0012163ca0a8b1a82bf127425582f9166e2cfc00b8b47168a51744ca894920462ce43cb8b490b8a1ec459d954b0fba168c59e83f50fe22ddc2d0912f16864b3c0da821f08ce08c443a89f70516057a24ec2f9166e005c5a38b4528ba2654489902316721e5c2db858b0b1e2d2a1d0c7b51d8a505200bcb3f002e1e841d0997316910e864068b3905f22cdc00b8b450f2208e459e936524822cbc43a914b16360da42f18b3b1686163432b8e9e84731ec42c78681174d005e00b92411635005e59f8b41005a2c3417c8b37167208e412c894d002e245c59e938122962cea17cc3a12c3e0be21d0c3a116722cf42c78b3f05f214d44db89b3168a408c3c8849d1692082c3d88d73004245b42dc449d968a014458d87c70f22163c3f4961d296620945918ee11622119c1b3980b2c362d0a1d0cb3f167a2cec3288b3905f22d143c88523196a2c3424e805116360e844138b4709ea524a1d0c0510a461c7c3f98a1d23ba260c26a86c71dc20e8217ccb3f0a6a2ce44db89b3165e149c17c8b3b0c1a12fc5a38797168a1ed416b8b3d0ca2294c9d645658c5a2d1225fcb3b0b1a209c5a287b508422c8c2a288211622119c8f49913278e110c58d8fb516810be629396192eee2cbc59c8b45097e149cc198b3f0a4e2d1459e8b390f8e1c7c7548b2f168e1e5c88a881f08ce392c004837305f22c344ff8149132a1d7c648452796722d242938565168e452c59e858f0416503c5a245659692452c38f8b2f167e2cf4aba8b1b168a1e7c1b487b10649149e59c8b3f167618345a486570f761c7c24e85270aca2d1c3cb93f30b8631f4c29866e893b2cec5a48b3f167a398c24e456596922cfc32b87bb0e3e2cbc59c852710ea17744d18afd24ce2c445a183051442159488b45dd968a10843c88b3f0cae1eec2c6891f12924e6490f924516861b2474f8b4106d21e84a8e85bc89b3072422042d7968a14b416b964b2502389c41387c916722ca426c42d78a5a2d148b9864b16720b5c88a8b23084206d459742d7967206d42338195168e1fc459784211646122c3e4896b161a392c50982d713c2169c10f45cb932a268c9f845c5968a176c2d6860f2931170e4878913223e26549f8437d86fa665a285c50b1a450e56839906b072a42e22dacf851efe0c8c78c43118e42011a093c1270b6a0b6426d8311008d16d60e384da8af73e6c1c890c88af35fd423f95c48aeb5fb42e585c289b70b64ba441f39e2e372c78a81f309b515ce5a09197168d14ce7f6905311a207c425a90ec8a5f1fbc344452187ae126218dc721063513fe13e8cd685ef0f3ccdc42f3859e480c17980ab27262142055d20301560bda27ac9951292266432887b50c26331407544f1a4de4a1ca5c44e9859e112432a819b2302201421489330eb226644ff44dd83361954a8684ada302263c4958804895320644d0914315f624cc29944a18f76164c8b6898f0ffa1b8c37493cc893b18343dd865322e2369448e86f12f6511e693389a7106e19cc33787b9082f1e344d189a1129220d4a2e8b728163207c3e280b0861f148c9b89147061e1c9218ac41724c20af418a446388ca4ae4870445fa5f64022219cb3d18b20514677439b80120f5c7b240fb81f60e6a133c45704cd101e3f58f748153640c05443f988d630da1d0c7b50741048e217812287470e8c70843218f4e0c82180c70106010e5e3c9839682ef12240bb43f38f1e49c2057c45d015d01ce051807287db1fbc37743eb80b212820c7c18f1b11005e388801687a31c1c27843cb8fe60f4209bc7e9026d0e863c88988869b16744bb4123886e048a192c7e91b410a56b18971105290c8626383d533390c1e707830682cb1dcc1d0415f8ed6351208dc15f02ca169408d885c86271ec42388fa132710c1e84a8e0f1fb60f2c85e424b84961af20e1c11f03850c06180887e81bb03748d2416d858605b212bc30706265f7a12ac4f508a61fcc12a825716922d1c58d847716220b7c3b7806b1689) (q (ReplayFast.packedGroup 6 0x1424131816284971fcc22c8375087e46d40c2824584a2058e0d8810c823f1fcc091870306ea10fc8da80e7043a12649728689048a31440b1811f1a5505fe35c81238246002405c82df0932039ca3d82e305ca0434384817f035a00cc283825e82ff51ec1ba817f03eb07140fa89ea82ff51ec0738123001202e4972817e83eb0af41db4189905207d20bfc04105be0f440fc4123824662aa072c0e506a9054e1ba810101ea3dda091c12300a600243808c788247002405c870101ce600420a82c50e9655d441440e786ea002403f807905f205fc17282e30172036c08687cb04aa054c0738d2b1eee54942e682b30312168c09140e786ea002406d87cb01720b7c16c80e706260ed412582fc86271f2c03c807f001254f47d682fdaa4a17342d1425586ea00240bf80db0f960b9417180b905be0b6417c807900fe0954a3d82b32a7a3eb4a9285cd035a0d5a12ac17f05be002405c849882ff0be403c807f01020dd400487f3236a10fc17e817f04aa0c4c24c82350f9e06144f1833f15da072c3819749294e46b2189c37500124e8c2bc979c84ab1ae41ba808100f205fc12a82fd093246d20bfc375087e46d403a817f13c50bf61ba82f900fe08743f997111a56047c09c83b7031a060c12283470e060d6c2a381e2848b1584300411fae220dd421f91b500121fcc19d82452316529c3e58273023e147217cc73b0583002463c42b38272278a150c96d19de194c67d421d86ea144c10e83b70776064415e825f8b0a01da12ac2351b5508760c58513027e18ca0b1c2b705660ed207ac2c114f9014e1ba83b5090611fc24386b9225a014c07a8fbf057654c2029c1a906ea121c241847f225a0ed402980f91cf2077a029c9db0352278c09c8375287e002423f821d042a058c09785fd00a508761ba83b50af2079472340f593b61ae417282e300661c044f1813903520dd4a1f83b50906092c8588579070e11fc24381e50fe6106487080f5042e087412f825510fe5bfc2be85a30c56025212fc0e505de2e0c2268e4f11c2375cb6a42559e163bec7788ef316ce3c1a125c1012bd908d6204840b00ed05ee2c78653064a3a7c14e87bb1a362f7c67b817782ee14c488b82dd05c20dfc541416b8ca633a464d87b102d633ac3c691ef02f63c74223841d18162734a508ccd0e1e0884672417b8f1a522c66f8313065e2f4a0b5c02d171e1ec4329816b17a611c414d913106a6302a0b5c02d171e0b3c3d8865302d6302c3c9836900ba0cbc7ee416b805a2e3c3f4985704b633347598ce681533d8c58085c7314a3bd4aa585390b1e194c0548ca7189e2924522879123860d148b68df100422d442dc40a980b231844ae846d0f3e2d446e7985719b101662c7865322da25f448787912386108459292df064a16ec158836906de567a003c0411a1a3854003805922e633f4650871d239a62e488e88271822110c6888efd0f260da43d891f517b20cbc678831704b6342a02cc05926ca33f202ccd0d071618d41d740078082385468680591052001c0d480411c2a343402c8829000e343c0548bd905be624cbe4840f20264332054cd110f1a1ec439980a918b6344490989a1106a1e349b9887319a502a623f93a306f633c4a7381a9243a5f445ca84430e121c5cb6e8e612c19001e003917319f9001e77e8d111a1e1e340038cd316564dcc678898f065e447c5ec8f6d1f3d001ec428efd1a1e3444650816b17b212243d88d091942343c3c680a9172a11249c390e1132a11944a4813f06e65efc0038d0a82d7361c2068b9480b33434687878d1c2a1fbcac3816100b233c4c7287c72ec6037c6508c5b06d62f6423482d319fa343c669814910121c549b98b951e12265c39086fd1f860de41bb816b1a1501666868e1502c23284ac38cfd1a1e1e342c987b50026000c0a7836b17b20bb44048d09065a3c22020c24b101a01640af8b3d002e26dc4d98b3f041601043f687a30e3a473401698b9223a2c6c22d8b450f262cbc43a87b106d201742c5859324422cec0e981d70f9e413c77b91070b12180c0bd80e30c321d1c3a083d905424952020c24b101a20a45a3824b02be2cf41058b3f101a016400b8b450f1a1ec49fa940f0b962cec2c58949046a2cdc8f289cd24ce2ee45a1873332aa4824a6e86db09c6369c2758b1116821b1c1ae92270ae629441f880411646094c7708255076508d6a2393e3046a2b4499188d323ba130c16192270dc1092e5a4809d802e02740488b46846b3b8405bc40f219902763f78059002e02dc59d85990f8e5b842ff846709ca2d143c6809d0e161bf42698b2f06ca344c0a48b0c813b1fd400b80b7167616643e396e123ee016430185ff09ca02745a28467163601ac591961d0916392a04ec46700b22cfc3f7857f0ede0cdc9ab875b1bea0d0c04e8e9d089e134c1258ee1046a392a05bcb3f02be2cf405b8b4480b32cfc5a2815f04be2d1c59e80591692082c30589b713661e343d893f508f2172c59d8b4312923574a6e425f802e097cbaf84430e3a00b4c5c845b161a2c6c59782cf002e15fcc4298ff24ba2d0405384ab08be44f212fc15f167a01645a4820b0fd2005c59b851b168a1ec401698b916b22c3458d845b0e321e4c597887505360da41678b1100ba1d8c2c98b3b244e04545a14059802e02440af8b3d168e2d1402c8b3b016f) (ReplayFast.packedGroup 6 0x53e42398285171501a607480f5005a01043d887930fba332430581c10f46273c0348b5881d303d401680410cb61ec43c98eb5019e07043d18b59088624b45248a4517160a143ee860b0c3618643098c9d0b32510c92981d71e5216243a38f0f01d2635418f847b092e3cea142c65b0f6226144be92eb223e5db4a6894f924ce313c5e48ca5020255ecc488b328383326c7778b8e8203196ca7c926708e608c4c5d8ca481eb0e1c07a936508b6591401a40f58082196c31a83af019f1ec43c98b2523860c941c680f50de23af201ac2c119fe340c0678c9f19fa00d468387b10202070467782a10c260ab436386c9055e0a146808bd70ece1f3435f873309aa4842156c7932bd2526a142c7b10fce1b241578d0117ae1f34399881313466634433804d0b161e8c36541c18f6233f442a804d02161b1c36494dd1a01042eab8949a8203340c01a8d0719fe19f40678c9f1f7a3164c238d010202042c363869682175374677410186ce1ec467e87e70f26184c662897f12e216341d7403599fe0ba468180cf193e4aa47de8c5906ce1edc08086c9006a1f146804101904e0964389899d15ba110c8e1922519c1033e16082e919fa33fcab380cf02163ef43e480352806200a01accff1a061b1c3648d01006a25945e286c1020223a2085ccff088a0da4500899d069e1b1c01a40cf8e2619f4681879314ea111416783690fd6106477a8d07019e1ec4157949b050a26740e08945129e4bac15683ff108e22844c2810b24064b7c3ec861910850abe36386c9055d0b060168b9283071fa40c141a7aad640a4370403b80763462067c7b1088a0da48fa8bd6814b069c06780a4857b096c5cc42bb865e2e4215bc32f19390ace22d8ca6855f55ec68042ab88ce5f32130cc1719ee329c1308c8a84e7348c9228cfa84c76294020425f929222e48e297f1072d0956746890684a3328c0648c5c848b329c630847d1a3508763da859330920b1a103c7b50f260da44e942038576397a0fcc2cb05a62e2a09bc367026d07d60168b9b05960b3c5ef8e7b194d01163fd87fd0eae1d643758045085107ce002849083db00145e4419386ee5e6413283b5056e34aa0c1c36b08d6060a0c8d6e11939060e2c99055058e164cc1d417f891e152a0b4c453038a054a0b1ce6513a905860d4804082a70dd45e0413da0063d340fd8fce82733d2c86482071f99048eb47973709b50486818900103da432208fd0012eaa432207fc5f708b103e68e187910f62194c192858f164a0d948b683f5076e243c0c940f58f261ec43f386530b1e2ee405c8fe281cf163474f40b98ec61d9402e40a1814e402204ad63b22c64b32042c0d107bd020e30595b080f72f8c905807b17ba2f6432b865317aa2ddc5eb407d80f6482c5ee8bd90cae018c5ea407ba9f22f7a03ad14311f257245f0802d16f9014e01883750012014c3a8807500f6020c03e813d0776510c2e8809500a22a3a041c03101cd01ee018807b01cd01f601897c480f700c403a808306ea014c3a8807b010a01f4201809480fb00c403a80530ea20024370851100f9021601880530ea21c6c96383d481070dd401880530ea201ec4c1808480f7020c03d80a1112d02161ba8415287d01d603a813f0109028603b83851d4d01d60298ed106ea00c47df91b50ea200243f983b7112e064403b96c700e90216029837500621d4404283b703225cfa042c18b2e7d014e02980312912028203ed489012a4f4470a405380a60dd4c7680850775014e1ba83bb00a610fc16f80f903b1014e1ba83bb076e03d4018800900a6502c8da97bd303a0d8c2c0816900fa5784351841515da02e404a862f03fa175a073d4891c29021607c81e280eb0f5cb76405386ea0edc01881a9291201d425a8e7c8063039c01c8031010a087435c98ab02a602541fd805281cf00c4042821d012a03fcadd918d0565036e55d8cf8809339ac00b40398e760b04018c0310f920dd401c881d28f601240e28bc0809300c401c881d236a1f241ba98ed001240cc0428161196e0f440fc80408073638401c821d00923ca4050c13f1c2901261ba98ed0092390404280310f9232dc01c8051043a0edca9f80a115c232d4b6285d501cd028601887c906ea0edcc0b803900a228ca024c08500621f2465b803906ea63b421f83d10406010201cc0310f920dd4c8a8bc1027256ea018c37531da0144042821d00121fcc343803103ee07f48da9753090e32dc08f8e41103e02f42d683870e8e1d0450b855d1baa04fca1f8049287a3744020831903e625bc1558dff055e140c01c40318fe600241ba86870142638401840a18b4e207cc0880a10e76191429740318fe600241ba8687010a036c38087210e361cec21f9753024216ac018812304e634aa091c085196e0dd4c768e41043a07d4073d10b11a21cd206dc08500121fcc06d80e703062432073c0db0fe63da4412854d1cd6027206dc7f300120dd4343808513c6045c2d597df094a14bcc7683d12e69021610e83750012039c028990910ba1f1c06d812f2ea6047c091808513c64a7c0b182510a5d058e073873b23ed0216c0b82bd2a7e50f40428a3282470dd400483b5179a091208fc375001232d4061826517da5e62073c58505f205fc0b1811f043a0dd4091843f01ce4b94128c55d0c01058e1ba8123087e039c3f984590496))))) (q (q (q (ReplayFast.packedGroup 6 0x2f2464d87a316b2021c2cc844306ca3b9465193e32262326204ec10b005a021407a87931dfa3bd47148653019e171c3d18b59088604cc3058613013a510c09280b91bb253e477189a3202a3dcc62740b982163bf404280f51dea194c06785c716b204cc30587a30c260274a2181cd0b32494c03480b9055653e205cc1330c16042c77e808501ea3bd432980cf0b8e1e8c309809d288604949e884ab0b322d64221802d1c521ec40348793070e26944d192eb1172252489e82510e464f8c12f8c53189e1c641b482cf01722b6410e83988267042c77e808501ea3bd432980cf0b8e2d64221802d1c521ec40348793070e04cc2338b1516c204dc1fe83f7202a0da416781b9134a268c4d0894922861f6421486c7033e087444f82cf005a0e1c0348d8523c2317433e82590e262b64179421d8fce1bb439792c318be164c0ac83288373042c09b901506d20fdc0428efd005a38a407a8ef50ca604cc5b084670f6201a43c983871772499c3768c5f1b0a05646c18c5718ba4b042c983c51d2a0a5a09bc08502163bf40168e2901ea3bd4329813316c2119c06785c716b2110c3d887e700d21e4c1c387dd12fe25f445b911f1772499c3768d85026e0da4064806518ba360c62f413780d2313c6528937026205646c1949082671ec43c994f91dc6268c80a946a8217021407a80690f260e1c92b845b327a0ebc70a843d2386042c32980ce82172f5c2ad8fbd1b9904068e195be810f1f3c6f54085805a03d41c380690f261fb46838b01173e64f46558369059e11140808cfb0f9e021429a810b1a3200ec12c87130b5a1e8c2cc868713ee0dfc0478559095612f489e894b069625144a783ff010e45bc45088bf015610a41ce884d033a218a085cb010f9e042c3948d110fda1e846e98d1f0f6604cc676859913ee3e1a099c7e91b35021666e8085005a2e7c66e87191a2203d46838b01020233ec3e7806902ba64f46558445059e0da4355838703ca1e4c3f68d19007609643d18b590b321814124860b0c4a189c7dd8dbd073a22d456489c71ef222f40538bfd026610140e98837111a19da042c387005a2c040808cfb0f9e042c5cf8069327a32ac3d08aad1a3e1ecc38c80f51a0e146c58087cf00d2057422283690fd21e4c3f6832f17c60aa4b3e88db11660654ae4858b08ce1a1c4fb822906fe0212085c67d0cfe34646e98d1e820301a4580993d19560da407a8d071a2200b43c983870f6a040466e92c10cfa042a080c0f51a0e164c3da8069160264f4655802d173e34441c387ed0a4615fc3b78ad10956040414b810b8cfe346468f87cd1ba504062c986510f6a184c1b487e90f2623b43b48847124249f44be924f177657240a184d508ce1f742b383f506820fa207ad8a500d1027664e80c918ad01a60348e1522e601a470a925701ea110c04e8069167e3ab467e40f580d2107a04ec06901223852034c06901220272074c4bd0ab1027604e8069070e209c0748ce1006a1e848bf935d0886116c64f8c2f0fd60da42a288210bc62f5c2338d01099e236476b8b6281d301a406cc827175d0276034809d2c323d2204ec09d0fd218d40348793005a03640268b8f19360da416784452972236446e8933043a586466f40d980d2209c38e809d070e1fb406c967b081e1e949d985451042027c1ee8dfe81b301a4413809d01b206e42c78827005a19543f4879301d218ec49780f52772040462e8b8322fe37a422d8c4e82030fdc12a40f598a62b2c3db845b0b5e4a3c66a40e98dea146c8fb8c53026e333a06cc069104e024a04ec09d00d3036492b936500d20e1c6838899007503660168069169201a465580d9153a1e8c5cf844506d21fac16785bf0f260e1c3f694b911b6236446e92eb12660874a528cfb19ba16643e789f70d0e3e1c1bf8d19011e44f4255855881b301a45cf8cab088a0da41678ced1886341c0348ced30e201a45cf8cab088a0da41678195036606bc21488d901b232ac1b48b9f059e111421488d9129222e446d92eb238616fc1c387cd01d2374c68c8803116a019489e87d30b66106a074c5bf0f9a119c118957b05221b1c3a9827307ea0df455340d986d21fac68f8ed705fd01a63c987b10082196c03483f701ea00b4074844301b20da47778473125a2e4ca7c992f1342162c8a18425032a192206cc04100d20fdc07a802d01d2110c32d8793070e313c5c5828502160404651825905823274309862d07e61b1c652957b0512036424b827920ed0b063d1865b0f621fb42cc87cf0d0e0d9477294d124ce359c5e44101808201a407a802d02161e8c5c58285148a29241fb8c4f07fe0ff432d87b10fce1e4c1c387ed020226944d0890323f645cc75a81c10b321f3c4fb93e30d0e2ab478f8c9906fe3294255851b26aa1c64258867f0e5e257c29d85410b2e165404382cd0ae247e20e0cc9d0c5a4dec36393710b51042e020806901ea00b45c5828507ee313c32d87b10fce0e1c0e080cf25be3ad4363810b0e461e8408091e1134658dcc9a8ca50582452c64e42c18b7a0e3476b410b8d8e313c32d914b194632743648ca52af61f3416040e98cb61ec45ac81c1019e3ad4cac96450ed6452c0748c4f193a2e2c651810b0d921b1c652957b058303646fc40e98cb61ec4777847317222e5ca7c858d1da901a6020865b005a03d4034897d223e) (q (ReplayFast.packedGroup 6 0xb401e8b9b1a1a0e1c68a827904b2586467b8f490cb241ea042c07f00ba010401e80850122348a042d25716b2329c22181c9125a273c681405d80fe00b401e8b9b1a1a07d4c52823b1a0602940628d2300ba495c5ac8ca70886074c1b4829d17be021468d825b18c20276236975b228a2502042c02d007a2e6c5468a910cfe1cbc93389a523a234549b78d5719b1017601e80c51a466294681802d17363434674879f010a0da4222805d1a3602745ef80e508da05ec63040e59036096c630409d807a629468180c51a4633a4042802d173611141b48d0d014a0a72042c03d1a1a329c15981a9327a62546308e8517bd017601e80c51a461ee4c528d031a1a33a42c7879f005a02941b4805c80ff00b401e807f013a00f40728d1b01ce33dc3df80850f4600b4686807f314a340c05281f517362a34548872f24ae2d649848ca7088626848e88369053664948fd91431a2a2f7c630937b08521c8c66c8195098a1324b16828081cf00f40728d1b010a00b4686807f314a340c0528b9b018a495c6918b59194e1ee439784431d1e64945ef832f18c10396042803d005a343403f98a51a06029404892571a462d64653844306d20a745ef80e524663362072c03d00fe02140488d2324ae329c1b4802d1a1a629468180a516b2110c14e8bdf0a36039467b89691266096c4fe8c6081cb00f403f80850f4600b468698a51a0602945cd83870fda166406787cb1a2a0924068c25920f9033e3e58dd2810b00f403f98a51a063434674802d014a3b4c042858f0f3e07d45cd80131a46034466c80cf0a361c649028b51032a06a46478ca7101e0da422286f681a300b400987ed15a24d5c5e1857f1d2e0344b1e85890f422264b97834b0151033e01680131a4662946818d0d19b22d44233915b044a035426f40a58ca602760098d22810b343467b8651011d01fe01e8d0d008201fc042914b22e6023e3148f49220d021632c914b19ed01fe020802d007a2e6c68683871a061954047809d194e2d6404287a11a2a096486f907d04ee09e4b0b95a100fe05042bd4085807a01046818085011e02745ac8ce91a1a19544388cd9310624cc4d390331a460c345a89267048a142a04ec08f007a343432a802d1736111486f408f807a343432a802d17360e1c3f6844305660da4167819b1bd252e42788ce911b2237428d87a31266336431e830f0b161d5c0998d14810b00f40208d03007a343432a904e80fb195432d8d0680d306ec32c865b19f5019ec6b8012807b00d40628068806b00b404287b101ea01a43c9838702160274033807d006a2e2c64f8653019e326c047803d1946096c6529267134626844a491fb0fb21f740e086c707ea4784b1b8eec807b00f4156408f8c260ada01ec6c70d920f3201ac02d006a03d45c9836900d2027403380e50b260aea01ac08500fa02740858069006a00f432980cf02d500f601a8369010a01f4033809d01ea01a43c98ce104b6340401e82a101ce33ba01ec069013a0cbc033403580fa01a404e8067091200b404280f50f260e1c01e803504b63404047832f19dd023e28286c71b0a478201ec7a306d2021403e8069013a019c244831f005a0e1c01e80e50b161d8c2c98115014a36143d185d7026a5ed4c718cd5011e1562052c0a5026d045632982cf0fce146c38c832f04b6045467a40a58f461fb426484bd19e602941a54137865e0f12072c07d010a194c3d8879300b902e63f3911f2892211a01ec653088a0da43d887e70f2602e4409803d04b216b422282cf06d21e4c2c585970b2a04cc44e88d9127e402499d8429011604dc89e894b129e0ff41ff88bf01ca0e7443188ac826f16b42558b571ad904ce12c88f311720d6205cc67d134625cc772407d80d201d60f2800680cf042c01680850f62019c5ca8ca11bda2f62033c067013a042c04287b101ea01f403a8c9f0bbe2f2203ed93900f901d61b48067010a027401680f5070e01a43c98b6908e2194c0678bb916fa2f4c4fc92670de61b8c376844517ba47343e68dd317b601d448e897f01721b1c3a0862d04822f5205cd4dd2f9e090c5ea407584b21ec43f38793128e226c45b89712936480c032839d0b2e1b4c368817480cf042c016808501ea26848a1807500ce194c64f8bd708e202e203acb9519423db4ae440678216021407a806700ea2da464f407580ce02144d091fb1346252401687b10f26033c03a836908e22df45e982cf088a04cc5ea937b0b2618b41e2841b0d8e4dc45ed41338f4600b45be89a31292269404e80850f621e4c1c387cf0b323b945ed8dd327c62f745e8867f0e5e355a03ac085134625244d2809d021600b43d88793070e1fb45c58bc919361ccc0fc87a316b2110c03a87cf010e16641b28ee51946374c9f18ca519321c647e140758216326c5ac8443005a2e2c5248085134247ec4d18949134a227c97587b10f2632740e086131b4a4dec3168ca30fba13dc0994067810a26848a191fb134625244d2889f25d6042c01687b101ea1e4c05c80cf00ea019c5248b8b1792327464d81c10e6607e43098da526f618b45ac8ca30fba13dc221813384b21c4c369913d07fe480c24d8db680cf450c016806681733abc64f4075810a26848a1802d0f62033c05c8067ab9201d45c78ec300cd02e604280cf1346252404e810b005a1ec43c987ed1716) (ReplayFast.packedGroup 6 0x424484b844b0caa3034c8c8cee84732e44870844b181a00c402998e1321e1d3a06cc7c70f8a33d43e48c570ef60b6411c8bd504fa1c8465a845701b2507421f80411b7e20745e590a11f8a1954296843284731dec24294e6846b1f1c01642298caa4d52112ce87120d08766a78bc884131e9c1a541f98f8e1fbc2cc86fd09a6089c2728d650ad907d60fa8fe71f223faa0fac1f5220e17a487c41f59f2250ea0f7c7b71991079e09b90e083832b1408c41bb9c3a0452066c0cd03dd02167018040802f005c04240db802e036a0dcc017237902b600b80ac801f005c00741a7802e386a0d2c0170761067e00b85508313005c7d1417f802e4ae20b8c01702e105ee00b8e5282d7005c5a7415f802e2d320a0c017267904de00b8828826b005c68b4133802e2a5208ec0171739046600b8cda822f005c54c4115802e318a085c01717c1041600b8c068203005c5b740fb802e323207cc017188103d600b8d1c81d3005c6c940e7802e32a2068c01717e5033e00b8d248193005c23240b5802e3062057c01719d502ae00b8c3081530e0c01940978a5a1a22036d29f03b9010e00b845d008609943908373012e1fcc16c941d006210fc345882901863c04029806d0735025e00b845d00860994137872106e620a404b80a91eca5ee408c996706b6593c7b780ab0a2a069a055c7750a9a0f9a054c017012e010c414845d04ca1c841c383bf08160eb40558497046202a47cb8eab07c63f7c05797c52aa21e240c4951c815f3f7c7cb8f691aa65472055c3c32c9e03ec7b740a986e6002424b82312fce3e0c755811d07b1025e00b80431052117439087cd012e102c05483cf0db236b43a440a9802e025c4148623266a08d204bc7cd06e63d94bdc8aff2365010e88a987b0d520994245845d13ca025c02195bb250608fc0788b7b0ad1010e13287c90d5261ec24587ef08ba279404b87210012010c09f859b10a60762021c7ef00121aa4c3d848b08ba1f2413289e5012e010c3908257015e08242d380b4812f1fbc390809713ae129c0618033022e2aba052c0171a1d027600b8d048123005c690408f82fe0102043ce151b9e111c2c6879f0bb61834a638629132a021c0478ec5080d023e2ed808f0f5e35d464b87ef2c92111ca63899512261e7c63e84ab131e45bc495860d06d2108c4bd8ea30df22f1c5c18969190e5e9463693dd18ba14b46c5408f888e531c4ca860d06d21f942c6879f1d8a4b0a043cdcf088e531c4ca858d0fca176c314860d0741017e1ca8e5880bb1ed430980ea80b3005c78e404d802e1ad4692403d802e118a01ac0170a7100b600b8cf8804333ec62b846d1939005e02e8021002e00b46058c4d19d900b602f8021802e00b43f6880d011e017404880350f462d64221846100b230346028c170ca600840648bf9010e0d9414e832f176d00d602e803518163384c2b804d1999008602c804100ba378c2544017802e615c055802d002e52fc04e87290042615c01e8c1b007a586460640218f22470c2c787b10ca645b4010890f0ade0404255925c813b005cc2b8058802f005c9208059806a01746074017802e0164054805d2552513a00bc05901520274a5f8b51297e20342d6805d08b664f4c77801708f6142c07c8bb680b352fc92080a500ba301460b87b100b1029692080a48157017460b40a9813a52fc05580a9189a2c02054c5ad101a2d4406780a925cd033e23384552a1e62ac07c8b1681570174a5f80a5013a305c3298b5123860d149dc823918050296016805d181a5864067409d80ba30242d68d2708c2027423080092066337204ec0f919b1026638c8ca5055207b2006c78f0c2616349c0926b001a245c1b28253130e50941da4091806a0eba016c02d011f0344c5c8e14805b00b4920803500ba303c32885db011d013601a804d19da171c64d816b119a005a016c05d006a00b4c5c8c0e805b00b402fd8b90122033a016c7bb0ca21e8c02e85db005a1fb404c8afb12664dec1e2887130ae0c3c221845b16fe282c6098c05102e1c4c167809d125a3b2c4d08bf90082227c8a18423084e0dbc1b6819f00be0a94caf8bb704b6305202fc6510b262484025893326f620dc28f805f105a03ac8ce88490c2a1844b7180ab107a0a9c17a409980ba0264c5c8bb708e211ec23b8c05008264f45fc4099901a1e8c2ed80990b524dec4978933123e34c44d3805d0e3a447492b8c1708862b5c6028bbb13fa305426a911717f10266406805d0fda1ca4c2b8523064e01cc60280a50d1211b416e8bf9011203a401981a5026a0262072c7190551012e027804b0be50366243941c81a3017460840a596320294067c05d183500d606c852d0c9606d4c5280cf046214b401a864a819f08cc38e8a36818b14b418240a588e6301201ad17300ba490460b914b006a30a40d781b3032a62949b2802d02be01a46e78b7f1816306c6028ddf29f21b1c4d189a1051e25248a18c151a820fcc2219645182500d69208d0d006a3042042d6e1105101fe004940b020a5e3a02ec02d007a2e6c686805d00820294691865b010a346c397807f1132079c6534085807a0294691808519d20174016838700fe2264b2280cf0886098203fc05d008200f468680a51a46196c03f97fb005a2e6c1c38d1504f20342052c0a50f4265ca052c05d00fe0214a2697fb0082))) (q (ReplayFast.packedGroup 6 0x1c7c02b99090fe65b84291857f0ede15a421b842f2d1e2aac0ef4057834e0ca402b901318ee046c7c780df1601015e19481a71dc2404c32f8057123a05f460b8bbf17f105f62c987e50f3251bc4c7892b12d21bd427a960118c103ce00781a7065203cc60b8bf90f1a05f47c782c11dc2404c5df891d106a2054a498b7e8583069c00780f3182e1e34809948b00ce2c020bec1a7312e3a2c58080671dc103ce00781a70f3202dc40a8f8f312e3a2c58098d71dc102de0d3844b17360fdc0dd400f834e003c223901480735364629402f80ce04dc160823d035202dc808837b08fe13ecbe893a31f7e00e4079802f2cf6562c7af9053219a442ca44817d0b8108f6bc886b900a608f401c40b79b3202da160c2c108ce042c5ef807b0f1a268441a945d17a220545be93872282110c0188bb6858306a4085928d315631945f18bb716fa2f643cc9141131e447cbee8bd70ca6522c9338bd517ba4e8ccb040a9870202a215dc0271049049e22b81268557066c15542a58a460a920fac0ad03e9022622e80888487114412140d9aed20362133c72104cd0ade16e8880856707946dd42ad8e0e0c02155d181084e1bac19942a98f1e150a153c6511bf500a638a8028854b1c7c50e429b8cc220ec89f42998fca4504b00898e82eb111c0ba42978f1a164c3da82830c262eec432978d0ce619bc27b81792a590a46b6e859b001204fcad8845d0bae40942a442898fca20d408089708173172c3f280b92586263c0804285b2ca5db201fc19b007e111c1b486eb0dd210a494397e28503164ca39421b84362dd213cd3eb012109deb4781de807700ec68340f3807203cc7df410399621fda06ac1a90906319416f81030fe60cac8ef80d50e7e5ce2139cd5119c109be8b98b5a84cb160ca4442619ac616d41c88f4b21160c8c85242579a3e33b413f8d1884ab112471640bf8dae02fcae2972c84a72e6460a844b01e9094638a899084973fb488881ff2021092649a899b1aa109160da94ac84870b643f9845904960994086424180120f5c1ed852484731004888423586c24ab2091d22f1cd6048c71b4205827e00242cd888f2b6227940a68630811304fc2ce859f09f202220fac00f181d054609d815083e300ac9a241eb97aa540462b417589ea543208dc65d094104463c786c90a0904063aa946881fb4c5c9da83f281b35b843f78005193215fc3b783432655033647c89a1088e322493a913a80cb096447988b9293644f4032839d056213f40ba40bd9d72267a042c51b27fd01ae01394b280af47ec41a8d508093392405240399f7e48542c0402f81fa539c1b182c30b02136421c4027804e00bc0338b3e805f07940138e1501b21f243e38c5b028a00bc40e917319fa197c1e98ff0805f1f140138d0b0f92316c686802f0f1a1dec3b594e7172a00e42218453270e404c6088995308e342438d825e80731f140138d0b0f92316c0f280d90f8e1decc76843928ce08e45ec402f814a009e01387c9009200bc06c80390f922e0c03380d900ae19640358443221a1decc7687c90f8e2074873843b28ce3fa40f88205209a27547ad406b81b2015c32c87c90f8a1f1c3d7876b21ba114c630811518be2fe48a08997132a4bac4a497ab1f4e31743639701333a462c944909b0d6643ea02bc7c916450126017802701b21f243bd98d729ce660c40e8049221a19643288b26809303643e480398c263182017c7c90f8e1dec017958b004e635ca739453289620742428038805f00bc03380270f8e1f24a29958b2896493401ccab7164500be3e487c7103a009c06c8067022a3b7c31491ab28a6512c020923d1706380c0ca8c591b2224cc4cc914117f1009e06c87c90f8a1f1c0808067004e182c3148edf28a6512c8d5802f103a48f401c8041028a380c7e781951f7a27bc9d08d90807319643288b1d0ca22db4111806a805f00bc06c402780ce03643e487c70ef6009ca7393af103a488c017cec70081009e03380d90f921f1c3bc876b004e207411a8659028a3b1c8868955022257ec3068af90ba63f52013c0670f921f143e3877b0ed600e408d81672446020403c802f004e53fc22080d709da5cd201cc0670f921f140f580392ff665fc14c8306807307ac411806701b21f243e287c70ef61dac024843908761c244c985892c6200e42bf87411c82103c05e856d00ae0f2494480411e3e0e9c06686591e8637845b28dc8809302140e685891762390402441eb904603643bd87ef05be63b4a7f81c90b12285c2ae81f480a7114c029410181b21f243e381eb103a121c08082410c260242080c0d90ef219643288be90201090688686291dbe46ac0d390ce83d7019c04880d90c26010406c87c90f8e1dac32c814504820fb4911945303d509067f486291dbe46ac0d38fce83d707ac806423993263f0211ac0670081036606c87c719e1058623a8c5681b31f243e287c70f5e1dec3b5823518ae33d467b878d01b22e440b08bd531da110c9c38995117225242298329181a611c3ed83971f0233ca0b0c2350f8e03645c88cf70f1a1f1467a87c918ae1dac0b08443270e265c4ca89572f0e33cc38d825f08a630320b0c7c701b208d418f8b910f921dec0b090e10472112c3808c0d087e05a402941618f921f1c62b87c519ea09f418f80d9172208d43bd881d087210ec4c9816108ea) (q (ReplayFast.packedGroup 6 0x1043bb8e7300c2385467086170aee431c965812280c31ddc04e805705b2115cba9800f081e0234c6b80410e4214bc3bb8519102a01846688c5919fa1c549b987b7132e265448189490fba2194677807b206219b4862853f0e8e029cba4407bb1ae0b6422b8235031e08fa030d753224a33442338c59181e4dcc4ca88c323ee39446774057826e051c133807d00f616b43bb82d908ae08d439088150fe6055c04f97650182003c11c8f5f0bb603bc0b8910501c2015c1e7823f09de18948299489221605e40308a7880af1f3c2cc80810c4e04ec0aa85d100ae51120b8c74522261f5c8858627098103be0208721266203ba060c457018258c4133807b028e055c24c87f305b2115c11a8721013e0104866817d07ba23420abc1b1102a39cc22b82d90fe60d6c1e18f6f2f12072c2af8347056e0eac1de407d81221ddc03e881508ae023466c8d0326e6263c133842b125601040ca866125b101ee3bb881500f602440ab837b275e065466c8ce9150a340a0abc07d0eee01ec048808d19d2340c2c7815700823d8cc91415781aa4a34896846706ca3d8cadb407b902a01ec08c807b00fa1ec422b81572e22035402081a502e219849c680ae82e31ddc04e4157892601ec03e87b10eee115c16c837b2fa2578c9d7804108ce065404e851b0cc228c203dc07d0f6205c422b82d902ae4dcc4c7911f031a124cbe8807b0082196c70a418d82e24dcc4ca8949132e240c38a87f30efa0f0cb888519014e003c3ed86c7175215bc29f415780fa1ec43bb8815199a055c06a818c82af205403e87b105b2055cbe8818d8082648c6684157902a01f40ab87b1225a0d944e28cd080fb01f4067417d8e42115c16c90cd031a0c520a3c2d908ae0c4203ec08d028e0b649b9898f16023444495837b2fa24ebccc18041032a341c03e92d882e71edc1b38cc5051225fa0abc45708ce4a34bc18b12828f205466e407b86f6539c23384572e22203403d82d92fa253240204071ab522654489807081ff002407f8e1e820b1e343c98104821f114c0184095af520252079cc2f161e3d24c5a40b7892e12541f2834681532ed408640878e362bc2037c76706ca1d7c5794057893e370a027c71f064d00fe0b48052806f05fc09f8058801f01bc0d3808d006e3b8402b8fbd007e3664033800f1c262024001403f80de00dc0a78ee0806f404c03787ef007e45cc7de80371f1e148c027878510c2069c0078e1309ba13a45cd404f83ca641201bc06f007e45cc7de8655034e02349b993690a364fbc9b3898f0652021c4a9892b2ed202141148d990332165401f83290b3206840d3808d26e6265c4818037021e146c38a8047033a3afc7e181df05a202a402784d68153055c2f786c918c1021e0d3808d001e4db4709406580ca0964901406f960201bc7de9013026e3ac2037d173007d015eac3803f9faa069c054803f00de27a46e780ad298e263c8b79015010e015a037c1a7011a3ef4054803f00ce003c3fd898f22de373c05b901500af0ca43e398e51b322b4c412403f80de3ef401f80f300ad01be0a384671faa069c0378dcf015a02dc80a94c70652263c8b799b1272d01be7ea9013028e02a48a583291e921fbc0d3852d066a01bc3448f8f0e364f7475f403f9dc23ef40b98fd5034e373c01f901482e73f547de81a71dc2404c32a942f1f1e05cc0548485008e3aa20b9d6e10151051e05496e101520ca415d80b79faa069c6e78087202902a60a380a9314a02a47ea8ee1182e2c040d38c610662329c68682850eee02da0a3c0a9160204dc7ea838b0a5a4acc15f832881532c047ea81a71f7a3d8caa594be811b1e343f04047b2aa067438d81730886003c3f9808d1602051c7c7817d05be1f0c25b8073008e14ac77081950152198496c939d1266119c558417d9602069c6cc817d092602da0becc1711aa2fe20a3c19d034e205419381bb016e62146cc847716fe0c24971408d82e6003c3f987c72dc25da40339013011a4d5c3b7875b2d1e051c34f8e9c82e765540ce867f0e36069c0b996e1202605f47c787150a3653c44c7892b04a60b04c7280031b321cc45af8e1285833b8424894a50009094e0d3901323ee53c44c7892b132e1c54b70871b2ed2019c6cc8ee11f8619540428229059215540ca858b1faa011c3d3842c82fb5b843f780df0a464d5c0be888282e72c040b982531f1d05cecaa81731601094ecaa8c95034e62147ea954b202505ce38d81732025067660a8c5f07ee346a0b9cc95034e53c4329954b23ca26547ea92670f4e305462f825f1a3502360d38f8f0886003c079808d033a2c044e6865323ca119c933995504a605cca0e419d9f1e003c07999091dc21954046871b004e069ca178fd50b321e9c1e5885d0702009c3f996e1028e0caa046c0f3001e110c75f819d132e263c49582c532123b84042819505820234ad0981516fe3664072996118290b160ce898f223e069c3ca800f08862c047b189cd0ca647bc4098467032a1cccc098d98858306744c7911f1256265c97580f3001e110c0d3838f016e5ebc363808d16020b04329926729ba0fdc62f408db2123b84046808485832c043299267158d0676a0681a6821f165c0d3851b0fca26544c7892b26f608a45d3864106523b84580819d021e166400181a100ce16c20efc571095e14ea0bec71f064e) (ReplayFast.packedGroup 6 0x268441a801101aa203409b80ab021e08f2055c11901030234066402f802201ec23f846701aa00bc7cf921318d901ee00881a901aa203404080b91f964e8c91d807a810302ac040801101aa64e4017408180221ef43dd808118a502ae08c8011035252a44d088350156004489b94a9019b04640369387171902e608c8011035244dca54806d01aa00bc399880d1f9630246af93a30f322cd466740ab8f323022040d3a3199d01ee667865d19a1004664c801108e60104238807b023233646698bd10f1a020405c83f50156333c32b886512fa447c12d8ea481573264008847117a211cc020832f00f5020608c8c9919b21e34008847117a211cc020807b010202ac6698119291645cc66840b9823232642388bd108e6010403d837304ba333c32b825b19ae1cbc0888cd53146357cb858b8c8103333464c801108e60104238807b023230246698bd106d20204055c32f199d02063cb87bb0b1a195c05c40118022203409b9110802301ec0408ccf0f9e32640558e151a1a00440318d3e8023166408c872f241600444d289a313422e8c4ab894911f20aa460f832d1a7902ae0408ccf0ca6196c020997d19a10206040865d0cae198c1318d3281031eec08c88171346269c489891f106e020466687970b1a012c70a8d2d22ba5084473841719b1020603d8119193203343dd88171342367466989a3129226944ab80811702305c046862d29161b1c60e852d139e06bc0d9828f1452308c610834d0f4e566c10f408180f6176c08c8c990f76205c4d08d9d19a6268c4a4813f19b21e34432948b07ea3d94221845d11ae2e840ca829080f7314c64c826d19b1017e015817f243a103c007805e80db3024712811880d7103c00790cc80bf04dc866402b82fe01b4015816302fe01ac036817f005606a43d297fb00be0204007405f80da05fc01581a9321e01ec5be806d02fe00ac0d487a5038a2dfc02f963704c101ee036807b005502062409753052a1c242ab856880f7071c0bf81a90f4a643c03d8179214a0bbc17583231dfe58dc781407b9dd20bbc7a2402b82fe5684c0a950700da01ecbfd829304e2643c020800f081e08ac024805502f200ac05a809d023a195404080ab2d1e0bc2055c04101e20bac05540f1808203ec7a081fb1f71020694f81811bea388c07b8a1505de0c8c781402b82fe01b4a839815081e003c03d8041037605e423a990f0456012402a952f011a38ec32a8081182e2dfc3db96112926302c4ca802b129204f43ed85570d8e5cea040c0410caa541cc0a822b08962e6cb088b8f005604f40a183ed15ce1e9c4608835020500ae0788aab22d25a4c11f87010e361c7c0158081027610fc266816480f7019c0bf406d82fe019c0bf807b2a0e6054207800f00da010413b81e880f705fc03d82ba82f32edc085844b16f901ee0bf8481001e103c2428437086a06b40d880410092009ca97807b03c65a3c2a7839e80f7010494f857500f63dc207fc0ff2d6d05c609b874882d702343fc416780b243820abc0092b7105561b9804308ba491a0a9c73b2e71021e0048086828f5b8424599048273148c9ab871f1105049e069807305c21cf41a441239a26022207dcffd0f4a3fca07cc65f0336164c3da836b0306051423594d5118224743ea40efb30e303a074c08d0ff502ae7ff8fc703f63d1204bc45302a50256020819b000a05aa049c44703e901e6c0196af0c990156c38929300f2015410881c5036a06bc0d9823303920254123824f01260eec3d2409580aa084403c81b5035e06cc04a8097119258ea04bc0550422071c03c81b5035e06cc04a98c5039208ccbfd81c52f52452c8b98e1501c21fbc1e38097015a5ea48b986ff0e361c843238d4709a21e1c717839321a6305c61480ab185603f4616409584661fbc7b48093012e1cec5d74093af521c24bec82db0a51015603c914b22e6385407087ef03563ca42c4873b0082153402a4079a29645cc70a80e104325b6ca778dbf00f260cc04983e5276e16243a0983f012903862969173256618a2068c92f132a531c13940c1811a1fda03fc13721dd01f63008563152d01ee2c48f290e761532030c0572f1e115c16c80612ea61c840b4819300fe014a030c05705b2115c73987f30e4201845da832a80c3115c02b82d900c25e3c0d898872f2246d40048e730fe601ecbc9852104865f7c504407b88ae015c739851c80c30e9402bc07b011a0b6439080570a5e1ddc03088151a1a115cc6b80410a3210ac0ca8cd91a064dcc32a944080f70244030c057004e018403d881f0fe6635c16c8457046a1c84035809f00fa005c2339753081e003c020852f085603047b881432d4a03442ae8abd11c63852068c44f0ad603ec06880f909aa13ac1b388c701d103063f998d705b2115c11a872100d6027cba9840f001e01047399435027101f616c84572ea6103c00798d700821c8401382351ce61fcc0b3806b013e3dc411f812701021d1c3a1842b1c16071c36095c5063501ee02b82d908ae5d4c207800f00f6635c16c84572ea639cc0b380410fe608d4390806b013e04e203dc05705b2115cba9840f001e4334030805705b2115cba9840f001e635c0208815002e01ac23390c9011a003c32a8e1518b62f646088cd30b321edc1b393730342265468588c3292d018602b82d908ae5d4c207800f31ae)))) (q (q (ReplayFast.packedGroup 6 0x4da422e802f002248a45e9403f808200c47ee8f49001a01843cb8045161e00fc37d8ca6807f1e5cb0887b5285e4e0c48e893d12fe27bc025866f144e2dca018c00d00c201540228c2e801b015400980410062003432c865519dd0036006803f004e00c4009804100aa01646708cef1a06034448f8949037e631cbf98c5902860fd47104059807e00c4006805900220144046871f1fba3d2402a80d101d2244c03185b709565582031cce919be13d460540598aaa33a49b58cde801b00fc01880130082110c01580510022003432a8058801b002402a87e519c233bc68187b528ba00344ca810119fd016601f802700560144385858b0022004c020822912662664a2e942f19d100fe018803f008b1f240218824807f00c4009804100aa0f8401f8c2f01a2011448f8c9d194e326ca85810e807f00c402a801300820f845878d6104f201647ee87b505065844a179383274e08bc116891d127a25fc158950b0096457401f8a2328fd00c6009804100aa1fbcb708063088600ac0188d6100b21954a1780d78022051c09c403180125b843e380412c3a1214018870b06ea169409789d102d206c473585892862035a031d6e108ce1f1c00980632c3a027c07d800908a60dd401890d9025e19ac0b4989a81f70104207800f217210c408f81210aae5134807409fa1be114c08c4087adc21214b0e87ef26ae1c7c2bf8051013e2aac207800f2862113a031d6e108ce004c02080870caa0aac06c8cb309221fec0a38063132e004404c8b8a810f015467094c7132a244c4a48055063a3384b7084671a06327c6178b9300c660cc0a480fb02561d9c3af8086827b024c155412b80aa0414095402b888600aa095c055193d0466207800f2191044611084ba8173154c05c41018e361d82078c0550139033602a8cfc819702d433d810a8053146c04980288087123402083bf0916120402a8467019a03c4065804301660404082c09d1fde303a080c0f7005a02d4103810a81ef024c26e40b38282039c64f8c05193a041432a84f50b261ed402e80e90202261c47683890fb9010e02a8481091a122c1df80f10196033402087c90fde119c00489e1008603dc05980e7193e2e2c64e878d0caa524c02e8998816704fc02a80f10082044408c802d021602cc3ac878f003e04d4c42801081670efc099811700820e1c017c7b50caa02cc49d897d0cde19cc3ee862d0a0200ba08cc655027e0efc27484dd0f1a2e44221805d26d627944cc801126de040a088c7c90fde27842c5837300aa02745c98cef0f1a19643da8d9d123a25fc2f585ed0fba18b426a814307ea1b1c1dc8e0107dd03de2c5804108ce07c408781c301ee02745c98cef19c2358432c87b512d6367471a9418807f13a44ee89d9007e2e42087c0e7193e2e2c64e8c9b1966524c3da82a71331010e4f0800900821c840aa845d0086214c582818502560fd4a7e84a32e8250cc72180fb0caa03dc07393a7193503ee04e8d0119fe09fc67040f78c5201040cd900a81e301040488d0317be329c6868cf709d219542c98b9b008a12e42218093121e263c0aa8373281a33a468a879730a9033602080f10122340c6538d0d09d219547a48b9b019a0112078c0410196184c7a48c9d19de00b427484dd172203360aa8092819701046508e1519fa02945ec8cf10102081c6088155033e662a05ccda3002102ae71d809c8103197c32a8cf080f733f446f8cee80db32ac02088051a21015eae38134807706e468c9317131e24ac655916f100a010431a803b1836348c09b8b0102ea33ec02b8be3091205dccb340578b324c5c4cb870f05a610340d08fc8808b066c2568044803f0b4c23780bc8023046402b8c090f32004400f804100ce000c0a78c99038220245e84057803e01040088057199e6394c708c9917a25d8cb708cd91596314c233878d0b320dac0a48b8d065a33544a181a119ad015e036801f00820044669805519a21944c708c9919b20a0c03d86c706d601744cc940d00ad01ee008805519a2164c66982830f6a1b1c11b82ed00af524c66a9487171900460088cdc807f19543c681750c2603e41418bbb10ca19cc33784f3005f0ac41b8401f802233740178c9900aa334c668865509d22e3401f8bd1003e662c25c8c530382263c354940d19aa0cb4065403f99b2004466e805519a200bc64c8cd30fde13a45c6877d0a3249bc499899906b61374a068443038245d466a402f802210640178cdd007e63ec6048cd300ae336404084f501b2333a017ccd3005e00fe0088cdd00aa3342017cbd1005e01845c6402f807e00bc23a8c52807f00bc01f949300db1e3466c403f931e24ac4ca891f1186004466e802718a6195466c87b7177e333c01c8f8f181253dc14f84fe80731fcc004845306ea1bf40ad812e805f0044b0e8cdc8023046400887f3005e010403d803915ca00fc6698b8d1abe2f4432d913f2ef62684604883508a656a466682050c3e33441468d42807f00bc4068039093201ec02080110232334c5c68bd10cb65dec6048453048a51ec6688195053500e600882df00f600bc0208039324e11f4055898f223e334c4778cd68073203409b807b005e01040088119007e01b405c898f223e00e432d8cd2807300bc01c80408173357c0b5403f807e4ea203dc061002100be406801101aa01ec23f8493005e) (q (ReplayFast.packedGroup 6 0x2540208115010a19541fc892f126a04744a4927d0062515405a840f001e110c66290030786182c286401f803200b401484ab0b4600342cc81a101ea5b8423387c70122042c01780e7003e5d8c001801306d600c405a800f0bf627043638f8b026900be02a809d00c2016408e80e51189007e020810b003200b4b70800d0b32015404e80e70922007c3548369016900a60148047005e0042023c0df320900be014810b003200b40068599034203d4b708055013a1fbc01787190e22047409a80610f4e0cb4073828b1b2e0d9400f80412ec6000c0238e1704fa422a017c055013a146c00c802d001a16640d080f50052042c398867f2dc2119c3e387e9005e2314498805901ce0b4c93789610822010448088a30006004c2a0827d05d209d202cc0910f661c2cb0e80b5001e0454025c27d29ed00be0728fc3023a0b4c03080e68053006401696e108ce015404e87ef2ed2639406c9833008204e408a8655033600441b583f925b2146c05e811d126224d4375890324fa1504a2a80a708860f0a00ecd1519fe03dc6514019803a00bc653801900220154681809101be1034014402f801a0064008801d00aa340c32880910fde01840288b9b182e00ac12488a1310a1dbcc7f8d150592028200cc01d01220154681937b1266266400c940d1a29006600e80551a064dec499899901221c54006871b0ffa0304221813f065a09e4013870b003207f40fb8269018614ba014cb9b09d2010200ec029003a00bc008804b0019015e38a8d6a805f14d4017801d0052184c3da85db001a01543f7809d19fe303c01f878d0e2a517438d87a71ef62654363894904be000c7c5972d10ca316402084c707ea1f240218659037a09442b7822b0e9a0a8c10183cf0606018447a813b03b100be2ed8057002201140174057801a0074014804b80aa621467f402f801a04fc00e802900aa027467f8c590f1a517419689951726004c4a4804110ca56641fa8af9193d00763c7868d0052184c3da85db00aa0274387801d002251746b58995131e1b1c364894922de340443287c50d825dcc1fa84e7005e0114007402f80aa0274006813f15f2327c01780311726004c8d682cf0082370493c8c58806300343f78d130246134a017c00d027e2be402a87ef0886358468983c6803b00a402a809d0e1e1e3c30987b5003a1b1c0258fa6803b00a402a8613005e340400e9772805f015404e802f01f900760148031001a015404e870f0f1e184c3da84d5003a3e9c4c2897f12fa4bac41a891b278a1fe42f584ab007e162c0ab401d803a00c632c8030803b00a402a809d0e1e1e3c30987b5003a1f74025c97f106a1fe4017c03f00a210346b0401d801a1c7c0148055013a1c3c3c787ef07ea00bc48e88350ff2110c01f813f00a200746b080a301365c2201fc09d015634bc0308c9e805f0fd426a86130f6a17ac2f8858b005e00c606f8040805f050c0148055013a1c3c30985db03ca051421982af0d5239dc5eb80ef016500a630987b50ca200a4017940d132e26544cc92eb123e252441b80eb0d3627bc14b402f801a00a414186c70ca21e349b4801126e2164c30987b5150200bc62e81731826014465180f906d60a2448e893d12fe0a5a017c00d00520a0c36386510f1a4da400893710c261ed41df80eb13321034081402980525d8c0148613022a00bc07a8031026a0fcc4c2814f12ae5e1c0854031805200c406f8010806300a401780f50cfe04542c987e9001a4dec497890700260cb405a402f805200340178135029e02fa017c7c5005204542c987e90f6a19f43c7802f12e223dc1b580b531c2039a017c6130f6a24744bf8bbb27d21f62014c0290082194430987b50bb6003408a80db13de03e4140891d1236039c00888b712fa0184028811d005602d400781310f26015c3ef40298bb60112006c00d0bb60114017400d801a02bc014800d012100a6018800d00c200fc014976302bd00fe00680f0805301040188061005200343f78655007e00b4073819b296a24d493e96e11a2660cc233804b019500fe0188061001a057a018c02f2ec600bc006811d00621204b70800d077e02bc0488791238601040148055013a19540998117005a1ed402e89870fba0fd473b8143050253b49278b73123e24fc9b04031808200a40068055013a195405780e7033637a4a5a80b5125e24d4489894924fa02443c891c301ce015404e983302165304890844300dd00be017800d00ce0622017c00d022a003402a809d001a02bc02080290caa00bc00680910f6e00c4028800f007e2484a858087005900fe4c38cc88063003404891c30b1e00a432a87e9004e0044902920d277224bc01681350e3604b4207800f044a02d2017c00d031100a6052800d9c2a1fbc00680611a2600bc3e396e108ce00a40f280032ec6037c04780110e2a00c46e7800f018226344ca8ca7193625240f74029805e5b8400680610fde035c020802f2dc2119c3f7800d1a26018401f848b009604ac32a942f0052326a025c7ef08ba090405486a8807f010401796e108ce003403080550fde30bc24881f30caa0b540cd8029285e0934bcf8ce4806311740888193187a04342d184d2805f00c40068061007e010432a802e807f18a402a976301e500be7a48031001a0184020803f19d2326c5328a6919be1e3407b80f902ea) (ReplayFast.packedGroup 6 0x444403387b100ae414ca448edd0cd219ac2c288cb056201ac789853d0a7e003c00682ad09fa146437890111f3a282438193e1232a42c4bb2801480d7009c3c6800300f647740089373132a2524888905300ce196c0208f2901c21ec44458265132e1c5432b865300fe062c20281cd05ee18cc87b813f0a6e032476c806a80ff414c07180a700823e740ed81a900823a2467788690095015e82c866900ad01ee00191110cb6010403387b1004e1b1c040801100ae182c79480270006019c888865b0082020400887b10d8e015c33391050e8a1cdc2c1878d26e6265c4ab807f07ea1c5432981c906a200b4c3882b90d8a119c408807b329e104c63d4081a64615fc291935717860b0c2ec830b242d016e31686590c261b1c337856f0ea100d62ed8387140900b68768211042a085c80891111fda3d7c32b93c100b62d52013c02d004e000c758809c805b45cc001802d016a0ad401a814d012202bc30b862900d900b60138003070e02041748091007a61dc0da802d139e0afa040c11d000a1c841c38027000601043bb865b015a039c1b4829d02160b543c1407f8f1a0ea489340758e36160c36e807480fb011c6a4406d808e442a000c00100d900ee000803a80eb00040b84073800202da037c00104dd01a6000825680cf00040f340638002341a026c00100990086000802080bf0004118405980020a8202ac001030d014600081b8806b000401a404f80021ea2025c0011de9012600085be808f000409b40458002347a021c001154100c60008496805f0004691402b800232aa014c00119f5009e00080ce804b000460d401f80022e7a00ec0011a3100660008cec802f5c5c04b401380c2017a007c1cf1e2500360eb8f12800f00045f140038002000c0528d1105ce33f400681371a1a001c33094f923ca0044c8d807e801b0004688800d194211cc003400d8002119c1738cfd1a220294001806101aa543c0248041041630440db8195009e3e2400840038002000c6888bd900ea010423d800d00d238540b7849700fd00368a58002800b06ac2654003800204dc052800719fa34445ec86612992479446980108003000468680030bb6000400b800100aa33f400e80410006000407c8ca1000a1e34001801d0082197c2c98013000201845ca802b26b600446088299001a004c1df840f001e00740208003028a176c000867d1bee3a6468494530049004e00080a50006176c0008013002f011462d40138f1a000c00e8041002e3a2c00880510f6a00040c18ca0800700643e3801d001a166400980010fde304430f870b000500760008074803300046784013800233c400280130f260da4000805519fa001c0cd8255172a0064c3a93d88033000400687150e1e00447158d088027004c00080d917b1005e00080cc8027000402a8cfd0026005c0084013800a1e4c1c380010e2a004c0309909005601045ca87f90596265c4ca8fc3003252f462d401988ea000414f8d0a80270004650400580020292001c009001a1fbc2cc96e123ee0a2c427849106f20ddc272803300e6034c0a940018032003402a87ef003e005c0088001063e053c020800300c25da4242924d31f600ac5c88cef19ee0204093808d181a092438688bf032a53fc0f58c65070604c42588cf2800700040a78041002e004400f801900aa001400196e119de33dca5291c728b9000e0008017002200140a78041003e006400687ef0916000c00994a509d224cc4cc945d19ee2e6c3e386fd044e1df2009c14f0082003402a87ef19de340c62c87c70dfa1e34acc82270efa2e4a001c0010916119c00b8011000a053c020801f0e2a015400c808d0126103c00787f9132a263c4618949125645bca528cef1a06303c62c8e910f8e57249ec8cc515ce04245c993c10c16050c0ff872100fa3d32000c055003e00640098061000200746778c9f2dc2119c08240018fde344c030800d065a022435480012ec25b8467a8cf717aa33cc4a18c5680031aa4004800d0fde124400180b103f2207467b8bd519e600044a18cf4803b004c030801f002e004438a8019001a00743bc8599104a119c018401d803e005c008871500260184060898f125626544618997003200342d6801d001e009c001802908ce00c40d08043194e07b4652802f1809010e060899511860234049836b10122f7c5db8ae7056639ba018cbd5193a5dd46064029aec25b8467a8bd50b223272013c0170022146c009806100320104248926f0321007600f801700221c5402a801300c203044c7892b132a25244cb8957011a146c3f78d13001a1f24bb191150082010c93781a1194e07b465287311f8631bc16486c91412007429582088027007c00b80110e2a00340098041004e1664b7081a108ce00a424886a9018204ac0bd89970caa04f404c4029804e5b84233800d0b3206843e38013003e005c008871500aa587438580c10056003c4ca88c30052340c62c8bd71a02303c017c7b7009500a60208655013d009e0098041003e005c0088715003201546778cf717aa2e44a2e84e90596265c4ca898f193a3f0c49580272c3a33d41148c5702c2162c14f870b1819005e02387ef0ede037c6a493570686005cbb08222803f00a4255801f15a2004200fc019005a00a425585a32dc2119c3e3809100aa02740068535003e5da4c7280d93066))) (q (q (ReplayFast.packedGroup 5 0x2c03389e5009a4cd4689826b081a01dc03a84e100d20224011400b801e00340138003088654344ca898f1332247c49588370016074c0e48f9d2022004c00a804130e2057403180ed005100566fa8f5f03ca08042ab828721da3efc0394013870e003c1df8fed04965472005c0270006003c1df838708ba004c78984432a1a266441b899512921e3482980e3002a3fb400580c72021002e7f681cd1f3a002ca8e885f0a6621ac02d814a802b000c013800f070e117400998ff0022110ca86898f12562654489800d0f1a005400b804102ba09946dc8f28802f065476e81e5010a03fc031910b2b6205340274015b1fe00440ed8125027e00547368040802b61c40ae806300aa013cbea401383aa075c0e790531f3a4044afc885f257a00548ca88ab01ba3d7a007c049001b000c006800f002e004c01086530cae00b402591730a5a4acc587402d801e000c01082650ca6005c0068443005a004499191dd0a46613c10d89e5007d00b6001802d0c2e0084329800d001e005c009802708861ec43c69373132a244c4a48cc907ea00d409283911eca07d201ac7150b7601c42c584ab0966452467f803f28663582016c00d001e005c0098443005a45cc0028166805b000c0108653002e07940068059175600fc0ae80348043003400780170026009c3d88003005a014c9fa93ed0042005400889cd23ca499c02b4021832a110c0108011081a00dc0ee4021939a47945b0841d0042499c2c34053801a003c00b801300a662940254053805a0654c38802d001a003c00b8013004e110c64f803f1ac210744f2933504d601dc6b880751ff500b6006800f002e004c013844300066294029802d00221c7c99191dd0afe01ac01f8d6113ca4cd405d816d31e901ae3d8878d23dd014e3d8805328f2012a029c46716c2523403540138886014c009406b8f621e348f7804a80af005c013800d0886487402b801100d611244699229057901ae652825b11a5015e00b800d088648743d880270f1a4dcc4c7911f10261ccc016841d043900b63d880270f1a4dcc4c7911f10261ccc89c8017001a110c90e92d9314a2f5c2e78d60802f000c020865b222100562bf9488801f0034001800f2222196c02086531e2600b40e381d1202261c420e803f002e327a007c00d0886000c053800f038a4044888865b0ca661c4020803f005a119c20e947b193d003e001800d08860784888865b0cae0104107820d15d5003600180672222196c3298657008200340e981d503923e7478990110116041c0d1887910f621bc42d89792db23fb41098f5e801b009c3c6800300f647740089373132a25244cb89030e2a) (ReplayFast.packedGroup 4 0x564913804112223182003d1dd310a1b1c56882d71a29001600080270006340c0178ce90ca623c4a1787970b1e33dc008801b2c36346a000c00500020034013878d00061f94003961f30ee0ad40b7801100520094027862900324dcc7678128800f00340008061003e003c1df80270f1a000c03194931332001c014805900b9001e006800100c2007c013878d0006524c4c7892b132e227c4ca80630e2e010c00793a30f9e010432a8009002200e496c9355240a00940ca81970ece006422595011896001c00e82cb00c9002600087f300f9001600087f3001e003401380030f6a1ecc014804530ee4e8c2758063054a00540084001801a009c0018009007a002c99199b90d8e00143c6801126e626544a4862d131e45bc4958051005200048a58062800b009c3c68003001200f400599b90d8e4c8c0089373132a2524007800d000a018c009823b002a1f6c7d392df07ea182c0a88018802b1ecc6394013804e000c004803d00160034002806333724cd41ea803a80170034004805100ce009c001803d266a0bec1af8a1300c6004c005807700ea00ea009c04109ba00aa005c00d001201440138003007a019c17d8a1300c654344cb89030606002c2b7857f0e8a0044b9284ab30f200ea005c23b2912000a004c009001e003401380031dba)) (q (ReplayFast.packedGroup 3 0x14b43f8877d0012002c0da81ab0366003403780010ade010405c981b232a071c7df8c3900e62342006c0052296000c3148f4900d9002ec388004801300140038009139e031438d80788013001400380090016003438d8739022634e2006c52d0fe228dc3828b2d043d002e00480050e7e09ea004c005035e06cc004869d146e00ca004d7a9000900060138005000e004438a8003000209e401e80830379001e38f878126462b44c7f88d306720b7494b821f018900160028001004e000c681802f0ca6001c00891e5139a4d9c93384671026346c3998bdf001233dca45811b0f2a02342218d152f7a22ec13c4009805e) (ReplayFast.packedGroup 1 0x47000a000400398a50005001e91680048007017c01890ec800300148a580070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42290 : (runProg 6 (evenMask 217) (s42290,get4 s42290 0) p42290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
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
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h96 h103 h110 h111 h112 h120 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s42290 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3184 u46 46) u64 64),(R (R Z7349 u46 46) u110 110),(R u1 Z4 1)⟩,⟨Z719,(R Z4242 u124 124),Z719,Z719⟩,⟨(R Z1415 u32 32),Z5319,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2237 u111 111),(R (R Z6218 u46 46) u110 110),(R Z2237 u111 111),(R Z2237 u111 111)⟩⟩,⟨⟨(R u68 Z172 68),Z3470,(R (R (R Z7563 u46 46) u64 64) u110 110),(R u68 Z172 68)⟩,⟨Z940,(R (R Z4445 u32 32) u96 96),Z940,Z940⟩,⟨Z1592,(R Z5478 u124 124),Z1592,Z1592⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6502,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z3671,(R (R Z7833 u46 46) u110 110),(R u68 Z379 68)⟩,⟨Z1110,Z4706,Z1110,Z1110⟩,⟨(R u4 Z1837 4),(R (R Z5627 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2741 117),(R Z6803 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3860,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1279 121),Z5076,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u103 Z2060 103),(R Z5814 u124 124),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2941 121),Z7107,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3259 u119 119),(R (R Z7419 u46 46) u110 110),(R u65 Z25 65)⟩,⟨(R Z753 u111 111),Z4310,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1459,Z5357,Z1459,Z1459⟩,⟨Z2267,(R Z6282 u111 111),Z2267,Z2267⟩⟩,⟨⟨(R u65 Z218 65),Z3534,(R (R Z7631 u64 64) u111 111),(R u65 Z218 65)⟩,⟨(R u4 Z976 4),(R (R Z4467 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1692 65),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2601,Z6578,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z431 65),Z3722,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1134,Z4951,Z1134,Z1134⟩,⟨(R u53 Z1891 53),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6909,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R Z620 u14 14),Z3882,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1316,Z5130,Z1316,Z1316⟩,⟨(R u121 Z2121 121),Z5962,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2977 121),(R (R Z7184 u46 46) u110 110),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3353,(R (R Z7464 u46 46) u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u1 Z814 1),Z4362,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1499,(R Z5401 u112 112),Z1499,Z1499⟩,⟨(R Z2320 u46 46),Z6350,(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩,⟨⟨Z302,Z3574,Z7707,Z302⟩,⟨(R u68 Z1013 68),(R Z4594 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1746,Z5564,Z1746,Z1746⟩,⟨(R Z2661 u119 119),(R Z6662 u111 111),(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨Z490,Z3762,Z490,Z490⟩,⟨Z1167,(R (R Z4985 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z1949 u46 46),(R (R Z5690 u112 112) u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2902 120),Z6948,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z644,(R Z4094 u112 112),Z644,Z644⟩,⟨Z1342,Z5212,Z1342,Z1342⟩,⟨(R Z2162 u46 46),Z6042,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3014 57),Z7218,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3413,Z7504,(R u4 Z155 4)⟩,⟨Z891,(R (R Z4423 u32 32) u96 96),Z891,Z891⟩,⟨(R u78 Z1545 78),(R (R (R Z5440 u32 32) u96 96) u124 124),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2417,Z6430,Z2417,Z2417⟩⟩,⟨⟨(R u4 Z341 4),Z3599,(R (R (R Z7765 u46 46) u64 64) u110 110),(R u4 Z341 4)⟩,⟨(R u117 Z1065 117),Z4646,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z1797 103),(R (R Z5609 u32 32) u96 96),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2716 u124 124),(R Z6710 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z541,Z3801,Z541,Z541⟩,⟨(R u120 Z1224 120),(R Z5026 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u103 Z2010 103),(R Z5769 u112 112),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z2925 57),(R Z7034 u111 111),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4142,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1375,(R (R Z5245 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2195,Z6126,Z2195,Z2195⟩,⟨(R Z3077 u64 64),(R Z7269 u111 111),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3208 u110 110),(R Z7369 u64 64),(R u1 Z9 1)⟩,⟨Z725,Z4258,Z725,Z725⟩,⟨Z1422,(R (R Z5340 u32 32) u96 96),Z1422,Z1422⟩,⟨(R Z2241 u111 111),(R Z6232 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3488,Z7580,(R u1 Z176 1)⟩,⟨Z952,(R (R Z4450 u32 32) u96 96),Z952,Z952⟩,⟨Z1596,(R Z5488 u112 112),Z1596,Z1596⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6518 u46 46) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z395 1),Z3691,(R (R Z7844 u46 46) u110 110),(R u1 Z395 1)⟩,⟨Z1116,Z4730,Z1116,Z1116⟩,⟨(R u68 Z1853 68),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R Z6826 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3864,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1289,(R Z5099 u124 124),Z1289,Z1289⟩,⟨(R u120 Z2072 120),(R Z5825 u124 124),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2945 121),(R (R Z7124 u46 46) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R Z7430 u46 46) u110 110),(R u65 Z29 65)⟩,⟨(R Z757 u111 111),(R (R Z4318 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1472,Z5373,Z1472,Z1472⟩,⟨(R (R Z2289 u112 112) u124 124),Z6302,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩⟩,⟨⟨(R Z249 u14 14),Z3543,(R (R Z7648 u46 46) u110 110),(R Z249 u14 14)⟩,⟨(R u4 Z984 4),Z4506,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1706,(R (R Z5519 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2609,(R Z6597 u64 64),Z2609,Z2609⟩⟩,⟨⟨Z456,Z3729,Z456,Z456⟩,⟨Z1146,Z4960,Z1146,Z1146⟩,⟨(R u117 Z1907 117),Z5666,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),Z6915,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u78 Z628 78),Z3886,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1326,Z5151,Z1326,Z1326⟩,⟨(R u121 Z2128 121),Z5978,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2981 121),Z7191,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3372,(R (R Z7475 u46 46) u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z845 65),(R (R Z4371 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1509,Z5411,Z1509,Z1509⟩,⟨(R (R Z2344 u110 110) u111 111),Z6366,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩⟩,⟨⟨Z315,Z3581,(R (R (R Z7727 u46 46) u110 110) u111 111),Z315⟩,⟨Z1023,Z4602,Z1023,Z1023⟩,⟨Z1755,Z5575,Z1755,Z1755⟩,⟨Z2668,(R Z6677 u111 111),Z2668,Z2668⟩⟩,⟨⟨Z515,Z3778,Z515,Z515⟩,⟨(R Z1179 u119 119),(R (R Z4990 u32 32) u96 96),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨Z1957,Z5701,Z1957,Z1957⟩,⟨(R u120 (R Z2906 u119 119) 120),(R Z6979 u111 111),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4112 u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1347,(R (R Z5222 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2177,Z6058,Z2177,Z2177⟩,⟨(R u121 Z3038 121),(R Z7235 u111 111),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3420,Z7517,(R u68 Z160 68)⟩,⟨Z899,(R (R Z4431 u32 32) u96 96),Z899,Z899⟩,⟨Z1564,Z5446,Z1564,Z1564⟩,⟨Z2461,(R Z6446 u64 64),Z2461,Z2461⟩⟩,⟨⟨(R u4 Z351 4),Z3613,(R Z7790 u64 64),(R u4 Z351 4)⟩,⟨Z1076,(R Z4656 u112 112),Z1076,Z1076⟩,⟨Z1805,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1805,Z1805⟩,⟨(R u53 Z2724 53),Z6720,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z546,Z3808,Z546,Z546⟩,⟨(R u57 Z1242 57),Z5030,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R u103 Z2027 103) u111 111) u119 119),(R Z5776 u124 124),(R (R (R u103 Z2027 103) u111 111) u119 119),(R (R (R u103 Z2027 103) u111 111) u119 119)⟩,⟨(R u57 Z2929 57),Z7068,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z707,(R Z4162 u112 112),Z707,Z707⟩,⟨Z1388,(R Z5274 u124 124),Z1388,Z1388⟩,⟨Z2207,(R (R Z6154 u46 46) u110 110),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7284 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3231,(R (R (R Z7394 u46 46) u64 64) u110 110),(R u1 Z15 1)⟩,⟨Z734,Z4266,Z734,Z734⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5345 u32 32) u96 96) u112 112),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2247,Z6249,Z2247,Z2247⟩⟩,⟨⟨(R u1 Z193 1),Z3498,Z7588,(R u1 Z193 1)⟩,⟨Z961,(R (R (R Z4459 u32 32) u96 96) u124 124),Z961,Z961⟩,⟨(R Z1600 u96 96),(R Z5496 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2574,(R Z6530 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z415 65),Z3708,(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),(R u65 Z415 65)⟩,⟨Z1121,(R (R Z4924 u32 32) u96 96),Z1121,Z1121⟩,⟨(R u68 Z1860 68),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R (R (R Z6878 u46 46) u110 110) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3874,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1300,(R (R Z5118 u32 32) u96 96),Z1300,Z1300⟩,⟨(R u57 Z2093 57),(R (R Z5844 u112 112) u124 124),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2949 57),(R (R Z7133 u46 46) u110 110),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3325,(R (R Z7440 u46 46) u110 110),(R u65 Z33 65)⟩,⟨(R (R Z779 u14 14) u32 32),Z4329,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1476,Z5380,Z1476,Z1476⟩,⟨(R (R Z2293 u112 112) u124 124),Z6318,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z263 78),Z3550,(R (R (R Z7684 u46 46) u64 64) u110 110),(R u78 Z263 78)⟩,⟨(R u4 Z990 4),Z4566,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1726,(R Z5544 u112 112),Z1726,Z1726⟩,⟨Z2621,Z6622,Z2621,Z2621⟩⟩,⟨⟨(R u78 Z467 78),Z3738,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1151,Z4971,Z1151,Z1151⟩,⟨(R u117 Z1914 117),Z5679,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2819 53),(R Z6931 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z633 78),Z4066,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1331,(R Z5162 u124 124),Z1331,Z1331⟩,⟨Z2140,Z6002,Z2140,Z2140⟩,⟨(R u57 Z3000 57),(R (R Z7198 u46 46) u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3378,(R (R Z7484 u46 46) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z859,Z4382,Z859,Z859⟩,⟨Z1531,Z5425,Z1531,Z1531⟩,⟨Z2402,(R (R Z6386 u46 46) u110 110),Z2402,Z2402⟩⟩,⟨⟨(R u103 Z322 103),Z3586,(R (R Z7737 u46 46) u110 110),(R u103 Z322 103)⟩,⟨(R u53 Z1036 53),Z4619,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1763,(R (R Z5590 u32 32) u96 96),Z1763,Z1763⟩,⟨Z2680,(R Z6686 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z525,Z3784,Z525,Z525⟩,⟨Z1183,Z5001,Z1183,Z1183⟩,⟨(R Z1971 u110 110),Z5755,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 (R Z2910 u119 119) 120),(R (R Z7005 u46 46) u110 110),(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨(R u78 Z689 78),Z4122,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1363,(R (R Z5235 u32 32) u96 96),Z1363,Z1363⟩,⟨(R Z2184 u110 110),Z6082,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨Z3060,(R Z7247 u64 64),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3427,Z7526,(R u68 Z164 68)⟩,⟨Z911,(R (R Z4437 u32 32) u96 96),Z911,Z911⟩,⟨Z1568,Z5464,Z1568,Z1568⟩,⟨(R Z2476 u46 46),Z6474,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u68 Z365 68),Z3635,(R (R Z7799 u46 46) u110 110),(R u68 Z365 68)⟩,⟨Z1093,(R Z4670 u112 112),Z1093,Z1093⟩,⟨(R u4 Z1822 4),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),(R Z6763 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3835,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1256,Z5035,Z1256,Z1256⟩,⟨Z2041,(R Z5787 u124 124),Z2041,Z2041⟩,⟨(R u121 Z2933 121),(R Z7079 u111 111),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z711,Z4182,Z711,Z711⟩,⟨Z1392,(R (R Z5295 u112 112) u124 124),Z1392,Z1392⟩,⟨Z2214,Z6174,Z2214,Z2214⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7291 u64 64) u111 111),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3235 u64 64),(R (R Z7407 u46 46) u110 110),(R u65 Z21 65)⟩,⟨Z743,Z4290,Z743,Z743⟩,⟨Z1447,(R (R Z5350 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2259,Z6266,Z2259,Z2259⟩⟩,⟨⟨(R u65 Z208 65),Z3527,(R (R Z7623 u46 46) u110 110),(R u65 Z208 65)⟩,⟨Z968,(R (R Z4463 u32 32) u96 96),Z968,Z968⟩,⟨(R Z1604 u96 96),(R (R Z5509 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2584,(R (R Z6553 u46 46) u110 110),Z2584,Z2584⟩⟩,⟨⟨(R u65 Z424 65),Z3715,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1126,Z4938,Z1126,Z1126⟩,⟨Z1871,(R (R Z5642 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2763 53),(R (R Z6897 u46 46) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z614,Z3878,Z614,Z614⟩,⟨Z1311,(R (R Z5122 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u121 Z2112 121),Z5862,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2953 57),(R (R Z7159 u46 46) u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3339,(R (R Z7457 u46 46) u110 110),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z784 u14 14) u32 32),(R Z4342 u112 112),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1495,(R Z5387 u124 124),Z1495,Z1495⟩,⟨Z2310,(R (R Z6334 u46 46) u110 110),Z2310,Z2310⟩⟩,⟨⟨Z270,Z3566,(R (R Z7693 u46 46) u110 110),Z270⟩,⟨(R u68 Z1006 68),Z4584,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1736,(R Z5556 u124 124),Z1736,Z1736⟩,⟨Z2637,Z6646,Z2637,Z2637⟩⟩,⟨⟨(R u78 Z478 78),Z3756,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1158,(R (R Z4981 u32 32) u96 96),Z1158,Z1158⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨(R u120 Z2898 120),Z6940,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z638,(R (R Z4072 u32 32) u96 96),Z638,Z638⟩,⟨Z1338,Z5202,Z1338,Z1338⟩,⟨(R Z2158 u46 46),Z6022,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z3010 57),Z7204,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3385,(R Z7488 u64 64),(R u4 Z144 4)⟩,⟨Z882,Z4398,Z882,Z882⟩,⟨Z1535,(R (R Z5435 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2408,Z6406,Z2408,Z2408⟩⟩,⟨⟨Z334,Z3593,(R (R Z7755 u46 46) u110 110),Z334⟩,⟨(R u117 Z1058 117),Z4630,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1788 u39 39),(R (R (R Z5595 u32 32) u96 96) u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 Z2698 120),(R (R (R Z6697 u46 46) u64 64) u110 110),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z532,Z3792,Z532,Z532⟩,⟨Z1211,Z5019,Z1211,Z1211⟩,⟨(R Z1975 u110 110),Z5760,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2918 57),(R (R Z7027 u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4137 u32 32) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1370,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1370,Z1370⟩,⟨(R Z2188 u110 110),(R Z6098 u64 64),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3073 u64 64),(R Z7254 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3445,(R (R Z7557 u46 46) u110 110),(R u68 Z168 68)⟩,⟨Z916,(R (R (R Z4441 u32 32) u96 96) u112 112),Z916,Z916⟩,⟨Z1572,(R Z5470 u124 124),Z1572,Z1572⟩,⟨(R (R Z2480 u46 46) u64 64),Z6494,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z3645,(R (R Z7823 u46 46) u110 110),(R u68 Z372 68)⟩,⟨Z1103,(R Z4682 u124 124),Z1103,Z1103⟩,⟨(R u4 Z1831 4),(R (R Z5623 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),(R Z6790 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3841,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1271 121),(R Z5048 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z5799 u112 112) u124 124),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u121 Z2937 121),(R (R Z7091 u46 46) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z715,(R (R Z4203 u32 32) u96 96),Z715,Z715⟩,⟨Z1403,(R (R Z5314 u32 32) u96 96),Z1403,Z1403⟩,⟨Z2223,Z6190,Z2223,Z2223⟩,⟨(R Z3180 u64 64),(R (R Z7303 u46 46) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3205 u110 110),(R Z7350 u111 111),(R u1 Z5 1)⟩,⟨Z720,Z4248,Z720,Z720⟩,⟨Z1418,Z5321,Z1418,Z1418⟩,⟨(R Z2238 u111 111),(R Z6222 u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩⟩,⟨⟨(R u68 Z173 68),Z3471,Z7567,(R u68 Z173 68)⟩,⟨Z941,(R (R Z4446 u32 32) u96 96),Z941,Z941⟩,⟨Z1593,Z5482,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6510,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z387,Z3675,(R (R (R Z7837 u46 46) u110 110) u111 111),Z387⟩,⟨Z1113,Z4707,Z1113,Z1113⟩,⟨(R u4 Z1838 4),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),Z6807,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3861,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 Z1280 121),(R (R Z5089 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z5815 u124 124),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u121 Z2942 121),Z7108,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3261 u111 111) u119 119),(R Z7422 u64 64),(R u65 Z26 65)⟩,⟨(R Z754 u111 111),Z4313,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1469,Z5358,Z1469,Z1469⟩,⟨Z2268,Z6286,Z2268,Z2268⟩⟩,⟨⟨(R u65 Z219 65),Z3538,Z7633,(R u65 Z219 65)⟩,⟨(R u4 Z978 4),(R (R Z4468 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u65 Z1694 65),(R (R Z5515 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,Z6581,Z2602,Z2602⟩⟩,⟨⟨Z436,Z3725,Z436,Z436⟩,⟨Z1135,(R (R Z4953 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u117 (R u103 Z1900 103) 117),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2784 117),Z6910,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z621 u14 14),Z3883,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1319,(R Z5131 u112 112),Z1319,Z1319⟩,⟨(R u121 Z2123 121),Z5966,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2978 121),(R Z7187 u64 64),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3355,(R Z7465 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u1 Z819 1),Z4364,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1500,(R Z5402 u112 112),Z1500,Z1500⟩,⟨Z2321,Z6354,Z2321,Z2321⟩⟩,⟨⟨(R Z303 u39 39),Z3575,(R Z7717 u64 64),(R Z303 u39 39)⟩,⟨(R u68 Z1015 68),(R Z4596 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1749,(R Z5566 u112 112),Z1749,Z1749⟩,⟨(R Z2662 u119 119),Z6666,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨Z493,Z3763,Z493,Z493⟩,⟨Z1169,(R (R Z4986 u32 32) u96 96),Z1169,Z1169⟩,⟨(R Z1950 u46 46),(R Z5695 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2903 120),(R Z6956 u111 111),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z651,(R Z4096 u112 112),Z651,Z651⟩,⟨Z1343,Z5214,Z1343,Z1343⟩,⟨Z2166,Z6046,Z2166,Z2166⟩,⟨(R u57 Z3015 57),(R (R Z7223 u46 46) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3415,(R Z7509 u111 111),(R u4 Z157 4)⟩,⟨Z892,(R (R Z4424 u32 32) u96 96),Z892,Z892⟩,⟨(R u78 Z1546 78),(R (R Z5441 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2420,(R (R Z6434 u46 46) u110 110),Z2420,Z2420⟩⟩,⟨⟨(R u4 Z345 4),Z3601,(R (R Z7778 u46 46) u110 110),(R u4 Z345 4)⟩,⟨(R u117 Z1067 117),Z4648,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1799,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1799,Z1799⟩,⟨(R u53 Z2721 53),Z6716,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z543,Z3803,Z543,Z543⟩,⟨(R Z1229 u96 96),Z5027,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u103 Z2016 103),(R (R Z5771 u112 112) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u57 Z2926 57),Z7038,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4150,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1377,(R (R Z5246 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2196,Z6130,Z2196,Z2196⟩,⟨(R Z3078 u64 64),(R (R Z7274 u46 46) u110 110),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3209 u110 110),(R (R Z7388 u46 46) u110 110),(R u1 Z11 1)⟩,⟨Z730,(R (R Z4261 u32 32) u96 96),Z730,Z730⟩,⟨Z1423,(R (R Z5342 u32 32) u96 96),Z1423,Z1423⟩,⟨Z2242,Z6234,Z2242,Z2242⟩⟩,⟨⟨(R u1 Z180 1),Z3489,(R (R Z7584 u46 46) u110 110),(R u1 Z180 1)⟩,⟨Z954,(R (R Z4452 u32 32) u96 96),Z954,Z954⟩,⟨Z1597,(R (R Z5491 u112 112) u124 124),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6519 u46 46) u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z396 1),Z3692,(R (R (R Z7845 u46 46) u64 64) u110 110),(R u1 Z396 1)⟩,⟨Z1117,Z4731,Z1117,Z1117⟩,⟨(R u68 Z1854 68),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R u117 Z2752 117) u119 119),(R Z6838 u64 64),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R u68 Z587 68),Z3866,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1290,(R (R Z5102 u32 32) u96 96),Z1290,Z1290⟩,⟨Z2083,Z5830,Z2083,Z2083⟩,⟨Z2946,(R Z7127 u64 64),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,(R Z7431 u111 111),(R u65 Z30 65)⟩,⟨Z758,(R (R Z4319 u32 32) u96 96),Z758,Z758⟩,⟨Z1473,Z5376,Z1473,Z1473⟩,⟨(R Z2290 u112 112),Z6306,(R Z2290 u112 112),(R Z2290 u112 112)⟩⟩,⟨⟨(R Z250 u14 14),Z3546,(R (R Z7674 u46 46) u110 110),(R Z250 u14 14)⟩,⟨(R u4 Z986 4),Z4510,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1712,(R (R Z5520 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2610,(R Z6600 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R Z461 u14 14),Z3733,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1147,Z4961,Z1147,Z1147⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5667,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2788 117),(R Z6916 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z629 78),Z3907,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1327,Z5152,Z1327,Z1327⟩,⟨Z2131,Z5982,Z2131,Z2131⟩,⟨(R u121 Z2982 121),Z7193,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3373,(R (R Z7479 u46 46) u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z849 65),(R (R Z4372 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1518,(R Z5416 u124 124),Z1518,Z1518⟩,⟨(R (R Z2345 u110 110) u111 111),Z6374,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩⟩,⟨⟨(R u103 Z316 103),Z3582,(R (R Z7728 u46 46) u110 110),(R u103 Z316 103)⟩,⟨(R u53 Z1027 53),Z4604,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1760,(R Z5584 u124 124),Z1760,Z1760⟩,⟨Z2670,(R Z6678 u111 111),Z2670,Z2670⟩⟩,⟨⟨Z517,Z3780,Z517,Z517⟩,⟨(R Z1180 u119 119),Z4996,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨Z1962,(R Z5705 u124 124),Z1962,Z1962⟩,⟨(R u120 (R Z2907 u119 119) 120),(R (R Z6988 u46 46) u110 110),(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨(R u78 Z683 78),Z4116,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1349,Z5226,Z1349,Z1349⟩,⟨Z2178,Z6066,Z2178,Z2178⟩,⟨(R u121 Z3039 121),Z7238,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3422,(R (R Z7518 u46 46) u110 110),(R u68 Z161 68)⟩,⟨Z901,(R (R Z4432 u32 32) u96 96),Z901,Z901⟩,⟨Z1565,Z5449,Z1565,Z1565⟩,⟨Z2463,Z6450,Z2463,Z2463⟩⟩,⟨⟨(R u4 Z352 4),Z3620,(R (R (R Z7791 u46 46) u110 110) u111 111),(R u4 Z352 4)⟩,⟨Z1087,(R (R Z4661 u112 112) u124 124),Z1087,Z1087⟩,⟨(R u103 Z1808 103),(R (R Z5615 u32 32) u96 96),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2725 53),(R Z6728 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3823,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 Z1248 57),Z5031,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u103 Z2028 103) u111 111) u119 119),(R Z5780 u124 124),(R (R (R u103 Z2028 103) u111 111) u119 119),(R (R (R u103 Z2028 103) u111 111) u119 119)⟩,⟨(R u121 Z2930 121),Z7071,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z708,Z4166,Z708,Z708⟩,⟨Z1389,(R Z5282 u124 124),Z1389,Z1389⟩,⟨Z2210,Z6162,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7287 u46 46) u110 110) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3232 u64 64),(R (R Z7396 u64 64) u111 111),(R u1 Z16 1)⟩,⟨Z736,Z4274,Z736,Z736⟩,⟨(R Z1444 u124 124),(R (R Z5346 u32 32) u96 96),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2248,Z6250,Z2248,Z2248⟩⟩,⟨⟨(R u65 Z202 65),Z3500,(R (R Z7593 u46 46) u110 110),(R u65 Z202 65)⟩,⟨Z964,(R (R (R Z4460 u32 32) u96 96) u124 124),Z964,Z964⟩,⟨(R Z1601 u96 96),Z5498,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2576,Z6542,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z418 65),Z3710,(R (R (R Z7851 u46 46) u64 64) u110 110),(R u65 Z418 65)⟩,⟨Z1123,Z4925,Z1123,Z1123⟩,⟨(R u68 Z1862 68),(R (R Z5638 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2760 53),(R (R (R Z6880 u46 46) u64 64) u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z595,Z3875,Z595,Z595⟩,⟨Z1302,(R (R Z5119 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u57 Z2095 57),(R Z5845 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2950 57),(R Z7134 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,(R Z7441 u111 111),(R u65 Z34 65)⟩,⟨(R Z780 u14 14),Z4330,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1484,Z5381,Z1484,Z1484⟩,⟨(R (R Z2294 u112 112) u124 124),Z6322,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨Z264,Z3555,Z7688,Z264⟩,⟨(R u68 Z999 68),Z4570,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1729,(R Z5548 u124 124),Z1729,Z1729⟩,⟨Z2623,Z6634,Z2623,Z2623⟩⟩,⟨⟨(R u78 Z472 78),Z3739,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1154,Z4973,Z1154,Z1154⟩,⟨(R u117 Z1917 117),(R Z5680 u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2821 53),Z6934,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4069 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1335,(R (R Z5175 u112 112) u124 124),Z1335,Z1335⟩,⟨Z2145,Z6006,Z2145,Z2145⟩,⟨(R u57 Z3001 57),(R Z7199 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3380,(R (R (R Z7485 u46 46) u64 64) u110 110),(R u68 (R u65 Z116 65) 68)⟩,⟨Z864,Z4386,Z864,Z864⟩,⟨(R u78 Z1532 78),(R (R Z5431 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2404,(R Z6390 u111 111),Z2404,Z2404⟩⟩,⟨⟨(R u103 Z323 103),Z3587,(R (R Z7744 u46 46) u110 110),(R u103 Z323 103)⟩,⟨(R u53 Z1038 53),(R Z4622 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1764,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1764,Z1764⟩,⟨Z2681,(R (R (R Z6689 u46 46) u110 110) u111 111),Z2681,Z2681⟩⟩,⟨⟨Z526,Z3786,Z526,Z526⟩,⟨Z1185,Z5012,Z1185,Z1185⟩,⟨(R Z1972 u110 110),Z5756,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2914 57),(R Z7008 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4126,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1364,(R (R Z5237 u32 32) u96 96),Z1364,Z1364⟩,⟨(R Z2185 u110 110),(R (R Z6086 u46 46) u110 110),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3061,Z7248,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3430,(R (R Z7527 u46 46) u110 110),(R u68 Z165 68)⟩,⟨Z913,(R (R Z4438 u32 32) u96 96),Z913,Z913⟩,⟨Z1569,(R Z5466 u112 112),Z1569,Z1569⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6478 u46 46) u110 110),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z3641,(R (R Z7808 u46 46) u110 110),(R u68 Z366 68)⟩,⟨Z1098,(R Z4672 u112 112),Z1098,Z1098⟩,⟨(R u4 Z1825 4),(R (R Z5619 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),(R Z6778 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3837,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 Z1265 121),(R Z5036 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2045,(R Z5789 u112 112),Z2045,Z2045⟩,⟨(R u121 Z2934 121),Z7083,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z712,Z4190,Z712,Z712⟩,⟨Z1393,(R Z5296 u112 112),Z1393,Z1393⟩,⟨Z2215,Z6178,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7293,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3237,(R Z7408 u111 111),(R u65 Z22 65)⟩,⟨Z745,Z4294,Z745,Z745⟩,⟨Z1448,(R (R Z5351 u32 32) u96 96),Z1448,Z1448⟩,⟨Z2261,Z6270,Z2261,Z2261⟩⟩,⟨⟨(R u65 Z212 65),Z3528,(R Z7624 u111 111),(R u65 Z212 65)⟩,⟨Z969,(R (R Z4464 u32 32) u96 96),Z969,Z969⟩,⟨(R u1 Z1663 1),(R (R Z5511 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2585,(R (R Z6554 u46 46) u110 110),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z427 65),Z3716,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1127,(R (R Z4939 u32 32) u96 96),Z1127,Z1127⟩,⟨(R u53 Z1879 53),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6898 u111 111),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z615,Z3879,Z615,Z615⟩,⟨Z1312,(R (R (R Z5124 u32 32) u96 96) u124 124),Z1312,Z1312⟩,⟨(R u121 Z2115 121),Z5868,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2954 57),(R (R (R Z7167 u46 46) u110 110) u111 111),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3341,(R Z7460 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u78 Z785 78),Z4346,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1496,Z5389,Z1496,Z1496⟩,⟨(R Z2316 u46 46),(R Z6338 u111 111),(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩,⟨⟨(R u78 Z274 78),Z3568,(R Z7694 u111 111),(R u78 Z274 78)⟩,⟨(R u68 Z1008 68),Z4586,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1741,Z5557,Z1741,Z1741⟩,⟨Z2639,(R Z6650 u64 64),Z2639,Z2639⟩⟩,⟨⟨(R u78 Z479 78),Z3758,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1160,(R (R Z4982 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z1945 u46 46),Z5686,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2899 120),(R (R Z6942 u46 46) u110 110),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z639,Z4076,Z639,Z639⟩,⟨Z1339,Z5207,Z1339,Z1339⟩,⟨(R Z2159 u46 46),Z6030,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z3011 57),(R (R Z7211 u46 46) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3386,Z7490,(R u4 Z152 4)⟩,⟨Z885,Z4418,Z885,Z885⟩,⟨(R u78 Z1536 78),(R (R (R Z5436 u32 32) u96 96) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2411,Z6418,Z2411,Z2411⟩⟩,⟨⟨(R u4 Z335 4),Z3594,(R (R Z7759 u46 46) u110 110),(R u4 Z335 4)⟩,⟨(R u117 Z1059 117),Z4632,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1789,(R (R Z5596 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u120 Z2699 120),(R (R (R Z6698 u46 46) u64 64) u110 110),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨Z535,Z3797,Z535,Z535⟩,⟨(R u120 Z1212 120),Z5021,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z1976 u110 110),Z5763,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2920 57),(R Z7028 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4138 u32 32) u96 96),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1372,(R (R Z5241 u32 32) u96 96),Z1372,Z1372⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨(R Z3074 u64 64),(R (R Z7261 u46 46) u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3446,(R Z7558 u111 111),(R u68 Z169 68)⟩,⟨Z917,(R (R (R Z4442 u32 32) u96 96) u112 112),Z917,Z917⟩,⟨Z1573,Z5473,Z1573,Z1573⟩,⟨Z2507,Z6497,Z2507,Z2507⟩⟩,⟨⟨(R u68 Z373 68),Z3647,(R Z7824 u111 111),(R u68 Z373 68)⟩,⟨Z1104,Z4690,Z1104,Z1104⟩,⟨(R u4 Z1833 4),(R (R Z5624 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R Z6792 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3854,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1274 121),Z5049,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z5801 u112 112),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u121 Z2938 121),(R Z7094 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z716,(R (R Z4204 u32 32) u96 96),Z716,Z716⟩,⟨Z1404,Z5315,Z1404,Z1404⟩,⟨Z2224,Z6206,Z2224,Z2224⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7306 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3206,(R Z7352 u64 64),(R u1 Z7 1)⟩,⟨Z722,Z4250,Z722,Z722⟩,⟨(R Z1419 u32 32),(R (R Z5327 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2239,Z6226,Z2239,Z2239⟩⟩,⟨⟨(R u68 Z174 68),Z3472,Z7576,(R u68 Z174 68)⟩,⟨Z942,(R (R Z4447 u32 32) u96 96),Z942,Z942⟩,⟨Z1594,Z5483,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6514,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3677,(R (R (R Z7839 u46 46) u64 64) u110 110),(R u1 Z389 1)⟩,⟨Z1114,(R Z4722 u124 124),Z1114,Z1114⟩,⟨(R u68 Z1848 68),(R (R Z5630 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z6809,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3862,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1282,Z5090,Z1282,Z1282⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z5822 u112 112),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u121 Z2943 121),(R (R Z7114 u46 46) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z3263 u111 111) u119 119),Z7428,(R u65 Z27 65)⟩,⟨(R Z755 u111 111),Z4314,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1470,(R Z5360 u124 124),Z1470,Z1470⟩,⟨Z2270,Z6294,Z2270,Z2270⟩⟩,⟨⟨Z225,Z3539,(R (R Z7639 u46 46) u110 110),Z225⟩,⟨(R u4 Z980 4),Z4483,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u65 Z1700 65),(R (R Z5516 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2607,(R Z6590 u111 111),Z2607,Z2607⟩⟩,⟨⟨Z440,Z3726,Z440,Z440⟩,⟨Z1140,Z4954,Z1140,Z1140⟩,⟨(R u117 Z1903 117),(R (R Z5652 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),(R (R Z6913 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3884,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1322,(R Z5135 u124 124),Z1322,Z1322⟩,⟨(R u121 Z2125 121),Z5970,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2979 121),Z7189,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3357,(R (R Z7470 u46 46) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z840 65),(R (R Z4369 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1505,Z5403,Z1505,Z1505⟩,⟨Z2339,Z6358,Z2339,Z2339⟩⟩,⟨⟨(R Z304 u39 39),Z3577,(R (R Z7719 u46 46) u110 110),(R Z304 u39 39)⟩,⟨(R u68 Z1016 68),Z4598,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1750,(R (R Z5569 u112 112) u124 124),Z1750,Z1750⟩,⟨(R Z2665 u119 119),(R (R Z6673 u46 46) u110 110),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z512,Z3775,Z512,Z512⟩,⟨(R Z1177 u119 119),(R (R (R Z4988 u32 32) u96 96) u124 124),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z1951,(R Z5699 u124 124),Z1951,Z1951⟩,⟨(R u120 Z2904 120),Z6971,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u78 Z679 78),Z4098,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1344,Z5217,Z1344,Z1344⟩,⟨Z2171,Z6050,Z2171,Z2171⟩,⟨(R u121 Z3036 121),(R Z7226 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3417,Z7514,(R u4 Z158 4)⟩,⟨Z895,(R (R Z4429 u32 32) u96 96),Z895,Z895⟩,⟨(R Z1548 u96 96),(R (R Z5442 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2426 u39 39),(R Z6438 u111 111),(R Z2426 u39 39),(R Z2426 u39 39)⟩⟩,⟨⟨(R u4 Z346 4),Z3602,(R (R Z7787 u46 46) u110 110),(R u4 Z346 4)⟩,⟨(R u117 Z1069 117),(R Z4651 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z1802 103),(R (R Z5611 u32 32) u96 96),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2722 53),Z6717,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z544,Z3805,Z544,Z544⟩,⟨Z1235,Z5028,Z1235,Z1235⟩,⟨(R (R (R u103 Z2024 103) u111 111) u119 119),(R Z5773 u112 112),(R (R (R u103 Z2024 103) u111 111) u119 119),(R (R (R u103 Z2024 103) u111 111) u119 119)⟩,⟨(R u57 Z2927 57),Z7048,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z705,Z4154,Z705,Z705⟩,⟨Z1384,(R Z5255 u124 124),Z1384,Z1384⟩,⟨Z2198,Z6142,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7279 u46 46) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3211,(R Z7389 u111 111),(R u1 Z12 1)⟩,⟨Z732,(R (R Z4262 u32 32) u96 96),Z732,Z732⟩,⟨(R Z1441 u96 96),(R (R Z5343 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2243,Z6238,Z2243,Z2243⟩⟩,⟨⟨(R u1 Z181 1),Z3493,Z7586,(R u1 Z181 1)⟩,⟨Z956,(R (R (R Z4457 u32 32) u96 96) u124 124),Z956,Z956⟩,⟨Z1598,(R Z5492 u112 112),Z1598,Z1598⟩,⟨Z2560,(R Z6521 u111 111),Z2560,Z2560⟩⟩,⟨⟨(R u1 Z398 1),Z3696,(R (R Z7847 u64 64) u111 111),(R u1 Z398 1)⟩,⟨Z1118,(R (R Z4908 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u68 Z1857 68),(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,(R (R Z6852 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z589 68),Z3868,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1291,(R (R Z5115 u32 32) u96 96),Z1291,Z1291⟩,⟨(R u57 Z2086 57),(R Z5835 u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z7131,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3319,Z7434,(R u65 Z31 65)⟩,⟨Z765,(R (R Z4320 u32 32) u96 96),Z765,Z765⟩,⟨Z1474,Z5377,Z1474,Z1474⟩,⟨(R (R Z2291 u112 112) u124 124),Z6310,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩⟩,⟨⟨(R Z254 u14 14),Z3547,(R (R Z7678 u46 46) u110 110),(R Z254 u14 14)⟩,⟨(R u4 Z987 4),Z4558,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1720,(R Z5529 u124 124),Z1720,Z1720⟩,⟨Z2611,Z6602,Z2611,Z2611⟩⟩,⟨⟨(R Z462 u14 14),Z3735,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1149,(R Z4963 u124 124),Z1149,Z1149⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5669 u124 124),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2789 117),Z6921,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z631 78),Z4052,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1328,(R Z5154 u124 124),Z1328,Z1328⟩,⟨Z2136,Z5990,Z2136,Z2136⟩,⟨(R Z2998 u124 124),Z7194,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3375,(R Z7480 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u65 Z851 65),Z4374,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5417,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2346 u110 110),Z6378,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨(R u103 Z317 103),Z3583,(R (R (R Z7729 u46 46) u64 64) u110 110),(R u103 Z317 103)⟩,⟨(R u53 Z1030 53),Z4616,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1761,(R (R Z5588 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2674,Z6682,Z2674,Z2674⟩⟩,⟨⟨Z518,Z3782,Z518,Z518⟩,⟨(R Z1181 u119 119),Z4997,(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨Z1963,Z5707,Z1963,Z1963⟩,⟨(R u120 (R Z2908 u119 119) 120),(R Z6989 u111 111),(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R u78 Z684 78),Z4118,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1353,Z5227,Z1353,Z1353⟩,⟨Z2182,Z6074,Z2182,Z2182⟩,⟨(R u121 Z3040 121),(R (R Z7244 u46 46) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3424,(R Z7521 u64 64),(R u68 Z162 68)⟩,⟨Z905,(R (R Z4434 u32 32) u96 96),Z905,Z905⟩,⟨Z1566,(R Z5451 u124 124),Z1566,Z1566⟩,⟨Z2472,Z6466,Z2472,Z2472⟩⟩,⟨⟨(R u4 Z353 4),Z3621,(R (R (R Z7793 u46 46) u64 64) u110 110),(R u4 Z353 4)⟩,⟨Z1088,(R Z4666 u112 112),Z1088,Z1088⟩,⟨Z1815,(R (R Z5616 u32 32) u96 96),Z1815,Z1815⟩,⟨(R u53 Z2726 53),Z6734,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3830,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1253 57),(R Z5033 u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R (R u103 Z2029 103) u111 111) u119 119),Z5781,(R (R (R u103 Z2029 103) u111 111) u119 119),(R (R (R u103 Z2029 103) u111 111) u119 119)⟩,⟨(R u121 Z2931 121),Z7072,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z709,Z4170,Z709,Z709⟩,⟨Z1390,Z5287,Z1390,Z1390⟩,⟨Z2212,(R Z6168 u64 64),Z2212,Z2212⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3233 u64 64),Z7400,(R u1 Z18 1)⟩,⟨Z737,Z4282,Z737,Z737⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R Z5347 u32 32) u96 96),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2249,Z6254,Z2249,Z2249⟩⟩,⟨⟨(R u65 Z206 65),Z3501,(R (R Z7601 u46 46) u110 110),(R u65 Z206 65)⟩,⟨Z966,(R (R Z4461 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1602 u96 96),(R Z5500 u124 124),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2581,Z6546,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z421 65),Z3712,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1124,Z4927,Z1124,Z1124⟩,⟨(R u68 Z1863 68),(R (R (R Z5640 u32 32) u96 96) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2761 53),Z6884,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z599,Z3876,Z599,Z599⟩,⟨Z1305,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1305,Z1305⟩,⟨(R u57 Z2100 57),(R (R Z5851 u112 112) u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2951 57),(R (R Z7141 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨Z35,Z3331,(R Z7443 u64 64),Z35⟩,⟨(R (R Z781 u14 14) u32 32),Z4334,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1485,Z5382,Z1485,Z1485⟩,⟨Z2295,Z6326,Z2295,Z2295⟩⟩,⟨⟨(R u78 Z268 78),Z3563,Z7691,(R u78 Z268 78)⟩,⟨(R u68 Z1002 68),(R Z4578 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1734,Z5551,Z1734,Z1734⟩,⟨Z2634,(R (R Z6638 u46 46) u110 110),Z2634,Z2634⟩⟩,⟨⟨(R u78 Z473 78),Z3741,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1155,(R Z4976 u124 124),Z1155,Z1155⟩,⟨Z1924,Z5682,Z1924,Z1924⟩,⟨(R u120 Z2896 120),Z6935,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4070 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1336,Z5193,Z1336,Z1336⟩,⟨Z2151,(R (R Z6014 u46 46) u110 110),Z2151,Z2151⟩,⟨(R u57 Z3002 57),Z7200,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3382,(R Z7486 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z873,Z4390,Z873,Z873⟩,⟨Z1533,(R (R Z5433 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2405,Z6394,Z2405,Z2405⟩⟩,⟨⟨(R u103 Z327 103),Z3589,Z7749,(R u103 Z327 103)⟩,⟨(R u117 Z1053 117),(R Z4624 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1765,(R (R Z5592 u32 32) u96 96),Z1765,Z1765⟩,⟨(R Z2689 u56 56),(R (R (R Z6690 u46 46) u110 110) u111 111),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z529,Z3787,Z529,Z529⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5014 u112 112),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z1973,(R Z5758 u124 124),Z1973,Z1973⟩,⟨(R u57 Z2916 57),(R Z7013 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4130,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1367,(R (R Z5238 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2186,(R Z6090 u111 111),Z2186,Z2186⟩,⟨Z3068,Z7250,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3441,(R Z7528 u111 111),(R u68 Z166 68)⟩,⟨Z914,(R (R Z4439 u32 32) u96 96),Z914,Z914⟩,⟨Z1570,Z5467,Z1570,Z1570⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6481 u111 111),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z3642,(R (R (R Z7812 u46 46) u110 110) u111 111),(R u68 Z367 68)⟩,⟨Z1100,Z4674,Z1100,Z1100⟩,⟨(R u4 Z1827 4),(R (R Z5620 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),Z6781,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3839,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1268 121),(R Z5041 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2051 u39 39) u56 56),(R Z5793 u124 124),(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u121 Z2935 121),Z7089,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z713,Z4198,Z713,Z713⟩,⟨Z1394,(R Z5304 u124 124),Z1394,Z1394⟩,⟨Z2217,Z6182,Z2217,Z2217⟩,⟨Z3158,Z7296,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3244,Z7412,(R u65 Z23 65)⟩,⟨Z748,(R Z4302 u124 124),Z748,Z748⟩,⟨Z1450,Z5355,Z1450,Z1450⟩,⟨Z2264,Z6274,Z2264,Z2264⟩⟩,⟨⟨(R u65 Z213 65),Z3530,(R (R (R Z7627 u46 46) u110 110) u111 111),(R u65 Z213 65)⟩,⟨Z970,(R (R Z4465 u32 32) u96 96),Z970,Z970⟩,⟨Z1680,(R (R Z5512 u32 32) u96 96),Z1680,Z1680⟩,⟨Z2598,Z6562,Z2598,Z2598⟩⟩,⟨⟨(R u65 Z428 65),Z3718,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1128,Z4944,Z1128,Z1128⟩,⟨(R u53 Z1881 53),(R (R Z5645 u32 32) u96 96),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6905,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,⟨Z1313,(R (R Z5125 u32 32) u96 96),Z1313,Z1313⟩,⟨(R u121 Z2117 121),Z5954,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2955 57),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3351,Z7462,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u78 Z786 78),Z4350,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1497,(R Z5390 u112 112),Z1497,Z1497⟩,⟨(R Z2318 u46 46),Z6342,(R Z2318 u46 46),(R Z2318 u46 46)⟩⟩,⟨⟨Z277,Z3569,(R (R Z7701 u46 46) u110 110),Z277⟩,⟨(R u68 Z1010 68),Z4590,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1743,(R Z5559 u112 112),Z1743,Z1743⟩,⟨Z2649,Z6654,Z2649,Z2649⟩⟩,⟨⟨Z482,Z3759,Z482,Z482⟩,⟨Z1161,(R (R Z4983 u32 32) u96 96),Z1161,Z1161⟩,⟨(R Z1946 u46 46),(R Z5687 u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2900 120),Z6944,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z640,Z4088,Z640,Z640⟩,⟨Z1340,(R (R Z5209 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2160,Z6034,Z2160,Z2160⟩,⟨(R u57 Z3012 57),(R Z7212 u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3390,Z7501,(R u4 Z153 4)⟩,⟨Z887,(R (R Z4421 u32 32) u96 96),Z887,Z887⟩,⟨(R u78 Z1543 78),(R (R Z5437 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2413,Z6422,Z2413,Z2413⟩⟩,⟨⟨(R u4 Z339 4),Z3595,(R Z7760 u111 111),(R u4 Z339 4)⟩,⟨(R u117 Z1062 117),(R Z4638 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1790 u39 39),(R (R Z5597 u32 32) u96 96),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u120 Z2704 120),(R (R (R Z6700 u46 46) u64 64) u110 110),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z538,Z3799,Z538,Z538⟩,⟨(R u120 Z1218 120),(R Z5022 u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u103 Z2004 103),(R Z5765 u124 124),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u57 Z2921 57),(R (R (R Z7031 u46 46) u110 110) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z4139 u32 32) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1373,(R (R Z5242 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2193,Z6110,Z2193,Z2193⟩,⟨(R Z3075 u64 64),Z7263,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3460,(R (R (R Z7561 u46 46) u110 110) u111 111),(R u68 Z170 68)⟩,⟨Z935,(R (R (R Z4443 u32 32) u96 96) u112 112),Z935,Z935⟩,⟨Z1590,Z5475,Z1590,Z1590⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6498,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z3649,(R (R (R Z7827 u46 46) u110 110) u111 111),(R u68 Z377 68)⟩,⟨Z1105,Z4702,Z1105,Z1105⟩,⟨(R u4 Z1834 4),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2738 117),Z6794,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3858,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1276 121),(R (R Z5060 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u103 Z2057 103),Z5802,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u121 Z2939 121),Z7096,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z717,Z4214,Z717,Z717⟩,⟨Z1409,Z5317,Z1409,Z1409⟩,⟨Z2225,Z6210,Z2225,Z2225⟩,⟨(R (R Z3182 u46 46) u64 64),Z7309,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3207 u110 110),(R Z7367 u111 111),(R u1 Z8 1)⟩,⟨Z723,Z4254,Z723,Z723⟩,⟨(R Z1420 u32 32),Z5338,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2240 u111 111),(R Z6230 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩⟩,⟨⟨Z175,Z3473,Z7578,Z175⟩,⟨Z948,(R (R Z4448 u32 32) u96 96),Z948,Z948⟩,⟨Z1595,(R Z5485 u124 124),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6517 u46 46) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3689,(R (R (R Z7843 u46 46) u110 110) u111 111),(R u1 Z392 1)⟩,⟨Z1115,(R Z4724 u124 124),Z1115,Z1115⟩,⟨(R u68 Z1851 68),(R (R Z5631 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2750 117),(R Z6817 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3863,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1288,Z5094,Z1288,Z1288⟩,⟨(R u120 Z2068 120),Z5823,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2944 121),Z7122,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u120 Z3292 120),Z7429,(R u65 Z28 65)⟩,⟨(R Z756 u111 111),(R (R Z4317 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1471,Z5362,Z1471,Z1471⟩,⟨Z2272,Z6298,Z2272,Z2272⟩⟩,⟨⟨Z228,Z3540,Z7641,Z228⟩,⟨(R u4 Z982 4),Z4494,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1703 65),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z6594,Z2608,Z2608⟩⟩,⟨⟨Z450,Z3727,Z450,Z450⟩,⟨Z1143,Z4958,Z1143,Z1143⟩,⟨(R u117 Z1905 117),(R Z5665 u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2786 117),(R Z6914 u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3885,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1325,Z5148,Z1325,Z1325⟩,⟨(R u121 Z2126 121),Z5974,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2980 121),Z7190,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨Z88,Z3359,Z7474,Z88⟩,⟨(R u65 Z843 65),(R (R Z4370 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1507,Z5407,Z1507,Z1507⟩,⟨(R (R Z2342 u110 110) u111 111),Z6362,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩⟩,⟨⟨(R Z306 u39 39),Z3579,(R (R Z7723 u46 46) u110 110),(R Z306 u39 39)⟩,⟨Z1018,Z4599,Z1018,Z1018⟩,⟨Z1752,Z5572,Z1752,Z1752⟩,⟨Z2666,(R (R Z6674 u46 46) u110 110),Z2666,Z2666⟩⟩,⟨⟨Z514,Z3776,Z514,Z514⟩,⟨(R Z1178 u119 119),(R (R Z4989 u32 32) u96 96),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨Z1954,Z5700,Z1954,Z1954⟩,⟨(R u120 Z2905 120),Z6976,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u78 Z680 78),Z4102,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1346,(R Z5219 u124 124),Z1346,Z1346⟩,⟨Z2176,Z6054,Z2176,Z2176⟩,⟨(R u121 Z3037 121),Z7227,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3418,Z7516,(R u68 Z159 68)⟩,⟨Z897,(R (R Z4430 u32 32) u96 96),Z897,Z897⟩,⟨Z1553,Z5445,Z1553,Z1553⟩,⟨Z2459,Z6442,Z2459,Z2459⟩⟩,⟨⟨(R u4 Z347 4),Z3603,(R Z7788 u111 111),(R u4 Z347 4)⟩,⟨Z1070,(R Z4654 u112 112),Z1070,Z1070⟩,⟨(R u103 Z1803 103),(R (R Z5612 u32 32) u96 96),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2723 53),Z6719,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z545,Z3806,Z545,Z545⟩,⟨(R u57 Z1239 57),(R Z5029 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u103 Z2026 103) u119 119),Z5774,(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u57 Z2928 57),(R Z7050 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z706,Z4158,Z706,Z706⟩,⟨Z1385,Z5268,Z1385,Z1385⟩,⟨Z2206,Z6146,Z2206,Z2206⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7283 u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3229,(R (R (R Z7392 u46 46) u110 110) u111 111),(R u1 Z14 1)⟩,⟨Z733,(R (R Z4264 u32 32) u96 96),Z733,Z733⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5344 u32 32) u96 96),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2245,Z6242,Z2245,Z2245⟩⟩,⟨⟨(R u1 Z186 1),Z3495,(R Z7587 u64 64),(R u1 Z186 1)⟩,⟨Z958,(R (R (R Z4458 u32 32) u96 96) u124 124),Z958,Z958⟩,⟨Z1599,Z5494,Z1599,Z1599⟩,⟨Z2573,Z6526,Z2573,Z2573⟩⟩,⟨⟨(R u1 Z404 1),Z3707,(R (R (R Z7849 u46 46) u110 110) u111 111),(R u1 Z404 1)⟩,⟨Z1119,Z4922,Z1119,Z1119⟩,⟨(R u68 Z1859 68),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R (R Z6874 u46 46) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3873,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1299,(R (R Z5117 u32 32) u96 96),Z1299,Z1299⟩,⟨(R u57 Z2089 57),(R Z5836 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2948 57),Z7132,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3321,Z7435,(R u65 Z32 65)⟩,⟨Z767,Z4322,Z767,Z767⟩,⟨Z1475,(R Z5379 u124 124),Z1475,Z1475⟩,⟨(R Z2292 u124 124),Z6314,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u78 Z262 78),Z3548,(R (R (R Z7682 u46 46) u110 110) u111 111),(R u78 Z262 78)⟩,⟨(R u4 Z989 4),(R Z4562 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1724,Z5530,Z1724,Z1724⟩,⟨Z2613,(R (R Z6614 u46 46) u110 110),Z2613,Z2613⟩⟩,⟨⟨(R Z466 u14 14),Z3737,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1150,(R (R Z4966 u32 32) u96 96),Z1150,Z1150⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5670,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2817 53),(R (R Z6928 u46 46) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z632 78),Z4062,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1330,Z5159,Z1330,Z1330⟩,⟨Z2138,Z5994,Z2138,Z2138⟩,⟨Z2999,Z7197,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3376,(R (R (R Z7483 u46 46) u110 110) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u65 Z854 65),Z4375,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5418 u32 32) u96 96),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R Z2347 u111 111),Z6382,(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩,⟨⟨Z321,Z3585,(R (R Z7731 u64 64) u111 111),Z321⟩,⟨(R u53 Z1032 53),Z4618,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1762,(R (R Z5589 u32 32) u96 96),Z1762,Z1762⟩,⟨Z2675,(R Z6685 u64 64),Z2675,Z2675⟩⟩,⟨⟨Z519,Z3783,Z519,Z519⟩,⟨Z1182,Z5000,Z1182,Z1182⟩,⟨Z1966,Z5753,Z1966,Z1966⟩,⟨(R u120 (R Z2909 u119 119) 120),(R (R Z6997 u46 46) u110 110),(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨(R u78 Z686 78),Z4120,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1358,Z5234,Z1358,Z1358⟩,⟨(R Z2183 u110 110),Z6078,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3041 121),(R Z7245 u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3425,Z7525,(R u68 Z163 68)⟩,⟨Z908,(R (R Z4436 u32 32) u96 96),Z908,Z908⟩,⟨Z1567,Z5453,Z1567,Z1567⟩,⟨(R (R Z2475 u46 46) u64 64),Z6470,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z3633,(R (R Z7795 u64 64) u111 111),(R u68 Z361 68)⟩,⟨Z1090,(R Z4668 u112 112),Z1090,Z1090⟩,⟨Z1818,(R (R Z5617 u32 32) u96 96),Z1818,Z1818⟩,⟨(R u53 Z2727 53),(R Z6761 u111 111),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3833,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u57 Z1254 57),Z5034,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,Z5782,Z2030,Z2030⟩,⟨(R u121 Z2932 121),Z7077,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z710,(R Z4178 u124 124),Z710,Z710⟩,⟨Z1391,(R Z5289 u124 124),Z1391,Z1391⟩,⟨Z2213,Z6170,Z2213,Z2213⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7290 u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3234 u64 64),Z7401,(R u65 Z20 65)⟩,⟨Z739,(R Z4286 u112 112),Z739,Z739⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5349 u32 32) u96 96) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2254,Z6258,Z2254,Z2254⟩⟩,⟨⟨(R u65 Z207 65),Z3505,(R Z7602 u111 111),(R u65 Z207 65)⟩,⟨Z967,(R (R Z4462 u32 32) u96 96),Z967,Z967⟩,⟨(R Z1603 u96 96),(R Z5507 u124 124),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2582,Z6549,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z422 65),Z3713,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1125,(R Z4934 u124 124),Z1125,Z1125⟩,⟨(R u68 Z1864 68),(R (R Z5641 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2762 53),Z6886,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z612,Z3877,Z612,Z612⟩,⟨Z1310,(R (R Z5121 u32 32) u96 96),Z1310,Z1310⟩,⟨(R u57 Z2102 57),(R Z5860 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2952 57),(R Z7144 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3337,(R (R Z7449 u46 46) u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z782 u14 14) u32 32),Z4338,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1487,(R Z5383 u112 112),Z1487,Z1487⟩,⟨Z2308,Z6330,Z2308,Z2308⟩⟩,⟨⟨(R u78 Z269 78),Z3564,Z7692,(R u78 Z269 78)⟩,⟨(R u68 Z1004 68),(R Z4579 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1735,Z5553,Z1735,Z1735⟩,⟨Z2635,(R Z6642 u111 111),Z2635,Z2635⟩⟩,⟨⟨Z476,Z3750,Z476,Z476⟩,⟨Z1157,(R (R Z4979 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1931,(R Z5684 u124 124),Z1931,Z1931⟩,⟨(R u120 Z2897 120),Z6938,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z637,(R (R Z4071 u32 32) u96 96),Z637,Z637⟩,⟨Z1337,(R (R Z5195 u32 32) u96 96),Z1337,Z1337⟩,⟨(R Z2157 u46 46),(R Z6018 u111 111),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z3003 57),(R Z7201 u64 64),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3384,(R (R Z7487 u64 64) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨Z879,(R Z4394 u112 112),Z879,Z879⟩,⟨(R u78 Z1534 78),(R (R Z5434 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2407,(R Z6398 u64 64),Z2407,Z2407⟩⟩,⟨⟨Z328,Z3591,(R Z7751 u111 111),Z328⟩,⟨(R u117 Z1056 117),Z4626,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1787 u39 39),(R (R Z5593 u32 32) u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2693 120),(R (R Z6694 u46 46) u110 110),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z531,Z3789,Z531,Z531⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5018 u124 124),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z1974 u110 110),Z5759,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2917 57),(R Z7024 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4134,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1368,(R (R Z5239 u32 32) u96 96),Z1368,Z1368⟩,⟨(R Z2187 u110 110),Z6094,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3072,Z7252,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3443,(R Z7536 u111 111),(R u68 Z167 68)⟩,⟨Z915,(R (R Z4440 u32 32) u96 96),Z915,Z915⟩,⟨Z1571,Z5468,Z1571,Z1571⟩,⟨(R Z2479 u64 64),Z6486,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z3644,(R (R (R Z7814 u46 46) u64 64) u110 110),(R u68 Z371 68)⟩,⟨Z1101,Z4676,Z1101,Z1101⟩,⟨(R u4 Z1828 4),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),(R (R Z6789 u46 46) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3840,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1270 121),Z5042,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5795,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u121 Z2936 121),Z7090,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z714,(R (R Z4202 u32 32) u96 96),Z714,Z714⟩,⟨Z1398,(R Z5310 u124 124),Z1398,Z1398⟩,⟨Z2219,Z6189,Z2219,Z2219⟩,⟨(R (R Z3179 u46 46) u64 64),Z7302,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3258 u111 111) u119 119),Z7414,(R u65 Z24 65)⟩,⟨Z752,Z4306,Z752,Z752⟩,⟨Z1453,(R Z5356 u112 112),Z1453,Z1453⟩,⟨Z2266,(R (R Z6278 u46 46) u110 110),Z2266,Z2266⟩⟩,⟨⟨(R u65 Z214 65),Z3531,(R (R (R Z7629 u46 46) u64 64) u110 110),(R u65 Z214 65)⟩,⟨(R u4 Z973 4),(R (R Z4466 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1689 65),(R (R Z5513 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2600,(R Z6566 u64 64),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z430 65),Z3719,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1129,Z4946,Z1129,Z1129⟩,⟨(R u53 Z1888 53),(R (R Z5646 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6906,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨Z619,Z3881,Z619,Z619⟩,⟨Z1315,(R (R Z5126 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u121 Z2119 121),Z5958,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2956 57),Z7177,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3352,Z7463,(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z809 u96 96) u112 112),Z4352,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1498,Z5396,Z1498,Z1498⟩,⟨(R Z2319 u46 46),(R Z6346 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩⟩,⟨⟨Z281,Z3570,(R Z7704 u64 64),Z281⟩,⟨(R u68 Z1012 68),Z4592,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1744,(R Z5563 u124 124),Z1744,Z1744⟩,⟨(R Z2660 u119 119),(R (R Z6658 u46 46) u110 110),(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u78 Z485 78),Z3760,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1163,(R (R (R Z4984 u32 32) u96 96) u112 112),Z1163,Z1163⟩,⟨(R Z1948 u46 46),(R Z5688 u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2901 120),(R Z6945 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z641,Z4092,Z641,Z641⟩,⟨Z1341,Z5210,Z1341,Z1341⟩,⟨(R Z2161 u46 46),Z6038,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3013 57),Z7217,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3412,Z7502,(R u4 Z154 4)⟩,⟨Z888,(R (R Z4422 u32 32) u96 96),Z888,Z888⟩,⟨Z1544,(R (R Z5438 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2414,Z6426,Z2414,Z2414⟩⟩,⟨⟨(R u4 Z340 4),Z3596,(R (R (R Z7763 u46 46) u110 110) u111 111),(R u4 Z340 4)⟩,⟨(R u117 Z1064 117),Z4644,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z1796 103),(R (R Z5608 u32 32) u96 96),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u120 Z2705 120),(R Z6702 u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z540,Z3800,Z540,Z540⟩,⟨(R u120 Z1221 120),Z5023,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u103 Z2007 103),(R Z5768 u112 112),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z2922 57),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z4140 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1374,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1374,Z1374⟩,⟨Z2194,Z6114,Z2194,Z2194⟩,⟨Z3076,(R Z7264 u64 64),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3469,(R (R Z7562 u46 46) u110 110),(R u68 Z171 68)⟩,⟨Z938,(R (R (R Z4444 u32 32) u96 96) u112 112),Z938,Z938⟩,⟨Z1591,Z5476,Z1591,Z1591⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6501,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),Z3651,(R (R (R Z7829 u46 46) u64 64) u110 110),(R u68 Z378 68)⟩,⟨Z1108,Z4705,Z1108,Z1108⟩,⟨(R u4 Z1836 4),(R (R Z5626 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2740 117),Z6795,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3859,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 Z1277 121),(R (R Z5075 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z5804 u124 124),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u121 Z2940 121),(R (R Z7103 u46 46) u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z718,Z4230,Z718,Z718⟩,⟨Z1410,Z5318,Z1410,Z1410⟩,⟨(R Z2236 u111 111),Z6214,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3183 u46 46),Z7332,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42290 ok42290)
