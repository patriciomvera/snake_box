import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s24575 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 12416589993) (lf 9150512914241415659596) (lf 12416589993) (lf 12416589993)) (node (lf 97926681079912863791333380) (lf 846764700942696470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1071983720075411622)) (node (node (lf 1155085) (lf 112159112429644) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 1117012562409291866) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939107644646129676) (lf 990895282852692028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 17114718439)) (node (node (lf 98966046916740) (lf 9371909854331165917228) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015777091735) (lf 1022413883442593828) (lf 105015777091735) (lf 105015777091735)) (lf 14698569923) (lf 1007675)) (node (node (lf 6375530511) (lf 1135006070466150452) (lf 6375530511) (lf 6375530511)) (node (lf 8389107757) (lf 8117234003248553295886) (lf 8389107757) (lf 8389107757)) (lf 6510321749) (lf 3440927))) (node (node (node (lf 106501) (lf 3359091) (lf 106501) (lf 106501)) (node (lf 1417261) (lf 113256140800078) (lf 1417261) (lf 1417261)) (node (lf 118211393151171) (lf 882793498230161434) (lf 118211393151171) (lf 118211393151171)) (lf 1117020816129196200)) (node (node (lf 81605370723237347941498886) (lf 8926396512) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959857203) (lf 1144052852273938528) (lf 3959857203) (lf 3959857203)) (node (lf 8707800064226900869260) (lf 108862389338182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 111830139851395718072385586)) (node (node (lf 5972893719) (lf 810743597954924590) (lf 5972893719) (lf 5972893719)) (node (lf 8120639541) (lf 1022435875017654328) (lf 8120639541) (lf 8120639541)) (lf 103367511432038389123694614) (lf 8523604031)) (node (node (lf 12013854883) (lf 1116992771199762486) (lf 12013854883) (lf 12013854883)) (node (lf 516151) (lf 6493992582353198022670) (lf 516151) (lf 516151)) (lf 6510338127) (lf 3375413))) (node (node (node (lf 204817) (lf 783720902088310828) (lf 204817) (lf 204817)) (node (lf 130304812884109) (lf 1144027563506401358) (lf 130304812884109) (lf 130304812884109)) (node (lf 5973352521) (lf 792723705108496420) (lf 5973352521) (lf 5973352521)) (lf 2056431)) (node (node (lf 9731956877) (lf 1144052852743716988) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 972854491970469900) (lf 33538661720085) (lf 33538661720085)) (node (lf 114912858267791) (lf 6936804530807277813808) (lf 114912858267791) (lf 114912858267791)) (lf 7852564533)) (node (node (lf 745499) (lf 981880382721572910) (lf 745499) (lf 745499)) (node (lf 94905178124558541550665770) (lf 720657313635139596) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 103972048137830297584074776) (lf 991329)) (node (node (lf 8412526040113556504708) (lf 9372062982216054931510) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551866551) (lf 738678309751390228) (lf 140200551866551) (lf 140200551866551)) (lf 6510288977) (lf 3375425))) (node (node (node (lf 1646737) (lf 1144009971924451374) (lf 1646737) (lf 1646737)) (node (lf 97318524477583) (lf 981902374027870294) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107553867) (lf 936845490254381104) (lf 6107553867) (lf 6107553867)) (lf 7315497005)) (node (node (lf 14161191059) (lf 9297978762848117375020) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 138000521756720) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 101553310987325458780586000) (lf 8560280138883256778800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8121032793)) (node (node (lf 6241345549) (lf 9371783757939645825076) (lf 6241345549) (lf 6241345549)) (node (lf 4094124085) (lf 8117306059743079727116) (lf 4094124085) (lf 4094124085)) (lf 121510733373595) (lf 3211535)) (node (node (lf 2751782949) (lf 981886979791339578) (lf 2751782949) (lf 2751782949)) (node (lf 466993) (lf 7674638249566820237332) (lf 466993) (lf 466993)) (lf 134706081079461) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 1335429) (lf 1335429)) (node (lf 3154485291) (lf 963882476886474828) (lf 3154485291) (lf 3154485291)) (node (lf 918844288368394372) (lf 936836693490270230) (lf 918844288368394372) (lf 918844288368394372)) (lf 66528037642343)) (node (node (lf 5167751181) (lf 113258624057422) (lf 5167751181) (lf 5167751181)) (node (lf 7583703087) (lf 1035953265466703968) (lf 7583703087) (lf 7583703087)) (node (lf 121509793849541) (lf 891817190561988670) (lf 121509793849541) (lf 121509793849541)) (lf 17114718383)) (node (node (lf 5838659603) (lf 94565516967980) (lf 5838659603) (lf 5838659603)) (node (lf 100617327796375) (lf 1022413883576811558) (lf 100617327796375) (lf 100617327796375)) (lf 51133264076821) (lf 2056379)) (node (node (lf 1288081174635429902) (lf 1135006070466281524) (lf 1288081174635429902) (lf 1288081174635429902)) (node (lf 139100905971885) (lf 720660612304289806) (lf 139100905971885) (lf 139100905971885)) (lf 6241820749) (lf 3178789))) (node (node (node (lf 1155205) (lf 3252619) (lf 1155205) (lf 1155205)) (node (lf 90673421238057828838834188) (lf 963883577471844430) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8486430125394151096454) (lf 990879889287249946) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 909387)) (node (node (lf 113811198697611) (lf 125353251962980) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170915) (lf 1144039658134306916) (lf 12148170915) (lf 12148170915)) (node (lf 1695823) (lf 114359947477072) (lf 1695823) (lf 1695823)) (lf 2056403)) (node (node (lf 10268893333) (lf 837765194645454894) (lf 10268893333) (lf 10268893333)) (node (lf 136901614297269) (lf 1022438074309378108) (lf 136901614297269) (lf 136901614297269)) (lf 118761685926086) (lf 17114808510)) (node (node (lf 55528894308389) (lf 9150566945342316298294) (lf 55528894308389) (lf 55528894308389)) (node (lf 1040447) (lf 8560081961807954444302) (lf 1040447) (lf 1040447)) (lf 8523604059) (lf 3522869))) (node (node (node (lf 598057) (lf 94563637493767) (lf 598057) (lf 598057)) (node (lf 8707709976289488486540) (lf 119854284357716) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027399367) (lf 990882088713158692) (lf 14027399367) (lf 14027399367)) (lf 1859755)) (node (node (lf 10805715085) (lf 8043564137036567134252) (lf 10805715085) (lf 10805715085)) (node (lf 101716973740197) (lf 1044959917650018318) (lf 101716973740197) (lf 101716973740197)) (node (lf 936862535504150670) (lf 7674692308155511570480) (lf 936862535504150670) (lf 936862535504150670)) (lf 16712114357)) (node (node (lf 120409073868947) (lf 1135002771931267118) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124557991190806554) (lf 720660612170072076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 136354006221000) (lf 3449251)) (node (node (lf 56628540153895) (lf 918836586081779770) (lf 56628540153895) (lf 56628540153895)) (node (lf 1144019321196298414) (lf 855771900063236116) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 1892579) (lf 3260741))) (node (node (node (lf 7379454317793767374980) (lf 1116991672560844852) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 131403519221903) (lf 1135024762163822678) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698520779) (lf 1044931881311469616) (lf 14698520779) (lf 14698520779)) (lf 16980484301)) (node (node (lf 12013756563) (lf 837764096207568940) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 124807321747518) (lf 1499191) (lf 1499191)) (node (lf 941365585509941392) (lf 8117450199120411656248) (lf 941365585509941392) (lf 941365585509941392)) (lf 136905641238745)) (node (node (lf 6241624085) (lf 9371864822732938641460) (lf 6241624085) (lf 6241624085)) (node (lf 4094124085) (lf 8117360102938608271372) (lf 4094124085) (lf 4094124085)) (lf 9224362949183415074970) (lf 3277077)) (node (node (lf 3825541157) (lf 1035930175722487866) (lf 3825541157) (lf 3825541157)) (node (lf 13624713411) (lf 7231952420594004721684) (lf 13624713411) (lf 13624713411)) (lf 8707908163813707907236) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3260777) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 112157703012428) (lf 11611234467) (lf 11611234467)) (node (lf 1026932878649892996) (lf 1044923084547358742) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 136904835916005)) (node (node (lf 112711552868493) (lf 9060483156) (lf 112711552868493) (lf 112711552868493)) (node (lf 797232803100295312) (lf 1117019159478976608) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912724033677) (lf 104464342827070) (lf 114912724033677) (lf 114912724033677)) (lf 7584161841)) (node (node (lf 118209782145171) (lf 1026915280557473836) (lf 118209782145171) (lf 118209782145171)) (node (lf 828762948696850582) (lf 1022420481317765168) (lf 828762948696850582) (lf 828762948696850582)) (lf 102762974726248130400632852) (lf 139104664395965)) (node (node (lf 1319064) (lf 837769592691966006) (lf 1319064) (lf 1319064)) (node (lf 1135011022429913260) (lf 828750301896310798) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 14832845004) (lf 3375405))) (node (node (node (lf 122887) (lf 3375485) (lf 122887) (lf 122887)) (node (lf 103915460059277) (lf 981897975981359182) (lf 103915460059277) (lf 103915460059277)) (node (lf 1646665) (lf 6936768489915630878746) (lf 1646665) (lf 1646665)) (lf 614443)) (node (node (lf 927837190414786694) (lf 1135033558861054054) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12282388627) (lf 1144040757645934694) (lf 12282388627) (lf 12282388627)) (node (lf 43435743043599) (lf 120957017243740) (lf 43435743043599) (lf 43435743043599)) (lf 1728691)) (node (node (lf 10805780629) (lf 918829987938271278) (lf 10805780629) (lf 10805780629)) (node (lf 136901614280857) (lf 1130522267685158992) (lf 136901614280857) (lf 136901614280857)) (lf 1777753) (lf 1040505)) (node (node (lf 88255274414894044227608580) (lf 1144014369366736950) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4228341807) (lf 7305793436785970806798) (lf 4228341807) (lf 4228341807)) (lf 8523604047) (lf 3309881))) (node (node (node (lf 1384583) (lf 94566926385196) (lf 1384583) (lf 1384583)) (node (lf 26941189316623) (lf 136347495694420) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564270277) (lf 936839992696242214) (lf 14564270277) (lf 14564270277)) (lf 1941613)) (node (node (lf 14027071633) (lf 6862999537914772619308) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447573) (lf 124805308432410) (lf 103916265447573) (lf 103916265447573)) (node (lf 1071970524325265550) (lf 8560136023695180660784) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121147447)) (node (node (lf 119859250946194) (lf 1135002771931398190) (lf 119859250946194) (lf 119859250946194)) (node (lf 103916399583387) (lf 846764700271607820) (lf 103916399583387) (lf 103916399583387)) (lf 1117012018962432152) (lf 3178761)) (node (node (lf 100617059360931) (lf 9371873833230728282170) (lf 100617059360931) (lf 100617059360931)) (node (lf 4228358201) (lf 990879888884596756) (lf 4228358201) (lf 4228358201)) (lf 57731139018789) (lf 3227975))) (node (node (node (lf 11476770955) (lf 1135007170581987382) (lf 11476770955) (lf 11476770955)) (node (lf 131404458745999) (lf 1135024762163953750) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893197963) (lf 936849888300892216) (lf 13893197963) (lf 13893197963)) (lf 7584211047)) (node (node (lf 3556941843) (lf 9371864818334892130348) (lf 3556941843) (lf 3556941843)) (node (lf 31339772698647) (lf 124808529707088) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912656949392) (lf 936853182406590526) (lf 114912656949392) (lf 114912656949392)) (lf 136905574121688)) (node (node (lf 1279072875734794252) (lf 98962489638964) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4094074925) (lf 7969840193544191967244) (lf 4094074925) (lf 4094074925)) (lf 53332555817037) (lf 3211543)) (node (node (lf 7046897705) (lf 1026922977138868282) (lf 7046897705) (lf 7046897705)) (node (lf 14161633475) (lf 8560136008302017871892) (lf 14161633475) (lf 14161633475)) (lf 108203214782563847118798918) (lf 3277145)))) (node (node (node (node (lf 1335443) (lf 3539307) (lf 1335443) (lf 1335443)) (node (lf 12550791339) (lf 1117004865827897420) (lf 12550791339) (lf 12550791339)) (node (lf 98530627489893313900199942) (lf 792721505682587674) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1117020816129425608)) (node (node (lf 918828891648401540) (lf 125353251864672) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318457376912) (lf 138546787516512) (lf 97318457376912) (lf 97318457376912)) (node (lf 130306960629957) (lf 972885282389688388) (lf 130306960629957) (lf 130306960629957)) (lf 974931)) (node (node (lf 963870385950048390) (lf 1144008871808729132) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 1022431476434206768) (lf 3825655861) (lf 3825655861)) (lf 48934106488855) (lf 1139548161054572732)) (node (node (lf 2617548835) (lf 918834387058524214) (lf 2617548835) (lf 2617548835)) (node (lf 4228341807) (lf 972865489972428814) (lf 4228341807) (lf 4228341807)) (lf 16913244364) (lf 3408175))) (node (node (node (lf 1171591) (lf 3383707) (lf 1171591) (lf 1171591)) (node (lf 130304812916909) (lf 1135020364117311566) (lf 130304812916909) (lf 130304812916909)) (node (lf 7047028807) (lf 855768597904474138) (lf 7047028807) (lf 7047028807)) (lf 2056429)) (node (node (lf 3288473615) (lf 138547391594608) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 1144050653250650224) (lf 1482805) (lf 1482805)) (node (lf 100949364644899552838074382) (lf 6936768495413189017636) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8389566565)) (node (node (lf 14563942553) (lf 95663954755630) (lf 14563942553) (lf 14563942553)) (node (lf 9150418326558640242840) (lf 138003474006108) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 66526426882121) (lf 1024121)) (node (node (lf 125906229502117) (lf 1116992771199991862) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216672815) (lf 936826794127523854) (lf 69823216672815) (lf 69823216672815)) (lf 6510338137) (lf 3473723))) (node (node (node (lf 1384581) (lf 1026916381478387758) (lf 1384581) (lf 1384581)) (node (lf 91277957943849737030778894) (lf 136347495825492) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15638143177) (lf 846773497706807344) (lf 15638143177) (lf 15638143177)) (lf 8389501029)) (node (node (lf 1543675923) (lf 9371756731943835041836) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 137999044821018) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750412361) (lf 7674737344151785357360) (lf 53331750412361) (lf 53331750412361)) (lf 7986798647)) (node (node (lf 1812111373) (lf 9371765743541136310324) (lf 1812111373) (lf 1812111373)) (node (lf 9224227824150619963546) (lf 972865489838211084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 104576584825608357357895706) (lf 3293449)) (node (node (lf 8486285992611741450374) (lf 963872581281824826) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 516145) (lf 8117306064141126238228) (lf 516145) (lf 516145)) (lf 130307766132901) (lf 3457359))) (node (node (node (lf 13624270987) (lf 102263507779642) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 1117012562409160794) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51132727140421) (lf 1044936279357980728) (lf 51132727140421) (lf 51132727140421)) (lf 7449927759)) (node (node (lf 83418980840614172431630340) (lf 94564443127852) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730988573316399126) (lf 138003474546780) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6107619411) (lf 936856480941473860) (lf 6107619411) (lf 6107619411)) (lf 136904768684216)) (node (node (lf 4228079631) (lf 1026919677798645812) (lf 4228079631) (lf 4228079631)) (node (lf 8389107757) (lf 8560226075896518934540) (lf 8389107757) (lf 8389107757)) (lf 6241869909) (lf 3375389)) (node (node (lf 15637749927) (lf 1144016568390123578) (lf 15637749927) (lf 15637749927)) (node (lf 46734412161093) (lf 8117261029244364079126) (lf 46734412161093) (lf 46734412161093)) (lf 131407143297191) (lf 3440987))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 981896874993287244) (lf 15637815465) (lf 15637815465)) (node (lf 97926681115941660810297348) (lf 855771900197453846) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1908841)) (node (node (lf 5167489035) (lf 1135019265209892940) (lf 5167489035) (lf 5167489035)) (node (lf 62125695688749) (lf 1135026961187209306) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724082885) (lf 103364831199292) (lf 114912724082885) (lf 114912724082885)) (lf 16040911055)) (node (node (lf 98966248267908) (lf 981879283209945132) (lf 98966248267908) (lf 98966248267908)) (node (lf 101717107859607) (lf 1022418281489170468) (lf 101717107859607) (lf 101717107859607)) (lf 14698569875) (lf 2072827)) (node (node (lf 6375858199) (lf 1144013269855109172) (lf 6375858199) (lf 6375858199)) (node (lf 103916399665325) (lf 720658413281001486) (lf 103916399665325) (lf 103916399665325)) (lf 6510321741) (lf 3473695))) (node (node (node (lf 172037) (lf 3391859) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 113257214541902) (lf 26941055082509) (lf 26941055082509)) (node (lf 127007486173379) (lf 891800697484918810) (lf 127007486173379) (lf 127007486173379)) (lf 1117020815994978472)) (node (node (lf 96216999387275) (lf 9060614240) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959873587) (lf 1035953266137808996) (lf 3959873587) (lf 3959873587)) (node (lf 8707854109071898132620) (lf 1044943975939375174) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007267)) (node (node (lf 3825410069) (lf 819750796135940142) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119913) (lf 972878682836893752) (lf 66524279119913) (lf 66524279119913)) (lf 119311441748167) (lf 115457101795695841518534718)) (node (node (lf 8338730055520019054755) (lf 1144014369366638646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341879) (lf 7674584203072756809742) (lf 8523341879) (lf 8523341879)) (lf 8523620447) (lf 3424565))) (node (node (node (lf 598033) (lf 783720902222528556) (lf 598033) (lf 598033)) (node (lf 6936768500368374268044) (lf 9372062995410194464846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7047094345) (lf 828752502127525924) (lf 7047094345) (lf 7047094345)) (lf 1958091)) (node (node (lf 10805715087) (lf 6641611587432091074604) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 1044959917515800588) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131405666967695) (lf 7010609521500759752752) (lf 131405666967695) (lf 131405666967695)) (lf 7852433461)) (node (node (lf 6107389979) (lf 981880383795314734) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 6051198665889813790732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 103972048137830297449857048) (lf 925793)) (node (node (lf 8412526040113757855876) (lf 9372080996614564446262) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200551866543) (lf 792721505279934484) (lf 140200551866543) (lf 140200551866543)) (lf 827491) (lf 3547567))) (node (node (node (lf 1384601) (lf 819754097153851444) (lf 1384601) (lf 1384601)) (node (lf 131403519221927) (lf 9371927891819419615318) (lf 131403519221927) (lf 131403519221927)) (node (lf 5302214667) (lf 972874287273410608) (lf 5302214667) (lf 5302214667)) (lf 16980484325)) (node (node (lf 10403111059) (lf 9371765739143089799212) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 124806919094328) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 101553901283135817486237712) (lf 7969840217733447778360) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8121032761)) (node (node (lf 6241624091) (lf 7600977391653600460852) (lf 6241624091) (lf 6241624091)) (node (lf 4094124077) (lf 6936768482219049484300) (lf 4094124077) (lf 4094124077)) (lf 1126020867820241098) (lf 3244303)) (node (node (lf 3825541159) (lf 981886980865081402) (lf 3825541159) (lf 3825541159)) (node (lf 1441185969646010416) (lf 8117360107336654782484) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 134705543946405) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (node (lf 3959791659) (lf 963882477960216652) (lf 3959791659) (lf 3959791659)) (node (lf 8412634141899923931268) (lf 972865490509299734) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 66528037642341)) (node (node (lf 81000834017446539126980612) (lf 113258758275150) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 125351842578528) (lf 7583703085) (lf 7583703085)) (node (lf 112713566560397) (lf 936853186835775550) (lf 112713566560397) (lf 112713566560397)) (lf 16040714415)) (node (node (lf 5838921751) (lf 1116987273641721900) (lf 5838921751) (lf 5838921751)) (node (lf 105015642742935) (lf 1022418281623388198) (lf 105015642742935) (lf 105015642742935)) (lf 48933972254741) (lf 2072701)) (node (node (lf 1288081174635397134) (lf 1144013269855240244) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 103916332548268) (lf 7010456380421731205134) (lf 103916332548268) (lf 103916332548268)) (lf 8389369941) (lf 3260709))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (node (lf 103915728511147) (lf 9150548944137946316878) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466154191170060422) (lf 87971265757210) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 909355)) (node (node (lf 783705509597364358) (lf 1135032459349426276) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 9372063007504822370404) (lf 12148170899) (lf 12148170899)) (node (lf 52232238784583) (lf 1044949473497514064) (lf 52232238784583) (lf 52232238784583)) (lf 2056371)) (node (node (lf 10805780631) (lf 837765195719196718) (lf 10805780631) (lf 10805780631)) (node (lf 136901614297257) (lf 1044959920737026108) (lf 136901614297257) (lf 136901614297257)) (lf 118761685926038) (lf 140204511707326)) (node (node (lf 55528894341157) (lf 100063075106870) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638576148527) (lf 8117414147233648443406) (lf 34638576148527) (lf 34638576148527)) (lf 69825364418639) (lf 3408183))) (node (node (node (lf 79791760605869320014184452) (lf 94566926254124) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 8707709974640019669132) (lf 1135026961187029076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14564270279) (lf 1044925284241702948) (lf 14564270279) (lf 14564270279)) (lf 2056395)) (node (node (lf 11879456909) (lf 783720899605282860) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 124805308383252) (lf 101716973740181) (lf 101716973740181)) (node (lf 8781587041621250719886) (lf 7969840213335401267248) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16980549861)) (node (node (lf 120409073868939) (lf 1144009971320225838) (lf 120409073868939) (lf 120409073868939)) (node (lf 105016045559987) (lf 8117261023746805940236) (lf 105016045559987) (lf 105016045559987)) (lf 119311374549144) (lf 3482023)) (node (node (lf 56628003266595) (lf 8043708259921224646714) (lf 56628003266595) (lf 56628003266595)) (node (lf 139650796044470) (lf 882793497827508244) (lf 139650796044470) (lf 139650796044470)) (lf 1859779) (lf 3342661))) (node (node (node (lf 1006739467) (lf 100064484393014) (lf 1006739467) (lf 1006739467)) (node (lf 105015105904807) (lf 1144031961552781398) (lf 105015105904807) (lf 105015105904807)) (node (lf 13758980235) (lf 846777895753318456) (lf 13758980235) (lf 13758980235)) (lf 16980484269)) (node (node (lf 14161240211) (lf 7600977387255553949740) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796967) (lf 138001461280830) (lf 31339772796967) (lf 31339772796967)) (node (lf 941365585509941392) (lf 8117540271112959230008) (lf 941365585509941392) (lf 941365585509941392)) (lf 136905641238713)) (node (node (lf 6241624077) (lf 927840485727911988) (lf 6241624077) (lf 6241624077)) (node (lf 68723570860085) (lf 8560081960708442816524) (lf 68723570860085) (lf 68723570860085)) (lf 1126020317460381850) (lf 3293461)) (node (node (lf 7046766629) (lf 102262098362426) (lf 7046766629) (lf 7046766629)) (node (lf 14161584323) (lf 7969822183543728963604) (lf 14161584323) (lf 14161584323)) (lf 9003074083391570215076) (lf 3473751)))) (node (node (node (node (lf 1204363) (lf 3359083) (lf 1204363) (lf 1204363)) (node (lf 12550774955) (lf 1117004865827766348) (lf 12550774955) (lf 12550774955)) (node (lf 1630279) (lf 6936768487716607623190) (lf 1630279) (lf 1630279)) (lf 136904835915945)) (node (node (lf 774698310208405636) (lf 8926396500) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318457409704) (lf 1135033558256894048) (lf 97318457409704) (lf 97318457409704)) (node (lf 130306960662733) (lf 1044939577892864062) (lf 130306960662733) (lf 130306960662733)) (lf 62129454063665)) (node (node (lf 819738705199775878) (lf 9371981911925203976236) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 855785096552431766) (lf 1130506872374657072) (lf 855785096552431766) (lf 855785096552431766)) (lf 1761367) (lf 139104127525053)) (node (node (lf 1319056) (lf 837769593765707830) (lf 1319056) (lf 1319056)) (node (lf 138551150149804) (lf 846764700405825550) (lf 138551150149804) (lf 138551150149804)) (lf 16913244378) (lf 3440941))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 9371927887421373104206) (lf 103915728511141) (lf 103915728511141)) (node (lf 4899528773) (lf 8117360110635189665818) (lf 4899528773) (lf 4899528773)) (lf 109412288176133264657432618)) (node (node (lf 927837190347636870) (lf 136347495825413) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550824099) (lf 9372063008604333998182) (lf 12550824099) (lf 12550824099)) (node (lf 52232104501263) (lf 1044956070567280732) (lf 52232104501263) (lf 52232104501263)) (lf 1126034062429536434)) (node (node (lf 12416393365) (lf 918829989012013102) (lf 12416393365) (lf 12416393365)) (node (lf 833265998702641304) (lf 138002668699728) (lf 833265998702641304) (lf 833265998702641304)) (lf 53332287348821) (lf 8523751521)) (node (node (lf 125906229436579) (lf 1026920778115612726) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705583) (lf 7674728318260832927758) (lf 69823216705583) (lf 69823216705583)) (lf 53332690051161) (lf 3359035))) (node (node (node (lf 1646727) (lf 1135001673023848492) (lf 1646727) (lf 1646727)) (node (lf 34637770711055) (lf 138546787385428) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638012101) (lf 91270203293734) (lf 15638012101) (lf 15638012101)) (lf 8389533805)) (node (node (lf 14027202705) (lf 810742496564248620) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 137999447965722) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712209) (lf 8560145030894435418160) (lf 1712209) (lf 1712209)) (lf 8523800679)) (node (node (lf 119859250946186) (lf 1144009971320356910) (lf 119859250946186) (lf 119859250946186)) (node (lf 105015911276699) (lf 855771899526365196) (lf 105015911276699) (lf 105015911276699)) (lf 136354006106264) (lf 3211529)) (node (node (lf 127005875298467) (lf 102261024522298) (lf 127005875298467) (lf 127005875298467)) (node (lf 4228358193) (lf 87970863104020) (lf 4228358193) (lf 4228358193)) (lf 107598678076773038304280644) (lf 3260743))) (node (node (node (lf 13624254603) (lf 918836587491065914) (lf 13624254603) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 1144031961552912470) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698504387) (lf 972878685319921720) (lf 14698504387) (lf 14698504387)) (lf 8523751535)) (node (node (lf 3556974613) (lf 927836087681400876) (lf 3556974613) (lf 3556974613)) (node (lf 34638307581975) (lf 138002669240400) (lf 34638307581975) (lf 34638307581975)) (node (lf 1728595) (lf 8117540274411494113342) (lf 1728595) (lf 1728595)) (lf 136905574121656)) (node (node (lf 1812127759) (lf 963869282746941492) (lf 1812127759) (lf 1812127759)) (node (lf 499765) (lf 8117414146134136815628) (lf 499765) (lf 499765)) (lf 6510321755) (lf 3277079)) (node (node (lf 11342766245) (lf 1035930176393625658) (lf 11342766245) (lf 11342766245)) (node (lf 8338874188302428700867) (lf 8560226080294565445652) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 108203214782563297027211302) (lf 3342681)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 11745452171) (lf 1135019264605814860) (lf 11745452171) (lf 11745452171)) (node (lf 98531217785703672605851654) (lf 828750302701617178) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1117020816129425576)) (node (node (lf 1171471) (lf 125353386082400) (lf 1171471) (lf 1171471)) (node (lf 97318323159184) (lf 139646433362016) (lf 97318323159184) (lf 97318323159184)) (node (lf 121509793800333) (lf 990899680899203140) (lf 121509793800333) (lf 121509793800333)) (lf 974899)) (node (node (lf 1253401) (lf 9372062976718496792620) (lf 1253401) (lf 1253401)) (node (lf 31339772813353) (lf 1044959919931719728) (lf 31339772813353) (lf 31339772813353)) (lf 52232641372183) (lf 1139548160517701820)) (node (node (lf 11208532131) (lf 927841586313281590) (lf 11208532131) (lf 11208532131)) (node (lf 516155) (lf 990879888481943566) (lf 516155) (lf 516155)) (lf 53332690034767) (lf 3440943))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 1144027563506270286) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436416069) (lf 8117450182627737239578) (lf 5436416069) (lf 5436416069)) (lf 1941707)) (node (node (lf 5435957263) (lf 139646903238768) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 1144052852273938544) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858300615) (lf 7305739405685070168100) (lf 114912858300615) (lf 114912858300615)) (lf 8389566549)) (node (node (lf 14564139161) (lf 95665028497454) (lf 14564139161) (lf 14564139161)) (node (lf 1116994424628641944) (lf 720654015100207116) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 66526963769429) (lf 1024113)) (node (node (lf 6641602578041397330052) (lf 1135007169977909302) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341879) (lf 720658413683654676) (lf 8523341879) (lf 8523341879)) (lf 6510338129) (lf 3506491))) (node (node (node (lf 1646725) (lf 1035923580733145134) (lf 1646725) (lf 1646725)) (node (lf 105015240155307) (lf 138546787516500) (lf 105015240155307) (lf 105015240155307)) (node (lf 5302231115) (lf 855780696961564720) (lf 5302231115) (lf 5302231115)) (lf 7315693645)) (node (node (lf 10134659219) (lf 819749695819005996) (lf 10134659219) (lf 10134659219)) (node (lf 134702322458773) (lf 124805576917028) (lf 134702322458773) (lf 134702322458773)) (node (lf 62128917192783) (lf 8117504237917893689392) (lf 62128917192783) (lf 62128917192783)) (lf 7986667575)) (node (node (lf 4093861909) (lf 837768493180338228) (lf 4093861909) (lf 4093861909)) (node (lf 9224218816401005428890) (lf 990879888347725836) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 104576584816600607743361050) (lf 3326217)) (node (node (lf 8486322021408760414342) (lf 963872582355566650) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4094107697) (lf 6789194534027151147028) (lf 4094107697) (lf 4094107697)) (lf 134705812644037) (lf 3490127))) (node (node (node (lf 11476885643) (lf 1135009369605242938) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959783715618958) (lf 1135026961187078234) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 855787294031331388) (lf 44535388872717) (lf 44535388872717)) (lf 7449927727)) (node (node (lf 810731505810817156) (lf 94565516869676) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091763) (lf 15235022942) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698602707) (lf 990899676470018116) (lf 14698602707) (lf 14698602707)) (lf 1024123)) (node (node (lf 6375563279) (lf 1035926877187604532) (lf 6375563279) (lf 6375563279)) (node (lf 1024061) (lf 8117540246923703418892) (lf 1024061) (lf 1024061)) (lf 6241869901) (lf 3490077)) (node (node (lf 11879653541) (lf 9372062984415078187066) (lf 11879653541) (lf 11879653541)) (node (lf 55530505183301) (lf 747685509140365334) (lf 55530505183301) (lf 55530505183301)) (lf 1071984270166999238) (lf 3473755))))) (node (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 15637881001) (lf 112157702914124) (lf 15637881001) (lf 15637881001)) (node (lf 97926681115943860034904068) (lf 882793497961725974) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 62129454243941)) (node (node (lf 3020038157) (lf 963883579015348302) (lf 3020038157) (lf 3020038157)) (node (lf 3288719401) (lf 1144034160576168026) (lf 3288719401) (lf 3288719401)) (node (lf 121510062301387) (lf 1044938478381236284) (lf 121510062301387) (lf 121510062301387)) (lf 16040911023)) (node (node (lf 1237015) (lf 981879284283686956) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 1022420480512458788) (lf 105015642841255) (lf 105015642841255)) (lf 981902380672499858) (lf 2089211)) (node (node (lf 6375858191) (lf 9371981916323250487348) (lf 6375858191) (lf 6375858191)) (node (lf 139100906021045) (lf 6124994650483552600078) (lf 139100906021045) (lf 139100906021045)) (lf 8389402717) (lf 3490079))) (node (node (node (lf 303109) (lf 3424627) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651620) (lf 1144027563506171982) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127008023109831) (lf 936836693758705690) (lf 127008023109831) (lf 127008023109831)) (lf 893027)) (node (node (lf 113809185431691) (lf 139646903238752) (lf 113809185431691) (lf 113809185431691)) (node (lf 12282405043) (lf 9371981942711529554020) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 972891879459455056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007251)) (node (node (lf 5972893717) (lf 819750797209681966) (lf 5972893717) (lf 5972893717)) (node (lf 94300641405253634983526424) (lf 1044959920468590648) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 119311441748119) (lf 17114808558)) (node (node (lf 1351717) (lf 963870383332311094) (lf 1351717) (lf 1351717)) (node (lf 516143) (lf 6936768483318561112078) (lf 516143) (lf 516143)) (lf 6376087639) (lf 3473717))) (node (node (node (lf 335897) (lf 819749699107340332) (lf 335897) (lf 335897)) (node (lf 8707709976289488486564) (lf 117655261069396) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047159881) (lf 846766900637040676) (lf 7047159881) (lf 7047159881)) (lf 1958059)) (node (node (lf 11879456911) (lf 7527055302971760164908) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 137999447867406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 113813078204559) (lf 7231970450385677025328) (lf 113813078204559) (lf 113813078204559)) (lf 16980582645)) (node (node (lf 6107127827) (lf 95665028595758) (lf 6107127827) (lf 6107127827)) (node (lf 94905178124558541550600218) (lf 8117234002149041668108) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 136903762043081) (lf 3162371)) (node (node (lf 1368103) (lf 7600977394952135344186) (lf 1368103) (lf 1368103)) (node (lf 140200551833775) (lf 828750302298963988) (lf 140200551833775) (lf 140200551833775)) (lf 843875) (lf 3178821))) (node (node (node (lf 1646745) (lf 98964972765236) (lf 1646745) (lf 1646745)) (node (lf 105015240155279) (lf 1035945568885276758) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893214411) (lf 990888685782925360) (lf 13893214411) (lf 13893214411)) (lf 15906676941)) (node (node (lf 12013723795) (lf 8043618180232095678508) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 124807187529788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912858316945) (lf 8117414170323392626744) (lf 114912858316945) (lf 114912858316945)) (lf 8120901689)) (node (node (lf 4093812749) (lf 918833286473154612) (lf 4093812749) (lf 4093812749)) (node (lf 499771) (lf 7010555458514021908492) (lf 499771) (lf 499771)) (lf 1126020867820241050) (lf 3178773)) (node (node (lf 7046766631) (lf 9298140900131284402234) (lf 7046766631) (lf 7046766631)) (node (lf 4765294659) (lf 8560081965106489327636) (lf 4765294659) (lf 4765294659)) (lf 9003074085041039229124) (lf 3424597)))) (node (node (node (node (lf 1138823) (lf 3424615) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 981896875395989580) (lf 3959808043) (lf 3959808043)) (node (lf 1026930679425286276) (lf 990879889018814486) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129454227497)) (node (node (lf 112709673787531) (lf 1135020364721520718) (lf 112709673787531) (lf 112709673787531)) (node (lf 97318524526761) (lf 1144039658134208608) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510062301381) (lf 972881983854805054) (lf 121510062301381) (lf 121510062301381)) (lf 1144045712428351662)) (node (node (lf 84023517546404981246148614) (lf 1135001672419639340) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855785096552530086) (lf 1022421580158320678) (lf 855785096552530086) (lf 855785096552530086)) (lf 51132995510293) (lf 114852565098911132447113276)) (node (node (lf 10805772432) (lf 9372062981116543303732) (lf 10805772432) (lf 10805772432)) (node (lf 138551150198964) (lf 8117261024846317568014) (lf 138551150198964) (lf 138551150198964)) (lf 8389369933) (lf 3309861))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (node (lf 103915460059301) (lf 9371909873022863589454) (lf 103915460059301) (lf 103915460059301)) (node (lf 8486466157489772093574) (lf 1044923084815794202) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 811083)) (node (node (lf 927820697673220230) (lf 126452763590758) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550856883) (lf 1117019159479058534) (lf 12550856883) (lf 12550856883)) (node (lf 44535523106831) (lf 990910676015480920) (lf 44535523106831) (lf 44535523106831)) (lf 1859795)) (node (node (lf 12416393367) (lf 9371783754641110941742) (lf 12416393367) (lf 12416393367)) (node (lf 136901614297241) (lf 1044959920871243838) (lf 136901614297241) (lf 136901614297241)) (lf 118761685827734) (lf 8523849825)) (node (node (lf 88253503491431971867082756) (lf 1116992771199860790) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341815) (lf 7674701296663068655630) (lf 4228341815) (lf 4228341815)) (lf 6376054863) (lf 3424567))) (node (node (node (lf 1187975) (lf 1026915281966759980) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488437388) (lf 126450683084884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638012103) (lf 828753601639153702) (lf 15638012103) (lf 15638012103)) (lf 1663147)) (node (node (lf 14026940557) (lf 9297942734051098345516) (lf 14026940557) (lf 14026940557)) (node (lf 103915996995749) (lf 124805308399638) (lf 103915996995749) (lf 103915996995749)) (node (lf 1071971074416656526) (lf 8117414165925346115632) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16980549813)) (node (node (lf 102264984453258) (lf 1026916380069101614) (lf 102264984453258) (lf 102264984453258)) (node (lf 105016045559963) (lf 792721504743063564) (lf 105016045559963) (lf 105016045559963)) (lf 136354006220952) (lf 3514795)) (node (node (lf 56628540203047) (lf 927843784262795322) (lf 56628540203047) (lf 56628540203047)) (node (lf 139650796044462) (lf 936836693356052500) (lf 139650796044462) (lf 139650796044462)) (lf 1859747) (lf 3162439))) (node (node (node (lf 9597722763) (lf 100064484524086) (lf 9597722763) (lf 9597722763)) (node (lf 105015105904783) (lf 1035945569556414550) (lf 105015105904783) (lf 105015105904783)) (node (lf 13893198019) (lf 855785095008075832) (lf 13893198019) (lf 13893198019)) (lf 15906480301)) (node (node (lf 7748434236364146507923) (lf 918828888426643500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638441930791) (lf 124807724400708) (lf 34638441930791) (lf 34638441930791)) (node (lf 114912791199888) (lf 7969930293024530235454) (lf 114912791199888) (lf 114912791199888)) (lf 136905641107641)) (node (node (lf 1279072875734843412) (lf 927840486801653812) (lf 1279072875734843412) (lf 1279072875734843412)) (node (lf 4094124077) (lf 7969822179145682452492) (lf 4094124077) (lf 4094124077)) (lf 1810525) (lf 3326229)) (node (node (lf 3825606697) (lf 1116994970223116346) (lf 3825606697) (lf 3825606697)) (node (lf 13624729795) (lf 8117396136133673811988) (lf 13624729795) (lf 13624729795)) (lf 1892455) (lf 3178841)))) (node (node (node (node (lf 1335435) (lf 3457387) (lf 1335435) (lf 1335435)) (node (lf 11611234443) (lf 1135019264605683788) (lf 11611234443) (lf 11611234443)) (node (lf 56630151028807) (lf 855766398881218582) (lf 56630151028807) (lf 56630151028807)) (lf 136904835899593)) (node (node (lf 918813498284261508) (lf 117656804655190) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 797232803100295312) (lf 1144040757645852768) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 121510062301325) (lf 891820489096872004) (lf 121510062301325) (lf 121510062301325)) (lf 7583965233)) (node (node (lf 963853893275631750) (lf 1116987273641852972) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 855784546461073558) (lf 1022421580829409328) (lf 855784546461073558) (lf 855784546461073558)) (lf 52232775721031) (lf 1139548161054703836)) (node (node (lf 10805772432) (lf 9371783759039157452854) (lf 10805772432) (lf 10805772432)) (node (lf 1564735) (lf 855771899660582926) (lf 1564735) (lf 1564735)) (lf 138553297944780) (lf 3457325))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 113257214640206) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436416071) (lf 8117396139432208695322) (lf 5436416071) (lf 5436416071)) (lf 1958125)) (node (node (lf 1187857) (lf 136348368306288) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 9372081023002843512934) (lf 12550824083) (lf 12550824083)) (node (lf 100949364644900102929465358) (lf 127554087092318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8121131093)) (node (node (lf 14563877013) (lf 927837187193028654) (lf 14563877013) (lf 14563877013)) (node (lf 1116994424628740264) (lf 1044959922079203408) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 66526426882133) (lf 1040497)) (node (node (lf 99517413531813) (lf 9371972910223507357750) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 882783598598979598) (lf 8523341883) (lf 8523341883)) (lf 6510338141) (lf 3391803))) (node (node (node (lf 1187973) (lf 837765197128482862) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169894) (lf 139646433230932) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564335817) (lf 1044926383753330726) (lf 14564335817) (lf 14564335817)) (lf 7584194637)) (node (node (lf 7674638256168252850316) (lf 810742497369554988) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 1130507970409906202) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750412365) (lf 7969876242132420296752) (lf 53331750412365) (lf 53331750412365)) (lf 8523800663)) (node (node (lf 981886983751221386) (lf 9372062977818008420398) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029098) (lf 882793497290637324) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 104576584825608357357961290) (lf 3227913)) (node (node (lf 127005875364007) (lf 102262098264122) (lf 127005875364007) (lf 127005875364007)) (node (lf 4228325425) (lf 1044923084413141012) (lf 4228325425) (lf 4228325425)) (lf 107598678076773038304280612) (lf 3342663))) (node (node (node (lf 10403045515) (lf 102263507648570) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 9372081014206750490710) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698504331) (lf 990893083829436472) (lf 14698504331) (lf 14698504331)) (lf 7584210991)) (node (node (lf 5704458261) (lf 927836088755142700) (lf 5704458261) (lf 5704458261)) (node (lf 93696104730989123407855654) (lf 124809066578008) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167571) (lf 7674737355146901635140) (lf 5839167571) (lf 5839167571)) (lf 136905573990584)) (node (node (lf 4228079639) (lf 963869283820683316) (lf 4228079639) (lf 4228079639)) (node (lf 8389107765) (lf 8117423153333391573004) (lf 8389107765) (lf 8389107765)) (lf 51133398294605) (lf 3293463)) (node (node (lf 11879653543) (lf 1116994970223247418) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 720660612841160726) (lf 1613893) (lf 1613893)) (lf 131407277777095) (lf 3359067)))) (node (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 1144026463994773580) (lf 12550758563) (lf 12550758563)) (node (lf 98531217821732469624815622) (lf 846764701211131930) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1049465172316979368)) (node (node (lf 5301739535) (lf 126452763508832) (lf 5301739535) (lf 5301739535)) (node (lf 1466419) (lf 1135043453861691488) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 107762877710404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 811059)) (node (node (lf 1677910037) (lf 6715425586424339398702) (lf 1677910037) (lf 1677910037)) (node (lf 66524279136309) (lf 1022421581366280248) (lf 66524279136309) (lf 66524279136309)) (lf 103367511432038939215151174) (lf 9335178535360133824700)) (node (node (lf 11476967587) (lf 100062001266742) (lf 11476967587) (lf 11476967587)) (node (lf 8523341883) (lf 87970460450830) (lf 8523341883) (lf 8523341883)) (lf 6510338139) (lf 3457327))) (node (node (node (lf 1368199) (lf 3506559) (lf 1368199) (lf 1368199)) (node (lf 103915460010125) (lf 1117005965339525198) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973286981) (lf 8117540254620284813338) (lf 5973286981) (lf 5973286981)) (lf 1941675)) (node (node (lf 3288473613) (lf 139647037456496) (lf 3288473613) (lf 3288473613)) (node (lf 33538930286613) (lf 9372081032898448162936) (lf 33538930286613) (lf 33538930286613)) (node (lf 114912858300559) (lf 6936768496512700645414) (lf 114912858300559) (lf 114912858300559)) (lf 8389566517)) (node (node (lf 1269787) (lf 963865984212058158) (lf 1269787) (lf 1269787)) (node (lf 1116994424494424216) (lf 7674485122781442850828) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 103971162662587912732344344) (lf 1024097)) (node (node (lf 8412490009117514285188) (lf 1144014369366868022) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523341871) (lf 720660612706942996) (lf 8523341871) (lf 8523341871)) (lf 6510321753) (lf 3522875))) (node (node (node (lf 1253521) (lf 95666438012974) (lf 1253521) (lf 1253521)) (node (lf 97318524510351) (lf 139646433362004) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107537483) (lf 882802294725836848) (lf 6107537483) (lf 6107537483)) (lf 7315693613)) (node (node (lf 10403094675) (lf 819749696624312364) (lf 10403094675) (lf 10403094675)) (node (lf 6936804533563976614036) (lf 124805711134758) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53331750412305) (lf 936845485825196080) (lf 53331750412305) (lf 53331750412305)) (lf 2039929)) (node (node (lf 6241345557) (lf 837768494254080052) (lf 6241345557) (lf 6241345557)) (node (lf 9224227823600260169882) (lf 87970326233100) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 104576584825607806998102042) (lf 3195149)) (node (node (lf 8486322024707295297670) (lf 9298122885732774887482) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 499769) (lf 6936768486617095995412) (lf 499769) (lf 499769)) (lf 134705812644005) (lf 3178833))) (node (node (node (lf 13624369291) (lf 112159112298572) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 1144034160576036954) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132727140365) (lf 936852087324147772) (lf 51132727140365) (lf 51132727140365)) (lf 8523735119)) (node (node (lf 83572884127876) (lf 1144008871808499756) (lf 83572884127876) (lf 83572884127876)) (node (lf 101717107957911) (lf 16845635678) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430134467) (lf 8560280156475442823248) (lf 14430134467) (lf 14430134467)) (lf 1040507)) (node (node (lf 6375858203) (lf 98963563479092) (lf 6375858203) (lf 6375858203)) (node (lf 4094074925) (lf 990868890144440332) (lf 4094074925) (lf 4094074925)) (lf 8389369947) (lf 3522845)) (node (node (lf 12416524453) (lf 9372080998813587701818) (lf 12416524453) (lf 12416524453)) (node (lf 55531042086981) (lf 792721505414152214) (lf 55531042086981) (lf 55531042086981)) (lf 1071984270166999206) (lf 3490139))))) (node (node (node (node (node (lf 1204357) (lf 3424613) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 1135019264605585484) (lf 1400875) (lf 1400875)) (node (lf 125907840311491) (lf 891800697216483350) (lf 125907840311491) (lf 125907840311491)) (lf 66527500755045)) (node (node (lf 5167521805) (lf 113258758144078) (lf 5167521805) (lf 5167521805)) (node (lf 3288719377) (lf 9372063002007264231514) (lf 3288719377) (lf 3288719377)) (node (lf 114912724082829) (lf 882809991307231294) (lf 114912724082829) (lf 114912724082829)) (lf 17114718415)) (node (node (lf 5838675991) (lf 1026915279752134700) (lf 5838675991) (lf 5838675991)) (node (lf 105015642841239) (lf 1044959919126413348) (lf 105015642841239) (lf 105015642841239)) (lf 51133264076869) (lf 2056411)) (node (node (lf 1288081174635429910) (lf 1116991671688364084) (lf 1288081174635429910) (lf 1288081174635429910)) (node (lf 139100906021037) (lf 7010438366023221690382) (lf 139100906021037) (lf 139100906021037)) (lf 68725718556749) (lf 3522847))) (node (node (node (lf 565253) (lf 3539315) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651596) (lf 963883576398102606) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7896134315035445444742) (lf 972865490777735194) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 892971)) (node (node (lf 113811198713999) (lf 139647037456480) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550840499) (lf 1117018059967430756) (lf 12550840499) (lf 12550840499)) (node (lf 8707854109071898083468) (lf 990906277968969808) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007219)) (node (node (lf 5973155865) (lf 9371765740242601426990) (lf 5973155865) (lf 5973155865)) (node (lf 101717107974297) (lf 1022421581634715708) (lf 101717107974297) (lf 101717107974297)) (lf 119311441649815) (lf 140204511707326)) (node (node (lf 55528894275619) (lf 981884781841825846) (lf 55528894275619) (lf 55528894275619)) (node (lf 8523341871) (lf 7674638246268285353998) (lf 8523341871) (lf 8523341871)) (lf 6376087631) (lf 3506485))) (node (node (node (lf 598041) (lf 837764097616855084) (lf 598041) (lf 598041)) (node (lf 8707655931444491223180) (lf 119853210615892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512069) (lf 855774099891798052) (lf 13490512069) (lf 13490512069)) (lf 1859787)) (node (node (lf 14026940559) (lf 783720898799976492) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447603) (lf 1022421578547707918) (lf 103916265447603) (lf 103916265447603)) (node (lf 1071971074416656582) (lf 7305757426680649449520) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16712114405)) (node (node (lf 6107389979) (lf 1116988373153349678) (lf 6107389979) (lf 6107389979)) (node (lf 94905178115550791936065562) (lf 720658413146783756) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 136903762043033) (lf 3416479)) (node (node (lf 56628003282983) (lf 918836585008037946) (lf 56628003282983) (lf 56628003282983)) (node (lf 105015844192430) (lf 846764700808478740) (lf 105015844192430) (lf 105015844192430)) (lf 1876195) (lf 3195205))) (node (node (node (lf 1646761) (lf 98964972896308) (lf 1646761) (lf 1646761)) (node (lf 131404458762415) (lf 117655261151318) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758980291) (lf 96767761432624) (lf 13758980291) (lf 13758980291)) (lf 15906676909)) (node (node (lf 14161207443) (lf 837764095133827116) (lf 14161207443) (lf 14161207443)) (node (lf 9002857885867424645268) (lf 138001327063100) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912791199944) (lf 7969876246530466807864) (lf 114912791199944) (lf 114912791199944)) (lf 66527500640313)) (node (node (lf 6241296397) (lf 918833287546896436) (lf 6241296397) (lf 6241296397)) (node (lf 8389107771) (lf 7674638245168773726220) (lf 8389107771) (lf 8389107771)) (lf 1126020867820175514) (lf 3195157)) (node (node (lf 3288670245) (lf 9371927876426256826426) (lf 3288670245) (lf 3288670245)) (node (lf 13356277955) (lf 6936804515414115024916) (lf 13356277955) (lf 13356277955)) (lf 9003074085041039229092) (lf 3539285)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 9298140910026889052236) (lf 11745468587) (lf 11745468587)) (node (lf 1026932878448541828) (lf 87970997321750) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 108807751488355205353373736)) (node (node (lf 112711552835723) (lf 117656804573268) (lf 112711552835723) (lf 112711552835723)) (node (lf 97318524526737) (lf 126451354222688) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323589) (lf 990896382364319806) (lf 130306155323589) (lf 130306155323589)) (lf 7584161873)) (node (node (lf 118207768879251) (lf 1144008871808598060) (lf 118207768879251) (lf 118207768879251)) (node (lf 855785096552530070) (lf 1022418282294476848) (lf 855785096552530070) (lf 855785096552530070)) (lf 102762974726248130400632900) (lf 139104664527069)) (node (node (lf 10805772432) (lf 9372080995515052818484) (lf 10805772432) (lf 10805772432)) (node (lf 138551150198956) (lf 792721504877281294) (lf 138551150198956) (lf 138551150198956)) (lf 139103053766861) (lf 3162407))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (node (lf 95119232770189) (lf 981897974907617358) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486466157489704943750) (lf 8117306067439661121562) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 811051)) (node (node (lf 7600842263877932630150) (lf 126452897808486) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12282388643) (lf 1135033558256975974) (lf 12282388643) (lf 12282388643)) (node (lf 52232238784527) (lf 118757993988184) (lf 52232238784527) (lf 52232238784527)) (lf 1859763)) (node (node (lf 14563877015) (lf 7600977388355065577518) (lf 14563877015) (lf 14563877015)) (node (lf 136901614280873) (lf 124807858077766) (lf 136901614280873) (lf 136901614280873)) (lf 118211594469526) (lf 1040509)) (node (node (lf 88255274414891845003001860) (lf 1135007169977778230) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705591) (lf 855762000834707470) (lf 69823216705591) (lf 69823216705591)) (lf 8523604055) (lf 3473719))) (node (node (node (lf 1253511) (lf 1035922481221517356) (lf 1253511) (lf 1253511)) (node (lf 1433647) (lf 7516979284) (lf 1433647) (lf 1433647)) (node (lf 14027399365) (lf 855775199403425830) (lf 14027399365) (lf 14027399365)) (lf 9224444023323630321834)) (node (node (lf 11879587985) (lf 9371729710346070769708) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447589) (lf 1022421579084578838) (lf 103916265447589) (lf 103916265447589)) (node (lf 1071971074416623758) (lf 846773493277622320) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16443547829)) (node (node (lf 119857170497674) (lf 1116988373153480750) (lf 119857170497674) (lf 119857170497674)) (node (lf 103916399648923) (lf 828750301762093068) (lf 103916399648923) (lf 103916399648923)) (lf 1117012018962432152) (lf 3383707)) (node (node (lf 88859811120682653817520134) (lf 927843785336537146) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 139650796011694) (lf 972865490375082004) (lf 139650796011694) (lf 139650796011694)) (lf 1876069) (lf 3211591))) (node (node (node (lf 10403029131) (lf 1116992772072472630) (lf 10403029131) (lf 10403029131)) (node (lf 105015105872015) (lf 1117010363386036310) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698537163) (lf 882806692772347960) (lf 14698537163) (lf 14698537163)) (lf 1957999)) (node (node (lf 1220629) (lf 918828889500385324) (lf 1220629) (lf 1220629)) (node (lf 34638441930775) (lf 124807858618438) (lf 34638441930775) (lf 34638441930775)) (node (lf 114912791167120) (lf 8117504245614475083838) (lf 114912791167120) (lf 114912791167120)) (lf 136904835801273)) (node (node (lf 1279072875734843404) (lf 9371873829932193398836) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 8389107771) (lf 8117396131735627300876) (lf 8389107771) (lf 8389107771)) (lf 53332555817045) (lf 3162391)) (node (node (lf 7046832169) (lf 1144016568389992506) (lf 7046832169) (lf 7046832169)) (node (lf 14161600707) (lf 7674692292762348781588) (lf 14161600707) (lf 14161600707)) (lf 57731273252903) (lf 3211609)))) (node (node (node (node (lf 1597579) (lf 3506539) (lf 1597579) (lf 1597579)) (node (lf 11745452195) (lf 1144026463994642508) (lf 11745452195) (lf 11745452195)) (node (lf 56630687948871) (lf 738678310154043418) (lf 56630687948871) (lf 56630687948871)) (lf 136904835899561)) (node (node (lf 918828891447050372) (lf 1144031962157006934) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318457409680) (lf 136347495825504) (lf 97318457409680) (lf 97318457409680)) (node (lf 130306155323533) (lf 936856485370658884) (lf 130306155323533) (lf 130306155323533)) (lf 111225344864161882050265136)) (node (node (lf 963870386017198214) (lf 1135001672419770412) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1515577) (lf 1022424879364341808) (lf 1515577) (lf 1515577)) (lf 52232775720983) (lf 1139548161054703804)) (node (node (lf 10805772432) (lf 918834385984782390) (lf 10805772432) (lf 10805772432)) (node (lf 4228341815) (lf 936836692953399310) (lf 4228341815) (lf 4228341815)) (lf 138553297944780) (lf 3359023))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (node (lf 103915728511117) (lf 1117005965339394126) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973286983) (lf 7674701303260138422298) (lf 5973286983) (lf 5973286983)) (lf 1941731)) (node (node (lf 1140973581) (lf 136348502524016) (lf 1140973581) (lf 1140973581)) (node (lf 6863008549520194945170) (lf 1135043453861691504) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644900102929432590) (lf 6789149506826970382372) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8121131061)) (node (node (lf 12416458905) (lf 927837188266770478) (lf 12416458905) (lf 12416458905)) (node (lf 1116994424628740248) (lf 1044959922616074328) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 66526963769431) (lf 1040481)) (node (node (lf 125905692598437) (lf 1035927977370370102) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309039) (lf 891790797853736974) (lf 4228309039) (lf 4228309039)) (lf 53332690018385) (lf 3440955))) (node (node (node (lf 1253509) (lf 95666437881902) (lf 1253509) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 1144040757645852756) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638077641) (lf 828759099197292592) (lf 15638077641) (lf 15638077641)) (lf 7584194605)) (node (node (lf 1204243) (lf 810742498443296812) (lf 1204243) (lf 1204243)) (node (lf 134702591025301) (lf 1130524463084568602) (lf 134702591025301) (lf 134702591025301)) (node (lf 62127843434573) (lf 8117450194722365145136) (lf 62127843434573) (lf 62127843434573)) (lf 7986798679)) (node (node (lf 981886983751221386) (lf 819754094670823476) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029082) (lf 936836692819181580) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 104576584825608357357961242) (lf 3260681)) (node (node (lf 6715398561535624495238) (lf 1144016568389894202) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 516153) (lf 7231862348601457147924) (lf 516153) (lf 516153)) (lf 107598678076771388835266596) (lf 3440973))) (node (node (node (lf 11476787339) (lf 102262098051077) (lf 11476787339) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 119854284406874) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1679437) (lf 101165807943736) (lf 1679437) (lf 1679437)) (lf 8523735143)) (node (node (lf 5704687637) (lf 981879282807242796) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730989123407855638) (lf 124809335013468) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107603027) (lf 891820484667686980) (lf 6107603027) (lf 6107603027)) (lf 1121530463204868280)) (node (node (lf 6375563287) (lf 981883681256456244) (lf 6375563287) (lf 6375563287)) (node (lf 499757) (lf 8117504218126684389388) (lf 499757) (lf 499757)) (lf 68725718605909) (lf 3326231)) (node (node (lf 12416524455) (lf 1135009369001164858) (lf 12416524455) (lf 12416524455)) (node (lf 55530505150531) (lf 7010456384819777716246) (lf 55530505150531) (lf 55530505150531)) (lf 128108608413863) (lf 3391835)))) (node (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 963883575726997582) (lf 12550758539) (lf 12550758539)) (node (lf 98531217821735768226848774) (lf 855771900465889306) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 9150634525732254580904)) (node (node (lf 5301985295) (lf 126452897726560) (lf 5301985295) (lf 5301985295)) (node (lf 3691421747) (lf 1144050653250650208) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 1044942876427747396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 679987)) (node (node (lf 3825410071) (lf 810743596881182766) (lf 3825410071) (lf 3825410071)) (node (lf 8120639543) (lf 972878681226281016) (lf 8120639543) (lf 8120639543)) (lf 103367511432038939215052822) (lf 2089087)) (node (node (lf 12013838499) (lf 100063075008566) (lf 12013838499) (lf 12013838499)) (node (lf 4228309039) (lf 1044923084010487822) (lf 4228309039) (lf 4228309039)) (lf 6510338135) (lf 3506479))) (node (node (node (lf 1630343) (lf 3539327) (lf 1630343) (lf 1630343)) (node (lf 130304812884133) (lf 1135020364117442638) (lf 130304812884133) (lf 130304812884133)) (node (lf 7047028805) (lf 747687708834709540) (lf 7047028805) (lf 7047028805)) (lf 1958115)) (node (node (lf 5435957261) (lf 1135043454465704056) (lf 5435957261) (lf 5435957261)) (node (lf 31339638464533) (lf 124805308317708) (lf 31339638464533) (lf 31339638464533)) (node (lf 131405666967751) (lf 8560081975002093977638) (lf 131405666967751) (lf 131405666967751)) (lf 7852564565)) (node (node (lf 483355) (lf 963865985285799982) (lf 483355) (lf 483355)) (node (lf 1531963) (lf 8117206980551277395980) (lf 1531963) (lf 1531963)) (lf 103972048106303450790821912) (lf 991345)) (node (node (lf 8412526037914533249156) (lf 9298276005921082507318) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105015911309487) (lf 8117261028144852451348) (lf 105015911309487) (lf 105015911309487)) (lf 6510321745) (lf 3350935))) (node (node (node (lf 1384593) (lf 1135002772535476270) (lf 1384593) (lf 1384593)) (node (lf 105015240155303) (lf 981902372954128470) (lf 105015240155303) (lf 105015240155303)) (node (lf 5302214723) (lf 891809493980594224) (lf 5302214723) (lf 5302214723)) (lf 8389500973)) (node (node (lf 12013707411) (lf 819749697698054188) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 124806382223408) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62128917192781) (lf 8117540266714912718896) (lf 62128917192781) (lf 62128917192781)) (lf 8121147497)) (node (node (lf 4093861901) (lf 9297996781644673400884) (lf 4093861901) (lf 4093861901)) (node (lf 1548349) (lf 1044923083876270092) (lf 1548349) (lf 1548349)) (lf 121510733439131) (lf 3244301)) (node (node (lf 1384489) (lf 9371909862027747311674) (lf 1384489) (lf 1384489)) (node (lf 499761) (lf 7010555462912068419604) (lf 499761) (lf 499761)) (lf 128108474179749) (lf 3211601))) (node (node (node (lf 7453250302387237781643) (lf 112159246516300) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 9371981937213971415130) (lf 1450033) (lf 1450033)) (node (lf 51132458639373) (lf 972880884343177276) (lf 51132458639373) (lf 51132458639373)) (lf 7449731119)) (node (node (lf 810731505810817156) (lf 963864884700430380) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091751) (lf 127558583844968) (lf 105015777091751) (lf 105015777091751)) (lf 14430134419) (lf 1007707)) (node (node (lf 4228046863) (lf 1116991671688233012) (lf 4228046863) (lf 4228046863)) (node (lf 68723570810925) (lf 720657313769357326) (lf 68723570810925) (lf 68723570810925)) (lf 53332555767885) (lf 3408159)) (node (node (lf 15637749925) (lf 927853679867445324) (lf 15637749925) (lf 15637749925)) (node (lf 97926090784102505085681668) (lf 828750302433181718) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1044962122311188646) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p24575 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c0c38e471b8e061c6a38bc7030e2d1c5638187149bef00e46fb4d958e0e3652392c6390c6a1c923a2ce031379000e3a280029c071c143924e01815601dc03c864e919b3804144828b119938064a88281122d37fe5a38bbb02b22fd26fec649043e08746fdc6b31bf313f427f801e997732f466082f1182532de63583e118b1175618c85d5035632ec2f78cb69bef031c25e8df29beb1a8c3784df380f202b26f8c219077e09e26f7c6c70b8e179c37981fd1bad37b632e81ab044937ae2d185a914f50fbe1f7803f0a5937a62e68649037e091a25ac45b09aa12d26f3c3e118ed37561968dd49bcb14ac6f1c6a50de9378664d85d1189136a600b84711b510fbe296852b07de10a26efc139032d3776225845107e5376e097812d0de937663538dd78de21bcc09d83329bab0cac0344dd396a62f240b38c8e9ba332245ca84ad1915373e01d803d062937365c48b3b02b22dfa6e5cc29181a05cc5cd47b3801a003c0a7474f8e9e1eca6e4c6a50a4a1bd22fcc4bb0bf11e963d28795903e1e52684c4611a11371e5658abf02b22b42597c417165d3716015802d0d9234626e1cc19178605645a644b18cf61b640e684b09b8308346b54d0d841a34326dfc22b0c9d1f6640f87d89b7b2d440ac8c1c9b772ef45bf817b17a536e60158029005e2f2c5aa8159184136de29186b28bab06ac2ea479383561e4a6dac2a1058536c63648db08bab19742e186c106e20a7c18c85d505862026404881f0f49201e10583631ad51e4e36085c30cba0a0410483710baa0894403882b0f2536ce3ce87b89a4b34943504db1805600b41528db08f2f20e43cb4db186520b8a582c1ab160936be02a8059052136b632282468f8313b43e04a0f903e20223aac8290eaa012a503c7ed0edf20b43b748239066208c35048858a3222123b3c82f0ecd15fe21e85428ae315fc2b88a150aea294a2b8c56f0ae2281a2bfca7b141e15fc5254dab825e044a6d4c42b09a11eb641587ac904b20ac41286a08a3b1b5c28e8d6d0be11f7e3ef875d905e1d726d3c4550de1226644c889b00d11d5e02587570fe13696063806882a704ec034415182a6004c0a84da3868a147c2ae47e9862a0c34071812d02291e0e15a82b31015147e3de87c30ffd062e3c184b70b82147c0c587e910561e023c1c7d9103e1e0c0c547278e0a1a0439342f98db60be23edc8030fb536863e187bc901f207c4074d9f89da20c26b5c701072e35aa6cec0d309e2366e033829a9b330e6c6834d938e12364a6b8c5c51ae1365e06280ac9b2b191c356856885f3042c17c4d9386aa1a9c38b4d9188a601a26c7c75700951ec640087b09b1b17dc30f474f8e9e1e4240ac8150c65362e085809f031535ce38486b105660ad46b9856a9b13140400f4d878432193a6c2c80b0c9d153638483c30a991fd641c87f49a3b1c240a584751a3a360e384821f02960d6a6c0c06100ca063a6bfc97f0e86261a2a6c6890e5515260718118852f1524032854c85270a5c02f82929afb11c4236801e8be717142f94d7b878a1c9a6bcc1f903e6179a409c74f102618ca3fec633106220e4409474d8e9a1ff26bbc8330fed35d623a8d7388e6007a405c46b08ce007a3dac01b029d0fc603e83f101d6007a3ccc3870cd609123a5c5cb0b9a007a3a3c4f70aea1552258c5c50f6a1ee43a3874b0f32202c40a82590be612c4319480d905620326b8c4170be535be0a38c2a9adb203c40f87ea9ad70a8c1a04d6989ea14726b3c13b067935963fa883910611e7640f879c9ac7075c34281da8eaf206c3ab4d6185621acc073830e9abf0f9c2144d5d805a07cc0cd81be85cf0c0419942dd85ba1a9c1734d5b819e065a049c029046e024a6acc4fb0ac9037e07080df0d65355e15383549aab0a941874d5380561b240814d518d6214a20f7c1ef18ae07c463441ef83da07bc63c45f98b9217e43274d4f8d9e0b826a6c19b0379352e17082dd0d921b3c0ff861e87db00fc1f68465084d352601e820f042207626a3cc890872324a64ac6650c39312e6258ca30866327a625c439087e325261fcc3f18aa07846254c3f83ca07ac61f40fb81ba03ea6a2c3c70d120f2a6a1c0dd026603ea6a0c20f0cda11a43274d3f807e11340344d3d867218440df4cab8d221a546554d3b846e0a6a69cc7050d6534de19d83330d920b9269acd31012a19b41224d3381920632698c029012534b60f98d2c9a5f04dc0ca4d2d807a066c0ed47cd905a1f32695c7b510661dfa1bec3b1013e0622114c1ab06fa08a2694c7030cc61b2c38b4d2788ae01a2312c6250e1a20c43a787b310420d0431786a08c4b189431386a106823496412882b0f6d1d2606d8100845316241fe86bf0112170c2eb88070e921e4c3eb82290c621202691c05d0a95348627a85330a39347e34584d089db20e43d944e789ce01842764d1d8d6215aa67fccff0ad5346e210801e845319841144d19854e0b922f2c5c70bc9345e22886f09a2b1c1c27d846f0ac5342e3838d0a9a271cdc5584d119076343e41987b4845302241144d0d85420d02685c46f066f13ec2b54335866e018c19a4d098dfe13dc2bb85549a0f1bfc0a38344906f20e441b4d0586ee340e0448b509a030ddc044816e99ff1404281801e8327172434281d50c0106460c8805d0325186e02e80630535186630c80670c35) (q (ReplayFast.packedGroup 6 0x249272ac6cf0bc9394e1ca87289ca31b6436d8a6c9c9f04a40894e4d875a27e2725cab90e5a2a5a724c21f06b1391e24c864e9c8b027c33f82569c87019c0318552896b027c33f84b49c8319341244e3f85460d0a71ec12f022d1e1e3c387fe8f53032425046a18f521a8271dc05f00c6063a71cc6350e5538de353872b0c8a0d5271ac1390aa601840ca4e33826e0cea716c05d09e137a609f83429b470a9c1704d99869a054211fc23f0c9d34360dc86670bd533ee1b1820b06892ede345864e936f0d341e549b384260d524d3c2a70d65269603b80b2933f084c6ab499b87fa162467d49998ef605ba492c425098d143e4d5850f1056368a416c3eb081120ae3408e028bff18442ff482981ee05b22ffc5fb0bfe18d43428d7903ae066c2f347cb87ce109a3a2c13f1bd11a6e28f869a8a1f20a4416850f134e26ac3a289a51b4626dc4cd841710561f2c0308e070e7a249405889bb013e2edc36286be8e8b1f2c032854509f63434295844d02261bc407186c50ad626ec321872d0e89143e28789aa8a3b0ffc3df804a8a1f20ac4cc89a50f96147439e89bb133e1b1428749998f9601942a28d0d089a1bc43628e2c9327198c36587148d7f112c22686f08a1f13e403380650a6615bc287835f06660e141c4899311be051c10585570a3e3662287cd290e2e26cc33486bf13320ff42874e3180ea02aa717c6c51a7a116437a451d936e266c20b8679133e14cc27a851d0c0634f4716c73d137538ae04f8bb69c530e141e34e27825a044a3e5c7cb1059389609d85528f9726ac6d187cb134a20ac4db81091c0e266c2168925082e027c5db80b1018632823e5cda3105604247038e030e52266c49286350c8619bc1ca809f0e7a26ec36287150e2e15b43e5899f078e15541a68337134d388e102861c9c4308143104e1f8372187270ec2010665386e10c83549c3301d4059474781be03fa2e9c65b0ba5143e2ba850f0e8d385e0dc82de9acb35943864e158cbe1c32709c0170155384636482e09c1f04343b78750907f018c2a386f9107e1bd2706c6690e29382e03a80ac9c13038c0a64e078d12380a702c5910e293806334858f0e2937a61068de89057168c2d0882a9bd30dbc3868d9f0689373e06380b09b5319a438b4829821220a26d1c7371379362e3218e029af707ec0e14d3d8d8a1bca69dc2030c3920b641689b88aab13dc23085548f971fec3ff87d90f0e12d44cc858f134e05040c4450f8a1e1f2c3fc4d3581c6044a686c52d0a5213fc0894cff89f6158a41fc6c70c39174e1fe85d2907308341a4482b905626f2419c0c50161132632184c8905f0f9c215482d8e8226aa415c99b02131a1c7014107820e0424001c0030ea120a64de873713551d1e22e8746831716840c548278742362a410c7011b45207e0fe8d3c8c4b1bec312481d8072380240dc5c71bd120660068da88a3b171428e47e99b9e1fa240bc70719fd20560148d3490231c146bd48038e023432173c12d05cd1d1e37f87469003032c69d43458e020d122e9c5c30ba517c62e285f0835f00940d741ad804a06b2200c02708010ffe01383fe8807009c201408b8042022a086c033021903e601180f8814300c405041cf806a073a202c027080906c601281b0883700dc20d441d806e107220cc0370831107e01b841e8f7b20e43de47c990361f223c5c81b0f151f4e40d88108fa3206c3e947c390521f423d4c7c30f511e1e3e187868efb1f0c3be478590061e123bdc8030ef51fde40f88148fcb207c40e47a390561e8a3e5c82b0fc91efe3df87ca8fe71efc3f947e18f7e1f823eac7bf0fa91e36400878c8f8f20bc3e34003905a000a3c7c82d0f1d1a8641386a08f7b20843504633903218ca3adc8170c65012e3ad804a8eb31d6402547538ea6012a3a8c751009512061fe865b0d7e1204040824b034a175a37ec7bd0f8620fc391469b8b520ed40a383430d3e1bf41a286310d3618ac391883b10661fdc2ae43418e020d021a4c70106910d0e3808342868f1c041a3470d8df61c32391c6fd0e45156637f85588abb1bfc2ae45558dfe15522abc6ff0aad156e37f855a8baf170c2eb42298cc208a26f9c0391be537762e58ddc9b5700ec6d54d978072365a6b1c03d1ac5024e06580929af3171c6bc4d5f807e357a3ccc2130f31152601d8548866f1c1c19b4d598e0e35626abc7091aad35360f98d4c9a8700ac6a140fb805603ea0ebc03d03ad076601e81d883b700f40ed41dd807a0772215c03f085510be01f842e885300fc2144427807e109a216c03f08591ca638287288e571c1439541bd805a06f22b3c7070acd1596383856486bb1c241ae456b8e0e15aa2b1c7070ac515a638385688e331c0c38c40978052025a04ac0290129068e2e681a287e7172c1f941018056040207ec02b01f902be01c80ae816700e405946018b9218023a4c02b0e91045601d8114823300ec08c41178076045a058c039016102ae01c80aa815b00e405640998052026207fc02b01fd044e01d8112820700ac08145e78b8e179a2ffc5c90bfd17f62e485fc8bf717242fd41bb805a06ea0e1c02d038506fe01681be838300b40e0440b805e102a204c02f0811103e017840e881b00bc2064411805e10421aac70906a90d5e384835686b31c241ac435b8e120d6a2f4c5c70bd117ae2e385ea8e3b) (ReplayFast.packedGroup 6 0x4462d819901a6322c0628b95086a32240218c8d19220b4c77187ca85a732440088c5b0332034c645843b190e03145ca8443192610d46448043191a119426685f51dc620ba0ccc01118b6010c646819908620b4c643843f086610ec6498c891916080c69f8029084613bc25f84c109763b94252863d192a19b42fb827d0529108e1698c8708763bc464542d38022316c0cc802f05a6322c21a84431912324c1018d3e85a700bc0088c5b033210c4169820300d200e45ca803b15d50b4e1698c8f005e004462d8043191a06642188c931a8e00fc1f3806903ea07ec1008c4f18da108c241848f081a152c2f385270a461b1c365856318060c4c17886e3134226fc2bb89a88a73130405742d388621e3a008c43105a62d4c29c8551191210cc64384351916124406681990812004476c8d908aa30b4c5a98043191a15442938c9118061e3476d4edd81d201bc1a781549db70b4c5a98539033200a476d455185a62d4c29c8043191a066421885508f1b03043c64edb9a7e3b661028edc8a7310c46498d47088610fc6458c8709223ba2169c43101020b4c29c8c931a8e110c21f8c8b190e0f9c77684089abf03a43594aeb9dc232423c4c19f037d0b4e3c48c4703322ba457582d3190e10fc64980fd05b707fc00c80df05b624f62ee81be85a71e24623819908622ba457582d318f60b6407f801b081a178c06f42d38f12311c0cc83db18da0b4c08147898a721e223c7c48d09e11e266a38c93087e321c1f38443191606940cc8431081a1024332848d0bce323c367816702062f223bac5130a951d8606e80fc8b670bf4359430986121aca29cc043191a06642188edf0aa5102e2ef840c8087010c647843d190e10c421b8c8907ce1104645848d0811010e21b8c89007e10f46438441191611146498199008610c42058d5f095213045ca853908ee12442728b531b2201ac0fc81ff0406313c6238c5b04a2088c0508761011514e621b8c89087a321c211c4311dd1102e21b8c89088a324c21e8c87192216cc01f81990846102c76d8d90881711046458437191213045ca8425088a324c2fb8c4f0bea10f464383e70862034c2728c5b04f6102c1288611127a14e44a34423886e32242228c930bea10c42208c8b0e5617dc6278c9109de031c0698b9504f6316c12889350b62252a0ccc199191a1104645843100ba10dc64484ef098232445ca8ee10332323421e8c870882322c218805d09e2123424881291ba5073e0378094835f01ec0a74199809210c4097813b026a300c6368bc90eea3bac76c8c8b086a10ec2218c89190e324c41784230bee17b462782f1081a173c2ef8c47057e06640d781cf0f1e1e2276cceeb025e01742188eef09e2300c2488c8708663b646444eef826a04bc6018eeb00ba3bbc778c43109e13bbe76c8c890866321c776c48d1ba51d863ae87609dd71dd421887cb19163b9e02e84ee8f9710c421a843b19121f2c643477580ba10c43ba8ee709d2322c21a843b1912321c774c3e708111dd609a8eeb190e1dd4645848d0922374a76cc4c119221e360c08b948eeb1dd42a38063086210d42218c891dd2324a3baceeb190e144c0978c03026a2f2406c813b18da011c02484311db2322c21a84431912324c1f38d5f081a17dc2e785df189e311c1788199057e04340d7878d0ee93b6602e8ed89dd7151c02e8063086210fc219843b1926322464584ef1dd310943104ee788623b9c2788c8a9dcf10c421a843b191210842048c86814301ac0504ee5992212346438433191213045ca8ee5025e3b82772cb95192210c42a58ee38a4e3b860c08c028aa3154476fc6ef1dbb0f846364edb840a080c63683e118b53b6621884ee9daf176c2064ed580da03040564ed38d5e0c42768c46f0ad53b3e0fd81be9d9b07f40de4d91805e3642765c4fb0a553356220843b19a91d663c687589d930c0408b4ec79bf214aa417c447105d3b160cc81ac9a570ec4106837d1a560d12761c51102e21df43f34ebd84263af47454e778e1239da760c13502053afe10983589d7b1a9c1ad4ebb811205c274cc2ad1d313ae615a835a8a6714cc07b84f50a213ade06480989d6b1a0c3274eb380de053a758c17317291e8e3d182c49d5f1b341c282a70e2e18f41ad4ead86320a7c755c0f705893a161d08e849d530ab41874ea78e6e1d0455c4ea58e6e2a1270ac3810d76385273dc2ad078239ec73e4ea3855a0f041ab4ea18e6e27e274fc2a106c20d0a74ec36506ee23a274dc05d05313a661df8e9784320d72503ca070a7d3a563fa87789d271cdc527482994ba20a44c54e9181d63a3e2828017029d3a1608586db1d0914de29b853314b13a3636286f09bfb37f41aa4e8b8cd60e1c38b47df8fbe022a744c0e302293a1e73f8aba9cbb1cbc72e4e8586320a7c17b4e83874a08247224e8182a2307a708c3291c2139fe3978737153127264e784d5139139f61e0872a9cf719141ae4e798cd61c5a73bc2ad0d6539b63648e6c9ceb11643114e73853e2092708c2a51c2139c636687169c6f38dc71c871690231a244084e6f8d8a1bd2736c3290de939ae152832905bd39a610782789ccf1b3c3594e65841e193a731c1411cc313dc2ab4e5f83720b9272ec73d1535259e4b384d512d9396e0fd82989cb3118433f84b89caf0d3c3594e178d9e385a492c4650d06))) (q (q (ReplayFast.packedGroup 6 0x200a241c389090515c62b8858b0afa1634501426984ba09a43274f6f886201843e284cf08ee02526aec5dd1ab93db6030805f081a00740df4f6b81c636aa7b4c42d085e018400b80ae9ecf04d407e4d2380c2348a7b2c1d9002a02aa693c0d31a4d3d8e13081d9002a02ba7b0c027087a363a7afc2d7165d3d7636686cb037d0b9e33586a305ce1c5a7adc3291e993d5e18181da9eab030403680aa9e8704d42a94da78252036c07e4af18262065a577c49501291d663ac81b0943f003402680948d7f1ab4294863f0c8e131c5658af115de2bd435f8a1f15f51fde6d38e22868f1fdc3dc83469e7f017c02e833c9e730194033833c943f12ac28a8a1e9e6f04ac0c64b218262040a544c34302da1dec3dd497981ba0402173c5c70b920b9c36e8a8912f206445718aff1642187c22c86e515e92c86544897903222bfc1018f4492f70c7c4ab497995123d0c17383890cd6180c4bc8ae31e6e3ce46ef8b2092f3171c2e4897b0c0e0c844bc497b864225ea544cf4305ce1b741c485c70b9219ac79f8f5715fe3d545444f59889e2baa7aac66b07123cfc17386dd1eae2bfc7a18f549eaf171c2e482050c3e019419e4f4d8b8e17347a64f558b8e3d52544ca890c162a3a7aac6070c122a2a7a9c4ed0f413d463988a169e9f004c04a4f478ba22bb259bc7c90ee52c8659b86e10dc62c8259bcb250dca2cda7a1c74105cd3d061a386310ab53cce2e385cd103707fc0df46bf95da142c57a42e785ce0e24335881b0d7d2bae2e385cb0819206e575805500be0334069881a95d7015479c8f4e8d7f19ac1c482e71e823ccc7a186bf115e369c22c8aa395e2170457a48af8b8e17247118d3b1e891afe7a186a30de21bcc32487430e6e3d4456f83d915d21afc033805100b23d1c5758f4e8d7f2bfc35186f30de204ec32485c70b9217340df8dd715b6091c17f802915ba1afc034803f115e17bc57746bf8b8e172435f845115de2bb42f785d115453d4657f86a30de61bc409d85c70466080456d82991bae204445d8aa9117a1744034845115d93d3e57885bb15f53d0e79b8f529e670b9c7998ea78e863a9a7a0c6a30cd61c52566c2f115993cf60158f3c9e6f015402b8196965f04cc08142e7965e0b9c79b4f3f9e8204dc02a819685cf0e243358f3f05ce3d447a78237073a2c541f08f4316392cd659a869516353d3e79f82e70cd60e247a78f551c5d3d3e1738f3f071219ac7a78f510b8e1724351805f103634ec3798f559ea23d527a7cf3f05ce3d441c4866b1ea63d3a7a3c13b00d208047a34f55873a3d0a7a9c6a31e82377c37a4f5180aa015c0cb8f4f873a2ba27a3c1fd048d16ae0ec831085cf0e2431f86470b563d1c030806500ce38bc0cb82e71e9e1afc6d384c7113e2bea6d3c6a308ae369a35fc6a30d7d3d3e35685450a55227e2d785b1144d16ae31f86470d5a172401d8039007e227c29784d1112a16ac4434f478cd61c7c1c383890b8e17241e683cb1e8e171c2e682ff065606fc7a7828f1baa1cd44504f4f8c7e19241238277005203046ea4f4d83fa06fa7a5c495019a13c27a4c5c70b92388a7a3cd3d0c3a1a8c37a8d3d00be080c6ef8f4595c60f8456f4f3f870e3cfa7a1cae91e833ce46974f3f8e6a27aa79bc3870c7e3cdc70189ee9e6f3cdc09e81430c8e1ab4799856b14f93cf606e806f0e953cee2e385c900ca018c30e4f3980be033c064881a9e6f0e241af866b1e66260c150839b06861eec3bd8f350ada05b407b8a549e6b1a8c38a4f338c7e380a597cf33152d16ae2d58b2e9e6718fc7018f318e6a2a7a797c4571e5b034c2774f2b8d0e1caa6c6c44d1b19281e199833d05d21b74503810c8eaf1d5c29e4f29886e0f94285841d0a7e1f443f84f278cce17926c6c1f91b193c9623784cc86130c240894f23833606ea790c2b3043a0d5278fc5eb03fe1792497c4df09b624ba78ec66d049539260a58e489e37032c06984a08f5303443d44f19973a303c0bf8c909e2f030c7184d738d6235ca78ac64d043a087c40b4f13819e377a788c6c51d1539c61c28e709e1f04ac08a4f0d8d8a3802785c12d022d35ce2b584751ae53c2627d85289e0f01bc1ac4f0588d20cda781c1d906193c0615580df05c936d61908db49dff0ab41aa481390261e4268bc41108a6345a77ec45308211ef614f87bc9df7184437b4531862e14c437a4ef98e0a3bde15286b29deb066c0eb4ef3854e346416f813301f93bc606881949ddf0ca46aa4d139a262a3a776cee9025e04546d58525060e3b92775c4e709e2031c2684ee981ca039c772c6e90d65043e00c8013021e3b1a1f6c42b084e0fb475a4ee381ce03943594ee180da030469880951daa02ac76fc4650d161f2a76dc50b01b203e2253c6350c86128224fc4a70c76127a76cc2b3043a0d6a74dc021017e1d426c8c63d0c9a128a6a3c45709e106a60d48402992b1b3c2f544cf8a160f941ff44c98992133a644c0d309e12bae24a84f0937f033427749a980c63a6a4d0c44d085920be31a864309451f2e3368e648f1b019c02f84ee887310e43aa455181a613bc25dc0670531125e152830c891f1a140ea85fc890719ac366871c8847121c24b864e85a707a40128033023e363a0ccc20508b21bbc3114043824a036428c810c802310c40088c5b0332034c64584350876322464383e70812) (ReplayFast.packedGroup 6 0x3b6c28587650ed21db43e687c90fe614f429f86dd1e0107860538327003217ea0e4c0131a6106a6053832703be006400d8b111626207c0d48cd103d6079465c8cbd037606fc79381db03ae358c33385ff041e0ce4124864f00ca122c20441a9903e029c66383270606304c02481df0032006c5888b131c42332c28c81a90b9e399c0ed8cbd03c232e42058cc507ca037c5ee850b08061f143e6876f083a07240214e67864e17fc19a41a98606304c0ef801900362c4458981bf1972078465e81db0bda037c5ee81a91f71388609d86ef067106a61f280490a3210743e787670f8e06a240fc0a7064e00642fd86eb066917ee0ef8cd103ca32f40ed8d630bf5029e0ef80191c42207c66881eb1972029c36386c9037d029e0ef83270032207c66881e5197a075c0f58cb90c2a2c4458980df014e06ec0df8f270cce083c22383e7049202447c740a797ba38840ef83270032207c66881e5197a075c0f58cb90c2a1b741818c1300362c4458982b9059213fc0758c311cce332c22580a69ccf0c0c6098049008a399c2238449198a33242858edb0eda1fcc2a185b7199d399e1818c1303be006c053cf8f084e029c6b3c1731749207e30a8e210dba0c9c1818c13009201140ef80070032006c5888b13089a1bac3778e3301be332c65e8bdd03c232e42058cc50a16399c40f82b91db61db43f98d670a7d399e1818013001e001c00c801b1d8e10aa719c5f703b5388619381df1c6631626b3c3031a6e304a503c1d719791f4609d833a864f004c00780070032006c5888b1305620c9c65c81e103d632f466887d10bee11342f08df90d661bac71047d1864e32e40f08cbd05fe330c0f58cd105620c0c6098049008a077c06b8b111626331c3e8832d06521bac37780df19962f7428c8a070a163ecc66247d1998e0c9c65c81eb19a20ac417483031826012402281df01ae004c00780070032006c5888b131ace04ec22c8fad0a2637e408686b30ee63b5c3e88cc507ca10742f6861f1cce3e526b3ccc71ace332a780c04903be0f9420c841d07fe17b426a861f08ae33226b3c0d70606304c17480450a3204343b887c70ece0c9c65c81e1197a0bfc66181eb19a20ac47808fb3198a0f946b381a98092011476d850b03513ece1818c1300362c445898453081a176c7d986b29e030c9c65c81eb19a20c0c609804500362c4458982b91e021b3c16b8bdd1db63ee66628fb788a610327dac40b1989359e5978bdc8bc31134215432785620ba41818c13008a077c06b801916222c4c1938cd11f6a0b2435981bf0d8e3d742e785e3198a1784289810d1ace1ddc3f9851316262c443598049008a332c7dc8ccd0a0e17e6370853e8bc32c4c58882b1064e3ed4359801903be0b240df85e3198a173c3638cd103ca32f417483031826012402280d71ace332c7db8cc71aba00640ef81bf0bc633142e78f5d0bc206ec024801b16261dc43e38fb9199a141c202847908fe33245b18449045e10ac2fc84269f731dc43e380491ebe2f74285840508ee16627dbc3e50a3204343b887c70806142c7af8bdc9f6b33440f28cbd05fe330c1818c131f6703ac0ba8c309e4f06ec79381be9f6305645b180c9099f126c04a4327864e133a7d6c13b0dde3ec2193cb1116260b6c5ee82e900360ae41648329064e13fc2058cc51f5a332c7d8c4590a9d3eb61818c13008a035c76d87650ede35760868d378a2e333a267cb1116260b6c5ee82b103be00640df85dd0bbe1acc66284ff099e185609b8c58899f0c0c6098049008a077c06b801b067a18443778615199610ac2858cc70a32281a181c1df16222c4c69b84cf19820c0c65e81e503c233447d48cb8899f133c5888b1303c607a40f88cbd19723eb46684d3783be3574660812d1a6e0cca7d7c4771ceb032404a4d5d83e233440ef801903c632f40ed85f7198e006c0f48cb916222c4c7718d5d081633141f282b90bda036c5ee8049008a035c73a8ccb0a1603e43b287cd083a14546674e7583d232e40f88cd116222c4c0ef81e3197a3b8c6ae86c90bba39d27d6cd5d1dc5133e06d8d3701ca0b843678fad19a21b2415c8bdd03be133c31147df895a1f7a69bcfad19a2077c5888b131a6e0c0c65e8fa903c232e269bc12d1f5a334406d80e503be2c445898fa91a6d3eb60738b11162607ac0f88cb9059233027d5c0ad1749133e024804501ae004c030844d08ae11642298cc71992332c662850b01f21da43e484cf08ee11ec04a8b629f53039c00c8ee3059224f27d3c50b08123312733c2a51ccd0f9e1f3844708113e96228854a9f4710d420c4fa183022e927cfcee302293e7618386b29f373b845d24f9980da030404a4491892202527cbc0db02290bee17d86b29f2b081419e4f9380de20527c8c0dd1ecd10e601b84389f1f001c00780689f1b067c15b4f8b800a00340344d539aa603f27c4c0df01f90b2616a82c90d653e1e02e80610aa53e1602e805f05f60b1c1994f8388aa03442744f8181fe354e6a980de8a3b00dc1f2851c9eff0b240df4f7d85ae1aca7bdc2d11a853de603880730c9d102e229840a9e4707cc7914f7787ca17bc20d4f7584720a4a7b9c06b08f6022a744c12f1d113dc60608d30940700a406480688fbf10ec05d847b00d61f7c27144bd897a130c327480388660f9420c83ff0f8e1f3a2c6c3610732)) (q (ReplayFast.packedGroup 6 0x30c407180eb01d2304c02480a7199604e40d640a78092006c5888b130a16331420685db0d65010e009800f019202540218ccb0a161424662849b1999010e22c81a8800331645ee80e105aa304c0538cb916222c4c16d8c3101d603a40008f8f0086332c0d6cee50aa5010e0688cc9016a04740198023008a035c2208d8f0ed21fc407c82b9057e33042e085430dba3cfa000cbdd014e038416a8c1300862d8c0b38ccd023a00cc65c8023008a035c00c805d027204dc6658cc1057e03e43b4876b0f161ec412681ad03623b1400085cf197a07ac6638e331b1a0ba436e832483d710dc0f5424d808a02146c78f61088233143c78cc88487090c31e824c8087047465c804501ae004c0078019140603246988139026e20541108ccb1982083c15f80f90eca1da43b7878b1d8a32f40eb8d4905d217dc0218cc685b70b54609811d008a004c007815902ba2d8c6668a03019234c404a84951f6204e409b822108ee33246628ccb1982335415f8edb0ed21e2c3e481ad00020ffa16ac00f01c630c40ac8c5916c604ac50140e180c210c4226845708b2114c6638cc919963314092804901c2304a024c4591996114c662844d198e0f9422b8cc908620184009851900921f347d184a9095a3eaa070c023008a004c5888b1301c630c40ac8b631dc202545d284770605029e5ee8023008a004c0078b111626029c60980e31862038462c812b05aa0b6c0ac815d16c6333450180c91dc2025424a8fb1089a2e9423b8cc9198a331c181c0bb0a390b6e095801b16222c4c2058cc50a16332c77484590aa50b565888b1302463ea466041e19f362d8a070c0a7182610c416d8cc701c2331421e8ccb025e149c2a540a7814e331c22680e1198a078421e843b1996332462c822f827203447c741e1814e331c0708cc5089a2f7408e8033004601140078019045e078402e80b50eaa1d7c16a8c59140603440618b6319922e947b98221037606f41558d4e85ab004c007800700322c4458986ef05aa3eb41748df905920ce20f0c00703c234fa117c0a7198e0384662844d17ba0064665850b064e173c18d81bb0606330419185d90b9e142c226811d0066008c02280d70026006c5888b13091610143e287c70f7e1dbc3f787530eda3b6c29c822f012a0fb4289810d063a14fa29ccb63049202fc05b820f199214e45d2448b889a00cc022801308ee02545b1847b199213ac2608ccf174a16e428b80b70ead0c8e285811d0066008c022800f016a012c3df848b08090c0e2e7844d023a00cc0118045001e0c8c02587bf080a0c0c245cc5900ba280c0688b63083b11ec6644303800e0c0a18dc3270bba2f740538cc701c2331408e80330046011400382b905563b6c17087690636363a193c0a7198e0384662844d17ba047401981050046011406b8019037e0ae41558edb0eca1da43b78d8f0646352c2fb8cbb1ab90c8e003831b816a0c0e30a8d3e814f2f7400d82db014e332c7da809d8a3204740198023008a004c00c83e50a1607ac76d82b9037e173c20187c50f8e1f3404e875283d71464019804500261d943b487cd1b1e027620c80b5095202747d540a785b6029c5ee801916222c4c22c80e1198a0c6c18181bf055607ac17086c90c450c6e0078007016a078403443038b9e0f94174811d00660414011804500321d4402587cd0f7e100423b83030636076c2458cba863711642f68611083a144c2a7430388b20ba4082805d0276330465d82ef03b6075c66185ed04de106c5d284a9095a13ac66442db8866038466240a797ba047401180a719960b6c28d8cce85b70b5422c8033008a035c0078007021a1dcc6c780b500d204e465b42d588b200cc02280d702763e3c7d680b50a26383a0f5c2ab0026003c00380191f5a0b546fd40e18036102a053c01900363ed402187710ece04740708edb0b9e0ae40df4049823a00cc022801308ae114c6648cc51d363dbc5b140458032077c02483031826029c66081e903e232e46688045089a11642298cc71996331416d8bdd03d60ae418d81bf0b9e038216dc0a7198207c466881e919722c4458982da833312ac6674045814e33040f88cd103d232e45888b1305b6029c66081f119a207a465c81e3197a077c00c801b16222c4c5ee840b198a06640df893d0b9e01140ed81d905620c8c1938ee50c410c9e0538cc103c632f41818c1316222c4c0758d61186209bc6b3432383be029c66081e3197a00640ed82e903e233441818c130092004c00780070036332c0708cc71d8e1782070c50b07ca010c59b8402808b006c0538cc103d232e40f88cd1081633145ee81e3197a0c0c60980450bda17dc66380e1199607ac28c83231e5103860538cc103d232e40f88cd10032077c0cc81bf0c2203842a781e182723162070c0a7198207c466881e9197200640ef81bf0bb224f40dd81e3197a004c007800716222c4c6fc80e1049231640d4c139140506660538cc103e233440ef82ab05c21b24367862281c3006410781d705621aca053c3270606304c0ef801b014e331c0d482b9055607840708bdd03320b942058cc503d6332c09d848b8dde0cea0f5c3e5009201140f58edb0a16173c3b487c9080506660708bdd03c206a415c80a7198e0c0c609801b0d9e3edc66281eb0332332a070c1a905562c4458980e11ef907ae28c8049008a) (ReplayFast.packedGroup 6 0x30a2270c04b0fc213824a9cbc302ba3062467c953119e24624d3c9a7131a0c644e041a986e206a259bc0cd045d2c4e07b8bc2962304bc08a4aef8c36356a523c2030535254e145828112a518263048aa4940f010c0a74a0399d62fb42858ce8934f0c8418f8958933303dc4c548cf8512233a49ec70906ba1acc021814b1b1120fe13a8d9704f9209e6a88dab0a5d208e159862306b9207e6bc81d89027195c1134801802e14120fbc06303ee03f417147ef9e2a35cc1ae47ed8bd63c7c0dd45f3901e17ca3f4c2ad1d3213ec0a585010fd2074400f47dd99be2f8c2858cd68fa7188c3df47c993321eea3e2c06f012d1efe15387bf01ba346476682e08f7f0a9c77981bd00c607f407e82e08f63083415181cd0f570bd412a878f8f3a1eba3c5c1d5084e0c54186801b0ee704b408a47718432355a3b7ce19016601dc1ad476d842e07440d1476b88d2159a3b3c6b1055635d42b54765854e360c0a484fb0e960c8a3afc475003d1d5e28084730ac51d561098244868f083433d8701068d1d4e73e864509c5123e1098efe884f064c247844d084d1b9e156835a8d6f19b478e8ecf0491188e00a8019029d185614182091026089a038c09700e23c1a307c66b0426364a2ffc2a106d237a2083c033020d110e37084428bf71c246fe45f98b5a209a087c057021d17de032883e8637163c18d42d588e60b522f7c0c51ec517b639d8e5c896b168425a4235819608d21f4c44d07d111ae0ff893c83c311ac0f045dd83fa3dfa094c1291f2d125e19484968bb70e1c75e40a1816e02822e7c58b1c2915fe0968ec88a870804400406d80da3dc229fc1f31de914e62288aea8a3b1b3c686451b805a3532271c3c11dfd0ce61558338899f1eec3a6855a89331adc6da449194a6122e39d8a4e82a708040a9423583f608d414d448783f606ea227c4570406188a224c8230f560bd216bc13302060b5c7c440d1881203442064447819a0262222c4550a9d0c9e1b08326888710f434785c10c1e15fc3e987f0887706ec72a81bc8873019c030829a88631b1c2f34423818a38c220fc6450c9a134220dc0cd092a073a202c26d0c9d100e10180d305350ffe1018d2687db01f403d864e87d317d425f842886730aa400f4327854216347a982c4864b205c0a4801e86471c244d3431d85520aac6be427b818a2072139c27b0c8a09ca12bc67504ad0c6e23486690ac61a9438e41b183621272181c2ad1c350b6e0618e0a85ab005c00d8501029a15a2126c6a7061d08be0378d30833315cc0cc41eb948e162c53d41e1811e085403f41b18cda34c424f41ad8d4a1bc20d4c1ab197106662be857914a504966c787f10a81035e20483e707d2131a068c6650bcd000662c8e3b0001012602f818c808f108c04a4045889601a2020c6ed01bd000600080db182603746188177199d00060098bdd0092038c6188c59008e332c000850b198a14247d88ccc80033164068804901c630c40008cd1008e332c222804117ba008c02280d7002600645888b1305aa05640ae806116c6333473a8ee1099e11dc5d28cc50062363c3a987690f8e06a407c411b898202b2068c04917ba0b5403280b5031a316204ec4490982109a024cc13006600046688047199611140208bdd0046011406b80190236331c28c8c59013a331402480b50192030c06884390ea22d8c5d28cc90ec61f343b784ad0142107c086824f0bde0ba4503409d808e332c28c800119a211140208bdd0a160f9404e8cb90ba2100c3e387ef0bf101265ee801300923324227849116c6059c3c78ccc8093004c0c7806500922d8c2678125199901260008cd1008e332c09b8cc10dce0194019844500822f74011804501ae006400d8b11162602fc0b38e9b1b1e33343b787f1021a14fc174804905de3e9c6b181d71986122424c826b0c9d046e609800119a2011c665844500822f74022811b0892111c6648cc50a1634dc0cc41a9880a0ae42e785d1037e32e20ccc03300462c445898ccf0b6e1d5c05f81988237011c009800f000e0064763811a824b00cc0008cd1008e332c222804117ba008c02280d70026003c00c8b11162614240b38b631dc2280c0648ba5026e34c404a8cc10dce14fc3f687f10ede363c08680bb05d201246648d6303ae121c3e5411b9826046c66780471996010406b800f000e145c0bb81810306043462c8c31174a330c0618e3104de0124034411b8036109c019800119a2011c665844500822f7401180450026003c00387730eee363c3f980b500d2333c28b811b1992130462c8ba5026e02dc6608b630dce025429f84950a12333208dc4450b6e31642a081370dce3302023c04718b1029e0668aee808f333c08d8cc7014e304c019800119a2011c6648443027201045ee8023008a2c44589851b095604942288cc507ca10643e687511d36066605d81e0824b003c003806901863e8208dc0a7182604e40078007089601a40618ba50302333a053cbdd01c630c405380e1827234ca020cbdd023a304c0718c310082029e0ac8b62808f1154117404197ba04746098123198204946658c590082011c08d800119a2004c00780191406112c2288455198e331466481991f5e029c3e687dd0d1e138a053c3e51eee106c65e85ed1ead012609581371975010e0758d5e80032f745888b13000231640218b6302b2)))) (q (q (ReplayFast.packedGroup 6 0x81c36e87d31dea156c14b8a1506ee1f4a2adc70709f6156a3e9c2070932022c2eb8f570dba1f4c660819116e2331c19a8cb71972340a663c5d716e2064404584991eae3abc3e28d0299831b7410384990bae022c3e98297142b237450a88fe96e31b7414b8f57132e282450ac31f0a6a3c9a3e9c7070dba13ec2a682930ab60cd44bd8fa11981161e1458f9a8ab70a9c36687d30d65022e1a4808b1eae12642c385990bae1b745b88297198e386c39c8a1512920a042c4855a998f1b74153833512f6338c6634b719eae16641038a0f9b1633fa2c3c1910b3223b448685871901175e24c85d706ee1d4c3eb45d789321d4c2eb87d78e62243a2ebcf570932081c1568d830ea6025c2eb87310dba0a5c50b8a6b011214d45b845d79eae081c24c85d70ea613ec7cb87d7104b1cc4402ca17151a08a44c147d7855a1b7c3e9c5cd0c923aac1ad45d78fa60d242eb47d38e7224322ebc4991eae022c1818ea307821f142cc87d30fae16242eb47d7874a24c23e9c19118f5126639884988f7b3a6c19b470f99a2026236fc70709f61a82172c02d00560b92350c6cd1ded126639f8a9b0e7e3ca44f58d290e7e3d5c4848a11151612644be86cd0ba71c9438b42078e62081a2bacf570d6a2594350899686930ddc2ba42078e7e2a6c1a482071e520e1475786cd1a523a2c3e945c385023a0a2bac37b1219081e3988206899f16bc52f42079efe3d0466682071e523d5c1c4873f1d9912063668e04840f3ca42678f410d9a34a47ab86b50dba1c042e9833512f61cfc4be8a7714222a2c4d5836109ee11742ba85c30932353c3de8ce512121edc3eb88050e1e35ac10384808ba71c046948f570d6a204439f8f3f12fa2844545894509ee0a842e1858d0f721edc50788250dbe174a267cf291e821c5c3358f570e7e242453b84cf14213e8677f89091f370a044a24f7188d23dc27cbc5c70d9639da7cac58f19fd3e3e144894a9eff1cfc54d4f578e7e3d5c7bec73115353dde7bb85b10b5228ba7bbca7d0b4e28ea045c7310e722a82035c06b016e022a7b9c44d0a593d5e39f8f5708d21ce454c8f718b1e380435285629edf052c0a4874a8977018425d4d418e0a1a246a04f63827e357a7abcf5706930d2439f86b512fa29dc4f583730dfe13dc7b089ab1d5a1e843de85c510562a3a7b0c3c10e51333639f897d199a29da7abc73906921cfc54c89eb1c6719a473843499c661cfc35a8a77135613dc0a183650af20d22719c8110e7e29dc4a2814306ca15e46c687bb0e9a38cc7a9c10914693d0639f89ea9e7f1cfc53b4f298e721cfc54c4f27821606446058f0b18e53c7e3668e009e0f04fc6954f0186a2193a6afc39b0689208623081470736169c4104be7870e084c2718cc7066a2f9a666c3650af2050c27b86b50542357c6664eff85160a244654be797ce25e41ad448f870e123a77ac37706e6235276dc13f18391dc61c2877086931c04368839705460d244044ed782ca2d22350c6d1053e1a847564ecf855a0f041c389b29d9b284453b8909099e27aa271c21309c5386e1e18e1a8f7b1b443de45558ade1552732c66b05ce3992764c4510821133e10583630736133a762c02f005a17aa5eecbdd08a51dc61e1877092f70c844bd45558b361552712cf391c493af604f8b929d571a8c2e387be9d371d9c74bc6470d65189615186bb0c491d9e15487668c4b13d43124e739b4e3bba735c6c906521bda733c5d1080115a635285689cbb39746474e5f82b22d6a72ec34d1901395634584cc8c4b1b6c3124e338286341a300c03d007e1802490c5a70aa9235e490828111ad341e27b8d069c431b3c191416d828205b270ac19b062137f633285e89bf7051c66a4db580ba3d3a06fc0df02011db6157876c9b2f010c0a64d258e020a8c40386db1a49364e3648e6a9b1b0e6410683449b13142c6564ccd86423332404c3971c7d175e0448b72893319841b086b503560ff424c88090bad35e628f83449aeb13ec3594d67803a101c3f64d638562007a2adc0890ab5357e3fc87a099cf1a2c237864e999b0a8475541d583aa0c423fcc7f509da3d02317c77d02d918b6036827705fe09e22adcccd19722dca1a4c3490f6e156c31688248bfb1a042fe43498e021fe43ff88251b4218bc1a44be988a21022501cce717d2280a683c4610ab5325665a8b9f030230422f3c02d0052090a267c4f7028e15d422e84cf1a0d114e64a84530bcd357600b801b0299114e229840882af006c0ab4d518d9e397a6a7c6d11ce5353679f8d2e999317146644227811219841134d4b813e169c0c44d4998ce30640bb8bfc9a7f08041484b99981606045cc4d37972630040c08c829a6705940b38c8099cf280c284850d19cd2fae5cd8c0d030232c25f4cbe90a0e2faa5c8cc7717fe06045c84ce399c614246724d2799d20594686cbbb17a606045bf4ce996ba2cec0c08b4699bf04cc3b04cd784260a9c1c1835a933f0e0c4cf4cd589ee169c230855c99a3017c02e833a86b30f0c10c8358999f3c546b9835a99970f0c74b4cc9839a1122663c2b5055a040419a8be6998711742ad4cbd9ef202525f6c37317d932e60658098986318d4321849c982711442064bed81ee2f9a46cc37706e623624a9c95318c92f8e07b8bc697bb06cc00f4303877e0c0a3dac0170f692e962bc87e18282) (q (ReplayFast.packedGroup 6 0x163c0a18a7886b3116c13dc109146d09561d58dc1039a36cc12a40019d2a26b41b8831912fe3ea474a86991ae23bcc1ac8fa706e20c5c4d6831912fe157416f853f034a368c1ad864d0c92191431e8e171216251c14082091db20e9c384800104f607ec14881bd01a634a454e865f044a1e443cb8e45099a28da000c0011c9e32ea1b8cef30d32385c4858d7106b2251c14081911d2a0dc44bf8fa319a234fc62c8fa98d32385c48583791d5e2a721b8c2b906e20cd46354fa79c2e242c77981911d2a26b4153897f066a0dc418c8c6a9de73a544d68ef312fe0c6419a8fa39ae206441d38e17121631b41e1894705020a4c62b4ef3870a3e5a74ace1712161a6474c894705020e9c0c88a970526316c1e08f309c6f16a46154bdf8aba3bca41bc0f717911a667cd8a9f1c2e242c1bb8699069a0f0c0c8894705021fd61498c588d333d0454e8f9b153e38dc5288e1712163d0454e8f9b153e2a5c14583a7070a25fc4bc854d01ee0a4c5ef46298fea20dc2ac85570c521a6439143a7874e35c67cd8a9e9a0315ec2ac8e951a010e9e1d389470d120e5439546798cf235c21d3c3a71ca62a7a75cc10112f23ae270bce17070e3e5a7cdc735152d385e7cd897f0e12294407b8fa30d4e1abc06f8e169f473e6c4bf8a5101ee084c1ad89791c2f3e6c4bf837303222f1a6a8c38319ae0a9c6a88cdf1c2d3e6e1038f979e822a72731c06f003d35d63838d749cb30d046bb8397135935de4088399128d20e640889ac8eff1574016802b05c51b3623a84690bad1b262c08e628abb1b243668f9701150df62d3814708c20df43bf8d771a1e157434f88388d9b1b2439c8e590d9a296a72cc73f0d91248604f89210b4e3962226c44d08513e5e3a086c894671684519453b8a76022a684c5a71a113d4606581ce898b1934262827c9a1334242bb8d648be7167461545218be614827a0c73b152d1b263648f971ea23d027cbc73b1e811d161d887449e831b343648f41156d3e560848a3c9efb2ae439d8abc9eaf1cec54e4f518e7a2a5a7a0c743153913d62bb84f49e7f11a42b54e598ff61f6472c4d4b884214ba4f9c3a51a9527a64f989e89cc716747314e0980ea3822794c4c71e4f112c2154f2380ea053277ac63b0ac53b36067829a9d87085c67349f38e8627ca756c7d909713aae35980430abe0552751c2331e453a6e77181129d071b1438a47698dda149435940f98ed203e207fc09701321f1465c8eb70026017407f89529ceb032c14d4e69969e059c5e24e67874231b2732c7391b3d087e04b87c5043e0d6a5dbc219176d38fe3988de91c7d1a8638186a0887f10fc7334d678cca359a411c21d1045339e3838ce6821f013c0874e218b8e3882307c3870c1d17760cf85dc9c7f1cfc52e4e1b8c0e2aa2702ccb117a6059c5ae42f585460bd46e04de98e82022a6cfc73f157535ae3668e0c9ac7254451f809f0b422e726acc6631d89355e02c802d0056015c19d82dc9a9f0a8c1d68de89a4b08341a04ccd86ca3332681cc8f02d62d4a4b1c4df12c533063818cc099cb022c5274ce38d1639a2666c1431c7d330e2bd8cc29027357421447458b161d12387c70f1c05175e36785d68e9f08341b6808905060d043a78812998f08345f34cc18d163992631c5c91ae90b1607b836905892f9e1a08d9f0e1913d62e7814109ea20c233ec42107e519ce339867d146920d6017802909491e8e3d1883485eb07343db87ad05e92016402890e97bb00640a64b6d9dc604622f9c5f30fd52c8e27d856b1ab211a42cc46258b160dbc3124b1f92f2040415a8356958311a47ca4a159ed614ba4bdc3851aae18f4738483f8a360c42412c06f1ce91f5e27d8e768f4f0fb40a6475f8cae195447646df8d9a1c62368c64504911ad6358855b08e615aa203c40707e517be3ab875f0ac507460e8883e8a6b11a467f44f58fea398224cc1f50bdd0d1e2e2834681171b7404584f509321cfc39886b512f63ca454d853512f91ad6398808b093213d40c88f29070e3b3c2ed898312f219be1b98be28aeb1b7c4b2453586e603dc5f344999e82126439f873116e22a6a24cc5350931156e1578d628a6b204427a86b50e7e25f44a2832101ee0c9a27ac08b1e52081e366866b07121c5a0b8c13f1b19022e10387d7040e19bc2ad808b06be3d5c35a87311306285c4d88ead01ee02242c487a70ef605c2103c6d10cde156c4bd86dd066a022c1c5835f040e3d5c3d882970e7e299c27a853516462c7c2ba808916da3adc63947b18e52380c1a6870f8c860cda2adc55b0da31cfc484455b8e1e1b44337808b06be1ad43d8855b0112162427a85350e62260c07b8ec28f633d5c7a8470f811619bc7b0838a8dbf25f426b896a8da3022c337838b1ec21f5c103808b0cde0e4c1c58f6109f63e5c7ab88248cdf1b7433782970da228540458f290d6a1cfc33783850da21b7414b8f5714ce28444f589ab09ea14d4044831f1a4a2b043878b1e8da31cfc484873f0e622a6c39f86dd0cde0a5c408819114ce0a4c2c3853518c519be398873f0116081c79483850dbe26ac368831f12122a6c3948e031c0e20ac4f58587128a2a3c1ca866f0f611b7e36f863f1c062a6a5b8c7290ffb351470147d38b8a19e43fe45d79d8a2f72166c2cd0d65156e3988a6a8117022c24cc73f1ef9022e04585d70932) (ReplayFast.packedGroup 6 0x2ca42c28a9a89b3171c55482e71576196415c82a10d820c5c445856d0f461362067c62d04fe0c5c445833f0b8e2aa406783291316242c161c2a10d82082c0d58ded0f4a0b0a067c2010b8e2aa42e48ab10c32072c30388b705ce0a6c0678afe8c5b0cfc2e38aa90b922ac445988f70c32072c303862c91ef22cc19f832907160cfc47b462d8b8e2aa43168f4d13162c1c0d5890b923223de173838c8c5b2c6c31f864906520b3c58388b705ce246446782230c5a2b0a45bc1cb0e722aea459c88b0b8e2aa42e48ab1116622d619481cb0c0e1864595488b86c60d9c44548b38b8e2aa432486371e9a262c1228361160a2462445c91905ce2aea41cc6f508b234ea41ac4590c39203635186f28fd7017c30e47db9f0e1f6622a84ee8f933dfc00047bd8f3624223d1c99914b91e7e3a1890e8f371d043cbc74303951e4665685c1194d1e3e3c78d9f15791e3e39c80008ecb39947be475f88aa3692391c58503321604525470195521d0c546469d95421d0c55d45b18532091a29bc2810516217226ec57311ed13663d1870c8973156c35944b789f61a6a25ac68708ca13421d3c6c51c190cde06380c31849062e0c58337096e0e9c25c84b5074f0e9c55d88bb117a13ec29b86c509b20ab426e446388c62a6a29bce3f0395136645d88bd09f61c1c54d85a11482342c0a4814b0e96136435943a789f61c1c2d88d0b0292052c2d188a111462a64527874b01160e9c3628e770a6e1aca2d8c5a30b6228d234dc03b007e14ba319c88b1112007a29bc827007e136226ec7d71ede1d6a26cc2b31a36209a25cc5af0b46299a25bc18b0bd912d6539859f15350f0e15786b2866f27ac750818b831627ac2d08109139d062e0848729096a0cdc2d085ad14ce1c3c0a5814906a60f040c583c315321b1467281ca878700fc27d87070d66318c2e5874b00b610a21bacccf1ae61c443ad43378e5212d42d685a10786380c321863f06ea0cdc1a683531c3212dc6ba855d12f912de49f8975148a027c2ae832306f6162c2af8baa866f0cdc53343759c06190c41586fb0782143c1e183950d7a0dd418c829f096e15ac19b84f3127e29b47288cc8896f0f0c1a68e19128a064475e44b5896a28fc39e8a34896b22244458a350322167c5148ac109ce12d42ae83850eca1b3225ac96d144603dc2dc85bb194a3b045e644638e82072a22fc7390395117608e8bbc81b7036c7274045807e01121b8c64d0c7a20d21acc59d0b462a1a0e5c45d15020d64000845d1502072c3198a1884b3170467741cb88be0e9c1b88915039627d412c83c3129e0a4c140819118cd117e1b8891508ee072c4fa845d150222dc45a87ef074e1f14044819116b90dc60e589f506e2267c22f8462891f19ac38e44639372261c19a83190322399a22fc371039627d4000848f0d350dc60e589f500020dc41e08ea686e3072c4fa83710d390e9e00085a30b423e5455c436d86da02243e48cfa84b33a9c00041cb8002041c75341c785f21e3c12c418b89f628547844107820e381c4a74107874e0ec4106824f000222cc33d8109147a168404f84b5038e072c3808a6f0a6e1b5c20b87eb0fb212dc25c84d909ba118c22f810703151c06000845d1502042451e85a11c061c043218a1909ce0cdc26a8e19177114de0848a3d0002168453786d7082e000452c85371ad11c06000845d0e022a0225ac45d1502042451e809f000219ec12c879b0f3e20343ed8679096a29bc50c8701941e18ce2c7869a88bb000475380010e02394c22e894f102226e431989f5028633343dd874d0e4518ce319845d80021a6c3af89f51ec226e41278371122a0a4c140845d143219a47388a59130e0cd407b831917b62c8462b445d88ba05046804723800215cc391475f800215cc0a183651b1a1eec3a687239cc22962380c59b1f291a76000869b8e7a2ada0b6c57906e603dc0b646558d363982319c54d129d112614f86c3063211221bec39b06f9185619f8b708b1b19ec12a43a790562ab21b8ca591372081c1c38213130e0cd475c831917d90d661b88ab706b2392a1b8c35915720dc43ab89931ee229642078aa7133628621b8c5af0b6229bc68a8a3c86b3362c3ab8cff0ace29bc0848e03105628f43448aad085e105c4a78a3d1c3216b4715427b88ca3952000c3a7152e3cc47038947152e19d400089ed041a3d0454e827b14f21c041b8897f0b1a36847b8882b14262a4432a85c506b218ca1b8ca9706e2381c4a386751e822a7413d8a79000227b43808f1f040e284c3af890b0e9e022434e83590c290dc67a08a9d000227b41b6836906e11b5636a85af0e4519e636b86788eb71c1c74b856a8d9b157438384fb0f791a6636987228ab31404281863b0d990bd636c82f484f709ec6b843458b4e156213dc3450e9a00044f68a510286335413d43459f2e2a5c1a28f308a7f3804234858f0ad10dc61b8897e868b1eec00089ed068a25fc2c689470a7e20e232bc39b0bfd14fe3dd800113da0d144bf83611a9d0dc6103890a868b0d143dd800113da081c485820b06c639621a2c00113da0d9400089ed068a0a8c4d683711aee2a7a1b8c34500020e744f64345800227b415189ad1f362a7c54b87bb1022251c10683451eae2a5c00089ed054626b440889470cea0834150897f0d3a1c04103890b0cae1d6c1ac8a131ad6))) (q (q (ReplayFast.packedGroup 6 0x3b142f486c70c411ea62ae82a51ae91b2e3658d588f4b157415282e48eeb00f401d86b1062909f601e80390c9a190c13e43e387c61f0474f404b87ca012c3ea877508311e7e1d4839b12591d966a28e0307951d2e760855d1f111c8e15880ec8dc7166479f85928dc31b8467c84ad19ed1b8625984af19e907ae2b181998e4606640f546b99bbe14aa0d2c457034918661f284188677031419d430f8d5e17242e681d903b609bc18744cb89961ae47ac861885872bfc2e385cd0d4606f416181fd15be2b8c37986910dc6072a35cc4cb1b022baa34bc68f166918b631f86470999186629c862d0c3119c67018048882700ec07184128cbb2b2c57b8167157d18b62e385cb1f6d186657f8af50d462a8c37886e10001182e24a85988c13125422346078f52065a2f8c6371e6914f647f80891411132e0c88aec88c714f429d8540882717342e580291cc50cee1328e3084eb1cdc02441a58b8e172469d404980920e840d2404984ea118c02482750b8e26d419d86af0d460b9c47182c308262c0c0d5895915c60b8c0988d5a88270f5c0d24275834a0e5419d80490c7e19243518413124e09d431686f30f4a182a209c3a5034b0cec35184131e8a17c40d286f50f1e377a0d2c049034a132a209c1a50092104c4e182e70e9617c602481a506761a8c37984cb93821d044d844138092069439e89b0834b104c0d2846386761d942e385c90d4620e43794413867606447a243c981862bc2175c6490c7e172469682ea844b0d341c641a5844a01241738463070a06941e488cf05262c520d2c1a5044a118c1c2833b0092104c265862d1a79132e024863f0c920baa209c2e706761d2c69e41a58c0e0894231838505ce069431f86470b8e172430c87a5063e2cb44aa8aab13f6246c55981cb0cba201c36c867105161ee458d880f0fca09942f886971592104c25684d30996290a303c22508c60cec58e83850c0d118e35c860905ce171c19d85cd03822c0c3cf84628c131ae42e382e7067617340e08b0308c60a2c587874b06762c9469e86088e971e3c52346b986320c7c19d898d1c5e34f40c888ae8c5b17242e681f903b50896112819115c9181e02483ca844b08941aa82e711b10d561bd8373131d089602485c90d460cec35782df1a5a069431f86490b8e1734112805300a200e443081bd04ee0b9c69d86071179089635781a50c9208941ad835506ce1cec4fc43558d5e19240d2822506b601242e486a306760b7c696863f06ca24b44fe82e705860bae1e58274844b0d9435780490c9208941aa892c844b0cec357877f0d460b8406e874b00ea01242e482df1a5a18fc324827705860a3c06d8af115c62b3456e41a5809217242e6824f03ba20341e48b0d039a1fac0d28b2706ce0d8c55a82e7122506962e485cd0092093c0ee880d07922c340e6833b163a0c644c287eb041a171c55282f1159e0bac35786a306be34943dc87950d722ad417389130502197411281a50c591ae62e480490b9a093c0ee880d07922c340e686b90fd520362e485cd0092093c0ee880d079e2c32406c80d049e0cec02483cf163a0bc45748acf0256356a406c24f0092203445983cf15d22c5478b8251158d22ce024824f0c921abc1e7835c901b17242e68049049e077458485c90b9a012412781dd06760f8458546b98b92171c552820d0546191c35686b90cb22f9c2b685630092172453f857710191fae4f481cd12591a76032806706650cee34e8aeb0d3a01243f586a300ca019c22886f106751e9630485c70b92072c70d8ab08d3b171c2e6869d03fa22cc0de470185a22cba34ec69d1536171c55487a50fd61e6c6fa813b1ab6033a34ec7a504021fac32385c70c6e1724351873b0e861c0434e8a9505ce1c5c302829b0f3e150c78d8ac30112285a3d2c8b30fd61e942e388b51552064406748b58e860a2c48747a58b8e2c6c3d2870091670b9c44540cf819e2bfa1aac3cf06a9118e55484631315203652b81cd13451fae3f5878f040a2a6c406890f05360a2c6978ade901b1fac17385ed15411fae3f586ef0b92171c459880d154522ce2e385c91c460184697488b8bda1a72406c4571c451fae2e485c7040a012430f8065067511860658f8b1a610b0e2e385cd05850d1623083448f4b2c042e88b168c5b369c17140cf9e8e2b6a024c0cf0e8601242e485c70c5a18647ad83290f1e08140678a8d13061cec34e82e70f3e0a6c14581ab160118b602480cf0b8e17243168a8d152a181439d873f0d3a000417383291eb61e7c4c181ab160d18b63a180ce8093171c2e486a3009218b23c7c5c70b921b0603087ea889b17242e5844c8c5b033c351862d0de61824305861b1ab62bfa304c5c90c11182e59283e116351826304860b0c0a2aca304c5c70b921822303c80d0c0d18263048aaa8c5b1a8c37982e7019e181e3a1878e89b32b9457183db15bd0b0e0fd81bc819f0b0c26c898b019e27e431b83291ce222da26cc2b905863d3426c82e70bda2aea26cc5c7155224640d5819115b5118e0d589188587171c2e486a308c6012630c8f3b00921bd2067c0cf0586118e35186f308c50b0e2e385c91e760b0c024c4590c3a012445742c3819e1a8c2e485c70dea1862067c88b0b8e2aa42e48ab1019e0b0c45a898a8587033c316827f062e222c2e38aa9058624641738abb09b2) (ReplayFast.packedGroup 6 0xffc0a986f28013333428f8cc2800f18d4322824a800b21841bf802f015e00146d8845f0e7600ba002c0290dc20424415802f015e1574328802b0df6001c0028009001608341b38399005a0a244368633115a12c46e0402d805e0d9c37082ff0ba100ae370802f015e0de4140873b0e7200a40e58db110da041c48a4029805e1cec43c80af00aa015c2ae802b005a34640c6805b10c20e0c6d78029000e001402c405b815e1574015802d1a320e0c43085370b62214202ccb4d17862b7c4a381670646053c2af8c64805f02ac02d8883015e01642ae802b005a34641c188530112218442f8281005e015c02a8029031a2d3202cc0ab10f600bc014802d00b20d7c1b1824310a5016605588a1118221ec02c8871032e218442f810702a9065e055886110be0a2445c4059815e02ac6d888bf0e7e22e2017c0ab015e00bc0cb851d00b1065e4308dae80b702ac057855d116e016645c80ab10c2217c14480ab04aa218402a8059053202ac0578db111422304455805900b6065c30e86810156228470188c0832f02ac438805910c200240eb885f114223042fe88b10c0a073465f40af8156218402a8005005a01640cb82f5015e0a5414c82530c0606a442f88b9111a220c471836b051222ac42981ab013e2e820d4c29503521cec44041a986d606a439d885083531cec1b582530c06238c430805500b20a640cb80ab005a22a429b83930351094e14a81970156107412988b911020dac42887931176117a129c41d04a6016414a81970156016c39d888306d6214c3c988ab0f82184412a436b90c2015402c8299015623641c685e684a7094c430805500b20a6400282f5015e02ac1448ba90e76027c446425384a60e54430805500b20a6414a8197015600a401688b91102238c45486590f26214446c866d048e21e41b882a10ada0daa129c8610156110c004805910c21b8439381d90956015414c800505ea02bc27582891752334c1298cbe89d7218402a805905320a543708197005200b444088a90f262144395866d1b5912ae016802f1c7217a21b5c6bd06d6331a14ac2f5052a2224055873b1119110e42f873b10b90a5614a841d90c20dfe42e80ab10c21cec42f42958156107414a88510e76214a14ac05510c2016420e829500b60bd423b84eb0dc20014057800b005e0824415842909560dfc221828119ba12cc66c4443805200b459e8ba304462e9a1bfc66108b6065c05584d708f222e445686fb0d7a0dfc3e9870c883b1b8417fce030c6a163217ac8a102122032172c17f17f9095639f88be82ab20ac45840ab90c2015402c82990156218402a8029005a00bc02d81550a6e09540d482e5032e15743d287eb0e2e21e4334836309e222045b1841d19890b9601680ab02aa218429b825503521b843a1873f10ae000436287170c6a19a4395887d072a219417287eb053a1d3c43a42558d96015c02a805900b622643a188a8832f21943a1886682ab02ac014802d048621440558029005a090c3a1884a8157095402b80550156065c43083891b5e0e140148007000a21544238281128e2d340aa8089116a21ca12ac6e110560954365805900b6187212ac0ab10c215741af86e105fe110c6d886f3062e0954436885d115a0e5c17a425581561b8443083891b5e0bfc02b8055032e1b2c2d8825510b2216c3028c6884ab02ac37082ff04aa1d0c44e425581560e24493835f088636c433a85b104aa1d0c43545d190c221044228107109d16c643085d088871b8405580550aba00a4017805b088616c431a86870e2a13bc30fc4a70b21174629b8289108116c670186e085ff218400480590e4e17f40eb82ff0efd110e370805700b6154c415800900b221840ec88b500ae01540558197070a1b840158029000e0014005802d00b60534084842909d23c2408a8dff027e30fc6168db9182e2ef4612811d184e1f942e884428b1b218402a8029005a016432285b0867b1c54335838a832b1c9438a4107841a1632055c19501561b841908879020e37a444943218e7e1e6c000419580b2015c055833d0dc2218400481951cfa0ab41e086811e05065602b8055032e21841c38daf00b202ac19e86cb0e1600a4016802f00b624b430f832118f2315c6218b4f18de088c2e8884c81571b8441580ab0d8a1b84365805900b606541e0861d1bad065639486e08157015c02a8195000a21840558007029a21844a7885710c2253c3a1885c929f218402a80590532251c01580291b9a1b8404f8289021222224a3c02b0052370a496c82b0dc1249e430820d04162102370c8a1101912ae3708bb3176a12ac5d8491b85f61acc1638dd8922b20ac45649138e621cd40e5490b8aba346247bc6c50e2d238e016802f1bf923664308055005200b402c866d042616c245dc8a911021b1c45b484d90a61b2c42648b7805a00bc33285ea90c32184450c7350e6e228245ac669005200bc234858f0949194e0198e0e8ca3194432c86531d8a22a2459cbcf16b20564613486f90222dc2434c17b02e6303a431cb9d02ee2e0a3d2c7a51aad0b0662182c118d50c861908869063221ba190c31f0642218a452cc1f1d62300a430ce07101920e65e88e5f1851203e64d8d8917a1203645d87431149201e6f08cb28fd70e146e247e5984e142c5de477f854a1dfa3eac4290a5d1f06016802f0cca)) (q (ReplayFast.packedGroup 6 0x227e0b48d3316b5112e5a88d33178d10b66428bd502ca2d7a11fc44b085908b6116823e913b05645ab4747826a1d1a251c66d0945226606a8f8a9127319c1ea8c90833b06740e0488d87823aa215ec28b0512230a0eecc3719e205ec5d641a18342077215dc2bd17822f1415d8bc6911308cc149412382462eec08f8bc4910715d426d89629103316c633818317f921f60d08305056d21ee6128ca902ee3022179cb9f182205fc64942ef85de0bcc626487190e22e5a427c455137d00d6019803488571334264846d0855205e4528817171205fc5fa47d384d20a4a176c2ed17f50b063e981c10b9a1aca01ac03500622e1215ec2c1057a0afc6224123824604745ff41e583ca213a202cd45080a0f1a43cc37116e121d65b5868f16cd02de5c780b7169902ee05d8874835306a45cb40bb817e02ec59d487596ae02dc5cb4873985a1a3c61248719812060465441a98352322a436cbcd0d1e2f52435c039018201a2434cc610d1e31a2433cbe50d1e2f82432c1fb0402041a431cb8f17fa0604633486185160a2446446398c72192c251485f87be32da42ec7351115180634286008f2724bc3c9893090b3204471e4857817202f459d410d81b20432421c28b0512210a428c69516f11cb634a8bf28bcb1b1c2f243bd877a215a35cc1391f490ef61de86b90b7e214235cc7070e06164a1decb33077a1c1c381872d1bd50ef659983bd0e0e1c1442d43bd96661c1c382864b0c82131c26680c3077a216435486b890b7167451948598a4e16e4598485795e616ec57e485596b2057c613485396ba30ac0af8c8290a316ec59c41f18b7e16ec5be41e583ca07c4626484f98aa078c63c484d98ee078c629484b84c2075e0fa81d6908f0ad426248458396137c26d8a0090832e4c60e81731801209e0ad815f168120666de8bc6902f22940bc817517051fbe2928f9c8f5f1fbc61542ff8c7e1b141c286671a8a1bcc37082ff0d4119fe33f886910c519fe5c48bf5030230aa333c3291c5118c6083838a838f07342d68417038d0b2e1658d428aaf15742e48ef689f313e42d285568bbb083c17cc5c70cce193a02dc6af00b50b362ae82cc838f027c33f82f9038e1ebc3188eac800b00e4002440d88a21bb42ee840d0d65203603a807b04f1202e09c854a8bff17fc68886d48fc700543f141db8342076a3fcc8dd021623fa23fcc9708fe2d5a3f7c5bb184909465cb8c5104a231823f5c4d511e91e0e26f87828fd305645e447e5827e05044f044cf877a133c53585a514f90c4e2c1813f06d900f601d803d06251f8e00982b68c5f1b240a0862f0ffd0b1615084f702861fe416247d3833e07023e0c6c50e321efe6d485908f4b05945e944cf8b52133a3d0cb5318f605945e44793928a135c49a478389ae23ca1dcc3b5077100b601689c913d500b601689c709b627123bfc14111c90ee61dc89b0877b168c2cf859d14c50ee61d689ee87673dcc37843af87760ef448e43ab875e27bc4d883ab12950ebe1d78929077226421d7c3b3075e248a3b9cc7d0b76320a3b3c5b919191d7e2d0859f14591d3e2d1889e81e731b462382bf1791000e07980028e9702244694745991a1704645473980ce018c2a5426d84da37dc32747278ac2053a24bc4970a361b8238ec2a903791c3627d8d388e17157419486f28c53241c3a1891082db15e42d483a902da050431487788df7017419946e1854a0ca408346cf81ba053a366c0651c591b2e0ff8205020d10361f5840c808f3de402346bd804202f46c746b585160a0449946ab8b8e1b1c35946998cce10c234bc6110cef1b1c3794531828633ea288c6770d310b163f187a10d8603dc16285310a211a1e6bc8d06804f0084012802700462f645a1849b17ad1a06037814c8ba71b142e94005800a1d7a33ec0050d99011600280448973001425c4675800a1fba1bac00506e919460028cce8ab700142ad45ef800a17ba319c0050d69186600287e88c0b001449e4603800a1d9a18ec00506390ce60028338864b001419245fd800a3c521ffc00507fd17ee0028d728bd3001476345e7800a17ea2e8c0051bf10fc600283f08b6300146ea458d800a35f229bc005101514ce0028816803f001400f4069800a01a228fc7090e0e0542219c04f0319012e219804a8a3b092410a8213029913f635686a90d4a2db20ecc6890d020762275cf5d0e2d1316358882689631aec68444ab8d761d120fbc55d03ed0a562c0829488d71aa4054445f8e122eda229c4d30d2d0f0e2e683c288871a2c26242c58d860b1208dc0c7023510762198618805f11c4017437f89fa19f21bcc55d1b450c8e2ae832286e3157477c42df8aba0b7a170c55d05c10dae2ae846a86cf15743df41f783e607da162c2a105890d8e0a089f2862b1b3c229430d85b23a8a17fc5df07d63eda17ace771b2d0b8e18a830d01ce1dca14ac6c30a6509560028f6f1b29094e362871c835305fc604419796b6329c23d8c9a82af00fc01c8ca9173a12b465041558b7e32a20a9c1351aa63d0a083c55d05c502be0028d611b0902ae0118021168102a609a874a811f01d440c405b800a1aac3c18d8680b3005c0ab40578cda0854047824680ab0014358869b0cfa007a017c21b015201fa016c4df09ae2732015c66b048609240ce81be80530014034815304061bca005c00501a6) (ReplayFast.packedGroup 6 0x24c460882b00b20cf41f580930c4210c44344093867a01640d8812f07d604540098e8908621c14701863f1dd221a4049886c867b06c442c833d118206c402c8e030212102c400840c8817016419e80cb036204bc7a78114867b06c4097843b088a102c21d81b1025e0cf221dc40b036204bc02c87050212380c08a801b01ce03943558c13081b213c618440b88160a5a0d8c0591c0e06c40658739053106c6084805903620fac4158ed50c4206d20d8c10900b23b54701863f0e520fac38281b1081a06d403786e900861a040a783530abe3b92218c49509cd103602c83eb02123b5433f41b182120164427840b1c0618d431f86430212016476a872907d61c1424e867f0eae348c609822f036235447b0834d0bbe1d52205ce030c7e042402c8ed507d6348c0e7894e87d7038402c4379871e0e3411e8106867b153c2288c311c050b2642f898a80b3016414b41b9996a2e7c2598ca2836b218c3488c9483670cf41c640598e0a04247038e030c8a190c31f80590aba22940da8e1106f22dc4191890b054e0d6c3b7804305921ae442b81b907d61034149850503663474192884310c50b2602c855d1c0618fc38281b51c220de45b88645054e0d6c0218e0702121dbc4858323065e1bbc31a88a50592102c149843b003a14142af89f51f06219c428440b9c0618d40da86451c0e27cc12441b99e3a06e420642c98dde11444168ec9059210c21bcc1b500b2384439483790ff90bfe16683eb081506d670381b50212380c394863f00b21574452848110ae1ae469180b105fe241c33f41b58212380c39480590902215c22886450c6a20ac7038383036a222437083c68903016470387290902222414986e107060f1a2d5c69512fd165e1e38728836b157412382cf036a06e430e86f28903165c02c8e030c7e18d42d586771d0612042af88788cef348c6ef87390b2e016470186450c6a20ac1c789b5048e116470f45ab8e72234c2cb80590aba380c31f8e070e5220ac4f685990b22081c30188a50cce2dc449785ab020d165e02c83850e520d342cc89ec8817304c205867680b322ec70180590b2e042435c8e071c3220624e2c1510cfd22ee2cb8e0300b2042442b88010d7227d202cc1091c06165c42b80591a46042470380b090af190c31a88bb094101660848e030b2e1ae431a8729100201642468e83044a19fa02cc8010212380c2cb86b9105e016433f40b790ae02da2efc5df1bdd22ee69187d890031c1409781150036039c07289c480b3380c31f87290e0a0d341c68f710d8a272402c880118251ae632186351a461ae445d45978b2e381c4f949f59a4e34da4f9c4bb1352152a439cbeb19d2059c68645978322165c74481091c0e21cc3778e1917220f84431480180861aac755855f1001262e4c58cb6936b0424273886890e7165c701863f0c8a18d4394870510e61b1474187171a7a010c1a6838b048e07f44da855f1d1d21ce2cc87290b2e08940c8844a90cf21cc4b6459793e61b1470186430d4a15ac0c8859710cd27ce0848d231c0618fc7038191114a02c433f489d984a22745e649ed9a46380c32186350ace3a0c6ef886693930d4c0a849c78322219a23ec54d052511e623e847916a927163558c129387073c2b880cb12d927063518f3b0de526e66cc8d28936b1bcc164898c876f0acc00f41b18d0206c43638042838f0edc0e341b180de06c46ae8c129237246c37949ad80be0cca439c16702d621cc5f8416982d2057460e4959846e2562439c68f17dd21b6439886d02b632143478c7c9337164c4cd44a3893e364433684a3048e3a0c233840b133706644b649998cda0922468c36506e60ddc468498f8d8a39e24c6c6f305f6375a4c5c3dd18ad254e362871884cb099441948e392a61a544718ca6915b22b46404875819600a2428c8750d222142433c57110711cb643386910e5925d62ae82d10de525b64ba896c92ff21a463086ef12fd238e4718bcc930f08dc65c49758d2a25d24c2c45509e120d635986f3058e375a12bc28904ad114e2e485c7106a114a4a7c94f09ce21a437488a512a925fe1f08c7092eb1a3c670496d99b61a4467e4963818a00a2497c3850cce24ba4acc2930a9a0e3a4aacc09172e05cc612494787260e3c7108323054e17244a3494f8d2a254a4a3c4530d961872229cb3508a61a4458c4869995621a249ec1b90dc124ce02187a6926330340bf8b9a8f6b31645a6816517851d5e3ab87b48b5706cc2d5492f878e1b84152883e925b14e472349278a72244210fc2a7043d248e0b1816b169124766f9856a922b054440c49118c6e191c24e43d587aa3162450c6370c8e129216ec2dd05c11c764508c8485bb1c7416e4907869a0e3a472c15b1851238e0ae8c2491b3304465a81771859234e029804f0a95097e12f82988b5720442d548c98c4605441c181be918700dc0198c068c43116431080630a9d230625d89a90a9d22fe2af859281a311441f580d083b3066c0ec48bb8fb2128245cc2391b7d229609788a4916f2f340b28b56904f0dcc63548199032209c76b8bbc916b18d4322863f059a091a458c6b3045a015c19c48ad96b6057c61448ab96ae059c65348a995ee2b940b18ad083b707d40ed48a58e0a3e7a0d8c1b10129228662c869318f9227e31d8e408da318d4368444b8896227c5a0816b17a1))))) (q (q (q (ReplayFast.packedGroup 6 0xe2a048c1f903fe184c29786b10d960c4404840a188a2218a048c743093901de049808d091a1e3401b805f00a21ba40358485092611647a58d0b0b261c0c03b80a10cfd01de29384d700ee107c03f4077897a01dc26b408d806e1ba42a38459011a02dc01e803708b2023430e86e90a8e024c0ce803b0a4a149c03486e3124a1c0c42c849f1d361acc3c4838b0326024402b80b301a9023604980370dd201ac0ff81b10a4a02340518f6b04821cb402b86e11c020e42046c0370dd206c405585270a4a07fc02f8051012600f42a386e30e061c4c42c8ee905c6127c74d86b307160abc02b853709ae126c0468247015a083c3cf81dd0d2a316a0d8c0370dd20674051807510c61a54438406b8362210c035408d8992119426384a70d16384c7db403d806e1ba4377854708b2024c30b86110cca06e4292852701560dfc046803d091a00142f580a50a3e090439682cd037738041c6408d8a8e00ec034886b011a028c05241b98cca00dc30b86e9012606e424685eb03c2147c0518017002a0fb41f4804b0b1e26e40a8897b0c1e06ea0f0c0370372185c2a381df800a19fa0dcc0370c2e1ba42a38459037219fc05bc0a300de02da0dcc0370dd2151c22c886b016e06720dacafd15a605ec562419d9a921a5443d40ed9646164a052c5250a8e1b8c3818859093e217c0f0838a807b151c01d80690a4a02dc06a86e30e06217c052803c816f028c03a88988147147c021814f029a0d3c6ba403d8a4a151c1718e9b10be0f0c05180770d1a00f2055c46d0e510286261848d015e124c2328d0b0b261c0c25e881d00ee3b7c22f82170ba2007c1c582ab01d901ae3838592806f00dc190404b8a5e13ec2c940378322151c2a280930a2606d4292852710d2012c29a88691e9602ac23b8493090a12342f28c4b033a02dc0358c691786319c62f8c5d171e0f94259841910061f3c3e3840101ea183401b406b8a721a446518c9f173e06e420e87cf0f861d743b1806b050602820cec8690f26001426184a903be2b846348c5f18ba12f41f2841d0f9e1f1c21f8c41059a08b40ce41df83be02ac29c80bd0d222f546518c9f100603d401b404b930a139c02f80c70e6616643628d3d0b6620d201bc037009506d604983eb10d218640da851f09261e4c2618075097a046c1a8852f0d4a24ca30cc4e70b22166438384fb0d8a1c4c29780430e5a12fc3d343eb87d6236229cc69116bd14d64ba8ec08a47164468584e689af149429383f310bd12960718eb28127024c190446d8e0a119e09782e39dc61fbc089425f8d620b8a0fac1f504bd114e1568846880f168c3af41558b6a0552086c11d02190dfe233840683e712dc33e41b78c2e06da0ecc1f303b102be236837e807b00f4057400b88aa002a1f1c3bf0c310d861b083e285ff28ec26b8a1685cb316c1728b8e84831cb40a840938482129404986ef05fe09044cd42ff84821514436824105fe14e442b42ff8a8e3bc417f81090f26024c38282d50dde06d217fc24110b90b5637685470ed20bf474d424181261bbc12082d501c221a216ac0930dde090442786b88483024c37683a71d0618ec31a85f10e061bbc2a284f100be09043598835058e39dc0d942418a463baa049c1911e8a09040498241109e2172120c2d505fe200403785350f8a073c120805f1d06114c25287c504823a0c50f851f00de270c76e86230ba23b9229ac51f074e14d431c86e91335200617f80e105aa238a31cc9270a6a281a17fc2ff094a0bfc27d8ef51d05127639a849c85ff0bfc31c89c71072054231cc7030d8a17c416a8639008606440a8814f0e5a01d429288728c730644471431d89921d54266803f0639128e7bb85a310b50bfe29a82fe893f39dc74d42ff874e0b5424f8639124e1514251894707261ac417f8106894b283c42e42d590021514436880105aa15741c6839304261b1c2a38ef10a8a2144277878d09ce19b41238f6d094a11a4464854e85ab20042a282d510db21444df42d59002214427385471de2200429c854509de013416a854f10730d3441c42d5871e06cc433870709f611a416a88b51161219e0a8854e900315141d384f109ce031c400485f8a8e217a3cfc3a50f3d217e01d8e9b0a4a12e242cc7030a8e3a6c29286a090af139c428c10910b9213e2f888438e0602a2399c6410c96134229cc5391141114646787331dfd035e22880d690731ca442e482d99820e2a3e4c7430e63000439887c8900334f44c98e83074e18d431d84cd09a2351c21286c08ffb1cd450b47d98c22359c2144793818e1f623aac4c90c5a36da396c7091cad059e5a3816717751c9659d816716fd1b9e14487928d7325b4396816710a11a664498c768c433b547aa8f9900da119466044798b961724323863f1e51065e23c819688ff2bec3108afd1dc111e623c847e8cef1b9c1e74621996230ac0b08b5c851f0a3c146806882d318840b48bd102c62ef20b4c62102d22392310cbc702d232022efccb1185605745e945d586a60f2a2a7c8390a9e2d240b38bbc8a9f05840ae8b408a0b22ac5e641b7836e1a6224eca8d121e26c454a85d51305120616e81c2888b2e0459f8159171910ee6148c0d02ee32c2206c0c71c61102e09f814113c90fae3488d48867b1c9438d41b1826a354a02cce0300b218fc049c7050151016608481b110b2) (q (ReplayFast.packedGroup 6 0x11243ce89890b860e0c48b40bb8b3a168451840278176016c01381910d8a04240028a2301ae3c34387872910de35d450284e71056386449d84d504a20c140d040d78212288c4ea835f1492166c0a38d2b1c0e24ea05dc05b004e1b140848545017613ec068c70f105602ac6ae87d48177016c013870501521b1400280ab03221b14084835f0a2606544158e0716e215b40a882e90176034451889430b423c1a068c59d1add02ee43b89e3139e27a4495859d1a9224846158bd3181e0a141438415028a047432940939bce319a013c02700af016c02b8d8b0125009e02d873d06be00140848e07004d028e39e8a5a812713ec049405788d213ec383856b071a0e3c2ae82cd00ae028a049c5990ac50246197806880b7001402d87030d8a02a404880931aea02ec1c287d70696064428783a30e6e293c41b897c8177016c36280931aea0a747008091000a0d7c39b89eb149e28441ce813f0b120db4544890901ee0e244be40938122016c00280af070a024a057c00506be1cdc4f58a4f14ee1f942bc85a90ca9024e749873714ee05b44be409180b61c0c05486c5000a2a6c0c88077150a13ec7008d75143a0a7404689f9070a39dc1a587a30a1e0e845e4408d94ba16041af839b062604fc1a189190f760e243bd882880ef29742c0835f0c5e1b243d187ff070a081c6d089f912320e6c298405b800a00a62f68e86804f296c4a88a9913ee28fc541820d076215bc0a38686801700545ee4005800a18fc7018077000b009c08487c900b6024c36285470a8a009c381800b000a00a434580d7015e064c345875509920c7426686b1007e109423884b9051e076c1c5834b088500a600280930d8a00a414982390e29016e0468029804e024c38180050e2600a4048805b04563b7c6738590805300142a3854501261c440c987030e263c4c013800b01761d54264888905261ac401f8527084a10841c483870052017c06884090bd634ec4c682f30f3e1a3c64540d1800a024c381800b0e22009c38980bb0b1e0a4c1c383890ada0d7c3a1873514fa29544f782c5130502ee34580bb0b2211bc1348f2481771194134827a806b0d2c1e586a1006901ae13383cc804f0014013805b1c0e1f22013c027012600140358e071eea3a0a035c0930e0602a401380051e26002c046898700d61412046c3a70125009e002802700b6381c01387c880fb37cc134405b935212ec2a9402781261c44381800b000a009c69e85430402016c7038e030e52222448d84fb01a2187a02dc0050126009c69e82010a8e151438887031e26002c03e859109f612dc6ba891b106a39dc163838b051e016a03ec0051e26151c2a280930e22064c0138d3d0e06380416a807d070a271203ec0930e22380400285470a8a009c69e820103621c4c199807d011a00a4147838b104639dc74c848707e2034478d408d8eea1a6a03ec0930016001478985470a8a1c440c98e01036206ea013c54501261c4c3888005004e16446ba807d1c0e20ac394870f111234ec1a585eb1aba102203ec0930e22009c2c88d75096e13ec00285470a8a1c0c05487131e26002c03e8385040e180c3d482ab1aba0a4c05184c508521a141f6407d930e00d4035889d19161cb43cf828f0715016e035879f191500d61a5808d0715009e00285470a8a024c38881931e26380401383850362054442c8816804f024c3888e01000a151c2a281930e063c4c013819d0e51009e04987111c0211dc37780050406151c2a281930e0602a4389856d1e26002c0dc81dd00b634ec03e860f0432208c23087d9090e1fb4229802709121aac496852504c600d409180bb10e21d0c7bb8ca1109a2e7421a84ad09c101f60ee8093000a3c4c38885470a8a064c1c58151051e00ec40b405b8d0a1804147838b0432016c327835d00fa028a0eec093000a3c4c38885470a8a064c00581bb85260e1c0a8879f0cfe307c293813f028237444e541b981261c4470081b1800a151c2a280930e22064c3818f13033b3664233867e832700e44b14093812613ec591885d0e520d3443c82248127164c002800b10ba1c14701872912b202a46cc882f138d024630d8f871b36154a028c5bb194d002e002845519123cb423280910e0619a400584c311721f4a005c00508aa3cb4644846501220284069805108aa024c005855280a3014401f8d1f0531029612d82670c9d028630d8cc11351002e2a3800a81271b142a94091800a11544288f2c811b0a3c1e6407b82f62e52002c0050c7e380c03bc735009101ae39a803d8e860bfa002c191000a0c8201bc2cd1f19001601b86e90a8e024c002803d0a3e028c02185910b32005c03e807500f6052c27d87130c9e01ac05582e3061209cc3cf8c5b0e861cd47c7406b89f6116429785f507d210a40848ce7079a16ac172403d800a00dc3748547012600f401d85250b221c1c6ba856b1d36012e23a8632807b0014049806b0a4619fc7cc85ab1b85001601b86e90a8e1164049803d011a124c03b861d000a024428f80a307da1a142fa804b0a4a3dac24f82410aae06ea025c82b0096163c6cc81510c1e0282048c08d0a8e01dc0028093091a121401b86e90122149429383f3014902462a3808d03be01de04980370dd201ac0468493007a1bbc2a381ff0f1a042403b851f0146015c1f684bf012214947b5849f0dc2) (ReplayFast.packedGroup 6 0xd341c543ff8d8a23dc1f9c0270de90fc63a48ec11d950fae39b89a687d31e6c39843d387a602aa05bc0b7153215f453b43e5804e37921eac89d0b8222ca1e9c5b911650f4645f852a83932d1c0af8bf4819b040c080805d0391011e066804687871c2478042738c8e09ca1ddc37307210a3e1b9828e8773007c2e88d4a876314b401f85e887471a94295439f805a0e7401e4203846e150c1018e7482c322b44918160846b08d42c08573149108d6527857914ed057660f815d1791009633586690f89008e0118025178107d61cf8c7c834708d40fa81a2872f0a0448242ed85da2ffa08ec2e7072d00f601e811c873f30940ad8bcc86870dcc1a1410f82060404760810e873311042a042bd857a235a1c8c3910ae90e5e109866b0da2227c32743919106259a0acc15907ae0a0a1bfc05f0df50db61b68282827704ec2a5436d87b2370a1a3c3e102b10d0e1b2837b12bd0a7e36c867b053d0d063668ef08663139c107432f82062cbc4e080de864f39a463a431d8d6a23ba18cc86112850c4e2a7834d1ba50a7e0e6839f053e0c643d543098b120db216ac6c505a900260a18008860b26a41ff42578aba0c12004c39700110836106839904ad0c1604886f485ff39b40548e1085e70004172c08b0e7e293a13ec47508e609f400f42e38e6a293a16ac1b312a50b363718564858b1b1c77d42c381ba374a14ec6d314c90a3e1b2895a850f0e1c75f4285870e123a141cc1f0fd22d4a0accbc5169e056460d427f869a1a6213bc277190509ee38586f3065e20d213bc7a516b9087610e82b3034509d6320864b099909ce383863b0c8611a465e4269983a05dc600417582ea3242133c5170a2a301a100c201183e060c5fa4263972605ec60e425b8d3a1b344d684f084b30194773420384061bda107c20f195e16ec6524173975e30e40b98c1484a316f412c422d854a0b82115c0a50799027608d80170139089e0698d4684231bac359420f8b8216e4654420182ee05f460141f98b823092068c0d118f60f5463541e18e9e29ac2d68a3a83bf24c464741dd91da1e0c484416196a2058460e41db877227bc1dd8990824f04840938bfe82eb30ac0ba8c0e836f06dc0dc41bb837e090a02bc0cd039d00f601e80568373393428741b78776143a0d8c55d1ded068608f8c0a833b18f413b4123824600a44a9873083271b1473b416d873626520a3c6c11a8d05161528329107e364a091c02912a63a9a08ec03d1535035e06b8790819f033c08e40918662024208eccb10b7232b2079c211003d035e2df85bd1949034606883d307a2315a068cc6d07b6316a067c5b5019d00a642e8028819f16f465740bb80da025c2238073099902de2c28573150502c650b8089121d02ae5e98b5d02b230aa02bca1d09aa290201ac89111360ff443f402780ae009c2f8802700ae00d431f80050b1e380c02484cb0b8e1cdc055403580ae009c2f88547004e18dc323854515d6015c2c8860705ce171c0028035151622bc16180ce8157293c54583fd142101de0c88af680af009c31f8005006a2a643978670806b009c31f8e0304e9009e03b80ab0d8a35d427d8057000a228c013872d0bf5009e0558057000a228c03b86c51aea0a7438380a909f6009c2a3854513d602c41c48233051e3c4c4a280350212034201ac97d149e1b0c07b8327062e0e644518d7509f600d407940b18d8a0a4c058886f153502c64f58909041609fc1af839d06821ee43ca82271c022842055c07700ae001454c80ab0f6217b2055c07709f602ac43c838c80ef015c013800500ee02c41c28387149e29dc4be829302da153454d40b180ee015c0028e7f016e2a6a055c057000a39fc54d40a3807200fc264407780ae009c00289eb149e29dc0a18f1300ee2a6c0a88e3680ef04240518a3480b70ea4648405780ae009c2a3854500b61b14789807709f61f5c6ba872d06960ad46d58193102d01de02b805b070e009c149854d000a1cdc03b405b80ae02ac3d8805a8157015c3848027000a02ac11b80a90b260664789805b0a9e366479580bb196102ae02b802708fa016a046c59d1509015e02b8545011a042436280ab016213ec387852f1056204a058c057011a1b1401380ab0a8e15140c98191138902be7038292811b015c382802701523c4c1c6838f046e023427d8878811b164c4334057800a02c401380571e261b142a38545000a02bc27d8d750e6e0a7445e89f90736023401a8581143a163c64740af80ae0014057807780ee2a12058c73714b9015e002805680b71cdc44540578bda1cdc55d402780ae009c02d80050f6229dc05b8109146a169c05840b7800a1ec45278a77153215dc1af854d128a0e942c981911cba2e9202bc02700b6151c2a2800506be27ac527805702121b140c88a35014629dc786886f0e1e35d450884e71056251409e829d08b62a3c1a3865b0cc22a2c48481b7016d028e1af814706fa37ec4a287ff10223684404850e80af009c0028a4f13d6016c1af8a990146015c53b40a389ee042451a84b10c4e2082013c05b004e028c3d88109000a02ec058c6c5015615341c281910212151c394834d0782024c33f833300be02c2051c02700b600143d880a3004e016c002854d02123d8441587290a1e0e5406b873d1505035e37f84f70e7a28fc4a88aaf0aaa07342e286d90ff6))) (q (q (ReplayFast.packedGroup 6 0x24e400088f905020f0414984d8800312440c8820705c6295410689d309223b3c7888001070e25c419a882689b3122c49c8191074a316a245c20d13a61534245420d89161854106848b85c62952106ca4f041a25c42458a5305e60ca47368e0300b218d41ff420d85c6295410681091441083652786570f721e747038939013e0832170c28b0512231439a8e0711e1039608c80e505c102ce5058743141101e64d2807901650c763738fa1063a135447a8281126d00560e08015012d08560b58ce881e7085407944d7827e05044f344d19e4a13243418f2686fb133453089db127e0df451444cd8b4a16b4518439780860532170c0db1e160b8218cc861072e0c6203cc079061d132e1b28eda85430a8407b8a88898f22cc13380aa897f357400b44bd9b9e09c413644bb81c634d471385f68973157437a82c708d90a363d0828d04ed12ce0638e0a808f0f2c61c4035806a011a1e1c035078512c601a8db684f700d413d42ff806a0bfa108c035042112b601a8f9c845700d411544a7806a3b0a0d8c0350361064e01a8192894300d43d340a5806a0292120c0350481127e01a872c806f00d401b449d806a3e7a24dc0351171123e01a8746891300d443c4405806a1012136c03504d9121e01a870c88bf00d422f447d806a16ca17ac03505e911ae01a846a82a700d40a94479806a1ea2054c035015111c601a84b888db00d46ba4453806a3a6a06fc03501bd113601a87d687db00d41f6442d806a3502212c0350c09104e01a8ede87eb00d46734323806a0c8a1f1c0351ef10ed601a84bc876700d47c04043806a010a17dc03505f5010601a8040875b00d477143a3806a3b821bcc0350f950dc601a837086eb00d47764363806a39da1a2c03510390c3e01a864e85d700d435942e78282095216bc111076100761d68624802f005c00e84730a650a360c18c0082cb05943d0404b80961d6a0afc69f02bd094e3e2825284ab0d143c3836284a73e6404b80990cfe004c02e811480fb20cc01a80c500f902b66d38103020225e402e80130a063b44056867e84772e64657416582ca09da100cc7d040210b211cc46f1ca9080634987b482eb08040ba421f806a0b5a101c035047202920b2c18502ca2e4a03dc07b040605f40c28b88840701ec6158179173901ee648807b183d07f666b821e822f3e6408b867e80ab11bc68e82b300a907ce01a8f9d0795012e025856a83d71a9c37a41df847632e208bc1171b6a04620d2c5a300b505fe2da805081231514048415f8dae14820a5c3750ac9030628183e281230e8c1d94049876a17fa01ac63f1c06012401a891280ef115464440618e720a6a01ac191006a01dc04881fd012201dc0308035090e3e444544091806a01dc09a806108aa023e013854a80ef018432386ad0c6e01dc0bf84710836094c0f58af680ef023c2f8808f0122066403b4091806a018422a8027011e04ec357865d11a609541bc408f806a009c03084550c7e03046e38afb0122380c02482e70c7e191c35785c70b9217342e584cf0e9e023c469873902760c940de86308123030457d8dc7006a009c030863f1c06133c31f8e03009217242e58035004e3c9c22a86470d5e1a8c744874f09a200e420680c702960e3404886f3020e069436582eb061e3b4a060c48700c300d40608061004e3e44454803500c2009c0608f9102be04d408182030d461bcc0ef81f30b2507f67c8815e818300d435686490b92172c03080270a8a151c0bf8471082614bc214862d1eaa0304036886b051a3e4c0fe84d880c300d431f8e0300c20122101c0350dde116410181350a9600d4356863707fe009c23686e31151080e01a863f1c060124101817f15f6009c23c874e840700d431f8e030092116437786ad0d5e1a8c03080270d36151c23882e110ea01bc799847c80c311e43a78afa806b1a8c37a80610d461bd401a8cdf04061ab435786a30eb62bec0af80350c7e1a8c70186f505a2043c2674203806a080c0b18f3c84071a8c37a8203006a1ab40ef86e2840700d438088a883bf18dc35182e7019a0b4438b40358d461bd401a80619a5e01847a48df4806b191c35681df006a158c32e845305ce109201ac5c70d461bc42e486f50fee080c0bf81df09960fd431f86470b8e18dc55184a10b32164401a82e70296380c1c58e6d03b60f2c574420383be1ab42e485cb090e104c29582030bc237d2101c4cb07ea1afa0efc4cb07ea1ab435786a31b8e1d6c0ef84870b260b9c03686f10c5a113435f41df95ea197426586a31b2a2bdc23881df0a0e0b9c101823515be0a2c26e88f8890f182c17386088297191c2e685cb02960c92242c2cf048d11f6324878f102911c65728ad102b62b2a0afcae5157e057c568446d8d463e4466f86f488cf014c02684f0863f038c3404163801e013c07e408b95f22b4c0b18ae680030004045831f133905965bf81651675118600c80fc88b712342cc445389960fd43e28b371221077e6ca842482ff2afc57281651595059e2298dd302fe059c0ef44538e4a2e6a178c2f118d907e60fc8c2685e30bc462744498ad21c520d0c50b1005049e09381a118e5110e2e4870708de3ad2220c0dd0d0110fe0028058886b215463f442583322bda210c5bb18cd107e1c58818805734a40154419871605a220ac10907d1102614c82c88803) (ReplayFast.packedGroup 6 0x313a05bc191016e0e8c03d40b78e121c1c05b417381b605d457880c302e609540bd8177170d09565c5818117ed071e1d483a507360e844a589ef1d3226c205bc7e515a9024617980b70212024205bc209016d057e25683c6812302dc38784fb02be093c3828e03141e1ca441586450b32071c180800b012212ec18f8191095a157436383f1044a1adc7d082930f69024629780910851071e05b882b0e52057c127870f1c3213ec1e08353069a064425d84871a6e14ac37683dd172102de0af824f016e04240c881c7076e11740a883171f42081c16a856d04aa0a2451a4317832204241278c19052620cc103866b17120ffc04f831712d627341d2836088bb057c05b8191038e093c7888fa105263064219c7291b321f021dbc24f14ee28bc04f8289074a011c4f08f110526306470c8b8e838f02dc362819102be093c382813d0fca05042ed8eaf1f420a4c4bb832f1626000205bc0b7028229ec39d8a76816f02dc53d815f0212066412a8a38816f1cec0af8a77016e09547a9415f9c0e251439d815f1c0e252410482f282bf1cec0af81911c0e25244a083b705e63c440848fa1052624d42d38c6682bf1cec1798e0712920e6c10480468217071c08585ad082e057a212c503003d0b8e19c842514ba1cdc1714425884a3c442a6819106720cdc00088fb12760a4c140859d18cd10963cd800087c7119422f43b98b52168c53b43b792561d0c494415b82b6320a077c47f0bbe03bc27043ad879a3a020aec15d191d0e6660f815b17910e5e78883e886f3010c3404369809e33021adc7411afd0d1671a8d4d19d50bc64c7879a82af360c28082f102ad0ce63a18000866f00043a18a48864b191431e80c706890c262818ed0850f084c1c38677050d08fe7398e10809b01341bc400d801a08fa101c00d04050c1600684d881e700340794301801a12fa025c00d0095005e006801684af003412b42fd801a0ee217bc00d06090bc6006855885df003423842ed801a19d20a5c00d02950a660068650847700342ad419b801a17ba060c00d0181063e006842482c700343014157801a0c92051c00d0bf901a600685fa80a700342f3404f801a1632026c00d0a6d00fe0068532803f003400f403b801a01a201cc03905de0bc201cc2ed1805003e06782f2801b00fc00780a3009e013401c803b031e19fc0b1823b0836003201fc00f007e00ec0ab852d0336014c2d7859f114d014e44a85a3112d003e01f803b02ae14b4027804d00a6063c277800f0532083c44a42998b5a167c443400f809a014c277804f031e00fc01d81570a5a003a11dc163007e00ec0ab852d00722fac11d8d0d0a12223c6508519181d055e01d8039053219fc3d984b711a5003e01f803b1942303c657815711090036007800d029a00e401d8277069a3c62151c38706b50a66026843284d70c041d68e26847f03a41db814c8407157419c82ea833700e401f80a3096a119a0c4c2fb0de9061e11f89a10de105c66d3848f0a5504361f1802e820b38e438a4047867e054408281910d8a04fc2658c1f008e009c37a8e6d0cce381c1e5404786ca0cfc0a88105040e0644023813f11fe297c67d820b0f761d3426e83a7000215b43438e61144e04242674105867e0434000810505aa15b414781910d8a011c09f8703054225cc104846d07961f8c1cb8c1e821b041419f8191027e05443b28c1e820b04144c7866b067e0644023813f02e2054460f81510e061b1419781911856061c1ff8027184e0c045de82e90dba19fc5fa803908ba04343bb87f3012216c41cc8336830f05440c88a5f09ee169c0848a2682e304144c7866b067e0b542b6828f0d8a011c09f8001054225cc23683ff004e13ec0acc2fd0a55041619f82d5051e064436287030716132c63d81510086157c0a684ad00ff01d469b4047827e0cfc03f81510a26011c0828151032213da082c5130e060bcc39488111c0620ac08481910d8a0a7c31a867f11ee18841328f691a923e84103832f0922131c21f84cc808f2dc40a884cf008d01fe289833f03220d9403f82e91a9e042c15186db0f6e1eb417b831716e20f2c601854902b101fe1b483650a2604fc08287bb107a05c46af862b0daa01fc4ab89831022247a082c3690a2604142d785ad00fe260c084896a80ff000417986c51c02064409f8703040e0c2412982a51cda06c4194829f11a602a428185011aaa0c44370851b0336198c4c986970ab2207c2eb855f04d609bc03f41058f0a00041b282f30d8a38040c8813f067e1c0c0c48187013604146488d371856080c103830904a639b40d880a90abe3812101c2f303221b1438182d512ae10042af856105f61bd404987391a46080c14c4309932e0c2446e436985e604fc19f82b906d20b54000856d054112e601384b884131b1439484870e1e0d4c10443c3878612820acc07b0c4205d46d3815889ef133c61544e18cfe369c6dd44dd9856094c5a4853d0b4a2834044890289b303040c942d38abe053a07ccf87004e348a06cc0d905a60afc07c44918156366413b448b875a36aa14fcddb093908361d6811884131ac435387051c061ca45b8863505f60ffa000c20d13a612442458939000223e4140819106ee1fd4104838512e1082626c899d05c6295400088f9091624e41408209053e20ac52644d985c6295410689d30916)) (q (ReplayFast.packedGroup 6 0x67670c8b95069a2e4a003c6891cb6001a0c1c80f0a0e14345e740c381860b6c48e415997d60e8c0ac8dd3030630320cbc1bd08c212020cac191041d063600482d4830319140ec8499048d05e662d8c67030a2e3a083c2a71b4e041a0adc1410afa30a20acce0512f211fa0abc6450c6a121412441398a4a06c209bc46b0dc504c602182d3064504ae1f68727061d049659080ac823b206424a81f4805f129c017803e8227137c3f54105827e0a8207fc075023614b207ac37306f62602060c0c106c503c61918301040503860f4828b03d90366358815881af18d40ce40c992321cbc48b40b99536062c1dc408997d6085469b40838da2380c08e802880e7128c055405784ee16ec45b877280a330ac0ad84e0806b0f6463340318026006416b4023879a0f2c34581d5062210ac1378f64802b029414940118012264c3818477000619ac38d8e83002200541d18237047a008c0188825019236046a680e1031a0254208812b00e6112419b857b02822e346198c2f18762efc61a8c3d17f202e421e80d88063000c3358e8300620bcc2c18051196100c601180030cd61c6c00a823108ee1c0c02b80350c86112419b857b0fc1008e001866b0e36005411e82370e060e8c0088e83044211dc4c9858901062f445cd8c650046312407a80f7006202e40f3808919363b24007408987fa0fe43ac40838b12000c335871b002a08dc0088e8308ee00244c98d811a9a03842088a0307c21f7200ac0030cd63a0c38a86a50e360e1c00a815108ee264c6ae840f08ee064400781970ac611547c3846f09d100560c08011800619ac74180090e062c84054800e8007000c2c485830001000e0c880110112000c00a80810012264c4bc82cb01060e941d083a9118e236c40888fc810718a423b83fd19360f5c7648efd082231d47468f38802b002400880810029000e00880810012000c00ac1e30a9e1d246e5400380120b544c98011011218a404084771aba002c0e08c49081e065c64d880707f60ff41fb844f18ca079c0448083010e00843a589791092069c5e880f10005004623b800900220cfc00a8b5b0f8a033420c401580120cfc16a8eb7002a2ddc0f882f2802b3adc00489931de204c45a280d70029004623b80090022064407f40d781ae3bc207fcb5b088e03fc34a8ca681af04dc09c8b6f16f61b9415f8d7e802311dc00489930e06004406b8015020a2d6c1d187c50132025c07f805d002630a45cd8dcb02f205040898c8f077e0c62082c00913263adc5778e3b16d20494082890502820dcc1ec8b4b16e636645ba410583560412092cb69024a0f845b7410587c20a041ec8b6f129a2dd409b83bf0665005600a8eb71c76070c5b0401596b6005462440d788ee062c06b8b5b0f8a025c039856681af3adc5be40118012264c474895d13e208a44ea400980221b7c1c2899300120bcc06b870307960f3415283290e1639b40548e2f06ea1b2c0ea861c80131e6c008855d0dbe0e146b5848313261c0c06b83cb00120a941948e6d01521b8414f883e81af15740ca40098aba009c1f984b91cda1bc4163821109e61d0c7528737001100462ae87150c6a120c4c987030022055c39583e8819f0a5c06740118aba1c5431a872b07d200446b58105036e035c39b8c8f0b0628720dbc3e90dbe00441c280d70e6e06e206bc3e90e86004636f83851ad6120c0c880d703b61f1400841058906157438a8e3b1d9a36046b58341020a18f431a86df070a0fa4128880b036d094601381b784ae030c13c879f04a233b42df8cf2820b157408240d78aba1c5431a872b036e1b7c1c282f705ea06442ae8d6b09061c0c6ce80d7091605d217bc48313261c0c0ab83e8836f0fa424189930e06055c0db42c3815239b20dbc1910dbe0e1417a82c3036e323c2da8c9085871b1438c838505861d0c17ac1db016d0b0e3a186c50e2a19ac1d387c50e320e1431a82f5101a06440a681db05850bd63e283ab08a22d9439a80b0801328744fc80091379055e73680a9092d047e358815681b3047c06c42dd873231ea015c20700550b2e189844a8537147c250428983c61112086c3ed02190476384811c8347032c0d1426d86461222130c51f05e900460088dd284bb34a410382dc80a71a94358805306ae157c748425595ae1c0c12e41e383c609541d1862104bb1c24382870709ae1cbc205425583c62b5c1d141e38302078c6d3843a844f130c1368325076907b60a0813f13c507a609f877e83c70f240c0c1910a9d05ce0618f36824b34bc061805f026e35341998e8305aa18d43358df1057904863df859281b70bdc201822708263cba05fc2ab05bd02d622b84e500750216432829a802302dc28f80db03220044019cc9118062d4c0c083a3172900460c880db016e037436e851f0042300c01980851f2232440088c8d0302048428b8b9508c601d43f8814f029a157c0b981250d7a02d405f8087110238c47058c8b04ba0fd426084930a5a02ca0b9c17318da3d7c16582ea82e707a40f681e31e4222044258c4e817b09842114085816e06440b98f7b01b6300c019802101ba1b7428f8c91002231b47c88181023e07a46468b950a2e01d4092814f016a02f40428e311c162204345846f1a2a126c3fc41e983d2095462341738102340c63d40b7816e06440b9828284ab07b40f18c5b061a) (ReplayFast.packedGroup 6 0x64401187130e221054017855f008200541c2845f070e0d3c0c9846d0a920a4c15e8880802b11bc008810900461c4c388802f0abe01040c88703006e00543cf83a119820e2c0d8803903b500de02a84150046009c008802f001635742af87110e26163c237870305d606dc006803707860adc03a83150d0609ec0a384d080ab004401180f9082a009c0178d5d0abe1c442c7826100ea01a200ac46f0022042401187130e221054017855f008206442c78003002a0154236852b07e604b406c8d3480ab06443818055053e00ca02ac19100aa018c02d898280c706441c480b100b716bc648405592e60e2429e402f882a0044011871103221c0c685829f02ea00bc20a8023021211bc02a83cb079a39b441640558022008c7688415005e378c38081ad0e06342c388829f002e1c4c0c8858f00060e1405183870886094c2f088b30156131c2dc8972805f10543818d0b0022008c3888ed1053e0644084800301f21ce402a802f079a0e141148291057a3522017c01100461c4c2c7846f1982026401740558022008c20a87031a161c4414f819102e9014e097849c808301041e7845f0795010638181b106c601041c5402f88de00ba020ccc1079900e60d2816c804700440c8858f0072010417980231f221d84366820e8047014c75780530022342c01c8da7032204242c7830901fa04cc0b1817500ba018c03286cd0045014e01c83090201010601c87030d8a0cbc02080390e06087a020ce6f00721c0c7b38f91026a010405f82071a52342c39c8196807301c401c805500a61b14008870300b63474098829880e301540298e110d8a00440c881090b1e1c0c40c855f131e01c41e587a10f3e1a2c0788075101a367411c40719a3a04c2029c0550d8a00e400881910212000c237870300a601c440c855f05d606dc2ea87a104ae34740c888190e06122c17585d50566003417e8ddd0a9604ec05080d080e3015436280390e06014c24580110b1e188402d8d1d053205240538097012a00947a884c90426348c12284b1033e0bf202dc0110c421b142c7846f0e0606dc038405380a6004431080550d8a00e42c7846f0e0606dc02d807186021a046858d2300d32614268405380aa1b1401c8011032204242c7800308de1c0c40c81b70abe09841b182eb00ea014c12b868b047204343d0807710fa035a02ac00305e60d6c01c8e43052e11e43e8825c807300e4008858f082a1b343628191021211bc38180551c22114c03482771032157c295898f00e202ec2d780b31a0a23fa05dc90f1a0a285a038c011032204242c785a30b3e02cc682890080d30644304841b03fa33041e5879f05b9014e12b805280ab10543628039002206442c787031cf218246ce88190f6a157c16483d904b60bec3d04053879a1e8201cc1910072083c17940398072342c27d8011032204242c7846f0e061b14236852b036e3c241f380551c121a040f982390f3e1e8201cc1910212000c01c862104ee065402989830b5e25ca029c0110322188440c80750abe1c0c078403980720654179403984720424008803900a60f3402dc1930abe0a62029c6c503221c0c029879f05ba0de43d0405380a6064a01cc05b02120f3c36280110322163c237870305260284229803905ba3d443d0403982120f3c0c880030f3e3c844cf81d7075e387410780391361016e08483cf002206442c7805b0f3e39240348071012a267c1bf80d080d306440b2405b802206442c7805b05ba073c3d0405b8d8a0644381805d01aa114c04081910e0600ca00ac767192100460c88d15002a04240018009074e00444b2873712d1005614b800e8007042400181f103961b140c88373002a016c19f818b018229cc54d837303e2072c36282b914ba1e8c2c082950fce1df41cb8e0112323aec50e405b800600544fc805b07360dcc2b6810514b9016e001805a802b000c0f881cb002a0ea4034818d057225e40c8846f0abe02ec5e48737042902ee362819105721c0c1e683cb19821a2c13082fb0716043415d8663058101a62378003002a0ea40f881cb0d8a064415c87030a7e01a419783cd19821a2c1c580bb103101a660f8737027e27aa02dc1f1031a072a00ac003067e062c1b9819108de1c0c641838700b6159c051806906ba1c4c00a83f518ce06ce39b8fa080b70dcc64182b90802016a060c4fb1a16127c641400382120ae4237819103ce1b141b98003018233041e6879f18f606cc1b9856d0e861cd44f78105000103060f382b900060e2c0c886c505721c0c142400386e6079c362819102120ae4237870304f20a04060821908be19a40ef800305c20044389828581be19bc19c41df8cd2198c0c882b90e06186c0ef8e1d1af60a1c06f8284850f064415c87131d720aea142c2cb07ae0c9a001c66918b21c4c00187430ff90a0613c81e702120a4c362819105721c0c06f833901ee11445e1427982120e5a137c5110e6a344a12bc3a907362582128c1f107520e6c4fd42498322091e2108c6084630acc15a84fb033508a6142855f050d085607b800084232274310895483e31d0417241e9868a31d20f3c79b05e506260c483ca83870e7437e8e9e83832f446d389790875060e0c1880f193214245e541bd84d60a7c6e484ac83731cdc26b41b78032004c021803e8357352470c8862834f15f40a08d6509f1)))) (q (q (q (ReplayFast.packedGroup 6 0x8dc01584a3086230ac6338ca90d2a07b2015c0150c420644001802d19c600f200ac191003600b4141801500561e7a017c70302e100b61e683cb0057330415782b1009d006e00180728033188c0a780e30761004e08e8168801f004c00c8207032202440848e07001e0cf400d820f0f1a10c42a8802a8037390c7128f870811003e103801900261ca4084810f0322024400183871b32003c3ed800503da1eba007c00f07a610c410740198322004c048898f1e22009c74681090d8a1c0c5b887291056083c0de845707dd004e01684ff00261c0c0254013840e00b427f80130032006c0018703005e00c408882ef021e14bc7218e251f0e01143918f5d049a05443cc8d99060626a2017c2f30322000c3818335006e31dc01784a306b20e1c4d982e30a760f3c2c081e90826164201bc3eb05e500be19a83cb04a231b2016c207020219ac001802f008200b42c880371d06000c2c8819104a2057201bc02d005e0104103810107960f340018591032219ac38d803706d21db411e854e806f064400184a30bbd00b601780410322000c381802d079a104c2518035807230aa016c02f006e012402081910cd6000c38183e90d8a23dc1ff82eb004e0cb419581ad005a104c05a879f075a1d143f2402d8322000c251803500590126020819100060122025c6c505d500de01780410322000c01b80498796005417a81b9183d010610982a2806f00bc1038191020219ac38185db006e01ac11583cd009a19343b681a30466206201bc5db0322000c3818037082600f63cf83ad0073135c39b87e4806f0644335870300fa01ea017c66b0006054431181af029e0e1c037851d049607ec275402d800606442518c908023348c030400d858e07aa001c02d032200340088003005e00dc362846d021e00e42d085a3041225bc51283730b0219bc07b810517920d2c4e84039805e003401b86c508da13ec0c88011192200e4362804b02961d9201cc10f0d8a064438180e906a6002c34082b704ee0bec1f94037805a1e5c3a0802c805f00b4001802f006e167c2d081f1145500de0c8802f005a00dc2c780ce806f07c4017802d0322000c2738845195100be0168191001a000c01c802f0636320c27383bb195100be001802d007200440c8802f001a00dc29f80ad007a02aa01fc6c50e060a7a01ec6c503221c0c3108117037a19fa01bc19100060044017834d1aba00f41e689b7084e00da01ec00300220644017834d105600da01cc59f0b421d0c514402f8e5200bc64840378d8a38040168191001a000c381838b1aba088421784e7041e014c5f480f9039e382c67488710e8616ec6508c9d0fbe2e72016c02d007e000c01c84e705e61b140c8800d0e060a7c00080df04220e4407b867f17762ef43108177015500b601f870305e6000c008800d0072010401686c5053e139c0c88e071c3225e40008d0d10e203dc1c8402d827a139c0c88037005e0e4401e8c910ce60d344db8d5d079a00b421381c300920a72020c03f000600e42738191001a010401b802f07220dcc64140418ba60bca01fc0030072139c17986c5032200340088703007e010402a80df000207d4337839080ab0bcc362846d012213ec0c8800d0baa0c1c1a98261051e01fa020c4e718f60eec645403f85e61b1423684fb004e00fc38983ff008203a429580d91c4d010617986c508da0044020834b089a02da020c2f3004e024427d86c50e06062402582f4807f0bcc362846d012213ec0c8800d00221c0c01f856701be11d4239815d04620bbc1e5403f8d8a13ec006849f05a900e678682f2806f00bc654402389f609b2006c00d0aba1c0c0118371054a140c0f38729065200dc70181bd062207643704023801a06445b8855d00060e141538771040e1d4c14c831b090e0a4c3b7854909ce218c18e8870801b157400682a708da000c00683850636139c0c8802f190632a41bb8207007100360c8801100060c0400683cb079a11e4213802f1e3e139c654802d007a0d9409f826f190620ec1c48d0f19f600e2006c301032200440018c91005e13ec23c83e90046058c15582a9001a1a04262819b00ea2d4c2c78b9509ce0f9c6458c87007a12bc23d85a313fd00e60ee811311d6136c47740378e063d9c10f8e6e805f101c0f04025836e0c3c14d821b042e00fa011c6c508d900460118e530006004418d839f002a139c1ca8191004a00dc0178297047e31f417888d0806f064400a83950e060bcc0e381e10d8a08fc4bc80430d0209da017c19100060c6c19840258322008c00180110636394c1cf801509ce11e463e88d105e20a3a011c3950e52004414c80030636064427383951a5225ec3078b1f0f8a015c13b80010e422012008c1e7072a000c38186c50e5200443cf8015004600942b1856b032209842c7807509ce0e7c0d4829f08fa0fca012c0150f3e0e5400186b109f6097c3c581c5075200941cd89d0804b0e6c4eb89e913de277c20b86d70cf2101c6b68d2080471934321847508e6074411d827d0a060baa00ac3a1075205b2008c3950d8a0bb4008863b0ac21c52008c6c5072a0bb41a7846d03220d441c2872900061c0c4bc80110abe063c00a825f060a074c3468e19061e009414f8166802b13f40c883950e060ea41d089b1134616040ac40118d8a0e5424f82ec800711bc00180110212) (ReplayFast.packedGroup 6 0x2f61d181c903de02f40f2401b82fe006a05fc04f0e7a251200dc1551961006605f8019003502fe00d80bf0182032a066c57d02b6366464040cb8afa0dec0c880711902323c04a815a8183394c00d40bf817e006639e8e070196165c0658e0706f602440c887f900323cac066834d0181033614c803d0089006646583a5012223fc0c8801911e617e404f8781033a1eb4742803d11a9032e7b0837b00f602440c888ff190616b408488f28183152460040bf8e76241205dc73d0e5e260a01ec191007a023403881e300c72e6c06080ee807b064466b8081019a000401e858b017e1dac66b87090aba002473d820d017500f6066808119ae0644153855d05da00f4031873500ed00f601e870919960f042c382930195033639e80cc817f010412980be819b0a9c04087430012332c0848e7b1056011a065c20d1a91001e00386d0805b1b1c016404780ae143c0278053008e03260e6867b021502fe0f180bf0a9d03060bd8c2880073e4400140bf9b4e372a039c37b06ca01ca05dc3230a9a157c1498fa11a9102de1348c82816b1c1c21282028007000c09b40b1800603d2057c00306a902b6001845a814f000c1e840a380060d0a050c00301d9026600182cc812f000c1a440958006241a049c00310b9023e0018224811b000c0cc40858006358a040c003164501fe00188cc80fb000c2b8407b80060e3a03bc003153101ce00189dc80e3000c2c9406d80062622035c003135d01a6001898080cb000c549406380062a82030c00314d1016e0018a3880b3000c4a44057800629c202ac0031375014e0018a3e809f000c4a8404d80062aea025c00313ed01260018a82808f000c557404580060e4a020c0030b3100fe0018a1a807b000c486403b8006296a01cc0030b2900de001838c806705a41bc844a806301fc0a6402f8afe04a4116402b855e3852014cf210015009e28f82548037000c39d80c88033000c470873b11bd004600180111542167c53a40118006168c2d78a68801f17740dd400d80061b8a004c0290007000c01780188007006471981910006054400680190aba000c0908008801b006c00682f3001e0a4c703802b001e186c04780191cda0f2c17a400d8036003c149800d1c0e0fa2006c027001e006c015861b011e004400c800f07aa00340698084804f006c013800f015d009e00d83e900320b44015870302a61be406d820e8037009c00d80030e861f9460c40278036009c62c801b000600c44f58a7702863062018c0190012006c00780311b86182412340318f36006438182d1015239ba013c00f1d39006e00d8019001e000c0048609004e1a540708c24804f020400c80090ada003c00183df07b203840b780310ef213b467d89e30be627aa00dc00f0006038400c8b49004e006c1118c1705b20b3c1a3401b801e000c00d80310e86239c1ec80468063003c00180e1121217cc482401b801e006a013c00f000603841ef8c1c80370c843de401983ce00640188191001e006c01988190716153401380190062064400780031b863e8418c81410be5006e00187c1003600ce3628703065d006e007838b004e006401881910006006c2a78dc30e2600cc1f185908067003c01c4027804e003c1498e070065009e013800f0c360a4c00c803103221c0c74c83b3083d00ce01386c5001e186c00c80310322000c3818e1d08a600cc2678103015500ce00c80310322043c1f28818804f003c14983e9003200c40c8800f00061534468838b190624543a48268803300640f38003086500661f4800302a20644007801901f6350c087861b099e319c63b83db04fe320a00cc00302a206443e0834d003232445e980370752260c07b82e2803300ec00187c10e06133c25180270d1600cc1f680188077000c0a887c1069a1b1401d8075029e03ac120403b801e0a4c0c88179007306cc467403183ce004401840338006003c1c582e30d8a064433186690e26345c0c140118d8a003c65c80cb148e19a46d485430df20ffc0084031806200f40f38039001e01b4040819100061c0c01d803f008219fc1ec8151045e00cc1df837e80831b14007806d0322000c38184a504d601ea01fc6c50322000c164809307e6133a01dc00f00da0644001803a807b003c036819100063e84149803b98ce2e3c431817b094a306201cc6c50322003c3818e07021202447d08293053e06aa018c1e70d8a0644007800300621ca47038e03052618d438b8e8307160d3430482490f5e050418c4031801e03340c8803117a600de39b80358e861e8a018c0030e6e1d0c046402f80061644004402d858a207a015c00f087100460078010802b089c25e400f8cd6079c47b800f00060e1c0a8400f832200540f3800f00063c442678034802b381c00181e7001e042478881510322005402c81ed06fa30aa00ac00303ce003c788803f02a2064400a86210cfd00560f386c5001e000c103882b030e3c443948395007e0544381832f032202ac26388b30b72011c4ec400f801e1a9c00180151d16054200ac00f0d4e39e4103800f0d4e1ac401781910cd60e1c00a8091005a00ac08487030f36009c1ff8e8d03f2081412c80db08ae00ec7c2836c805b003c10386a70d6200bc00a866b0e2a0e1c01581090122064421887ae80570244001874303d90056353866b0e2a0e1c0c88003002a)) (q (ReplayFast.packedGroup 5 0xa65b8801b8a9a00a400e873b0035006600e807f05160062014c82b02121ca41e0801d0e8600bc0358091005100be39d801c804700bc072401d8046007439e8000803b008c39e801c80430a942ae870700421c2c0d883291cda0f341ba83110a06116405481d503ee24f430e401d807e00ec011801d14ee01c40c8837b02b603340a8899f12fa03dc0e0401d808e00fc01d802303221cbc1cd8a9b0122299c00e89ab0092251421683c50082323a024c04700461cbc54d809114ce00744d5836f00760e6c082897d05e61c1c01f84ab0cb22a2c161893c808f00fc4f5818b0322011c1c1897d01ee04945e9404780460dec641403f804624242e7883109da00fc4a28009004624241c080470a9a27aa023c20b1ec500fe01189090702197c35d84ab007e29dc27a81a701720244533403f8046242432f84ab049e062c0c882931f42319a01dc58b0047002401180490212381c029804f046a0b9a011c05b009a008c03b85a10075008e011805b0099008e03b8023007704240294023808e12a4025803f1e0a064401188111c320212011c047032200ec782850f07423244011806d07e2023c33740238046011a025c4a9008e13ec23b84d509ce32a40618bb9013e381c0274047808e015402b805b009a3d84394804b078a042402780530b5a0d94783404785d20184023804c80c31c7c004405b8e6e01da023c1091c0620ac344804680b331ec5c98185190500a6030805b01920192012c55d00433bbc7368139053d006e05f874300b100560798998801b003435483a3008211dc0388503014200540ba8129162202ac14188b302fa2ef400d83d50b42167c246809d18420684611401b8d521a940104015801a1aa41d1804100e2140c35280a1002a006c0948b1107aa008614f82f28037010400686a9074601c423480170a061ac4352802100360094187807b006e10141e6882b02120604132815706210096079807a80430104336807a80230e8c05b80111031006e1388024802b124c00a401187920d7c1d1801102c21d5c03a80dd003e0534014833b0106006c206854d0245006e00d809680230f2400880751f221b3c2af8021041e03c4058402180ea03740a6840d0a9a0022008c3c900220d7c1d1885306be000c03880a1086a0a6428b807280230f246d383a3168e0e8c6d381c919be369c1d181c902d630347c88c0b00ea03740a78021029a303c0938011018e1034259811b015a03fc10c83f50952230c6038267180a124c21b80b3083a351c04387cd017a1d42008c1c902d630346078c091f22302c2db807501ba053405380c11c6215341bd801081830d7c0628083012d) (ReplayFast.packedGroup 4 0x644038808d08750036007856b0a0613ec00681150ad61a946ed81e6801b0034008c01b0011003600781910cfe159c383800d0021003e0c8846f0e0e005c321863b0cfe00740078078802f00c46d38469006e005c0038479022a3c3c02e8273005d005e00b8475003e00dc23482ed0616087401e82ed03220e5414c8da7008a08f402082ca806f020408c403181ce0262017c0410a9d00667b083e8802b02ec03440078322001c01b802f0146147c02c8f231c120e8c06e828c800f00dc017851f0146001c18f83a31a6d001e01b8031000e005414980190f69005600e800f9c0e024a003c0a3006200bc00780e3002a00dc2258033007600bc6ae80e301e605442b0800b0a3e19b478e86b7045604ac052800702be178c78d403b806e00c4020844a802b00bc6ae80f302a200dc22585610016147c00a801d007e00ec100806700be13c2007c01d006e00bc0518151006234dc19d82430da23c8c22585610016147c023800f081a08041b58042808f147c033805f03fe382c718871d082613c2018c0a3006e00bc3a480dd006100ee368803b048500fe368824305f2206a01dc2f9037d00ce0a8851f0d4a157c019402f832200bc01b80710322028c0b0816901161d241d18840805f1c1c0928037014620641d1805104d2098c3a483a31031))) (q (q (ReplayFast.packedGroup 3 0x168c01a401781621cdc057400b8006147c00280168013000c00284e3000e3574005815106e202d42af806f00ea06440448da7006500160f380051ec20022002c007000a39b400e843f004100460088006802f0bfc0f34013800e000c002851f088203747918da70362157c044400f80e2022a006c02300560b7a002c1510007003c0018da7000a026c006808d074601c41444005801a01c40c8800d011a018a001c191036a1c14006800309462bf2001c01b09822bf400d84d30e0a1aa400684cf0a52005c00e80050116000c009401b8e0a1c24007800d077a1f9456c84a304ea05cc5694017807201f4013400f801a) (ReplayFast.packedGroup 2 0x1c6d38008800f0ab415280068013000c0c880010a3e03740048101043e08fc0d8814508f2003408f80128013037428f81510c460c0c080821f06ce2f7c73583110bb200b2002c0950049000600580070426001475c81910012005c00d801517c6000200dc0050016001c0c8800904263ae400b8c83178e)) (q (ReplayFast.packedGroup 1 0x1ec00c807b0e1201140028002800f0004003804500f61c241618001000e0114168807b05b2041c44683e8800f079c0c8800701521c1c28f800e800f) (ReplayFast.packedGroup 0 0x1d012600a4003800103ce384400840018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24575 : (runProg 6 (evenMask 217) (s24575,get4 s24575 0) p24575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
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
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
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
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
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
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h14 h15 h32 h64 h78 h79 h96 h106 h111 h112 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u32 (R u15 (R u14 Z761 14) 15) 32)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24575 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1013 68),Z5660,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1735,(R Z7192 u16 16),Z1735,Z1735⟩,(R Z2665 u123 123)⟩,⟨⟨Z228,(R Z4498 u120 120),Z228,Z228⟩,⟨(R u32 Z1184 32),(R Z5832 u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1949,(R Z7449 u16 16),Z1949,Z1949⟩,(R u117 Z2843 117)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z5164,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1373,Z6354,Z1373,Z1373⟩,(R u121 Z2126 121),(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z723 15),(R Z5401 u112 112),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u14 Z1520 14),Z6897,(R u14 Z1520 14),(R u14 Z1520 14)⟩,(R u14 Z2361 14),Z3463⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3833,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1076,(R (R Z5710 u106 106) u112 112),Z1076,Z1076⟩,⟨Z1802,(R Z7299 u16 16),Z1802,Z1802⟩,(R Z2717 u120 120)⟩,⟨⟨Z304,(R (R Z4658 u112 112) u120 120),Z304,Z304⟩,⟨(R u57 Z1242 57),(R Z5852 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1973,(R (R Z7471 u16 16) u111 111),Z1973,Z1973⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z555 4),(R Z5204 u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1407 32),Z6514,(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2215,(R u64 Z3221 64)⟩,⟨⟨(R u65 Z851 65),(R Z5470 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z6947,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,(R u15 Z2410 15),Z3563⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4122,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1122,(R Z5749 u120 120),Z1122,Z1122⟩,⟨(R u4 Z1836 4),(R Z7399 u16 16),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2743 117)⟩,⟨⟨(R u68 Z361 68),Z4730,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,Z6009,Z1305,Z1305⟩,⟨Z2010,Z7633,Z2010,Z2010⟩,(R u57 Z2955 57)⟩,⟨⟨(R u15 (R u14 Z603 14) 15),(R Z5285 u112 112),(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨Z1469,(R Z6733 u16 16),Z1469,Z1469⟩,Z2267,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨Z915,Z5507,Z915,Z915⟩,⟨Z1592,(R Z7068 u16 16),Z1592,Z1592⟩,(R u64 Z2471 64),Z3614⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4252,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1161,(R Z5792 u120 120),Z1161,Z1161⟩,⟨(R u53 Z1885 53),(R Z7428 u16 16),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2763 53)⟩,⟨⟨(R u65 Z422 65),Z5100,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,(R Z6304 u16 16),Z1337,Z1337⟩,⟨Z2052,Z7683,Z2052,Z2052⟩,(R u64 Z3069 64)⟩,⟨⟨(R u14 Z661 14),Z5339,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u32 Z1501 32),Z6802,(R u32 Z1501 32),(R u32 Z1501 32)⟩,Z2330,Z3384⟩,⟨⟨(R u4 Z973 4),(R Z5559 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u64 (R u32 Z1624 32) 64),Z7112,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,Z2604,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1027 53),(R Z5673 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1760 u106 106),(R Z7196 u16 16),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2671⟩,⟨⟨(R u14 Z248 14),(R Z4538 u120 120),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u32 Z1191 32),(R Z5838 u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1955,(R Z7454 u16 16),Z1955,Z1955⟩,(R u117 Z2847 117)⟩,⟨⟨(R u15 Z506 15),(R (R Z5174 u112 112) u120 120),(R u15 Z506 15),(R u15 Z506 15)⟩,⟨Z1381,Z6402,Z1381,Z1381⟩,Z2149,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R u15 Z729 15) u16 16),(R Z5413 u120 120),(R (R u15 Z729 15) u16 16),(R (R u15 Z729 15) u16 16)⟩,⟨Z1544,(R Z6917 u16 16),Z1544,Z1544⟩,(R u14 Z2366 14),Z3488⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3854,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1101,(R Z5721 u120 120),Z1101,Z1101⟩,⟨Z1814,(R Z7303 u16 16),Z1814,Z1814⟩,(R u53 Z2728 53)⟩,⟨⟨Z323,(R Z4678 u120 120),Z323,Z323⟩,⟨(R u121 Z1270 121),(R Z5859 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1977,(R (R Z7476 u16 16) u111 111),Z1977,Z1977⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z574 68),(R Z5228 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1424,Z6554,Z1424,Z1424⟩,(R (R Z2236 u111 111) u123 123),(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨Z879,Z5485,Z879,Z879⟩,⟨(R u32 (R u15 Z1563 15) 32),Z6980,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,(R u15 Z2417 15),Z3570⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4151 u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1126,(R (R Z5764 u106 106) u120 120),Z1126,Z1126⟩,⟨(R u68 Z1851 68),(R Z7407 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2748 117)⟩,⟨⟨(R u68 Z371 68),Z5065,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1316,Z6094,Z1316,Z1316⟩,⟨(R Z2025 u111 111),Z7646,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u121 Z2976 121)⟩,⟨⟨Z644,(R Z5296 u112 112),Z644,Z644⟩,⟨Z1473,(R Z6764 u16 16),Z1473,Z1473⟩,(R (R Z2289 u106 106) u112 112),Z3333⟩,⟨⟨Z926,(R Z5528 u120 120),Z926,Z926⟩,⟨(R Z1601 u96 96),(R Z7073 u16 16),(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u121 (R u117 Z2544 117) 121),Z3637⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4302,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1165,(R Z5800 u112 112),Z1165,Z1165⟩,⟨(R u117 Z1905 117),(R Z7432 u16 16),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u65 Z430 65),(R Z5111 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z6314 u16 16),Z1341,Z1341⟩,⟨(R Z2078 u112 112),Z7708,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3092⟩,⟨⟨(R u14 Z671 14),Z5362,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u14 Z1506 14),Z6825,(R u14 Z1506 14),(R u14 Z1506 14)⟩,Z2346,Z3417⟩,⟨⟨(R u4 Z984 4),(R Z5567 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u65 Z1692 65),Z7120,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2609,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3797,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1056 117),(R (R Z5689 u112 112) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1764 u106 106),(R Z7200 u16 16),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2694⟩,⟨⟨Z270,(R (R Z4564 u106 106) u112 112),Z270,Z270⟩,⟨(R Z1229 u96 96),(R Z5844 u112 112),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1963,(R (R Z7458 u16 16) u111 111),Z1963,Z1963⟩,(R u64 Z2877 64)⟩,⟨⟨Z535,(R Z5179 u120 120),Z535,Z535⟩,⟨(R Z1391 u123 123),Z6454,(R Z1391 u123 123),(R Z1391 u123 123)⟩,Z2159,Z3203⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R Z5424 u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R Z1551 u78 78),(R Z6935 u16 16),(R Z1551 u78 78),(R Z1551 u78 78)⟩,(R (R (R Z2396 u78 78) u106 106) u112 112),Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3873,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1110,(R Z5728 u120 120),Z1110,Z1110⟩,⟨Z1818,Z7333,Z1818,Z1818⟩,(R u53 Z2735 53)⟩,⟨⟨(R Z332 u79 79),Z4702,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 Z1277 121),(R Z5865 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1990,(R (R Z7483 u16 16) u111 111),Z1990,Z1990⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z583 68),(R Z5251 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1436,Z6656,Z1436,Z1436⟩,Z2242,(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z890,(R Z5493 u112 112),Z890,Z890⟩,⟨(R u15 Z1567 15),Z7009,(R u15 Z1567 15),(R u15 Z1567 15)⟩,(R u15 Z2421 15),Z3586⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4174 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1135,(R (R Z5771 u106 106) u112 112),Z1135,Z1135⟩,⟨(R u68 Z1859 68),(R Z7417 u16 16),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2753⟩,⟨⟨(R u68 Z378 68),Z5074,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1326,(R Z6234 u16 16),Z1326,Z1326⟩,⟨(R Z2029 u111 111),Z7650,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 Z3003 57)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5308 u120 120),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1481,(R Z6783 u16 16),Z1481,Z1481⟩,(R Z2293 u112 112),Z3351⟩,⟨⟨Z954,Z5541,Z954,Z954⟩,⟨(R u32 Z1607 32),(R Z7078 u16 16),(R u32 Z1607 32),(R u32 Z1607 32)⟩,Z2576,Z3645⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4362,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1175,(R Z5812 u120 120),Z1175,Z1175⟩,⟨(R u117 Z1913 117),(R Z7438 u16 16),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u14 Z446 14),Z5137,(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1349,(R Z6326 u16 16),Z1349,Z1349⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7784 u111 111),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R (R u14 Z678 14) u16 16),(R (R Z5375 u106 106) u112 112),(R (R u14 Z678 14) u16 16),(R (R u14 Z678 14) u16 16)⟩,⟨(R u32 Z1511 32),Z6843,(R u32 Z1511 32),(R u32 Z1511 32)⟩,Z2350,Z3424⟩,⟨⟨(R u4 Z990 4),(R Z5573 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1703 65),Z7135,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2634,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3809,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1064 117),(R Z5702 u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1787,(R Z7295 u16 16),Z1787,Z1787⟩,(R Z2713 u120 120)⟩,⟨⟨(R Z280 u78 78),(R Z4650 u112 112),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5848 u112 112) u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z1967,(R Z7463 u16 16),Z1967,Z1967⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z545 u79 79),(R Z5189 u120 120),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u32 Z1395 32),Z6470,(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2198,(R Z3207 u128 128)⟩,⟨⟨(R u1 Z814 1),(R Z5450 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1555 32),(R Z6941 u16 16),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R (R (R Z2400 u78 78) u106 106) u112 112),Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3881,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1117,(R Z5736 u112 112),Z1117,Z1117⟩,⟨(R u4 Z1828 4),(R Z7367 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2739 117)⟩,⟨⟨(R u4 Z340 4),(R Z4714 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,(R Z5870 u120 120),Z1288,Z1288⟩,⟨Z2003,Z7502,Z2003,Z2003⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z590 68),(R (R Z5270 u106 106) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1444,(R Z6692 u111 111),Z1444,Z1444⟩,Z2250,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z908,(R Z5503 u120 120),Z908,Z908⟩,⟨Z1571,(R Z7024 u111 111),Z1571,Z1571⟩,(R u64 Z2460 64),Z3594⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4230,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1155,(R (R Z5783 u106 106) u120 120),Z1155,Z1155⟩,⟨(R u68 Z1864 68),(R Z7424 u16 16),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2758 53)⟩,⟨⟨(R u1 Z389 1),Z5087,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,(R Z6284 u111 111),Z1331,Z1331⟩,⟨Z2035,Z7667,Z2035,Z2035⟩,(R u57 Z3014 57)⟩,⟨⟨(R u14 Z657 14),Z5326,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1497,(R Z6788 u16 16),Z1497,Z1497⟩,Z2319,Z3357⟩,⟨⟨Z966,(R Z5552 u112 112),Z966,Z966⟩,⟨(R u64 (R u32 Z1615 32) 64),Z7091,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,Z2599,Z3684⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4406 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1179,(R Z5820 u112 112),Z1179,Z1179⟩,⟨Z1935,(R Z7442 u16 16),Z1935,Z1935⟩,(R u53 Z2818 53)⟩,⟨⟨Z464,(R (R Z5150 u106 106) u112 112),Z464,Z464⟩,⟨Z1367,(R Z6336 u16 16),Z1367,Z1367⟩,⟨(R u57 Z2095 57),(R Z7805 u111 111),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u15 Z719 15),(R Z5397 u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 Z1515 32),Z6872,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R u14 Z2355 14),Z3451⟩,⟨⟨(R u68 Z1006 68),(R Z5583 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1723,Z7184,Z1723,Z1723⟩,Z2658,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R Z5664 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1736,(R Z7193 u16 16),Z1736,Z1736⟩,Z2666⟩,⟨⟨(R u14 Z237 14),Z4506,(R u14 Z237 14),(R u14 Z237 14)⟩,⟨Z1186,(R Z5833 u120 120),Z1186,Z1186⟩,⟨Z1951,(R (R Z7450 u16 16) u111 111),Z1951,Z1951⟩,(R u117 Z2844 117)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z5165 u112 112),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1375,Z6358,Z1375,Z1375⟩,(R u121 Z2128 121),(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u15 Z724 15),(R Z5402 u112 112),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1531,(R Z6902 u16 16),Z1531,Z1531⟩,(R u14 Z2363 14),Z3464⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3835,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R (R Z5713 u106 106) u120 120),Z1088,Z1088⟩,⟨Z1803,(R Z7300 u16 16),Z1803,Z1803⟩,(R Z2718 u120 120)⟩,⟨⟨Z310,(R (R Z4660 u112 112) u120 120),Z310,Z310⟩,⟨(R u57 Z1248 57),(R Z5853 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1974,(R Z7472 u16 16),Z1974,Z1974⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z560 4),(R Z5215 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1409,Z6515,Z1409,Z1409⟩,Z2217,Z3237⟩,⟨⟨Z859,(R Z5472 u106 106),Z859,Z859⟩,⟨(R u32 Z1560 32),Z6953,(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R u15 Z2411 15),Z3566⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4124,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1123,Z5751,Z1123,Z1123⟩,⟨(R u4 Z1837 4),(R Z7400 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2744 117)⟩,⟨⟨(R u68 Z365 68),Z5057,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1310,Z6022,Z1310,Z1310⟩,⟨Z2013,Z7643,Z2013,Z2013⟩,(R u57 Z2956 57)⟩,⟨⟨(R u14 Z609 14),(R Z5288 u120 120),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1470,Z6734,Z1470,Z1470⟩,Z2268,(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨Z916,Z5508,Z916,Z916⟩,⟨Z1594,(R Z7070 u16 16),Z1594,Z1594⟩,(R u57 (R u53 Z2512 53) 57),Z3620⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4254,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1162,Z5795,Z1162,Z1162⟩,⟨(R u53 Z1887 53),(R Z7429 u16 16),(R u53 Z1887 53),(R u53 Z1887 53)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u65 Z424 65),Z5101,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,(R Z6306 u16 16),Z1338,Z1338⟩,⟨Z2053,Z7692,Z2053,Z2053⟩,(R u64 Z3070 64)⟩,⟨⟨(R u14 Z662 14),Z5352,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u32 Z1502 32),Z6819,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R Z2342 u111 111),Z3385⟩,⟨⟨(R u4 Z978 4),(R Z5562 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u32 (R Z1627 u16 16) 32),Z7114,(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,Z2606,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1032 53),(R Z5676 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1761,(R Z7197 u16 16),Z1761,Z1761⟩,Z2677⟩,⟨⟨Z251,(R Z4540 u120 120),Z251,Z251⟩,⟨(R u32 Z1197 32),(R (R Z5839 u112 112) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1957,(R Z7455 u16 16),Z1957,Z1957⟩,(R u117 Z2848 117)⟩,⟨⟨(R u15 Z512 15),(R Z5175 u112 112),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1384,Z6406,Z1384,Z1384⟩,Z2151,Z3158⟩,⟨⟨(R (R u15 Z730 15) u16 16),(R Z5414 u120 120),(R (R u15 Z730 15) u16 16),(R (R u15 Z730 15) u16 16)⟩,⟨(R (R Z1547 u78 78) u96 96),Z6923,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u14 Z2367 14),Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3861,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1104,Z5722,Z1104,Z1104⟩,⟨Z1815,(R (R Z7304 u16 16) u111 111),Z1815,Z1815⟩,(R u53 Z2729 53)⟩,⟨⟨(R Z328 u79 79),Z4686,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),Z5861,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1982,(R Z7477 u16 16),Z1982,Z1982⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z577 68),(R Z5231 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1429,Z6562,Z1429,Z1429⟩,(R (R Z2238 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z882,(R (R Z5490 u112 112) u120 120),Z882,Z882⟩,⟨Z1564,Z6997,Z1564,Z1564⟩,Z2418,Z3574⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4162 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1127,(R Z5766 u106 106),Z1127,Z1127⟩,⟨(R u68 Z1853 68),(R Z7409 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u68 Z372 68),(R Z5066 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1317,(R Z6110 u16 16),Z1317,Z1317⟩,⟨Z2026,Z7647,Z2026,Z2026⟩,(R u121 Z2977 121)⟩,⟨⟨Z645,(R Z5297 u112 112),Z645,Z645⟩,⟨Z1474,Z6775,Z1474,Z1474⟩,(R (R Z2290 u106 106) u112 112),Z3335⟩,⟨⟨Z930,Z5534,Z930,Z930⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z7074 u16 16),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3641⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4342 u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1166,(R Z5801 u112 112),Z1166,Z1166⟩,⟨(R u117 Z1907 117),(R Z7434 u16 16),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u65 Z431 65),Z5127,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1343,(R Z6316 u16 16),Z1343,Z1343⟩,⟨(R Z2079 u120 120),Z7723,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3093⟩,⟨⟨(R u14 Z672 14),(R Z5366 u112 112),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1507,Z6827,Z1507,Z1507⟩,(R Z2347 u111 111),Z3418⟩,⟨⟨(R u4 Z986 4),(R (R Z5568 u112 112) u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1694 65),Z7123,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2611,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3801,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1058 117),(R Z5690 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1765,Z7228,Z1765,Z1765⟩,Z2701⟩,⟨⟨(R Z275 u78 78),(R (R Z4574 u106 106) u120 120),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5845 u112 112),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1964,(R Z7459 u16 16),Z1964,Z1964⟩,Z2878⟩,⟨⟨(R Z540 u79 79),Z5186,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1392 u123 123),Z6456,(R Z1392 u123 123),(R Z1392 u123 123)⟩,Z2189,Z3204⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R Z5427 u120 120),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6936 u16 16),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R (R (R Z2397 u78 78) u106 106) u112 112),Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3875,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1113,Z5731,Z1113,Z1113⟩,⟨(R u4 Z1822 4),Z7339,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2736 53)⟩,⟨⟨(R Z333 u79 79),(R Z4709 u120 120),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1279 121),Z5867,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1995,(R Z7484 u16 16),Z1995,Z1995⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u68 Z586 68),(R Z5254 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1441 u96 96),(R Z6664 u111 111),(R Z1441 u96 96),(R Z1441 u96 96)⟩,Z2243,(R u64 Z3272 64)⟩,⟨⟨Z899,(R Z5495 u120 120),Z899,Z899⟩,⟨Z1568,Z7010,Z1568,Z1568⟩,Z2455,Z3589⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4182,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1146,(R (R Z5772 u106 106) u112 112),Z1146,Z1146⟩,⟨(R u68 Z1860 68),(R (R Z7420 u16 16) u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2755 53)⟩,⟨⟨(R u68 Z379 68),(R Z5078 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,(R Z6236 u16 16),Z1328,Z1328⟩,⟨Z2030,Z7658,Z2030,Z2030⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z5309 u120 120),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1485,(R Z6784 u16 16),Z1485,Z1485⟩,(R (R Z2294 u106 106) u112 112),Z3352⟩,⟨⟨Z958,(R (R Z5544 u106 106) u112 112),Z958,Z958⟩,⟨(R u32 Z1608 32),(R (R Z7079 u16 16) u111 111),(R u32 Z1608 32),(R u32 Z1608 32)⟩,Z2581,Z3647⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4374,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1176,(R Z5813 u120 120),Z1176,Z1176⟩,⟨(R u117 Z1914 117),(R Z7439 u16 16),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u14 Z452 14),(R Z5141 u112 112),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1358,(R Z6328 u16 16),Z1358,Z1358⟩,⟨Z2083,Z7787,Z2083,Z2083⟩,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u15 Z716 15),(R Z5383 u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z6844,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,(R u14 Z2352 14),Z3427⟩,⟨⟨(R u68 Z999 68),(R Z5577 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1706,Z7161,Z1706,Z1706⟩,Z2639,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1065 117),(R Z5703 u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1788,(R Z7296 u16 16),Z1788,Z1788⟩,(R Z2714 u120 120)⟩,⟨⟨Z281,(R Z4652 u112 112),Z281,Z281⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z5849 u112 112) u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1968,(R Z7464 u16 16),Z1968,Z1968⟩,(R u57 Z2922 57)⟩,⟨⟨Z546,Z5191,Z546,Z546⟩,⟨Z1396,Z6486,Z1396,Z1396⟩,Z2207,(R Z3208 u128 128)⟩,⟨⟨(R u65 Z840 65),(R Z5460 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z6942 u16 16),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,Z2403,Z3539⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3882,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1118,(R Z5737 u112 112),Z1118,Z1118⟩,⟨(R u4 Z1831 4),Z7373,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2740 117)⟩,⟨⟨(R u4 Z341 4),(R Z4718 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,(R Z5871 u120 120),Z1299,Z1299⟩,⟨Z2004,Z7515,Z2004,Z2004⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z592 68),(R (R Z5273 u106 106) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1445 u96 96),(R Z6716 u16 16),(R Z1445 u96 96),(R Z1445 u96 96)⟩,Z2254,(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨Z911,(R Z5504 u120 120),Z911,Z911⟩,⟨(R u15 Z1572 15),(R Z7038 u16 16),(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u64 Z2462 64),Z3595⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4234,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1157,(R (R Z5784 u106 106) u120 120),Z1157,Z1157⟩,⟨(R u53 Z1874 53),(R Z7425 u16 16),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2759 53)⟩,⟨⟨(R u65 Z415 65),(R Z5092 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1334,(R Z6294 u16 16),Z1334,Z1334⟩,⟨Z2038,Z7674,Z2038,Z2038⟩,(R u57 Z3015 57)⟩,⟨⟨(R u14 Z658 14),(R Z5333 u112 112),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1498,(R Z6789 u16 16),Z1498,Z1498⟩,Z2320,Z3359⟩,⟨⟨Z967,(R Z5555 u120 120),Z967,Z967⟩,⟨(R u32 Z1617 32),Z7107,(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2600,Z3686⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4414,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1180,(R Z5821 u112 112),Z1180,Z1180⟩,⟨Z1937,(R Z7444 u16 16),Z1937,Z1937⟩,(R u53 Z2819 53)⟩,⟨⟨(R Z487 u78 78),(R (R Z5153 u106 106) u120 120),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1368,(R (R Z6338 u16 16) u111 111),Z1368,Z1368⟩,⟨(R u121 Z2121 121),(R Z7812 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u15 Z720 15),(R Z5398 u112 112),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z6874,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,(R u14 Z2357 14),Z3456⟩,⟨⟨(R u68 Z1008 68),Z5585,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1724,(R Z7189 u16 16),Z1724,Z1724⟩,(R Z2660 u123 123),Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R (R Z5668 u106 106) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1738,(R Z7194 u16 16),Z1738,Z1738⟩,Z2667⟩,⟨⟨(R u14 Z242 14),Z4520,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u32 Z1187 32),(R Z5834 u120 120),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1952,(R Z7451 u16 16),Z1952,Z1952⟩,(R u117 Z2845 117)⟩,⟨⟨Z493,(R Z5168 u120 120),Z493,Z493⟩,⟨Z1378,Z6362,Z1378,Z1378⟩,(R Z2131 u106 106),(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z725 15),Z5411,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1533,Z6904,Z1533,Z1533⟩,(R u14 Z2364 14),Z3465⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3837,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,(R Z5716 u106 106),Z1098,Z1098⟩,⟨Z1808,(R Z7301 u16 16),Z1808,Z1808⟩,(R u53 Z2722 53)⟩,⟨⟨Z311,(R Z4670 u112 112),Z311,Z311⟩,⟨(R u121 Z1265 121),Z5856,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1975,(R Z7474 u16 16),Z1975,Z1975⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z561 4),(R Z5218 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1418,Z6526,Z1418,Z1418⟩,Z2219,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨Z864,(R Z5477 u120 120),Z864,Z864⟩,⟨(R u32 (R u15 Z1561 15) 32),Z6972,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,(R u15 Z2414 15),Z3568⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4130,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1124,(R (R Z5757 u106 106) u120 120),Z1124,Z1124⟩,⟨(R u4 Z1838 4),(R Z7401 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2745 117)⟩,⟨⟨(R u68 Z366 68),Z5061,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1311,(R Z6044 u16 16),Z1311,Z1311⟩,⟨Z2016,Z7644,Z2016,Z2016⟩,(R u121 Z2973 121)⟩,⟨⟨(R u15 Z612 15),(R (R Z5294 u112 112) u120 120),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1471,Z6744,Z1471,Z1471⟩,Z2276,Z3317⟩,⟨⟨Z917,Z5521,Z917,Z917⟩,⟨Z1597,(R Z7071 u16 16),Z1597,Z1597⟩,(R u57 (R u53 Z2518 53) 57),Z3632⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4286 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1163,(R Z5797 u112 112),Z1163,Z1163⟩,⟨(R u117 Z1900 117),(R Z7430 u16 16),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u65 Z427 65),Z5107,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1339,(R Z6310 u16 16),Z1339,Z1339⟩,⟨Z2060,Z7693,Z2060,Z2060⟩,(R u64 Z3071 64)⟩,⟨⟨(R u14 Z669 14),(R Z5356 u112 112),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z6820,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,(R Z2344 u111 111),Z3412⟩,⟨⟨(R u4 Z980 4),Z5564,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u1 Z1663 1),Z7116,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2607,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3787,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R Z5680 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1762 u106 106),(R Z7198 u16 16),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2679⟩,⟨⟨Z258,Z4546,Z258,Z258⟩,⟨Z1209,(R Z5842 u112 112),Z1209,Z1209⟩,⟨Z1961,(R Z7456 u16 16),Z1961,Z1961⟩,(R Z2857 u120 120)⟩,⟨⟨Z517,(R Z5176 u112 112),Z517,Z517⟩,⟨(R Z1389 u123 123),Z6414,(R Z1389 u123 123),(R Z1389 u123 123)⟩,Z2154,Z3183⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z5416,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6928,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u14 Z2368 14),Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1107,Z5724,Z1107,Z1107⟩,⟨Z1816,(R Z7305 u16 16),Z1816,Z1816⟩,(R u53 Z2731 53)⟩,⟨⟨(R Z329 u79 79),(R Z4694 u120 120),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1274 121),(R Z5863 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1984,(R Z7479 u16 16),Z1984,Z1984⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z580 68),Z5234,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1430,Z6594,Z1430,Z1430⟩,(R (R Z2240 u111 111) u123 123),(R u64 Z3267 64)⟩,⟨⟨Z885,(R Z5491 u112 112),Z885,Z885⟩,⟨(R u15 Z1565 15),Z7003,(R u15 Z1565 15),(R u15 Z1565 15)⟩,(R u15 Z2419 15),Z3575⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4166,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1128,(R (R Z5769 u106 106) u112 112),Z1128,Z1128⟩,⟨(R u68 Z1854 68),(R Z7412 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u68 Z373 68),Z5071,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1319,(R Z6174 u16 16),Z1319,Z1319⟩,⟨(R Z2027 u111 111),Z7648,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z2979 121)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z5299 u120 120),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1476,(R Z6781 u16 16),Z1476,Z1476⟩,(R (R Z2291 u106 106) u112 112),Z3337⟩,⟨⟨Z935,(R Z5535 u112 112),Z935,Z935⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z7076 u16 16),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3642⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4354 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1169,(R Z5807 u120 120),Z1169,Z1169⟩,⟨(R u117 Z1909 117),(R Z7435 u16 16),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2789 117)⟩,⟨⟨Z436,(R Z5131 u112 112),Z436,Z436⟩,⟨Z1346,(R Z6318 u16 16),Z1346,Z1346⟩,⟨(R (R Z2080 u112 112) u120 120),Z7782,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3094⟩,⟨⟨(R (R u14 Z675 14) u16 16),(R Z5369 u120 120),(R (R u14 Z675 14) u16 16),(R (R u14 Z675 14) u16 16)⟩,⟨(R u14 Z1508 14),Z6834,(R u14 Z1508 14),(R u14 Z1508 14)⟩,Z2348,Z3420⟩,⟨⟨(R u4 Z987 4),(R Z5569 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1698 65),Z7124,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2613,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3806,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1059 117),(R Z5691 u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1771,(R Z7262 u111 111),Z1771,Z1771⟩,Z2706⟩,⟨⟨(R Z276 u78 78),(R Z4596 u112 112),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1231 u120 120),(R Z5846 u112 112),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1965,(R Z7461 u16 16),Z1965,Z1965⟩,(R u64 Z2879 64)⟩,⟨⟨(R Z541 u79 79),(R Z5187 u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1393 u123 123),Z6458,(R Z1393 u123 123),(R Z1393 u123 123)⟩,Z2194,(R Z3205 u128 128)⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5430,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1553,(R Z6937 u16 16),Z1553,Z1553⟩,(R (R Z2398 u78 78) u112 112),Z3531⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3876,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,(R (R Z5734 u112 112) u120 120),Z1114,Z1114⟩,⟨(R u4 Z1825 4),Z7349,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2737 117)⟩,⟨⟨Z334,(R Z4710 u120 120),Z334,Z334⟩,⟨(R u121 Z1280 121),Z5868,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2001,(R (R Z7486 u16 16) u111 111),Z2001,Z2001⟩,(R u57 Z2949 57)⟩,⟨⟨(R u68 Z587 68),(R Z5261 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1442 u96 96),Z6666,(R Z1442 u96 96),(R Z1442 u96 96)⟩,Z2245,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨Z901,Z5498,Z901,Z901⟩,⟨(R u15 Z1569 15),(R Z7013 u111 111),(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R u64 Z2457 64),Z3591⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4198,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1151,(R (R Z5773 u106 106) u112 112),Z1151,Z1151⟩,⟨(R u68 Z1862 68),(R Z7421 u16 16),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u53 Z2756 53)⟩,⟨⟨Z384,(R Z5081 u112 112),Z384,Z384⟩,⟨Z1329,Z6260,Z1329,Z1329⟩,⟨Z2032,Z7662,Z2032,Z2032⟩,(R u57 Z3011 57)⟩,⟨⟨(R Z650 u78 78),Z5311,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1495,(R Z6785 u16 16),Z1495,Z1495⟩,Z2316,Z3353⟩,⟨⟨Z961,(R (R Z5547 u106 106) u120 120),Z961,Z961⟩,⟨(R u32 Z1611 32),(R Z7080 u16 16),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2582,Z3651⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4394 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1177,Z5816,Z1177,Z1177⟩,⟨(R u117 Z1917 117),(R Z7440 u16 16),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u14 Z453 14),(R Z5144 u120 120),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1363,(R Z6330 u16 16),Z1363,Z1363⟩,⟨(R u57 Z2086 57),Z7797,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u15 Z717 15),(R Z5386 u120 120),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 Z1513 32),Z6852,(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2353,Z3428⟩,⟨⟨(R u68 Z1002 68),(R Z5581 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1712,(R Z7173 u16 16),Z1712,Z1712⟩,Z2645,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z5704 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1789,(R Z7297 u16 16),Z1789,Z1789⟩,(R Z2715 u120 120)⟩,⟨⟨(R u15 Z290 15),(R Z4654 u112 112),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1235,(R Z5850 u112 112),Z1235,Z1235⟩,⟨Z1971,(R (R Z7465 u16 16) u111 111),Z1971,Z1971⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z548 4),Z5193,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1398,Z6498,Z1398,Z1398⟩,Z2210,Z3209⟩,⟨⟨(R u65 Z843 65),(R (R Z5466 u106 106) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1557 32),(R (R Z6943 u16 16) u111 111),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u15 Z2405 15),Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3885,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1119,(R Z5747 u120 120),Z1119,Z1119⟩,⟨(R u4 Z1833 4),Z7388,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2741 117)⟩,⟨⟨(R u4 Z346 4),(R Z4720 u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1300,Z5872,Z1300,Z1300⟩,⟨Z2007,Z7568,Z2007,Z2007⟩,(R u57 Z2953 57)⟩,⟨⟨Z599,(R Z5278 u112 112),Z599,Z599⟩,⟨(R Z1446 u96 96),Z6725,(R Z1446 u96 96),(R Z1446 u96 96)⟩,Z2264,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨Z913,(R Z5505 u120 120),Z913,Z913⟩,⟨(R u15 Z1573 15),(R Z7053 u16 16),(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R u64 Z2466 64),Z3596⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4238 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1158,(R (R Z5785 u106 106) u120 120),Z1158,Z1158⟩,⟨(R u53 Z1879 53),(R Z7426 u16 16),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u65 Z418 65),(R Z5095 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1335,(R Z6298 u16 16),Z1335,Z1335⟩,⟨Z2039,(R Z7675 u111 111),Z2039,Z2039⟩,Z3052⟩,⟨⟨(R u14 Z659 14),(R Z5336 u120 120),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1499,(R (R Z6790 u16 16) u111 111),Z1499,Z1499⟩,Z2321,Z3373⟩,⟨⟨Z969,Z5557,Z969,Z969⟩,⟨(R u64 (R u32 Z1619 32) 64),Z7108,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,Z2601,Z3689⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4486 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1181,(R Z5822 u112 112),Z1181,Z1181⟩,⟨Z1939,(R Z7447 u16 16),Z1939,Z1939⟩,(R u53 Z2820 53)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5156 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1370,(R (R Z6340 u16 16) u111 111),Z1370,Z1370⟩,⟨(R u121 Z2123 121),Z7838,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u15 Z721 15),(R (R Z5399 u112 112) u120 120),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u14 Z1517 14),(R Z6878 u111 111),(R u14 Z1517 14),(R u14 Z1517 14)⟩,(R u14 Z2358 14),Z3458⟩,⟨⟨(R u68 Z1010 68),Z5586,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1729,(R Z7190 u16 16),Z1729,Z1729⟩,(R Z2661 u123 123),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z5670 u106 106),Z1023,Z1023⟩,⟨Z1744,(R Z7195 u16 16),Z1744,Z1744⟩,Z2668⟩,⟨⟨(R u14 Z243 14),(R Z4528 u112 112),(R u14 Z243 14),(R u14 Z243 14)⟩,⟨(R u32 Z1190 32),Z5836,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1954,(R Z7453 u16 16),Z1954,Z1954⟩,(R u117 Z2846 117)⟩,⟨⟨(R u15 Z500 15),(R Z5172 u112 112),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1379,Z6394,Z1379,Z1379⟩,Z2147,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R (R u15 Z728 15) u16 16),(R Z5412 u120 120),(R (R u15 Z728 15) u16 16),(R (R u15 Z728 15) u16 16)⟩,⟨Z1535,Z6908,Z1535,Z1535⟩,Z2365,Z3467⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3841,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1100,(R Z5718 u112 112),Z1100,Z1100⟩,⟨Z1813,(R Z7302 u16 16),Z1813,Z1813⟩,(R u53 Z2725 53)⟩,⟨⟨Z317,(R Z4672 u112 112),Z317,Z317⟩,⟨(R u121 Z1268 121),(R Z5857 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1976,(R Z7475 u16 16),Z1976,Z1976⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z566 4),Z5221,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1423,Z6534,Z1423,Z1423⟩,Z2224,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z873,(R Z5484 u120 120),Z873,Z873⟩,⟨(R u32 Z1562 32),Z6976,(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u15 Z2416 15),Z3569⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4134,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1125,(R (R Z5761 u106 106) u112 112),Z1125,Z1125⟩,⟨(R u68 Z1848 68),(R Z7402 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2747 117)⟩,⟨⟨(R u68 Z367 68),(R Z5063 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1315,Z6066,Z1315,Z1315⟩,⟨(R Z2024 u111 111),Z7645,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u15 Z615 15),(R Z5295 u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1472,(R Z6749 u16 16),Z1472,Z1472⟩,Z2278,Z3331⟩,⟨⟨Z924,(R Z5525 u112 112),Z924,Z924⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z7072 u16 16),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R u121 (R u117 Z2538 117) 121),Z3633⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4298 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1164,(R (R Z5798 u112 112) u120 120),Z1164,Z1164⟩,⟨(R u117 Z1903 117),(R (R Z7431 u16 16) u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u65 Z428 65),(R Z5108 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1340,(R Z6312 u16 16),Z1340,Z1340⟩,⟨(R (R Z2077 u112 112) u120 120),Z7707,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3072⟩,⟨⟨(R u14 Z670 14),(R Z5359 u120 120),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u32 Z1504 32),Z6823,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R Z2345 u111 111),Z3413⟩,⟨⟨(R u4 Z982 4),Z5565,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u65 Z1689 65),Z7118,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2608,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),Z5685,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1763 u106 106),(R (R Z7199 u16 16) u111 111),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2692⟩,⟨⟨Z264,(R Z4556 u106 106),Z264,Z264⟩,⟨Z1211,(R (R Z5843 u112 112) u120 120),Z1211,Z1211⟩,⟨Z1962,(R Z7457 u16 16),Z1962,Z1962⟩,(R u64 Z2876 64)⟩,⟨⟨Z523,(R Z5177 u112 112),Z523,Z523⟩,⟨(R Z1390 u123 123),Z6450,(R Z1390 u123 123),(R Z1390 u123 123)⟩,Z2157,Z3201⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z5417,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6934 u16 16),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2382,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3868,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1108,(R Z5725 u112 112),Z1108,Z1108⟩,⟨Z1817,Z7316,Z1817,Z1817⟩,(R u53 Z2732 53)⟩,⟨⟨Z330,(R Z4696 u120 120),Z330,Z330⟩,⟨(R u121 Z1276 121),(R Z5864 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1986,(R (R Z7480 u16 16) u111 111),Z1986,Z1986⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z581 68),Z5247,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1435,(R Z6642 u111 111),Z1435,Z1435⟩,(R (R Z2241 u111 111) u123 123),(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z888,(R Z5492 u112 112),Z888,Z888⟩,⟨Z1566,(R Z7006 u111 111),Z1566,Z1566⟩,(R u15 Z2420 15),Z3577⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4170,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1129,(R (R (R Z5770 u106 106) u112 112) u120 120),Z1129,Z1129⟩,⟨(R u68 Z1857 68),(R Z7414 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2752 117)⟩,⟨⟨(R u68 Z377 68),Z5072,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1325,Z6198,Z1325,Z1325⟩,⟨(R Z2028 u111 111),(R Z7649 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5307 u120 120),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1479,(R Z6782 u16 16),Z1479,Z1479⟩,(R Z2292 u106 106),Z3341⟩,⟨⟨Z941,(R Z5538 u120 120),Z941,Z941⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z7077 u16 16),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,Z2560,Z3644⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4358,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1172,(R Z5811 u120 120),Z1172,Z1172⟩,⟨(R u117 Z1911 117),(R Z7436 u16 16),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2806⟩,⟨⟨Z440,(R Z5134 u120 120),Z440,Z440⟩,⟨Z1347,(R Z6322 u16 16),Z1347,Z1347⟩,⟨(R (R Z2081 u112 112) u120 120),Z7783,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3098⟩,⟨⟨(R (R u14 Z676 14) u16 16),Z5372,(R (R u14 Z676 14) u16 16),(R (R u14 Z676 14) u16 16)⟩,⟨(R u14 Z1510 14),Z6835,(R u14 Z1510 14),(R u14 Z1510 14)⟩,Z2349,Z3422⟩,⟨⟨(R u4 Z989 4),(R Z5571 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1700 65),Z7131,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2623,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3808,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1062 117),(R Z5692 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1782,(R Z7293 u16 16),Z1782,Z1782⟩,Z2707⟩,⟨⟨(R Z279 u78 78),Z4620,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5847 u112 112) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1966,(R Z7462 u16 16),Z1966,Z1966⟩,Z2882⟩,⟨⟨(R Z544 u79 79),(R Z5188 u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1394,Z6462,Z1394,Z1394⟩,Z2196,(R Z3206 u128 128)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5447 u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1554 32),(R Z6940 u16 16),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R (R Z2399 u78 78) u106 106),Z3536⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3880,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1116,(R Z5735 u112 112),Z1116,Z1116⟩,⟨(R u4 Z1827 4),Z7364,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2738 117)⟩,⟨⟨(R u4 Z335 4),(R Z4712 u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1282,(R Z5869 u120 120),Z1282,Z1282⟩,⟨Z2002,Z7490,Z2002,Z2002⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z589 68),(R Z5264 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1443 u96 96),Z6682,(R Z1443 u96 96),(R Z1443 u96 96)⟩,Z2248,(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨Z903,(R Z5499 u120 120),Z903,Z903⟩,⟨(R u15 Z1570 15),(R Z7019 u111 111),(R u15 Z1570 15),(R u15 Z1570 15)⟩,Z2459,Z3593⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4226 u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1153,(R Z5782 u106 106),Z1153,Z1153⟩,⟨(R u68 Z1863 68),(R Z7423 u16 16),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u53 Z2757 53)⟩,⟨⟨Z387,(R Z5084 u120 120),Z387,Z387⟩,⟨Z1330,Z6280,Z1330,Z1330⟩,⟨Z2033,Z7663,Z2033,Z2033⟩,(R u57 Z3013 57)⟩,⟨⟨(R Z651 u79 79),(R Z5320 u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1496,(R Z6787 u16 16),Z1496,Z1496⟩,Z2318,Z3355⟩,⟨⟨Z964,(R Z5550 u106 106),Z964,Z964⟩,⟨(R u64 (R u32 Z1613 32) 64),Z7087,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,Z2585,Z3674⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4405 u120 120),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1178,(R (R Z5819 u112 112) u120 120),Z1178,Z1178⟩,⟨Z1924,(R (R Z7441 u16 16) u111 111),Z1924,Z1924⟩,(R u53 Z2817 53)⟩,⟨⟨(R u14 Z459 14),(R Z5149 u106 106),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1364,(R Z6334 u16 16),Z1364,Z1364⟩,⟨(R u57 Z2089 57),(R Z7800 u111 111),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3102 u123 123)⟩,⟨⟨(R u15 Z718 15),(R Z5390 u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u32 (R u14 Z1514 14) 32),Z6870,(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,Z2354,Z3430⟩,⟨⟨(R u68 Z1004 68),(R Z5582 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1718,Z7179,Z1718,Z1718⟩,Z2649,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1069 117),(R Z5708 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1790,(R Z7298 u16 16),Z1790,Z1790⟩,Z2716⟩,⟨⟨(R u15 Z301 15),(R Z4656 u112 112),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u57 Z1239 57),(R Z5851 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1972,(R Z7466 u16 16),Z1972,Z1972⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z554 4),(R Z5201 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1401 32),Z6513,(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2214,Z3211⟩,⟨⟨(R u65 Z845 65),(R (R Z5469 u106 106) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1558 32),(R Z6944 u16 16),(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u15 Z2408 15),Z3542⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3886,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1120,(R Z5748 u120 120),Z1120,Z1120⟩,⟨(R u4 Z1834 4),(R Z7398 u16 16),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2742 117)⟩,⟨⟨(R u4 Z347 4),Z4722,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1302,(R Z5970 u16 16),Z1302,Z1302⟩,⟨Z2009,Z7576,Z2009,Z2009⟩,(R u57 Z2954 57)⟩,⟨⟨(R u15 (R u14 Z602 14) 15),(R Z5281 u120 120),(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨Z1447,Z6727,Z1447,Z1447⟩,Z2266,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨Z914,Z5506,Z914,Z914⟩,⟨Z1590,Z7064,Z1590,Z1590⟩,(R u64 Z2468 64),Z3613⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4246,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1160,(R Z5789 u112 112),Z1160,Z1160⟩,⟨(R u53 Z1883 53),(R Z7427 u16 16),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u53 Z2762 53)⟩,⟨⟨(R u65 Z421 65),(R Z5098 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,(R Z6302 u16 16),Z1336,Z1336⟩,⟨Z2044,Z7678,Z2044,Z2044⟩,(R u64 Z3057 64)⟩,⟨⟨(R u14 Z660 14),Z5338,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1500,(R Z6791 u16 16),Z1500,Z1500⟩,Z2328,Z3375⟩,⟨⟨Z970,Z5558,Z970,Z970⟩,⟨(R u64 (R u32 Z1621 32) 64),Z7109,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,Z2602,Z3690⟩⟩,⟨⟨⟨Z225,(R Z4488 u112 112),Z225,Z225⟩,⟨Z1182,Z5831,Z1182,Z1182⟩,⟨Z1942,(R Z7448 u16 16),Z1942,Z1942⟩,(R u53 Z2822 53)⟩,⟨⟨(R Z490 u106 106),(R Z5158 u112 112),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1372,(R Z6342 u16 16),Z1372,Z1372⟩,(R u121 Z2125 121),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u15 Z722 15),(R Z5400 u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1518,(R Z6886 u16 16),Z1518,Z1518⟩,Z2359,Z3462⟩,⟨⟨(R u68 Z1012 68),(R Z5656 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1734,(R Z7191 u16 16),Z1734,Z1734⟩,(R Z2663 u123 123),Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24575 ok24575)
