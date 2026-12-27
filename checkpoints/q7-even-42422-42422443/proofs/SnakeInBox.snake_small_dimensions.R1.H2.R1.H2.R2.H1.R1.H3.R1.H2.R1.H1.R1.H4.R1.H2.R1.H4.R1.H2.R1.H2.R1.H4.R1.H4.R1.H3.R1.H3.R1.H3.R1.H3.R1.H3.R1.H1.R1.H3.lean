import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s39689 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8523735103) (lf 1022435875957178438) (lf 90117)) (node (lf 55528894341157) (lf 837769595174993974) (lf 8560280130087163756576) (lf 55528894341157)) (node (lf 103366442483872) (lf 11677630510) (lf 103366442483872) (lf 103366442483872)) (node (lf 1843407) (lf 1117010363385823316) (lf 1843407) (lf 1843407))) (node (node (lf 1646761) (lf 3211569) (lf 747674508118507532) (lf 1646761)) (node (lf 11745452171) (lf 1117005966212005966) (lf 990900775847247934) (lf 11745452171)) (node (lf 14564270279) (lf 1144013269855010868) (lf 14564270279) (lf 14564270279)) (node (lf 131407143297191) (lf 126458870415456) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 3342681) (lf 7674539170375017906196) (lf 10134659219)) (node (lf 3691421747) (lf 1135032458745249797) (lf 3691421747) (lf 3691421747)) (node (lf 114912858317001) (lf 123157516910646) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906480301) (lf 1022407285298987028) (lf 15906480301) (lf 15906480301))) (node (node (lf 12550627475) (lf 810742494416699397) (lf 6936768487716607623190) (lf 12550627475)) (node (lf 66524279136309) (lf 8486421102795223040044) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769429) (lf 981896874993287244) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800679) (lf 124805576114212) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1335435) (lf 3514795) (lf 6493893502061884063756) (lf 1335435)) (node (lf 56628540153895) (lf 1144014369836744758) (lf 8117360117232259432486) (lf 56628540153895)) (node (lf 46734412161093) (lf 136351119769646) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332555800609) (lf 15435874388) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1155085) (lf 3277113) (lf 972854491232059404) (lf 1155085)) (node (lf 97318390292621) (lf 1106004) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980291) (lf 9371972909123995729972) (lf 13758980291) (lf 13758980291)) (node (lf 136904835915977) (lf 9372081021903331885156) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 810731505810817156) (lf 3408231) (lf 6493992585651732906004) (lf 810731505810817156)) (node (lf 1482805) (lf 17046683653) (lf 1482805) (lf 1482805)) (node (lf 5704933395) (lf 9372080996614564446262) (lf 5704933395) (lf 5704933395)) (node (lf 958563) (lf 1044959918052671508) (lf 958563) (lf 958563))) (node (node (lf 6241345549) (lf 1008900883457245228) (lf 720660606935629850) (lf 6241345549)) (node (lf 16711622809) (lf 117659287601196) (lf 16711622809) (lf 16711622809)) (node (lf 12765696388745191374922) (lf 8412724216084984234060) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2039929) (lf 1022438072832983078) (lf 2039929) (lf 2039929)))) (node (node (node (lf 188423) (lf 3162391) (lf 7969660049559096819724) (lf 188423)) (node (lf 1384489) (lf 12482723845) (lf 7305757426680649449520) (lf 1384489)) (node (lf 47834057990211) (lf 9371765743541136310324) (lf 47834057990211) (lf 47834057990211)) (node (lf 123709890896033) (lf 9371954913417183887446) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13892722831) (lf 3342661) (lf 693632412101591054) (lf 13892722831)) (node (lf 8707709974640019669132) (lf 1135024762163740677) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724082829) (lf 9297996782744185028662) (lf 114912724082829) (lf 114912724082829)) (node (lf 909355) (lf 1022407284762116108) (lf 909355) (lf 909355))) (node (node (lf 14429905047) (lf 3359091) (lf 7231952420594004721684) (lf 14429905047)) (node (lf 101716973625493) (lf 9371729710346070769708) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 1026922976333430842) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023651) (lf 1022407285701640218) (lf 2023651) (lf 2023651))) (node (node (lf 10478164998020239884300) (lf 11678031918) (lf 972862187813453850) (lf 10478164998020239884300)) (node (lf 1126002723126591642) (lf 138550008840236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 51133398294605) (lf 13825114190) (lf 51133398294605) (lf 51133398294605)) (node (lf 136905641107641) (lf 1022435875017654328) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 598041) (lf 3178789) (lf 8559982881516640485388) (lf 598041)) (node (lf 12416524453) (lf 1026932874152804428) (lf 990893079265787960) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 112162266251316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307766132901) (lf 9371954915616207143002) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 9731956877) (lf 3293521) (lf 8117504219226196017166) (lf 9731956877)) (node (lf 1071953480082866318) (lf 1035951068658057312) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12322920481182758551622) (lf 12214501430) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2056395) (lf 1022407284896333838) (lf 2056395) (lf 2056395))) (node (node (lf 14563877015) (lf 3416479) (lf 8117450179329202356244) (lf 14563877015)) (node (lf 93696104730989123407855654) (lf 9150404810258172526636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577667287) (lf 125356808634426) (lf 16577667287) (lf 16577667287)) (node (lf 8389566549) (lf 1022418281220735008) (lf 8389566549) (lf 8389566549))) (node (node (lf 1319065) (lf 981883680853491717) (lf 7969840204539308245024) (lf 1319065)) (node (lf 139100906021037) (lf 9150404811357684154414) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890977997) (lf 123159127523406) (lf 123709890977997) (lf 123709890977997)) (node (lf 2072701) (lf 1044938474623098940) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286739) (lf 8523849849) (lf 1022435876628267088) (lf 286739)) (node (lf 99517413499043) (lf 963870384741597238) (lf 8117360116132747804708) (lf 99517413499043)) (node (lf 12349472928) (lf 9150548926545760272430) (lf 12349472928) (lf 12349472928)) (node (lf 1794263) (lf 1026940568519524436) (lf 1794263) (lf 1794263))) (node (node (lf 1812045835) (lf 3375413) (lf 7231916387398939181068) (lf 1812045835)) (node (lf 1417261) (lf 117656670355540) (lf 1044949469739221054) (lf 1417261)) (node (lf 15638012101) (lf 8265123228703135580212) (lf 15638012101) (lf 15638012101)) (node (lf 9076843046387410583718) (lf 138553498501216) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10403111059) (lf 3473755) (lf 6051252713483388846100) (lf 10403111059)) (node (lf 3959873587) (lf 15435874309) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573265) (lf 125356540198966) (lf 123709085573265) (lf 123709085573265)) (node (lf 7449927727) (lf 828743701940862996) (lf 7449927727) (lf 7449927727))) (node (node (lf 14698373275) (lf 837764092583575557) (lf 8117414151631694954518) (lf 14698373275)) (node (lf 11511308765289750265880) (lf 927836086876094508) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136904298930391) (lf 1135019264605585484) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986798647) (lf 1022435873675477028) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597603) (lf 3227913) (lf 8117206980551277395980) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 927843786745823290) (lf 8560118003799113007142) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 9372062977818008420398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510288977) (lf 17046683732) (lf 6510288977) (lf 6510288977))) (node (node (lf 112711552835723) (lf 3440955) (lf 8117459182130410602508) (lf 112711552835723)) (node (lf 97318390243469) (lf 139646433132549) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698537163) (lf 136351522422836) (lf 14698537163) (lf 14698537163)) (node (lf 1117020816129425608) (lf 9372063008604333998182) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 98966248267908) (lf 3178857) (lf 7674584206371291693076) (lf 98966248267908)) (node (lf 31339638464533) (lf 1135043453861691397) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 8412634134196832010298) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 1022408384944848918) (lf 974931) (lf 974931))) (node (node (lf 6241394709) (lf 11543085061) (lf 8560009910810986151962) (lf 6241394709)) (node (lf 34638576115739) (lf 9150566939844758159404) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696388194831515674) (lf 125358016593996) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 8121131113) (lf 846773493613166640) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1237127) (lf 3293463) (lf 6936651388628737638412) (lf 1237127)) (node (lf 7046766631) (lf 1116994971095728186) (lf 8560136023695180660784) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 8264979113515059462196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 9298185951520720978006) (lf 843875) (lf 843875))) (node (node (lf 7600842263877932630150) (lf 3293511) (lf 7674566188674247294990) (lf 7600842263877932630150)) (node (lf 26941189316623) (lf 1026940568519524357) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301325) (lf 8412634131997808754742) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133264657432618) (lf 846753702403866636) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 2214797335) (lf 3506547) (lf 7231970434992514236436) (lf 2214797335)) (node (lf 9002857885867424759972) (lf 8043591158634331406380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400518164) (lf 8265105217603160948794) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056403) (lf 846761398985261082) (lf 2056403) (lf 2056403))) (node (node (lf 10805764239) (lf 1144009971790233646) (lf 8117540254620284813338) (lf 10805764239)) (node (lf 68723570860085) (lf 6715425586424339398702) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241869901) (lf 8265105228598277226574) (lf 6241869901) (lf 6241869901)) (node (lf 1121531563521802424) (lf 1044959920468590648) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1253511) (lf 3162407) (lf 6936696424625011425292) (lf 1253511)) (node (lf 15637881001) (lf 13691314252) (lf 8560262128882793775160) (lf 15637881001)) (node (lf 4899528773) (lf 8043708256622689763380) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229124) (lf 9298185953719744233562) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10805715085) (lf 3424597) (lf 6789077440436839301140) (lf 10805715085)) (node (lf 1369121227842879528) (lf 15033491552) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 114912858267791) (lf 8043744286519220420662) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941613) (lf 846754801915494414) (lf 1941613) (lf 1941613))) (node (node (lf 12416458905) (lf 3539325) (lf 8560226080294565445652) (lf 12416458905)) (node (lf 101717107859607) (lf 7600896322462261133356) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 136351925076026) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 1022424878290599968) (lf 7852433461) (lf 7852433461))) (node (node (lf 15100813457) (lf 1026919677798285317) (lf 7305793446681575456800) (lf 15100813457)) (node (lf 139100905971885) (lf 102266258800686) (lf 139100905971885) (lf 139100905971885)) (node (lf 123160135155916) (lf 9150611994532729618510) (lf 123160135155916) (lf 123160135155916)) (node (lf 114852565098911132447113276) (lf 124808529051710) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204357) (lf 211114555015264) (lf 990910671921840216) (lf 1204357)) (node (lf 125906229502117) (lf 1035927978779656246) (lf 7231970443788607258660) (lf 125906229502117)) (node (lf 13624713411) (lf 9371927869829187059758) (lf 13624713411) (lf 13624713411)) (node (lf 17114521807) (lf 1144034160575987796) (lf 17114521807) (lf 17114521807))) (node (node (lf 10403029131) (lf 3522869) (lf 846753699920838668) (lf 10403029131)) (node (lf 33538393350157) (lf 123154228576340) (lf 8117504250012521594950) (lf 33538393350157)) (node (lf 1663051) (lf 9298140896832749518900) (lf 1663051) (lf 1663051)) (node (lf 57731273498665) (lf 126459138850916) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14161240211) (lf 3514795) (lf 6936696429023057936404) (lf 14161240211)) (node (lf 12148170915) (lf 1135033558995271782) (lf 12148170915) (lf 12148170915)) (node (lf 8265082710607389065360) (lf 126456051843126) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718439) (lf 1022424877485293588) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214813717) (lf 918828890909671468) (lf 8117504223624242528278) (lf 2214813717)) (node (lf 12416639145) (lf 9150512896649229615148) (lf 12416639145) (lf 12416639145)) (node (lf 136904298930329) (lf 117661435084876) (lf 136904298930329) (lf 136904298930329)) (node (lf 16712130775) (lf 1022418281623388198) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 172037) (lf 3195149) (lf 6124985642184786214924) (lf 172037)) (node (lf 127005875314855) (lf 981886979388424197) (lf 936839987327385638) (lf 127005875314855)) (node (lf 125907840344261) (lf 819754093865517108) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305049) (lf 8265123247394833252438) (lf 15101305049) (lf 15101305049))) (node (node (lf 7527046280383705464964) (lf 3162431) (lf 8560280119092047478796) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 1008923973335646294) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 9372080995515052818484) (lf 1679437) (lf 1679437)) (node (lf 1117020816129196200) (lf 139654889193596) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 84023517546404981246148614) (lf 3309929) (lf 747678906165018644) (lf 84023517546404981246148614)) (node (lf 93091568007182266614972436) (lf 1144052852743716988) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48933972369477) (lf 7896134307331279798330) (lf 48933972369477) (lf 48933972369477)) (node (lf 679987) (lf 1022420479572934678) (lf 679987) (lf 679987))) (node (node (lf 4093812749) (lf 1116987274648551468) (lf 747682204699901978) (lf 4093812749)) (node (lf 94905178115550791936065562) (lf 123156845821996) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14698569883) (lf 136353133035596) (lf 14698569883) (lf 14698569883)) (node (lf 8120901689) (lf 1130524464560963632) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 204807) (lf 3277083) (lf 6125012663782550487052) (lf 204807)) (node (lf 3825606697) (lf 1144016568860000314) (lf 8117459201921619902512) (lf 3825606697)) (node (lf 127007486189767) (lf 9371783757939645825076) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892579) (lf 136353804124246) (lf 1892579) (lf 1892579))) (node (node (lf 3288473615) (lf 3457357) (lf 8117315068041846112270) (lf 3288473615)) (node (lf 91277957880799342247591950) (lf 14630821978) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132676) (lf 7896134305132256542774) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941707) (lf 1022431474018287628) (lf 1941707) (lf 1941707))) (node (node (lf 3825410069) (lf 3424633) (lf 8117414150532183326740) (lf 3825410069)) (node (lf 9002857885867424645268) (lf 9297969755648862617644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 47834326425623) (lf 8265123232001670463546) (lf 47834326425623) (lf 47834326425623)) (node (lf 1728691) (lf 1022431474957811738) (lf 1728691) (lf 1728691))) (node (node (lf 1269911) (lf 837768490630152197) (lf 8117306070738196004896) (lf 1269911)) (node (lf 4094074925) (lf 8264952088618760306734) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 9150548944137946316878) (lf 6510321749) (lf 6510321749)) (node (lf 1024123) (lf 891816086956720188) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1253509) (lf 3309863) (lf 7969714092754625363980) (lf 1253509)) (node (lf 3959808043) (lf 113258623828046) (lf 990895278289043516) (lf 3959808043)) (node (lf 5436416069) (lf 9150512901047276126260) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 138553095848026) (lf 1892455) (lf 1892455))) (node (node (lf 14027071633) (lf 3359063) (lf 7969669061156398088212) (lf 14027071633)) (node (lf 1369121227708629008) (lf 1144037459715145824) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 16040714439) (lf 9298122883533751631926) (lf 16040714439) (lf 16040714439)) (node (lf 8389501005) (lf 1022431474152505358) (lf 8389501005) (lf 8389501005))) (node (node (lf 1269787) (lf 3441023) (lf 6125012669280108625942) (lf 1269787)) (node (lf 828762948696850582) (lf 8264979109117012951084) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 16577650887) (lf 9372080998813587701818) (lf 16577650887) (lf 16577650887)) (node (lf 16980549861) (lf 1022438072430329888) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013838499) (lf 12080685108) (lf 7674737335355692335136) (lf 12013838499)) (node (lf 69823216705583) (lf 8412634127599762243630) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553499295948) (lf 138552290541646) (lf 138553499295948) (lf 138553499295948)) (node (lf 1139548161054703836) (lf 138003473989694) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1204359) (lf 3260675) (lf 1044959922884509788) (lf 1204359)) (node (lf 8412526040113556504708) (lf 12214919222) (lf 8117540260117842952228) (lf 8412526040113556504708)) (node (lf 8338874188302428700867) (lf 9150611976940543574062) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144037465285902542) (lf 1144037459110920276) (lf 1144037465285902542) (lf 1144037465285902542))) (node (node (lf 11476787339) (lf 3473719) (lf 7969840193544191967244) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 126452763508820) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5167996939) (lf 9298167918430513791028) (lf 5167996939) (lf 5167996939)) (node (lf 108807751456828358694338600) (lf 136354743648356) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5704458261) (lf 3457381) (lf 7674566191972782178324) (lf 5704458261)) (node (lf 12282388627) (lf 16644104312) (lf 12282388627) (lf 12282388627)) (node (lf 1008921229187940496) (lf 138550679928886) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114718383) (lf 1022435872601735188) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111373) (lf 963864887183458348) (lf 6125039693076896153626) (lf 1812111373)) (node (lf 12416622761) (lf 1116987273641623596) (lf 12416622761) (lf 12416622761)) (node (lf 1117012018962432152) (lf 8412697194487219961932) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114783927) (lf 1022424878693253158) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1220741) (lf 3260687) (lf 666609714825691148) (lf 1220741)) (node (lf 8486285992611741450374) (lf 1008908580172857402) (lf 8117504232420335550502) (lf 8486285992611741450374)) (node (lf 1026932878448541828) (lf 8486322028001467220020) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101272225) (lf 8412724221582542372950) (lf 15101272225) (lf 15101272225))) (node (node (lf 9961448974183116652550) (lf 3178821) (lf 666610814337318926) (lf 9961448974183116652550)) (node (lf 6936768500368374268044) (lf 14362386518) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344237589254090412032012) (lf 8264979114614571089974) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 893003) (lf 1022398488668962828) (lf 893003) (lf 893003))) (node (node (lf 118209782161559) (lf 3506539) (lf 7969786154746709934100) (lf 118209782161559)) (node (lf 103915996995733) (lf 783720898799976492) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972254741) (lf 9298086856935755857978) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 1022435872735952918) (lf 2007267) (lf 2007267))) (node (node (lf 10478164982626674442252) (lf 1144008872412823596) (lf 828746997992718362) (lf 10478164982626674442252)) (node (lf 1126003273486450858) (lf 126455380754476) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332555817045) (lf 9372081008709192351820) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775456441) (lf 124806918291512) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 204817) (lf 3522845) (lf 693631312589963276) (lf 204817)) (node (lf 11879653543) (lf 963882476215304197) (lf 7231970454783723536440) (lf 11879653543)) (node (lf 127008023044291) (lf 8043699249423435006004) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139018789) (lf 9372062999808240975958) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957261) (lf 3457359) (lf 8117414147233648443406) (lf 5435957261)) (node (lf 97318524477583) (lf 1117012563281772634) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 963870381587464246) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1958091) (lf 1044959917515800588) (lf 1958091) (lf 1958091))) (node (node (lf 5973155865) (lf 3187075) (lf 936830091722735636) (lf 5973155865)) (node (lf 31339772698647) (lf 819749695819005996) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419007622332438) (lf 8412724206189379584058) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131109) (lf 1044959918455324698) (lf 8121131109) (lf 8121131109))) (node (node (lf 1318945) (lf 98961684070405) (lf 8117396142730743578656) (lf 1318945)) (node (lf 12685107381) (lf 819750795330633774) (lf 12685107381) (lf 12685107381)) (node (lf 68725718556749) (lf 119860592590926) (lf 68725718556749) (lf 68725718556749)) (node (lf 2072827) (lf 972880880249536572) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384593) (lf 3506477) (lf 6936714439023520940044) (lf 1384593)) (node (lf 12550774955) (lf 13825515598) (lf 8117540273311982485564) (lf 12550774955)) (node (lf 7047094345) (lf 1026919677798547508) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563297027211302) (lf 9372081016405773746266) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1543675923) (lf 3490135) (lf 6125012668180596998164) (lf 1543675923)) (node (lf 11879686313) (lf 15301910628) (lf 11879686313) (lf 11879686313)) (node (lf 101553310987325458780586000) (lf 9298140897932261146678) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676941) (lf 1044959917650018318) (lf 15906676941) (lf 15906676941))) (node (node (lf 6107127819) (lf 3244417) (lf 8117288050842128351254) (lf 6107127819)) (node (lf 1107986675685179542) (lf 7600977387255553949740) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1777753) (lf 8265069198701746569292) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 1022413883442593828) (lf 8523817079) (lf 8523817079))) (node (node (lf 1351717) (lf 1135006070465789957) (lf 7969930276531855818784) (lf 1351717)) (node (lf 12685090993) (lf 9150512897748741242926) (lf 12685090993) (lf 12685090993)) (node (lf 1843419) (lf 1008923970718318676) (lf 1843419) (lf 1843419)) (node (lf 9335178535360133824700) (lf 1022435875822960708) (lf 9335178535360133824700) (lf 9335178535360133824700)))))) (node (node (node (node (node (lf 155659) (lf 14093884496544902529086) (lf 1022438074980466758) (lf 155659)) (node (lf 88253503491431971867082756) (lf 918834388467810358) (lf 6936723459416915230756) (lf 88253503491431971867082756)) (node (lf 12617973936) (lf 1116988373153251374) (lf 12617973936) (lf 12617973936)) (node (lf 2089185) (lf 1135024762163740756) (lf 2089185) (lf 2089185))) (node (node (lf 7379454317793767374980) (lf 3244337) (lf 8117315066942334484492) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 1117005965339246599) (lf 1044943972181000254) (lf 12550758563)) (node (lf 15638012103) (lf 8265105214304626065460) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394310) (lf 9298194964217533874272) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10403094675) (lf 3359067) (lf 7969687075554907602964) (lf 10403094675)) (node (lf 3959857203) (lf 1135032459349426276) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573325) (lf 9298167919530025418806) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 1022408384810631188) (lf 1957999) (lf 1957999))) (node (node (lf 14698111123) (lf 810742499852582956) (lf 6936804516513626652694) (lf 14698111123)) (node (lf 66524279119897) (lf 112161729380396) (lf 66524279119897) (lf 66524279119897)) (node (lf 103971162662587912732344344) (lf 1008918473160163404) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800663) (lf 1022424878559035428) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1597579) (lf 3383707) (lf 6936615359831718608908) (lf 1597579)) (node (lf 56628540203047) (lf 1144014369970962486) (lf 8560081975002093977638) (lf 56628540203047)) (node (lf 55531042054213) (lf 138550143057966) (lf 55531042054213) (lf 55531042054213)) (node (lf 6510321745) (lf 1144040757645852756) (lf 6510321745) (lf 6510321745))) (node (node (lf 5167521805) (lf 3309881) (lf 990868890009976844) (lf 5167521805)) (node (lf 95119232770189) (lf 136347495596037) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698520779) (lf 126455917625396) (lf 14698520779) (lf 14698520779)) (node (lf 136904835915945) (lf 136354877866086) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83572884127876) (lf 3424615) (lf 6936714443421567451156) (lf 83572884127876)) (node (lf 31339638579221) (lf 17046741118) (lf 31339638579221) (lf 31339638579221)) (node (lf 6107619411) (lf 918836584202731578) (lf 6107619411) (lf 6107619411)) (node (lf 958547) (lf 1022401787874983958) (lf 958547) (lf 958547))) (node (node (lf 6241624091) (lf 1008900883591462956) (lf 7674566195271317061658) (lf 6241624091)) (node (lf 9150418326558640242840) (lf 9371909854331165917228) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12765696388745191374874) (lf 123158993305676) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8121147481) (lf 1130524463889874982) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 319495) (lf 3211543) (lf 8117234002149041668108) (lf 319495)) (node (lf 2751782949) (lf 12483338298) (lf 7674692308155511570480) (lf 2751782949)) (node (lf 56630687948871) (lf 7527109350565335220276) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709622460577) (lf 8486529212276024311894) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 113811198713999) (lf 3162439) (lf 8117261024846317568014) (lf 113811198713999)) (node (lf 8707709976289488437388) (lf 1144031962022789206) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 9371783759039157452854) (lf 121509793849485) (lf 121509793849485)) (node (lf 811083) (lf 1022408384273760268) (lf 811083) (lf 811083))) (node (node (lf 7896026202252887867526) (lf 3391859) (lf 7969822183543728963604) (lf 7896026202252887867526)) (node (lf 134702591025301) (lf 6862999537914772619308) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 12482936890) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023635) (lf 1022408385213284378) (lf 2023635) (lf 2023635))) (node (node (lf 10805797015) (lf 11678048302) (lf 990876586591371290) (lf 10805797015)) (node (lf 1548349) (lf 139649520484396) (lf 1548349) (lf 1548349)) (node (lf 68725718605909) (lf 1117005965339295822) (lf 68725718605909) (lf 68725718605909)) (node (lf 136904835801273) (lf 990893079735795768) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 598057) (lf 3195173) (lf 6125039685380314759180) (lf 598057)) (node (lf 15637749925) (lf 1035940073407561804) (lf 8117504242315940200504) (lf 15637749925)) (node (lf 8486466157489772093574) (lf 9371864822732938641460) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 134705812644005) (lf 8486529214475047567450) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10805715087) (lf 3342673) (lf 8117540248023215046670) (lf 10805715087)) (node (lf 1071953480082833550) (lf 15033171973) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12322920480632667160590) (lf 1116992771199762486) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056363) (lf 1022408384407977998) (lf 2056363) (lf 2056363))) (node (node (lf 10805780629) (lf 3441021) (lf 8117459186528457113620) (lf 10805780629)) (node (lf 93696104730989123407855638) (lf 9297978762848117375020) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384919) (lf 9298185936127558189114) (lf 14564384919) (lf 14564384919)) (node (lf 8389566517) (lf 846764697520144416) (lf 8389566517) (lf 8389566517))) (node (node (lf 1319057) (lf 981883683739484212) (lf 8117414157129253093408) (lf 1319057)) (node (lf 12685058221) (lf 9297978763947629002798) (lf 12685058221) (lf 12685058221)) (node (lf 139103322218715) (lf 9298167932724164952142) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389566557) (lf 1044959920737026108) (lf 8389566557) (lf 8389566557))))) (node (node (node (node (lf 548883) (lf 8523849825) (lf 990906273875329104) (lf 548883)) (node (lf 99517413531813) (lf 981884783251111990) (lf 7231952429390097743908) (lf 99517413531813)) (node (lf 103366442483872) (lf 9371909855430677545006) (lf 103366442483872) (lf 103366442483872)) (node (lf 17114554575) (lf 14630469716) (lf 17114554575) (lf 17114554575))) (node (node (lf 5033271307) (lf 3424565) (lf 8117360102938608271372) (lf 5033271307)) (node (lf 33538124898341) (lf 119852807913477) (lf 990910671452045374) (lf 33538124898341)) (node (lf 14564335817) (lf 8412697181293080428596) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 139653010145376) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013723795) (lf 3490139) (lf 6125039689778361270292) (lf 12013723795)) (node (lf 3959840803) (lf 15436128358) (lf 3959840803) (lf 3959840803)) (node (lf 123709085556937) (lf 9150611981338590085174) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523735119) (lf 1022418280415428628) (lf 8523735119) (lf 8523735119))) (node (node (lf 120409073868947) (lf 837764097616855084) (lf 972859988790198294) (lf 120409073868947)) (node (lf 11511308765289616048152) (lf 7896134299634698403884) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043081) (lf 1144026463994544204) (lf 136903762043081) (lf 136903762043081)) (node (lf 7986667575) (lf 1022438072698765348) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 7158066364012550996100) (lf 3260681) (lf 5682263784414951669772) (lf 7158066364012550996100)) (node (lf 88859811120685952419553286) (lf 102260219002885) (lf 846767993571999782) (lf 88859811120685952419553286)) (node (lf 97926681115941660810297348) (lf 9372080992216517935150) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332287299617) (lf 1135043453861691476) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 112711552868493) (lf 3473723) (lf 7969930265536739541004) (lf 112711552868493)) (node (lf 130304007577765) (lf 139646903238740) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893197963) (lf 138550545711156) (lf 13893197963) (lf 13893197963)) (node (lf 1117020816129425576) (lf 9372081023002843512934) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1237015) (lf 3211625) (lf 7969732111551181389844) (lf 1237015)) (node (lf 33538661720085) (lf 1135043454465704056) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569923) (lf 112162668904506) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 1022413882503069718) (lf 974899) (lf 974899))) (node (node (lf 4093911053) (lf 11543814188) (lf 6936714446720102334490) (lf 4093911053)) (node (lf 94905178124558541550665770) (lf 9298140892434703007788) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853203) (lf 9298185946023162839116) (lf 14832853203) (lf 14832853203)) (node (lf 8121131097) (lf 1022424879364341808) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 1368199) (lf 3326231) (lf 8117243009348296425484) (lf 1368199)) (node (lf 3288670245) (lf 1135009369000722437) (lf 972874282441359408) (lf 3288670245)) (node (lf 98531217821735768226848774) (lf 8412553066105004310580) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811075) (lf 9371972927815693402198) (lf 811075) (lf 811075))) (node (node (lf 1187857) (lf 3342663) (lf 8117288046444081840142) (lf 1187857)) (node (lf 34637904994319) (lf 1026940570734198874) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323533) (lf 8486421108292781178934) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 1022420478901846028) (lf 1958125) (lf 1958125))) (node (node (lf 3825410071) (lf 3539315) (lf 7305757411287486660628) (lf 3825410071)) (node (lf 9002857885867424759956) (lf 8264952087519248678956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 117660227125306) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 1022420479841370138) (lf 2056371) (lf 2056371))) (node (node (lf 1319063) (lf 1144009971924451374) (lf 8560280126788628873242) (lf 1319063)) (node (lf 4094124077) (lf 6862999539014284247086) (lf 4094124077) (lf 4094124077)) (node (lf 8389369947) (lf 8412679181188222074958) (lf 8389369947) (lf 8389369947)) (node (lf 9187586568371679461560) (lf 103360737296444) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1384583) (lf 3211559) (lf 720652910354235404) (lf 1384583)) (node (lf 1400875) (lf 1117004865827602437) (lf 8560280143281303289912) (lf 1400875)) (node (lf 5436416071) (lf 8265069185507607035956) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229092) (lf 126458467762266) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 11879456909) (lf 3473749) (lf 6936651393026784149524) (lf 11879456909)) (node (lf 11215841098488869093392) (lf 1135030259721961477) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040730831) (lf 8486466144289054965814) (lf 16040730831) (lf 16040730831)) (node (lf 8389501029) (lf 1022420479036063758) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563942553) (lf 3359103) (lf 8117540251321749930004) (lf 14563942553)) (node (lf 135802102669479) (lf 837764094328520748) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134471) (lf 138550948364346) (lf 14430134471) (lf 14430134471)) (node (lf 16980582645) (lf 1022425977802244128) (lf 16980582645) (lf 16980582645))) (node (node (lf 2617548835) (lf 1026919680013271092) (lf 7674728328156437577760) (lf 2617548835)) (node (lf 1135011022429913260) (lf 9150422825756193669166) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 138553499295962) (lf 126457662455886) (lf 138553499295962) (lf 138553499295962)) (node (lf 139104664527037) (lf 124809065988158) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1022438076188426328) (lf 1335429)) (node (lf 6641602578041397330052) (lf 1035927978913873974) (lf 7969840206738331500580) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 123156980039726) (lf 14161584323) (lf 14161584323)) (node (lf 1761487) (lf 1026943867054456916) (lf 1761487) (lf 1761487))) (node (node (lf 11476770955) (lf 3359031) (lf 7231970430594467725324) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 123154362794068) (lf 8117540278809540624454) (lf 90671650296583557193433100)) (node (lf 5302231115) (lf 9371927873127721943092) (lf 5302231115) (lf 5302231115)) (node (lf 66527500738633) (lf 9150621013826612281444) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7748434236364146507923) (lf 3375461) (lf 720657308400746516) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 1144040758115811430) (lf 12148170899) (lf 12148170899)) (node (lf 941365585509941392) (lf 9150620988537844842550) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16040911055) (lf 1022425976996937748) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214813709) (lf 94563637493765) (lf 8560226081394077073430) (lf 2214813709)) (node (lf 12416639129) (lf 9371873825534146887724) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454570696) (lf 9150548943038434689100) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16712130743) (lf 846767996055027750) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 303109) (lf 3162383) (lf 6493920523659648335884) (lf 303109)) (node (lf 127005875298467) (lf 981886982274367546) (lf 972868784883220518) (lf 127005875298467)) (node (lf 918844288368394372) (lf 8043600170231632674868) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101305041) (lf 119861129461846) (lf 15101305041) (lf 15101305041))) (node (node (lf 918828891447050372) (lf 3309887) (lf 5903624714399380570126) (lf 918828891447050372)) (node (lf 103915460010125) (lf 1026938371710943318) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 7527109351664846848054) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020815994978472) (lf 9372081032898448162936) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 10256777044238889312262) (lf 3342697) (lf 8117315071340380995604) (lf 10256777044238889312262)) (node (lf 93091568025196665124454420) (lf 6715398563727063498796) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 46734814781461) (lf 8043708259921224646714) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395718072385586) (lf 1022424877619511318) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6241296397) (lf 1135001673023848492) (lf 6936768489915630878746) (lf 6241296397)) (node (lf 94905178124557991190806554) (lf 9298167914032467279916) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14698504347) (lf 138552156323916) (lf 14698504347) (lf 14698504347)) (node (lf 66527500640313) (lf 1044959919931719728) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 139269) (lf 3375389) (lf 6493947545257412608012) (lf 139269)) (node (lf 7046832169) (lf 1144016568994218042) (lf 8117504237917893689392) (lf 7046832169)) (node (lf 127008023060679) (lf 7600977391653600460852) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859779) (lf 138552827412566) (lf 1859779) (lf 1859779))) (node (node (lf 5435957263) (lf 3490125) (lf 6936768483318561112078) (lf 5435957263)) (node (lf 91277957943849737030778894) (lf 14630469639) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8117504253868195217548) (lf 113261912113206) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941675) (lf 1022435872064864268) (lf 1941675) (lf 1941675))) (node (node (lf 5972893717) (lf 3449251) (lf 8560136008302017871892) (lf 5972893717)) (node (lf 1499191) (lf 9371756731943835041836) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788998) (lf 119859250413626) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9224480056518695862450) (lf 1022435873004388378) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269903) (lf 837768495663366196) (lf 6936723457217891975200) (lf 1269903)) (node (lf 68723570810925) (lf 98967723868206) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057741) (lf 9371909873022863589454) (lf 68725987057741) (lf 68725987057741)) (node (lf 1040507) (lf 1022425979681292348) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384581) (lf 3375405) (lf 8117288045344570212364) (lf 1384581)) (node (lf 3959775243) (lf 1008919575289135182) (lf 7969876248729490063420) (lf 3959775243)) (node (lf 5973286981) (lf 9371873829932193398836) (lf 5973286981) (lf 5973286981)) (node (lf 57731273252903) (lf 139652607492186) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14027202705) (lf 3408215) (lf 8117243013746342936596) (lf 14027202705)) (node (lf 11879702701) (lf 1035953267547095140) (lf 11879702701) (lf 11879702701)) (node (lf 13893165199) (lf 8265123229802647207990) (lf 13893165199) (lf 13893165199)) (node (lf 8389500973) (lf 1022435872199081998) (lf 8389500973) (lf 8389500973))) (node (node (lf 3959644179) (lf 3473791) (lf 6789095455934860443670) (lf 3959644179)) (node (lf 1107986675685277862) (lf 102266124582956) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14430036119) (lf 927853679062138956) (lf 14430036119) (lf 14430036119)) (node (lf 16980549813) (lf 1130524463487221792) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476983971) (lf 12080701492) (lf 7969885240535582031904) (lf 11476983971)) (node (lf 69823216672815) (lf 112161863598126) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101288663) (lf 139651802185806) (lf 15101288663) (lf 15101288663)) (node (lf 1139548161054703804) (lf 127558583386174) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1335431) (lf 3293443) (lf 5903597691702104670220) (lf 1335431)) (node (lf 8412526040113757855876) (lf 1116992771199516677) (lf 8560280132286187012132) (lf 8412526040113757855876)) (node (lf 1613893) (lf 9371972905825460846638) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 15301640276) (lf 1843297) (lf 1843297))) (node (node (lf 11476885643) (lf 3506487) (lf 8117414146134136815628) (lf 11476885643)) (node (lf 90673421238059478307602444) (lf 688133) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107553867) (lf 9371954894725486215220) (lf 6107553867) (lf 6107553867)) (node (lf 13282196222757367775272) (lf 138553766936676) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 46732801155093) (lf 3506533) (lf 7969714097152671875092) (lf 46732801155093)) (node (lf 12550824099) (lf 16912449541) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 139650191573046) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 990873288526495764) (lf 16040714415) (lf 16040714415))) (node (node (lf 4093861909) (lf 981879282806915077) (lf 6493974574551758274586) (lf 4093861909)) (node (lf 12416622745) (lf 1135001672419541036) (lf 12416622745) (lf 12416622745)) (node (lf 9150593986187843141784) (lf 119860458373196) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16577781975) (lf 1022425978204897318) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1351813) (lf 3293455) (lf 7231790286609372577804) (lf 1351813)) (node (lf 8486322021408760414342) (lf 1026922976333217797) (lf 8117396151526836600880) (lf 8486322021408760414342)) (node (lf 1026932878649892996) (lf 100067638165556) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15101206689) (lf 8486511197877514797142) (lf 15101206689) (lf 15101206689))) (node (node (lf 9961593089371192508422) (lf 3195205) (lf 8117234003248553295886) (lf 9961593089371192508422)) (node (lf 8707709976289488486564) (lf 14362402902) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947084) (lf 8412553067204515938358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 892971) (lf 1022399588180606988) (lf 892971) (lf 892971))) (node (node (lf 12282159251) (lf 3539307) (lf 8117360107336654782484) (lf 12282159251)) (node (lf 99517816152213) (lf 8264925065921484406828) (lf 99517816152213) (lf 99517816152213)) (node (lf 51132995510293) (lf 9371873833230728282170) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007251) (lf 1022438071759241238) (lf 2007251) (lf 2007251))) (node (node (lf 10478164998020239933460) (lf 837765192095219717) (lf 8117396139432208695322) (lf 10478164998020239933460)) (node (lf 1126003273486450842) (lf 9298194935630231552044) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332555817037) (lf 963883575726997582) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775325369) (lf 1022424879901212728) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 335889) (lf 3178785) (lf 7674539165976971395084) (lf 335889)) (node (lf 12416524455) (lf 981896874993221637) (lf 8117414170323392626744) (lf 12416524455)) (node (lf 127008023109831) (lf 8265060178308352278580) (lf 127008023109831) (lf 127008023109831)) (node (lf 107598678076773038304280644) (lf 9372081014206750490710) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3288604689) (lf 3178833) (lf 972855590743687182) (lf 3288604689)) (node (lf 131403519221927) (lf 1135026961187028997) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 1008906378532257846) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958059) (lf 1022398488803180558) (lf 1958059) (lf 1958059))) (node (node (lf 10268893333) (lf 3219847) (lf 972858889278570516) (lf 10268893333)) (node (lf 34638307680279) (lf 8043600165833586163756) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564384979) (lf 123157785346106) (lf 14564384979) (lf 14564384979)) (node (lf 8121131093) (lf 1022407286104293408) (lf 8121131093) (lf 8121131093))) (node (node (lf 6509830169) (lf 98964972666932) (lf 846764695037116448) (lf 6509830169)) (node (lf 12685107373) (lf 8264961095818015064110) (lf 12685107373) (lf 12685107373)) (node (lf 6241820749) (lf 9150566958536455831630) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 1022435875286089788) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646737) (lf 3522861) (lf 7231862344203410636812) (lf 1646737)) (node (lf 11611234443) (lf 13825064967) (lf 8560280145480326545468) (lf 11611234443)) (node (lf 7047159881) (lf 12080283700) (lf 7047159881) (lf 7047159881)) (node (lf 131407277777063) (lf 125359358771296) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812111379) (lf 3178841) (lf 6493947549655459119124) (lf 1812111379)) (node (lf 11879686289) (lf 15301927012) (lf 11879686289) (lf 11879686289)) (node (lf 12396576851988690042896) (lf 9371927874227233570870) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906676909) (lf 1022399588717477908) (lf 15906676909) (lf 15906676909))) (node (node (lf 6107389979) (lf 1105925) (lf 6936714444521079078934) (lf 6107389979)) (node (lf 1107986125593821334) (lf 918828887621337132) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332287348821) (lf 113263388508236) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147495) (lf 1022418281489170468) (lf 8121147495) (lf 8121147495))) (node (node (lf 29140078338083) (lf 1135006071070359604) (lf 8117504229121800667168) (lf 29140078338083)) (node (lf 12685090977) (lf 9298086850338686091310) (lf 12685090977) (lf 12685090977)) (node (lf 15101255887) (lf 1026938369496236116) (lf 15101255887) (lf 15101255887)) (node (lf 2089087) (lf 1022438074846249028) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 286731) (lf 17114783983) (lf 1044959921408114758) (lf 286731)) (node (lf 88255274378863047984037892) (lf 927841587722567734) (lf 8560036937906308562980) (lf 88255274378863047984037892)) (node (lf 12617973920) (lf 1144009971320127534) (lf 12617973920) (lf 12617973920)) (node (lf 14698602703) (lf 1144031961552699476) (lf 14698602703) (lf 14698602703))) (node (node (lf 1138699) (lf 3309873) (lf 6936768482219049484300) (lf 1138699)) (node (lf 12550758539) (lf 1144027564110495822) (lf 972891874627551294) (lf 12550758539)) (node (lf 14027399365) (lf 117659824472116) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266394278) (lf 9371981940512506298464) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 12013707411) (lf 3391835) (lf 8117261028144852451348) (lf 12013707411)) (node (lf 3557187619) (lf 1144039658604183652) (lf 3557187619) (lf 3557187619)) (node (lf 114912858316945) (lf 9371954895824997842998) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523735143) (lf 747678910258659348) (lf 8523735143) (lf 8523735143))) (node (node (lf 12550627467) (lf 819749699107340332) (lf 8117396137233185439766) (lf 12550627467)) (node (lf 11511025036863824265240) (lf 9298077842039919706156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048106303450790821912) (lf 1026932871938080844) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523800631) (lf 1022425978070679588) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1335443) (lf 3178761) (lf 639588117061419020) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 918836583665713157) (lf 6936804525309719674918) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 139649654702126) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332555735073) (lf 16643981396) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 5167751181) (lf 3359035) (lf 7674728317161321299980) (lf 5167751181)) (node (lf 103915460059277) (lf 136348368306260) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 9298194940028278063156) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 138553901154406) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 810731505810817156) (lf 3457383) (lf 738671706910261268) (lf 810731505810817156)) (node (lf 33538930286629) (lf 17046683655) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698602707) (lf 8043699252721969889338) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 1022405086409916438) (lf 958515) (lf 958515))) (node (node (lf 2214764557) (lf 1026915279751708677) (lf 7969714100451206758426) (lf 2214764557)) (node (lf 1531963) (lf 8265123224305089069100) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191309338) (lf 9298167931624653324364) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 8121147449) (lf 1044959919260631078) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 581639) (lf 3227927) (lf 8559955859918876213260) (lf 581639)) (node (lf 3288670247) (lf 12483354682) (lf 7969840213335401267248) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 837768492375031860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013430876934635680) (lf 125358687682646) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 11745222795) (lf 3211591) (lf 6493974567954688507918) (lf 11745222795)) (node (lf 1433647) (lf 1008926172224684122) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 918834385179476022) (lf 121510062301381) (lf 121510062301381)) (node (lf 811051) (lf 1022413881831981068) (lf 811051) (lf 811051))) (node (node (lf 1253401) (lf 3424627) (lf 8117396136133673811988) (lf 1253401)) (node (lf 103915996881045) (lf 7527082324569524437036) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974708232082422267924) (lf 1135009369000935482) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023603) (lf 1022413882771505178) (lf 2023603) (lf 2023603))) (node (node (lf 10805797007) (lf 1116988373152940037) (lf 8117450182627737239578) (lf 10805797007)) (node (lf 33539064504365) (lf 9372062976718496792620) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241869909) (lf 1144027563506171982) (lf 6241869909) (lf 6241869909)) (node (lf 1121531563521933528) (lf 1022438074040942648) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 79791760605869320014184452) (lf 3309861) (lf 6493974566855176880140) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 13690830853) (lf 8560226100085774745656) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 927840484922605620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474179749) (lf 125358956118106) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456911) (lf 3375445) (lf 5903633724897170210836) (lf 11879456911)) (node (lf 1071952929991475342) (lf 15033475168) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027448523) (lf 1135007169977679926) (lf 14027448523) (lf 14027448523)) (node (lf 1663147) (lf 1022413881966198798) (lf 1663147) (lf 1663147))) (node (node (lf 12416393365) (lf 3473789) (lf 7969930269934786052116) (lf 12416393365)) (node (lf 93696104730988573316399126) (lf 9371765739143089799212) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804250415303) (lf 9371972912422530613306) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852564565) (lf 1022420480244023328) (lf 7852564565) (lf 7852564565))) (node (node (lf 1843361) (lf 1008905279020367877) (lf 936836688792502304) (lf 1843361)) (node (lf 16980091061) (lf 8264979110216524578862) (lf 16980091061) (lf 16980091061)) (node (lf 139103053766861) (lf 9371954909019137376334) (lf 139103053766861) (lf 139103053766861)) (node (lf 8389500989) (lf 124807723647038) (lf 8389500989) (lf 8389500989))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523817057) (lf 1022438075651555408) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 1008906381149601846) (lf 8117396144929766834212) (lf 125905692598437)) (node (lf 4765294659) (lf 119858445107246) (lf 4765294659) (lf 4765294659)) (node (lf 1794255) (lf 1117012562409111636) (lf 1794255) (lf 1794255))) (node (node (lf 1812062219) (lf 3473717) (lf 828739301411323916) (lf 1812062219)) (node (lf 33538393350181) (lf 119855693643860) (lf 1044953867785797694) (lf 33538393350181)) (node (lf 15638077641) (lf 119858847760436) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 9372063005305799114848) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3539291) (lf 6493974571253223391252) (lf 14161207443)) (node (lf 12282405043) (lf 15436144742) (lf 12282405043) (lf 12282405043)) (node (lf 123709085556881) (lf 9298185933928534933558) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523735087) (lf 846758100450377748) (lf 8523735087) (lf 8523735087))) (node (node (lf 120409073868939) (lf 837764097751072812) (lf 990874387568115734) (lf 120409073868939)) (node (lf 12416639157) (lf 8043708252224643252268) (lf 12416639157) (lf 12416639157)) (node (lf 136903762043033) (lf 8043744298613848326220) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114800375) (lf 1044959919126413348) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1089541) (lf 3293449) (lf 5903624713299868942348) (lf 1089541)) (node (lf 127004935774371) (lf 102263507550266) (lf 8117414160427787976742) (lf 127004935774371)) (node (lf 112713432342723) (lf 6863008549512073887796) (lf 112713432342723) (lf 112713432342723)) (node (lf 6510288929) (lf 1144050653250650196) (lf 6510288929) (lf 6510288929))) (node (node (lf 774698310208405636) (lf 3506491) (lf 8117504218126684389388) (lf 774698310208405636)) (node (lf 103915728511117) (lf 981902372551442437) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504387) (lf 139650057355316) (lf 14698504387) (lf 14698504387)) (node (lf 1049465172316979368) (lf 138555109113976) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10256632912558071889926) (lf 3228009) (lf 8117306064141126238228) (lf 10256632912558071889926)) (node (lf 93091568025198314593337380) (lf 1144050653250650117) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14698569875) (lf 9371864826031473524794) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 1022418280549646358) (lf 811091) (lf 811091))) (node (node (lf 6241394701) (lf 1116987273641295877) (lf 8117306067439661121562) (lf 6241394701)) (node (lf 94905178124558541550665754) (lf 9371927868729675431980) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853195) (lf 9371972922318135263308) (lf 14832853195) (lf 14832853195)) (node (lf 8121032793) (lf 1022431476434206768) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1630343) (lf 3195163) (lf 5903651734897633214476) (lf 1630343)) (node (lf 3825541157) (lf 1135009369605242938) (lf 990888681219276848) (lf 3825541157)) (node (lf 118210990497987) (lf 102266661453876) (lf 118210990497987) (lf 118210990497987)) (node (lf 811043) (lf 126458199326806) (lf 811043) (lf 811043))) (node (node (lf 1140973581) (lf 3375437) (lf 6936714440123032567822) (lf 1140973581)) (node (lf 34637770711055) (lf 1035947769988956250) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 112162400469046) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941731) (lf 1022424876948422668) (lf 1941731) (lf 1941731))) (node (node (lf 5972893719) (lf 3252619) (lf 7674692292762348781588) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 98967589650476) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587207) (lf 9298122885732774887482) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859795) (lf 1022424877887946778) (lf 1859795) (lf 1859795))) (node (node (lf 1319055) (lf 819754091852234757) (lf 6936714450018637217824) (lf 1319055)) (node (lf 68723570860077) (lf 7527082325669036064814) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555767885) (lf 8486466157483194499150) (lf 53332555767885) (lf 53332555767885)) (node (lf 1121531562716496056) (lf 882808887701962812) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1646727) (lf 3227943) (lf 7231844329804901122060) (lf 1646727)) (node (lf 3154485291) (lf 1117004866700378188) (lf 882808885621538876) (lf 3154485291)) (node (lf 5973286983) (lf 8412643138097551884340) (lf 5973286983) (lf 5973286983)) (node (lf 9003056068993060733092) (lf 9371981937213971415130) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14026940557) (lf 3490133) (lf 675621312126959636) (lf 14026940557)) (node (lf 1369121227842879504) (lf 1135030260460388448) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027448463) (lf 117659958689846) (lf 14027448463) (lf 14027448463)) (node (lf 7315693645) (lf 1022424877082640398) (lf 7315693645) (lf 7315693645))) (node (node (lf 14564139161) (lf 3383707) (lf 8560280123490093989908) (lf 14564139161)) (node (lf 135802102669463) (lf 7896044227642150830124) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134423) (lf 139650460008506) (lf 14430134423) (lf 14430134423)) (node (lf 16712114405) (lf 1022431475360464928) (lf 16712114405) (lf 16712114405))) (node (node (lf 11208532131) (lf 1035926879268028468) (lf 8117450185926272122912) (lf 11208532131)) (node (lf 34638576148527) (lf 9297996778346138517550) (lf 34638576148527) (lf 34638576148527)) (node (lf 1135030266232520908) (lf 9150621001731984375886) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139104664395965) (lf 120952923586622) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 1130524467245318232) (lf 1597573)) (node (lf 8412490009117514285188) (lf 12214255621) (lf 8117450188125295378468) (lf 8412490009117514285188)) (node (lf 13624729795) (lf 9298167915131978907694) (lf 13624729795) (lf 13624729795)) (node (lf 2089175) (lf 15033172052) (lf 2089175) (lf 2089175))) (node (node (lf 13624254603) (lf 3408183) (lf 7305757406889440149516) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 125351037140997) (lf 8117540284307098763344) (lf 90673421238059478307651620)) (node (lf 5167996995) (lf 8486511179185817124916) (lf 5167996995) (lf 5167996995)) (node (lf 66527500738601) (lf 9298194966416557129828) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1220629) (lf 3391845) (lf 7231844334202947633172) (lf 1220629)) (node (lf 12550856883) (lf 1144040758250029158) (lf 12550856883) (lf 12550856883)) (node (lf 1008921229322190992) (lf 9371981917422762115126) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16040911023) (lf 1022431474555158548) (lf 16040911023) (lf 16040911023))) (node (node (lf 4093911067) (lf 94566926155820) (lf 8117540252421261557782) (lf 4093911067)) (node (lf 16711622839) (lf 981879282807242796) (lf 16711622839) (lf 16711622839)) (node (lf 1008925627905540248) (lf 9371909871923351961676) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783975) (lf 1022420480646676518) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 565253) (lf 3211535) (lf 6789068428839538032652) (lf 565253)) (node (lf 127005875364007) (lf 1008908577555300357) (lf 990883183661137958) (lf 127005875364007)) (node (lf 8412634141899923931268) (lf 8264961099116549947444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101304993) (lf 9150566962934502342742) (lf 15101304993) (lf 15101304993))) (node (node (lf 918828891648401540) (lf 3350935) (lf 6051198666989325418510) (lf 918828891648401540)) (node (lf 130303739076749) (lf 1026938371845161046) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132458639373) (lf 837769591886659638) (lf 51132458639373) (lf 51132458639373)) (node (lf 893027) (lf 138001326563388) (lf 893027) (lf 893027))) (node (node (lf 12282175639) (lf 3359083) (lf 6936768486617095995412) (lf 12282175639)) (node (lf 93091568025198314593222676) (lf 6862972516317008347180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51133264076869) (lf 113262180548666) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023669) (lf 1022425977131155478) (lf 2023669) (lf 2023669))) (node (node (lf 6241624085) (lf 1135001673158066220) (lf 792718200973688858) (lf 6241624085)) (node (lf 103916399648939) (lf 9371954890327439704108) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224362949183415074970) (lf 139651667968076) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 113643491687329514818043960) (lf 846777891659677752) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 204805) (lf 3440925) (lf 6789095450437302304780) (lf 204805)) (node (lf 7046897705) (lf 112155823800325) (lf 8117540266714912718896) (lf 7046897705)) (node (lf 118211393151171) (lf 918833285667848244) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859747) (lf 139652339056726) (lf 1859747) (lf 1859747))) (node (node (lf 2214731789) (lf 3408207) (lf 8117360104038119899150) (lf 2214731789)) (node (lf 97318524510375) (lf 14630838362) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707800064226900869260) (lf 9150512902146787754038) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 1022438071088152588) (lf 1958115) (lf 1958115))) (node (node (lf 3825475609) (lf 3473785) (lf 882786895388983316) (lf 3825475609)) (node (lf 34638441930791) (lf 6863008545114027376684) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788950) (lf 9298140900131284402234) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2007157) (lf 1022438072027676698) (lf 2007157) (lf 2007157))) (node (node (lf 1237135) (lf 918833285130780677) (lf 8117315077937450762272) (lf 1237135)) (node (lf 8389107765) (lf 9150395804158429397038) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 8412697195586731589710) (lf 6510321741) (lf 6510321741)) (node (lf 1007707) (lf 936852083230507068) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646725) (lf 3440941) (lf 8560009903114404757516) (lf 1646725)) (node (lf 11745468587) (lf 1026933971449659397) (lf 8117459208518689669180) (lf 11745468587)) (node (lf 7047028805) (lf 981883680853753908) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798918) (lf 9298276025712291807322) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7674638256168252850316) (lf 3424599) (lf 5903651739295679725588) (lf 7674638256168252850316)) (node (lf 11879702697) (lf 1035953267681312868) (lf 11879702697) (lf 11879702697)) (node (lf 8781587041621250719886) (lf 119858981978166) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7315497005) (lf 1022438071222370318) (lf 7315497005) (lf 7315497005))) (node (node (lf 6107127827) (lf 3506559) (lf 6789122477532624715798) (lf 6107127827)) (node (lf 1107986675685277846) (lf 9297996777246626889772) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 135804116066455) (lf 7896134317226884448332) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 1044959918857977888) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013854883) (lf 1116991671687872517) (lf 8117459193125526880288) (lf 12013854883)) (node (lf 1432179320012849198) (lf 9371864819434403758126) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15101288655) (lf 9372062995410194464846) (lf 15101288655) (lf 15101288655)) (node (lf 1139548161054572732) (lf 1022425980218163268) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 6051171644292049518604) (lf 1597575)) (node (lf 1368103) (lf 1116992772072472630) (lf 6789194543922755797030) (lf 1368103)) (node (lf 55530505150531) (lf 126455514972206) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332555800657) (lf 1135032458745249876) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 13624369291) (lf 3178809) (lf 8560136003903971360780) (lf 13624369291)) (node (lf 97318390292645) (lf 1089620) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107521091) (lf 125356405981236) (lf 6107521091) (lf 6107521091)) (node (lf 13282196222757233557544) (lf 139653278580836) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 5704687637) (lf 3539301) (lf 8117288049742616723476) (lf 5704687637)) (node (lf 12550824083) (lf 16912523388) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 9298276005921082507318) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712428351662) (lf 1022438071625023508) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 6241345557) (lf 981879285692973100) (lf 6789122479731647971354) (lf 6241345557)) (node (lf 16711622837) (lf 1144008871808499756) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454455960) (lf 9298140910026889052236) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16577781943) (lf 1022431475763118118) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1613957) (lf 3326223) (lf 7305577262904345001996) (lf 1613957)) (node (lf 8486322024707362447494) (lf 1026922978548154426) (lf 8560118009296671146032) (lf 8486322024707362447494)) (node (lf 1630279) (lf 9150404814656219037748) (lf 1630279) (lf 1630279)) (node (lf 123709890961617) (lf 123159664394326) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 9961593105863934074886) (lf 3260741) (lf 7305586271203111387150) (lf 9961593105863934074886)) (node (lf 8707655931444491223180) (lf 1117010363385823237) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939107644646129676) (lf 102266795671606) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 909411) (lf 1022401787203895308) (lf 909411) (lf 909411))) (node (node (lf 14429642899) (lf 3285391) (lf 6936804515414115024916) (lf 14429642899)) (node (lf 103916265447589) (lf 9150368781461153497132) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135043605) (lf 963872580610719802) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007219) (lf 1044959918186889238) (lf 2007219) (lf 2007219))) (node (node (lf 10478164998020239933452) (lf 1008901983103090734) (lf 846761396502233114) (lf 10478164998020239933452)) (node (lf 1126003273486385306) (lf 9371981911925203976236) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 68725987057755) (lf 981897974504915022) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641238745) (lf 1022425979412856888) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 598033) (lf 3244321) (lf 7969687071156861091852) (lf 598033)) (node (lf 15637749927) (lf 1008918473160097797) (lf 8560136028093227171896) (lf 15637749927)) (node (lf 7896134315035445444742) (lf 8412634130898297126964) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280612) (lf 123159932829786) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5436088337) (lf 3244369) (lf 990869989521604622) (lf 5436088337)) (node (lf 792729753094504590) (lf 1144034161180262490) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1695823) (lf 1026920777310175286) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 1022399588314824718) (lf 1859787) (lf 1859787))) (node (node (lf 10805780631) (lf 3375485) (lf 990873288056487956) (lf 10805780631)) (node (lf 30239992635415) (lf 8264961094718503436332) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441748119) (lf 9298167921729048674362) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131061) (lf 1022408385615937568) (lf 8121131061) (lf 8121131061))) (node (node (lf 6509830161) (lf 98965106884660) (lf 7231970441589584003104) (lf 6509830161)) (node (lf 16980091067) (lf 8412535048407959912494) (lf 16980091067) (lf 16980091067)) (node (lf 8389369941) (lf 9298140911126400680014) (lf 8389369941) (lf 8389369941)) (node (lf 2056411) (lf 990895278759051324) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1384601) (lf 3457327) (lf 8117306059743079727116) (lf 1384601)) (node (lf 11745452195) (lf 13825531982) (lf 990899676335603774) (lf 11745452195)) (node (lf 13490512069) (lf 1116991671688134708) (lf 13490512069) (lf 13490512069)) (node (lf 135805324288167) (lf 9298185957018279116896) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1812127763) (lf 3227993) (lf 6936669407425293664276) (lf 1812127763)) (node (lf 797232803100295312) (lf 1117018059967332357) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396644407632502259728) (lf 8412724203990356328502) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16980484301) (lf 1022401787740766228) (lf 16980484301) (lf 16980484301))) (node (node (lf 50031738707979) (lf 1089543) (lf 6936723451720333836310) (lf 50031738707979)) (node (lf 1515577) (lf 8043699245025388494892) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 9150512914241415659596) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 846766896543399972) (lf 8121147479) (lf 8121147479))) (node (node (lf 55528357404707) (lf 1144013270325116980) (lf 8560226086891635212320) (lf 55528357404707)) (node (lf 12685025441) (lf 9371873826633658515502) (lf 12685025441) (lf 12685025441)) (node (lf 17114603735) (lf 1035945568885194836) (lf 17114603735) (lf 17114603735)) (node (lf 8523800687) (lf 1044959921273897028) (lf 8523800687) (lf 8523800687)))))) (node (node (node (node (node (lf 548875) (lf 140204511772910) (lf 972891875365814352) (lf 548875)) (node (lf 88255274414891845003001860) (lf 100064484294710) (lf 6936768495413189017636) (lf 88255274414891845003001860)) (node (lf 12617908384) (lf 117659421818926) (lf 12617908384) (lf 12617908384)) (node (lf 17114554583) (lf 1008926169741606996) (lf 17114554583) (lf 17114554583))) (node (node (lf 1006739467) (lf 3326257) (lf 792710504392294412) (lf 1006739467)) (node (lf 6862972516324592599178) (lf 117653516222469) (lf 990906273405468734) (lf 6862972516324592599178)) (node (lf 14564270277) (lf 9371909858729212428340) (lf 14564270277) (lf 14564270277)) (node (lf 8781695141208057757862) (lf 136354475212896) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14161191059) (lf 3440987) (lf 8559982885914686996500) (lf 14161191059)) (node (lf 3557187603) (lf 1144039658738401380) (lf 3557187603) (lf 3557187603)) (node (lf 123709085573321) (lf 8486529194683838267446) (lf 123709085573321) (lf 123709085573321)) (node (lf 7449927759) (lf 1022413882368851988) (lf 7449927759) (lf 7449927759))) (node (node (lf 14698111115) (lf 819749699241558060) (lf 846759197478977558) (lf 14698111115)) (node (lf 11511308765289750364184) (lf 9371864818334892130348) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 103972048137830297584074776) (lf 13690896460) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798679) (lf 1022431475628900388) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597587) (lf 3211529) (lf 7674485122781442850828) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 918836587491065914) (lf 8117396146029278461990) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 9298276001523035996206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510321697) (lf 16912449620) (lf 6510321697) (lf 6510321697))) (node (node (lf 81000834017446539126980612) (lf 3391803) (lf 8117450174931155845132) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 138546787287045) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893198019) (lf 9371981916323250487348) (lf 13893198019) (lf 13893198019)) (node (lf 136904835899561) (lf 139653412798566) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 98966046916740) (lf 3506535) (lf 7231862348601457147924) (lf 98966046916740)) (node (lf 33538930286613) (lf 17046757502) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 8265060181606887161914) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 1022407285433204758) (lf 974947) (lf 974947))) (node (node (lf 4093911061) (lf 1026915281966759980) (lf 8117288053041151606810) (lf 4093911061)) (node (lf 34638710399003) (lf 119858310889516) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584816600607743361050) (lf 9371954907919625748556) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 66528440164409) (lf 1022418282294476848) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 1171591) (lf 3277079) (lf 5903633720499123699724) (lf 1171591)) (node (lf 3825541159) (lf 1116994970222804997) (lf 8117414165925346115632) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 8043618184630142189620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827491) (lf 9150611998930776129622) (lf 827491) (lf 827491))) (node (node (lf 13892968591) (lf 3260743) (lf 6936696425724523053070) (lf 13892968591)) (node (lf 34637904994343) (lf 1008926172358901850) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912724033677) (lf 7896125297933001785398) (lf 114912724033677) (lf 114912724033677)) (node (lf 614443) (lf 1022418279878557708) (lf 614443) (lf 614443))) (node (node (lf 1677910037) (lf 3473779) (lf 846758097967349780) (lf 1677910037)) (node (lf 6936804533563976614036) (lf 7600869300864496861228) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726246480931749908) (lf 1144016568389894202) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056419) (lf 1022418280818081818) (lf 2056419) (lf 2056419))) (node (node (lf 1319067) (lf 1135002772669693998) (lf 8117504225823265783834) (lf 1319067)) (node (lf 4094124085) (lf 9372080991117006307372) (lf 4094124085) (lf 4094124085)) (node (lf 68725718605901) (lf 8043744299713359953998) (lf 68725718605901) (lf 68725718605901)) (node (lf 1121531563521933496) (lf 990893081346408504) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1187975) (lf 3326245) (lf 6789122472035066576908) (lf 1187975)) (node (lf 15637815465) (lf 13691297868) (lf 8117540271112959230008) (lf 15637815465)) (node (lf 1646665) (lf 7896134304032744914996) (lf 1646665) (lf 1646665)) (node (lf 130307497435301) (lf 9150612001129799385178) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14026940559) (lf 3391829) (lf 6124994653782087483412) (lf 14026940559)) (node (lf 1450033) (lf 15033171975) (lf 1450033) (lf 1450033)) (node (lf 14027448519) (lf 1144014369366638646) (lf 14027448519) (lf 14027448519)) (node (lf 9224444023323630321834) (lf 1022418280012775438) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14563877013) (lf 3506557) (lf 8117504222524730900500) (lf 14563877013)) (node (lf 101717107957927) (lf 7527109346167288709164) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 126456320278586) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852564533) (lf 124805307678752) (lf 7852564533) (lf 7852564533))) (node (node (lf 15100813465) (lf 1008905281503756340) (lf 990879885126254624) (lf 15100813465)) (node (lf 16980091053) (lf 8412553062806469427246) (lf 16980091053) (lf 16980091053)) (node (lf 139103322218701) (lf 125358150811726) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389369917) (lf 124807857881150) (lf 8389369917) (lf 8389369917))))) (node (node (node (node (lf 1138821) (lf 8389599329) (lf 1044959922079203408) (lf 1138821)) (node (lf 125906229469349) (lf 1026920779524898870) (lf 846766894060372004) (lf 125906229469349)) (node (lf 13356277955) (lf 9150566940944269787182) (lf 13356277955) (lf 13356277955)) (node (lf 2089179) (lf 1135026961187029076) (lf 2089179) (lf 2089179))) (node (node (lf 9597722763) (lf 3506485) (lf 8117396131735627300876) (lf 9597722763)) (node (lf 26941055082509) (lf 123151745449989) (lf 8117504248913009967172) (lf 26941055082509)) (node (lf 15638143177) (lf 9150566944242804670516) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755045) (lf 9372081019704308629600) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013756563) (lf 3318163) (lf 6789122476433113088020) (lf 12013756563)) (node (lf 12550840499) (lf 1117019160351539302) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322191048) (lf 9371972910223507357750) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7449731119) (lf 1022420479438716948) (lf 7449731119) (lf 7449731119))) (node (node (lf 981886983751221386) (lf 918828887084204037) (lf 7969885235038023893014) (lf 981886983751221386)) (node (lf 136901614297269) (lf 113261241024556) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930377) (lf 8486466156383682871372) (lf 136904298930377) (lf 136904298930377)) (node (lf 16712130791) (lf 1022413883576811558) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 106501) (lf 3326217) (lf 6051198665889813790732) (lf 106501)) (node (lf 100617059377319) (lf 963872583764852794) (lf 891803990382592038) (lf 100617059377319)) (node (lf 125907840311491) (lf 7527091336166825705524) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510223393) (lf 1144052852273938516) (lf 6510223393) (lf 6510223393))) (node (node (lf 918813498284261508) (lf 3522875) (lf 8117540246923703418892) (lf 918813498284261508)) (node (lf 130304812916909) (lf 981902375437156438) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698504331) (lf 9372062981116543303732) (lf 14698504331) (lf 14698504331)) (node (lf 9150634525732254580904) (lf 139654620758136) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10256777027746147745798) (lf 3260777) (lf 6789149498030877360148) (lf 10256777027746147745798)) (node (lf 93091568025198314593337364) (lf 1144050653720461432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 981902380672499858) (lf 927843783457488954) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 811059) (lf 846759199962005526) (lf 811059) (lf 811059))) (node (node (lf 6241624097) (lf 1116987274514333740) (lf 6789149501329412243482) (lf 6241624097)) (node (lf 94905178124558541550600218) (lf 8486511174787770613804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853147) (lf 126457528238156) (lf 14832853147) (lf 14832853147)) (node (lf 8121032761) (lf 1022438073504071728) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 139271) (lf 3244315) (lf 6051225687487578062860) (lf 139271)) (node (lf 7046766629) (lf 1144016568389681157) (lf 1044931877553029168) (lf 7046766629)) (node (lf 118211393167559) (lf 9297996781644673400884) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876195) (lf 9298194958719975735382) (lf 1876195) (lf 1876195))) (node (node (lf 2214731791) (lf 3440973) (lf 747675607630135310) (lf 2214731791)) (node (lf 91277957943850287122169894) (lf 14630469637) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306960629901) (lf 9371864823832450269238) (lf 130306960629901) (lf 130306960629901)) (node (lf 2056429) (lf 1022425976460066828) (lf 2056429) (lf 2056429))) (node (node (lf 2214797333) (lf 3408249) (lf 7969840197942238478356) (lf 2214797333)) (node (lf 9002857884217955877012) (lf 9150395803058917769260) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106488855) (lf 9371909862027747311674) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 1022425977399590938) (lf 1859763) (lf 1859763))) (node (node (lf 10403111055) (lf 819754097153851444) (lf 7674584212968361459744) (lf 10403111055)) (node (lf 8389107771) (lf 810743596075876398) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057749) (lf 117661569302606) (lf 68725987057749) (lf 68725987057749)) (node (lf 1121530463204868280) (lf 1022424880169648188) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1187973) (lf 3260711) (lf 7674566187574735667212) (lf 1187973)) (node (lf 3959791659) (lf 1135019265209892940) (lf 972880879511126076) (lf 3959791659)) (node (lf 7047028807) (lf 113261777895476) (lf 7047028807) (lf 7047028807)) (node (lf 9003074083391570215076) (lf 136354072559706) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 11879587985) (lf 3539285) (lf 7674521155976508391444) (lf 11879587985)) (node (lf 1369121227842846736) (lf 1144037459580928096) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 13893198023) (lf 9150548930943806783542) (lf 13893198023) (lf 13893198023)) (node (lf 7315693613) (lf 1022425976594284558) (lf 7315693613) (lf 7315693613))) (node (node (lf 7969822190145161576596) (lf 3408255) (lf 5903651740395191353366) (lf 7969822190145161576596)) (node (lf 135801968320663) (lf 8043618180232095678508) (lf 135801968320663) (lf 135801968320663)) (node (lf 118211661586583) (lf 9372062984415078187066) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114357) (lf 1022435873407041568) (lf 16712114357) (lf 16712114357))) (node (node (lf 11476967587) (lf 12080021509) (lf 8560172043696106668064) (lf 11476967587)) (node (lf 69823216705591) (lf 9371783754641110941742) (lf 69823216705591) (lf 69823216705591)) (node (lf 138553297944780) (lf 136353267253326) (lf 138553297944780) (lf 138553297944780)) (node (lf 139104127525053) (lf 124809334456382) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1138823) (lf 3227907) (lf 1044959922616074328) (lf 1138823)) (node (lf 8412526037914533249156) (lf 12214902838) (lf 8117504231320823922724) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 9371954891426951331886) (lf 14161600707) (lf 14161600707)) (node (lf 2089167) (lf 1135030259721961556) (lf 2089167) (lf 2089167))) (node (node (lf 10403045515) (lf 3424567) (lf 7674692288364302270476) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 125353251864660) (lf 8560280160873489334360) (lf 90673421238059478307651596)) (node (lf 6107537483) (lf 123157382692916) (lf 6107537483) (lf 6107537483)) (node (lf 13282128667113555558440) (lf 9371981942711529554020) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3556974613) (lf 3424613) (lf 7305631310497920057364) (lf 3556974613)) (node (lf 12282388643) (lf 16644087928) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322158224) (lf 136351656640566) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114718415) (lf 972858890016981012) (lf 17114718415) (lf 17114718415))) (node (node (lf 6241394715) (lf 94567060373548) (lf 8560262110191096102934) (lf 6241394715)) (node (lf 136901614297241) (lf 11543412780) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117015867454570648) (lf 8265123241897275113548) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17114783959) (lf 124805710331942) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1155205) (lf 3244303) (lf 6936642381429482881036) (lf 1155205)) (node (lf 6715398561535624495238) (lf 1008908580038639674) (lf 7969885243834116915238) (lf 6715398561535624495238)) (node (lf 1026930679425286276) (lf 8412535051706494795828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101272273) (lf 9371927891819419615318) (lf 15101272273) (lf 15101272273))) (node (node (lf 1171471) (lf 3547567) (lf 6124985643284297842702) (lf 1171471)) (node (lf 130304812884109) (lf 14362001413) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947140) (lf 7896044233139708969014) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007725) (lf 1022395190134030348) (lf 1007725) (lf 1007725))) (node (node (lf 14429659287) (lf 3457387) (lf 792714902438805524) (lf 14429659287)) (node (lf 101716973740181) (lf 7527055302971760164908) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133264076821) (lf 9150512904345811009594) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056437) (lf 1022431474689376278) (lf 2056437) (lf 2056437))) (node (node (lf 6241624077) (lf 1144008872278605868) (lf 8117360110635189665818) (lf 6241624077)) (node (lf 103916399648923) (lf 125355869110316) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 9372062994310682837068) (lf 1810525) (lf 1810525)) (node (lf 136905775456473) (lf 1022420481854636088) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 598021) (lf 3490077) (lf 6936669403027247153164) (lf 598021)) (node (lf 11342766245) (lf 112159112200268) (lf 846777889176649784) (lf 11342766245)) (node (lf 127007486173379) (lf 7896125296833490157620) (lf 127007486173379) (lf 127007486173379)) (node (lf 1876069) (lf 9298276023513268551766) (lf 1876069) (lf 1876069))) (node (node (lf 3288473613) (lf 3440975) (lf 8560081961807954444302) (lf 3288473613)) (node (lf 97318524510351) (lf 1117012562409111557) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 9371873831031705026614) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056431) (lf 1130524462145044492) (lf 2056431) (lf 2056431))) (node (node (lf 5972959257) (lf 3506553) (lf 891794094777942036) (lf 5972959257)) (node (lf 34638441930775) (lf 7527091331768779194412) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511405016791359471638) (lf 9371927876426256826426) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389599349) (lf 1130524463084568602) (lf 8389599349) (lf 8389599349))) (node (node (lf 87971266216078) (lf 918833288956182580) (lf 8117360113933724549152) (lf 87971266216078)) (node (lf 8389107757) (lf 9371756733043346669614) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 8486484171881704013902) (lf 8389402717) (lf 8389402717)) (node (lf 1007675) (lf 1022431477239513148) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253521) (lf 3457325) (lf 6493992581253686394892) (lf 1253521)) (node (lf 11611234467) (lf 13825064965) (lf 8117504244514963456060) (lf 11611234467)) (node (lf 5973352521) (lf 1008905279020630068) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798886) (lf 9372063002007264231514) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1204243) (lf 3473751) (lf 6051225691885624573972) (lf 1204243)) (node (lf 11879702673) (lf 15301640197) (lf 11879702673) (lf 11879702673)) (node (lf 53331750412365) (lf 9150566945342316298294) (lf 53331750412365) (lf 53331750412365)) (node (lf 16980484325) (lf 1130524462279262222) (lf 16980484325) (lf 16980484325))) (node (node (lf 3959644171) (lf 3539327) (lf 7969714098252183502870) (lf 3959644171)) (node (lf 9076626847213796245654) (lf 9371783753541599313964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076770979996205891734) (lf 8043708269816829296716) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023543) (lf 1022408385884373028) (lf 2023543) (lf 2023543))) (node (node (lf 8338730055520019054755) (lf 1116991672560844852) (lf 8560181050895361425440) (lf 8338730055520019054755)) (node (lf 1432213954964668462) (lf 113261375242286) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 17114603739) (lf 981902372551442516) (lf 17114603739) (lf 17114603739)) (node (lf 1139548160517701820) (lf 1022431477776384068) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 6124958620587021942796) (lf 1204363)) (node (lf 30239724216359) (lf 1135007170581987382) (lf 6936768496512700645414) (lf 30239724216359)) (node (lf 55531042021443) (lf 9298194936729743179822) (lf 55531042021443) (lf 55531042021443)) (node (lf 6510321753) (lf 1144039658134208596) (lf 6510321753) (lf 6510321753))) (node (node (lf 7453250302387237781643) (lf 3227961) (lf 936825693676224524) (lf 7453250302387237781643)) (node (lf 103915728511147) (lf 688135) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893214411) (lf 9150611980239078457396) (lf 13893214411) (lf 13893214411)) (node (lf 136904835916005) (lf 9372063007504822370404) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 83418980840614172431630340) (lf 3359079) (lf 8560009907512451268628) (lf 83418980840614172431630340)) (node (lf 6863008549520194945170) (lf 16912539772) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107603027) (lf 9372062982216054931510) (lf 6107603027) (lf 6107603027)) (node (lf 974965) (lf 1130524462681915412) (lf 974965) (lf 974965))) (node (node (lf 4093861901) (lf 1008900880973791237) (lf 6936696432321592819738) (lf 4093861901)) (node (lf 16711622825) (lf 8265105209906579554348) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 9371927886321861476428) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 1022435873809694758) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 122887) (lf 3326229) (lf 7674512144379207122956) (lf 122887)) (node (lf 8486322024707295297670) (lf 1035930177802911802) (lf 7231970450385677025328) (lf 8486322024707295297670)) (node (lf 47834058006599) (lf 9297978767246163886132) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709890961569) (lf 9298167937122211463254) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11745239183) (lf 3293509) (lf 6125012664882062114830) (lf 11745239183)) (node (lf 8707709976289488486540) (lf 1117010364258517078) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114897932) (lf 9150422830154240180278) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 909387) (lf 1022405085738827788) (lf 909387) (lf 909387))) (node (node (lf 118209782145171) (lf 3482023) (lf 828743699457835028) (lf 118209782145171)) (node (lf 103916265447573) (lf 9297942734051098345516) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632900) (lf 1008908577555513402) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056439) (lf 1022405086678351898) (lf 2056439) (lf 2056439))) (node (node (lf 10478164998019837231116) (lf 11677319173) (lf 8117414153830718210074) (lf 10478164998019837231116)) (node (lf 9224218816401005428890) (lf 136350985551916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510321755) (lf 1026933971449708622) (lf 6510321755) (lf 6510321755)) (node (lf 136905641238713) (lf 1022431476971077688) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 335897) (lf 3277089) (lf 8117261023746805940236) (lf 335897)) (node (lf 11879653541) (lf 1026932871938015237) (lf 972878680487870520) (lf 11879653541)) (node (lf 8486430125394151096454) (lf 8486421107193269551156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076771388835266596) (lf 9298167939321234718810) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 5436219409) (lf 3260753) (lf 8117459183229922230286) (lf 5436219409)) (node (lf 1071953480082866342) (lf 1026943869269082208) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 44535523106831) (lf 1035927976699134006) (lf 44535523106831) (lf 44535523106831)) (node (lf 1859755) (lf 1022405085873045518) (lf 1859755) (lf 1859755))) (node (node (lf 12416393367) (lf 3391869) (lf 7969876226739257507860) (lf 12416393367)) (node (lf 34638307581975) (lf 100067101294636) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564384967) (lf 9371954898024021098554) (lf 14564384967) (lf 14564384967)) (node (lf 8389566565) (lf 1022413883174158368) (lf 8389566565) (lf 8389566565))) (node (node (lf 1297089471455625232) (lf 963869282075574277) (lf 7674692299359418548256) (lf 1297089471455625232)) (node (lf 139100906021045) (lf 100067235512366) (lf 139100906021045) (lf 139100906021045)) (node (lf 8389369933) (lf 9371927887421373104206) (lf 8389369933) (lf 8389369933)) (node (lf 2056379) (lf 1022438074309378108) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1646745) (lf 3178801) (lf 6936723446222775697420) (lf 1646745)) (node (lf 12550791339) (lf 1117005965339246597) (lf 972886377069330494) (lf 12550791339)) (node (lf 14027399367) (lf 1135006070466052148) (lf 14027399367) (lf 14027399367)) (node (lf 128108608413863) (lf 9371972933313251541088) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5570224147) (lf 3277145) (lf 693635710636474388) (lf 5570224147)) (node (lf 1466419) (lf 1117018060839911524) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 8486511180285328752694) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980484269) (lf 1022405086275698708) (lf 16980484269) (lf 16980484269))) (node (node (lf 10404369013426299748362) (lf 783720902088310828) (lf 8117315072439892623382) (lf 10404369013426299748362)) (node (lf 31339772813337) (lf 8265060173910305767468) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769431) (lf 9371873843126332932172) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147447) (lf 1022420480512458788) (lf 8121147447) (lf 8121147447))) (node (node (lf 55528894308389) (lf 837769590141796357) (lf 8117540257918819696672) (lf 55528894308389)) (node (lf 12416589985) (lf 1008901980485746734) (lf 12416589985) (lf 12416589985)) (node (lf 1843415) (lf 14362001492) (lf 1843415) (lf 1843415)) (node (lf 8523800639) (lf 1022431477910601798) (lf 8523800639) (lf 8523800639)))))))
set_option maxRecDepth 524288 in
private def p39689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e26052842509794e1e3ef831507814e168ae81a723cd4e0e18a934ca6cf1224041529d8fbe4a6c1df929d06360c749b3482b9056019294dc7df0dca0a0c142929a913f253444f48a3921e228a9c0c5230aa9208e4118872a6ff1d141dc536987ba257a49bc9370d91257e3ef87f70fea1b4c9b4481d903a257a9bec31526814dee3ef827f07794de613f86e6920725b4481537788b64a62964c7df25914cde032933707154dd63ef831507714dce2bd85548b2f1f7c18a83ba8b27164c03f8596a6e30f742f5536f8fbe0f02255c79f02820dea253c4ab094e00aa33cc6490cf14db612e82570cd54dae32886550471079e0f38393080924d641189350d914da639e83b890432084485490592c224129b3c4af095a00aa9b2c4a5094200aa28ac51512094d8e9aa8970a6c3194c32a802a91a324fc46852bf8bce4afa991c70126454d7e28f85c10b414d7632787710dee19aa9adc0c726b309fc17053418f3e05041ba496ba68225aa9abc31507ba4d329aac95312454d4e2218678a6a3249449f88f6a67f200c99f82cea69f1b24484893f126d4d3636d86d707714d2e3ea827107e205ec95ad2b510054d2618483aaa68f09c418483b2a68b14742a9534392064d064b6895c90fb24fc43e533f90fa24fc4b9533d846e1c5411d533b809608dc38a9302a6730e240329337914220ae49e882aa66b0c643a9810d06e94cce207845e8cf7012c33d82db04710d4601d825703da085a1a3c3470e7a0d42056c037055a02b2082c107020a1d4a998c30f07714cbe1868374824300e4186831902414cb601c876f02514a663ce9298a657156c2b08752a3e747c48f9846b23f147c6236847723e14ca601c816501054c4633f848326211a0632886810dcd4c9e0f6821504261dd41a5532583da08528fbc25904ae0aea8f7c6f90d5947a68f491f708d247ba8f4c46f08ea47a2991c7df04f21b9a990c16d091e4c7298fc713093e1b9a988c04b26214c76025825b01054c6e0818120a63309441c253178206059409053158fba4c14057931384ea1c0425186e6a62308ec01484608ae315c42b58752a61f11fc986c4e70a2d4c2e026848301054c2601b810306820482983d305015e1c0415d5305806e02b2431c95b10c54c060259300a607095c02581ed04754c0611d80130105230e4ac88c2a5ff1f6c3c692f6a5fb142c04152fb8fa24be42d283ad12061c94411895d0fd14be63e888a5115a208c410895d1216168c2d287230d721fa297bc719100d4b463eb849702f64b4441188a512064bd61d887310b4d4b4642988cd25a206f2979c27905820aec1df809101d602ba978c20107a2207a977c7d90dee1dc43f952ed873e0e8404152eb872a1012974c48d01054b963b087d30f061474970d2df0fd2257441188a512820eac3628732a5bf1ad435d873307564b5e4a2895311514b360c492d2a50b0404093481f8bb610943b280a50c8e197c48b881f161721d446792af0d8e12f20dccea70fa62c2c30d81b91cd61f74405880d1d4a3a8c3b592df25ae4b842f28e211b5e4b343068deb0a1e1c2c27b92e50fe618241f28e4d194615ec08e928525d64562966c60d1002202c752880d1d461dac96f92e10bca36bc71092d70fba186c3e98b0b1bd6143c27b92e5259a1fcc6b383e707ca0fbc5dc8ca31a22029408e83950f261f1c3e4848f25d24bae0b38128a5d340fc05a860925cf01dc2ca52e589261b4c37486ff0dee1fbc5dc8e91077a02943238d67097609bc971c8d30d92208449c52e1a5ae1f7430d8b0b0fe21fd436886fd07ca16d46d78ca30c1a14b46f5850f1c42049c27b811d22cd4b7e4058ea5101a3a8c3b587dd0c362c2c0c385af0c1a1fc46f586ff0dfa2ee40598daf0a1e02942ea84f721594b7628e857b0aa54b6e0c1818700554b664b688a48a2b20744b7450f8a1e01ec28a44bb89ee124c25d52d78ba238820dcc1b91d4d4b4e3ef827907b60ef2957c6f5255d4ad695883aea557191c3b386ef25554ace08e8542a54f1f7c1ee87f30da60ee20dcd2a71046233442985bf0c36202c4068ea51d461f6495a8d6725664b3436986e90dfa1bfc1de8daf177205c424b80a503724b4631784baa56b1dac3ec859f0fa605ec968890b104222b495a92d30606328c1f287f30fea4b5637e85e8a56b0f0c95a52d38fa60eb41d883f107de09bc60e8d1117720bcc1ca83e708054b462d1851f1c414a9e2df87d3114a240c9688bb9254e359c1e5817b04de0ec439885a2a54f202c75287d90fa64acc96686d30dfa0ef46d78171254d4b4648185bf0fa6388428f85a10b46125c0bd8daf1ace1c04966c7df101620349598ea5259a3a8a967c30f069d4b363b587f2a597193c33452c987760ef439e86d30ff14b1e422894d106d4b163cf8752a5871f7425185b4a5831f6437e84a30ff21cec2da52bf8dfa1fda95ec3d104024aee08e912283731dac0de81b9256a0f4408a8d6719460c3c95cc39d06954ade24387c4a56b1dac3ec83cb17721bfc3f952b390160f7475252b192de229e4b088a6a55f029414c52ad86060eaa955c2010cbd4aa624486b0a54f125c2d252a586120ec2951c7d50a3e170c2d052a1881e11f43b68436a53f25b44b5529d8b6a1d441df529b8b6a14ac296802aa533194438a82350d151aae249844309c11aa635480810d55) (ReplayFast.packedGroup 6 0x4a92223c045088d11260228448888b0114222444b808a112a33bc6490ced239e4b088e6922b258448a482f92da20ba48fc96d123d23c64b688f0912725b4449400d927a003245ec93d117921be49e886e922324f44974839927a20e246fc93d11bd231e49e88c6902f253440b48b7929a24b2436c94d10d921164a68844912322dc448487b916e21ea42cc8b710b123e648888f891db244447648d39222234a42bc91110ad24ce49f8936922f254c4a8488b92a6222a474c95311d123064a98916916b22d44604931916a24ca480c8b51201238e45a88e2919722d4465490f921e24c2459c90f11652216487888490e3243c4384865921e219240ac95b102922ee4ad88ba909b256c426481392b2204a458c959116121a64ac88688e67252c399493b92921cca49cc9470e6520be4a087328d9324ec364482d92721b22032c82f00c9209e4168064904b209c0324819904a0192006c8190019206e40d800c902f205c0064815902a0032a11c4250dda1d9425e80a1058207e432f52b587e21c343e9817b04e24ad2457c8af116e25dc40143ab8fae0eaa1d9c7d707650eb63eb83ac87631f5c1d847e98fa21fa2401c7d3100516963ea85a48b531f542d445a18faa16822d1c7d50b45169e3ea85a68cbb191c32e465f8c8e197a978c6f525e14f3e32993cea7bf1dbc9ef467b84b219ea99dc25726754cf6025933c815b03ac056536d8c9e4db2999c04d26654d6e38d935aa57f1f6495f53318fbe4cc2992c25726494c5e01c9316a6230974988531b80724c6a984c165261108de02582368473012c11c423b809608ea11fc04b047d1186026846088cb0134232445f809a117a22ec04d08b9118e0268462900f1f6c403423d809608f210ac03b042916d63ee85b4a583179496047f58fb21fd2059c037016502be01b80ae83ef19540fb44198ca61062093c039024d048e01c81228193011c064468b8ca21a2a942c0392509050e0248142816300dc05840b5806e02d2092c0390249508601c81288cd7193c335466d8c9e19b2344c6510d111a1e32886868d0b194434246838ca21a0a109c03b0425086e01d821a842f00ec10b42198076086221ac03d086910ce01e8432887300f421c4437807a10da21dc03d08750ee63ef83b887771f7c1dd43bd8fbe0ef21dfc7df077d19be327866e8ff31f643fc47f78fb21fda3f9c7d90fe51fc63ec87f0a82b1f44a0a540f8fa2503a9c8c7dd27214dae025936aa54300f49504813902600329ecc0df08d64f628b7c4610ca6105c3a95047a08e43940cc916ea83f1d4c089941aa83b1b7c14282830ea6149e29385290055506e36f86dd013e4d82a0cc7050ced505e39c87410f8950563ea87d71aa9504e37782010529504618a84aaa81f1f543e98e788cd31db495b86688f9f47b432c91d08f9b1f3439a87cea813428c8ae81a523cd4f3e2408487083136762c793ce9b1350246c485c51b39445e0c881a520bd42ce88c90b309be445a8acd06b222606cc8f35157a172456426f9156a81b071c322540b8092012c1bd54098bb6172470743978f260e5c09a8374a80f0e741a354058bba2aaaa01c3f107da28829ffc6490e121e249ff54018f264f929ffc2230ced22960a893389047208c45253fd8c8e244c444865d065a1a341be87c6a7f7223443bc93f10ed4fe624d92a2a55b066479f5199a33644340cc9064a21709c49565063a332418c0cc910aa7ef0a7c37353f58a46168a46cc93f11b14fce9f890690332467a9f8c191034a415a9efc03900764f7a9edc76f27b54fbe3eb827107da0eaa9f6c32d1233246449f888ca7d721f445552d7a5ae1cca9edc03900760c349ed53e984023dfa9f3c2431f490f0616b83c0a7cb0e541b953e3872a10229f0c7910b121f12491c3950f261f1a46bc92312a6235a9efc39d06994f7649f8918a7b70e541a64829929a20a403253d989fa4e969d28064a7af217c0ef53ab80ca4eac10153d5922e254c4b153d382be020a9dfc1df277e161a9dbd3b9276e1f229e8c8fb1083256442053cf8b22020a9e6c92512114ede0b493b6928725844a18732a77b4ef442253cb90ba077a7d8cb5307922dda7d1c5bd27953bde7d88ef705923e8a6cbce070bb2365a9e5c5c70b86360a9e4c9cb101626f29e3c0f9025d4f169e293c71b4a170470b53c78b7216ec6c453c59cbe36742e68e0ea7870c0c1848c3e912f254c44b53c18ece25164a989450e6523f64a688fc9067256441953bf91fa4ef64a6885c8ceb1e043828577087a200c9b18674a7770fb469053518f0e154c9a886749063256c41853b982d64ede0778082a76b0f341e48982a767122c3e253b181e2020a9d7c1d908154eb64728542a757218c41353a9914e22529d3c3ef19b94e96414894d11b92c1e02382e4960b2c145838082a747039c04153a182da020a485c7830a46168c4858911115a25d41d786c110054d2e386878326954e7e0a581590aa909de9c885b50dce14b4295827b04ee00aa97bc7db25ed4e7645788b712194e6e3ed87950e22201a9bfd37f100d23d64a988f4a73303cc04152f58fae05ec2e492f4a72f22dc4574925927e24929a4c7d707de4d229cad2d912b94e4e29185a0a7171f7c9c553538c924d4a9c8c6dd0e9a16d29c7c4430ce94e360e982e4a7170ee439e87f28977175437a80a50975)) (q (ReplayFast.packedGroup 6 0x4dcc3b4811d2a315656127882aab270f742cb559184fe4bdc3a2936eab1f0f5ca22c761288955d618a95752aed56361dd83bd0e8a1b6c403552d8dda54b2ac5c4970979562608e8546ab0f240c4295585992e39ec1008bb0ab0756046ff85811ca156062bf857b1c4955fea0e83b8aafb1bfc1f087f2aa771e4ca9d557b846a0deaabccd3509ee34aaabbc799100d55d636d936eaae71bfc3f95571862a1d4aab7c629096d525e2bc9496aa771dbca9d556d83f2106c337556b878e31eaab4c0770245559e37f956587ce1fcaaaec7692ab94b8638692e0aac7029425e555daaba31eaab0c7130f36116c341555f84021d9c32e555d8eca3272aadc3011289556636383b2aaaf202c70a54eda9be3ac4a768e88aaab1cac40155539016356aaa8c3c91291553e1c6954d87b21012a54c3db2951552e3b6866eaa931dcc3f954c187ba4d34a6087f2aa8f1e6497b5545872a1dac3e455438ef62512aa0c77307ca1fcaa9fc317047154f635d83b0aa770e3c3e45539861a0e3c1a4553784ea0b82a9ac2750dcd54ce100832ca9d31bc4a7455318dd61bcc5db552f8a3e168aa96c4250cbd54ae1be87c8aa530c3ca0e9330aa4f126c38784e2aa4b0edc3a9544b8eea512aa64c3cf02f65322a91c80b192d548640494dcaa3f1624a80551d8f361d4aa49c76d2925546e36185a0a9cf1d8c37994e6aa33150ca8bc8e711e554563788da2aa27023c01555118f121dfc751550f8f1e1a2aa45c76d291554363868c1caa170fbc1e7950982f6242aa83c78f29e55416a1c82e0aa070bcc20355018f2253caa3ac76328e953fe13c8405080e0ee41d093c70e7a51eaa7ec78d29e553ee2be8554a99f0c24a6754f98afa14faa7bc6f307ae0a52a7ac6f1288d53ce3b7839d0f9153c636d949ea9df1e243c58e4ca9db203475654eb842219aaa74c6f31705539e1e987e8a9cb19243c48944a9c7202c4078eaea9bf537ca70c80f10123a2aa6fceaf29bb202c74353158e1e4c52a6dc2850779536613f949ea9af1d5c3b08e24a9ab20bc4ae54d3905220daa68c08100fa1672a34c6490f1251a29d7c2e706fa4eba9b9c51d26e5533e1808c4ca99b1b14a3452b98ede4ae2a65c3090759532697c83aca98f531c65583c71ad5531e1ea83cf189953164488732a987096c11e54c18d961b4c4a9534d8e6a1cf49a68806a97f1c6413f8952a97b52f41ea83d1178152f665583d7169952ee03d8434a9734d0c2d254b780ee1462a39c51d28e552d610894b38df619baa58c26f295f0c0c1d854ad84de0ebaa55c71b0dcd52a613c83b8a94f0c3c3a954a584de0ec29d2d3a509f5528e13c949ea943024c98254938f1e524aa4fc3d9266152762098432a9371da44a25499a7ba196aa4bc68d0f895256010831ea9271a7ca4454919042168aa44c6830d121b2c38a936d291208daa47c76b0f1e1a7c37b92ef27ea19ac1f383e5073e07c4109548d823a0f542a387e911da259aa45c78f0d3e1f143e38579073e154c21e86830d121b2c99e948983da19aaa43c40f08b95216376857b0eca14742e684250a7e12dc46888eaa9071d7c375890910424f744b3865d0fd207e41e18346a9031d64291857d272550ee2f3943aa8ff1204a3ec48f0d0551ee2c786a10f8951e612e8236a8ef07d411b547587aa1fa2a39c57d0aa551c637b87710fe151be24084830f8919a6352866888631be421892caa8db250c4b7546b84fe0b92a34c821127550f637b943ca72710949c954678ed64fd4a32c48f0f91518e6668d0916be4bc467041e983d24bb2a30c2690d59517e17082e304fa08eaa2ec5230afa4a8ca2dc55328b323d4483545782ca0492a2ac27f0771514ea2385a4a8a3080497a544f904e2214177544d8d1e4d463769350a72717049c9892ea89708441a4544992de24144975447a6861fa2a22c6f30fd1510e40a8834a88304c4a1fc841103150f63b892caa8771bf43f8543985ee0bd404145bb8b76125c49e54378cb650d629f943391da246aa18c6fd0bca1fc2355c4f70d5550be3cb92f6a85709c4a15542d87ba4bbaa15c3cf0fd24e541d7542991b22422a13c6fd0fe5509637e87f6a833160408e820122554ff629185c7092e1682191c3230a854fd63b587c6a7e3099c35653e58a3e4f6624d85a0a78f0bec17c8082a72714fc9c7c8e9120d4dfe24b85a485e3209c44282f0a6bf038c0415351884a196a9a3c6eb0fd14cfe13883b2a64f099c358531584da24ca983c40f08c124be24b892ea5eb1d9c9fe46758fa619d2968c5c925a14bce02293d884ef1f7413b52e18fa64cfa96fc7df25e54a963e892e0a22f19249a8510b892e4bd2485c7d7121525b601d932692c300dc98a495b806e4c1a35bc6b725bd19a6327866892b31e1c9c749538fb64dfa40fc6f5103d1aae38386aa92a31924a0c494d8352445a1e0c7df0781252e0d393f092931f5c885494780824f1a4a0c31527c924fe3e993f4927b1f549c9493787da4d1a497c7d526bd04a601b8128875f1f5c1d7465b8c8e196a102c0330409081e0198206840700cc1014429806a10a2213c035084d10ae01a842a814f00bc0534131808204c2097c041025d04ce0208132825b0104096411f8062047a05cc03f017102ee01f80ba817b00fc05e42278086089a114c0430451089602182248457010c115492d8fae) (q (ReplayFast.packedGroup 6 0x5c8c9f38f8cae770cac101573982ae053c78c5737807600dc16055dd8c9e1954aee573582ce1672b99c0df01a23bc2b98c15b0202048ab97c1cd05c95cb61ac8f32ae575cac78783251e015cae19383291efd5ca61118f02ae4f01f41059420ae4b13240575723849e09247bb5721806a00cc7c1571f88f211d47fb53ab83d64eaab8ed71d034e065477e571d9e1e06447a5571b81aa03747685719899a10e2b8bcdfb1c015c3eb878ecb034a3c3ab87c1a72e1d5c5600b8067015d5c4e1a096b6ae23023c064570f83563ae2b69c4812da55c3678c862b1e295c2e240859cae133da40c88f4cae0f379c6bd84251b813bee789854f1df55c160b19420ae0704bc9e88582ae03040c09356ffa63601a4b5756fd906602e2b5bc64f0caa5adab7dce812df31a3c73d56f7a5b22222b7ac01f015d5bce32c8f68ade3052409748bd917a211ab77c0db05e15bb602280411e6937f63168f749bf7193c3288dfd0d1e37eab75c7410e9a1944329857709ce117ab6bd6d70f5a1ebc7e056d79f921ec480b4625adae18ac3129012adaf40343109008ada35b44b6b56e987625b9e36385a6adcb193c32a8263042d5b8e9c78542a86f1bb42129436adc35b747b456df8a46168ab6ec62f1fed5b6e3278653086d5b6632c8de6adaf3db43148f6eadab243c41356d38ca2194c2af8460ada318b43179008ad9f13142428434ad9b0d6479256af80725abab65c7410e9e0dd2b64cf8d1e420ca47e456c782ca5082b62c48501da131c28c56c38c9e1944036806b0d595b0680c8f75032e06a4b588f591e4201a498d56bfad7e3b540d28f1cad7f06a40d68eb8ad7b3dec32c8fbaad6340640cb96b0a79720a49e556bb81da14429d9c7410e7212349d9546f8e821ce4a3756b989021f12b5bc261042d5ad63b3865906595ace7b08f5b06523bfa24ac25904711076376841d092a12f2979c4df25e55ac67ac9019035206b47908ed92d5f040cb56c09126c15aae32786512d5301fc03e86acad4f1ce43f856a5921a4e5c1d656a389361692b50c48d2d3f03cc28b569d8ee21fe2a75c77529d55a6e36586d305c11616236840d0a7211242c288c711fd5a6637d92ca8aeb103c21b456f8ade15d43a9569784b608eab4ac1ed04255a4e0759304ab9f148cae7507f862a1e741ba5049a0fe0d7c824569186360a0c1dc568f82c60492a3cc68b28f21a0ab46c66f04c64b2a901d1ab20f20664891517ba41e480c1af917aad171e34403568981e203cc203568781d603cc26a5685804a085ab41c76b2af953d63c98374a7fb4ff42e394f4ad030bfc4a249598c92256294dc7510b5616c494d936eacff1daca18567d8f2655c2b3dc091077959e60c483baacef0f749ba531f8ca24c7ab3ac41b0cb555c63ef9570ace71dd4108967187c60d22b20d6410cb959be3cd8682acdb1eb429f566b926624e2aa2c7932a8959a69ee8908accf234c48d52b78876122495b566584c6086ab31c48908755986180882eacbf515c3e4565d87ca1fd2b2dc69f0f95596646c84e0acaf0df42bc87c8acab110c88b56538fb61e64b28c30d0ea5593e13783aaac9b1bf4aa0564b83da08dab24c78f0e39591e3a28348ac8b0c3c967834902ca048ab21c2110df60aeab20c915129d58fe3a187caac7b1e4c1c7932eac77059c2ca54eb8df653aaa94c7df2a5158e60dc8e80a8ef1a8ca3b868aabff57fc2195637859a0892086c143021704340858752ac23127c38d96108017002c00184df01761114b1ac8cb107958ce38a82deaa1f1b2c36c84d489b71ab4a8786b289a7136c36884d2ac63133c26186e6ac5f0c6c14183beac5b058c091562b8ce6089ab14c15f04b60da41d15627908204b2b12c6d30dca135ab11c16901c64d9ab10c341024957d624795f4ac3f1dd4337561d9196212ab0dc115065214e41a68c7885d7209c44282eaac035804430561980fa166ab0bc0770b35585609680090449584e36586d909ad58463809534ac1f05ac2cd560d810201e428b55d9861a5762b05c79d0e2a08d434256098dfe13063b987f886f3130426586e686e30de43a28370ac0f054c07c854f0261581617282fc821f043c04883b7031d580e4928938ac0321a411355ff8b2a140c22e55fd821e1d4aafdc1f1042d18f631e8594abf3198c10b55f78f6e15942cc55f58f861ac2af9c67f0d5957c60818122abdf199421b55ed898a10caaf5c4e70ae61172af4c091015d579e11495e590d22182af1c35903d608a2af0c40f260e1a7c21b55df8f861022aeec25f042d576e1308214abb31e4c1b95367807a4d9aaebc665087557562978752aba71d943b3875918f95746291851d1c1d573e3be857f0aa5573618492a4ab9703f409655c9811a02eaae3c031006a00cc893422b848a08aaae2c477201d570e8008f9f0ce6405aae0c827121e1a72adfc5230a3a3842aded5bd195e1da471655bd8eb61d74640548d8ec65232addc77b254956e6089802aa60f11f4983420383d6080aadbc2a9042956d6790832b1f1956ce01e803709a956c634687ccab5f10f42ac55ad82ce5082ad5ce4525e22e82a36c64728d956a605281c083f70c140fd8332ab4f0c741df55a584fe4e1aad1c57b023a568628e8542a6bf4d7c170559f81d202d2acec0e10169566e3868802ab33222c1975597823a0cbaa8cc57b0a3a) (ReplayFast.packedGroup 6 0xc0c1e2964eb09b0bcc600584b8ece22ac45493dd111619743d7832cb0930c0c13783ab115622a443b888b0ece0804a09832d05ce0df4201577b8c925deaabfc7df2afd611e24785188ceb192433a530d8c6e4c321a1c165068557fe23f95fea8ef1d14a3b55198ba25462a2ec77d28b950763ef941ca2df01348b748bd88da22f22c2c1530b09002e069800aabeb09a4afa54c98b9653229c9c765272525b612b896cb07f0c24c1f583d8e2260f21b6c15f06d9609e0a69826b0231214c0853b180924ec2c01c38d3005132e26484caaf87034cbe140a781ae029abb4c0d32ed15d9e23a97668acb122c2b2573f829a5cfab9dc2432e755ab601b96acac4709a4b11562b849258aaaf0c4892bc157de24795f6a8f71e3ca3d581f87b6540a2b4c1610ad15e26241981eabf3098cafc44a582d65e2204fc4a5013d5db631b976caf6709a4bd957b184ba5ec2bbec6432ef9080e1218202ae8b1b34ba2562182ca5882aecc38f2bb125663838958abd711fcaf5558f8bba563aadbc25f2b6d25463c08950928f051c4a349418f26250249bc7d7126d04a60b18128adfb034417796fd10fd58260479608ac97095cb25584582c657c204cc0e5013115d623e8574ae230384b885843890e5b6aa5ac7752969521e23e9486a67707b499d533388fa4cca992c03b2649610638d80c705c960fe13783ef075560f63ca9478b0170c4cc05583ba5b20eaac1cc17b0b4955261f49548b06f4e741d858358a2a200ab39c30d071a59cac19c48f0b3960c668c8d6b07da308a9d0c265274160be12f82128ad315a40a1582dac5e0efc13f8236912b250c44a8360aeb30594bac57cb88665f2c21b582b88ee037c40c582981da02d21b6c36d07461e440a15759aeb25e02c13c54f01fa04c2c12c041029a20a2c11c2490cb207ac10258218eda19aac0fc67f08bd607638d84f4abaf1224aeb581b8246508400f978504164c12c0cc0eb2fc9605e07684c92bd160560b397c70245604e36586db0575604601e80ed098e020c00e8434b01f131cbd052e984ce4ba204ec09d01361b9ac06c0f10a315e36076978cb0170c440155809881e57b2288c0e70a21601eb7b832ea76305749d853a986120d949d483aaa94f1f7ca535805892612dac01c30d2ce160063b5943aa9ab51d418094d4afff1cec3a187c8affb11fc22f57b7ab9203f4bdb56179066210405d800302590b8e03d961685bb0b8c36d82dcaff71a7cb054dc98c0618546e4569d8dee5a72bfcc27505e65a6c15f427b8f2609eabfbc30f07b24ae2265c7dd099602449c8976eafbb5f7426857f5862a52a2bf9c31504f55fc618a9454afdf194c327807f086d5fb61c6932eafd7058c09195f1020e16d2bf4c3c707595f9e07497e581224c12beac5bf2fa95f7ebed97deafc7381cbf0c5dd1cbd5f7ebef85dd03ca385213dc39506e9027e054827b013d360e2ef85dd1b055f7e0f28e88afbb1c0498284d2afb717442eb8e26afb3071c2da57d788861a3c88b57d58b96171470b57d390565f4647f8586af9f020403e8594af9b5b5434c55fd88ba5dcc2304111822257f2be5c6f90cd50a8e15186e6af9307ac11257c7803200440b3848b01055f162408082af870234bb457c18f761f0408257bf8f5a161ab92c0ed2e490b0e24793c485730ae436982c2af7b04c4bddd61d08915ee63ce86aeaf6f4b1c09648bd8a721034b0388bd08554f160b593c4af6b16bc2f557b382da1f0c1d157b18cfe08eabd7c489086d5eb62418460ad33084cb4c8216af5703a4bd4c4cd015d5e9e0b687c3091e1662bd2c0e9015d5e8e0749304af43103c23e8432af3f131c288579d890e1652bcdd5470e324e6cb4b82deaf3309a4041579782960954bcac12d07125e4e4518848af23021c06680baaf1f023c07080aeaf1b131c057578b84c64c2abc4c48b0c86166abc3c1032ec15e16008801901055e0e007801701054cb69968122af030414091577f80ee01ec2ce577d891603c42884411882210d2bbdc943124219e2bbcc125265b4cb408257778f221e3c230577584d21aba1a1c125066e0d0c3a957738e261a122b2c40f08661594983845d0f1e140c2c95457867e515abb8c33f262d5dbe04980950dcd5db624581610ac61652af7c4892bdd5dae16680b8ad2b095cb4a576989be02ea058c079010202c40118432aecf10343398446ac13038498253c5806e03a40414fa387d258226cbc4130871174e7d193c51b2e173c2e98d809f473e8c9e24d899b1217742e585df1b015cfe2a7812e814f0a3c053466380fa01fc33f86b08537091cb9f429385261aec14d43518cc60d42bb2c82711460e12bb1c87104515d860b38122aebf13cc22e52e780f64b9a9e5c24303d6081a16bc0db2795026604c82d701915d7623e84f3290d4ba607992e8abdb1214af6575b811a02e2bacc3432d8d252e4a5902b032a40dababc7730ee2085aab2c6ff0e7255928fbd1f72eab0dd411d438782aa0e1aba9c12702460d040b387caaea3025c9b0574f9ea618ac7a8574d9fc606547ac56adae2a5ab2ba2c6df2e895d2e1c796b6ae935cac7bd8fb706563c2aba3c0cf1de15d1616095dd057d5d0e0a380f902595d063a0874f03920deab9fc35507095cf6328973d1c4a10946d8573d8d1e36bc2128e20ae47193c64e571fae3e3ff4238900ea7cf)))) (q (q (ReplayFast.packedGroup 6 0x1e8430794deb21f126cc87596f8f4265bca6f47a38a3e1d6c181995f023a1e8c3d299718a8663ec197596f8f32201c9cd8e5d0e2e1854cad596d8fd21ae4c41595f8a3e04743ad830302f60f1ccaf85a70d8e1b0c96b83b0b2d717acbf0928aa6db258c474854292db528c18a896d07b20e34a6c949f0e6a1e74b4883bb2bb61b4c1a5936d2e620dc2cb4c68f2abd659e1c68404b2cb5fc4b48823892db5fd418a83d9071a5fb41b9973112d9658e72e8c971bc22ec49fc934329cd32563ad8c951c760474c5e596184e20ec2cafc3030eb6241c486882111d2222c9cb8543065e0ec43d386c5127565763ad851d0afa1df47ec8944b2b7378471e8e810936110ca2e557b84ea0bccabd595981de655e12c82fcb2ab1ce432793250691638e18b98e287d31dcc37f83e90fe565463ee85250f3e6542ca9c03b00720d3aca8c7732ca1116e22d879b0e2651e2a12c5e5284964560c4986c8cf3088c33c58798bca1fe2ad9c6fd062a128cc8a81890bca0a1414185b50c1a1d0c295852d2b6661e2c91c7d7114e648ac7cd39131f216d2485c17b0b8a242aca7c64f0ee255c228ac51527b15f86bea97e0a6f3121c2ce418d8fb61c649bc418b831a062c9b0594d8fb61c64989555b9932556c681489586122252ca5c7732861648ec9189429b9338c49fc8dc8b1f314ac29698f90dcd56ce03a806f0a2e56ca6e4c6171b9165260b8991eb28f50fc09759458afa64cac6ac09d31a9650e0d8904cb283241ca97593f82561552c31d86331b559863bf9660b27b16e49f255358dfe5594a9a526fa4da49bcc9dc48708754b8e9719804b273185c63758858a3e6212c9bc03d007619ba9c9c51f272564d6033802ab17b1474c5e59338886154ac98c51d29f564be25184d6827f04fc2948112aa871924aa1592d912225a2c95c2a9068d64a63a08315270e0614a05818126c163064ae89033146147c4b188e912ca2344c6098e6b21b0c243b0990cb24f18046f9580bb0161d4ac92c7610fa21474c5f59238d8a1cbc1d5590d8a3a6432c90c6590851647e2e1952eb107170cc41591d8eda5a32b1fc73b2c7d646e0cc9072b23304744fe591783120ef2c8ac189270d644e3c78682b2231cf43a287cab1ef15e4c7b590f8e1e24cac86c78b2549642e0bd98b6b1bf4b64481851f02f6637ac84c04b009a1a2ac83c22510de211aae6c77f2b9962de28f98b6b20b07b411c59038df24b2ac80c031006a151ac5fc649317d63fe0828126b1fb21c440d58fb91da223ac7cc28104fa00aaa9cc76f2a7163de08a8542b1eb24944ac58f38dde196a006c00d108d599eb3398e6b1e314fcc77c8ed127525b64b68346b1db05ecc6c98eba73a0ebac74c5250ea5639e2e0958ab1cb00a4217968cb1c70c6401558e1ad2a0c5c25558df8b4e1b1c1d754f98a3a53e2c6ec091031d636e11a8372b1b305ecc515863ac16618c94c51dda3ba06948a456e992064b64b7458d78966459ac6ac111031d634e89a9897206d561ec519587037d50cea198546b1a3496cb639150b19f60dcc5158cd8836151ac65c9030b4d6326c5d98c7915263162d386c31289630e28f817b310b62ecc51588184ea6214c40933b057563060cc8546b17f1e1c4a258bd8afa150ac5dc7d7120e24344a293970d8a0ecac51c5c1314562e628f85c5316f126c2d351378b82125c89b58b5807600dc15c54fb8efa53eac4fc5c1313d556e3bf955a912b192444a4297814a1bd414b51b5892612f289bd34f3145421e89b91b50332421ac59d151213606948f158b1836206cc8f158af82ca57c2c56c49b0b5162ae75698a99d361a3c75251b7a27646dc0cc908ab14f1924417489584462252c4fc765084a627cc51c51f314562968dd91d90326423ac51c4970b4d6286bb780aeb05720ccc15589facd2197ac4bc0eb0169625636586d909a1466ec4a98970352466ac4ec69f0f1e1a12c4dc11d228d61deb469877086562663b6869f29265026335866d08fa103c37c8432a337625c0ce919aa2b350248ac81a9035a40e2c4bd0fb032e4432c4ad1d7227606448db57cd88f25f32c49c1670249624602684590055623e18a93412822623612d8238b1174d3c2d3563381da5f92abdc2352c653f1e3ce957a9f873f1c7e1882eb113176c2e28d9eb10f4bc46db5885857e5e3c16e58838a3e169ac40c2bf2f1e54dac3fc34b2e624cbac3ec11d195961ee3a883b70b6961deb468081091261dac3cd40b00554db69b68238b0ef084c33557cb804e5f2ac3ad36d255319ac954866eb0e71e2c32484432ef624ec1af88f90ab15a36337968d042561c64928678b0df1de43c18e00b0db09fc9b7586b9d9261947a446c9892e1b2449993971212442ac34c773061e4a9ac33c8210b49619604880b2abb70c3cc328103259e576c1a55865861e591410a807d04c2048c1a5586384d2120c359489984e20c241118361059e21f444c56478e6a591ac1ec8091c494bf6375875f0cb907de11981f6882f00a420b983c8a1b143497e58618e6a1fcac2fcd4302f6382ac2ec6ff172d4e0e9c19576b0b74a64b05985989061172a29c4970b8e514ac2bc7f70fea1b2c39a8806b0ab1bb46c358538fa61c3413883f1126622ac48483b30e62169ac24c3c5309159ee05283d120f1024e05980932cf5614637f82792715613e0f28406ac9f) (q (ReplayFast.packedGroup 6 0x3fb61798fec992b32546ad954924de1bdcaa0861528e216dc9cd83090efe1f5c7408e3d3296325a937d26f1d15522696597a12911552673d95490a3e356c184877f24de1f5c64a875b0c8e20bc489996f2736657c37e95410fae59b2cb7c51f06121d6c3eb877f0c8e251448388a90a3e1f642e2817b321624dc2d38de5182e1b1c248871b125a54d41e58bb4b29704743249982b0931924a6258078dfe6202aa4d98924df0e0c680926f0ef2356c3eb8c951cba55241f2966caa9332549778d5b0ef249bc72e87d7192a39ecaa48bb107d259b6c388c96aa93147c184875b0fae1de4323894511526542937c38324de3402a8ec5252a3949be6ad8c950eb60c2493787710dee4bbcab3954107862ec464b995107020474c03526f9ab60fbc64a8e7b24de0f9c1f28bb12cda325a937cd5b07de32543ec926f17621bfcab295492ace325c39a8381078e047492b9759228d49be6ad83ef1cf632543ad984932a20f2c64b88ab32964f746d19351084a1eb4937595f9cf6368c56f8e80b2a30f2cc1f588185e66202ca7c11d3305638634786ef2b6561ce11188a9112e0d82c38c5c532bd618608e998c9c63147c28e8e3099ff25c44014aef823a20bc5774c95870634047448c951ab633fcc30939b30e250bc72e861732b561c61f68c12aa37258c4ae89451206546ac30c60f19fd5b9e383987299ff0e0c67f83ef29c23a3ab21c1f9053123dec3888f6ab9b5b9c6ae4c95870632546ad95bb1a023a2430385dd079e643471e4cff99fe340aaddd4e11d11505645783b2a6af0b7412e945e9fdb09d4b214cff9012341264ad415192a356cbf085eb1fda0e0c3ad8cff1a06397c3bf851f02f62514c5d88a926ad33febf083830eb6202467f8d052b76398267fd7e10eb64e6c67f8e5d2b77147c1e795cc99ff0e0c3ad8cf319fe147c1e795baadcf20246af4c95870632542f597e12dce0c246ad56e79a0632e41e7830331be49c461a895d07c6563c5ae544d82f64d5eb7383b2992b35441848cf299075c04093831d07752bbe444832e95bf1d6ca2649e786b625123d1d66112b90e0ecb798e12cee0f74369986113ce0474cb798e12b2605c44b683dd15be0e0c2e287a30a3e1d6c2d1890711d2150c2be998f25de38e24f3d8e132de564c0c08315281605c4b3b8283050a1b944b68adf15de1de41c185c50a3e1d6c4f38c83005615f449f890711d223d429f8553083610f4953873b08312b7ecb787a10f3e3254c70967726ae564cbfa831507ba5154369828505065c04a058141282206049a0988f2d2a0e4cca2803d13ce2684b08811d12ae2b7aca2c527312215dcc198682b1c31e8c6ad56118ee219bcc70968c98d723b42a14aef8f4665bc577999532a253046ad4aef8f4665bc3cf8c952c220474ca2967729825fd418a83dd050a0a0c5778af1176a149cca78c6b1cfd65163d186151abd584662494c1193532561868773332131ae1dd96912e02662a3d1c3830b8a1e8cb0887d518d6665c64a4e418dde20b264ac5c50faa390464d877d32bd31ae1c185c502f61e8cb08851f0faa4e6c30b85a3120e23a447a8c950ef6657c641994518d51e8eb0883830faa171430a87a3332f1de4caf8c968f4717143ea8c9b078e1e8acc9c94510421b0c2d35981813a063ab08d96f07ca0c343b9838d06965cc41a499930706167c3ec97ed06e21d043cc879d04ae07b411c99810cae4c947d185e92c221862ccad96f07ca0c343b9838d06965cc4bf687991d15664ecb78773061a1e7ccc8c38d07ca61facc0d96f07ca6602cc7c6571a92320cb3b95932fea0f7408e82832e02662c5cf59519abe5fd4ca857a581225e92cc2c303066565463d0859332de326c6af8bb51c8204741e8959307ba15f4b80914eb0f30f94977586384324af2c01d6c72e0a1012ad9c2012abe454e48c83328d2b149c2bb43838d2a662472e838322a65fd46ad51538706454c6ad8bb11b4625b49788c96a8672dc49788d26a2a70e0ccb795b31ab50e0e3bc87d332de1d6c1c186ff07ce50cc64b811d078e0c0cc018da30bb666143cf87f30e7a454c60983f1129222ac45493dd11164d443d7832ea2a7195c3d0986305e6101c74086a92e0a454ac01c5e50fed454e3479152a8670f9cab2830d0ee60e347d1980332a20d2c2db85e503f238f408a8da32a5a14742129432870765bc3ad8ae715c62ec41e59879192e04741c192f1331a146c6d18171094617942da5879861a1dcc1c683e5069207e440f8da30dfa61e2cc6c30304de08041d896f70665662e10c895784020f448914695b2de1a541e183dd07ce0f94cc487791cba356c73d8bb1192e1dc437b826f023a662c6d185db0c1238f428e857d12ad662e3b8943092af02943ad854311d623bc476887710b2255c9578297038207e417381d90cd61024346837d0f69662672e860f1d15661e3be99828d2b1a5473d59858f4238f42c9857d1fb2660e3ad851d0afa4eb641793acb3034bbc73d597f8dfe1fda1c1c3c5070559b6377966cb2fb241c2d0597b8a864e3c2d059798dca0b82b36c303078a593c100984aa89f1094b3693508d2b4bbccb74383860609bc3bc87d30c8e1bbc10089390e664f7443b8891272e557ca098299065a0eac34a869301ae0e0c1f8944eb2ef4c941b85975a5b2244acb9c30d071a0dcacb7ce8932de) (ReplayFast.packedGroup 6 0x621602280410aad620628f851d1c6d615637b9936b09f1094c02482390464aba260c3e5098161363028df2a5c7124c971580589ee6012bf4c3ed17ad5c0e1f68692ab1b22a41d8556ba72e0ec2aadc90f10354fbe18493eeaab309c41d55449a8922e9aa65cbad07d2324aa24c3e91919508e20784348b53229c48285a8a62715fc7014e838fba194438a93129c270534b814365808601041b24bab82f65fa22d4d5590b51279e32386ed13cd2b4e36c84d893cf1f5c386827112651a4e0bd87d70eb6147c7414515a892200a24cc5152fc107f60fe8809101a12641c18e16893307f44048bab07de1264738817b0d2620243bf939712ee5f8449bc6011be11a4eca88937178253ec611449983fa2024406859f2ab6389a0fec4992a8207f434983cb30b91a4e24c95410dfa2eac406877332ba559c0fe83ef0efe0c243ad83cb17062e9cc5c9884893307f4406849907060f1c63b449983fa55ac5d581fd083a1bfc3fb85e3257e0fbc3bf83090eb60f1c63098c3191910761e583c7169907f65d5995b1c261dccaa095670fea16dc37e86e917564bbc1f7877f061207f45db8ba7170662e4c2e8759310907f6c1f88ad104207f470598f11b0d07f63ad983f115a2084454877f06121f5cc5e875b307e22a447488ab11a24f744068d9b159e39945698425103e5634052935113ce07f420e84bd097e1a4c24c4e13901a653c709995b17564bbc95f942330ba1fdc2db83a51c162e5c70d8d8730be191cc2a849730a66134c275423b102384ccad996326921b1c13583ef29962eac95f92ef192a05ec44693dd11a22e9c6cd8e650dfe176ca11588198f62eac95f995b25de0fbc3bf83090fae1d6cc4098bb299605ec64658bb9152251428f8c8c9c272eac977880d061260fc709983f115a2084cad8bab25de0c2495f98bb309665ac6c298f11c1165aec1f99639152222c64a58bbb07e22b441098bb18aa63c463a58bb851262eacaec7f50bc6653acadc80d0bf2653e1c18e149c27384cc25838318ed384e1c18e12b18b031c179871b2a6d558e9cb8977115a208429188030d7e16a25d5d56317562024713560183d65804103556397560f94ab1875d18f5558e1f3880d17566314ab18e14b1e317240bd937eaac70f945d58c7b07022eac1e18309172e382cc1f88ab1152612c468888b1c360cb43b886f728e207e4a1d85b70cde361c20d84970dea558ac62c3e7101a2eac1f28e1517560f0c2f185f528e231ecc628b9707860fbc3bf983f31934e5c4bb97e0b18b0c245c78de7309660fa4b0d76f12c1526649c87ad293162f628f817b3189612e10086ef30952eae5d5944f901a0e0a5d5c3c30eb620241f7877f06121f5c2fc98bd289e0f8c738851f175605ec2e298c8a89f62f42fc88090efe1f5ca27987119552eae1f794cb307e05ec5d558c78b8a642ac5ec5f907860f9c1f298bb8eb61dfc18487d7317622a4456888b10423254646851f02f61714c6258bb87de532cc1f98b982f62e9ac40c6470d8a322cc768c5cafc31c2c401566f874a0faa64ac75b06123252ac6c26f2b1a65425fdc70d17f5591603c80770745556eaad944eab1b208c14b555b8bf20e0aa8ec29d05561b9a5fdc70b17f553ee179984ea89f2024738544d8c92580c9ff54338c8e1094c78526f8df24d94937802aa72b1becc40534f822a1e8a998c15b028549be21784d09f870f943b9954125aa1fd2741c5c53176631ca264e3184e2268a290c6512a39126629080df0926126440988db09f9372638a966e9ab350cc6ac4c958702322608e83c7065d2dfe13883090efe1d6c28e8945115224dc1d581a30336660a4f3c75b289d268e1d593950fd1254e092807d042d0e0e1c1926e8f471d6cc5e4383992a1d6c3bf996f29820e0c1e183d90f4632641c08301023a0cbc4448c890bd65f8472f87d50a3e3f0a3d1c7d1192a0e0c1ed83d9078665bca60877f0eb61e8464485eb2fc218542c98e310f46258c4ae88f5120637242be94fb32d640444f347a38fa21dfc3ad87e92b1e1ad45a58b9f0602653a1c1cc9532de53043bf83830eb61e8ca5492d329460bfc0b88c8912a6397c64c87d50a3e320c2f597e1023a3c6ccc1955b1c7e241c30898b91bc5254e644996f0c2a185c4a9871132b639723f2c6cb0fc9254e64a996f0f4609e44a947e5ac26136424285168f473254b48996f29821dfc1c1875b273652fcac6823f02e232242f597e10f46305472f8e830faa147ca9786490446241c4a2923506b607448bf47a3992a65bca608c892fc217acac681710eb61e843e887e51346164c71887a3323e241c41089672b1e2d2c5cf830107aa65724d1c61132c51f9664a996f29823224bf085eb2b1a05c4a5f939b266209ac4d18093038e1014c5798b30fca0f5c3e88b3b174a2dfc5d7991f092e1924384934e934765bc64a934d2d225634aed9645041e4cc437286d3061e654ca608c892fc217ac0e38405080e0e6cc5798192c4a136424296890106268c1eb98b29913183ccb747a38fa232243d18ba4b3170994994598980ee0bf2b22c30f069e040cb22596f992a56ec1ee969132de320cc2892ef0432325c5d892bd1cf565be64a98692b753f0eb308fc32d8e3c6a3d1c3d329ce3f743d1595f8e163782b36c049008e075aaccd59912c555262ce8576992b3254937c3831a01))) (q (ReplayFast.packedGroup 6 0x24bc9c989090f5a4f749a859cd8dde4c52ce5d4d9184567261f182bab38f09c497059c58e1a3002ad0c57b2b41670e39e99aab38318d42da4beb97c20fbc5f558c181d657a2c51c4250dd6562cc6087e9033e06c4c51938f334566fe05290a6b37b09c4c8759bba7f2170ca2352fb8b960f3c97d52e3884a1bb42e692e2b3671e1440156d58a3a5b52cd1c51f084a17042a356d58af614faaaac7d30e16124c49988ab12e655541d552e389ee4b8a25bc4970b82147c37684250fa6191ccd1892f2726242448393dd11a224cc4749351097a12dc3828547049e11e406c81532da9599e21296672a5954863b79521336564ce095821d11ef23dc2ac583d8fa60c2496b9348aa4364cc3b7983d1cde17e4a9059b987b259e272bc57b1cad66d61c68402b07b64cc3b7983d2a4266d2c1ec60132661dbc3b999b9307a38aacdcc7750eaa66d437585c3337266ec9fc882112ce0f3c3f459bb8ede37bacdcd9b50eea1bacc9986470ede37bc3e9870b09364fe448489331ad266de135949eb36b1dbccd9c7731d5964ce3b799b3336a38943b786170c0639bc28f8e871bde64f448388f50c2a4e6c7288ea32b021e1cc9958f5b1ea2422cdac76f1d5d66ce3b7860f1d5d669e17e84088eeb1dbc3ba8e99334e1dd470d59b18e7a1cd4c6d59ad806200d42a459a7b35a1dd4cd38e9cb35b66b4cc859af87b20eea9a6c3d92699669e40499a6b35b203ccd359ab871a4d02cd4c14b2ec951662e2817b127e5164c9859a78ee61dd474d5835b06a24facd2c07f00fa1ab43e6548589ee124ca42556f925e24244688497084a1bb4ab79392adab5b5434d59a3925e59a4a9659a189021182bccc48d2f31667e2e59888b33b04d41c98374adc764f408e851f2dc5666e1808769128566662469460b31f0084012818e85ab09640f982d5046d4eae12193aaac2b21144369614b2d3021c05c59558ed61fc2c94c2ad303164860b1931ab217419c0d9910e9617029437a8b0a98d731ac44758e58166619414283beb16301dc09254ab84fe52aac44c52327b161ce4b186b528e9615e0bd85bf2d45562e2e4958ab0a34d74b4a8684ac03090cb00584f8dde65a2c26c74f32a9601e23a9920ae070694c5856238df26392005c46b00153fb61f18fecac371e0cbf045218fba1482a96c7652a5954d63ec9534aabf1b7cc9453518eca4d420fbc31703ed550e377955ea9ff0f84c2854d5808e588aa66c37d2c35532e1ed94fea9331d8ca6a54698d1a1a3c3418ea6a7db1bbcaaf820127d94e563478e9c8d27642c3494e959b6636e627b8df08d271a4c3078b7e994b1bb4c274b7f83fa32945bf8eb0992b0f1c1e58b5296ff0e0c2c0869316fe07f43bf83090fae17446da8e9517864e546568c951b72223472a88d1097661329cacdb507ca4bbc74e94990c12147472a4e9583fa2dfc6da875b07d2559c6568771023a325474e888f084a23b42a44db9823a3254c7d87a2994b17e43494b85861261cc9f746938d26203c1c186031709317e3ca92f6970b2e140fe8e72970b1a4c40783830c060c243bf81fd0eb62dfc3498db5079e532a349cb851ce22e143498c5f0a3a18547194c5f970a1a4c5bf877f06121f5c6cd85db2932399497783e5191a047464a888f11da18543d18e32983f2df41f48c58970b0c243bf875b170a532c3498b7f1b661dfc9cd87d730e21d6c30183831f8651a25c2c3c30a3e1a4c5bf875b0efe0c243eb8b850b825264c3898d90796241c9cd954318be2eec6528e951fda307a62fd8570c0617a25c2c3c30d262dfc3bf87d730e20f2c62f8b45170a180c7e14c5fa736147c5bf8db316fe1d6c1a992ef07d2601c62f469383fa39cc34993950eb61dfc1848db92997147c3eb817b31b25334c674db98a3e2dfc3ad81fd0efe0c243eb8b8704de62240bd97028d2707f47398b7f03fa1dfc3eb8db90d260f8c1f39871196136e63eb8db907d261c4631539583fa4e541e58bc2a72b0f0c5bf81fd0512663c3498e79078e532a349cb7f03fa1dfc18487d706a6147c2e094990d260fb4ccc9395300e3a82ccccc2b25de306acc7cdb907d20f1c631594b803e0322a4cc75b0c8e50cc21286ed293162ee28f85c32a361fa435a86b9128a241c9514b7fb31e664cccc998f27361854c5d877f06121f5ccb786fd3296183c3eb8e6b181a2dfc719594ba5ee1cd430787f11cd638cc2db994ab31f6664cc78383317607f408e8c950ba2223c47687a31ce6182472a598fb31e6666c5d877f332b1f5cc3858bba89a62eccca99978c1e3232c5dd44d0eb66654ccb8383273651a62dc851f06121f5c65194693175665e3019995a89a07f4656544da89a642e40783830c06642acc9c80f3323180c1c1590bb216203c1c1998f83fa65ae2fc8e72b217170c28f880f07061d6c0fe877f06121f5c30083cf02f637ccc859963920e24344a293970d8a0ec2a26c75b0efe1e84a2683830b02658c30a964d0b2665accb7c60f1ce165ae18487d70b3e147c2dc85eb2022251448385b93175658e0fe964d1d615c0e49688a9332622b2a26c6032899307e3bf83092e06307aa26c1fd317a3ac262fc77f06121f5c62e8c5f289a2f32caec5db0b8a31625bfc64916fd5136347944cb2b70f3c9f74b7f87da2dfac78c25f081562f63b9943ab17705eca9744c18dfa1302b2ec7732cb9) (q (ReplayFast.packedGroup 6 0x308413883af272e25a471294d732d961862fc8e6f321e35a40bd98611d5a172cca288212d4667fac30c26f07960a242fc8e6f02f61f54c308db10dea0294cf28ca907ca61ac71286c9100263b2cf2d8611b6209bc1e585f91cde05ec18198cf1c4961861e585f91cde05ec2f398bd287651c46548e250eaa618474c590f8bf239bccf299e9184218046f781e52fea2efccfa97f5177e09b43ea85cb0de6553c65494e712ca2574c8789030e5a4f62cfacead07ba659ccfb8ca8b3d36794cf48eaf0bf239bcbf895a502e20f74a6c97f51d5a32a45df85cb29ce2574481893f2d4639443098deeb3cb67d4cfd8ead03ca17e473799fd26f605c4cf299feb3fb67ec75685f91cde172ccfe8ca907b62efca73895d120618046f793e51c4967fe3008deeb3fb5364cfa59fbb0d253fc65499f7177d67e63ea851f0ed22bbacfbc3dd25de4afc74c8e2525e236c2cfad9cd33ea3ab40f283dd080a101cc3494ff04ca591417e59f5a9ae17e47378c211a2e0fcc386878503ca200c2e583f30f0a1f7c4b8896f112e241440e99f3177e09e41ed94a925a6528c20282ff02e232a41be83612d46537ca3a82231bde36c4374931f1d4567ce37983d70fd167c617983eab3df0fbcc8659ed823a4582cf5c7430ea266727d1cbbf1f4632a2cf4c7fb3399679e24d98892852138acf2d4d91952172cb518821303e259ca738bbeb3bf069484845a98a46558c2d483b312de676e3608802b39b180c75758ad8a4662b2ce1c47f08c166de1818763134566d61f199b4b017072420457598f0e5d62257c22d0fba1b74257980ab3571e044014b858f122e12cc9d64f295f4ac4b0d549b8a3e526a952c17b295d12fe39687210e4e1cbc95244b9897e1ae425c46af8ca2193c35749618fba2582cbfc3cd307d65161e686f304de22b44b385cb02f61fa439283b09c83191c3eb826f1c81616639287e8a7d7191c3768493105910563458685082a6162167c3ed27de088c9f582ceb24f098c10a58e986360a0c9b758a3aede02b219ac76307a2563c08e896311160cd2c47c201241d60b61008f80afaf240c94f85a50b461afc3948802aeb31c1c9a95687862a05043cf988f333a6512b3ac769023a0ccaad3c1272e02569aa90c6b928e9537e2ef86f128e9520e048802aa8e71f74c74413985be50e409c839306e151a61f3997ea69b1cc439483f1115e4cfa746d9d11d1a15ec72c52e3845a00ec01c834ca4e708b41a49759069d353618699aa92ab453c29d92728ee74e6c752435b8e0e5f5a116d2e32a4225543be835b045a1dcc39a86030706185c6a697ed02564dcc4798905101e4d326a6d52106b608b43018383101e35329a6cdf1327a39c2971c60f045933c632392e292ab25541ad822d2a421dcca349473269a33c2a39c35b045a664ca9054698c2a08b26a6c35b045a54843b9934d28b933c66a68cf0a8bb34643498d6a9a9b1a4c6a653ab80864eaa4aac22d2a420d6ccc89521101e1dcc39e99ab1ca50d6ea90835b101e255470a544d8e62168a4aac60304590d6e3b98e26845b0d6c1168e2891cf1a4c1e68b648eeb120c22f476f8c8e6732116c22d06b654843ba876f0eaa1cd447399db0dd6537c6da85f91ce607942e1945d1caa15f43be89551ada513468d97ed071a5cc4a41817b316e649aa2ed9db0ede17fca6f4955a9b20f64a51949f080a101c36986e506fa0e643da82fd12aa5a1c9ee967491cf0d6c3b98eb12a420d6c4738e55045a1dd49a8891b11a61d5439e85d93356346c3498d6d3372628c73948e7845a1dd4a9087550afa14742ed94368d131b94268422db3be1dd4ced95210d1e1a341ad873d0e6a38a47398ea70b8653841168df30d123954473868528ba62dc0b899ab03ca346ccf599e0a8bb54843ba835b0d1e3a9c34699df1ce608b46f999db1c521bac3e886471212679461299bd321e66dc6b648e7aa420d6c71486db11ce346c349949f1ad9239e1ad868933863952344c49b33b654843ba835b1c52170c28f868f1d4e1bac3e8868d0c8e1d5439e873b0e6a15f49fc8909120e66eca2e88e9078610f429f85430d121a0c20d811533ca1b6420c982d184a25b4cde8d6c845b54841ad868d0eea676c71499df1ce61a3c75394e10b86147c37587550e7a1cd4ab087131caa51a4342857d087a115ccf2947312c61fa41e1822d11e6239c2a18115305a25b41e78d6cb05b346cb25869333ce0d1c6b6825b305908b6a90877d06b638a42be851f0e7a1cd42ab812b2fda079468d99e90d26679c116982d1ad951cea90835b0eea38a439a9469087a39543be88f528e567a6cf48236b3d70f64c1699e987321012cf3c6931ada2c9c591818503025a4401559e5ac165364cf1cd1b33c31a4c6b659dfaa42676c2fc94e0b3bb1df4a394b7f9ae22dfc69059db8ee60d6c758506d814a41b40d3903ab3b30f0c1dd59d79aaa07f467c59d59a7e07f466d435baa4220241ad544f8532035c14a435b8ee60d6c7135381825623d49c0435b86b61dcccea89378bf239c21add52106b6513c3b9893686b717141ad59cb9a3207f46b5435b86b6147ca9087790ee61cf424c8e53335634640fe83f3339635aa1adc51f2a421de43e987750c8e1dcc3aa87350b8a12649f2890711ea2514c98812b06b65fb468c59d5a89e5482ce9c1fd19c167462c08382b39f) (ReplayFast.packedGroup 6 0x193c32887390d520974a325539891e1ab2105c1d9311e193c3a086df0e9e194439c9375312235b45df990f2a725d141a4820b28cb51943565745adca32b4ba281292e9154e6346864f1d3a19545e199270dde54e465687672e920c0c1e281152b65643e0ec988f31222efcc54c7410e721f1ac48c6df26ea35b43278e9d0ca23a9c36687390f421a3c3548fe30fe60f3c758588f8c9e3a743288ea70dbe1b341ca838d0d522efcb5b8cad0d1e3e347ba820107f60ffcc3ec2bb178561ae77c8ff305963ecac2cc48b0a2d5896b128e86ad0f61f47145529891a1abaa71ccaf023a38b2a05d40b0c5e18b494a5411977e203cc54540ba3fe18a48fd537d845a654ca94536d8bfe1a5258bd36d2b1d2c16a7094e3162d1a566a69387160a26843cf831528164df4b63869530da63a49b7813f0db65a1a34ad37d0c2a4e1c582941104b6060434a99652b770f74a7654e3901a56eaa70d4e329c23ac2a71ce8729c63acab12c3831c31558eb128542a70f0a140c293868d2b2684a0882330f3e0c54a058527028217fc01586952ac63f1c58296870b3a1b649e7556393421e7c18a940b26fa50440a0816d2ac606140c08694a747122c9d15563a6fa05940b689a12822096c3cf8315281605049b79563027e0a1434a58538bae5f542e88e0eaf8b47448eb828f20e55e2e1c18e868d2b1e7c11998910d295b8e8ae928b0a7249f2b12c62d037556661009124aac761b4c748238960b0e549be49a18c2a26845828b232a6b202458e4b05a6fa0e543048c2115b126864d08d4d26fa0e54a08825b0c2a00e401d83dd25de17fc58294d713ee2a9495e8afea9af2034a5f4b0580e201bc01c803b00ea27f458292bd155552fe1c18a9093434df41ca97f50c2a26dc4d7880d0bfe2682a58c5d12dc5510e18a92a6a79b1bec34f9820a75b56643f452c5b1c64b1246bc6ab11ae256288bc06d00d21652493c69f1acd23e638887953211105638a8235082a54d23d5c5231242249c48288f93112187c2a947a98f521eacb7347a98e0e110c88b87a92dcd4e0e01d978aa6a70c3ccdc52c1884a424a855c11d206d3e8e212948c9d5f510c05d4ead90122efa751c2f305793a6621299be862f1e7c18b87529cdf20345df4def86b208a26d8c04d2f8935a607580f32c4932a618799ae977f32a46b48c211cde12fc3078eaf321e30847378bbf1b6232a46b481890c1e12fc96094e31d592c663149286962f2c5c6108e6f163232a46b48bbf1b624a6c9614bbf9c4a2efc2588ca91ad2308473784bf0c360294307860d0c1237bc2878e5109ee538c75683dd0126164cac090aa9c4b32a46b48c21259a39ba654cc211cde18246544ca58b9a3292654cd171d5e12fcc358e251d461d943b48e9930f232a2751cc211cde3a8c2f28db10b6e3944712851d097e56049a98e990dee55049778ca907ce04745df854311d6234425d8fa2a6a730847378ea30bca36c42db8e511c4a147425f9581084a14fc47588d1194a3e8e3068dee9d4712fc72895810c36164c71285d11d4649e41e583c71f453a8e25f861b0b263944ac08e250ba2404428e8d171d5e1e0c3eb94711d320f94ae98ca9060604749d64d179842183c7374c21897e16fcc478d17298235a40bd939b279a3a8c484890d124a4e5ca58996d0c2a185c7288def0f0e5d64221870733ce66d41668c209a2f3ab4c2c882112ce2424492988f339a3944a6b8d6930a64e6c9c194bf1d46185c68b8c210f0e37bc387822326a5535e728852330b220844b3890d272e241cc4784bf0b7e1f540bd83cf328a2efc9cd8ea30c921e1cab194d70d761bac4a2892d1d320c0c68b96731951673630a988eb0b3623c25f85bf30b1623ec478d6902f612fc75794e31d5a4f34486939732da0fc440087ff184266d4a58c3c307ce0f945df94b1195166d60bd87d525de3a6432399b5177e0f2c13786ef07621b241818db12c9a32a2cdad2ef1d32191c1f482f31952100c71283c706060df4cfc596d82f652b45df83e919522eae1818baaa95b0f2ca56588f897e65b4a718ead07ba4bbc74c969130d253fc6548bbf04320f44c47596d9d5e65b461083f31a2e5fd45df84bf29c63ab41ee986925de5a446548e990432389464192bcb2db12fc75794d904fe32a4cb699b528aa0ef439e81d329c63ab4977938b2ace4f3474c86fd2d362efc48482011b620b9c1e88877014a0a4acdad90f097d65b625f817126f6643e1ee986b90163ab29e6c4bf0b7e54bc71248a5893624f49e69758852b25bc4538971111625cc43b93dd0dde09bc18183c50ece0804aa19349052a0cb4a2783330cbe11d412988a4b0c3148cc5f58598c2a185c72898891bdd614e1e183dd07b20f6c7568ca9177e1bcc3b185cb0fd1558ea6b87e8859f1c2416744bf897e3a1a97dc7832ac512fece685f91cde643c6b4817b30c22efcc2c8db1092e1724c358ead079e1bc425f8c2105e64beca29876307de32a4cda8d16897f0fc425f9852b0d717e47378497321e35a41f392ef29f63a6461086470dda614ac2cd861177e616475683e7257d6166c308bbf0bf239bcc878d6902f6172c1e7985907de0fc468b8c210c020bcc6f796a325f220844b399b519520c0ca9ed53d28e96166c878d6930d62434410939712ce0ebc1d686bb30b161ae2fc8e6f321e35a4b518def318a))))) (q (q (q (ReplayFast.packedGroup 6 0x4bf448a894f1a3654443da4f7f8c9e195410a8f8d051a2f0a44cc2210a9a3ecc6fe8fe3022e680c7d287390d9a1fcc36f874f0c9e1944b5b8f8d05760a34ba88bbd16ca51541118b408a9b37f408b9a030dbe193c36686510a9a22649ca8ea71a360e7411196b71eee0aec24a48998a9a37f41be81170dbe1d3c32882e707723a9c68d8d6d0f121c241f688988a9b3dfc2a6839d272915363a78dfd0dbe0ee417387390d9a1fcc1be864f2bba153474e8c251ada32b417983c9065a2f0a7bfc7390d9a37f43f9811734061b7c3278655272a3ac4612839f073a5d3410b8cad1ada0aec1e48f7e9bfb239c08b9a030c9e1954b9498431bfa4e54612839f073a085c08b864f0ca267a26fec11734065ca41fc82211f4a37f47d959e99d4e3a7468d8223311d67867548d1f044630a2b94c6d50dbe5ca2ba6c6d50dbe1d3cba648e78442045cd0187390e821f149ca8fa50daa1b7c3a7865111ce3a9c68d8223184a5d36a2a972987f20b7a473c2210e721d043e29395202e045c4738ffd2db6121480786291fb7346c25f99e11c5137f67ed8ff291cf088439c87410f8a4e5480b88e72e263c8429c8e2891cf088439c87410f8a4e5480b811734061b7c36693e71bfa5ca40b288e705760ffcaf8974d1ee9239e110811734064f9c4738dfd84421ce43a087c5272a405c2398035022e680c7d2804307f20fec7d98f751bfa055c16b48e78e721d0411087c5272a045c36687f31fc667a44738bc6b41718b47fc4dfd9bfa405ad04da091ffd681ed038f6aa72b193c3288bbf272a3a9aae2d5c508f611e480455c5ab8a405ab67c64f0ca65b3ad04d00f0ce63e72d03cf5d0ce63dd2d02c47508f63fe2d01c6510caa5a5ad00c6510ca61184302845eb3ff67fc70c85dd1d1d67fe2eb85d11c5d3e167fa86591f093e267c485391e0167f6b55986cb0fb288c58a822313955ca67f1874f0e720d3cada8f210a723202b79c33f2d8d5b96b798f74ad5706040c293609fb70b1c61242218daa088436f8651022e1954134823b05be67d41ce96ab28425a1c7538d1b2e5230927bfcf7f092b3a7424a8cac9f633ec47584221ad864fa413496ab26ce67d41ce96e52e42193c328946128de12342338fdb0f861e8408b865504761b7c3a783ff07f20ee411057e9afd231427cacd2118820f24661454d8c9e30ac6588d7105e661f2110c7390d9a1fcc08b864f0ca23a9c5928e9d1a3632b4a678eb11ada1d9c1e486eb1f2a3f4c110854cb3ef388c1118ce69fb71b54cfb86df0ca2045c32a826904760b7c7ed8d050c9e39fccfa868d06fa1d3c3668739073a0fe41798c9b0fe60ee45da83010ece3a3c7d893ecb3f7193c32899989fb719443278fdab3ef67d432881170caa09a411d864f073a5b94cfb8fdbb3323f6acfbc1170e9e193c3288e851cfe305c6828c9b04463e5c7bb83ed0402357ca548bb49fb767d41ce96e50f861b7c3a7864f0d9a1ce4b6883fb07fe1fcc1dc82bb1fb65d447c386291f113f6e7ed86291fad239e5e28b7711ce2e72cfac6510c9e1aa2cf4c3cb07ae35c2cf2c87b05316736aa199752c9d4ab695699bf834a064c77e46af84ce1abacdcc64f0caa135aba8cfb12ea232c27d8cfb107a60f3462859358caa194c0379934b36b085419e82beb35f097411c43259eb63d841928f64a55b4ab477f596d849a09447bc590f8e821ce43e458bf9f2219cc7de4435898e10d2c48c6510ca6159c230588f9eee19647cc56f3ade63d6ac3ed751178e0f147bf586b80820b5aba8cea104022f1ab60c7c90d5115367eb8fdb0fa2186c3228f650b6e03740ab87e92fa6258c2a698bea7d3193c328807b00f21ab23bac6510ca61dd29bac6a90e821ce40ff49178c9e195415384d784be085224ac20117850cb6181876704de0804a0993fb065908be36e864f0d9a194c242820b89ae10e208bc64f1d3a194475386df0d9a1954105811726ea35b4117840b07220e3448b821730f908be11786df022e4dd46b6864f1d3a1944753874f0caa1ce417a82f3042a2f0c48b8349195a0f149f4422f8dbe045c9ba8d6d0c9e3a743288ea70e821d3c32a822f1786245c24a8372922f0df41ca838d177e32b43ac868f078a0c0c9f6422f845e1b7c08b93751ada193c74e86511d4e1d043a7956505f23ac49b5837332e60e546568bbf07921a3c7f1422f8ca2193c354820b022e0e54328864f0d521d0439c840b03ff1f2424793f0822f194432781170d520e543a0874f28ca0dca08bc3c30416193c74e8b21164a2c8c3288ea70e9e08bc1be8395071a623c1fc8bbf2d6e32b43bd87590d1e3e340ff8fb30402036c5e194a92aca35b475883032d821bac2db87e9275a25944b1811727ba245c178865b08e61ed2117d751045e0204240848b090e193c74e8b271646194475387410daa1b7436f874f26825b2c1b98e5502764dac9b080c505c213d41798df3264a110c7c290050cb23fd2ba8c7410e725d163e596d7177d4d7e0849750845f2c9c59187410daa1b7c3a7822f26be4dac1ba8161010650e405f82e0a6bf1d043a78372845f082c3a0874f06e60964204420b8c9e3a745938b230ca23a9c3a0874f0e720764c47820b07fa0dd41b9815d28ca1f1c5df868f2e8a4d7c1178c25039261aa9afc6d50dbe4d7c9b5574587fa1b5436f808126d6072417054658e82) (ReplayFast.packedGroup 6 0x13cc2b98464a8cb51947f2815f00920d4c021886b2bba3e0c0f59637ac6e59be0ea8eecabbb09a4327865500765d2c041952908ce3fdc41280d901be538676695b71f553dde3278655048609147c18fab122e56dc7bb8ecca8cb193c328807b28ca0924a308ffca8cb032c03d8fe506a6010c435864f0ca220947988ffd2eea5d2c3e18f831ff207ac23b96371fee039c7764fb186a6210c7d8537584ca194432a823b1f6f0da41a98fb1ae863cca7cac043049220927c7c04300823e641b48f329eef06c47e74f0387fe3da2357cf030d5e0df410e87410e9e1ce47bb87c706e63ff432786511a26342e08b8d0a9eef193c32893f106fa1d0432786510e72123cb604f3188ce681423798911fe93c0e1aa8fe4994f1d3c39c8917069657725f7c3fd1f9d1abe5f787a10d5e123c3d88ff89837023cb494bef8f5e3ff25ebc08f01592c567a6978734152c4e8b78ff4844b091c1ac8224922b194432a82c5059a24524a7c6510caa02e4bb582c5122b08fc7cc4899819e036c772454d977e203473d42218e0a2ee20e7cead1d3504f63a0873928ca1f1a08bc68f177d03163288655022e04f444c80c50a9a08ecb668073160e6852062c899027a03147ca982d129e088436a86df0e9e08741af835505ca2c5479681cf26dd226609e982d129e088408b8899043a4dd448a9a0c91333e54cfe80c5074a08844a7982d1f62045c2a699e10daa04f436f82e1113210047db81c906ae3cc244cc0c533fa3e54b37454d827a088408b9375122a3e9209ec6551f2a193c0628219305a253c08b8651047e15347bb813d074a0fb4ba697e88a9b19547ca864f018a0864c16894f04420d547bd8bd70ca2045cc3e982d129e1b7c3a7889904464dbc58996aa827b194432a8117047e3e5432780c5043260b44a782210dbe1d3c7c88f7706ae3ca4024813d26de4a14b558f03065227f209ed7e9027a08045bb40c59f2a60b44a78221022e1d3c32886552952031411f97e918362fbc2a68f9106ae0e047948d6f03fe3e3a60dc94f305a0fb40628c24827b35941f68c1a818b253c7ca982d0442045c36a86df0d9a194432a865329c2613417998c52a6e0b7c15e80c504765b3401b802b0102117cd098f95305a253c1108651194e31cc48a8fc9200a0d5c2218f3d027a321ad0ac117129e3e54a70982d04423144d09c915342d2f5eba68bd6b09b1b5436f980b808e012c17254e18daa1b7c32893032bba0b7a7cac6510caa045ca70823f305a253c36f949f309a684c1ab83551e523e546128f8f9f1e253c11082cb30163b8a7cad82d129e66e47ca83ed1ad9684ea7086510dbe253ca4f982d0caa045c11f82211f222264612584d929e194432a811729c208fc110874f305a1ce41a6984d1f220d7cb988f2cb09b1ce4110874f069a194432a811729c208fcc16894f06ae0d54b988f28a9c3613408b86d50dbe0b7cb6699fd04421d0439c84090f8e0794a70584d8442045c36a86df0e9e1ce4cf082f305ca6134cdc804707fa0d34b04891526ea3dd404b8f5903263b62cfec6cd2a82253cc169a1333fa0fb4ab28221022e193c32886550432685411f97e92e9a3dec1aa8f76b42b685432a95650c9e0864c16894f0442045c48a9375342f3f24b648357250a3cf2d0ad82d342667f439c8221022e1d049ba87c7195e1a4c64053758daa1b7c32786512d9a4dd416f5a138e721b34d08c3dd0fe567f639c86cd0fe65594c16894f0442045c32786551aca2ddc1f2821918a2080448a99fcb41f0d7c7964b1596ee193c6b282210caa086458a8c50b09b1b5436f874f0e7261341a499b905bd68367e483551f4967f67bd8f8d06aa5b347bb59f789aa17c24a7c94f305b045c68d494f8c9e19444a789153059253e4a7822103ff1d0432786510e7207fc3e359e18ca2195412c823a960f67840258b069cdb39b47b04b078daa1b7c58399e18e9e67f24a7c94f022e2454cf04097807219543298097020600aacf4c6eb1d39678636a86df05be5b347f9582d8d523fcaba8c30904de268a4a7c94f18494bd696c92f4ae9b306c1008b40ae53069476056cd8ca21954adac25d047554461ea83c71ae14e567948f3d0ce63cd297ec6d50dbe0b7a7edcf431e460d647a34f9585e63092736d6cd1eb92c561008f7a929f253c1628e6d04462c52736c6510caa045c11f8f96929f253c6b64b7fad5e019cbf24b158ca2193c74b86df0e9e1954a4f94a9194e2ef410c982c929f245418486510caa045c162823f129e0f0caac88ab124a4ffc5bf8eab162a3e5a5bfc6cd2aca55045bf4b158ca22c4c3278e97162a09c418486550ca61d7c37589a30b6e39b496d93909cdb045c3288e6d0b8667da4a7c22108061ce43a08221129e1f1c3e48f7f891e37f6328864f27e12dfe32786511d2e2ef4ce68ca6929f194408b894f058a678434999f6929f24543288655022e0b1411f864f0d523e9248ac2210e821ce434687c7272922661f6854d9ace088c5f74221822e680c11086df0e9e193c36687391bfa1fcc2a68fa51fc622641dc8ff3122a57747ca8f8d06be5d4479e82f32fd24a14ada49159bfa1d3c36f83b90e721b343f9839d022e538430d8fda91cf2dfc71748999bfa08842a68fe30e721b343f988e70af20df408b86df0c9e19447d98899073a0e647bf82bb03f23a747588bbf0ebe)) (q (ReplayFast.packedGroup 6 0xbc06c819f1e663f3c02083fd15265b4cad68ff52de617c41a2846b1f764fd4cb6814b07152a4e1fd990e90df0a6c78888511ed2025c36e97ea90a3025c14d8f110dba1d3436688511ff616d426881ad02065ab476648519fee025c14d8f110b5e3d340ca81931f9e3b34b6e88511ff25b4cb9897612b5a3fd4b768f332de6007c1a2846b02923eec05697211f5665b416b4851909e0a6c78887410e7215e423b87c9282e0cfc42892851e6521460ab80fd10a21abc9e896f090a31944329854b0a9e5eb47fa484f909e3da4428886f1d0d228616596fc90df0a6c78896dd0c5a21ba428c84f1ed2025c4288ff50c12164c7fc99d11142025c2d78f4d05363c44b988f330a9e37e40c9862b162a3b347fb88a3899217c2450cff905363c4401c86dd0e9a19543298ffb0b6a188454992da90a3213c7b4809734025b4c241847f1ff23ff47fb862b1051213e4508097177e167c32886530c1a07340e381cb0c1211947768f4d1fca3ccc7fa808d01fa228c7e783a702fe213c428884510725cfcbe18ff9094a3fda451cfe5039a3bb406286d50dbe0ff47d582e1101a0b2c1c18bfe9143183c04bc94f012d21be7fc848b2e6920a632786512df5025e04b80c517de0a6c7888829101a21bc7a697871ff20a6c78886cd0e721fcc3d897711f7521be1c1874f0e7205ec9538d3e82eb04049b0409797de308414d8f11012e62a40ba882997de5f542f58ffa82eb1b3439c96f30fe5025e5f7829b1e22193c32896c311463fe424795f50d5a4fc47dd813d0482098c7d58f991f0607ac04b8eed059220a40a58359044a0e2443788a0812f0a6c78880971e9a05d40ea8f3302960d64bca48a3ad862fbc14d8f110e82193c32887390af21f24a30848d09063fdc31488a31dda025c7a6817b1a9253cc9424d499fea15e43a0874d0dbe1d3c79985770a9e4dbc6a448a38e821b5436e874d016e13d430c94f3250a15da1c5c29b1e22209c99c88a306a60e2cb6683211f324a14b964bef9eee3fec2f58f771ff62fbc58a8f6905363c44ab2916f1d9a6114b828f4d07ca067c7e74b15aaca076458a8ecd2dc23ec62649828962b0a6c788819316292fbe7bb8ffb05363c447db8ecd17de3da40d58fb09f6f559414d8f111f6e3da48b7c0e9260a007cb164fb7958e0a6c78896af1e9a06547d8cfcf05363c443a087391c0e5bcc1c18e870f920f94ad64f779eee5f8c7bb98529f1f1b34b534f778d9a16dcb534f03808e025a60dc6510ca6670a5f7d7050bd659342f44bc98072012408081c9283520a6b988f328d5f160cce88586864f62bc7dd429b853620a43578408853707947f28c1b1d9a0c9c3578fab10523eec0a887410e9e0a6c1a9837306ea4c645f781c9113a3d34776883301a20b2cbad429b98363b3401b86af1052045436a874d0dbe1d3c32886550ca60a6c0258bef047e0b8404781c92b710a6e3578fab10523eec7f28c1b1d9a0c9c0a881150e9e1ce47cc92fd058e0d5414d8bdb179222741a583e511622f8c40583f6983706647a681a5038e3da25f7c7410daa1b7c3a786510caa07140e182e106ea08fa589c7b1177d1abe3578ecd034a06c45f78f688d5f20a47dd86510caa2c4c3578f9904b208ec0e596ca96273da4b8481a732523f3a193c8291f76193c32a832106520c9c7c18fcf0566086248ac6550ca600dca41488184b20b649b54829910220a47b44881838e2202414c881105206940d48ecd302e3fea440cf4d2e12066c7bb48299102218c0188ff7122a2c4c7cc8c1b1e063eac7c78f69029e3f9412280431052220c16382ee9f1f3c0c7d58b131f323f9416386d50dbe0b7c3a786cd0e720fec7e783b90fe6308c1e78be89eef0fec7e74f039e063ddc0d28ecc9eef0fe432a864f2b6e3e0c5898f991102218c7e7973b05125a4c048819b1e99306e7fb864f0caa037c06980d91f563bb47668bd72b6e306c7e78f8305125cea589c9151fee096c9b58b1301be034c7d582d91dd92456233891496272c4cd0183691e66051c12d936b058a3e3c01888291056220c423937505de3eaa589c25b26d60b1432786551626211c41c8f771f560b647769969017a3b3426e84df2b6e3fd47c18775049e3ff27bbda030c9e194412582531f063ff4ba586a89103210c4408b139f6e680a440c84300623e6402188811e66051c7bb8b13104a3ec48b78ff69f63220479980f91f62210c245847f1ff25cfc7fa516f81be03747818faa9f633e644408f3310861d043a787470ca21ce49af8ff92dd645bc7fa8fb12c0d4d7e7cc88811e66210c0b6935f0a9618dc2ca535f81f2051c0988fb186be3f92589cf330ca2194c233891516263cc47fe846f1fea11842a589469e6309a43e195289627119c3a0874f0e8e194439c8ff908da5bac58949158c9e194448a8ff6910322047f2491588ee5c7c7fc87c32ee922067988881122a59ba4a7c7410daa201a440cf9911023ec47d58245129e3fdc177c0df05dd253e7cc8fb11f563cc43278651129e66647fe494f90d620d432995eb03aa3fd4776962b01a200144a74fb187fe0fe47b481a71f9d3cc67cc8fb11e62053c0e58f689e633f941a9886b0062193c32a8f7728ca3ff47988f952c6e07ac7c1803b2d6e098410a833d29463f3c9af8eed01a20334a70535f80921944329935f1e9a0e9c6b386731fea) (q (ReplayFast.packedGroup 6 0xc47004e4f9d9e011476987410e9a15dc75d854f157a5f4a724c7410dbe1d3c32786cd0ca219541208e4904a6095412782491f4e3dec7c88215122e329cb9891f69c93090432886551f920944123824d1f663e947c6823b194e5cc4b654327845e025c0d281931e420c9c7ac46918d2208bc7cc809704165b3cae288db045e035401780970c9e064c2ba96cf0c9e194cb6d843900fe12c458a8e01008a5bb4b988f129c03019447184fe962b3c54af88f5091b706941174691845e025c10596cf0d220694b86486f91b6025a348c22f012e082cb6796db00fe57c40c9974e8417025c58a820a8c4b09a49b344359d825c4c763420b812e193c32986cd086a1b741054435845e025c21a862501ba036c7bb900d1f5a023c05681af1fad189604b8f472db601ec036864f0aea21bc21a822f007a5ac431286911bf73d540c88f1c8d23065c0d48efc8c4b3804b9c874d2b8a18943a0864f0ca22dfcbf285772dda55947a58dfb1d9a17747248e4f15821a4434797d29e97380477d81a91f55380680981a91e3137ee3a087391bf61f147004f479f7a57c47de94211e8e08bc19f8f4b032e06547ef4175809205d27a3c22f10de3d1c0cb8ecc9e8f1d0443787390f963d1c5df4f4b9eaa06bc7a54fbdafde025a437c86f012d3eee3b395b29f6f036c06a8ec4808701140218f9a9f5721348014f9982ae05547e04f8384824dac9f34f7781ba5d1a7b4c7410e9e194432a97549e9b3e44d078fb89e8f3d4c7ac87b31e8d3cce36f864f0d9a195410c8ecb057d3c463289723022e328a709c0fd1c2537e62588438897f3d9c7ad88811eba03dc77f87410e9a1b7c3a787391e4a044c1bd835f3252589c7b2834f07722184195973b079630b2117c22f012e37e458a84be9e1f09a49944eed8f5e2efa6fcc097308621bc0e68df89d9b505c80c8d4920253b2e32a8653008e023c015874d0e9e07240e28112905320a47434df99df2505c7798d498f5a2efa610c871107521463a0864f0ca21ce432186a928c21f22427c36934052136809854f1e7520f61e687e889f714742a3438b8fce3d92117c09710a208bc1c58435097f610c25f438b9e7e00fc05b87410daa1b7432786530e723afc01792ad034203340cf98431ee23d947b796cf11b65bcc8f88f6d09ea3dac21c97af1ec21f2c26f84b11eea05643d9884e845f214404b864f0ca60e2c11798432d9e236c4268c212db610e4bd7846709f63524767819f1fa513ee2588d4909f63b440cf8fd689f7023406984df2ed220f447184fa9a931d0439c96f32e89308604b80b7007a1d043a6874f0e8e1ce40e5941f00da5b6a46ec8dd0336066476548dd9d72067c78748db8c9e15d2426cebd019a00bc04b822f2d9e3d4401f80b70daa1b7427a8f4f09be2134b6d8097007a1d043a6874f0e8e1ce403681cb283d21367a796cf1ea2610c7a984770e821d3432786510ca610e4bd7973109623d642bb8f23029a153c6e5884d1b990e2e04b865107164ccc30993068717025c4288d4910a2025c32786532e32610c3a686dd0b6a10d436a80b709ea37e43a08c2109620e2c069846b039615dc766861b09f2237446d884510665f0cbb48f531e46000cb9f4ecd8e821b5440386189ca3025c32786532e3137e632884dd2666193c3298e5108720e2e21a8f5101d21d0439c84cd201a068c0ce8fd71e2a610c0b1838b201e12246fc87c933e90e2e80487ad0d1a3ffc3a0874d0e720fec0e587cb1e6e15dc1c54e518ca2137499984df1a933d3c61084cd2006068c0ce8fd31e263524b6d4df984d25e14a2b4d49b08640043a0873909124014b7987cb1f7a1ecc5df4c218c9e194c21c4bef86ae5e5a21ac64f0ca6121421a422f845e5b6a5e4c64f0ca6024426694bb2f512dfe02481091229214604b8851162b1214b6d4a939dfe3dc40d98ebe90a3071c04b984310a121be32786532f5d214604b84bf897e5b6a427c64f0ca237b46f4884d8d224e9225fc4891eea3dbc3a087392da212fa193c103064d0e2e2a78e50864f5b6c14dc07f0245025e1c580971e9a0a6cbc38f10812f0c9c7fd8097032e3da204bc38b012e190c426438b864e3fec14d8f11109e0e2c00f81031e9a065c0d081a31ed23b347e7970501e22a4a1c5c32705363c447fd962d1ed20e2c0cb8f4c87170c9c14d8f112c5a3da41c58ffa909f0c9c4268645012d213619386cd0dba13447fd829b1e221ce4bf587f11b110c9e04b83270c6a3da2193c29b1e22213c7a69787064d12fe3e287ad097d0c9e14d8f11109a0c9a427c0970c6221347dd829b1e220654b798fce909b3fe404b861b0e821ce41be87b10f9212fa1d3c0472a2505fe2458594812f025c36e874d02fe3fec2da838b2fb23da21c5c29b1e2206bc0d68fcf1d9a2dfc1f196fe82ff213c04b829b1e221d0439c85af1e9a05fcbb0838b1ed206547e794570f910e2ebb0874129e65a3a0bfc0970b5e3d340bf884f0e82193c3288739003e5c947668193033e3da47e783fb27661f1c306960d0d5905fe04b859f05363c4432886531fee21447b4886f0b5e3d341c580e9039618340e686091e6611947768fe501fa3fd404697c3106e20d4422884d2e7e05fc7fc83a72c5a56b47e7801f15270f8c982438b812e21bc2d78f4d05363c444288f691fee213c3d087410dba1b3476684d51792) (ReplayFast.packedGroup 6 0x34c0bf8ed08d231a4476880d304163ada348c04f1d7e010c2068ebb00b201741058eb701a23b1427c8ed9038e3af407e812f108e231c22486731d8667841ff96ca8417013c0e68ebe809f017402180d5019e082c027971b1d6e13e44408ed91d860f04767840d0ce61a4475d81d31d7a03f445e8b1508925874b784b1587823b3c2a5854f1da618dc245963a917b013c06a86911d760174b8d80cf1d6e082c4408ec309f23b641e08ecf0ce622f4021840d008e032c3a786510e723ae448b854f1da6122c9d08ca71d8e0d34b658ec106520d6461c4917af76251a45ec0430c9e194401d8af30cb23b02348c04f01aa033c0ea8eb682eb3af40c88eb8809f082c06e804f1eee2f5c02388811fae3e740ba86910caa193cadb8f872d5e3c54b9d828930311a4606e804f04163ddc5eb8fd7032a3d420bac0dd009e082c7bb88811f3a011c01b808f26c203dc5eb886102ea3cdc0ad8fe882eb00dc5bf81752e39056e02c835f2c4d013e32a820b0c9e56dc06780430e821ce427c804f1df23b8432c86911dde056c48b8ef31792012ccf08353117a213c3e58ee7162a1ecc6f484430282391a45ecef31dde07640218edd117a3b6cb5781d69793033c02789171de61a447778043041613e477c86550c9e56dc77086590e82194439c8ee30ce62f243e28e92979313e43d68ef8962b3bcc77c87410c9e194439c87cb1dce2ad63d98e92922f033c02786911dde010c10584f91df2195432795b71dc2196401b80cb0ca2122c48b8edd10de3b8c3398af527425b2c77383591a0d245e245815b0086033c02786911dde103410584f91df2195432795b71dc2196401b80cb009205849d080831dce0964771867311b622fcc0384b10a25236e0f5805d00b621c4432890f04524f2c1c0869882b7033c02786910416195432795b71dc200dc46d976d006e013c32a820b0c9e56dc0678ee10d22236c02484dd1dde010c27c8ef90cb20174065874f0e723bcc48b8ab51dc6096442780831dce056ca668eda956b010c20686592ece231443188bb279610ac1908539250a3b6a48bc037009e1954105864f2b6e033c770869111b62dfc26e8eef008613e477c86590dbe1d3c3288507122e213c1fc8ee31dd60efcbb38673118a359c43193cb078a608a48bc0cf009e082c27c8ef90e821ce43e581dd1051236e26e80cf1dde010c10584f91df219643a0874d0c9e3b7446d848b0a0e3bcc2bb854f03ba38e246dc0cf1dba010c206820b09f23be432c805d0196193c32888db1de65bac2a784451c862ad4462867311763b8c21599e104b214e4b65808302ca3b6a46dc0cf1dba010c32c820b00b6032c327865110de3b8cbb3867311922bd443893a12bc63b9a437c04b33c24e84b65469189ce22621e0c4e91131013e0e9804e864f010c20d8f850ce6623a0bec785061216a2027c047006e023c9b0820b110213e432a864f2b6e013c065874f064e13b406482c507821a4444c886f01ee010c36e874d0ca23c8c7938f291e6a4e54b9281eb081a58ac6b385b502fa21aa44cc6510ca65ff2437c08f041600dc0ba80ad2e391a46105832709f2075479e417d808600d4327865103d6196440a817d1cc513e62468dfc864f023c065832709da032221ac40d08890c9e32a820b0c9e56dc0478047006e4d8407b874d0e9e04ac0899725064e220402d82c509f221240cb88711e863d0421a97c889f303dc1058881008e016406596f1025a152c60d84f906be0d647f38fb92e7e09940b293a31fd513e607b8f971f360d5cb9f8f911f3e0994be344358caa193cadb803700b6032c1af83591f023ee40f5826533f6059411380831fe611fc3398fe6864f082c440805900b6032c7c58fa103d613b406482c51fde0d7c117d9070259082e06d80dd11323edc7d6808f04165c947d7420b81b63edc44c80470352065c78396af1e89025e32786550482092c10b8f8a8087025cc2180970c9e194cbd780970416193c3299719045e0c9c0218435049e1a44120825309f25c3c48b97291e0113e636f864f0d9a19547bc99b52d6d10d619380430d22082c1178f21086a5adc19e81a71fc510d602d822f012e4f9c7c18f8d34060b14125835306d23ecc79e88812e863be4423819110723d64cb48bc91db10c9e0218691012e082c117864f0ca65c640b295f1086a0c9c76c4435ae26093c76081931e81010e3488097041608bc3278653008610d4b8c81651da657c40c98f52886b010c04b820b0c9e194c78c8439099a236c7694043812e082cb67822f03b25b4404b864f0ca637e404b820b2d9e08bc700820b012e5b3cae2869110de13e4021822f02ae0df47278e51086a392403288e303262c5478998af1e9d2c56b678ecd02ca13fc58a4ecd9e2a3bf426f81d31db53926021822f02ae0df421a806511c63922727c20b012e5b3cae2869110de010c11781570c9e194c018806511c6236cb8c8e49812e5b3c27f8ed089f3010c117815706fa025cb67864f0ca65b6c21c807f099a5c6c21a806511c613e47688193034a2c5221ac031006600bc21a8eb88087010c42796ec9c03032c7bb971b011e5ea2348c0970416193c3298e490d223804b8c8ed89c03025c1058e490d221d0439c87cb045e3e64b6795c50c9e194c21c8575096213347678ed31da23b1c02287b30c56037472797311d72)))) (q (q (ReplayFast.packedGroup 6 0xefc0ad96c71eca5b2c1928e6d079e30b202ec04f097e3cfc07e81cf0012016402e805b0196010c3a6874f0416006400f8113015e4c14b9284b11ee20e9c7af80d11dbe0f047b5840d07161dd424688bd1e1e3d8473681eb2c4e0b1444e88b92e220e2421385030b9e0e0a0f5c04f0012073c25f8f3f01fa082c3a6874f0226032c00f9305074e3d7c0688edf07163d6c00c8775117a3d740f583c11ed60a2402c8f611cda0894b13887110c221241019827064256b47b74775809e010c20d96e50ee922f6246825d26523da21c5c01f2e4a3dc4159838a8eeb013c004874d0dba007cb9285b51ee2193c2ee85cb1c110e9e00f97251ee23cfc05683a68417082c00444bf8012013c021841b0c9e194432a84bf1eda1dd448a80a30096013476f80d11ebe56dc27c96e5340e2bd23bac04f097e3db4004810303a63b7c0688f5f302e3dc477f9929036a3d9225fc009009e01643278655097d073e004804f00b2193c32a81cf0eea3db425fc0d301be3b7c7af80a31e0656dc25f47758012032c0e797e52aca013c021841b0e9e193c39c98171ee21dd40818eff0a7622f470e81b51eca0accb728f31069a5acc63f4775809e194448a80a300da012c0268b111dbe681c0688dfd1ebd073e00481cf0417028c0eb41cf839e013c79f80090196010c20d86dd0e9a1b7c3a786cd003e044c98297252aca3dc42da8775117a56b4245820b2dca37f4ce448bd80863dbc34885351836380c2a78f6a8eeb013c00f97251ee2032c98282b3074f068c7b2420b8c9e39a42df86371cf9073e0278f3f01fa00243a6874f0c9e19547b680d301be3b7c7af888101465824adb8bd702260a24ab281cf02b7013c7ad88811eba0c84101886102b63d9a0e7d6c72d9639b41928c3e814700dc32a8653074d0026105800901ae0334772804f039a3d7a004c04f039e00241a999e107fe3c947ae835f1ecd00260e7820b019a013c004888107fe3b7a004c1cf0eea13e405186911836013c02c805d00b6010c45e83ff1ede3d74d038f6b081a153c22497bd11920024bb148bd839e013c1ff8f24839f1dd427c80a30d22306c0e7820b019a013c3a086510e725b2c3e599e1117a253c46e8f391e7a3cb49ca88fa929f1d0439c87cb1ec219447b78f75340e23ee3d98d1291bb5b2ccf0874109f21ce43e5869118361944b6b8d1319de570c2a781cd1ddd22f6b6599e10e8213e439c87cb0d22306c46e88bd33725b5c74388fb06b20d5c7cb48fbaaca193c32894111e7922f63a087390f96193c328886f1e723cf49ca88fb156921be3a087390f9622f443748ddad9667847a648bd8086106c32783591f363e94c47854f0f66391a348c7410e9a1a442bb48998086193c7c4853933a23c8477d86591c8d21be7e083591f3d0c9e02187390e821f2c3278651064e3e2444c95c310de405a193c74f0e720d34327865119ba337c61883272d912266021853933a23bec67747758146073c10580d7019a03640278f6d1e6e3bc47d688811f3a0ffc7df96cb06b23efc80487410d9a1ce41fe894f0f921fcc06287b129ba3472051c20b01ae036402787751eda3eb41ff87410e722264240820b01b21dd406b8fad019a3bc44408f9d1e6e193c7df96cb06b237f480780a30f8e1ebc6854899841603643ba804f1eda035c7d683ff1efe082c06b80d91f5a033477888813412028e10580d901ae3eb40668ef111023e7479b804308361b7436684d50ca23efcb6583590146332a437c6591a0d1dd60e780cb0916145c3ba820b01ae03342768ee48eeb1dd40b581cf0416033406580430e82193c36686510e7213e443783c11dba3be41ff96cb1dce67847718359113236c412f8ee10cb233f41fe87c70fe6504244cc0430c9e00ec44c8a0e90df0ffc43784f92d9667849ca88bd11ba3be477786731dc522f6cf0874f0c9e00ec01c92e3117a0c9cc5f89eb07fa5caa45ec74f25c600e401d8fa52d923f241ac89ce90df13e4245874f0c9e194443783ff2d9622f446e803b00722bcc9718a1113da5b2447dc04308361964c4796bd06b23c9a46ec04709164ee4276960c917b5b2c021864f0ca23b7477c8ee31dce0d645098d07142219649dc825f1dc121be021864f0ca222044378ef900762bcc44cc6591dc11dd6245820b01ae033402780cb0086106c32786511dbe3d7c02383c109f222047ae9a070eea4e8401d96e515e51dd67ba8f250e82194439c8f612d961f1c1ac87af1a25073e10581cf0c6e036402786391ed9073e10580d9009e010c20d87410dba1d3432786cd0ca2194c39c88bd0aee17f42fd80c51132117c3ba84d51eda403c31a87f128de073a45ec20b009e22f446e8b1516fe23ec31d8f2496ff18ec7b74b158086106c36e86cd0c66136247dc61b01ae0334027805900ba010c32786510c763b7c7af8f6b09f22204206854f340e11246c78e431186109447d858291bb22f410580d7019a03640278f6d1e6e3ffc7788fad201222042a78f9d0dba1d3436f874f038a5d047f4936f1ea267041af8cb702f633a245ec20b01b2013c60d81e51ed9073eb9e81ce8417082c767804f1d7e5b4c0e68eb701a63b4460d869188fe5baa105c04f1d7e082c0e68eb68417082c0278ebf01a23b140e383fd11ba3af20bfc16b02fd082e75d804f1d7e058c348854b0a9e3b4c31c820b1d6e) (q (ReplayFast.packedGroup 6 0x1794896438bac9a27dc1e88aa5007200ec95d432b86b6284c32d8a9d071610941e0832b135e28744d394d907ca29241f783cb007a49b24d3d2f113ed0cae1e08a9d084a196c0388039007600f403989a7130a1a4c4c594d907ba0e8c4c183812282482c1959258934f196c50b8a9d0d26269ca6c8a42934f2a74212865b00e201cc1d189f1007600f41c089ec8717284c54e865b097e01c40398aff141e20a4a6c838b074627ac4d38381007200dc052811d206927b6100920a9343290c1c589aa8cb72a745148a2f14e22b442ed835b0ef212fc3e9892f120e23a432d89eb30e2047451e87a313422aca32dc92f120e23a448493dd0eb610943768adf0cb6668c346811d2c1627b2538c4bf15fe27dc56c8765084a147c49785c1120e23a4ac44a2994e2176c5144a71897e178c5178a3f15fe27dc9788e25135d28fea6b835a945328a4517c3e5074d28a625f83c1006e00f451489831d3227aa514c039007a28a421299ec945300e401b89a7014a04748214a21884a080490a4a1f807200dc01e904331ae4582509cb2b2a6a0d6a508c5392431282699e82dc940f09fc11a9840940b5ad495549fd85fe0ec24dbc3e5280d253e32393c0922b0804b3d48fb8dd21bacc9b8af891bb446c8388199234922f61ed84ca91471bc4a29435b86b64bfc591489da39e47f432c91ea91335a942d14881a23a646c8d3486f8bba6432426c3d102f666323e7c76d29651ea63e7920088c31364269849f0a2d0d6e1ad8b2287c340dc888819321f90d6e1f08071002a01d4aa3835b154a28b450387d70612180c2ce8a91285e183c544939b0c2e2a342bf8a9908c229c429184430f5249fa1adc35b109a180c743484db3220d6eaa3807100ea186c2ce886f0c2e21344408693140a0d6c62f8a1086b714742c0835a910314742c0954714524e6c51f835b86b6203c414484d909a50bc517484daa8e1a4c426486faa8e2874038806f00220054039807525ee4e6c3cb9301161e11840a18abf0af6185c5408443246e463c1af927e90a3110c9a2484da85e2822414c6910d261dd651e84bf14991a4650784bf143d0f8634895910d22551c13f877487170f841c547758e3201c4037807300ea4e6c980938c8d5300ec01e86e90cde54c2348caab165e1a44bf883c304fe5364b3b97f5166226dcc8c85dd288a258c47487a313422b0a348ca21165e2aaca6c89fd07020c04039807107461d6c13f99190d5216dc3488039006e40d41de913d038e1dd2354c039006e646481a86a9228a06dc89e469187860f741ed869116611dd60d5910e8d5300e41ee8b31323217748a24691936e1bcc9d645038eca50da27cd60b046a1f0c1b844cb85e662d225fc77130a91296186838d25c5109e2c4954487830f9c1c543a7845a0c34ca9438b84ea1bfcb9b43278096011c37286d905c90aee0729956844b097424195f2841711f4a1141eb83ca16520adc181063a61b2051d33d2a6e08da02ed5ad045a5e02027c07d01025084091822d2f950026027805d1e4a0024051815b1dba011cbc796092aca07ac79580df1e6e1324bef8f3a83d71d0432786510e72099c1ff82c32d81056e02e80d301a23cdc27c8f2a8147028c027805d1e4a00240ad8f3701a6037c76e8f2b2c12559479e87410c9e194439c83ff0f8e5044414415b8146013c02e8f250012056c264959f2aca17c20adc05d1e76013c79286cd0e7207aa051c04f00ba3c9431d805d0012013c79280a31e7a010c20d87410dba1b3439c8f3701a63b74bc784d10c7e3ce43e28d488147013c02e8f250012010c20d86dd0d9a082c79b80d31dba5e3c31a84d080bb0174051863b02b5082e246885083d71fc4bef415b8012028c1059829099258240f5815b01964c1436a84cb0d9a1ce43f8832483d70024051820b305213240659305003e5f940f5805d0c9e1954adb84f92d96678411286912c5a306c193886f1fb63f140ce8f0a844b13e43a0873909161f1c28b86130949082e02e822502d6028c245820b2aca07acbef859d03fe0e2a112c20b2aca07ac051805d00121d043a7864f0caa1ce43488c1b044a5f7c8099003109a0aecadb84f906921f2c80c970511325c5a15dc05d2aca082cbef822503d6028c00480cb02b61b3436f82bb006e1d3c39c83a706963cca1d3d78f02c65c9cc0d8f6925fa1404b8842258416559402e8009055a0894192838b9f5e03440e68ef4864b614cbea97e2844b1d3436e97d88417559405188a30011080e1f1812483d7028c02e8009040655940f58641114507ae02e80090406559401b86df0d9a0fec1ff82bb2e263b2c0f5420381460024c1484c91f1e002405198290992582402e83ff03d75f7c0adcfaf01a23bd2051c05d0012028c0ad81eb006e3b2a0adc0a30e9e1ce432a80090c9e056cadb834d00ba00dc32883fd1d965d240ff86a91e223be4069900e839f123c3e3859282b7028c02e8009006e3b2c0e740a380ba0024065874f0e72056c051801f260a5c14b38800900ba193c32a95b7039a073a051c1630e9e193c32a8739014604940e795b707fa0d220adc05d0012056c05181eb87fe073eb998ee501a63eb20add71300ba002406586df003e0fec1ff895a80bb0024027874d0dbe1d3c3278655039e12fc79f80fd00ba3db406980df1dbe3d7c44080a32c1256dc5eb81130512) (ReplayFast.packedGroup 6 0xaf615e826d097e0cac1f88af90796029401b803d06b627c41f292c115390d6e1e582011046593a195c0a5005a0cac1ad89f1006e00ec10092f12cf60f74516435b897e00e401b8a970eea27ac08e83dd06b50e2e08e835b87a240da195c27514850af600a89c083f71dacab3411b823a1e8a016c02d1539022e3b099ba805b0cac4ae92d912c6222c4b2887727ba00544e0870d057a285c4be87610fa600b40098073094a27c41ad8a432fea26ac379826d07a60e2c32382012a864aaca0989330532513c1298423083e022c75687a1128208e4338869b125224c4032811b066607ec183881287170af450b84a513e20e2c2998eac87170cac4ae92d9002a270415e8a1706b6290cbfa89ab130a2be47568015002600ec01e8073128208e43b6869f0cd90d6e1f8955086570af450b87611d5a4f6c4f8832b0bb21bc4a7387e913560f24bfa8a4286573ab415e8a1727b627c42998a670c8e1bac195958f13550cae00a89c10e1a1f4c01b803d2fea1c04521827107e255441e499b7115616dc499849109b10af6756801513821c341f98785057a257494f8802857b0af41e187610bba563c3f489ab0dd61f3c57c42bd807200ec2ee958f13561f3c57c86eb28ea501c4f84275807200ec11683d9259d00561ad8a9d002a1d8415e822d29b223ec13a838b1052290a15ec2bd04eb26ac1e08037007609d43808ea2857b267415e832b06b627c426587770f061e143c08691158a282c557899115991a4600a8a9d0b86539c4ae890327ca0d6c3c1899d15ca2ae42fd8a78899700544f883d3078212c415e8a9d06b61f4c56886910a3e170c3238a0f0402539c4b1895d1116253c4818a1d0606285c52199492b490f064db8a9d002a268453389b3078628bc265892f120e0d6c4d387850a3e1f4c1e08983139f0c044a749b7953a00544d08a6707ae26ca4c8c3951321269e1c58a171342005454e89a714ce26ce2e187610de2511c49749a7802a0f0c26597f1276a290a4d0c2bd15a1267600a880b06b526462c486a9b3621f2215ec6a9057a22f454e4985884a176450748bd823a27c2354ca9d002a1d84195835b007200ec11694d9073a0d1c1f1838b1356290c35488298bba284a1c5c32b27b6285a15ec38b10520af400a83cd074a2a7419588bd27b6177400a86f3153a1d841ad8a13142d22f614480150fc20fac45e89a70d2120a600a8a9d006e00ec4d5827509960f8c75186e90e02182455c83c114ce27c42ee851d1f450e2e1c589ab09960f6c52143c1865620a43b68af887170af41c5820107821a4245ec039006e029481b4691865614ce57c8a670eda28a21e0c5f9002a1f8454e806f00ea12c42ec85f10a32287a15ec015153a00e401d85dd225a0af42d790f6857b00e401d8a9d002a17748968037205e1f841ad8193221218d44db4015963a29c400a83a513422a74a6c88bd07ba0cac3b587f30dfa0af44f892f115390af601c803b13ae4af44c84015953a0cac1ad87d3057a1dd452686470eca0f044ce898b13a6080400a8a010f0a0c041e8811d25e20ccc5138889074e20bc28f8a32857b2c7415e83c10a6600544c24533857a0cac4ce8a9d002a1a444e78765023a4bc44268a03074e282a00ac32b0ed612fc038801500e601d4aa289230d5a4a6427c856730b618042ca42bd86b60fbc15e8a3f13562a7453887650c8e28bc1ad8785007200ec1378a6113f60f14100983d136614cc8914a61945e2a74195803b007a1dac3f986fd13e2299c1e28201084a484251fca3f14c229c658e84bf15f129861e1835b307e22a41848785153a1f4c3238765128a147c5308b1c94df08b4531c39d0f8d298654e832b133a2b441d389f114af4bc45334a3f86b60fbc15e89aa947b147c24c4a2f865600e401d9406936726cc4fd983f32ea4aaa15eca9d065600e401b803b007a09d41e084cb05e61f3c58183e3057a27ec08e870114de10948aa4a29807600f437c866e943b1da43e98785060220bc29983328f9f00ec01e87ce94270fbc1e69750941f539c9ea92aa93db1bd49c444b78eca12da4dbcb1d10162b924cec039007626da414c03b007a2be433786fb13550e2e52194d913e10cae1958ead06b50cae1c58a1306560f044d7432b94260e2c19583c1132a2644414898307ca2872414c3c1132a1bf41ad87790fa620a413f83dd271520a61d3899d30e2262a1c5c38b1639196e3c2983c874f1bf401b803d10510e2e25f832b06b61f4c01b803d07162a5c57f8a610ef21bf41d389eb0cb60f7451e9871159620a625185e509b1196e195838b097e298495f84bf147e2bfa1d3c3e529b20e9c414438b8716196c4f68a0f147e4afc4eb8a1da9b20e9c50b86931485283e52b964d13b527b632d80390076255c08e8a9c8cb7196c1f289a7840227c232dc3e513e20f741c58a4307861d64377835b03fa0c0c32d8a5714060474ad998e10d1a582c531465b87ba0f0c3ac835b006e0044007803b007a1bf44d3865b141e13644f684a3036606740c7904e941f179ca6b49ed806e0044007803b007a136483e84a30332063c8d6465b807200dc01d884d331a40bc32d8a8c934f1d641ad87790fa600e401b803b023a61c4cc6902f034244b42f28ad0871700e401b803b154a29b43b2964d13ee08041c583c307ba292408e884d331a40bc56c865b8342))) (q (ReplayFast.packedGroup 6 0x137c8694acd97d60fcc1f88cbe95971d7c9a34ac5aeb24d8cb0d4ac38c8e1d9c1808942957f1c64388823895735d5c3f94ab585520e34b4a4ab3801e122c9cc4aaf829604b2106c081098e02c4106843a809f013c03e808102465084013820f086d2aae3e898ba943b08b450e4aa58faa526a053c24b014d21363b3884c94271bcc509435b84de0d6a037c30300dd2a76187937c95333ab471344158f3a10522d4c7830b512a5e01993aa95230e0ccea4a8d8f0660d2544c7d533792a062dc956e94f31bbc7dd49a78ba2269a538c74900b929b63ef94aa865b0f14196483d8de620f218bc655062d299e386934c94c31d6ca7c4a578eca668a528c6ed2ccd29361f68b8493f71da44fd49f1878a27c2524c6ed313d10d62348434857f08b415f42bb85b20aea521c0cf2eb528fe3cc97ec946f0334cb4413f863204fa519c22d294d28be1169652869308b41a4434b845a0d2a516c22d2bf128a60b281670f99289e3b29432943f1bdcb084a1d861a61fa50bc22d2bb528463e894988fcb1b643f24a0f8faa546a505c5c92b0d280e973984694031d9c9f649fb860632224fbc7692b2d27c63b3998c93d71d74b3049e38b8a637a4edc48d2619275e20795fe93a71774a4649c9801e123c13393b885af094416b4351845a0d424e0c2a9303126de12f8402935f32bca718bc512ae3a7a4d5c6c70d8a1f5428f949b32f9269e3b495a2934720343f9876b177d062e007818b272126863cd9908933b1dac034804d009201b439a873b2a91266636586d109e926562e68425251d264639a873b0aed262e497966926a126162dd94290d550d36116834c9307003cc7184aa909f003c9764445801e5e62053c28f014e001410240079072231c05d800708890f7e236804501ba18ac1ef93d682bf003c1b4825b02be213c0258983046e08ec99e878f0216050c2b9856d0ea6372418f86a104fe54124c1c84f06d2057c12d802503ea0db40a1856d0ea525fe13083412d0a58824bec471006a03740aa882491f700bc0668818917b60a405782b12edd20a637a817b04de44da411c79f028215da3f5c4432b9d1ac603d80790d611f3e1b8953f06e91e96063871b28d51dd694090dd09be4a1a02ec16700b90e26123835907125e4c09946c985960b2491a4691a1aa434416390dc8bbf177c2ea8e8e8a930bcca9b82dd2676604a2a0c17b0761129618083810021107e0118027031d0f7e0199594869f08b4189834e8583053409742bf87be4b3a15cc5490e46150210bc6ff05720afc0f7821684eb003c04193a104ce1f1a03ac7152ff66274b4a989880e7003c02493d2807b034c26f80bc80770d5cba14039a50e428c259927c806f1d842e19447310500b6016912d0a6a44aa016c53b14210056acf9897080d004e36586db0581003e01b84a5002609d401b93db001e00f43af86eb005a005401c803b073a4f7c1a382ff07860f8c34880731392500c3644073806e0e749ef8745007a195c116807300ea107c3e346c9a80a268a13ac03704ea08b40168a510f1a0e743e38275005a294401e865700e601d420fd39b0d5900f601b803b007a107cb0f8af8883f1b2401b84a50027107c13a80128d9300b459186cb2d1509d613a8036801f003c58e4533a1ae493c166922280df1d8c3ba4037883e180c0078b1d0a661b24533841f00de00dc01e80750a2e2b94a87968b097d1dd61e48e308d93107c4f8800f163a1d8c30a860f15722b441ea93fc8a6700b430b8b22897f203c5df43c18a46169a038d64f04024bd2007c07113e2107c116800f32a61d141e04071801e107c03884618ed61e341e04423884618a4316911888474594317911a80e30c84007841f00e201cc21187f30d961184abb83a288c3003c21187f30dfe01bc00a807305fa100a211c735083e108c0378037007a01d440386db0e2e145ca8786cb001e5cdc29943c18fe61b2c403400f87ca003a1d3c1a50322414a167c271059d004e5218d17142e1a4c54e40118ece54ca007c00f083e1e343b594c1084612fc3ec80710022004c03980752736201c35686d512461f1418f932b0b29003e211807100ea0f9c2ce841f29821f8401c803b001e1dd451b8a2d1492274ca0c898a801f107c25f86c9001e27ac4fb89db13c60e9c4eb86070781003e364842300e201d41f384610b6e167420f94c10022003c3f587a50f9e063c1d385328f4b0c0c3eb8423297e2a7408e85b707ce107c01c8037007616048958f172082064c88d83fd07f644e48a18615051e1e94cc189988fd712fc57f8aa5135e2b6497883a714d91f3e18183e70d22108c03880750b3a0f0c25f8039076222b442b87cf023a06ec88199d10c5a3a1a3e7ca97154a612c4ca46c987ce12fc4f886c915fe2a944d795d3023a2132364c4bf0eba2a7457c88bd109a26aa348c01504e209bc4bf446187ce1a443f5846113e11a6e08e85d10b0245aa230c42300de00dc01e807508c214ca348c7f10dfa27c4299c4bf15f22a7452b89aa8997088cbac44238c06107e0168b22878301d42128071007200f42cc88bd157215f48af42bd8faa1b22016c02d163a0af43e989ab0dfe0fa4a3483e703f63894b9b89f10ef209e4a6b8a9d1486178cc388ad0857b12fc57c8a9d057a00e401d876514ce59341d389f1117a2b444ab884d07ba290a195c5c527c9) (q (ReplayFast.packedGroup 6 0x19ac491933326060acc85490830ce642c22f0c5e1147517062e086ed0cbe27e22f0cb0113d20f4e3b194df325a266a149c3c307ca0f741498a9b03f600cc01a83d3144a27444c4876909262c2a1e9c1fb006600d401885e10ed20c0c2498333111e23b41e982b88beb09bc14c43d3919e21540178035006207042fa899f07a6263a2fac031005e21540e08033006a2c2c3168a5c8bc300bc0198035006227544c089e5161609bc47492af057221e442b88d303820f4e31584b8852707ec3b59431052627844ec83d313a10a4e5678a9b005e00cc01a80310a3e1da42a3849311de215443a889106660c0c180898913fe070414981d905ce4f8a2ecc51d31dd171e4b18aca8b8300cc01a86eb195d15169ea8aca8a171e343e444bd81da144a249c0330062332a1e9c02f006205ec67e8d07037d0d763829654822f03ac17e40539612124c0298b1a80af1da4553405380a6180c590405380a629dc54d876116121c143c087d10c9217d4567851f126a170c47288e912064a7c41789632546647c40182ff0d7205c41d487e933b22902029c05300ae045c2fc8ac8822f045c54a4057961212f402b868d12b2248448285f9159e4fe454d40579612015c25e876d0fa2248c50a83d3135253ac4f78763060217e456785232dce0d721e9c3d30bf22b3a1e9c291137e0f4c379808b153513f63b193fc86bb148c22187810fa2586c562849912e21f8c47a94e506ba1562148c3f3052112f62ff8ab6822f1d8449a938f27f1015e58484931652180c2e040539612124c08b86ed00ae2ca43af8cb7123623b402985451545014e3768493165232dc48d88ed11a61d7c30d802f006a2a8c2ec84b9197e014a02bc1171612142c2f086ed196e246c46984bd1182258c476875f0c3600bc01a85c7097232fc0298a872a3e537c4ec405380a6015402b99ad0b0e23fc46f84fc8b8f176454385f3151512f60178035092e171c25e45e18ebe1bb465b891b11da2a6c2a2c0350062176427d450b89262c6a0f4c21d2801045e5848493022e2c6c01a80310dd61d7c65b891b11da17dc3f38a9b126a07a42bc85890a8a14742fc8aac83d31bac3af8cb7123623b446089630bc2244c48f81e90a16079432245e1926a00d401885b70bc21fa427d83d5155a547c4f041e98cae2c244bd81e90f9a1ab412e89bf0f9a1a349ff8a150f261f2439e940083d30e841cf81e90a1a19123f3c6eb196e246c476875f14aa24d43f38a5a926b170c67447e78bba00d401884fb0be629622fbc6eb196e23044b185f9159e17dc2e58aca8bef1f9ca3a83cf0bed0f4e1e983cd0bef2904a6c89ee822f29ac584849316521bac65b88c112c62474448887b1226247c3af85f7135a24d44fa8993138a266c52397f51436045c9ff499b806600c41e49984932700d402194750b962b5c756994d165924d6584893509262ca43758cb71182258c56585dd154524d6584849316521bac3af8cb7123a21ec44885f7135a528c1e78a468bef124c594802f006617dc4fa893507ae0a6249ac26f04da291ca6c89c48bef00bc019803107a60a64199826d0602271450d95470b833ab45964493805e00cc01a84930b822bf42fb8a6b0bce130495f946913ea0f0c1ee89ad2556291c377891d04de67922fbc4930b822bf42fb8ad70bc65974a3489f5135a4bc455145f78b822bf4017803314a22a8a2e0c77128e261e4a1d95670bc627d45358aa30b822b5a249c033006a00c40fd84930bee24d44c9899b159251c497798790b6e0f0c1ee89e115162c2c5188769111666124c9c4930bee24d40fd876b13262694c3c8af6934b00bc01889e913b24bbc1e183dd141605ec4e849938b8200bc01a8993152a1bd41e892ef2b160f744668a2b12064b64137910a8b83125c01780350b821da467488eb11ca234448184bd0dd21bd43f983dd31b2262249ad801006600c452d8a5f28e24bbcc3c85b707860f744ea8a55144a0c0c68945f7892607ec01780330bee24d44cd8a51132524d62fb8493006624d4545881f25e20f2c4f09869146124d6017803314a22a6a2fbd80114c9124e0fd98010ed6178c2fb94712cba65543fa86e907860f7449a849314c924d60198031130226944c487670606454c32f449396421c143e986490066345c13792af10ea21cc4608935092629d432f89ee94eb17d453a4d1793a228ec9788a2a9a27147c3b4990131f60cca32fc033006a1d9c32f4d0b8e620ec2683c8550a3e23a4c804cfd8e4a1c8c017803102f606fcb74885299d3147cc804cdf86664fec14c4ccb91d2222cc808731066532fe0178035236932de0198035195f1d7c32f445f847a08fc040802908bd329e0a6815321e5003e00793a2960f003c5834c89801e5aaa257c00f095d31fe0078db098bf003c9624139801e04e261cc00f24dd306e00798e297d7003c96d4bd7801e63e25e4c00f2abd1436007850c970b003c9d84b7f801e4e82598c00f25d12cbe007929a9657003cabf4b23801e532a293c00f0a4d2c76007943883d3003c0f44b15801e5072588c00f278d2c3e0078d9c9607003c9db4277801e09da57fc00f2539129e00784a695f3003c9b24af5801e4c72579c00f26412b96007930a95bf003c96f402b801e00aa041c00f01052a363868a8c95b31d143e4429184462b12146c291051a4072568d2432482) (ReplayFast.packedGroup 6 0x11661f8959a882b125c2e485a08757100c12f834886c70d8c095867485031e1409c88210fa616e428f85a10d7e1b0c401999b12dd04e630d87fb0fa622b444d89750dda20344059639177e1e3c09c88032fc21b0435e87030e1a64241408c231be20eac6b5827f29b2281c6558d19060210543ac8e9b0ece24ec28f8e26882b1e3c1be83a1073e0d8410e868b0d0a0b9416f80e515c90eae1d583c3075a0ecc68c43ad8f1e582c1ca92eb0d461a84cd88b0308050eae1d5934905fe346411a9400850325d42b3880d177e1dac3fa83c332aa1bf437f947110f2246cb2e83dd050231344bd8d2a8503159c4068bbf0ed61fd42df8854827320344058bbf0ace22b448d872b0f0a1e0c09c82810ed651c4caa87f50dfe0eb438f832107ba32f43b584148503184c7294139827225d43fe87850e561c9c406880b177e186c37687fb2c72159c45687d3050211646118df10cfa0e5424d993d12121d6474d876f17825fd46b5817b267d1d663c7869f0eda1f1a22cc7d30ace202c4068bbf0e4e1e143fe813905021cac456891b0ed651c4caa87f50dfe0eb438f8321082b248c1ee868d123d0eb61e1817b07590a0668c8cd317be655424d94690dd22d7c136882c827325d43fe87830f0a20344058bbf0c361bb43fd96390ace21e4456891b0eb204e468c8cd30ed651c4caa849b28d259743fa8d090dfa2d7c61d83c307ba3334720897a827322b44ba85671016186c37687fb2c7220345df87850f061d643c787153212246cb05823525325fec350841508b20e5409c83730502306a20ad60b0d1a394c20a8e4517425974aa18c848eb30b1426e8759140e4ddc3da8e5328d21f8c5d048738abe18621d9c30902f60eca3f1c17b2959159e3f18e6f0ed6159c43989810dfa68446a149818c36167c2f4497b96e6358448f82010d1a4abc49186c1336632f249acc8517a61e0cacd491f989a2dccaa18d6091a71dac9fa87c913921012439ce6f0c361f8c2cf887303f63f0c20e48738b6e197a42ac3c30cbf05ec4ba88ad075a1cc432f47e38ace19f64058e268acf1f8c13ec9750c36167c2b3867d0bd620345df861b0dda1fecb1c878f0ca2167c3ec87ed0fde1c7c19083dd07ce17a4c7f8b73263e047442a827d00ea0864acc8d6090ab2fa438688030f06184c6a5471f87ba0f94626467d82f619f22b3c97510e620345df861b0dda1fecb1c867d0a3e16dc456859f0e3e21d442a961b09321cac3c288d31a9632f494c8235072a55142b3837091a70f0c1d5826f07ce62e243ac61b0bd51c7e30d859f0bd625d4439880d177e19f428f85b710aa64f448388e902f61c7a42ac17b1a6919f630d859f0bd61f8c28f85b72fae214c472867d07ba2152439c61b0b3e4dc242ac7e712ea1bb46b385b7101a21545df871f97d21c341f28803189a1c7c3c2811d197a150c2bc954490ab2efc1e185b707ca0f9c62680752aba0474ab147e7901635aa3f1c59f0c3617ac30d92d513451ed65f48d35197a4ddc6a547598c2633b2376c705335519f62db97d711ca147c4ba88ad0c361fec32f83c30cfa1b0438283b30e4a0bfc181880b2c72203428f85b70eb22efc3768caa8eb3203428f92ef13462efc37e86ed193a2a0463046edaa0e63dc95c467d8b6e147c4ba88ad0cbe0f0c30d859f10061cac1d9826f0bd64bbc4d186ff0dfa2edc5408b828cbf22641d7872b33b517de47288890ed204744fd96570a8517d61ee92be8bc363acc5b40378b86126c01b98b70d7660da2ecd2c72f2117063ac96410f69151633e9302894316ec0bd98368927078c0f0808287a74c1c27a43a981e65a8421885168587128420c4293816602d400f9568837f00bc0198035006244b481784cd224d015ea78968a80a7014c14983c300ae0f6c1ec8b1b037e1bcc4d441bf837e27943b1947512c6124c54741bf837e21644b494750fd21d844ec41bf93de00c401781bf02e200cc3b1947512c6222c24983330602202c55495751429015e5208b0905260b0c1e983e300ae0f0c01780310a8a05ec1d485c108aa223c42b88ed03822b8c01a80310c5a0ae454d45c18fa2192401889e513c218244ef89d90f0e1d8428e98ef2b410ea6017803500620bfc18183a9061227341ca879306ea4a148ae9039099a45522a2c02f006206fc42a888b08aa27ba02bc3c3005e00cc0188aeb149627e41818545037e21544458057066515162a2817b1582182456d454586061f5c3248787154e12e64d387690bb10f4e14983c307d62c6c4d483d304de09b451a89bb25fe202c52743d38de60e74116802f00660a6443a887310ee4d5496c89650fd21c7c3928a4107560f4c97f878d100e1f1c381868d0cee0874aec89bf07da28521e9cb2110162b8a161c29307860b0c1f18a65163626a452086f1005e00cc2fa887910ee2594a228a8f006a00bc46984b910ae00c431795a885870a4c53283d30be20b0a22ac76313350f4e57589e507a628d2161c29314ca0fac1e182c30bc217042a28b1a85872c2401a8043005e00c43b686fb0bee0b0c965866b12464c0c15990831dae410c8588673145242a4bbc9307089e1154bbb42c38df61db401986a70cbe5c54159866f2d8a485c317862923a20b0c90c45f7961200bc019850f0bee197c159921709ee29da32fc02f006600d483e8665214d17de37d876d2596)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x509c00a92ef0f4210ec0f1884f14aa01cc02684db0b0a011c1464585a482460490f9245226a48fc924854f0ce61612543c3ef17b129263b5942714910a3614682cb17be45ec147904895030f2c4f0428d851a4334147902294eb031cb4d49b7a5de07ec53a821b073e26da53ad2ef03f60e74201840504be085401281f12c5a0d2a535c32d1c520fbc6a1432d996a33745ac832d186129961918d6c94bf1b4c365980a94bb4bbc3b595450f260e5449194670b8201244ef49e5966a0fcc5aa49e193c2279252dc035006600bc83d4a5994b2357c68283ed182d296652c8be507e632e252cc3f107de2f6a52ac23d15ea1e3c35096b90d05291e1ee8d2a94635a5410d82f505bd1ed60c485e88e4b0fbc1f68a30850307ec140896f114e1c94b278b828e4b0a044b888e912e64f743b587b50e621c941808a55148e32ccaa289230af21a34aa18d2928e216dc9598d22948f291c6664a5583f62d9c5238b568f6b07ec5c182811a560f7452a87450f6929569778da9253e1dac1e88a408a431e3c3b586f70eb21a7c1ca948886c31e141b042818502148430b8db494a3148c44c4a4facea55b415c4a4b8bd251c24dfc1f10cdd0a0651a8281137e368a520c6ef28a128ee3c78a3a937f593c454888b11d2361c1e283030ed6174408e89fb2cea269c1be81f9040236446d487910dee2902140ca35064207ec3b582811a560f743fa87f325de1b4cad38da91b0e04744df895706360862523c76b28850a0669583dd148e366c695876b0fe61b4cb3b8ccd0502361a524c5e90fe9291e51a832103f6349c1ee92ef1b4208043da831b04320f4490745218a42368a3fec17b2d4514866bd8a350ffa593c45688210ed6291c3fd99930e16200c37698571b221e140dc8d9b199a1484491948f0d1a67346d44a47ac9e22b44108db530ae183c6cd4a418f9219bc2bc841b057128ee34f98508ffb35ec3fe83231a551ff6b0d870b100629a46958d910eee1e143fe8ccc946b07ec5c14a31970e4bfc59b4a0586066734b27868d115622a43e693dd11160df45024a2b8c8e1f5c5a28b5717022dec5be83030ece1e2428f92d7175528a63188a258c1217a250dc17b0fc528560138029063d282e23482f0940f5e0cbc2818e93ff063cb3649f999660c0462149f5988a0c0465a49ef99860c0462849eb8d1a29e24f4c17b154a56324f2cb6507da2d024f0c3f107de2cca482c8a7120a05ec42a85a30d8e342a4e6d7311399277e1b884f904ba1ab24ecc769296127561f2996693a3677c8a349cdabb24c9446949c5862208524d6caa5120d1eae992834c895f1e2c11184430f565d621c7c22d071e1f1a1d7c27107e20eba256c4ad095d26a6939822d00fa0984bc0834a91a70c341c7834c8fef0f445bb4323a98261a41918cac8d2b08541cc98f08cf30c740c083ba894b1c2433c432387ba4bbc191445ba22606ac81c4323894a0c8c0fd89a92982116c5d683dd1c221daca1392f11b3d0cc619882368b83234c201445b8b821294a60832303f62e7410083dd0ed6509c6c583212d22024c22d45c187ba0c8c3b587f30da61fd4a1381fb064226a4a6085e92d220ef410c8171139a2f0a252d4c11d390cc612d825d0f8d0c8ea7f89a9298239cc4d694c106460c041988e9f07021dfca6083dd07a20c8470f811d33f23c34b638fb488b70864b3d4331935a08043b3864706460c043ea83212982271428f845b070227ac44496870661116e4d689c529821f54191851f08b6589428f82010ece191c18087d506425304a7183d1066629e4444868d120620bcc9e878b0f1237d472a95611d51116ea6085f5310e191c4f5888907a21292191c9ad29820c8c291851f1c3e080422d8ce70d2a3812191c3231389116e19094c107ba17d46c58ce72cee0f4405282830126086483c4323935a1fdca6083dd0b82343c19185f525e2333a191cd0f0402347c3b487d50b6e0c8406287d91a0a67441918d15135e333c37e83d12962335c24f931f14da0a0c22d82190b26484a4d7c425286a54b22e0c9ad07ba53043fb95932cee0a0c190821902e227343b485b7190626bcce885a3120e23a4b43854286471bbc10086470ed21dec347984f0b82244c48d882f11da0c8a4e6c32129820f742fa8c83257a36b41e8811d014a282a3fbc7f7135926ee3ea988a8fef530474e89cd137605c410083dd29821fdc71486fd149236d24e6c9a9298239ca4ddc3dd259126a61ee89bb13520c84a6094250fea1fdca34873d0da66394ad38e29178626946da49bb93762716a608e28937726eca60942d1d3926fe2d783be93771794a608db5135204742f285e307ba26ec37f81fb137e1cf4abe49bf884a16dc56f81f92a5a246c47682b933a22efa4ddc9a925e226b6a608bc293534d4ca608cac934b029408e85db2085268e03f94b6933f098c134834c80df0fb4037499b8606253a4c9c7052a19263e2448413086d262ebf483ef07e62f2a4c4c22f06920c4411b4981898e10ca4bdc02f01ae20aa44dc14d08da153c357487986ae077c9de8aae89ff037c27f4587829a161c9e882c090ab16fcc1c482d8c9e1db43a947fd862a1dac58a96768fc7524409c47b58ed64a9a395c3d915391b060b8893e8d7b262ca4b9392845f0c341a44005848a585441b80b900060014117467582ce5e722b3c35f0ab1) (ReplayFast.packedGroup 6 0x509c3c892b7192a49b24d5c9ab041626de0fd8b4c9357082c64683df0ed61fcc36983bd0a7a082c00a81fb18f63134137841d31d914f6105876b284e31843ec876b25de1fcc366820b135627740fd89b70a7a55141ef80150da61fd42db942713a22edc5bd851f140a0ef45b383c713c617da502c7450f1e0efc5158b6693bb63fcb6394210f1e66924e8c3d112ae626c6c2495787a208044ab91ab24060644acf91cc936f086cb32839f0f9914f64d583df041600543b587f30da64bbca1381fb18b236645be853d1a4a3604b1795a730c526ae3b587f50c62082c00a876b284e0f161408c6083e307c410c407186060f140384997a92a063a2e0c793072a170234acba71cca67346a94509841600543b5942703f60a045a245078a12141c041465d8eca1da465043df8ed6509c0fd986504160f7c98b80150cba116e22d906b23b606c4889445b93a2069c22d465d83ca292229ec3c514090f7e3b594270fea17a431a8404871718640e6899885371d9432e420b873a1dac3f986cd25de1fd40fd87d900e60e2c1a5820b2a0e1f34c9382630d5a009414d438b8e8a0c44c9393f4841701ccbb0805d02ce00943c882150d2a020431f859480e70e74b23834700ba53ca00ac76b0fe61b343ec89b7002a0e74b23834700ba1f2200ac76b0fe61b2cb458073195a07ec977876b0fe61b2cb45942700e638a4c01801504162edc6d680a50715082e0fd876b0fe61b2cb45942700e638a4c0189b704164af451a420b97864bc471440738ed61fcc36987f5284e082c2f4991700e60f7c29e892f989a0fbc61d453d8ed61fcc36987f5284e082c2f4991700e60f7c4db81fb002a4bbca3183ef0a7920066ac8d3e8a7b29546b043df83f61dac3c98395124629742e0826700ce0bf2105c1e504150cb65ac83ef16d5082e540807305ce1dac3f986cb2d161b4c36892ef284e07ec202837d073e0e8410583df065a14f41e88c31188a277464083f32d220ee41de8a9d179d14f65ac8b6b173a265c1f9969107722a8c1de43df84162a043b587f50bc61fcc365968b0da616dc977942703f60f7c29e8bb707a2317229ec7650c8e14f43ea851f10022d1463183cb0ffe2a52400c3c707a22d9c5ab8b87077a0c043ff8171154a650229ecb7d07a231621efc20b0ed61fd42f19803284e07ec00a87f30dd21b4c97783df084a14f440083b90e8a4adc35e906d169120064008b490796311a400c92f084a242448388d111d2639c0d88a568a7b0f7c1058a810ed61fd42f187f30d965a2c37485b703f614f41e383d116de2d545bb84970602147c3ea87650c8e1ffc40089aa8a7b0f7c212820b0ed6600ca1381fb002a1fcc36992ef07721d1495b811d207606ac88a43df84164bbc0fd8a8a84172a043b587f50bc6600c4db942703f600543f986cb2d161b4c9778a8f18f6082c5db8ca1186e317464587d30ffe0fbc052851f125e312c81b8ec907be241c1dc853d2d01082e3b587f5284e1fcc365968b15022a3c63d85e30da616dc32387650416318c6178c590fa61ffc1f7851f152b310c1dc83bd05fe05c449d836d904254ba105c1fb0ed61fd4a1387f3002a2a3c63d8405073e178c30d9803136e1b4c97787a1084a0f7c8ee820b327610ec95b843908ce1d14011802707720db40c793f321d6453c8a590fd01fa153c2c343dfa0f240dc8349093029e598c105993b0876427484a9099090a0f7c84b4a8f880a0df4540876b0fea178cc01807305ce26dca1381fb002a1fcc365968b0da61b442db92ef151e1d9c54d8301154e444489198d3065e08044448903152a2e545bd819326fd2a563b3832f111e23b43238aa9170e2a545be4aa994ae2e9a553c01530062a6c08e8aa6935726acb354011802224649554aa7880a0df41738015065a2a9c10091cd034a41e2553c40507420e7c00a8b9d132e2dac9f983f32d220ee4551cb39153b1d143a8831d030a0bdc95b802b161e106457287c495372a6c08e8cc5122a2d6254dd12304022d645ad8b5714ae4e3c4974a8f9502600c3b5942703f600549778bb7151e337466480a521552a3e0fd92ef176e10141be876b0fea178cc01807305ce509c3f986cb2d160c045478f0d31a602946d68d851b322a563ff99f8951f047470d4a8b976e0f4464e4a818ed61fd4aa2863f25d51c963928b5694d736b41f78cc8865b0e9471483ef065929565b98c4d122a34aa514cbe707e632ea4c5c98b18591ed603d808105f919ce2c28d6c80e71dac3f986cb0806101c1ca8673038a5a6ca1381e500e65a2c3fa8a650f6a1612339c073136e1daca1381fb0fe64bbc36983bd002a1b2cb458b730ce6314469689151ac919ce20386d3077a100c1ca8585039a5a6a2c2cbe907e632f2146d5791ab501ce20381e50ed61fcc039969b039a101a039c4070ed61fd4524970508060e541d0839f136e509c0fd80150fe61b2cb458073051a28a42ca428d80f6122c2408a55150227840e585af039a0a348429181243e44d486991b315a203341af81472f6d01ce3b587f30d965a2c201839507420e7c1be8407136e509c0fd801525de01cc03d8a5508ce2a04b8281cb039a0e9452c89e1051a481c8429181243e491489a90d314d600cc066804101f20534121835f0af65102039c1fb0ed61fcc365968b08060e5454089e1080e5c141d0839f136e)) (q (ReplayFast.packedGroup 6 0x2cc3f7976e86db0c5c00a83e519390c5e110836d075a082c0e08791002a0f0c3b585d1052e18246cd92f11cc908861d6861b04161e4400a83e507ba07ec3b587d90c9e1bdca3886690a4217a42929473044255141ca8923062e16343539877003a0cba1b6c36d038200541ee84330416291c00a4433a5e235821b6c3ad0c36082c3c8801507ca0f740fd876b0c9e1bdca3886690a4217a4a3982212a8a0e54491858d148a0db21d6c20b0f2200541f283dd03f61dac21985ff1892356451c864f0dee51c43348521075a17a2219c5ff041607043c8801507ca0f741e181fb0ed6325c5748da325e2176c73d82970c9e1bdc33485211cba0eb6a3982212a8a0e54491858d06db1a9c197420b8f2200541f283dd07861dacc0094310dfa65542db820b1cba325c14b8d5a863b0c0465c427d80960974041420b8ed600541f286fd32aa16dca1881c107ba0f0c105827d072a32346268c3b02f609bc496836d115909f6105876b002a0f9437e99550b6e50c40e083dd07863234626851f04de05ec30a8cad0fc6168c497890d26824e5c4fe420b8dfa6554105827d063a1daca1881c1075a0df41ca89fb19ea222496c9950875b1daca188ad50606047437e99550b6e07043c8801507864fd4a3387c90d1a15e42c68a791cca1a7c353832f19ea654445488e91116293a197c08303c61e440a093e3163a1f3a18ec01507ba1daca188d5284fb16dc0e08791002a0f741e1876b052e09f41be8395063a0c0465e431d8ed60a5c28f811d0ed20eb4197868d1112280448185a10d8667e43c28781124e32ea13ec015078616dc08e876b0f220a5c28f87d30ed20f743e485790a862394476890304fa1684361831d0ffe20ba18ec2ff06024d0465e420b84160c72213c64906fa0e54cfc878919850eb608e87690ed64fd43e2837d0af265c218ec61514c9082e37e99550b6e1daca188791002a0f0c14b86151ce5057e16e815f03ad07063c88015078607ec3b581c108660c7400a84270f22082c3b592b7038228d42ed811d03f62edc21283e50fb2010cc7f91610bd210cc1d68b5f08c20fbc3038bc288c300541f287d90ed6109402198ff22a910ce00a83dd13a1109e1d681fb04162edc0e08791002a0f741e1876b28764f842c492b70d1a1f241be96f30bfa109c5aa8b6706024d4448c89f6884f047432387690fae0c0c4fd888d11124f749a88b8716ae1c943c2915b22aa0f7e298882e875b07043b581fb002a0f741058bb712461a345b9879107860eb447593dd26a20f7a1d6c1c1023a1dac0fd801507ba082c5db95450af22dcc3c883c3075a0f7e51a831da8621bf4caa85b706390eb62ed84250571082e00a83dd03f6082c5b94363a98a59d2105c76b041650c4a3885b7002a07040fd879107860c765d382978606147c0bd96e90bed082e51a9471041618242db81c10f2207ec3b585e9084e2d6c28f98d9120617da105c6f70f2219a4a38864f002a0f941ee81fb0ed61f641a98221105a51cca4e85e92596162410587c884432854c3b8433137d082e34683530a4207041818791002a0f943ec876b0c9e63fca3883c303f60df41fd97b3041617a4292860717860fbc3c2811d13ee456c88988890c5a224c1b18bae841714840e083030fae51c43b48015078607ec2f185fd04162eb45de89f70a3e19243c494c484170c0c1f78785044233fc44589f6838300541f289b6802b07ec1058015169a070400a81fb172d070614b81fb25de00545db87670ed61fd418e85e30a1216dc212811d075a0f7c0e087310602151c47593dd26a21a344918b5e87bf1dac3fa831d0bc6005428481fb25de2edc3e987d706460f7a0e0c3ad023a1dac3fa831d0bc6005428481fb25de2edc21287670c8e16dc0e08ba10f0613ea0e0c3ad023a1dac3fa831d0bc6005428481fb25de2edc21282970ece191c10587f30d9a16dca1387d906460f7c1e381c10eee1e3427d8ba287bf2db45bb94850c162da21d6c60906390a5e0fd80150ed61fd418e85e31761070695b98ff2291005600a831d03820a5c1d6876b0fea178ca13828106b628121d6c76b0416509c630829703821dac3fa831d0bc6082c00a87f30dd24bbc0fd8c4d18f6107440f8461092a0f7c3b2826f13e6191caaa853d18de1bb4b1c83ad0c0a30ec642851d0cb514f613786472aaa31bc1ef860512690f7e4b9896f27ba229c9a883bfb2a21a344918c3a852f1dac3fa831d0fe61b4c2d783bc8383082c9778c9d0ed61fcc0e086d30416569c00a92ef03f62a2cc4d8e1a83831dac3fa820b002a16dc977942703f632746b08a8b1b52386c137964f014a047445588a9115a21dc4458857052e27ec9d781c085af055416b431d8b824bbc73289dd1356170429e83df041600543b587f30da64bbca1381fb06b6354cb1783bf04321d1418e89572b5a597a4eec5c103f62e9a27dc51d31de13ea2e0c3df0ed61fcc36983bd0b8214f44d589dd13c628169788d4293c717044ee92ef1ac1277600a89ab2c9e22b4410853d25de0d6cc6c8e1a8b831dac3fa85b7002a26ac29e84970b82274432fc17b078e619c32f49d183f62dca2e0c1fb25de2edc29e876b0b822ddc3c686bd16d5170623081fb173a26e44d5830325de2edc3b3853d002a17045b289d117461e2cc6149d18a7a07ec9778bb7173a109410580150ed6) (q (ReplayFast.packedGroup 6 0x20ba07ac3950ed61fc437e86cb2d16030c00a83dd01ea176c6668db507de34aa07ac20b0029030e1cf801507ca07eca38821b2de61dac3f886fd0022365cae387430d965a2c1fd83f9072a07041ee87a122b25674c3280b32d36008419880c1018603d42ed85d51c521284ce287c30d0a14c44018a9f30ba31ec14a8d4281eb07ec00a83dd07ca51c43b587f10dfa07041ca83f907f65bcc36580110a361d0c8ac959d2d3602cc010833130520df41e286450f861a1469587d71b0e55746668bf31b5e53bc44a40c39b52176c70d40c1a3ce45740c891c2802300543b587f10d960f940fd86fd0d9a5bcc1fd8395074207041ee87d900221eec3e1875301ea02cc061859509021a0c06040c3802a07ec3b587f10dfa0f741f283950fb21b3400887bb0ea603d40598a152de61f0c1fd83f9074207042c780c30183456400a81fb0ed61fc437e83dd07ca0e543ec86cd00221eec3a980f50166030207ac021077d030e36586850d0607d457a845d0662030cb4d40c18fb21dac3f886cd00221eec3a980150d965a2c37e86d307f20e541cf83dd017e0b7c0608d2b09f217345fa40c183f600541ee83950ed61fc4365968b01821bf4a38993b2de60f9407a82210bb6269427d4221802a1dac3f886cb2d160e54105c3dd086503d64c589a51a8503064f08460817f07d411d4011802a1dac3f886fd0d9a5bcc1fd8395038207ec3ec8011041602fc8ac959d30ca075a05fc1c1073e0e841ca801507f20fec3b587f128e200443ec86cd0f721d4c1ee83e5142a0a0410586cb2d161b4c18f80bf0d5a12342fe82df03ea56d205fc1fb002a0f741f281c1073e0e841ca83f907f61dac3f886cb2d1600443dc87d90d9a082ca388753142a0a0437e86d10d42642442780bf28ee117406085b52ebe139cc3280f48183088406040bf817e5a6a18fc7d90ed61fc436687530da61b443658a5905be07d411d831f0d420444bc285b501810a063dc86cb0c8a1234a309909088a141c073845d2d3651da008c0150ed61fc4365968b0dfa0f743e2878f0872004414083df1a5636d42e6c39507de3332284c01507ba38a469183ef19890f7e140876b002a1fc4365968b2de60fec1ca837d07ca0f740fd83df086738a46a183ef19c10f7e3b587c50eee51c42ed84330fae13ec3b4811d060627ec8b0916b1e360f7c44444fb89f6109465083ef186d13ee8b0892f2d0d10ce3b587f10dfa51c46b6892f0bb6200408e864522c260a421289a5176d0a063b580150fe21bf4b7983fb03f60a042199159094360a43228e148867176cb7142818ed61fc437e80152de60fec0fd82810c8a60a48ac4281802a0f941408c5a802300541fd8011086617448f3862d251510ce30d80150ed61fc4365968b07ca07eca3886fd072a0f74714802d075a350a016c01507ca0a0462a40118ed61fc437e802d1b0e17443b587f1002a0fe4008861b0dfa0fec219402d872a0e7c3b587c50f1e1fc4365801507f2004437e81fb28be567430d83fb005a1734219d40b14ea143a016c0150ed61fc4365968b07f60e541ee81fb1c520cb42ea80a5215e18b48394011894200543b587f10d965a2c1cf83e503f651c410d86fd2de60e541ee8a3509f614240088201005a10ca250c76b0fe21bf430d85fd0a1e0054365968b072a07041ee83c303f619cc30684a08bfb00543b587f10d965a2c37e83fb072a0f74a0585d10baa10ce71484331a4510e600a876b0fe21b2cb4586fd0da651c4b7983fb07f20e541cf83dd03f6106c21d843900f6121401480b50c8a08ec16f85fd0c0e00442ea940a802300543b587f10d965a2c37e9471072a0df41f283dd078628d427d850900220c0c4fc4607802a0fecb7991588bfb29648ac45c188d24cda2a3c3030612310229ec3ef185d128625083f107da346a298c7850f021e0c675452583ae031c30c431d86060c72284cc6318860fc45e644fb9a5236b41f88bf089f30fb41f88cce894327841378bdf07de0c2460584a1182111864f28b76878b00541f283c486db06640c991128183075c0608618862f039404142218222265a105c3a10f7204320e0c5ff0442185410584b1038200541f281fb062e0e541b68e29075b2e5c63d8ce11c360fbc1ad43178c2a070471481c1062e38521b6c60914950c5e3c8876b0f9216349fa94670442082c0e0801507ca0f741e18aa10baa0c5c58e840903c6020c12e81cd05b90c5e63d83030c120db2105c1c104160c5c6c3432f8092012c1b843178ed60eb418b9545072a248c0a0858b0b1a277c27c83710d4e012c1974317862e088418186fd32aa16dc3b59431038200541ee83c303f6382c0bd86131b821ff424d890d0cbe4e5ca52832c88670fc454343bf803e0c7a1b6ce0b1802617c1b643ad862e070411083030dfa65542db876b286200541e18e0b02f630041b6c3f114ce226218bc1c1062e18447144317b002070418b86151c310c5e11083030ed650c40e08015078607ec30a8b9d1c223714137817b306e615a110c1c1002a0f746a1420b838200541f28c7a8383082c18b801507ca318418b83ad041607043c8801507ca07ec3b586f504424adc1b68765084a10cc308871f195a02941df958b0c0a32321dfc8cf119a230496c83bf31e510ce30d850f084a010c3ec871f18de02943eb826f09ee33c485289950e06) (ReplayFast.packedGroup 6 0x4cd4b1195d4818701c43eb802d002207040fd876b06061da406181e904162d7c5e18ba1176e1e4c3c1851d0eb217dcc538bb884171dac06181e90ed201c418187d7005a00440e08015078609bc1058d1b19da34243c1851d050251c43ac8cf51a22178c3248d0101eb03d449d420b80e21dac06181e9023a1da40168011038200541f283c303f655143c989230af256b414b831f0a3a082c2a18e9d1ce623aca3894310bc623446da8e8b097618346f9431f891e391471994712862178c6c88a030b2a4b9c71e80a502d602d481f862f2059082e137811d0ed20c0c3eb851d0f0617dc2a192d911e220bc47783b1310a192c3268f09112205dc0b996750aaa4e7c019800d801a04b20f4c5b70bb61fc4a3886fd1b51030e03883030fae00b40e08015078607ec3b5811d03d2248c3468a7901862f0a0f4c65716be518c426943119e9030e08e86470ed229e45d0851d0f0624e449d93dd11da4d444d38b8330022ec2038c02d0022070400a83e507ba07ec3b58a651a8632f438f8d4b16e6248c34680710eb2358448f92f1123634ac4769801134e356a038c76b12461a34aa2848f0af200541ee81c11a961e0c6a1851d0e3e1da408e87d303f62dcc1e18d670c9201c417f80c31ac25aa49788595287634aa061c76b12461a34aa2857928e216dc2a188eb124a07a44a840718ed229e44178d6111ca51c42db8542805b00440e0801507ca0f741e181fb0ed6533c0168a651a861c7c6a58b730fa61e1408e87690a3a01c46b38649105e2224472967503f208046b086f728e219bc2db98cc80e31e3c3ac93f513d63582016c01507ca00440e083c303f600b463d8cad169a32141f7826f307e14749cb89770dda328c3ac955d193a191c32d402d802a0f741f294cf002207041e181fb005a01c45d08e55077e0fbc4549397111625dcb3a82011c8a1d643768e4c80e307ec00a83c300220f741f294cf005a01c45e1968704de030c753878f0eb24fd44f58e9c81871e2c28e87690fae192441789e911ca39cc4d385f91d1501c63c581fb002a0f0c00883dd07ca533c016851d0ed20fbcc91896f00e21bb41f7851d177258e4485826f1cd6196c2f1864728e23a42038c78b0ed214741f786b70fae1dac3c7875927ea1a340388bb71216191c34a882f2862244c9a88b8280e30fbc28e876b307e01c496c890b0bee39942ed94311b5100b63b58b971c5260fc9cb92d912ee00b4710878f0eb2290470d402d87de1bb2008c1c1002a0f941e181fb0ed60df41ca80110b6e1fbc06187d7063e0cb4184802d041632b45a68c8507de1e14137983f0a3a542445588a9272e323443b889712ee178ca188361192e31842bd92af144e11643769600805b030c0fd801507860f940e0837d072a00443b585b7063e0cb41848dff172e38a4137983f07de0a049cb8e0b12ee178c01686ed2c71082e3b483090fae27ec444888f11224b6447683bf0a3a1e2c1d687330416178c362983f0a8239ca1dfcba1307e39521d6d2d90ed20c2428e878b134e082cc1f8e8a865b16dc68d8ce116be33b461d89fb04de0c0c447828111da33d44d385e31a010c7e97f878d27360c7c6708c3b052e183c67a431fa9de0c7c7108c1d194627ecb7b93ee863f0c243eb8649149a30046038bd313f614743b494c484171f5c96c882f0c8e1b143248bb72692082c5de42df8c921e1c2bd851d052b110c4a188f326890a060bd83b1273a24fa110d0ff2342069482c402d802a0f940fd81c1072a00443f7820b01861dac2f19431075a00b2105c76b0415030e00a83dd0186350a105c69f1476524c9658713290d030e00a96f3072a07041f283dd01864bfcb45939b29861c0c38b8c4d0ed2359c08e8cbd1a96533c5f494ef1a6a088c28e84431e0a5dea061c01507ca0f74626820b0962030c1ca837d038200541f283dd07861da411087d31ac232f46a594cf0a421e1428e89f73092359a110c20b0962030c008839506fa070400a83e507ba0f0c6a789ef1aca27dc290888f1ace23b421389a71aae178c6af420b802a0f741f281c1072a31341be83c3197a352ca678d2b13ee60044478d5b01eb23b44d340c3802a0f941ee8c4d002a0f0c1ee83e503820df41ca87650c8e32f45328d4b299e1e143e9851d15dd004606180150ed61fc4365968b073e0f940fd947104361bf4b79839507ba03d4008850904161c9453581f50a7a318a105cc431a522d9c0fac11d040244b2008c0f5018651c43b587f10dfa00446cb87430a360054365968b073e0f940fd821b0dd25bcc1fd83f9072a07041ee83c304420a0414a820b03ea0cb214ac2df176e28a414a8c4a85bf1d0c21291ed22c204740c886bd188e16c48e242819c522ddc6288a211ac9088607a94710ed61fc437e80111b2e1d0c28d80150d965a2c1cf83e503f6086cb798395038208847148281084a125490a42818cba151c3eb8ca11c96343c08e85f70f163c6c417422181ea030ca38876b0fe21bf40088d970e86146c00a86cb2d161ba4b7983fb07f20e541f281fb07de0fc41108281176e30dc5ee8295934a5674b4d42818e8610948f69161023a064435e91c50b6230ca110c3ef0fae070400a83e507ba0f0c0fd876b04160cb466c8c310c8e1e0c3b38303105e5142105c01507ba38a49d38d4083eb1f4c32389f5188a34f4a2887670f06)))) (q (q (ReplayFast.packedGroup 6 0x7ce01081f312b529d696994a107790f4e24f961307a6134a536d6f52c59102e1ce840a9233123c993480190024802475cd5d078e326236bc919240223ac88f46738ce61b5a500d2e730b1246e48d91011402468a48dc91b1402064c81f491b92364462535c48b09a50cee19d82632bf5297611d95470471295e52b8404882f105c297431b830a0c6c01549e5890e213c4f28a57b25210220dac1b5035e06748cf48cfa736551c4674a5583e608da527c701054a1b9a1d3c3a72331292e24f981c949317acb094a478ec22aaa4a6c94d0a0e065c0d6902a8ce7036c3394a418d962b4a501c3290709278692989e101a243824f2c407080a03ac5bf498b93ca280a4abc98b12ae478a4f0c9e124a528ee01199a0946b28d483081ad239528d60c98197216128ae2e98506945302bc15b976e93e70fe40ff49e593e6279488c4a2796220faa510c2ad312d27ce4f98a02942b1b642da4a0581ca09d2440c7592605141e28388809407471c8b3819123f527ce0d4819722011b2635180828d231b2434889f3249906be0d481af032e43f24f0d19124c648e48708997829627824c5c98b132e426c0c991be931706540d7898a93fb4c0c05f834c923324648b681a5216123c647889fd035a06a481949d1b0f60faa085c10b2ae2050a4d5c9ab1406441a1d3c9d1074e064c8194a03834a4182500c191034a416a489c913217527f684581a5227527e636686dd09a127164e2834a8a435a4433c852093eb0a1401549c5938a0d1a4f9c2cd244127ae2d785ec93d3066c8d349e5833a468a4f1c10126611dfe3be877f0ef633aa4f0c35900091a16020868493bf0c441a6407b80f601dc2cc49dd83da2afa157c2af27ed141e4a691050326410a230c16d07450f8628383e108c2650c87a49d1874e43ea0d5c1a7035640fa4dfc3c707aa33024dbc0812c3126ae0c88193208905d69568ebf337e05d24cbc1ad032e415a4cac267062d262e0d5905e92af41cc0cf91a692a3412c0d290f2929741bc0d991fa8d931b243484939ada6082a49ad03f035a459a497c1a5035242a2478d1d711e24432150c2a105621b9a493d7dd015d06de49a8927125e40b40db911c926b24d40d581a7035e410a49ad8b3035206b481b492f836a5c0c8394927a0d25c0c8884801a39606448b647258e4a200248fc7db0222183ccc0491da23e41d40cc91a888c71204231491b833241ba48cc1a9035a4112489c1a5035240a2478c1b320c923ae0d9907491af191c3248e96919b233494448cf8e32517a466d26506ae464a15ad18324ae0d7c91242a3856a0a8a460c031006a00bc81d489586ce1d4c36f88948d0b01143424801900243940a5910e8a83090411e8540913300c4019802f205d2256170936a90f721ec12682552435224e1ab835f244d1a2636986888e4b053c392488dad3200a40f695fc83e307c410c86550ea521ee906824f24d520be0258259010520a60e885768d7b1af458e480182a2053c0a391748fcf11c42154317808e0c5a3f1c0cb0f76011c041426584be09941a346d78dae431406690648f771eec3f180d901a6406a3f1d06f019a43223ddc0d501ba033c813476b84ae0d321c7c793071d1c960aa814921d11c7e02380e101051bee12f826506991b5e06a80cf20411b16247859a8d7b1c54c84465f829e197a34ac04d08fa020a342c03f217919ce06880d72035197e0a9814722ed195e0a4815721e1042608481428c8b0b1c16590b68c173a1c25f8d1c8c0f1e6418683728bfb1bec2fbc76d2595178e0b5979c87570ffc1a495b705520084bd1439987320eaa2e6c7df0fb21f9a21ac54b086916c636686dd09a910d626f97c32c6a10d22c7c22d06761d4a2aac5552476092c9064555849a094490445418a8215541298245245115562a0921d049248f22a0c24704aa0944911453d82066602298c16118fd112e2a7973f2c3a112a1c2c14706ae00ecbc983848a43536c0154509af163852283c3e10356252a281c79b0aed13ee68083f3182513e61f394fa89434a64c2d948700525a32230c19b033e40b21f0d3f307c1001616480048713052c1c4445d85960d7c002443984ce2b92219c7072ca9109e1ce840488232be420c802a87bf0cdc98b43c58a46516cc4443bf960e29b21d6c7692b110d8657c932286bb05a40788444865b170cc8f93432889003e023800e863f03f423b8e1333a2161a14bc6d70dc213d2105c6dd0daa13d20fdc4cd2bd107a607684852f3d07060f6867b0096122433293252a3a2be420840c382d61652038c07d33110056181811d18d659d2008c011002a1e34a33876b0f924bfc0e081fb2d161b2ccaa863125ce165403e816b334d00b60bd85a8802b00440e0801507ca0f0c0fd876b005a01c40618ce11bfe31ec5cb8e290f26248c181826f0d1a07a470d94710eb216dc71082811c1650c42f18d871c2a235c3068dc083d309bc18186ef0402290453c954325b224741d8887b03320a62061c071005a070400a83e5078607ec3b580c3187632b45a68c852a8a1e4c491826f0a3a15e4247868d03d2082c63098012862325c2ca8c8d0ba20a0417f999c8417176c28141e98ed6248c34695450af200541f281c1190a14740fd8b4d04de1e4c3eb801107861f6464e81e90c9e1d6465186490e0a0d74637860d191a20a41408c6105fe) (q (ReplayFast.packedGroup 6 0x44e08998e913ea4dba210ccab0b7a32321bbce7533ae39e20f8c16726f107662438a6a812f07f4681409587221022004c011001202543a687470c9e1ce43c883d907b607c4ad680971c2a325cac2811d1e01025e04a80090daa5a2c062880b0a7d002630481d9051202541f189f30bd60c94ad68faf1e3a025c02180350ac6157c0048f3b2dda400c0a38a0a83b302544f98095008600d43d085eb064a0fac7d78321073a3f1412885630abe002479d96ed2006052c2e040958c12004430a81d906ee4db468080950b1a1e442c58e8b1cba385474485c315d21f7c1ec8b1d0bd6017464b8c13023a0fcc8ae43778022076474481d91c2a1d8472e85c51ab605ec57480950b1a162c30a8b1d16223a2c6098bb107e21bcca1543338a3e65ea0ecc0110c1218540ec83db0c2607642bc83d906ee0ccc714437783b202541ec83c30af2156c1bb876d06663ac47398df32a62022a1bbc3fd0b1a1e442c58a9b140a2a82199c80b09290ae60bd85e083b3185400881d90cfa38a20ecc60903b239cc4058e7083b302542c6858b07860fe41fe85630c26076458f8b1d066507662dc858d0f22162c15c842102e22a84b3680e5140a2c44417873d0eda0ddca9881d888430cb44058b2716222f0a199c5b91d622b4c6f8813910424f920ecc1d9011634d2178cacb0dd62a244b242b98e4e1cbc52341d98a3e1d840ec808b1be62e3c5098cd283b31aec3798b5f0cb62f0a04ac615012906f62ee958f15962eda0ddd2b108b102563c88579037606f419981d90fbe0174aab83db29d20f643ef80110be21e441e187610bba1fa44b188e91016325c5d88da3023a4bc44d285431cf602cc28d851f105a02544e88e5c83b30ccc0dd81bd002207641f1888883b315e4ad6955700220fac14483c30bba07642ee80110be2554c4058ae315ce325c6d18303023a537c3788aa9227644744b1815504a2036c47482f108420ae2199c1bb037a14fc008858d0b160f0c199839d07c62f0442c8408866700447138e890ba236cc2f8858b0af256b4655811d10a64474c06833322ce18146dc48539d1218bc8b386130a1d06f600885f1078615e4cff8eb11c5236d43b086f10fd225944b1895d11a223a448181bd1ce6636428f8d6d0a860f64b4341bd9b6a38a474587910fba181402e850f1be612ecc028ca509ee2f0c20d8e9d22ce52d4b4341bb80220f0c2bc81bb10a60f641ed853f111e5f7c4058c971c2a2ec43b194e7023a258c474888b0572150c20d8731037a59d2447d3e31016340464b8e1517621774a73811d0602258c474888b057259d420d81bd83f206f4ac24857860227da29fc3d90a7d214e0dd801110a60f8c42b888991125f7caa995570ec2202c5d88a131a9a3402444d5532aae1d842ee880b1762284c9f18d0090af214c1f181bb002216342c583c31782215c42cc011163e35ac3c8839d045a1f1c0f18d4d0106346456b86a3307e58e49cb89770dd9215e429839d0811214e0dd83c30a7e215caab80112fbe07660ec95532a46202c08e885302f6182472e4857837614fcaab81bb0a7e548c0dd853f0bba554c1e1830308120df41ca880b1a0204744fb83ef1552222435d983a8a7f00442bc849599561824199ce891c4e39c44ec86131be106ee00883c30af267fc7588e290ec206ec1ec83db2d0e32b45e194e712c623a444582b90a86106c398833303f212540dec6f92a9506ee0088eb11c521d84cff87910b160f0c2bc8d6d10b2223c116839d07c61f1c5e1826f288a258c4ae8967081223a496c885703b20ec449681bd03761cc417f8d1b0142045429f947306ea267c20d85eb170a134a447ce2900223ac4cff83c32d0e32b444781d910a521660bd86091ce5214e18181bb10a6216496c89692a79223e18180111d620f0c2bc95df08120df43e089f71552223c37588ed1d3a0ae420d990295b7354c1f78cf495af35ac1f78d1895a735ac1f88c2295a32ba4593880b163d28160238a04922f4b1c51b46e188d6245a367c6cf0dc21352567c6050bd11036206846908912b36a1f8947025e03f487a4ac9802217aa560c6090bd52afe00897b4956f03f4b784aad98360dd24f7c3db2fc927b62ed89ec8623530c188431b83020c6a2a3c54713dd014e3d0805291f700fc47d42438486578a536c0e914d9195e0a78656930312144c04a718e8629c24eec25713b92aae3c78b228a2750ec2894aa98ec64eb20d1cf1f03463dca553c19703263b524f4d76f13d10116022803f21bd2a8e07885169543158c0eb4a9f9d0e2a44b1245d9a19644748bc90730bb2251a22fc67f08bd2a762df85d50ba2360254dc7df2a492a561ab835522fd2a3e1649080949f123c3db859893d3293c982494b893e5f72491c37104fa248a497c71b32f260720dad97917ad06be56681af1ade0fb468f41af959a30a20d3c92f1295068e0d481911ead065654781a7034644740ca9104834706bc0d190f4834f2a3c0da81a713d12a3e5479111035e4542547c1b523c606448df4a8b82aa05248c24a87a5a652849b74311ac9608fc18883489503127c4cc84d08437097c10d494db03206da4a5d03d035a458a283c507129a252c82681b321e9252e0d0819d205924d649a894b223124d649a81a5035242b2090c12106e929e633c8ca90249086e4e2821a92b742ec81481992185) (ReplayFast.packedGroup 6 0x2a432a865317d64e42104c2091d0d05be4b7961a819f2c541a540bd8a461052054c16f015202ee0088508815305bc05480bb017a033c2cb8277070e075a067c0cf04ef58244ab40cf8306478c93c8157237e436406781df10b620cc52182c503ae49c452c8191027604d40919150817b02ec054816f25a602f41a7861903aa631427984ed063e2964cb384ad237e49e48c4927504ee49da1a7c0a9017602f430695032e22255a05ec0bb017a0d3c9428194869f0d3c1c3c9e303290d3e1c6830d2e620d2a05ec1d70177074c05d8171015205bc0e88387140a5a4430c84dd08020d3c93c91e323124364938852b02ae033c1af835703be48b492d885b04b620cc11b82c501790d3e11f94d9069e0f5c5d28b9f176a2d741518b3a88030d4c295823f071a08bc83f840106e2097ccb2438783a2060c93c91e3231243649388157019e077c42d885d106623f444d9275070e296416280bd14261374c3298192c66521c344989505c10e1e0c191e324f2055c86c80cf03be216c420883324e207448c48353025a000c05c82cb248e6064272423f96160f541eb8b4a8307060c1eb83cf16e1060e5d983cb1ab902ee0e981d102de02a40c181710a9202ec3ef8a052d22528c33c81850c3200ac25384dd069e08fc20382f9046e0e1c916918906be14aa1c3c38708be0fcc4a8445f87aa2f4211fc4dd2516479c8c690dd019e055c0ef885b10ba20cc47e9791017a226c851928109e2115c150823f0d210e1e1ea8c34869f397c71f8e8f1a063054151c3f3151902ee0b780a90306152452c8ff12516479c8c690dd24e2033c0ab84ad03be0c8442d885d1066227c47e889b250202ec30c85b3153e1e841ce840124c227cc1c3835908be48d205dcff109ba183427784f12f2202eccc7841f21460214015850105460d3a0c1c1d132ce5fd41a981710b5218640c184ad24f2478c8c490d902ae033c0ef885b10825d0c0939150895b12b447545a9afea0d4c26e860d318a14ac25685a9182914ae93c91e302ae478c8c490d9019e2b9c0ef44ad879e0f54624431f89da13cc94391c32516463494082778a9e0c7a054c0a9064905f613b8e5f1c7e3574681817b02f912a64898e8e84ef172c72e4209812e244c2e58d5103fa33ca054c8bd02de1f7457f8b1f0152255454f84a325861cec3a887430a5a14ac5918195073a12b44d4932d2ea657bc03f80770412145c2688af72fb9082610484d91482134c37c91ef09ce12a2104d3050042649c33084d109d65dba054cb1f117a2bfc3ee816f12aa2a7c961873b0ea21d0c296852b16460e74104944b257258fc015898f04ee02a42694b23b1fe065258fc8bd02de2554961852d33d6048c0ca49e79aba369460a89e71cf922f645e8a0506492c761c69977045d22f60b788bd163e2a7c2138b1c963f22f4272c405071a139258ed701036d16a66ae8c991d1e0c0c1f885a8917b0c9450288bc8bbf177c6d348bd917a05bccb38427153d2c5695c838d153d2c2e5d983d119312bf63c997f2917b22f4c0c8406917b281445e495187aa326a45ec1d302de67fcb808955117a183470a978b12a2131ca438afd05e615241ca840095fb17746ae8c991bc6305408e83f122ad22f645e85dd11d525566c18da50bb6385a2d4ce5f0b5238fa4a8c9550a6a14dc8a448bd9c2e34fc1e48c7682df05bc4e8421b8552086a272d317036d05be4a8861909da05bc0eb9731032905be203816f12a2186427584e50fb222f457e81b6917b03cc45e4b0381da2c2cc144b018b7e174470545059606438a0b7cb0112a21864203816f13a2141427284eb01e6255c45ec8bd05422c2ea508378960f03f45f743758e7e1d2c1ba45059ee618b480a416f83a205bc2028ae3262d140630c81030122063cb4884a70a02141461c97012946285a282c10330ca57a4a5198b08a0313acb19932315dd05be0db89510c322c1c4e896330a0a14040b7884f29d92c1e0db8aef13a12c0e870862b21952c064a8832482df10040b78b108d170354067902889534c9434542778fba12a42da873b0e865e0403f80771346145c38084eb04ed25464e88951284a25de306850e92a3281420294ed073a531c4bb8950911f223c5df4afdabe25c0426089a295ef008437c99268953128c254850e93e708b44f987cb2c92547257ad51118a20f3c65849bf937e30b2577c0ed2bd12bae116965095cf585c42d4ae3873a53b256fc40b29d92aa63b0875f0ec631e2547c3950f992a26a79874525711066242847f083112b61a496470ea212b42da4a5584b62952473c8e71d6529ae1eb8b429427426c51b90d894173dc43169012940b062457f499b8fae266a4face8d1c0a15fc2bd8e2c93a32744a0549f3b2220d224e8c6230c4e187c8fc4209841249ca4d2c5bb104204e24bbc61f0c4e47824a8d2790c5a478a489c5cb1cc1025e04b8d5c911f678c714488983fa1a4c71448598dbe1d3c644936e86ef16fc2eb837690a730ac9dd8d708d9f1b3ca8798d48e8f25448bc46f19226432a33ed083226606948ea465ba2ba470c0cc90a28c8b175c2df8e708c0b57344048097812e3a3a2e0ca911d1516e66da84f71be5125624a853e8abf094c1258245240914fe29f82c70596407a29fca8f2049125624a81990a7e0b1c16590be8a7f430416491b0892b191489882c92171))) (q (ReplayFast.packedGroup 6 0x20cc459885b07ea077c1ab91d8892b410c839908f01f21a2c43c438b830e09cc88b8185157e1864bc392e700720f6c0898495036d09ce55f81870c325e1c97381d1007200442548011318a05fc1e184ad036e0e741c5418783a2074c01c85af0c1a06240c385b31d160044bc392e704e612a6bf28183036e0facb1e833884e72804bc392e7222e09cc38097dd13ca64ba24ac84f14ad0e2e1e184ad32560e2a139c17112aa57a40db91590de21d1c3dd893507860f8c7448c97051a545418183ef07e251d44ae92d9076209cc05c88371066211442d9743223a05240ef43d387a6586a1b6c5e90a0e28840ca422184420db48358191207110e61818309192e234c680440b86020d5c4fb43d3a5620eba1d5c01107170f0c20584ac86eb64ac1f043399d1238542ee81ce852f123c2ca41138cf25a44a5484a7022600aa0bfce3d02fe3a2a01cc5930cc200e41ce839500220fec06191172fbe071c14b83bd077614843728112852f12b40e742319c7a3a2c6808c131bc20a44b1c4203a9be325a0dac0d1132d067e118977282ff356c72e934b182504f6116834b0e8a1f1a089c751279d014e22183c4807305fc2c980390c2e1834029840303c6071c0e681cb02d604f41de83bb14f21b6c37287450ea2044c21c84f4827b0044201816b027a1ef424789c912462b1c5768ab1141a2bc451c85cb2a1505f61f79508827b04f400880c30bc617ac2408a80827b05ac201813d00221e8449c85ed0ba6030c24087b5052e0484256963d00e6296415490a3033e470a09ec0110f420bcc17a818318fe292c2f685d3024349ec93891bf24b62c1c8c440398b26014c0e381cb0022198430c80c32f9e178cbef8481091e05f401c87c70e7a08b4b3c94f5095a048201cc0112fbe18640f181cd0e8a59e43c98a590f1e1d043a286190fba004420182fd027a1c742fe84ad2c8e0eaca8e85ad09461dd401c8d7882fb123c008840326f60bcc0c1813d06721f1a09ec793039d014e0bf866106ea53b40e681cb07fa078c0be81b50952198430c82dd027a014c2db81c706ea16ac2d687dd0786030c247820300ba1f1c08983398e7a53d40e7420382fa198402985b7038e0dd41e187450f2661b40e7ce8b1c7a3a2470a8d0133de356a0dac17d00a6164c1fe81cd2d3600442f885eb0946178ccfb417d82fa014c564859282fb19841ba94ed038e0dd40f1860d00a616ac2d687dd02fa16dc33081cd039606d40e7820307861f1c089873d29ea04820e7c7410f1e1c740e78a290169073e26789e8836b06d40e781130407123c06141138f8e030c88b873d279e044a0e7c37507fa05ac0e787bd091e09f44918a590406304a0e7c7c70bc617c411684d50e020faa0dac3750e8a1e4c3c783d30b6e0f0c06193cf022604820bec0530b6e19841e181cb2b5a0ce42c994f500220f64090ca591c7a3a246ad8d01321a3852029c66100a60ff40e682dd00965a6c0e3817d0c321f740da81210db2073a0bec3fd039a24bc24080c282430b74025969b0fba28540da405382fa014c33a8661038e048430c87dd2722017453887350e8a16d436884910dca1fc49b78b050e6a1fc43bb84d3092a1e4c3db85f70bbe2964caf880312e6360c4f3412182fa014c33a84d30cc2071c0e681cb02d6183449c838b0ba6048424a8b048243048402e87df14b23fc224ac4d30f263a2c6098da31a020fcc01c438b82d61f64008805d2e161cd41c587f080a705f41fe805306ea071c0e680c32fbe12046f0865518250f4e5708ab1141a2bc4539829113790dd60088592840712548434053838e18340be866107fa07340e580530406164c3c9878f00220f4c2e98e8b182634041f9865a840705ac101970b0d8a1a0c1ba4203840651fc061405387fa1b2c36d84f10e260dd439a87450b261fc49b7805286eb164c101c0110ff105f633083fd038e07340e5816b01d2198c30c8939095205f433a82030e6e00441ba873f0f1e1504514959e8a832a0451d894a840703a436c9895124e567c00f82028953631438d94a105c105f60e3866301d219840e681cb02d61ee43a28a870b261e3c008888500a70ff43c987b714b215040be8053231a43748ae9281250e49340a392f282fb05f425447b98cc2071c3318619039a072c3dc873700220dd239bc1cd0c3224e4074816b2c1e5c2c243838b052e2a04c504375927203a41fe816b113e567c05785d3056e0084bb7873706ea0cc477b8c12913f127c27a8885af9e31fa3dcc661038e198c30c83fd039a072c27887130f72567c1f387f98e865f3c22f47b98bc62a023a1ce5d18263a242e586908cc703a49c886632fb2073e3a181ce8cc71f7436886d9094662820e7d7d90e76073c06146618c2e183c2bc939b1c7a39746f08e810f0e110c1e285c51c2919563ba895b059646da329c6570cbe446a2d8c4830cc609f22d4c043083616c22c0cb2f0b6914ae8ec911d06524742277c4ef0b02395a280c26106e113be9898e2a89cb0944129925c84270984109407f80fe01dc28b445f8f9e08f2176c88505d907be0f784d6882b1214a4e44018c3e2c621c3c79315d50d3e244827c863f0c341a542778f7e1ee43a940cf86ae2aba054c0a90e721b343a787410ff209dc1928fdf063e216425680cf2e625fb4a798a9e863f02a439c86cd0ff209dc1928a0a84ef) (q (ReplayFast.packedGroup 6 0xd4c1b9878b03ca1f4c0b78d391ac6313c6a2870b0c8e1d9c180851d128a1ccc4b8889110060fcc5f681bd07860f44a7d8b74837b27dcb3a837d040210241798b7482df1f4c1a983730f160c241f7802d0bf257447348c91037a377201bc10b0f1e07940b7822d084e0e74a8383e328f60f0c3ac84090b2254c435e85f9040600dc6a38d3b0116355a01bc3090462172c0bd829b321a00dc1f68bfc8537371470f8c050c8e0bc2118ce1108723042101c2031a8634d40458d5284070c241f782312992382a0b7c10b06a60dcc0b782030bf256fa101c10b06a60dcc0b7878b040631446b282a91a8d080e085835306e605bc2a38aa90f160f3c2fc8e730b9605ec14d820287831014513840882df531c0b785230a3a17e4705416fa99e2aa43c5816f1a8631346b082a98bba0aa20b7c78b07de08c4c91816f1b810a6e14d83510d720f02101cca10ebe12b20decac302dd042e3c781e5021606f41168427073a541ca3d83c30812164410186bd198234842fc8be30f064ad467c41bd83ca080c1b98ce51982348461f8d0d0a3a1d943eb93c30f060f1c32381bb0e662f8c44889f72cea0df4100840905e62d8a085c10b092214741018ce082171e3c0f2822d084e0e74a8383e328f60f0c3ac84090b22080c35e85f9021632f43c18ce117be06f44b584588923080c1b98491197a133c3c18d1a899f338461d8d090bba266c2e3410b99f6335c68785cb0216667a256ca0f159512a63b2946c892b59d4615837d040210241798bc689230f3c4df43738f1e1db4a49869f31321d64a3d948704c22232101c78f03ca0e5497593e3065e1d6410183eb05f60be458787c90f9a1cf43508373333a20ba101c3952c7a0a044e640738f0e5764c99963c807302ec039860f00723a1c71e8e891cba4e6c74082030b960dee291877d08864f641e28909124a1eb44ac403980e600e4307878d0c2e38f47448e5d1c2a378428e93f91212241c410892511ea259cac7939b17623a04a51878708866494bac8c970ab20bfc180821d02560dec68043ab95fa0744aba40398a120eac039803929f90eae7448073095a183c1928d5b329e3a1c3c692f70c2e183c64b8303075639746f0817b006d0eae70383ab17fd10e61f6886e87eb0c0c1d5c17b25f265821c5c78b14210a6e3b183d50fd228444ae86c3319501ce0398e8a847f1d8c45140bd825656ba039c0bb00e600e405e830f29520e2a05ece3d00e61f7c01c8783075608fc5748e891c2a325c5d888590de6177428e94e713a6257420d8903053617ac72e80bd323e291c951817105fe12449b786d30db61a2458184d885373a242ee8bb1192e539c4ae929f12c6222c4b293dd0de62ba4a76860d165e657c401829b09f63404c8a88570e7a1d14a95429b8fbe0c543c98395105a1f34ac28e7b0d1a0a6a1d5c0730f064b34a5482ff1d12385464b8e5d07aa291a1c5c30f29da0e743e683d929b20d24aa6840304c60e1e0f182fc80e702ec03943758a460d4449f436d86061d741a8c7d732c50ce60bd98ac8553191c3758a10846317749724073a9da3a2c19c8073055238f47448d5b2c7234041e7870507de0c2440194c912e625bc72e88d9114e1834c1f93491bc208c45d886c708862b1417984e3043a02de05b82dc867300e4a8384ad1c7a356c64b87830376304c19c878f072a1aa2154c0390f260e54a9d87cd0f921a3439e8755280253d410e8351250a3a2c03987d31c7a356cb1c8e150872192438286770a3a580a146d4870bf90a061f18a1c84e71e3c3b6965a807300e42c942038c2e37820d3c1a723e907fe51a9200839f5324730418784de0c0c140418383b2059c2cd40398cc200e4745417f8f160c244a24161a3f6471c0c990ac821720844b38aca818f37ec7b840738f061e0471d4039830e00e403980c700221f7c97391170bd64b4c65488592b5a141cb048a8703ae1cf43a2875102c2042a063c01100e61864be792e7030e00e40e7818303fe127c0bf85250e365db429880c709e907fe0c185eb25ce00e405a8a2b2e6214940bf41cf8bd618640c38039318a07fc24f8701039e06541e1817e83ff1864c6283250bd64b9c0c3803904e60db41d5817e839f5f3c9738675302a1342039c1cf2cfe01cc0e784a3222e061c2bc92d3195216042db8e3d1c2a3a245d88c970a3a1d8408e8b1680e7073c973818700720044039818303fe0ce43c993e3071e5764186999d091e20ba0ffc18325ce15e4ad683eb032a0f842db84cf260a1334010991d1c7a38547448d5b192e561428e8761002901ce00881cf0946183450087dd030e00e43808203073a0f8c56f81ff06ea01cc33a82a909a9080e0088039095a38f46ad8339192e1e0c9f181bb05e6304a0ddc3f1037625220e7d2e7030e00e40e7801125a632a42f880b52b5a141a0e7c7dd25ce061c01c80110be225549c88203016a141cad68a71070e060c0e74203830e00442f8939112aa1834be792e7007209cc283819504065e3c05782ad056e258401093e3141109ce0b395ad02460f8c00f80af12ad080e0088c1312aa17c45008187007203044c583f1051902f6101895d1206397405e8da28407080c6d141879d1609cc1d28abf030e1864bc392e703a2074c01c801115fa0c941c597e5036e4564378874709f60b149ad83f90e4a125451b80cd1076) (ReplayFast.packedGroup 6 0x39940bb8e6a846b1e0c0bd85c506e9080e18183c70f0613e46e08e0b02f60ce4101890d173209bcab54231990238b47088dc503cf0f1c26941bb9752399c323820106c505de37b8771094105ce6dd8c671ba205cc6e3400d8bf200346128c0103ca00445fb8c0d065605dc5e9801107ca2efc444996717bd05de28f85c502f60c841e383030ed20d443bc84e2801b17e40068e2902ee179cc0084c1257e51c4ade83c3023251a438782710fae39cc0bd98c709361714484890d06e624cc9cb996106062d4c3778ca08233374c08c8dde82ef38a41388df30e1e1f5c0f280111ce6631c410817707860f1c97782f127d63a720bbce7302f6004426898cf0e5e0c0c15e86e92a8232b208ccdf518e61df4cca400d8bf20464c0085e707e251a426092bf078600340f381770b8a10943bc92bf0786179c26081ba83cf0fc46ec817b0b8a0ebc97d8dba801b0fc413881e702ee0ae4212800d1c65079e1f884911bb205ec48584d918ce05ce3bc9994823317e408c85b728e20fc400894692cba05cc0f3841d02ed079e2e2995d0bb63634cc98b7c82ef0fc4c3784f502f637dc63a9993172905ce0b985c50bb635da0b9cc651b7e2e241ad8d72823317e438683f1002204641e183c707964bbc0f3817302ee13c43bc8231147a38ca118c4cf289105de008870d07e209c40bb87790a2a37620bbcddb150629fc25b8de882e70fc4c37849109c205ec5338498823313c43bc84fb046a003408c817b1c6504661f882710bc238ca006c75b0ef207f41f8851d046215f4b0d817702e625c44b788e911ea648c3d1990133ba64c4c42830b02321104006423587e209c411a8dc731da35d227dc49130be13d61f898c9075d12461f88dbd092236ea278c011177d138e6048bd50f060c0c1ba44259c6a376c5d49993191d0bc6178842518c513461788db71b2a275426844e198ea0fa45ca41e789c20fc40f28c1f02f617145468c5732ce079a270cc5507d22dea26cc3f104e22a342f08dd089a71df410141bb981a06ec64644d18efa35fc6cf820318c5133e3c18514895b0c341a644a9838653d224ac3c707962d42228c71308a21a84c89419f8f1e1a8c0cf449182f62a32146c3f10519120e3bc8cee805b00b421cc601007102f694c80bd1f8d10960f2996687a70b34a9343738e5a1c9c39783510b4d0bde21293eb11da2982178cdb71b161a4c66742a990123742118c3f107a500de1818036805b00e4301802c80e71a3c941402d80e639540398e5300e600b401c8ead1a9617e41e78e331b9e39342e587810ffa4ad44108c0712ea08c437683ef19d901ce0398eb1007200b403982a9177e35b41e78ea70c9237cc3e88e29111e1774178958f15962f0c74e9673195a5a1c181998685e338a42be851d08861e1c4b28963124a23a447a97590f46155c10e968702560e341b842a99ada0f3c6f98ea708861c1c3c38b21164a1e842fc8e730a46172c24d999f33ce0f1448489071042236449288f512ce13844ac97590ab22b2c23c80d304920534ae04073805a00e43c180731ad637c4752844305522efc2fc8e710a460ce44848907124a23d44ac87ad0aa50aa66f88ea508861c2c6b58b1b0f0600e43d085f91ce2148c24d83391212241c46c892511ea138c27089592eb2154c2ac847901a60924c12897910210a6e28e83010ed25b9a0bec1e525d501ce7568783005a01cc6b380b702fa354c69a8cbd0a46172c221999f09322424483892511ea0a462b3975882fb1e0c6a98d350b96110cccf83c5121215e449283952b62256205bc5f9007101ce01680390bf201cc1e7817d0e160a4414d85cb333e5424484882107de2494ca28d112eb22d7c221821d05e602dccf3429b8e1639ac67a8adb08862b14b0d821d12e625bc46c88a732fe4d245d386c705e602dc2714291879e1e0c14085cb256a5424146c3ef17bd0a067358cf5052230320bec3cf1bb2334c2e5817c80e71e4c1e7878303ca08c49f1899305ce08d41408c0d183a30042918a4708860c0c0398bd285030fc413892b503764b84646821d32e508d66ec8dc117ee0fc448542318f2607941ca92eb27c60cbc17a82f705e62c3ca7983ea805b00e401685f91caa394c7198d4b1b9e172c0bd83cf0ffa4be441083af1d5a259cca28c0715962e84722957b0d3e0a34a4941e79b2607f4663402d805a00e20b7c2112799042e3b0876318c900b60858353005a05bc0f388e68407148c0bd836d0671079e6b581fd177d05be016810b1d5a0d4c447410b821605bc7588d6b0f06079468c879d32e60e3410e823508122b4c61182e7338d05be0858eb1021635ac3c1810b03ca079c0b78d1883cf32aca6381bb184506f61e381ba82df1e74b0592992af6120c1f5840703ce1af2085c02d03ca042c7568d6d1a3638a43ce830d2fda65cc1c69731046a0a04204834d184a2f0c17381f904e2563c4b2887729ed042e0168ead1ada00b475687d11c525a1c6568bbf0bba0c0c3d1998711d261ca01bc11d330d00b60f2878f021600dc0b7822d073a541ca3d87590812164435e85f9281e3ac4ae8878b17f600b469c8d4517da35541f985c5093100b6ae8878b06120fbc01688031c1e12a4734416f806e042c3c5835303ca0dcc0b785471ae23a846588e2f0fae191c3b395110a3a251439988a911224fbc24a89fa82df))))) (q (q (q (ReplayFast.packedGroup 6 0x5f40dd8075005a02cc01c82031be2622448388f51116148c3c18499046232aca5e8bbf06f63a9405e8d190702215c7134231b112241c47a85230faa0ae46558d19139e3a6c713948b05363a9205ec315017902ce03a81bb005a00e40598eb1046617242db8db3061e0794a4f83d929520e6411884068467394c29187831be2126461183f303ca553c68c40b380ea3ac403a8e53037601d4059817d8b8a389a059c7830376148c03a859f0faa00b401c817d047e126cc4484991212241c47480b319562efc08d8a98816723d447489250fbe08cc61183f30ede346474d83150f262bf4059876d2c4620b409d852e84671e0c5a88b3f136a0fcc5b18315270e50041ca8afd016608745cd812b02765d6408e8769075a150c2ac8bbb083615e421e82332ffe104211fc0751be105f63c181bb0a4601d40168df109325fd4611817987e6346203ac02d02f253640168179037600e403a8df31caa172c3ea8523333e20844b3820304da2d4cac78c8080eb06ec0bc826b005a01d411f85cb0faa148c3c1999f093224244838821124a23d47568967297a2b2c15c896702fa539c61d8c9d29160a0c651417d96be2d34085c30102f901d60dd817904d600b408582a90b96319c5c594e712c61d8c15c8cd10f0a0c041408dcb18ce0c043ea8dbb00ea147ca728dcc8503539c4b18647154a36ea085c5cb02162e3ca738c6e82171e0c291895d120624fc0b8986d05fe042c507426b805a00e4101c1e5303d05e60dd802d007205e4101830f0b9607941ec8ca92952109c0b882811ba6302c5d1849b297209aa140c5cb0a46168c4108967050a0a445a0828118510a461358bc2850b2e4c6fa82818eae67ca135c49b0b961f5437999f305021c8c48493d884070c3c2e587d503ca527c1ec8ca92952553c213826b02e20a4410182a909365a8c484882112ce25d4bf08809050a3022148c5cb0faa148c3c18809127e2424410896712ea0a4424d870b2fc20a1459e86f333e61c844dd428587e60a145b0429197f20a8c66a4179837600b40bc8e550b961f542918df3333e2084656826d92ce539c5e197f52952346c17f878b02f908d638683f30602539467f4179837600b401c81791b9e079411a823f990a0f545d086f3011637fa11ac5cb07b64b4ca54840502e20bfc1be96a3120e222c64283d513ee37fa0bcc5230f0608d40bc999f121220844b385cb0932126c3ea8ead047e09b45a6828517a509b64b385cb0faa167c3ef947529ce05f4a9883010c9e1db4b118b5f2cfa1e4c1ca93350a5d08febfa94a905fe05f45e983f3187505f64b3876328ea1ad449d41798f06148c2e5823f18de2fdc53e8a7b14ee2e3c3b1870d04da539c4b2895d141e21f448182ff060e0c04182893f0b42334c0bc849d270e205c41b8ead03ca0e5ca00817d27c6087412c82e70f6a02b428682d10fc6572211fd7f525a605c45fb82a319a508d62e587d50b3e08d424d999f121220844b3823e850b1bcc140c28133e50a0e2218290847f08fca7494bd28ea1fa45a68bd305031c8498a423f83ca0f6c96994a9080a101c0c283df05f602bc2f781b6846b08d46378d7b297a13f2059c1e50fbe2f2418a93870f260e5c57e80b32ef217bc0e88506846b4b4c0b88c6f1af60f5411f41bb807224dc0168039037608d49a98add061e0794a4f83d929b232a4a54954f2a9a1b4c372828505060e6433c8407175a33ec1cd8a5500565a4c1eb8143050202946cf850d09aa10bc50b4281a092424211ac1bb005a00e40f283d9084e3ab2118cd6905f906ee01c996b005a00e411881bb03ca17e411a87d11d5a38cc6068ba7057233d41408c8d06021e0c4b1895d253e586c15e8e6b0536382a15ecc8d1c1601d428e894f1cc908d6c0f8234857356940e88afc837717e471985f903ca0b1411a81bb19ea2e9c1f9961b12de2074140d58f1c1506ee2fc81bb03ca3ab46468ba712820e549f18e0b04da0874173958f12ca21dc49294132eb239943ac8e6a846b5fd47568e3305022b545554231807217e46ec42038f0a120a100ccb107a22f1a0ddc3d707aa2d220bbc71505c100b621c800d801a352c01c802d001a00440bb8d431a6a0cac48388e90b8a2efc3d1811d189a62f4c3c8d2b290235820bbc5f91aa5003601c8603005a00e400681770022223c0f289d482ef17e4006801102ee37fcb2698791c662efc72299cf1b2105de00685f9002205dc0f283e52c9a61e45df996703fa15f46668d09272633d20bbc1e507ca2efccb399d282e735eca408de6823354ecb1e8579327d003600685f9002205ccade81191ba6381472c8e37190e6204cca85c5318e047448388e91116150c3d389fa823356f4118811909f23254739817b0b8a631c24d8373121a4e5c65687d7060600dc1d8826f178905ce2fc801102ee05cc6ff8e3302f6147cc6381bb190a0f1c181876906a106ee3bc8bbe82ef00342fc801102ee13e463d8c8d0b8a05ec49f890711ea2efc637841d03fa1d6ca2c99dd187608d4095844305fe3f1c6514177801a17e400883c70606080c3b482350a3a04743c187d709f205dca3881bb05720c0c1e38ba71cca09bc377820113e2068466f42b98afa661c78d95ad202105de1e3830304061da411a8dd909f216dc2f383c706061da411a811d0fae2e9c5df8d9b3326661c9788adb0c92) (ReplayFast.packedGroup 6 0x35f203acb8d1b7a35dc9788dd4802b03d464280f5195603d400a807d00ea175c085939b332e667c4848907124a23d40628bbf0fd6328a062c52325fe2f4c65184cb0f0e110c4528c3b0ab208741ca80c4821701f463780f581ea042c729426b935a4f92085c07d00ea12fc1ea807d00ea175c00a80f525fe183c7198c0702160fd46a5410b87aa183c9cd8e33075633b418094ef148e37fa07ac01500fa01d407a810b273665bc142890711ea09ac03a996f0b7e5a2c38181f50ee50a0e30d85ed0a1e2742135cea50fd62efa085c01500fa01d407a810b097e4e6c30783d50bae1f44b45870304d6667c4868821272e259ca3a86bb254a07d46b3426ba736354c73583030c921e1c25c8e0a821712fc9cd860f0bae0eacb45870304d6148cccf8821021607d4688410b8fa21e2c085426ba73639ac3c3844303ee382a0fac787050503d603e8df1002a01f403a876307aa4e6c07a860f1a6a37640fa8dea81eb12fc30787630bae1f4407a8dd9120e258ca90893c81eb183c1d58dd919a64e6c291830129ca37aa00ac015195601f400a8075101632b200ac01500fa09ac03a40c582560dc200ac01501ea01f406240f580fa01d430d80f50c310a062df890481eb01f403a80f5002a202c14d807d00ea0a7c1408e26853f01d43c18d6b037a308c14f8e831782664c56b9299087a07dc713429f80ea1e0c6b583030fa6186c2878db309ee36cc2ea861b1c4e17c480584b8853701f403a8015101637c200ac0151ca909d6383827483eb1e1c0fa40159d6201f403a80f5002a1f446b683030c3658e4714826d8c921e1c25c401580fa01d400a8e290ec6175c4d38bc311d2258ccf9401580fa01d407a8af50ec6175c6b68e290af614744d3801511d207e44b193cd15963a7207ac07d04da03d4062c0c500e90a162df98888507110c13a42818f0607dc2218ea481eb0a04142828300ea39c432280f531110a4623f8516850b01d4141870b259a0a04a5e8e270f06269ca8c88e511de04ac94f889115fa200c2058d18850737c4140c80b00e909b672a8eb100fa01d42eb87d11c5214744d388ed04d909d624d9889078a2424314965883ef269ca8b92dc80fb185c03e4113878e07d203ec07d022610e40bece6f1959056e1e5826f014a1bd4968411380fa10e40898e6f1ca9044e03e84391cde01f40be815b07a2183413a84390646044c3be875d02f239cc0fac5bf03ed044e73b85bf0225056e3068275087239bc19181f5175a2f145bb85bf02b509d621c826b8c3653b211fc3cf14d5044e73b8d6f02262f120fbc523060605ec0fb41f5992a1fda0c3d78f145505f603e84391cde01f421c861b29da3954a3483e70b2627d42db8cad02f20f1c7ec80b282f3186c53294ec82b7148c0bd877d06da168a09ac5d10baa362a059c7d7177e00dc714407d80fa10e411f860d016601f421c817d0022202c5e08e71195652f4322813502b6061c6b5415b8e36004421c864519562f0424f861b077e09fc0ad86f91462049c2f58e2703ea3a6a09ac0111ce21914a5e8cab184604d471380110f06269ca8c88ed025604e457e817882fb10e403e87830c1a02cc3808011318a202c7388cab1846148c0de85cd1ad609e4bfa931f02f908fe00880c4846b31640528b488403067c24a8c4e833f0f441e383d516e902ce00880b2826b39c456995091ad502ce21c807d018a183421c807d0166202c7388db30b7603d648388e9134e389a062c80b1ca502ce4058caa80fb01f421c860d018a3954008828101ea39cc0598c511962067c5a940b3802239cc0598281026a35b45e1819fb28a05ec41096de826b35c45e38113860609bc0bd83b1273a5b7a07ac0110502503c73985231d6232b45e186f304da208449e96df0d8605c41c585971a35031672a8e7300220fac21c8281281e148c7588cad04da23b44d38e28816708041eb83d516a502a63b686a5086101f60088e55087202a457a860d0502631406282350f260e54059807d047e56fc71488d70cba03d4cf487e9195a044c4b1407d846a0e543c982810c3604d403e85eb033d07de1a896de833f186c2ca94211c5215ecb43916a826b0cbc3e78493026a0f02059c395065e1e4c3898451033e124c9f1840507820a9c14f999d03ee1d2c18c80b2847f1db435285fd090e1f2a09dc41f065e063c09d8aac846b0a0457a8547046a35b47398c251a364fbc0bd92f8846b0a046b88e7902f635c44298a511cf103d67178eab0a3a1e1c07a406f9d6267a46b68eb1195a30940378d1a81eb35c46588e2f0fae0c0c07a411391d2269c6a38e1f1c461e1c4cd40a9ad0602a207ac76901e902a621c92cd015208fc140823525a605c4b6f890711d20a0c65640a9a59a631496994a92fea0f6cb48826b0e7a1d14198818508720a0430d8875245a61f40e380a9080a101c08983a105f609d2141c3d5134e38ba140c5d70b7e39e2135c7450e266424a3c8457063508fe72d83d5190d08d673c83d5192504765bc8b9117122d1c5c584970eba15f408e8332846702f41ee802c8407629410181ad032e4152101c203233908c6118914523b206948474231b21606a40d690348407068483341bb8c0600e20bec7d31a323a9471387690f0608d205ec0390c0201d2059c4a7055d01d601c860300ea3ac401680b329b201d472980750376)) (q (ReplayFast.packedGroup 6 0x17ac15c8121298e4b4ca5e41218242462486c9271237e09fc13396a106ae04cc0468ae524ee211c93a88392ed1065677686d682b7453484b81a523bd049e0a0836c82172b04283409b855e003430a86090bfe049cb8081d1080a295c0ca87d900220f741f3998f06da60bcb65934106e21cf412c809b2efe0bf45df994f05b6056c37e82e0813717fc008860907ba0db49a0875103a20dc43cf8829047e026c11891590dae1ebc12a8e8702160a3c316829a81374d0439e81d12d960f743ec85ff0c1217a43f7809a832b07442ff86090a965ed4a76832504621e843c880090e8e1f34bff87c910520e243b682250cf9049e00682af024e00442ff8615080a0f741f3836d02820dc415d81d6824f00342ff86090c2a53b42f581272b5a00240ca4127801a17fc30a94ed0f2218242f58613055e1f2439e8405024e141c0758a87055a0faa093d2852842075c03b8099024e4dbccf8420185e60804588418983124dc2157c2af08060f9c1ee8011081207840f2800d0c2a18241bb859d3066121ca1e817c86ef10240e5800d0c120abc20183e707ba00440f2861506da1e7c9a083710ea25a542bb823f06eb4d740becbbf329e05f44068bc31ada5a1c739884d1d390d6ea138a250fe90c6e16e86910e8630944058c22855f102420181cb039a079400682af05ba0d6c3c880090f921db418d82250f990d6e20481e506b50abe204840303960734006860906ea078c0f081e50c2a2b04bef94ed0f2200243e4876d06361f349879383044a27842aa82af0e8618a414d4375ae0a1022119c23311b9056e4068bc31ce635b40ad8db486e7003430a85ff06db2efc2e0880d111d0d8e4d5891c86b70ccc0064351801a0ce62ff83338c2a53b2195d18b21b6497c91981b524950c7654e86f1034e18bc26f85d886371e44bff8576824f049c309994a86332b040ca41cf8632073c6134319901a203c61541cf901630a204bca59012d05e6460904723d22b3204bce8702f2025c18e8605039e5732185c2b506ae0d548be43078cfe66ba182d38524e10bfe4498a9523090bde5ff83f319b5096e12d80a284130ddc10442f1a1d244bc1af913e84ff054413f42e78282075a000c031006600048909125114242d2170c79f26da6352168c5a915361b3a136c65704d90b3618d8b2a84ff052c8754201889e114c38e41778402418a05fd86d04fe0b740bb80be857b4544923927121b249e493d91bf0062054c01f80d105965d6c23d94d28573496c8a2819b23750abe92690dd24c246340da92348553055c0a7916a854f03b424681e7097a1c741bc400581ea329c3a386f1000a19f203ec7510a5201f214fd09f035a479201ec0c113160a7c8ff911d02a6075c2b9898b008a00f2151d1ff0b0e45e201ec505059600f414fc62b22d606448e4403da3ea44748ff803d006260aa14dd16b24ce48645019194852311dc2359292851f45e429591d9223a0e148f3428ba9a21182136c65f0ca60534872423f8b6219fc3584235851e0812119c2332082064c8814233834a064482e4201840240c40c990f8840306940c89050833f08040cf823e843313a414841f7ac964cec9ac41f38b1a162c04141e78d421b220bcce87193630d40fe8c4882775a5c16e409bb31e07443cf934106e20cbc09d933531aa1d4416d825908be2be404d8681104505ce3cf839118be260c36a8894826b055c9df411d83da07ca08dcae50aed031616e80e92f4652840108177047502dea2e8e268167431c8ed82cd23a501f604883b9031d01d62f598d1213606648df40378f0e214200ad39d30ad003601b801500fa01d401c800d285a17d4a7f8c851b2256ac6ff4075802a00445df8015002201d401b807d016653049cd80b718ce36ec6e38d311b9a1deccca40b7990a560c6ff89d91c6501d605b80750c1e02ce01b880d1ca900de01b807589e2005201bc77d00ea15fc0598037018a4e6c307811b191a014c65140c580ea02cc062411b8b7e174463a40c5901a32b2059c01509e20054059939b00ea00dc307877d0afe530408d89d9018a07da08dce0b03ce350a062c4431cd502ce03a807d0166186c30c40b3802a00445df8015002201d430d859300fa046c05985e5018a1a6c71440b38afe186c28781350b72401c05981788237203403a4113a52a45940d491f8821716fc2e88e0c8127187c31390710366446a01bc01501264e6ca60801100ea01f401b993902161df43ae81131a6900de01b860f18d100de9cd94c10022042c3078dd71a6636f432487d7006d042e6e18d371bda1f5c181826c806f174401b40f5a2d647fc0d290ae818b5c04093852d2585024e03e801500ea00447378df280eb005403e8039005a08cca7f80750bf24afc97780c503ca004419187d30e164da40498c830b6e0f84318817101ea126c2d2890911a2318424d801125de042c64e948118f5042e5a78c7d13da327a07acb49046a31d462c8c8f191614743b2857d05ee26bc1459098818b31a46298c6518da0044a408c7080eb00b401c8015046653fc95f92ef00ea0314008969126d2024c10c85b73112241c4748bbf0236361c5cb89151c35031600a823325de00e495f802d0bf253fc5d38d9b1cca4bc47054075802a08cc9778039257e00b42fc807d29fe00449b485b700ea047406281731b8103166f48dc325e2) (q (ReplayFast.packedGroup 6 0x26c30a86090bfe000400781c703a6008498b81b70bd60dcc2f48509284e027c39d842310465a249874021b31e107cbf29819012258cc0339645080e149c1f587d902e61fb44e88508801f00342ff86090c2a026c010800f0f2200ac9b696c7007a00243e0858b2c5e4dec1f0835b066207341ff81e30bd60c944278691015500f6006809b001e5b1c01085ff007a00441fd810a807b003404d800f00565b1c3c8802107c205a40e583bb073e078c39e875102361f12015c00f0042000400685ff0c12026c1be801107d600f2007c00d0bfe026c015800f26da0a2a007c09b000200342ff86090c2a003c1fd806f06a1003e04d802b02da0084000800d0bfe56b41f0850702ea0fac9bc87ed07f21f64550822126560e9c0228353012a287c1b3800f02ee246c12282c705de220c43f886d116208ac1fb86712a722efc1b1880d2df1011600685ff0516026a015c00d0bfe185404d802b07f601141dd83bd0e7a1b4c3f994ec808b00ac00685ff01360fec00086090c2a01bc00685ff013600ac1fd8021000218241be803d833e0c9403a402b804200342ff8615051e0f84add8021051e141c1f08233001a17fc30486150136152c1fc966d074e00ac0ea826d06e60e4c28485e9013e18b48168423208e035c0738219088a1314020817904a60d8a015c22107c2026c1fc800d03ae0b9c09b962907460b7413481af0f5a0d8a010c001001a026c01e80e92f46005c01080450b16213a010c03d01d2026c00685ff07f629d41ff80012f4600840e5828f2c1218241be8045072a00441cf819f018a08dc2f5832531a248b411f927921b24624923815300550116000809b007a03a400685ff07f629d43048615008a01be977817c808b00342ff861515822c1201ec28f001a17fc04d8045007a00243e0835b063100f60228011001a01bc9b68045051e0004b0485ff0c12026c03e83f9073e02fcb3681d731d215b410982370bd60c94051807d07f218242ff85eb23360c941cf936d017e63a411b873d0f7e2a1c2af80ed007a1d0a051c0012c12026c1fc885907421f7c00687910c2617fc30486150f8a1d4c1da82a728161d0a03ec5ff063101be0228011051e000400685ff07d60c62022c00d01360d44022936d2c8a0f7453a4045801a17fc30a8127000258240eb401382226372000c0130002074c0e881c701364c5c00685ff0c120e54008839f008a17ac19281b722b20fe4004867311e200141ed998f014500163a3800506be19f2022c01301360e84008800d0f2200040e385ff0c12185402283db2d22060413c94a9080e01f439e874f05f657a42f58ad1059a0d8457c8b11083210b4c4a40458026026c1d08011072a00343c8800103a6071c98b85ff0c121854cc798dd003217ac192804507f2096c18d404580221524203830505622c44334806e802700040e981c7001a17fc304809b008a1e7c9b683910726663c06083510dfe559c1f38ab90e761cf44ce84072ff2004c2558b11311a114ca3e8828818300343048001008a4db4cc7841f01360e4c1c881d303a2071c98b86130bfe18542a5809131ba006407b898306a21f6437f956528d2559c1f38ab90b6e605c2f484c3099a1dc420381bf05422c44100867b08ce1a14284809f012e18bc877912922d2093c0ed409f977e2034b434097a22a42cc88496d9223d011600685ff0c2a04841a8402b81a21172000c09b00020e54022809b000200342ff861507fe0fec1c8802b29da4bbc10b402b8002003404d80450bfe0ffc1fd81e32d8e04fc1c881cd0c121854a7694692ace17a439d873d133a027c26684ab09260474015844d0585011600680010282184c04d839503ae0a3c19c83e70536101a000c00d0bfe185404d800102d207341fd92d303c61524147804500225f7c56080972f662b44a638445047e49e40ee927681574f244e34097801a026c2ff8001008a00440f192d3051e2b04bef83fb073e0ffc0e6861515a2531c0f9924724f6094c15e4045801a17fc969861506d90006006800129fe17fc30a801106d9000600681870ac6075494281370092184c2ff86090c2a026c969809706322b04085832507f2031c0d180c1054a00043df815f054e274452c4001801a061c94285ff0c12012409b81d5012e026c18c810b05660adc1928ac1018215cc022856307f2466c30a92d3298e0a2430998211002094c000806f058a0ba44418887116e238c05582831b463a2470a89b31cb902ae4008253073e1e8414484b10156213c233869d039e60443d482a92ddd073e4e884ff131501be037828d0b09025e969800d030e075409b85ff0c12185404d82092c520e8c17c82dd012e2b0416e8691039d061e144800d0c26026c0eb828f06a2061c1fc829b85e65c441f0418787420e7c30485ff03ae061c258966d0c26101c0048ac102160c948cd971101c21c7c1628467053611144e8898b09fe037c17688e085371e443e288010e76094c2bb82e9261e221c4e8898b11c613fa0eec62914b1076e0ee81db328d061e2f68186851f5b1c04d427fa27e42340cc91b8847f451c8de819d24e1048600894ff06d9026e0908011055e026c1fe81e5001a18540e3835b0e7a4d041dd836c844b0c2c15a918706b248aa090c09b001a079430a94ed2fbe5c143d082af07fa078c0f0854b0c12184c0e381cd0396) (ReplayFast.packedGroup 6 0x34ba03ac6390e721d043e486350086106c31d89f91f1e503403a839d2e0901f636f874f07f60ee203ac6dd0e9a67046c48f551daa066478e406f80da019c28c40138032004a01ec38d045d00ae5538f55035a3af2002c00107ca0014010c7410daa201ca76401380d2048a002c0050c2a025a006d64b13be08da002c005039a001404b939b07f60ff400083d907ca024411681c7039600e43078617147e00840068345002600ac38c969b05ba4d5cc3a803d0156504431488cc807b02aca08928d24d20d5c8cb402b80264e6c0154013a7365834467823d007a187c009403d81260caa006ca3f00724e6c006803d005700ac2db8013897e394c5df857f002500f697b88cf05ba1d143b5402b81261004322928a801b28fc01c939b045a2a8c287960d091a10c4467802b1f62024c0068b1304fd00aebef806e80434e6c2bc8bbf0c8a203c009cbbf0efe394c6f88e7100a63a92005c799265d001600083e5000a027ca7640058002002c19f84090042004c1f28091045a025c9cd86150c2e00e4002960901d6075c4f1954732ae181a002c20303060014a0584bf07525a84c5581fe804300041f285f100020f94009802114422c1430a860f0c2e00e42e9850f097e3a540b040218002027400540138002002c19f802107b20f9404881d3012e00ac30786150072663c009861708125ed49cd818313a203cc03a960d14ba5812015c00b00020f6404b860f0c2a663c20f81d101220084009861703a60d1419f83e5045a0c844f585d300724e6c28784650f76274434281f102ce26dc2cd8a5b0d8a2974233866d007a0bfc015403d807a188c31385d50bae22746d5403d90f600f48ec99a922f100f6545862f2eca498a015c02b0c5e479a005c02100020f641f28091007a582404b860f0c2a185c01c801303ae01f405983f901d602b400f807f0bd6002c4e8407f845a0ea403f8095028502ce04b800107ca18541ec80b2814702dc5df407d8bda02d4c14807c8027185430787db000208b4c3297e52c66004c402963100fb01f401c4095861a1eac303403d80020f94051802100020f641f2850703a2456404a860f0c2a28fccc78039007a0fe4bcd8093897e60c201ec001147e45641f2823108124e6c055803d06ae024c3a34099861a0dc4bf6879d320a0d32010c0990db61b8c36998a300020f940108ac107b20f94059c409071a2efc01c880f016d026e1168745061a0432010c0910132528436d86e30da6628c010807900020f941168b050c1e1854204939b064a00e4171833d0d624aa403740218da61b6c371809101322c0ca5098a300020f6404d8a57071a5dfc01040ab8c1634644078d008133026400083e50147025c04fc60f0bd5026636d86e30da600041ec83e50122025c30786150c2e00e404f83f9013255dc403939b0e8a028c4f1853d03ad028e11685070df608c41a6998f042a00f414183a913a1027e04b800107b2024404d8507013b0cfc204409b8c1e1b6c37186d3045a02740e981d1123e663c51f8795050e04ec2044097800202561f294ec81230f8c000407d85c6274203ac0f309d61f94287406f897e50442779296808b5c3c75f8f6503623bfa01fd6bf152500f648c819480570a7c943400f88fe003a010c9d1153d003e26496ba801b4704850819922b5002ea688593285e0bf2002c0050f62187c7434005800a41740d691a4800b065c0d0907080030034010936d0fbe003c0e981d1038e026c98b85ff0c12152c00580010f4200442f58325036e45643788009076e0fe401f826d01ea19cc00288f1340607dc1658899005611ec23686d7034e15ac13b402b805618b49df402baf8a474412582ea8003002c006802126da003c0e981c701364c5c00086130bfe182430a94ed06460f74a16895f080e116c2db85e9284e1bf439e938b28aa0b540158e8707060bda015c7ff101a00f41f9802b19aa33dc61e8ce30c5a276201ecbe11832303c5fc8bd518060c04323826a805702cc1f98b6107a230f2005c00f004206140c0800d26da1f7c0e981d1038e026c98b80010bfe18242a597e530326194b1980cb2c8a64d420384b10f420044004810f03120c9413689d100561efc2b8803d0016077c42e88fd008a0a4494a919111364a42022c1df10be237c9df84ff0225002e8f991fb219647d400582a2807b49548eb925108da4efa015c00f038e274400685ff01361e44000837d0f8a1db47448e151762325cac2833480430034010800f038e026c98b80010bfe182400883eb080e2b244a64021801a17fc30486130c2a0084439809b02da0004007998f0426074c0e393170b3a5dfcc19848b090e5f9401583f9129a17ac284809f25de025c31781ab02b500ae04d800d0c1217fc000800f262e071c010816d0b3a5dfcbf284870916184c30a88730ac2156c0e981d10a96101c1f58bbf329e00ac0ec831d126900ae3f687ef05a217a2010c00d0136185430485ff0c260004007998f0426107c01583eb06e6011441180212f120dd2010c373001a185430486130bfe003c0e3809b262e074c000802100560fac1fc8509013e108c28786fd16020744cc782130956001439e803c808b026c0079317038e00ac00686150bfe1824309800107d6142404f84230a1e1bf4cc782130e761fc401ec4c50cde05f2002c67322b20014478402b801a)))) (q (q (ReplayFast.packedGroup 6 0x278c942854b045a0cdc224810b1fa1053602a805100c2017c0a2864d0c96191c0a680fd1fb206bc0ac886110ce204c45a808d01123ba476480e32f1e12c42148fcd090e53540278016835f063c495819582a2018402f86490c8e5ecc34b8fe0831f017c43196c702b31934323818e82a3017c32686490c8e0d4c0a88fd902a605340ac8f0d1e5e3ed41b48f93045221ac4319285031f0c841a0819482a30544797814b1f6a051c78683531d6a063c7c981ab86d601720c7c05f0c9a1924114886b10da20dc0c781cd1dd1063e431814b1f6a051c786805f0c9a191c0c7808d010e3d24764992126120c840cac2071ef9063e02c976b1f9505461a9805900be193432481c303923d247e58ee9011a05447c9822918425daa0a8ceb506d20dbc7da815100ba3c320aec5950f99046e28e86490f0e0a52052c3e90001026e12b850081071a9c107982081031e64cb940738106078c57e808300e6070cad24073afea25041ca8afd01060574cac840300e6020412e8a8f001207aa039cafd010605744a083950f260c54254936f31d21b6c11c8073032a2a3a041d54f0001004e009872a8057004c015407580260d72039c01303cd01be009849280db004ccc5406b8026289a034c0130c49019e0098ab2809b004c9e2404b80262722023c0131e1d01160098b7e803b004c598401b80262caa00cc0132651005e0418013802601fc01c801900362b4400b88f90c1e185c55d8a1903562c34a778a7d04ea2b5200dc0012a82297c4e1804d0d96012c008806b00da61e43598687008a011c4cc80190036004c50c8a4503562c3457d8bbf07da01ca00cc1c10001005ebef801b000201fc034806700d601b400b966d00ea597456840178036006400b860f13fd006e000806700d6528c00e82fd0136006c0004049a6a6000200ec001061e01fc009804b02361e94c8a86188037071c65440138bfe006c009801d2fee000200ec01d0032005c02380490c12063c0eb401b800a0ccc00d806b133a4bbcab9821500de004c15f800080df005c033899d284e02bc00e80690032073c034806700d601b43048a06803b0114033804d0096005c00d801d008e01ac03680010c26353411681c70c2a32a403787e100220f940db94272ace61e43658a5f015e06fc21b84db042a268417e81af0a9a270c53480a50a7e4224299865920ed01be30a8ad0808b0114037806700da184c28b404580de0114033804d009201b431b85fb1322144a037c04500020754b26806e83ab000430d986900590116022806700da145c30b8ad0828305ec0a041ab957606ac53e41cf82460f820e0c38d065d02ee40680ba837f26e44da8987002226340fe89b0836f26743f9411b864e297c08d41af809a012c0238a531396288cc3e8a8507da433c91784df246106ae2218b0c834f1e2425241a38ea21d241c6805d0699067e1888224826f09c409b4143899a29b2087c665131e047a080c101028615a4087419598fe1a0a0c6d61d156d062e1ac81898292572a087c55d021d061e246827c830b139ca43418382da18c43e19832812705ec04981390e521cc441088550d8e1afca0a418187de1e1409c882110aa1b1c35f88af076505f60bd85bf2dbd05e629b858282ef4c0c0f6933d322505d607e835f025905ceac08e88824f096409340f581ea588433541698c2a00e209bc787026d058630485ff0c2a39843098de502c23a1c3eb80111d1e38643b0851f0b864fe4483882112ce20f45da815f1a0a0c24a728e85000205bc73f83cf159505862ff861507060e9470c8a9102bf3534000415b864200020a0c3cf25f209bcca283b11042513209fc115063d04ee186953b071e0e5c14b4137888619243eb85230936250cbbd966b11aa0f4c35b4127ac962622090cc21146d001e06984df000d02d605a8bbe80ff01fc02298690001026e1ec84068043008404d411f8042163a08ec02103810176010805c823700840c64113804228ca088c0212f01043e0108342821b0084be0410b804215ba082c021145d03d60108104818f008437340c580421d4a060c39905f902fe48897d0817b63d4c4440b783f2207a05acce11112350a059c73d15b102b614e81ee813b0524c3540978f0e23da04ac46d0895024e2df8a1a80fb1c4465140758b5e281a015c0f309162dfa010c07d0d9a1ce43f980750056008203ec0750056001203ac0450d9a1ce43f983e50001011630d85ff017900262c480088057000401587410e72298a015c075008a059c24787c300561d3c327865100fa1654004834904c654e203ed5ad008901d6022874f0c9e1944000899f2a7101163a094f30001010e29c811e807f186c05e402b80ea024c01f863100fa00aa01fc7410e721f2401f8165012a53cc98d403f8e821ce404980750086106c3a686cd008a00fc0ba85af0c660b4400885ee812701fc021841b0c9e1b3404986312da618dccaa89f92e2a5e3c0c589391b1240348018ef509be5c1a049c093012b1b7c03f874f26dd024e03f86df0e9e0ee439c87410f8a01fc9f489ee805700ac75f8f7103423cfa03fc61b0bfe00b203ec03f0e821ce4bc398af0f9101d6021841b0e821b743a687390c6a18e431d8f8f282e1f244fc826902d201f403a80e914da5e94bc78ae53382082c6c48f55201a404c78e90031dea14e426f8dbd02f6) (q (ReplayFast.packedGroup 6 0x192c3238473085212c421585351fba00d47b195f11e92003c0c98ec8808f000c00f8fd902023c340a48f2f2be23d2407e864909ba02542738fd0806b19044bb85e8803f000c3258647006a3f5424580471ec6190c00f84290962603200fc0351faa122c0238f6302d603c400b8241003e3c3423a846902ae3f847e8886b00ea4e0c4318fb5028e3df2023c01f1e1a02e401ac01f1e1a000c325864708e21f9c214853b09623f740238fb500aa3d8c317864b0c8e000c238842909663b24258803502923cbc02082d71f52630402f40478c96191c00184710852007c78687e70a763f7425880471ec6015631f85f10bd200443048592808f192c3238003003e3c343f3853b1fba011c0c18fe0808f03740b6864b0c8e000c238842909663b2400f8f0d006a0524797804100a2192434680470f425f34120824904a6093c7c98fa91efa03ac55a8c7f02ed011e25880472bd2017a023c1491e5e03acbbf8fa90c36094c04e401f800600d40288eb50c96191c0b380471fc211d421484b100aa3d8c02c8fb500b63f5425980dd1d92048cad6805d0526009400f810d06420d0414480af00f63df454b80790f3e1e6c11d8f9280b70524797804100a21924323802b1f52094c06d806512621a5a02cc0471fc2095402a8f630c8e192c0018475085212c40b3803502923cbc0208eb50c9a5e1c091805d1e9203dc02c8fd5096625f476488152f1e02347744059891618dc2ca87910b390156323864b0006011c7f08475085212c40b38a6d1d9212cc25a8fd51fba190cbbe8acf00b1011e0b38eb500aa3f440238fd500ba00747d480510c92293c3db854b3066103430d864311863d8c42d80db03bd011e02a8fd10c8e192c0018047085212c40b38eb509663b24af88f492f1e01747748435149d01560b38eb52bee0172023c06308e211a47ea8fd1007700ec77480e713b500ee0b3801d1f52123c0a48f2f0076011c13e8fb5036a3e4a01dc64d0c9203b4764803b1f260b240908226807703b476481491e5e0144273867f2f12118c014854b2f620c1c1a982c5122e04ca001c8bf117221c441981531ec6000c233806308e611c423a84691fb23f547f08fd100763ea40a78f0d008a039c0768ee91d9228dcbc882c5059213747c9978900520c1a022c1491e5e19343248167008e09f47da8def1f2500ee00184751fc211c47ea84731fb2054c7b1801d02ce0542001c1531ec622e442088bf10ca052479780031fb200ec7868167008a032c06d80dd00aa016c7d48fd51f263d24015818b1f69011601d8f0d006a22d40018fd902923cbc02080511d6a01940228fa904a20914129824b1f6a3e4c7f08f7d0f862bcc1a081ab2c8901160a48f2f0082014445a803500ca09040018fd900763c340b381531ec622e442088bb00ce3f540228ee9062e123c7f08f95049e3e4c7be81d305b2592c7a48353031101160018fd900763c340b381531ec622e44618035008a3f4406f80eb1d92064cbc38f48808b192c32480ce807700d445a80031fb222e442088c302923cbc02080510c9a192c32480f91026251c2a580c900ca01dc0218ee91f52021c76480eb00763ed401580451faa12047e880cf89be111a01dc1491e5e00ec7e540c982a63d8c06e80b9829e3f5203bc1491e5e251c2a5804100a201940218fa91f9603940a48f2f2e860d4c07c80cf06be3ed47c982d915e6592c7f0824f1ef9010e128825301f5000e45a883f02923cbc02880031e1a03e40ad8042800719240a48f2f1172230c0ac8fd1006a22d40a98f6301923d244208833117e243c432804100a204b403b81651f6a05147f0805b00ca093412382511efa3e4c7d481ed060e0b1416c8fcb1dd2033c00180b882b3153c206405b8c9a191c02d80db01aa3ea476497e513820a241028f7c825b00d445c88b502a63d8c06495f11e91032642081491e5e0104028864d0c962adc07e854b0a9e04b44098fd106a6021404680891dd23b2427980e101923f2c0ba8f9305b24c447d48fe101b6094c03240df916a22fc0a48f2f008201443248647090231fc120806501a6037c7748fa9132a20bc022825f1fc23e4c7da88db1ef9055e0a48f2f0c9211cc238847508d23f647ea8fe11fa205ac078818700ea4e0c0aacf931f6a090c7be4153917200d40a48f2f0082193432581c7039a3d2477480fd02a505260e88f490292072c0c88f6282a702344094151829e3c3205fc7b308f602fc0a2414f834a06440d48ec91e92605c7ee414d834a3c320a4d7311e1904062398100828f19343238329040d043e244822f021e098c33287932f71051632486470f66095423d86988203192c3238539085503ee7da97a71fc101860d48fdc80bf06447a44059891618f202ac0dd01b63f547d4825900cd0146326864900be01447b1814f02aa05247868fb51e5e01541a98369250a3e4caf3815880ab01447b181491e5e053c78681551f6a055c7ec81451d6a0402028c05103863cbc0a398451e1901460288fb50296072c79740519e920154028864d0c9601847868153028e03ec7ec8f2f00b206544948813011a07247744059828e3cbc07d815100b20154028805f0c9a192c323832103923f2c774808d102a206c41a88652eb65dac10382c51f26592c7be410b8c92191c34b406182a2018475a864b0c92063c462814d1e5e) (ReplayFast.packedGroup 6 0x21c4237835910c621247e893cb13ae0c842a5812501ee04c201ac03100063f3400f80071d6a00d47f0846f1fa2159402e40358052007c0b380031f9a001c242864d0c8e00ec41d8035002e0114131886b1efa218c11a403b8052000c7e6801f02ce0064003848502923cbc020864d0c9621c402280e71dd2021c01a8837102e03dc0914035800e039c7748a3705963f2a018c029003e00640018fcd000e0524797804100a2192c3248031118621a40198fa901ae209c48780351fc200ec7e884490a9618dc33a40358052042a019c01f02ce000c7e68007090a05247978649005603cc033882f04be0552018c029003e006400380031f9a0524797804100a2192432389291032035406b8f631f52190c02581f11fc21e8434c402980063f3400f8167000e09040338fa904a2094c1258fb51fc23df4332897e803f001c0018fcd02923cbc7ec802f00623b240148fdd098a6024af68fd1004e11b400f962d11963d8c4258ab71e9201fc2d785e8806300bc00380031f9a052479784c7301e29b45778fd11ec63d24236818d003d00a60188f7d006600c47be803500063f340a48f2f1d6a19343248fb5008e01347f095ef0cca00a4209840f0676254c5168fd1018a043c236801f0a8a23247c988711bdd01360178051017e1884b168f62808f00640018fcd02923cbc020864d0c96009c07b81032bde3d247f080892ab6051201ac0031f9a3ad40198fb504aa09441238fe11f523e4caf78027023900ce1a096c68063000c7e68007090a00c4125824d1f523ed4079806c806300cc3108f63308a00c47a44033805e01440198fe108f602fc7da803511fe5efa01ac01900063f34003848502923cbc0208051105625ec065806d1f5100ce00c800700063f340a48f2f00821934325864900663ed40d68f6301e2058cc22834f1e923e4c07e808931fa090a019c00700ea06b47b14031805e00640a48f2f0082193432580fd0112205442182c0805f152c00380031f9a0524797854f030a3f4200cc0031f9a001c0188f0d00663df40178ec9001e3f6407684c70c922c2424281491e5e603c10684150876575c7e880190a063f842a78fb504e61ecc55e400f81da12140b3820d002d001e0018fcd1d6a19240038fd9090e003c0188b091e1a059c02e878f0f361662007c00f1ec600d4764814d009a011a01ac00f1ec6011c0018fcd006a03840fd8fdd000e3f64bc381a91e1900d6023800f1ec63f540a48f2f1dd2013478680f900ee021c7648061000e3f647ea80031f9a052479784cd03f65e847e880350a9618c4973404d800e5e1c7ec40479faa05247978f4901fa011c774808d00ed011e7a4800f1ec6000c7e681931d92038404781972f523f72007c0031f9a001c7ec84871faa05ac0078f49008e3b240178089009e3ba40718017009a0664786404f82923cbc07e8076809b192c32681491e5e003c7a480fd008e3b240178041011220544358fd501b2000c7e680071fb2121c02880790482209402284791fc1011e0038fd902d6000c7e684871d6a03a402680471e1a04a4c0d804f00ba01a4b23404780063f340038fd9008e3f74007819d1e91011e2668054801f000c7e680071fb2121c007854b0c72030a007c1491e5e611478680f900620104326864b128e210c4238815008e017c7648087001d017e0018fcd000e3f64c228f0d0062121c7ea81491e5e0104028804d038a090477480d31055011e0018fcd02923cbc7ea80071fb2611478680351fa25e84258840f128e210c418884910ca1934323806308f23f8402595ef1f523df410280a705125f9c76440358c961924370400f838a3ba2003c00f1ec63f540018fcd02923cbc02080510c9a192c0238f0d000e61140a1962d1e923b2407b802f0112205403b88431dd200d40974007801e3d8c7ea80471e1a0524797800701fa017a003cfd51fba003c7b1847700063f340a48f2f000e3ba401a82c1108e231c00f8fd10aea5a74bef40079faa003c7b180471e1a058c23b80031f9a0524797806500ee00cc0178f7d1d9203a403d82c1108e001cc0d847d1fa101ee0078f63005e3b2407480331efa058c2bc80031f9a0524797854f1fa21a549c182611fc21f346a4407781a6000c7e681491e5e0104028864d0c96205402d884309ba137c0978fd10a96521a032c0471e1a023402fd8451e91011e0018fcd02923cbc020803101f2011c2a5854f006a3f44774948701a6137402d808d038e3d2202dc64d0c963aba023c1491e5e03e4018847700063f34020864d0c96251c421884b102a240404280470c3a3f74bd58ec9010e022477481d31e91011e02886af02f218d47ee400f9faa11dc315800f1e1a011c2a5805980fe00e2023c1491e5e251c4258051120201fc357403580063f340a48f2f0a96153cbae8fd0801f3f5403f800e803f192c324854f0891003e31580dd08ee3854ce88e87026a15e40018fcd02923cbc75a854b0a9e3f4423e840f260e15d495095e12eee09cca04866701e9000e32586470006007c7ec8473020210a42158f0d096214d47ee800f1faa12cc7648a6d1ec601fc31585e90c1200e2007c003003e3f6400786470c9611cc21484b100fe268a007c01f1fb2000c0808f0d02923cbc32495f11e9203f401a8fd100fe003a01ad73f2c3a0562007c0470006007c7ec81011e1a))) (q (ReplayFast.packedGroup 6 0x34084802f001e2f7a052c0570001028e68d880b00a901ce039801e813f0f64000409d9c52555c01d40959ace34d46a980bd1a9502261ce8088802b00541d940338c8e00ca021c39500160464021408f87de52bc9a4408987b2002a033c6030f1a1e540b484bf008a1e6403380890002536402786170c1e023602884af008d0226044879703750226044878d097d02263cb805a810f0e341f1800a810b202c0178d6c80fb013c4058c2480f70e74005402580c2011c020805b00a22614022401180220092010c011004101e600880a280ef00440b9403f802200fa03ac0112fb501b60088ad280d700445244069802201aa033c01101550196008983080c700442e9406180223a2202fc0111955016e0088e5280ab004468c405380223a6a028c0111be1013e0088c22809b0044758404b802235aa023c0111ce101160088ea4808700441f54041802236ca01ec011178100ee0088e26806b00442f640338a3a1d9400e402f901600c401780010bae186c3f08d1b07da12fc01983c300120084c868e288067202c018802f0002175c30d87e115c6346c1f68309164a2c8425f880f04e20f3caac88ab272e21f4492896915963a743ac96390e12088c3c48033059e29340d393a905a61a34272846f02960344ae04031897e1e34017803129e615e49cd80351a22183c30a861719ea33b466985bd005100d625f803127361e34537868d06120fb4019860f299239aa019d3ff1242229ccad4031a73600bc01887090c1e185430b80350ec60c0c1e4803307da33b467a813719a500d661d8c85191a12bc63740338fa21d8c18183c92aa222ac454887d124a222c22a803319da618467a4033912e0c0c384827104461e2452682cf29ca4ffc0d393a905a60d94128837f01fe03442a8846f328d00c60178d1119460fb430786150c2e55447358e4d1bd622b42de8821311100be25f880b0c36056c0178cad1a9a04ea017c4bf0fc255dc30786170c2a1c0c0158c6f00fa108464681f5190900aeabb8793020a53cc04089dd0345004603f801080531e1c0294027871a0c343ce98da804b672c7584023873a007ea76801189e202ec00f8011014a2f0a008c023003e0c8c0088d6d0796223c714800107ca61e41c6822f016e3a7200fc603004612c400f860f0bd1008e01180010c06183c7e140239b6a593400040219caa394c4058e3c803f5974000401d8fae05fa00cc5cb0281005e30181688017100c2028007800207941ff800700160064a7683e9002d00660e5963c802f0ff4003803d045a4bbcaa08b1d015a1b2c0e48016800f08b400381e507fe006400880251a3234044058d1a8033001c0f280ab003234045df880d1a350066aa086d30d960ffc1fe83e9045a201cb2381cd002d002e0e5800a802f0ff4977825f264a0b9400e400787fa079400c800107fe0d4c00382f3024e0fa400b861513c65f7c04f800e802f001c0f2801902c600041fe83ff06a60bcc09383e929da009c1a4829d05565cc4bef8123001e041c2f5860d0fba16b408f9649018d001e00f801900020d4c1fe83ff000e004401383490052005c01140078056008417a81e50032058c00083fd07fe001ca76402b8042007c00c800106a60ff41ff939b0c2a4bdc38c89e32c8e4c0cb9782250da6550400b402991024c92010c021070d008eb98822480430ff400c8163000208b41cc874b0e8a044200fc0ef00020ff4a6c94a3061e030200cc1c703ca0ff41ff800104ca00a400c94ed25de0fa44e2401987fe0ff4000834b0e8a1d2c01181e1003e0d4c077939b0c2a4bdc010819f003206c40cd90588047007c1a983fd07fe0004011802b03960892015c19b005646bc1af81cb22e500ae1ab8355039645c2014c3fd07fe04f40258a88804b1e34012850a804f02cc39e8745004b012c3e3401f8396007a011c25903ca0ff41ff8022803f0ffc1fe801f04b20d4c0f280010047049c1a389fd05e64c949cd98790eb253b200fc2f1003e44c41ac90ec803f0d5c1aa90e6801f0bfc007401daace0e1a00cc34704ca086c10882fc800f4bbc4e28123004a135c0034017802e0f3c1e58bc0802f2dcc1eb8d6a801f48d417f918d06b24982004c0092a01001e1898348800701fc0a48f2f001e3c3407c80171fb200bc160884300063f3400386490032137404a8fd1003e603c76440198c9619340a48f2f001e3c3407c8019008220540018fcd000e12140f48ec90366021c7ee8ee9098a144200bc00f1e1a001c00b814f1ec5005e011801d1dd2005c76480031f9a001cbbe81c5098a3d240d08fdc8047001c00e84ed1dd10076325864d02923cbc0078f0d01f2006402080171d92021c40a8843106a204c0118fd1000e014400e89472e8628dc2a5843f06a60b1447d821f1f26592c7be8043049a3ea40158fb4803b0524797800f1e1a03e400c8041002e0074764402380063f3400b8ec9000e60247ee800f03663c3200fc1491e5e003c78680f90032001c02084dd09d23ba400ec0cd010e016a00bc0031f9a001c4c08023000e000cbc68fcc801f000c7e68007090a1934323801f02ce00a400e8ec9098e03b400789810876005c7be80270162624c14494eb040a5794022401d80063f3400f8167000e12140a48f2f00a2191c01880351f5200ac079801d00ce20bc12f80331f6a3f847c98f7d10d6) (q (ReplayFast.packedGroup 5 0x1e5c00b80610022011c0af8001285e0154009804f0096019413880148043005c00687fb0042012c0008013003f1e4400f4021802e01840088047001a06040af8054802f17fc00640118c12003602c801100aa005c0278021009a016c3c18025009606f402f838d061a11644b888f511d200ec03a9373025609ec006934f177d00960128049008d0096012805f0042013402d861b002e013c3c1801100aa06f4039804a804b00840268017002201544b6804b00da024a010c05b0022015430180610c1e011c0078bbf0efa01dc30b805100020a1451f9381120d00161c6805906e2186c0e58004802f00845df801100aa00040138045004a016c016880d009a185c51f8081020a0144095821d0a36005a010c01100aa00041c6963d039600fc002401180220094010804d0022180c030860f008e185c028806706a6016c00083d900ae044c33c80771602105c01480448043004402d8021008e00fc030802f009e0fcc09c8821000216fc3608ca8805f0044012d4d900010086024801180b60d4c0258021009a00441f78bbf004a010401f8061134a011c017860d00a100be02080012c3625cc46888d909761aac01e804502de014ca42803a804b01641a9802100222efc026804b00b61e2c01d857b004a01440178033115225c4ca88459007a6314027402f8c3600841a98011177e000401180530df202a4041802b80de0012012c51d07de1e2c1a9961b12e223d4019803700a6522c022402186a6003c03c401788861c1c04b4007800e35b2002c0050015003e30a878d100e1c5c97b939b001e1f5c01080170062301c60e8bf7180215ec28e8761023610cc181868d14de2f4a010c6150f1a201c38b92f72736180c307802100c201540278045011a016a007c00f004300ac000400f8c1e005c30a878d100e1c5c97b939b001e2fa46b38d531a6a352c2578cbc801f02240004009801201ea006c099013612b2002c0050811001e6ad880b00950016002801f001a00940078001000a00843c18091101600f41e183d9009609bc00380470c1a04ec028808f0145009601c800f80120002006c005001a027c6af816100710036006800501222f0c0008005009a0fe43ac8e9d0ebe0f6400480851ada395403e85d733e6009c4b180a3006638a2006c005009a02445e1800107b200246b68e55003239cc09d860d014637cc006876101390036184804d0fa206e416f809c800f148c140817d02f623cc4868043272e24b405140058c2a0fe4002809125fe1ed4038815d04ce4e6c356876d0a16045c34686172d3e5a2c3c6860f0fb6001c0b4805d00d6018c01a8025014a01a404a85070056) (ReplayFast.packedGroup 4 0x1fc00080030c2a0272000c001001a001401c40018072003440584bf001200040118089000e00645e1809100150026007800906a6000c00980110c0602d2009c00f001a000c25f8e1480230124009400f8022000c007803f013900460018e0b0c2a17cc00840098012000c0af8ce080130024009c0031c150046001809c8013000c01f860f0139000e00680110006001600784be80070034008880b0002003400885cf0ec20014a518d6d079e000c4b187e9010a01f47f699e88007002472a851d000a0f8ca518d6d001a0f3c0018013073a00442e7876111d20074ad0813f1a3500260048013800a528c043888e800b001472a8d4d002600244474013800a395411680110c360c3c1ec801f003500165e1800d000a35b49a98ca91ce605c41eb832c800b00442a5800d17861bcc11685cf0c361d841e6826f107a25944b1895d10ee23a448195a12daa045420d817d1ce6004c1c68005095a095c99281f9255e0a646da80a109461be4c8184d5091a00aa009c00d0ec200442e7883d12c623a4ad0895d25b2259443b826f079a0e9428e86f30c361f4468d888f061200cca72892d1d3a58e40cc96433131004603f850900220004048807a802300345d883d70de600e43048e5d0116184c6f0400d80420134006861100a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39689 : (runProg 6 (evenMask 217) (s39689,get4 s39689 0) p39689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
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
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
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
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h14 h56 h64 h78 h79 h95 h96 h106 h111 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39689 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3220 64),Z6634,(R u1 Z4 1)⟩,⟨Z882,Z4314,Z7484,Z882⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R (R Z5273 u56 56) u106 106) u120 120),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u111 (R u79 Z2436 79) 111),(R Z5758 u106 106),(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩⟩,⟨⟨(R u68 Z173 68),Z3546,(R Z6809 u95 95),(R u68 Z173 68)⟩,⟨(R u117 Z1065 117),Z4542,(R Z7778 u95 95),(R u117 Z1065 117)⟩,⟨(R u68 Z1853 68),(R Z5381 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2658,(R (R Z5843 u56 56) u120 120),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z415 65),Z3732,Z7062,(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z4685,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2057,(R (R Z5490 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u117 Z2789 117),Z6114,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z637 79),Z4125,Z7228,(R u79 Z637 79)⟩,⟨Z1398,Z5133,Z1398,Z1398⟩,⟨Z2254,(R Z5664 u106 106),Z2254,Z2254⟩,⟨(R u57 Z3010 57),(R Z6366 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,Z6719,(R u65 Z29 65)⟩,⟨Z926,Z4366,Z7574,Z926⟩,⟨Z1723,(R (R Z5307 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2467,(R (R (R Z5779 u56 56) u106 106) u120 120),Z2467,Z2467⟩⟩,⟨⟨Z228,Z3585,(R Z6851 u95 95),Z228⟩,⟨Z1105,(R (R (R Z4576 u56 56) u106 106) u120 120),Z1105,Z1105⟩,⟨(R u117 Z1903 117),Z5407,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2700,Z5862,Z2700,Z2700⟩⟩,⟨⟨(R Z487 u78 78),Z3786,Z7083,(R Z487 u78 78)⟩,⟨Z1288,(R (R Z4717 u56 56) u120 120),Z1288,Z1288⟩,⟨(R u57 Z2093 57),Z5508,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2916 57),Z6162,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z661 14),Z4162,(R Z7298 u95 95),(R u14 Z661 14)⟩,⟨(R u96 Z1439 96),(R (R Z5161 u56 56) u120 120),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R Z2316 u47 47),Z5687,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3052,Z6434,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3422,Z6743,(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,(R (R Z4405 u56 56) u120 120),Z7645,Z970⟩,⟨Z1776,Z5326,Z1776,Z1776⟩,⟨Z2495,Z5801,Z2495,Z2495⟩⟩,⟨⟨(R u79 Z316 79),Z3641,(R Z6923 u95 95),(R u79 Z316 79)⟩,⟨Z1127,Z4613,Z1127,Z1127⟩,⟨Z1954,Z5429,Z1954,Z1954⟩,⟨(R u53 Z2729 53),Z5974,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u79 Z538 79),Z3833,Z7120,(R u79 Z538 79)⟩,⟨Z1328,Z5072,Z1328,Z1328⟩,⟨Z2158,(R Z5545 u106 106),Z2158,Z2158⟩,⟨(R u121 Z2936 121),Z6238,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 Z678 14),(R (R Z4238 u56 56) u120 120),(R Z7365 u95 95),(R u14 Z678 14)⟩,⟨(R Z1499 u95 95),(R (R Z5188 u56 56) u120 120),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2353,(R (R (R Z5713 u56 56) u106 106) u120 120),Z2353,Z2353⟩,⟨Z3094,Z6514,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3488,Z6777,(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),Z4490,(R Z7701 u95 95),(R u68 Z1010 68)⟩,⟨Z1815,(R (R Z5359 u56 56) u120 120),Z1815,Z1815⟩,⟨Z2599,Z5822,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z361 68),Z3694,Z7023,(R u68 Z361 68)⟩,⟨(R Z1179 u95 95),Z4656,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z1998 u47 47),(R (R (R Z5469 u56 56) u106 106) u120 120),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2749 117),Z6046,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z581 68),Z3875,Z7148,(R u68 Z581 68)⟩,⟨Z1363,Z5099,Z1363,Z1363⟩,⟨(R u111 Z2221 111),(R (R Z5573 u56 56) u120 120),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2952 57),Z6306,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4281,Z7448,(R u96 (R u79 Z790 79) 96)⟩,⟨Z1535,Z5219,Z1535,Z1535⟩,⟨Z2376,(R (R Z5734 u56 56) u120 120),Z2376,Z2376⟩,⟨Z3158,Z6561,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3265 64),Z6654,(R u1 Z15 1)⟩,⟨Z895,Z4334,Z7508,Z895⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5282,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u111 (R u79 Z2440 79) 111),(R Z5762 u106 106),(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3563,Z6821,(R u1 Z180 1)⟩,⟨Z1076,(R Z4554 u106 106),(R Z7785 u95 95),Z1076⟩,⟨(R u68 Z1860 68),Z5390,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2663,(R (R Z5848 u56 56) u120 120),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z424 65),Z3738,Z7068,(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),(R (R Z4693 u56 56) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2065,(R (R Z5495 u56 56) u120 120),Z2065,Z2065⟩,⟨(R u53 Z2819 53),Z6125,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z641 79),Z4133,Z7253,(R u79 Z641 79)⟩,⟨(R Z1419 u32 32),(R Z5138 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2274,(R Z5670 u106 106),Z2274,Z2274⟩,⟨(R u57 Z3014 57),Z6382,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3353,Z6727,(R u65 Z33 65)⟩,⟨Z941,Z4378,Z7586,Z941⟩,⟨Z1735,Z5311,Z1735,Z1735⟩,⟨(R u64 Z2471 64),(R (R (R Z5785 u56 56) u106 106) u120 120),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z264,Z3593,Z6865,Z264⟩,⟨Z1114,(R Z4585 u106 106),Z1114,Z1114⟩,⟨(R u117 Z1911 117),(R (R Z5412 u56 56) u120 120),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2713 u120 120),Z5867,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3793,Z7089,(R (R Z492 u78 78) u106 106)⟩,⟨Z1302,Z4721,Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z5526,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),Z6182,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4173 u56 56) u120 120),Z7305,(R u14 Z665 14)⟩,⟨Z1459,Z5169,Z1459,Z1459⟩,⟨(R Z2321 u47 47),(R (R Z5694 u56 56) u120 120),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u64 Z3063 64),Z6453,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3428,Z6754,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),Z4410,Z7650,(R u4 Z980 4)⟩,⟨Z1789,Z5333,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5805,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z330,Z3649,Z6940,Z330⟩,⟨Z1135,Z4625,Z1135,Z1135⟩,⟨Z1965,Z5448,Z1965,Z1965⟩,⟨(R u53 Z2736 53),Z5989,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3840,Z7129,(R u4 Z551 4)⟩,⟨Z1336,Z5080,Z1336,Z1336⟩,⟨Z2162,Z5552,Z2162,Z2162⟩,⟨(R u121 Z2940 121),Z6253,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z736 79),Z4250,Z7388,(R u79 Z736 79)⟩,⟨Z1507,Z5193,Z1507,Z1507⟩,⟨(R u14 Z2357 14),Z5718,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R Z3101 u128 128),Z6526,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3498,Z6783,(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R (R Z4500 u56 56) u120 120),Z7725,(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),Z5365,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2607,Z5826,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z371 68),Z3710,Z7042,(R u68 Z371 68)⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z4660 u56 56) u120 120),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2010,Z5473,Z2010,Z2010⟩,⟨Z2753,Z6061,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z589 68),Z3879,Z7161,(R u68 Z589 68)⟩,⟨Z1375,Z5104,Z1375,Z1375⟩,⟨Z2225,(R (R Z5581 u56 56) u120 120),Z2225,Z2225⟩,⟨(R u57 Z2956 57),Z6318,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4289,Z7461,(R u96 Z804 96)⟩,⟨Z1544,(R (R Z5231 u56 56) u120 120),Z1544,Z1544⟩,⟨(R (R Z2396 u78 78) u106 106),Z5740,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3183,(R Z6578 u95 95),Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6673,(R u65 Z21 65)⟩,⟨Z908,Z4350,Z7523,Z908⟩,⟨(R u65 Z1692 65),Z5291,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2444 111),(R Z5767 u106 106),(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3570,(R Z6839 u95 95),(R u65 Z206 65)⟩,⟨Z1090,(R Z4562 u106 106),Z7819,Z1090⟩,⟨Z1871,Z5395,Z1871,Z1871⟩,⟨Z2670,(R (R Z5853 u56 56) u120 120),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z431 65),Z3763,Z7072,(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z4704,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2078,(R (R Z5499 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u117 Z2843 117),Z6138,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z653 14),Z4142,Z7279,(R u14 Z653 14)⟩,⟨(R u96 Z1425 96),Z5145,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2287,(R (R Z5676 u56 56) u120 120),Z2287,Z2287⟩,⟨(R u121 Z3028 121),Z6406,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3373,Z6735,(R u4 (R u1 Z37 1) 4)⟩,⟨Z952,Z4389,(R Z7599 u95 95),Z952⟩,⟨Z1750,(R Z5317 u106 106),Z1750,Z1750⟩,⟨(R u111 Z2481 111),Z5789,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨Z277,Z3606,Z6879,Z277⟩,⟨Z1118,Z4596,Z1118,Z1118⟩,⟨Z1924,Z5417,Z1924,Z1924⟩,⟨(R Z2717 u120 120),(R (R Z5871 u56 56) u120 120),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z517,Z3799,(R Z7098 u95 95),Z517⟩,⟨Z1312,Z4730,Z1312,Z1312⟩,⟨Z2138,Z5533,Z2138,Z2138⟩,⟨(R u57 Z2928 57),Z6194,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4180,(R Z7323 u95 95),(R u14 Z669 14)⟩,⟨Z1472,(R (R Z5174 u56 56) u120 120),Z1472,Z1472⟩,⟨(R u111 Z2334 111),(R (R Z5702 u56 56) u120 120),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u64 Z3071 64),Z6480,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3446,Z6766,(R u4 Z145 4)⟩,⟨(R u4 Z987 4),Z4418,Z7669,(R u4 Z987 4)⟩,⟨Z1797,Z5339,Z1797,Z1797⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z5811 u56 56) u120 120),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3675,Z6967,(R u4 Z340 4)⟩,⟨Z1152,(R (R Z4634 u56 56) u120 120),Z1152,Z1152⟩,⟨Z1971,Z5455,Z1971,Z1971⟩,⟨(R u117 Z2740 117),Z6006,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3860,Z7133,(R u4 Z560 4)⟩,⟨Z1340,Z5086,Z1340,Z1340⟩,⟨Z2204,Z5559,Z2204,Z2204⟩,⟨(R u121 Z2944 121),Z6270,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4257,Z7407,(R u111 (R u79 Z744 79) 111)⟩,⟨(R u14 Z1517 14),Z5201,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u14 Z2361 14),Z5722,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6541,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3505,Z6788,(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R Z4514 u106 106),(R Z7737 u95 95),(R u53 Z1038 53)⟩,⟨(R u4 Z1831 4),Z5370,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2613,(R (R Z5833 u56 56) u120 120),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z378 68),Z3716,Z7048,(R u68 Z378 68)⟩,⟨(R (R Z1208 u32 32) u56 56),Z4672,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u111 Z2020 111),Z5479,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2761 53),Z6078,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z599,Z3883,Z7175,Z599⟩,⟨(R Z1388 u95 95),Z5108,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u111 Z2232 111),Z5586,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2977 121),Z6334,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4298 u56 56) u120 120),Z7468,(R u65 Z845 65)⟩,⟨Z1568,Z5252,Z1568,Z1568⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z5748 u56 56) u120 120),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3205 u128 128),(R Z6588 u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3323,Z6694,(R u65 Z25 65)⟩,⟨Z915,(R (R Z4356 u56 56) u120 120),Z7557,Z915⟩,⟨Z1706,Z5300,Z1706,Z1706⟩,⟨(R u111 Z2448 111),(R Z5773 u106 106),(R u111 Z2448 111),(R u111 Z2448 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3577,Z6843,(R u65 Z213 65)⟩,⟨Z1101,(R Z4570 u106 106),Z1101,Z1101⟩,⟨(R u53 Z1881 53),Z5401,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2690,(R (R Z5857 u56 56) u120 120),Z2690,Z2690⟩⟩,⟨⟨(R u14 Z453 14),Z3780,Z7076,(R u14 Z453 14)⟩,⟨(R u121 Z1277 121),(R (R Z4712 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2082 u120 120),(R (R Z5504 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u117 Z2847 117),Z6150,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u14 Z657 14),Z4154,Z7294,(R u14 Z657 14)⟩,⟨(R u96 Z1431 96),(R Z5154 u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2292 u106 106),Z5681,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3038 121),Z6418,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3386,(R Z6739 u95 95),(R u68 (R u65 Z63 65) 68)⟩,⟨Z966,Z4396,Z7619,Z966⟩,⟨(R Z1763 u106 106),Z5322,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u111 Z2487 111),Z5796,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R Z302 u15 15),Z3632,(R Z6892 u95 95),(R Z302 u15 15)⟩,⟨Z1123,(R (R Z4606 u56 56) u120 120),Z1123,Z1123⟩,⟨Z1946,Z5424,Z1946,Z1946⟩,⟨(R u53 Z2724 53),Z5958,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z529,Z3808,Z7113,Z529⟩,⟨Z1320,(R Z5063 u106 106),Z1320,Z1320⟩,⟨Z2151,Z5540,Z2151,Z2151⟩,⟨(R u121 Z2932 121),Z6214,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z674 14),Z4188,(R Z7344 u95 95),(R u14 Z674 14)⟩,⟨(R Z1495 u95 95),(R (R Z5183 u56 56) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2349,Z5707,Z2349,Z2349⟩,⟨Z3087,(R Z6498 u95 95),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3458,(R Z6770 u95 95),(R u4 Z152 4)⟩,⟨(R u68 Z1002 68),Z4477,Z7689,(R u68 Z1002 68)⟩,⟨Z1805,Z5355,Z1805,Z1805⟩,⟨Z2576,Z5815,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z347 4),Z3684,Z6997,(R u4 Z347 4)⟩,⟨Z1161,Z4638,Z1161,Z1161⟩,⟨Z1975,(R Z5464 u106 106),Z1975,Z1975⟩,⟨(R u117 Z2744 117),Z6022,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3866,(R Z7139 u95 95),(R u4 Z566 4)⟩,⟨Z1349,(R Z5092 u106 106),Z1349,Z1349⟩,⟨(R Z2215 u47 47),Z5566,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2948 57),Z6286,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z758,(R Z4273 u106 106),Z7440,Z758⟩,⟨(R u96 Z1527 96),(R Z5212 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2365,(R (R Z5728 u56 56) u120 120),Z2365,Z2365⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6549,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3533,Z6796,(R u68 Z169 68)⟩,⟨(R u117 Z1058 117),(R (R Z4538 u56 56) u120 120),Z7759,(R u117 Z1058 117)⟩,⟨(R u4 Z1837 4),(R Z5376 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2639,Z5837,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z389 1),Z3722,Z7055,(R u1 Z389 1)⟩,⟨(R u96 Z1219 96),(R (R Z4678 u56 56) u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2052,Z5486,Z2052,Z2052⟩,⟨(R u117 Z2785 117),Z6094,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z608 14),Z3889,Z7198,(R u14 Z608 14)⟩,⟨(R Z1392 u95 95),Z5127,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2242,Z5656,Z2242,Z2242⟩,⟨(R u57 Z3000 57),Z6354,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z864,Z4305,Z7474,Z864⟩,⟨(R u96 Z1643 96),Z5265,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u111 (R u79 Z2431 79) 111),(R Z5754 u106 106),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,⟨Z3209,Z6610,Z3209,Z3209⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3237 u47 47),Z6638,(R u1 Z12 1)⟩,⟨Z885,Z4322,Z7491,Z885⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5274 u106 106),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u111 (R u79 Z2437 79) 111),(R Z5759 u106 106),(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩⟩,⟨⟨(R u68 Z174 68),Z3547,Z6814,(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),Z4543,(R Z7780 u95 95),(R u117 Z1067 117)⟩,⟨(R u68 Z1854 68),Z5383,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2660,Z5845,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z418 65),Z3733,Z7063,(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z4686,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2058,Z5492,Z2058,Z2058⟩,⟨Z2806,Z6118,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z638 79),Z4126,Z7238,(R u79 Z638 79)⟩,⟨Z1410,(R (R Z5134 u56 56) u120 120),Z1410,Z1410⟩,⟨Z2264,(R Z5665 u106 106),Z2264,Z2264⟩,⟨(R u57 Z3011 57),Z6370,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3341,Z6721,(R u65 Z30 65)⟩,⟨Z935,Z4368,Z7576,Z935⟩,⟨Z1726,(R (R Z5308 u56 56) u120 120),Z1726,Z1726⟩,⟨(R u64 Z2468 64),(R Z5782 u106 106),(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u14 Z243 14),Z3586,(R Z6852 u95 95),(R u14 Z243 14)⟩,⟨Z1108,(R Z4577 u106 106),Z1108,Z1108⟩,⟨(R u117 Z1905 117),(R (R Z5408 u56 56) u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2701,(R (R Z5863 u56 56) u120 120),Z2701,Z2701⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3787,Z7085,(R (R Z488 u78 78) u106 106)⟩,⟨Z1291,(R (R Z4718 u56 56) u120 120),Z1291,Z1291⟩,⟨(R u57 Z2095 57),(R Z5522 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2917 57),Z6170,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z662 14),Z4164,Z7301,(R u14 Z662 14)⟩,⟨Z1444,Z5164,Z1444,Z1444⟩,⟨(R Z2318 u47 47),(R (R Z5689 u56 56) u120 120),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u64 Z3058 64),Z6436,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3424,Z6744,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z4406 u56 56) u120 120),Z7646,(R u4 Z973 4)⟩,⟨Z1782,Z5328,Z1782,Z1782⟩,⟨Z2498,Z5802,Z2498,Z2498⟩⟩,⟨⟨Z317,Z3642,Z6928,Z317⟩,⟨Z1128,Z4618,Z1128,Z1128⟩,⟨Z1959,Z5430,Z1959,Z1959⟩,⟨(R u53 Z2731 53),Z5978,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z543,Z3835,Z7123,Z543⟩,⟨Z1330,Z5074,Z1330,Z1330⟩,⟨Z2159,(R (R (R Z5547 u56 56) u106 106) u120 120),Z2159,Z2159⟩,⟨(R u121 Z2937 121),Z6242,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 Z732 79),(R (R Z4240 u56 56) u120 120),(R Z7366 u95 95),(R u79 Z732 79)⟩,⟨Z1500,(R (R Z5189 u56 56) u120 120),Z1500,Z1500⟩,⟨Z2354,(R Z5714 u106 106),Z2354,Z2354⟩,⟨Z3098,Z6517,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3489,Z6780,(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),Z4494,Z7719,(R u68 Z1012 68)⟩,⟨Z1816,Z5362,Z1816,Z1816⟩,⟨Z2601,Z5823,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z365 68),Z3696,Z7027,(R u68 Z365 68)⟩,⟨(R Z1180 u95 95),(R (R Z4657 u56 56) u120 120),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2003 u47 47),(R Z5470 u106 106),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2750 117),Z6050,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z583 68),Z3876,Z7154,(R u68 Z583 68)⟩,⟨Z1364,Z5100,Z1364,Z1364⟩,⟨(R u111 Z2222 111),Z5575,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2953 57),Z6309,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4282,Z7449,(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 Z1537 96),Z5220,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2377,Z5736,Z2377,Z2377⟩,⟨(R u64 Z3170 64),Z6562,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3267 64),Z6657,(R u1 Z16 1)⟩,⟨Z901,Z4338,Z7514,Z901⟩,⟨(R (R u96 Z1658 96) u128 128),Z5284,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u111 Z2441 111),(R (R (R Z5764 u56 56) u106 106) u120 120),(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨(R u1 Z182 1),Z3566,Z6825,(R u1 Z182 1)⟩,⟨Z1081,(R Z4557 u106 106),(R Z7787 u95 95),Z1081⟩,⟨(R u68 Z1862 68),Z5391,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2665,(R (R Z5849 u56 56) u120 120),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z427 65),Z3739,Z7069,(R u65 Z427 65)⟩,⟨(R u57 Z1253 57),(R (R Z4694 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2067,Z5496,Z2067,Z2067⟩,⟨(R u53 Z2820 53),Z6126,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z644,Z4134,(R Z7260 u95 95),Z644⟩,⟨(R Z1420 u32 32),Z5139,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2276,(R Z5671 u106 106),Z2276,Z2276⟩,⟨(R u57 Z3015 57),Z6386,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3355,Z6732,(R u65 Z34 65)⟩,⟨Z942,(R Z4381 u106 106),(R Z7588 u95 95),Z942⟩,⟨Z1736,Z5312,Z1736,Z1736⟩,⟨Z2472,(R Z5786 u106 106),Z2472,Z2472⟩⟩,⟨⟨Z270,Z3594,Z6869,Z270⟩,⟨Z1115,(R Z4586 u106 106),Z1115,Z1115⟩,⟨(R u117 Z1913 117),(R (R Z5413 u56 56) u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2714 u120 120),Z5868,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨Z493,Z3794,Z7090,Z493⟩,⟨Z1305,Z4722,Z1305,Z1305⟩,⟨(R u121 Z2126 121),(R (R Z5528 u56 56) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),Z6186,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z666 14),(R (R Z4174 u56 56) u120 120),Z7310,(R u14 Z666 14)⟩,⟨Z1469,Z5170,Z1469,Z1469⟩,⟨(R u111 Z2322 111),Z5696,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u64 Z3064 64),Z6462,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3430,Z6760,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),Z4413,(R Z7655 u95 95),(R u4 Z982 4)⟩,⟨Z1790,Z5334,Z1790,Z1790⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5806,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z334,Z3651,Z6942,Z334⟩,⟨Z1137,Z4626,Z1137,Z1137⟩,⟨Z1966,Z5449,Z1966,Z1966⟩,⟨(R u117 Z2737 117),Z5990,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3841,Z7130,(R u4 Z554 4)⟩,⟨Z1337,Z5081,Z1337,Z1337⟩,⟨Z2189,(R (R Z5555 u56 56) u120 120),Z2189,Z2189⟩,⟨(R u121 Z2941 121),Z6254,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4252,Z7393,(R u111 (R u79 Z738 79) 111)⟩,⟨(R u14 Z1508 14),Z5194,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u14 Z2358 14),Z5719,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨Z3102,(R Z6533 u95 95),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3500,(R Z6784 u95 95),(R u68 Z162 68)⟩,⟨Z1023,Z4501,Z7728,Z1023⟩,⟨(R u4 Z1825 4),Z5366,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2608,(R (R Z5828 u56 56) u120 120),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z372 68),Z3712,Z7043,(R u68 Z372 68)⟩,⟨(R Z1205 u56 56),Z4665,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u111 Z2011 111),Z5476,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2758 53),Z6062,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3880,Z7163,(R u68 Z590 68)⟩,⟨Z1376,(R Z5105 u106 106),Z1376,Z1376⟩,⟨(R u111 Z2226 111),(R (R Z5582 u56 56) u120 120),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z2973 121),Z6322,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4290,Z7462,(R u1 Z814 1)⟩,⟨(R Z1551 u78 78),Z5232,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z5743 u56 56) u120 120),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3202,(R Z6582 u95 95),Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,Z6674,(R u65 Z22 65)⟩,⟨Z911,Z4352,Z7526,Z911⟩,⟨(R u65 Z1694 65),(R (R Z5294 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 (R u79 Z2445 79) 111),(R Z5768 u106 106),(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3572,Z6840,(R u65 Z207 65)⟩,⟨Z1097,(R Z4564 u106 106),Z7823,Z1097⟩,⟨(R u53 Z1874 53),Z5396,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2680,Z5854,Z2680,Z2680⟩⟩,⟨⟨Z436,Z3775,(R Z7073 u95 95),Z436⟩,⟨(R u121 Z1271 121),Z4706,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2079 u120 120),Z5500,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u117 Z2844 117),Z6142,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u14 Z654 14),(R Z4149 u106 106),Z7281,(R u14 Z654 14)⟩,⟨(R u96 Z1426 96),Z5147,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2289 u106 106),Z5677,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3029 121),Z6409,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3382,Z6736,(R u4 (R u1 Z38 1) 4)⟩,⟨Z958,Z4390,(R Z7600 u95 95),Z958⟩,⟨(R Z1760 u106 106),Z5319,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u111 Z2482 111),(R (R Z5792 u56 56) u120 120),(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R Z279 u78 78),Z3611,Z6886,(R Z279 u78 78)⟩,⟨Z1119,Z4598,Z1119,Z1119⟩,⟨Z1937,Z5419,Z1937,Z1937⟩,⟨(R Z2718 u120 120),Z5872,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R Z518 u15 15),Z3800,Z7103,(R Z518 u15 15)⟩,⟨Z1313,Z5058,Z1313,Z1313⟩,⟨Z2145,Z5534,Z2145,Z2145⟩,⟨(R u57 Z2929 57),Z6202,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z670 14),Z4182,Z7333,(R u14 Z670 14)⟩,⟨Z1473,Z5176,Z1473,Z1473⟩,⟨(R u111 Z2336 111),(R (R Z5703 u56 56) u120 120),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3072,Z6486,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3451,Z6767,(R u4 Z148 4)⟩,⟨(R u4 Z989 4),Z4420,Z7674,(R u4 Z989 4)⟩,⟨Z1799,Z5352,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5812 u56 56) u120 120),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z3677,Z6972,(R u4 Z341 4)⟩,⟨Z1155,(R (R Z4635 u56 56) u120 120),Z1155,Z1155⟩,⟨Z1972,(R (R Z5460 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u117 Z2741 117),Z6010,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3861,Z7135,(R u4 Z561 4)⟩,⟨Z1341,Z5087,Z1341,Z1341⟩,⟨(R Z2210 u47 47),(R (R Z5562 u56 56) u120 120),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2945 121),Z6274,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4258,Z7413,(R u111 (R u79 Z746 79) 111)⟩,⟨Z1518,(R (R Z5204 u56 56) u120 120),Z1518,Z1518⟩,⟨Z2362,Z5724,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6542,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3527,Z6789,(R u68 Z166 68)⟩,⟨(R u53 Z1043 53),Z4528,Z7743,(R u53 Z1043 53)⟩,⟨(R u4 Z1833 4),Z5372,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2623,(R (R Z5834 u56 56) u120 120),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z379 68),Z3718,Z7049,(R u68 Z379 68)⟩,⟨(R u96 Z1210 96),Z4674,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u111 Z2021 111),Z5481,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2762 53),Z6082,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u14 Z605 14),Z3884,Z7177,(R u14 Z605 14)⟩,⟨(R Z1389 u95 95),(R (R Z5111 u56 56) u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u111 Z2233 111),(R Z5653 u106 106),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2979 121),Z6336,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4300 u56 56) u120 120),Z7469,(R u65 Z849 65)⟩,⟨Z1571,(R (R Z5254 u56 56) u120 120),Z1571,Z1571⟩,⟨(R u111 Z2428 111),(R (R Z5749 u56 56) u120 120),(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨(R Z3206 u128 128),(R Z6594 u95 95),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3325,Z6716,(R u65 Z26 65)⟩,⟨Z916,Z4357,Z7562,Z916⟩,⟨Z1712,Z5302,Z1712,Z1712⟩,⟨Z2454,(R (R (R Z5775 u56 56) u106 106) u120 120),Z2454,Z2454⟩⟩,⟨⟨(R u65 Z218 65),Z3578,Z6844,(R u65 Z218 65)⟩,⟨Z1102,(R (R (R Z4573 u56 56) u106 106) u120 120),Z1102,Z1102⟩,⟨(R u53 Z1885 53),Z5402,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R Z2691 u56 56),(R (R Z5858 u56 56) u120 120),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨Z456,Z3782,Z7077,Z456⟩,⟨(R u121 Z1279 121),(R (R Z4713 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R (R Z5505 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u117 Z2848 117),Z6153,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z658 14),Z4157,Z7295,(R u14 Z658 14)⟩,⟨(R u96 Z1432 96),(R Z5155 u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2293,(R (R Z5683 u56 56) u120 120),Z2293,Z2293⟩,⟨(R u121 Z3039 121),Z6422,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3388,Z6740,(R u68 (R u65 Z64 65) 68)⟩,⟨Z967,Z4397,Z7639,Z967⟩,⟨(R Z1764 u106 106),(R (R Z5323 u56 56) u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u111 Z2489 111),Z5797,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R Z303 u15 15),Z3633,Z6897,(R Z303 u15 15)⟩,⟨Z1124,(R (R Z4608 u56 56) u120 120),Z1124,Z1124⟩,⟨Z1948,Z5425,Z1948,Z1948⟩,⟨(R u53 Z2725 53),Z5962,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u79 Z531 79),Z3809,Z7114,(R u79 Z531 79)⟩,⟨Z1322,Z5066,Z1322,Z1322⟩,⟨Z2154,Z5541,Z2154,Z2154⟩,⟨(R u121 Z2933 121),Z6218,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z675 14),Z4197,Z7349,(R u14 Z675 14)⟩,⟨(R Z1496 u95 95),Z5185,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2350,(R Z5708 u106 106),Z2350,Z2350⟩,⟨Z3088,Z6502,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3469,Z6773,(R u4 Z153 4)⟩,⟨(R u68 Z1004 68),Z4481,Z7693,(R u68 Z1004 68)⟩,⟨Z1808,Z5356,Z1808,Z1808⟩,⟨Z2581,Z5816,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z351 4),Z3689,(R Z7004 u95 95),(R u4 Z351 4)⟩,⟨Z1162,Z4641,Z1162,Z1162⟩,⟨Z1976,(R Z5466 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2745 117),Z6030,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3868,(R Z7140 u95 95),(R u68 Z574 68)⟩,⟨Z1353,Z5094,Z1353,Z1353⟩,⟨(R u111 Z2216 111),(R (R Z5568 u56 56) u120 120),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z2949 57),Z6294,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u14 Z771 14),(R Z4274 u106 106),(R Z7444 u95 95),(R u14 Z771 14)⟩,⟨(R u96 Z1528 96),Z5215,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u14 Z2366 14),Z5729,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6550,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3534,Z6798,(R u68 Z170 68)⟩,⟨(R u117 Z1059 117),(R (R Z4539 u56 56) u120 120),Z7764,(R u117 Z1059 117)⟩,⟨(R u4 Z1838 4),(R (R (R Z5378 u56 56) u106 106) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2646,(R (R Z5839 u56 56) u120 120),Z2646,Z2646⟩⟩,⟨⟨(R u1 Z392 1),Z3725,Z7056,(R u1 Z392 1)⟩,⟨(R u96 Z1222 96),(R (R Z4680 u56 56) u120 120),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2053 u56 56),Z5487,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u117 Z2786 117),Z6102,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z3958 u56 56) u120 120),Z7205,(R u14 Z609 14)⟩,⟨(R Z1393 u95 95),(R Z5128 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2243,(R (R Z5659 u56 56) u120 120),Z2243,Z2243⟩,⟨(R u57 Z3001 57),Z6358,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z869,Z4306,Z7475,Z869⟩,⟨(R u96 Z1644 96),Z5266,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u111 Z2432 111),(R Z5755 u106 106),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3211,Z6614,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R u111 Z3254 111),Z6646,(R u1 Z13 1)⟩,⟨Z887,Z4326,Z7499,Z887⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5276 u106 106),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u111 Z2438 111),(R Z5760 u106 106),(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨Z175,Z3550,Z6819,Z175⟩,⟨(R u117 Z1069 117),Z4552,(R Z7782 u95 95),(R u117 Z1069 117)⟩,⟨(R u68 Z1857 68),(R (R Z5386 u56 56) u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2661,Z5846,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z421 65),Z3735,Z7064,(R u65 Z421 65)⟩,⟨(R u57 Z1244 57),Z4690,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2060,Z5493,Z2060,Z2060⟩,⟨(R u53 Z2817 53),Z6119,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z639 79),Z4130,Z7244,(R u79 Z639 79)⟩,⟨(R Z1415 u32 32),Z5136,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2266,(R Z5666 u106 106),Z2266,Z2266⟩,⟨(R u57 Z3012 57),Z6374,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3351,(R Z6722 u95 95),(R u65 Z31 65)⟩,⟨Z938,Z4373,Z7578,Z938⟩,⟨Z1729,(R (R Z5309 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2469,(R (R (R Z5783 u56 56) u106 106) u120 120),Z2469,Z2469⟩⟩,⟨⟨(R u14 Z248 14),Z3589,Z6857,(R u14 Z248 14)⟩,⟨Z1110,(R Z4578 u106 106),Z1110,Z1110⟩,⟨(R u117 Z1907 117),Z5410,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2706,(R (R Z5864 u56 56) u120 120),Z2706,Z2706⟩⟩,⟨⟨(R Z490 u106 106),Z3789,(R Z7086 u95 95),(R Z490 u106 106)⟩,⟨Z1299,(R (R Z4719 u56 56) u120 120),Z1299,Z1299⟩,⟨(R u121 Z2121 121),Z5524,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),Z6174,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z663 14),Z4165,Z7302,(R u14 Z663 14)⟩,⟨Z1447,Z5165,Z1447,Z1447⟩,⟨(R Z2319 u47 47),Z5691,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u64 Z3059 64),Z6442,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3425,Z6746,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4408 u56 56) u120 120),Z7647,(R u4 Z976 4)⟩,⟨Z1787,(R Z5330 u106 106),Z1787,Z1787⟩,⟨(R Z2506 u128 128),(R (R Z5803 u56 56) u120 120),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R u79 Z321 79),Z3644,Z6934,(R u79 Z321 79)⟩,⟨Z1129,Z4622,Z1129,Z1129⟩,⟨Z1961,(R Z5444 u106 106),Z1961,Z1961⟩,⟨(R u53 Z2732 53),Z5982,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z546,Z3837,Z7124,Z546⟩,⟨Z1331,Z5076,Z1331,Z1331⟩,⟨Z2160,(R Z5549 u106 106),Z2160,Z2160⟩,⟨(R u121 Z2938 121),Z6246,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 Z733 79),Z4241,Z7373,(R u79 Z733 79)⟩,⟨Z1505,Z5191,Z1505,Z1505⟩,⟨(R u14 Z2355 14),(R Z5716 u106 106),(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R Z3099 u128 128),Z6518,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3495,Z6781,(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R (R Z4497 u56 56) u120 120),Z7721,(R u68 Z1013 68)⟩,⟨Z1817,(R Z5363 u106 106),Z1817,Z1817⟩,⟨Z2602,(R (R Z5824 u56 56) u120 120),Z2602,Z2602⟩⟩,⟨⟨(R u68 Z366 68),Z3707,Z7038,(R u68 Z366 68)⟩,⟨(R Z1181 u95 95),(R (R Z4658 u56 56) u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u111 Z2005 111),(R Z5471 u106 106),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2751 117),Z6054,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3877,Z7158,(R u68 Z586 68)⟩,⟨Z1367,Z5101,Z1367,Z1367⟩,⟨Z2223,Z5576,Z2223,Z2223⟩,⟨(R u57 Z2954 57),Z6310,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4285,(R Z7455 u95 95),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u96 Z1539 96),Z5228,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2382,Z5737,Z2382,Z2382⟩,⟨(R u64 Z3173 64),(R Z6570 u95 95),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 Z3270 64),Z6658,(R u1 Z18 1)⟩,⟨Z903,Z4344,Z7518,Z903⟩,⟨(R u1 Z1663 1),(R (R Z5288 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z5765 u106 106),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3568,(R Z6830 u95 95),(R u1 Z186 1)⟩,⟨Z1087,(R Z4558 u106 106),(R Z7789 u95 95),Z1087⟩,⟨(R u68 Z1863 68),(R (R Z5393 u56 56) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2666,Z5851,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z428 65),Z3741,Z7070,(R u65 Z428 65)⟩,⟨(R u121 Z1265 121),(R (R Z4696 u56 56) u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2071,Z5497,Z2071,Z2071⟩,⟨(R u53 Z2821 53),Z6129,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z645,Z4136,(R Z7261 u95 95),Z645⟩,⟨(R u96 Z1421 96),Z5140,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2278,Z5672,Z2278,Z2278⟩,⟨(R u121 Z3026 121),Z6394,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨Z35,Z3357,Z6733,Z35⟩,⟨Z947,(R Z4382 u106 106),Z7593,Z947⟩,⟨Z1739,Z5313,Z1739,Z1739⟩,⟨(R u64 Z2473 64),(R Z5787 u106 106),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R Z275 u78 78),Z3595,Z6870,(R Z275 u78 78)⟩,⟨Z1116,Z4589,Z1116,Z1116⟩,⟨(R u117 Z1914 117),(R (R Z5414 u56 56) u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2715 u120 120),(R (R Z5869 u56 56) u120 120),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R Z514 u15 15),Z3795,Z7091,(R Z514 u15 15)⟩,⟨Z1310,Z4725,Z1310,Z1310⟩,⟨(R u121 Z2128 121),Z5531,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),Z6190,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u14 Z667 14),Z4177,Z7316,(R u14 Z667 14)⟩,⟨Z1470,Z5171,Z1470,Z1470⟩,⟨(R u111 Z2323 111),Z5697,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨(R u64 Z3069 64),Z6470,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3443,Z6764,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),Z4414,(R Z7656 u95 95),(R u4 Z984 4)⟩,⟨Z1793,(R (R Z5336 u56 56) u120 120),Z1793,Z1793⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z5807 u56 56) u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z3671,Z6949,(R u4 Z335 4)⟩,⟨Z1146,Z4630,Z1146,Z1146⟩,⟨Z1968,(R (R Z5450 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u117 Z2738 117),Z5998,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3854,Z7131,(R u4 Z555 4)⟩,⟨Z1338,(R (R Z5084 u56 56) u120 120),Z1338,Z1338⟩,⟨Z2191,Z5557,Z2191,Z2191⟩,⟨(R u121 Z2942 121),Z6262,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4253,Z7401,(R u111 (R u79 Z740 79) 111)⟩,⟨Z1509,Z5196,Z1509,Z1509⟩,⟨Z2359,Z5720,Z2359,Z2359⟩,⟨(R Z3103 u128 128),Z6537,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3501,Z6785,(R u68 Z163 68)⟩,⟨(R u53 Z1027 53),Z4502,(R Z7733 u95 95),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),Z5367,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2610,Z5831,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z373 68),Z3713,(R Z7044 u95 95),(R u68 Z373 68)⟩,⟨(R (R Z1206 u32 32) u56 56),Z4668,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u111 Z2012 111),(R (R Z5477 u56 56) u120 120),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2759 53),Z6070,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3881,Z7168,(R u68 Z592 68)⟩,⟨Z1377,Z5106,Z1377,Z1377⟩,⟨(R u111 Z2228 111),(R (R Z5583 u56 56) u120 120),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z2974 121),Z6326,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4294,Z7464,(R u65 Z840 65)⟩,⟨Z1564,Z5233,Z1564,Z1564⟩,⟨(R Z2398 u78 78),Z5744,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3203,(R Z6585 u95 95),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,Z6676,(R u65 Z23 65)⟩,⟨Z913,(R (R Z4353 u56 56) u120 120),Z7542,Z913⟩,⟨(R u65 Z1698 65),Z5296,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R (R (R Z5770 u56 56) u106 106) u120 120),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3574,Z6841,(R u65 Z208 65)⟩,⟨Z1098,(R Z4565 u106 106),Z7833,Z1098⟩,⟨(R u53 Z1877 53),Z5398,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2681,Z5855,Z2681,Z2681⟩⟩,⟨⟨Z440,Z3776,Z7074,Z440⟩,⟨(R u121 Z1274 121),Z4708,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2080 u120 120),Z5502,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u117 Z2845 117),Z6146,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4150 u106 106),Z7283,(R u14 Z655 14)⟩,⟨(R u96 Z1427 96),(R Z5149 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2290 u106 106),Z5679,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3036 121),Z6410,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3384,Z6737,(R u4 (R u1 Z39 1) 4)⟩,⟨Z961,Z4393,(R Z7601 u95 95),Z961⟩,⟨Z1761,Z5320,Z1761,Z1761⟩,⟨(R u111 Z2484 111),Z5793,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R Z280 u78 78),Z3613,Z6887,(R Z280 u78 78)⟩,⟨Z1121,Z4600,Z1121,Z1121⟩,⟨Z1942,(R Z5421 u106 106),Z1942,Z1942⟩,⟨(R u53 Z2722 53),Z5914,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u79 Z525 79),Z3801,Z7108,(R u79 Z525 79)⟩,⟨Z1314,Z5059,Z1314,Z1314⟩,⟨Z2147,(R (R Z5538 u56 56) u120 120),Z2147,Z2147⟩,⟨(R u121 Z2930 121),Z6206,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z671 14),Z4184,(R Z7334 u95 95),(R u14 Z671 14)⟩,⟨Z1478,Z5177,Z1478,Z1478⟩,⟨Z2346,(R (R Z5704 u56 56) u120 120),Z2346,Z2346⟩,⟨Z3076,Z6493,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3454,Z6768,(R u4 Z149 4)⟩,⟨(R u4 Z990 4),(R Z4473 u106 106),Z7678,(R u4 Z990 4)⟩,⟨Z1802,(R Z5353 u106 106),Z1802,Z1802⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z5813 u56 56) u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z345 4),Z3682,Z6978,(R u4 Z345 4)⟩,⟨Z1156,(R (R Z4636 u56 56) u120 120),Z1156,Z1156⟩,⟨Z1973,Z5461,Z1973,Z1973⟩,⟨(R u117 Z2742 117),Z6014,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3862,(R Z7137 u95 95),(R u4 Z563 4)⟩,⟨Z1346,Z5088,Z1346,Z1346⟩,⟨(R Z2212 u47 47),Z5564,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2946,Z6278,Z2946,Z2946⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4265,Z7419,(R u111 (R u79 Z749 79) 111)⟩,⟨(R u14 Z1519 14),Z5205,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u14 Z2363 14),Z5726,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6545,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3530,Z6791,(R u68 Z167 68)⟩,⟨(R u117 Z1053 117),Z4529,Z7750,(R u117 Z1053 117)⟩,⟨(R u4 Z1834 4),(R Z5374 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2634,Z5835,Z2634,Z2634⟩⟩,⟨⟨Z384,Z3719,Z7053,Z384⟩,⟨(R u96 Z1213 96),Z4676,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2026,(R (R Z5484 u56 56) u120 120),Z2026,Z2026⟩,⟨(R u53 Z2763 53),Z6086,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u14 Z606 14),Z3885,Z7191,(R u14 Z606 14)⟩,⟨(R Z1390 u95 95),Z5113,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2235,Z5654,Z2235,Z2235⟩,⟨(R u121 Z2981 121),Z6342,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4301,Z7470,(R u65 Z851 65)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5257,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u111 Z2429 111),Z5751,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨(R Z3207 u128 128),Z6602,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3331,Z6717,(R u65 Z27 65)⟩,⟨Z917,Z4358,Z7567,Z917⟩,⟨Z1718,(R (R Z5303 u56 56) u120 120),Z1718,Z1718⟩,⟨Z2465,(R Z5777 u106 106),Z2465,Z2465⟩⟩,⟨⟨(R u65 Z219 65),Z3581,Z6846,(R u65 Z219 65)⟩,⟨Z1103,(R (R (R Z4574 u56 56) u106 106) u120 120),Z1103,Z1103⟩,⟨(R u53 Z1888 53),(R (R Z5404 u56 56) u120 120),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2692 u56 56),(R (R Z5859 u56 56) u120 120),(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u14 Z459 14),Z3783,Z7078,(R u14 Z459 14)⟩,⟨(R u121 Z1280 121),(R (R Z4714 u56 56) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z5506,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2857 u120 120),Z6154,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u14 Z659 14),Z4158,Z7296,(R u14 Z659 14)⟩,⟨(R u96 Z1433 96),(R Z5156 u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2294 u106 106),Z5685,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u121 Z3040 121),Z6426,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3390,Z6741,(R u68 (R u65 Z65 65) 68)⟩,⟨Z968,Z4398,Z7641,Z968⟩,⟨Z1765,Z5324,Z1765,Z1765⟩,⟨Z2491,(R (R Z5798 u56 56) u120 120),Z2491,Z2491⟩⟩,⟨⟨(R Z306 u15 15),Z3637,Z6910,(R Z306 u15 15)⟩,⟨Z1125,Z4609,Z1125,Z1125⟩,⟨Z1949,(R (R Z5427 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u53 Z2726 53),Z5966,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u79 Z532 79),Z3823,Z7118,(R u79 Z532 79)⟩,⟨Z1325,Z5070,Z1325,Z1325⟩,⟨Z2156,(R Z5542 u106 106),Z2156,Z2156⟩,⟨(R u121 Z2934 121),Z6226,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z676 14),Z4228,(R Z7353 u95 95),(R u14 Z676 14)⟩,⟨(R Z1497 u95 95),Z5186,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2351,(R Z5709 u106 106),Z2351,Z2351⟩,⟨Z3092,Z6506,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3471,Z6774,(R u4 Z154 4)⟩,⟨(R u68 Z1006 68),Z4485,Z7695,(R u68 Z1006 68)⟩,⟨Z1813,Z5357,Z1813,Z1813⟩,⟨Z2582,(R (R Z5819 u56 56) u120 120),Z2582,Z2582⟩⟩,⟨⟨(R u4 Z352 4),Z3691,(R Z7005 u95 95),(R u4 Z352 4)⟩,⟨(R Z1176 u95 95),Z4648,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1977,(R Z5467 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2747 117),Z6034,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3873,(R Z7141 u95 95),(R u68 Z577 68)⟩,⟨Z1355,Z5095,Z1355,Z1355⟩,⟨Z2219,Z5570,Z2219,Z2219⟩,⟨(R u57 Z2950 57),Z6298,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z773 14),(R Z4276 u106 106),Z7445,(R u14 Z773 14)⟩,⟨(R u96 Z1530 96),Z5216,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u14 Z2367 14),Z5730,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6553,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3540,Z6802,(R u68 Z171 68)⟩,⟨(R u117 Z1062 117),(R (R Z4540 u56 56) u120 120),(R Z7772 u95 95),(R u117 Z1062 117)⟩,⟨(R u68 Z1848 68),(R Z5379 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2648,Z5841,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z398 1),Z3727,Z7058,(R u1 Z398 1)⟩,⟨(R Z1231 u120 120),Z4681,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2055 u56 56),Z5488,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u117 Z2787 117),Z6106,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z619,(R (R Z3959 u56 56) u120 120),Z7217,Z619⟩,⟨Z1394,Z5130,Z1394,Z1394⟩,⟨Z2245,Z5660,Z2245,Z2245⟩,⟨(R u57 Z3002 57),Z6361,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z871,Z4310,Z7477,Z871⟩,⟨(R u96 Z1646 96),Z5267,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u111 Z2433 111),(R Z5756 u106 106),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R u64 Z3216 64),Z6622,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3259 u95 95) u128 128),Z6653,(R u1 Z14 1)⟩,⟨Z888,(R Z4330 u106 106),Z7502,Z888⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5281 u56 56) u120 120),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u111 Z2439 111),(R Z5761 u106 106),(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3551,(R Z6820 u95 95),(R u1 Z176 1)⟩,⟨Z1070,(R Z4553 u106 106),(R Z7783 u95 95),Z1070⟩,⟨(R u68 Z1859 68),Z5389,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2662,(R (R Z5847 u56 56) u120 120),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z422 65),Z3737,Z7066,(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),Z4692,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2061,Z5494,Z2061,Z2061⟩,⟨(R u53 Z2818 53),Z6122,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z640 79),Z4132,(R Z7248 u95 95),(R u79 Z640 79)⟩,⟨(R Z1417 u32 32),Z5137,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2267,(R (R (R Z5668 u56 56) u106 106) u120 120),Z2267,Z2267⟩,⟨(R u57 Z3013 57),Z6378,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3352,Z6725,(R u65 Z32 65)⟩,⟨Z940,Z4374,Z7584,Z940⟩,⟨Z1734,Z5310,Z1734,Z1734⟩,⟨(R u64 Z2470 64),(R (R (R Z5784 u56 56) u106 106) u120 120),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z251,Z3591,Z6859,Z251⟩,⟨Z1113,(R Z4581 u106 106),Z1113,Z1113⟩,⟨(R u117 Z1909 117),Z5411,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2707,(R (R Z5865 u56 56) u120 120),Z2707,Z2707⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3791,Z7087,(R (R Z491 u78 78) u106 106)⟩,⟨Z1300,(R (R Z4720 u56 56) u120 120),Z1300,Z1300⟩,⟨(R u121 Z2123 121),Z5525,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),Z6178,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4166,Z7303,(R u14 Z664 14)⟩,⟨Z1450,(R (R Z5168 u56 56) u120 120),Z1450,Z1450⟩,⟨Z2320,Z5692,Z2320,Z2320⟩,⟨Z3062,Z6450,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3427,Z6749,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),Z4409,Z7648,(R u4 Z978 4)⟩,⟨Z1788,Z5332,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5804,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u79 Z327 79),Z3647,Z6936,(R u79 Z327 79)⟩,⟨Z1134,Z4624,Z1134,Z1134⟩,⟨Z1963,Z5445,Z1963,Z1963⟩,⟨(R u53 Z2735 53),Z5986,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3839,(R Z7128 u95 95),(R u4 Z548 4)⟩,⟨Z1335,Z5077,Z1335,Z1335⟩,⟨Z2161,(R Z5550 u106 106),Z2161,Z2161⟩,⟨(R u121 Z2939 121),Z6250,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4248,Z7384,(R u111 (R u79 Z735 79) 111)⟩,⟨(R u14 Z1506 14),Z5192,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2356,Z5717,Z2356,Z2356⟩,⟨(R Z3100 u128 128),Z6519,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3496,Z6782,(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R (R Z4498 u56 56) u120 120),Z7723,(R u68 Z1015 68)⟩,⟨Z1818,Z5364,Z1818,Z1818⟩,⟨Z2605,Z5825,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z367 68),Z3708,Z7040,(R u68 Z367 68)⟩,⟨Z1182,(R (R Z4659 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u111 Z2008 111),(R Z5472 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2752 117),Z6058,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z587 68),Z3878,Z7159,(R u68 Z587 68)⟩,⟨Z1369,Z5103,Z1369,Z1369⟩,⟨Z2224,(R (R Z5577 u56 56) u120 120),Z2224,Z2224⟩,⟨(R u57 Z2955 57),(R Z6314 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4286,(R Z7457 u95 95),(R u96 Z803 96)⟩,⟨(R u96 Z1541 96),Z5229,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2388,(R (R Z5739 u56 56) u120 120),Z2388,Z2388⟩,⟨(R u64 Z3174 64),(R Z6574 u95 95),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 Z3276 64),Z6666,(R u65 Z20 65)⟩,⟨Z905,Z4346,(R Z7522 u95 95),Z905⟩,⟨(R u65 Z1689 65),Z5289,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 (R u79 Z2443 79) 111),(R Z5766 u106 106),(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3569,Z6835,(R u65 Z202 65)⟩,⟨Z1088,(R Z4561 u106 106),Z7804,Z1088⟩,⟨(R u68 Z1864 68),Z5394,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2668,Z5852,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z430 65),Z3756,Z7071,(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z4698,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2077 u120 120),Z5498,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u53 Z2822 53),Z6130,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z650 u78 78),Z4141,Z7273,(R Z650 u78 78)⟩,⟨Z1424,(R (R Z5144 u56 56) u120 120),Z1424,Z1424⟩,⟨Z2285,Z5675,Z2285,Z2285⟩,⟨(R u121 Z3027 121),Z6402,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3359,Z6734,(R u4 (R u1 Z36 1) 4)⟩,⟨Z948,Z4386,(R Z7598 u95 95),Z948⟩,⟨Z1744,Z5315,Z1744,Z1744⟩,⟨(R u64 Z2474 64),(R Z5788 u106 106),(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R Z276 u78 78),Z3596,Z6874,(R Z276 u78 78)⟩,⟨Z1117,Z4590,Z1117,Z1117⟩,⟨(R u117 Z1917 117),Z5416,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2716,(R (R Z5870 u56 56) u120 120),Z2716,Z2716⟩⟩,⟨⟨(R Z515 u15 15),Z3797,Z7096,(R Z515 u15 15)⟩,⟨Z1311,Z4726,Z1311,Z1311⟩,⟨(R Z2131 u106 106),(R Z5532 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2927 57),Z6193,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z668 14),Z4178,Z7321,(R u14 Z668 14)⟩,⟨Z1471,Z5173,Z1471,Z1471⟩,⟨(R u111 Z2325 111),(R (R Z5698 u56 56) u120 120),(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u64 Z3070 64),Z6478,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3445,Z6765,(R u4 Z144 4)⟩,⟨(R u4 Z986 4),Z4417,(R Z7658 u95 95),(R u4 Z986 4)⟩,⟨Z1796,Z5338,Z1796,Z1796⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5809,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3674,(R Z6962 u95 95),(R u4 Z339 4)⟩,⟨Z1151,(R (R Z4633 u56 56) u120 120),Z1151,Z1151⟩,⟨Z1970,Z5453,Z1970,Z1970⟩,⟨(R u117 Z2739 117),Z6002,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3859,Z7132,(R u4 Z557 4)⟩,⟨Z1339,Z5085,Z1339,Z1339⟩,⟨Z2198,Z5558,Z2198,Z2198⟩,⟨(R u121 Z2943 121),Z6266,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4254,Z7405,(R u79 Z742 79)⟩,⟨(R u14 Z1510 14),(R Z5198 u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2360,(R (R Z5721 u56 56) u120 120),Z2360,Z2360⟩,⟨(R Z3104 u128 128),Z6538,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3503,Z6787,(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),Z4506,(R Z7736 u95 95),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),(R (R Z5369 u56 56) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2611,(R (R Z5832 u56 56) u120 120),Z2611,Z2611⟩⟩,⟨⟨(R u68 Z377 68),Z3715,Z7047,(R u68 Z377 68)⟩,⟨(R (R Z1207 u32 32) u56 56),Z4670,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u111 Z2014 111),Z5478,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u53 Z2760 53),Z6074,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z595,Z3882,Z7173,Z595⟩,⟨Z1387,Z5107,Z1387,Z1387⟩,⟨Z2230,Z5585,Z2230,Z2230⟩,⟨(R u121 Z2976 121),Z6330,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4297 u56 56) u120 120),Z7466,(R u65 Z843 65)⟩,⟨Z1566,Z5234,Z1566,Z1566⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R Z5747 u56 56) u120 120),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3204,(R Z6586 u95 95),Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3321,Z6682,(R u65 Z24 65)⟩,⟨Z914,(R (R Z4354 u56 56) u120 120),Z7553,Z914⟩,⟨(R u65 Z1700 65),Z5297,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z5772 u106 106),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3575,Z6842,(R u65 Z212 65)⟩,⟨Z1100,(R Z4566 u106 106),Z7844,Z1100⟩,⟨(R u53 Z1879 53),(R (R Z5399 u56 56) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2689 u56 56),Z5856,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u14 Z452 14),Z3778,Z7075,(R u14 Z452 14)⟩,⟨(R u121 Z1276 121),(R (R Z4710 u56 56) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2081 u120 120),(R (R Z5503 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u117 Z2846 117),Z6149,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4152 u106 106),Z7285,(R u14 Z656 14)⟩,⟨Z1430,(R (R (R Z5153 u56 56) u106 106) u120 120),Z1430,Z1430⟩,⟨(R Z2291 u106 106),Z5680,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3037 121),(R Z6414 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3385,Z6738,(R u68 (R u65 Z62 65) 68)⟩,⟨Z964,Z4394,Z7613,Z964⟩,⟨(R Z1762 u106 106),Z5321,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u111 Z2485 111),Z5795,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨Z281,Z3620,Z6888,Z281⟩,⟨Z1122,(R (R Z4605 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1945,Z5422,Z1945,Z1945⟩,⟨(R u53 Z2723 53),Z5954,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u79 Z526 79),Z3806,(R Z7109 u95 95),(R u79 Z526 79)⟩,⟨Z1317,Z5061,Z1317,Z1317⟩,⟨Z2149,Z5539,Z2149,Z2149⟩,⟨(R u121 Z2931 121),Z6210,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 Z672 14),Z4186,Z7339,(R u14 Z672 14)⟩,⟨Z1479,(R (R Z5179 u56 56) u120 120),Z1479,Z1479⟩,⟨Z2348,Z5706,Z2348,Z2348⟩,⟨Z3086,Z6494,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3456,Z6769,(R u4 Z151 4)⟩,⟨(R u68 Z999 68),(R Z4474 u106 106),(R Z7688 u95 95),(R u68 Z999 68)⟩,⟨Z1803,Z5354,Z1803,Z1803⟩,⟨Z2560,Z5814,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z346 4),Z3683,Z6980,(R u4 Z346 4)⟩,⟨Z1158,Z4637,Z1158,Z1158⟩,⟨Z1974,Z5463,Z1974,Z1974⟩,⟨(R u117 Z2743 117),Z6016,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3863,(R Z7138 u95 95),(R u4 Z564 4)⟩,⟨Z1347,Z5090,Z1347,Z1347⟩,⟨Z2213,Z5565,Z2213,Z2213⟩,⟨(R u57 Z2947 57),Z6280,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4266,Z7430,(R (R u79 Z752 79) u95 95)⟩,⟨(R u14 Z1520 14),Z5207,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R u14 Z2364 14),Z5727,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6546,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3531,Z6794,(R u68 Z168 68)⟩,⟨(R u117 Z1056 117),(R (R Z4537 u56 56) u120 120),Z7755,(R u117 Z1056 117)⟩,⟨(R u4 Z1836 4),(R Z5375 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2635,Z5836,Z2635,Z2635⟩⟩,⟨⟨Z387,Z3721,Z7054,Z387⟩,⟨(R u96 Z1216 96),(R (R Z4677 u56 56) u120 120),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2032,Z5485,Z2032,Z2032⟩,⟨(R u117 Z2784 117),Z6088,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z607 14),Z3886,Z7197,(R u14 Z607 14)⟩,⟨Z1391,Z5114,Z1391,Z1391⟩,⟨Z2239,Z5655,Z2239,Z2239⟩,⟨Z2999,Z6350,Z2999,Z2999⟩⟩,⟨⟨Z859,Z4302,Z7472,Z859⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5264 u56 56) u120 120),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u111 Z2430 111),(R Z5753 u106 106),(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨(R Z3208 u128 128),Z6606,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3333,Z6718,(R u65 Z28 65)⟩,⟨Z922,Z4362,Z7568,Z922⟩,⟨Z1720,Z5305,Z1720,Z1720⟩,⟨(R u64 Z2466 64),(R Z5778 u106 106),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z225,Z3583,(R Z6850 u95 95),Z225⟩,⟨Z1104,(R (R (R Z4575 u56 56) u106 106) u120 120),Z1104,Z1104⟩,⟨(R u117 Z1900 117),Z5405,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2694,Z5861,Z2694,Z2694⟩⟩,⟨⟨Z464,Z3784,Z7080,Z464⟩,⟨Z1282,(R (R Z4716 u56 56) u120 120),Z1282,Z1282⟩,⟨(R u57 Z2089 57),Z5507,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2914 57),Z6156,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z660 14),Z4161,Z7297,(R u14 Z660 14)⟩,⟨(R u96 Z1438 96),Z5158,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2295,Z5686,Z2295,Z2295⟩,⟨(R u121 Z3041 121),Z6430,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3420,Z6742,(R u4 (R u1 Z89 1) 4)⟩,⟨Z969,Z4402,Z7644,Z969⟩,⟨Z1770,Z5325,Z1770,Z1770⟩,⟨Z2493,Z5800,Z2493,Z2493⟩⟩,⟨⟨(R u79 Z315 79),Z3639,Z6919,(R u79 Z315 79)⟩,⟨Z1126,Z4610,Z1126,Z1126⟩,⟨Z1950,Z5428,Z1950,Z1950⟩,⟨(R u53 Z2728 53),Z5970,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z535,Z3830,(R Z7119 u95 95),Z535⟩,⟨Z1326,Z5071,Z1326,Z1326⟩,⟨Z2157,(R Z5544 u106 106),Z2157,Z2157⟩,⟨(R u121 Z2935 121),Z6234,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u14 Z677 14),(R (R Z4237 u56 56) u120 120),Z7358,(R u14 Z677 14)⟩,⟨Z1498,(R (R Z5187 u56 56) u120 120),Z1498,Z1498⟩,⟨(R u14 Z2352 14),(R Z5711 u106 106),(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨Z3093,Z6510,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3472,Z6775,(R u4 Z155 4)⟩,⟨(R u68 Z1008 68),Z4489,(R Z7700 u95 95),(R u68 Z1008 68)⟩,⟨Z1814,Z5358,Z1814,Z1814⟩,⟨Z2585,Z5821,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z353 4),Z3692,Z7018,(R u4 Z353 4)⟩,⟨(R Z1177 u95 95),Z4650,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1984,(R Z5468 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2748 117),Z6042,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3874,Z7147,(R u68 Z580 68)⟩,⟨Z1358,(R (R Z5098 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u111 Z2220 111),Z5571,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z2951 57),Z6302,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4277,Z7447,(R (R Z783 u15 15) u32 32)⟩,⟨Z1533,(R (R Z5218 u56 56) u120 120),Z1533,Z1533⟩,⟨(R u14 Z2368 14),Z5731,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6554,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3545,Z6808,(R u68 Z172 68)⟩,⟨(R u117 Z1064 117),Z4541,(R Z7777 u95 95),(R u117 Z1064 117)⟩,⟨(R u68 Z1851 68),(R Z5380 u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2649,Z5842,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z402 1),Z3729,(R Z7059 u95 95),(R u1 Z402 1)⟩,⟨Z1235,Z4682,Z1235,Z1235⟩,⟨(R Z2056 u56 56),Z5489,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u117 Z2788 117),Z6110,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z625 u15 15),Z4122,Z7223,(R Z625 u15 15)⟩,⟨Z1397,Z5131,Z1397,Z1397⟩,⟨Z2248,Z5662,Z2248,Z2248⟩,⟨(R u57 Z3003 57),Z6362,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z879,Z4313,Z7479,Z879⟩,⟨(R u96 Z1649 96),(R Z5270 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u111 (R u79 Z2434 79) 111),(R (R (R Z5757 u56 56) u106 106) u120 120),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R u64 Z3218 64),Z6630,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39689 ok39689)
