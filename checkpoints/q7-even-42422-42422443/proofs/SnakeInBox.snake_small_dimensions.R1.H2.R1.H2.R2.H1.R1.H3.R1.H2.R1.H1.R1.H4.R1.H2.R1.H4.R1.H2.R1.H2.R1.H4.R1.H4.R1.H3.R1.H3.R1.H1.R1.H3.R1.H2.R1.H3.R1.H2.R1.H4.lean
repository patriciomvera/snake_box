import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s16683 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95665968316462) (lf 90117) (lf 90117)) (node (lf 7583703085) (lf 140752723623998) (lf 7583703085) (lf 7583703085)) (lf 1941731) (lf 8926461980)) (node (node (lf 42334217805837) (lf 1035940071327039564) (lf 42334217805837) (lf 42334217805837)) (node (lf 368669) (lf 1153025969352065062) (lf 368669) (lf 368669)) (lf 2007219) (lf 8926462042)) (node (node (lf 10268893333) (lf 131949851967574) (lf 10268893333) (lf 10268893333)) (lf 6107537483) (lf 3326217) (lf 102263037575196)) (node (node (lf 15503515811) (lf 1022435872601735188) (lf 15503515811) (lf 15503515811)) (lf 1712289) (lf 3473755) (lf 810742499382820908))) (node (node (node (lf 7158066364012550996100) (lf 1035926878798266420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482805) (lf 140752723837016) (lf 1482805) (lf 1482805)) (lf 7315693613) (lf 1035922481221517356)) (node (node (lf 2214731791) (lf 1135019264605880396) (lf 2214731791) (lf 2214731791)) (node (lf 516145) (lf 1153040265822011472) (lf 516145) (lf 516145)) (lf 7852433461) (lf 138547391611004)) (node (node (lf 1946378261) (lf 9298240002412830916708) (lf 1946378261) (lf 1946378261)) (lf 8117504253868195217548) (lf 3244321) (lf 8053702684)) (node (node (lf 11879653541) (lf 1022408385213284378) (lf 11879653541) (lf 11879653541)) (lf 1859747) (lf 3375473) (lf 1135001672419491884))) (node (node (node (lf 1630343) (lf 1080966172667134010) (lf 1630343) (lf 1630343)) (node (lf 12416508055) (lf 1153002877996924942) (lf 12416508055) (lf 12416508055)) (lf 7584210991) (lf 98964972716084)) (node (node (lf 1204243) (lf 8456699982) (lf 1204243) (lf 1204243)) (lf 918844288368394372) (lf 1040507) (lf 837765192095219740)) (node (node (lf 12819062935) (lf 1022405085738827788) (lf 12819062935) (lf 12819062935)) (lf 16174948497) (lf 3350935) (lf 138546787303452)) (node (node (lf 26941055131685) (lf 1022435873407041568) (lf 26941055131685) (lf 26941055131685)) (lf 9076870068535266394310) (lf 3506553) (lf 8855464070661142249516))) (node (node (node (lf 1384593) (lf 1080966172667232314) (lf 1384593) (lf 1384593)) (node (lf 32439015923739) (lf 1153022669609173012) (lf 32439015923739) (lf 32439015923739)) (lf 141303419117745) (lf 112159112495180)) (node (node (lf 1237015) (lf 1135033558256894036) (lf 1237015) (lf 1237015)) (lf 5973286981) (lf 14093884496544902529086) (lf 98961818288156)) (node (node (lf 11208532131) (lf 1022408384407977998) (lf 11208532131) (lf 11208532131)) (lf 12691900403601361141784) (lf 3342673) (lf 126452293746716)) (node (node (lf 91277957943850287122169894) (lf 1044959919260631078) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 132506789388457) (lf 95666437472284) (lf 1135002771931119662)))) (node (node (node (node (lf 155659) (lf 1026919677798547508) (lf 155659) (lf 155659)) (node (lf 1080961229026328744) (lf 1022431477910601798) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1958059) (lf 8455946245)) (node (node (lf 81000834017453136398098436) (lf 112158642438220) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 8389042221) (lf 990896383437815856) (lf 8389042221) (lf 8389042221)) (lf 1859763) (lf 1080989263955099748)) (node (node (lf 12416458905) (lf 1135032458745249882) (lf 12416458905) (lf 12416458905)) (lf 1679437) (lf 3244303) (lf 112156226453532)) (node (node (lf 2751782949) (lf 1022401787874983958) (lf 2751782949) (lf 2751782949)) (lf 17248788689) (lf 3375461) (lf 8855274919476792344620))) (node (node (node (lf 565253) (lf 1135006070600597556) (lf 565253) (lf 565253)) (node (lf 29140480991253) (lf 1152999579327774732) (lf 29140480991253) (lf 29140480991253)) (lf 16980517101) (lf 810743599364210734)) (node (node (lf 3288473613) (lf 6040502350) (lf 3288473613) (lf 3288473613)) (lf 401441) (lf 8523817079) (lf 810742494416699420)) (node (node (lf 2214830093) (lf 9298240003512342544486) (lf 2214830093) (lf 2214830093)) (lf 8707854109071898083468) (lf 3227941) (lf 6040485916)) (node (node (lf 15637815465) (lf 1022425977399590938) (lf 15637815465) (lf 15637815465)) (lf 107598678058756990325784612) (lf 3482023) (lf 1080958476085788716))) (node (node (node (lf 598033) (lf 102260353433658) (lf 598033) (lf 598033)) (node (lf 1107989974287270038) (lf 1153011674090078222) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 7449731119) (lf 98964972961844)) (node (node (lf 10134659219) (lf 131948912230484) (lf 10134659219) (lf 10134659219)) (lf 1026932878649892996) (lf 2056379) (lf 95663283355676)) (node (node (lf 1564827) (lf 1022418279878557708) (lf 1564827) (lf 1564827)) (lf 48933972369477) (lf 3260741) (lf 131948912263196)) (node (node (lf 97318390243469) (lf 1022408385884373028) (lf 97318390243469) (lf 97318390243469)) (lf 62129454243941) (lf 3391869) (lf 1035922480751755308))) (node (node (node (lf 1646761) (lf 1026922977675739194) (lf 1646761) (lf 1646761)) (node (lf 9224227823600260169882) (lf 990910675210141716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9445818464107209818288) (lf 125353251864660)) (node (node (lf 1237139) (lf 131949851967572) (lf 1237139) (lf 1237139)) (lf 7047159881) (lf 17249050865) (lf 98964099989532)) (node (node (lf 88253503491431971867082756) (lf 1022431474152505358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1558312547386998810) (lf 3490133) (lf 138546787581980)) (node (node (lf 97318524477583) (lf 124809335144496) (lf 97318524477583) (lf 97318524477583)) (lf 1049465172316979368) (lf 102263507337244) (lf 95663552118830)))) (node (node (node (node (lf 1138821) (lf 98964100300852) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 140752723689542) (lf 1466419) (lf 1466419)) (lf 9224444023323630321834) (lf 783720902088310828)) (node (node (lf 918828891447050372) (lf 1135019264605634636) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8523341883) (lf 1153040263674527792) (lf 8523341883) (lf 8523341883)) (lf 8121131109) (lf 1080990363466727526)) (node (node (lf 50031738707979) (lf 131949449314394) (lf 50031738707979) (lf 50031738707979)) (lf 12249124497688531386380) (lf 3162391) (lf 112158239719452)) (node (node (lf 7046766629) (lf 1022425977131155478) (lf 7046766629) (lf 7046766629)) (lf 17248755873) (lf 3506533) (lf 918828887218683948))) (node (node (node (lf 1613957) (lf 918836586618650682) (lf 1613957) (lf 1613957)) (node (lf 3557072917) (lf 6493974566855176880140) (lf 3557072917) (lf 3557072917)) (lf 15906676941) (lf 95666437799982)) (node (node (lf 5436219409) (lf 138546787303502) (lf 5436219409) (lf 5436219409)) (lf 13356277955) (lf 8523800663) (lf 94563771711516)) (node (node (lf 12819112091) (lf 1135033558391292006) (lf 12819112091) (lf 12819112091)) (lf 62127843434573) (lf 3260711) (lf 8053751836)) (node (node (lf 3959791659) (lf 1044959918455324698) (lf 3959791659) (lf 3959791659)) (lf 9003074085041039229092) (lf 3424627) (lf 94564040491052))) (node (node (node (lf 1253511) (lf 102263037788218) (lf 1253511) (lf 1253511)) (node (lf 1515577) (lf 1153025967741452302) (lf 1515577) (lf 1515577)) (lf 1974385) (lf 102263507550266)) (node (node (lf 1220629) (lf 8456454228) (lf 1220629) (lf 1220629)) (lf 98531217785703672605851654) (lf 141304224719069) (lf 1080959575597105180)) (node (node (lf 1564815) (lf 124809334849548) (lf 1564815) (lf 1564815)) (lf 12544308434414017740820) (lf 3375437) (lf 1035953265466703900)) (node (node (lf 1062946280693907596) (lf 1022431475628900388) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 62129454243913) (lf 3359103) (lf 1135001672554086444))) (node (node (node (lf 1812062219) (lf 9298239979323086733370) (lf 1812062219) (lf 1812062219)) (node (lf 1024059) (lf 1153018272367902752) (lf 1024059) (lf 1024059)) (lf 958547) (lf 138547525812308)) (node (node (lf 3825410071) (lf 8053801046) (lf 3825410071) (lf 3825410071)) (lf 14027399365) (lf 3416479) (lf 102259816349724)) (node (node (lf 8412490009117514285188) (lf 140752723230734) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1810649) (lf 3490135) (lf 783720899202629676)) (node (node (lf 8781505959783715651726) (lf 1022431476971077688) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 893003) (lf 9060384796) (lf 1135002771931217966)))) (node (node (node (node (lf 1204363) (lf 1026919679140855860) (lf 1204363) (lf 1204363)) (node (lf 12550840499) (lf 140752723771472) (lf 12550840499) (lf 12550840499)) (lf 7584194637) (lf 94566926155820)) (node (node (lf 9961593089371192508422) (lf 8855473095452583051340) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1564859) (lf 140752253812792) (lf 1564859) (lf 1564859)) (lf 8389566549) (lf 1135033558256893959)) (node (node (lf 18143888236565) (lf 8456699994) (lf 18143888236565) (lf 18143888236565)) (lf 114912724033677) (lf 3293463) (lf 6040436764)) (node (node (lf 11342766245) (lf 1044959918186889238) (lf 11342766245) (lf 11342766245)) (lf 843875) (lf 3359083) (lf 94563637772332))) (node (node (node (lf 581639) (lf 102260353384506) (lf 581639) (lf 581639)) (node (lf 9002839869819446395028) (lf 1153018271025725452) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15906480301) (lf 837768495663366196)) (node (node (lf 11879456909) (lf 126452293746766) (lf 11879456909) (lf 11879456909)) (lf 1613893) (lf 13872496543863466164312) (lf 94566053412892)) (node (node (lf 1319063) (lf 1022395190134030348) (lf 1319063) (lf 1319063)) (lf 14027432137) (lf 3457327) (lf 125351037157404)) (node (node (lf 12550791339) (lf 1022413883174158368) (lf 12550791339) (lf 12550791339)) (lf 57731273252903) (lf 3408249) (lf 94566456410156))) (node (node (node (lf 1253509) (lf 1135009369000951866) (lf 1253509) (lf 1253509)) (node (lf 12416622761) (lf 6493974571253223391252) (lf 12416622761) (lf 12416622761)) (lf 13577312605488510992432) (lf 102263507845178)) (node (node (lf 83572884127876) (lf 1135032458745249876) (lf 83572884127876) (lf 83572884127876)) (lf 5436416071) (lf 1153060609606975708) (lf 837768490630152220)) (node (node (lf 1319065) (lf 1022399588314824718) (lf 1319065) (lf 1319065)) (lf 1777753) (lf 3359055) (lf 125352782102556)) (node (node (lf 34637904994343) (lf 140752723410980) (lf 34637904994343) (lf 34637904994343)) (lf 66527500738601) (lf 3473791) (lf 837765196658720814))) (node (node (node (lf 13624254603) (lf 1135009369135480890) (lf 13624254603) (lf 13624254603)) (node (lf 8389091373) (lf 1153049058693939232) (lf 8389091373) (lf 8389091373)) (lf 111830139851395718072385586) (lf 8926462038)) (node (node (lf 5972893717) (lf 1135032458745249878) (lf 5972893717) (lf 5972893717)) (lf 15638077641) (lf 3211529) (lf 1026922976333217820)) (node (node (lf 10846892702916925472774) (lf 1022408384810631188) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1777873) (lf 3342681) (lf 810742496161595436)) (node (node (lf 3288719405) (lf 140749837197368) (lf 3288719405) (lf 3288719405)) (lf 811051) (lf 125353251864604) (lf 1080959576134516782))))) (node (node (node (node (node (lf 155653) (lf 1135002772065714222) (lf 155653) (lf 155653)) (node (lf 132503030849709) (lf 124809335308356) (lf 132503030849709) (lf 132503030849709)) (lf 1941707) (lf 9060679708)) (node (node (lf 80999653353768227677749252) (lf 1080976068271833164) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1024045) (lf 990893084902883376) (lf 1024045) (lf 1024045)) (lf 2023651) (lf 1035953267547095140)) (node (node (lf 10805780629) (lf 138546921832534) (lf 10805780629) (lf 10805780629)) (lf 6107553867) (lf 3195149) (lf 112155421147164)) (node (node (lf 15503581351) (lf 124809334915092) (lf 15503581351) (lf 15503581351)) (lf 2105505) (lf 3490139) (lf 837764094328520748))) (node (node (node (lf 106501) (lf 1080962874669400116) (lf 106501) (lf 106501)) (node (lf 31339638579237) (lf 127558584336488) (lf 31339638579237) (lf 31339638579237)) (lf 8389501005) (lf 1080958477495304236)) (node (node (lf 3288473615) (lf 1135019264740130892) (lf 3288473615) (lf 3288473615)) (lf 516129) (lf 16980549861) (lf 138546921832455)) (node (node (lf 1946378253) (lf 1080989263351119972) (lf 1946378253) (lf 1946378253)) (lf 8707800064226900869260) (lf 3277089) (lf 138546787237916)) (node (node (lf 12416524453) (lf 1022413882771505178) (lf 12416524453) (lf 12416524453)) (lf 57731139018789) (lf 3408241) (lf 94566456344620))) (node (node (node (lf 139271) (lf 102262635085882) (lf 139271) (lf 139271)) (node (lf 12819161239) (lf 1153003977508569102) (lf 12819161239) (lf 12819161239)) (lf 8523735143) (lf 1026919680013271092)) (node (node (lf 1543675923) (lf 138546921832526) (lf 1543675923) (lf 1543675923)) (lf 8412634141899923931268) (lf 1007707) (lf 918829986595848220)) (node (node (lf 1269911) (lf 1022407284762116108) (lf 1269911) (lf 1269911)) (lf 5839167571) (lf 3375425) (lf 8456421404)) (node (node (lf 26941055082509) (lf 124809335013408) (lf 26941055082509) (lf 26941055082509)) (lf 9076870068535266394278) (lf 3187075) (lf 1026915281094344748))) (node (node (node (lf 1646737) (lf 102262635184186) (lf 1646737) (lf 1646737)) (node (lf 1126004372998078634) (lf 1153025968144105492) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 9445818464107210014928) (lf 9060401230)) (node (node (lf 1252013892092182534) (lf 126452293746772) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 7047028805) (lf 1720444884832141374) (lf 98962086723612)) (node (node (lf 1351717) (lf 1022413881966198798) (lf 1351717) (lf 1351717)) (lf 14564262040) (lf 3375445) (lf 131949449314332)) (node (node (lf 91277957943850287122169870) (lf 140752723427366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1080992019110461640) (lf 95666571690012) (lf 95665565368366)))) (node (node (node (node (lf 548875) (lf 98964100251700) (lf 548875) (lf 548875)) (node (lf 1080961229026328720) (lf 1022435875957178438) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1859787) (lf 8926511132)) (node (node (lf 112711552835723) (lf 1035940071327055948) (lf 112711552835723) (lf 112711552835723)) (node (lf 8388976669) (lf 1153025970023153712) (lf 8388976669) (lf 8388976669)) (lf 9224480056518695862450) (lf 125353252028516)) (node (node (lf 14564139161) (lf 126451891093594) (lf 14564139161) (lf 14564139161)) (lf 44535388872717) (lf 3260687) (lf 1026932871938015260)) (node (node (lf 7046766631) (lf 1022405086409916438) (lf 7046766631) (lf 7046766631)) (lf 14832771233) (lf 3391845) (lf 837764096744439852))) (node (node (node (lf 1155205) (lf 918836583800078394) (lf 1155205) (lf 1155205)) (node (lf 3825639461) (lf 6493920523659648335884) (lf 3825639461) (lf 3825639461)) (lf 16175177933) (lf 837765197128482862)) (node (node (lf 5435957261) (lf 125351037157454) (lf 5435957261) (lf 5435957261)) (lf 3825606689) (lf 8121147495) (lf 837764092583575580)) (node (node (lf 1946329101) (lf 1080990362862747750) (lf 1946329101) (lf 1946329101)) (lf 44535523106831) (lf 3309861) (lf 125351037141020)) (node (node (lf 15637881001) (lf 1022431474957811738) (lf 15637881001) (lf 15637881001)) (lf 107598678076771388835266596) (lf 3506545) (lf 94566053740588))) (node (node (node (lf 335897) (lf 102260621869114) (lf 335897) (lf 335897)) (node (lf 1107986675349635222) (lf 1153012773601722382) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 16175194343) (lf 1135006071070359604)) (node (node (lf 10403094675) (lf 138546787303508) (lf 10403094675) (lf 10403094675)) (lf 1630279) (lf 2072701) (lf 95663551791132)) (node (node (lf 12819030159) (lf 1022425976460066828) (lf 12819030159) (lf 12819030159)) (lf 48933972254741) (lf 3162439) (lf 8053800988)) (node (node (lf 792728653582860428) (lf 1022413883442593828) (lf 792728653582860428) (lf 792728653582860428)) (lf 66527500755045) (lf 3416479) (lf 1080958477025542188))) (node (node (node (lf 7379454317793767374980) (lf 1026922978078392378) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 483381) (lf 1044956069761974292) (lf 483381) (lf 483381)) (lf 9445818464106941382832) (lf 131950321729620)) (node (node (lf 1253401) (lf 138546787582036) (lf 1253401) (lf 1253401)) (lf 13490512069) (lf 17249042672) (lf 1135006070465789980)) (node (node (lf 88255274378863047984037892) (lf 1022435872199081998) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12765696388194831515674) (lf 3359063) (lf 8456699932)) (node (node (lf 105015240155279) (lf 1044959919931719728) (lf 105015240155279) (lf 105015240155279)) (lf 1080992019110232232) (lf 102263641554972) (lf 1135002771931185198)))) (node (node (node (node (lf 1204357) (lf 1135006070466101300) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 1022435876628267088) (lf 3959857203) (lf 3959857203)) (lf 1941613) (lf 810742499852582956)) (node (node (lf 918828891648401540) (lf 8486529206778466173004) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8523341871) (lf 140752253747248) (lf 8523341871) (lf 8523341871)) (lf 8121131093) (lf 126452763656294)) (node (node (lf 12550627475) (lf 1135039055815114842) (lf 12550627475) (lf 12550627475)) (lf 12249124496039062568972) (lf 3211543) (lf 112158642372636)) (node (node (lf 3825606697) (lf 1022431474689376278) (lf 3825606697) (lf 3825606697)) (lf 17248690337) (lf 3359079) (lf 918828887755554860))) (node (node (node (lf 122887) (lf 9298077849736501100602) (lf 122887) (lf 122887)) (node (lf 101716973625493) (lf 990879888347234316) (lf 101716973625493) (lf 101716973625493)) (lf 15906676909) (lf 1080959577006932014)) (node (node (lf 9731956877) (lf 8456454222) (lf 9731956877) (lf 9731956877)) (lf 14161584323) (lf 7986798679) (lf 94564040146972)) (node (node (lf 1319067) (lf 131949852033136) (lf 1319067) (lf 1319067)) (lf 62127843418129) (lf 3309863) (lf 138546787287068)) (node (node (lf 3959808043) (lf 140752723329050) (lf 3959808043) (lf 3959808043)) (lf 8707908163813707907236) (lf 3473779) (lf 1080958476085805100))) (node (node (node (lf 1384583) (lf 102260621885498) (lf 1384583) (lf 1384583)) (node (lf 8120639541) (lf 1153030365788028942) (lf 8120639541) (lf 8120639541)) (lf 62129856913489) (lf 102263507566650)) (node (node (lf 46732801187861) (lf 1035953265466703956) (lf 46732801187861) (lf 46732801187861)) (lf 98531217821732469624815622) (lf 139104664527069) (lf 95665565057052)) (node (node (lf 855771900466610318) (lf 1044959917515800588) (lf 855771900466610318) (lf 855771900466610318)) (lf 48934106488855) (lf 3440973) (lf 1080989262411497500)) (node (node (lf 1062944631225090188) (lf 1022435873675477028) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 66528037642341) (lf 3383707) (lf 837765193437495342))) (node (node (node (lf 9597722763) (lf 1080966173606936634) (lf 9597722763) (lf 9597722763)) (node (lf 3959857181) (lf 1153022670414479392) (lf 3959857181) (lf 3959857181)) (lf 974931) (lf 125353251864662)) (node (node (lf 5972893719) (lf 138546787336278) (lf 5972893719) (lf 5972893719)) (lf 14564270277) (lf 3514795) (lf 102260219002908)) (node (node (lf 8412526037914533249156) (lf 1022401787740766228) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1810641) (lf 3178841) (lf 8855220876281263800364)) (node (node (lf 8781505959783715618958) (lf 1022435875017654328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 892971) (lf 9060401180) (lf 1026916381008625710)))) (node (node (node (node (lf 1597579) (lf 9298185932829023305780) (lf 1597579) (lf 1597579)) (node (lf 1532083) (lf 124809335472216) (lf 1532083) (lf 1532083)) (lf 7584194605) (lf 94563637493767)) (node (node (lf 783705509597364358) (lf 1035940072535146572) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12819325103) (lf 1153030369009254462) (lf 12819325103) (lf 12819325103)) (lf 8389566517) (lf 1135039056419192944)) (node (node (lf 18143888236557) (lf 138546921832538) (lf 18143888236557) (lf 18143888236557)) (lf 121510062301325) (lf 3326231) (lf 125351037091868)) (node (node (lf 11879653543) (lf 140752723296278) (lf 11879653543) (lf 11879653543)) (lf 1876195) (lf 3391851) (lf 94563771990060))) (node (node (node (lf 1171591) (lf 102260621819962) (lf 1171591) (lf 1171591)) (node (lf 1098977826827436180) (lf 1153029266142167052) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7584211047) (lf 918833288956182580)) (node (node (lf 14026940557) (lf 131949449314382) (lf 14026940557) (lf 14026940557)) (lf 55531042086981) (lf 13872496543863466164280) (lf 1135001672419213340)) (node (node (lf 12819112079) (lf 1022398488668962828) (lf 12819112079) (lf 12819112079)) (lf 16174948557) (lf 3178809) (lf 126450683002908)) (node (node (lf 12550758563) (lf 1022418281220735008) (lf 12550758563) (lf 12550758563)) (lf 108203214782563847118798918) (lf 3424633) (lf 1080958476085837868))) (node (node (node (lf 1384581) (lf 102263037804602) (lf 1384581) (lf 1384581)) (node (lf 12416622745) (lf 990879888884105236) (lf 12416622745) (lf 12416622745)) (lf 13577312605488510795824) (lf 1135009369605242938)) (node (node (lf 810731505810817156) (lf 125352782102612) (lf 810731505810817156) (lf 810731505810817156)) (lf 5973286983) (lf 1153060609606910172) (lf 918833285130780700)) (node (node (lf 1319057) (lf 1022401787338113038) (lf 1319057) (lf 1319057)) (lf 66526426882133) (lf 3178833) (lf 1080990361923141660)) (node (node (lf 26941189316623) (lf 1022418281623388198) (lf 26941189316623) (lf 26941189316623)) (lf 132506789404901) (lf 3506559) (lf 918829987132964910))) (node (node (node (lf 10403045515) (lf 1135019264605536332) (lf 10403045515) (lf 10403045515)) (node (lf 434221) (lf 1153018272636338212) (lf 434221) (lf 434221)) (lf 2023669) (lf 138547391594582)) (node (node (lf 3825475609) (lf 126451891093590) (lf 3825475609) (lf 3825475609)) (lf 15638143177) (lf 3227913) (lf 1080966172666970140)) (node (node (lf 88859811084653856798556166) (lf 1022418280415428628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 2105561) (lf 3359067) (lf 810742496966901804)) (node (node (lf 62125695688749) (lf 140752723574840) (lf 62125695688749) (lf 62125695688749)) (lf 614443) (lf 126452897726492) (lf 9298239972726016966702))))) (node (node (node (node (node (lf 548869) (lf 8412553066105004310580) (lf 548869) (lf 548869)) (node (lf 132503030833297) (lf 140752723673156) (lf 132503030833297) (lf 132503030833297)) (lf 1941675) (lf 138547391594524)) (node (node (lf 81000833945388945089052676) (lf 112158239785036) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1024029) (lf 1153022671488221232) (lf 1024029) (lf 1024029)) (lf 2023603) (lf 1035953267681312868)) (node (node (lf 12416393365) (lf 1035953265466703962) (lf 12416393365) (lf 12416393365)) (lf 13758980291) (lf 3244301) (lf 112155823800348)) (node (node (lf 8486285992611741450374) (lf 1044959918052671508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14832836817) (lf 3318163) (lf 837764094731173932))) (node (node (node (lf 172037) (lf 1080962875072053300) (lf 172037) (lf 172037)) (node (lf 31339638579221) (lf 17181728988) (lf 31339638579221) (lf 31339638579221)) (lf 7315497005) (lf 94566926450732)) (node (node (lf 5435957263) (lf 8053751886) (lf 5435957263) (lf 5435957263)) (lf 466993) (lf 16980549813) (lf 138547525828732)) (node (node (lf 18143888187405) (lf 125352782266468) (lf 18143888187405) (lf 18143888187405)) (lf 8707854109071898132620) (lf 3178789) (lf 8456355868)) (node (node (lf 15637749925) (lf 1022418280818081818) (lf 15637749925) (lf 15637749925)) (lf 107598678076773038304280644) (lf 3441009) (lf 94563772039212))) (node (node (node (lf 204817) (lf 1135009369000886330) (lf 204817) (lf 204817)) (node (lf 855785096216887446) (lf 1153006176531857422) (lf 855785096216887446) (lf 855785096216887446)) (lf 8523735119) (lf 1035926879268028468)) (node (node (lf 1812111379) (lf 6040502356) (lf 1812111379) (lf 1812111379)) (lf 1026930679425286276) (lf 1007675) (lf 95662746484764)) (node (node (lf 12819062927) (lf 1022408384273760268) (lf 12819062927) (lf 12819062927)) (lf 6107603027) (lf 3440961) (lf 125351037190172)) (node (node (lf 90673421184014633310388236) (lf 1044959918857977888) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 9076870067985174806694) (lf 3219847) (lf 1026915281496997932))) (node (node (node (lf 1384601) (lf 1135009369000984634) (lf 1384601) (lf 1384601)) (node (lf 1126004372998078618) (lf 8560172037099036901396) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 9445818464107210014896) (lf 131950321729614)) (node (node (lf 10256777027746147745798) (lf 131949449314388) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 5973352521) (lf 1720444884832075838) (lf 1026919677798285340)) (node (node (lf 55528357404707) (lf 1022418280012775438) (lf 55528357404707) (lf 55528357404707)) (lf 1558312547387064394) (lf 3424597) (lf 1135039055815114780)) (node (node (lf 97318524510351) (lf 1022418282294476848) (lf 97318524510351) (lf 97318524510351)) (lf 1080992019110461608) (lf 98964972404764) (lf 1135002771931168814)))) (node (node (node (node (lf 548883) (lf 98964502904884) (lf 548883) (lf 548883)) (node (lf 1080961229026295952) (lf 124809335324742) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1859755) (lf 8455946247)) (node (node (lf 774698310208405636) (lf 1135019264605601868) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1564735) (lf 990899681972748336) (lf 1564735) (lf 1564735)) (lf 2007157) (lf 1135032459349426276)) (node (node (lf 1269787) (lf 1135033558256894042) (lf 1269787) (lf 1269787)) (lf 12249124497688531386436) (lf 3178773) (lf 1035940071326973980)) (node (node (lf 3288670245) (lf 1022407285433204758) (lf 3288670245) (lf 3288670245)) (lf 17248788641) (lf 3424613) (lf 9297996777246626889772))) (node (node (node (lf 1220741) (lf 918836584202731578) (lf 1220741) (lf 1220741)) (node (lf 3825639445) (lf 990873291277369356) (lf 3825639445) (lf 3825639445)) (lf 16175177901) (lf 918829990421299246)) (node (node (lf 3288604689) (lf 126450683002958) (lf 3288604689) (lf 3288604689)) (lf 1441185969377509408) (lf 8121147479) (lf 94563234840604)) (node (node (lf 10805797015) (lf 1135033558257041510) (lf 10805797015) (lf 10805797015)) (lf 100949364581849158054887438) (lf 3162407) (lf 126450682986524)) (node (node (lf 1400875) (lf 1022435873004388378) (lf 1400875) (lf 1400875)) (lf 128108474179749) (lf 3359091) (lf 1135001672419541036))) (node (node (node (lf 79791760605869320014184452) (lf 102262635135034) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1107989974287171734) (lf 1153018271159943182) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 16175194287) (lf 98964973010996)) (node (node (lf 10403111059) (lf 8456421460) (lf 10403111059) (lf 10403111059)) (lf 56630687948871) (lf 1711436586065756268) (lf 1026916379263352860)) (node (node (lf 1237135) (lf 1022431474018287628) (lf 1237135) (lf 1237135)) (lf 12544308436063486623812) (lf 3260743) (lf 138546787336220)) (node (node (lf 1062946280693907620) (lf 1022418281489170468) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 57731273498665) (lf 3441021) (lf 1135001672419835948))) (node (node (node (lf 1006739467) (lf 1035930177333149754) (lf 1006739467) (lf 1006739467)) (node (lf 483373) (lf 1153009475872096282) (lf 483373) (lf 483373)) (lf 9445818463007429755056) (lf 8926462036)) (node (node (lf 1677910037) (lf 8456699988) (lf 1677910037) (lf 1677910037)) (lf 14027399367) (lf 3195139) (lf 98964502642716)) (node (node (lf 125906229469349) (lf 124809334865934) (lf 125906229469349) (lf 125906229469349)) (lf 16980353229) (lf 3408215) (lf 138546921832476)) (node (node (lf 7010555477762724118670) (lf 140752723509296) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 1080992018976014504) (lf 9060335644) (lf 1080959575597465646)))) (node (node (node (node (lf 1138823) (lf 8486529193584326639668) (lf 1138823) (lf 1138823)) (node (lf 3959840787) (lf 124809335406672) (lf 3959840787) (lf 3959840787)) (lf 7584194661) (lf 837764097616855084)) (node (node (lf 43433863553039) (lf 8855464088253328293964) (lf 43433863553039) (lf 43433863553039)) (node (lf 69823216705583) (lf 1153029269094957112) (lf 69823216705583) (lf 69823216705583)) (lf 8121131061) (lf 1135033558256893957)) (node (node (lf 12550627467) (lf 131949851967578) (lf 12550627467) (lf 12550627467)) (lf 114912724082829) (lf 3227927) (lf 5637783580)) (node (node (lf 7046832169) (lf 1022435872735952918) (lf 7046832169) (lf 7046832169)) (lf 1153042465383121056) (lf 3424615) (lf 8855355984270085161004))) (node (node (node (lf 188423) (lf 918836587021303866) (lf 188423) (lf 188423)) (node (lf 1098979476296319140) (lf 1153009474932572172) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 16980484301) (lf 95666438078510)) (node (node (lf 11879456911) (lf 125352379449422) (lf 11879456911) (lf 11879456911)) (lf 13624729795) (lf 2023655) (lf 1026915279751708700)) (node (node (lf 10805764239) (lf 1135039055949430896) (lf 10805764239) (lf 10805764239)) (lf 12396576851988690042896) (lf 3457325) (lf 8456405020)) (node (node (lf 11745468587) (lf 1022407286104293408) (lf 11745468587) (lf 11745468587)) (lf 9003056068993060733092) (lf 3252619) (lf 94566053756972))) (node (node (node (lf 1646727) (lf 1035930175722405946) (lf 1646727) (lf 1646727)) (node (lf 8120639529) (lf 1153040261392826382) (lf 8120639529) (lf 8120639529)) (lf 62129454063665) (lf 1026922978548154426)) (node (node (lf 83417800140907063963435012) (lf 1080989262411497556) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 109964519030918) (lf 9445872513900345131228) (lf 1135002771930857500)) (node (node (lf 1318945) (lf 140752723214348) (lf 1318945) (lf 1318945)) (lf 12618104419557713788998) (lf 3457357) (lf 125352379449372)) (node (node (lf 1062946280693858444) (lf 124809335046180) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 62129454227529) (lf 3408255) (lf 837765194242801710))) (node (node (node (lf 10403029131) (lf 1135009369001230394) (lf 10403029131) (lf 10403029131)) (node (lf 8389091381) (lf 1153029267484344352) (lf 8389091381) (lf 8389091381)) (lf 811091) (lf 126452897726550)) (node (node (lf 2214797333) (lf 1035953265466703958) (lf 2214797333) (lf 2214797333)) (lf 15638012101) (lf 3383707) (lf 102260353220636)) (node (node (lf 8412526040113757855876) (lf 1022405086275698708) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 2105565) (lf 3211609) (lf 783720901618548780)) (node (node (lf 8781505959233624260750) (lf 124809335210040) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 909387) (lf 8926216220) (lf 9298194936729743179822)))) (node (node (node (node (lf 1597587) (lf 8855473082258443518004) (lf 1597587) (lf 1597587)) (node (lf 12550824099) (lf 1044959922616074328) (lf 12550824099) (lf 12550824099)) (lf 8389501029) (lf 94566926204972)) (node (node (lf 1187857) (lf 9298194953222417596492) (lf 1187857) (lf 1187857)) (node (lf 1564847) (lf 1153035866567475262) (lf 1564847) (lf 1564847)) (lf 7852564565) (lf 138547391594616)) (node (node (lf 2214830107) (lf 1035953266674679908) (lf 2214830107) (lf 2214830107)) (lf 121509793800333) (lf 3178785) (lf 126450682937372)) (node (node (lf 12416524455) (lf 1022405086678351898) (lf 12416524455) (lf 12416524455)) (lf 1892579) (lf 3457387) (lf 94564040425516))) (node (node (node (lf 1237127) (lf 1026922976333381690) (lf 1237127) (lf 1237127)) (node (lf 12819308711) (lf 990910674673270796) (lf 12819308711) (lf 12819308711)) (lf 8523751535) (lf 98964972666932)) (node (node (lf 11879587985) (lf 131949851967566) (lf 11879587985) (lf 11879587985)) (lf 97926090784102505085681668) (lf 13872496543863466033208) (lf 94566456066076)) (node (node (lf 1319055) (lf 1022399588180606988) (lf 1319055) (lf 1319055)) (lf 14027432081) (lf 3277113) (lf 131948912230428)) (node (node (lf 12550758539) (lf 1022425977802244128) (lf 12550758539) (lf 12550758539)) (lf 108203214782563847118798886) (lf 3449251) (lf 94566053789740))) (node (node (node (lf 1646725) (lf 1026922976333479994) (lf 1646725) (lf 1646725)) (node (lf 101716906541208) (lf 1153009475469443092) (lf 101716906541208) (lf 101716906541208)) (lf 141303419314353) (lf 102263507894330)) (node (node (lf 98966046916740) (lf 1080990361923141716) (lf 98966046916740) (lf 98966046916740)) (lf 7047028807) (lf 1139548161054703836) (lf 98961281417244)) (node (node (lf 2617548835) (lf 1022405085873045518) (lf 2617548835) (lf 2617548835)) (lf 12691760790363645214744) (lf 3211601) (lf 126451891093532)) (node (node (lf 34637904994319) (lf 1022425978204897318) (lf 34637904994319) (lf 34637904994319)) (lf 132506789404873) (lf 94566925828124) (lf 9298077843139431333934))) (node (node (node (lf 7453250302387237781643) (lf 112155958083660) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 434205) (lf 1153022670682914852) (lf 434205) (lf 434205)) (lf 2056437) (lf 125353251864666)) (node (node (lf 5972959257) (lf 1135033558256894038) (lf 5972959257) (lf 5972959257)) (lf 1663051) (lf 3260681) (lf 102262634922012)) (node (node (lf 10847144904496058220550) (lf 1022425976996937748) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1777825) (lf 3391835) (lf 8412526040109193527340)) (node (node (lf 3288719377) (lf 1022431477373730878) (lf 3288719377) (lf 3288719377)) (lf 109412288176133264657432618) (lf 131950321729564) (lf 1080959576537169966))))) (node (node (node (node (node (lf 90119) (lf 837768495193604148) (lf 90119) (lf 90119)) (node (lf 797232803100295312) (lf 140750642700356) (lf 797232803100295312) (lf 797232803100295312)) (lf 1958115) (lf 138547525812252)) (node (node (lf 81000834017446539126980612) (lf 1135019264605585484) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3557138461) (lf 7969849220534656024624) (lf 3557138461) (lf 3557138461)) (lf 1859795) (lf 1080989263820882020)) (node (node (lf 14563877013) (lf 1080989262411497562) (lf 14563877013) (lf 14563877013)) (lf 13758980235) (lf 3162383) (lf 112155958018076)) (node (node (lf 1384489) (lf 140752723279892) (lf 1384489) (lf 1384489)) (lf 14832836769) (lf 3514795) (lf 8412553061706957799468))) (node (node (node (lf 303109) (lf 98964503199796) (lf 303109) (lf 303109)) (node (lf 3557187605) (lf 140753059471464) (lf 3557187605) (lf 3557187605)) (lf 16175177957) (lf 1135001673023848492)) (node (node (lf 2214731789) (lf 8456405070) (lf 2214731789) (lf 2214731789)) (lf 466977) (lf 16443547829) (lf 783720896249823260)) (node (node (lf 2214830101) (lf 1135032458879664228) (lf 2214830101) (lf 2214830101)) (lf 8707854107422429315212) (lf 3195173) (lf 5772050460)) (node (node (lf 12416589993) (lf 1022421579353014298) (lf 12416589993) (lf 12416589993)) (lf 107598678076773038304280612) (lf 3457393) (lf 94564040474668))) (node (node (node (lf 335889) (lf 102263037739066) (lf 335889) (lf 335889)) (node (lf 1107989974287270054) (lf 1153009475066789902) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 8523735087) (lf 1080962875541815348)) (node (node (lf 1812127763) (lf 125351037157460) (lf 1812127763) (lf 1812127763)) (lf 1026932878448541828) (lf 2072827) (lf 95663149137948)) (node (node (lf 1269903) (lf 1022413881831981068) (lf 1269903) (lf 1269903)) (lf 6107619411) (lf 3227973) (lf 126450683035676)) (node (node (lf 97318390292621) (lf 140752723378208) (lf 97318390292621) (lf 97318390292621)) (lf 1908841) (lf 3375485) (lf 8855473077860397006892))) (node (node (node (lf 1646745) (lf 102263037837370) (lf 1646745) (lf 1646745)) (node (lf 1126002723126591642) (lf 1153029266679037972) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 8892402629997261095088) (lf 8926462030)) (node (node (lf 1253527) (lf 1135039055815114836) (lf 1253527) (lf 1253527)) (lf 7047094345) (lf 14093884496544902529086) (lf 1080962874132037660)) (node (node (lf 55528894341157) (lf 1022425976594284558) (lf 55528894341157) (lf 55528894341157)) (lf 1558312547387064346) (lf 3473749) (lf 131949851967516)) (node (node (lf 105015240155303) (lf 1022431476434206768) (lf 105015240155303) (lf 105015240155303)) (lf 8855486620552901755048) (lf 98965106622492) (lf 95665968021550)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98964502921268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1080961228892078224) (lf 1044959921408114758) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1663147) (lf 9060728860)) (node (node (lf 918813498284261508) (lf 1080976068271882316) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228341807) (lf 1153029268558086192) (lf 4228341807) (lf 4228341807)) (lf 8389599349) (lf 1080990363332509798)) (node (node (lf 50029725442067) (lf 126452293746778) (lf 50029725442067) (lf 50029725442067)) (lf 100344827885064449117683724) (lf 3195157) (lf 1080976068271767580)) (node (node (lf 3825541157) (lf 1022408384944848918) (lf 3825541157) (lf 3825541157)) (lf 14564335777) (lf 3457381) (lf 837764097147093036))) (node (node (node (lf 1351813) (lf 918836584605384762) (lf 1351813) (lf 1351813)) (node (lf 31339638464533) (lf 1153002877862707212) (lf 31339638464533) (lf 31339638464533)) (lf 16980484325) (lf 95666437783598)) (node (node (lf 5436088337) (lf 8053768270) (lf 5436088337) (lf 5436088337)) (lf 4765294659) (lf 8523800679) (lf 94563637493788)) (node (node (lf 10805797007) (lf 126452293894246) (lf 10805797007) (lf 10805797007)) (lf 1712209) (lf 3211559) (lf 131948912214044)) (node (node (lf 3154485291) (lf 124809334964250) (lf 3154485291) (lf 3154485291)) (lf 9003074085041039229124) (lf 3391859) (lf 94566456393772))) (node (node (node (lf 1187975) (lf 1135009369000935482) (lf 1187975) (lf 1187975)) (node (lf 1107989973884518550) (lf 1153022669206519822) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 16040911023) (lf 918836587491065914)) (node (node (lf 7748434236364146507923) (lf 138546787336276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 98530627489893313900199942) (lf 141304224719085) (lf 1035923578652311580)) (node (node (lf 1564823) (lf 1022435872064864268) (lf 1564823) (lf 1564823)) (lf 12544308436063486623764) (lf 3342663) (lf 8456454172)) (node (node (lf 8707655931444491223180) (lf 1022425978070679588) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 66528037642343) (lf 3473789) (lf 94566456688684))) (node (node (node (lf 1812045835) (lf 1080966173204283450) (lf 1812045835) (lf 1812045835)) (node (lf 483357) (lf 7231916398394055458848) (lf 483357) (lf 483357)) (lf 974965) (lf 138547391594580)) (node (node (lf 2214797335) (lf 138546921832532) (lf 2214797335) (lf 2214797335)) (lf 15638012103) (lf 3326211) (lf 918836583665713180)) (node (node (lf 125906229502117) (lf 1044959917650018318) (lf 125906229502117) (lf 125906229502117)) (lf 16913244364) (lf 3424599) (lf 783720898799976492)) (node (node (lf 8781505959783715651750) (lf 1022425979412856888) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 909421) (lf 8926167068) (lf 95665565417518)))) (node (node (node (node (lf 1204359) (lf 8855464075059188760628) (lf 1204359) (lf 1204359)) (node (lf 1482931) (lf 1044959922079203408) (lf 1482931) (lf 1482931)) (lf 8389533805) (lf 94566926106668)) (node (node (lf 9961448974183116652550) (lf 1026932873280389196) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12819325103) (lf 1153040264211398712) (lf 12819325103) (lf 12819325103)) (lf 8389566565) (lf 1135033558861054054)) (node (node (lf 102264984453258) (lf 138546787582042) (lf 102264984453258) (lf 102264984453258)) (lf 121510062301381) (lf 3277079) (lf 5772001308)) (node (node (lf 7046897705) (lf 124809334931478) (lf 7046897705) (lf 7046897705)) (lf 827491) (lf 3457383) (lf 918828890439909420))) (node (node (node (lf 319495) (lf 102260219166778) (lf 319495) (lf 319495)) (node (lf 1098979476296319124) (lf 7231916387398939181068) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 16980484269) (lf 1135002772535476270)) (node (node (lf 10805715085) (lf 1135032458745249870) (lf 10805715085) (lf 10805715085)) (lf 14161600707) (lf 66527500640313) (lf 1080958476085461020)) (node (node (lf 12819112087) (lf 138546921832568) (lf 12819112087) (lf 12819112087)) (lf 12396716465226405969936) (lf 3359023) (lf 6040502300)) (node (node (lf 12550774955) (lf 1022408385615937568) (lf 12550774955) (lf 12550774955)) (lf 9003074083391570215076) (lf 3375481) (lf 1135001672419557420))) (node (node (node (lf 1187973) (lf 102262635151418) (lf 1187973) (lf 1187973)) (node (lf 11511308765289616048152) (lf 1153006176934510612) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 13577312605488510992464) (lf 1080966174076698682)) (node (node (lf 83418980732527781374738436) (lf 125352379449428) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1035937878814244998) (lf 1153060609606975724) (lf 95665967710236)) (node (node (lf 1297054836503805968) (lf 1022398488803180558) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 12618104419557713788950) (lf 3490125) (lf 1135032458745249820)) (node (node (lf 1433647) (lf 1044959919126413348) (lf 1433647) (lf 1433647)) (lf 66527500738633) (lf 3441023) (lf 9297996778346138517550))) (node (node (node (lf 11476770955) (lf 102263038083130) (lf 11476770955) (lf 11476770955)) (node (lf 3959791645) (lf 1153040262600785952) (lf 3959791645) (lf 3959791645)) (lf 679987) (lf 131950455947350)) (node (node (lf 3825410069) (lf 125352379449430) (lf 3825410069) (lf 3825410069)) (lf 14564335817) (lf 3178761) (lf 102260621656092)) (node (node (lf 1368103) (lf 1022407285298987028) (lf 1368103) (lf 1368103)) (lf 1810593) (lf 3277145) (lf 6862999537914772619308)) (node (node (lf 1450033) (lf 1044959920468590648) (lf 1450033) (lf 1450033)) (lf 811083) (lf 9060433948) (lf 1035923580263383086)))) (node (node (node (node (lf 1597603) (lf 1035926878395613236) (lf 1597603) (lf 1597603)) (node (lf 12550824083) (lf 140751984681048) (lf 12550824083) (lf 12550824083)) (lf 7315693645) (lf 1026915281966759980)) (node (node (lf 1140973581) (lf 9298239989218691383372) (lf 1140973581) (lf 1140973581)) (node (lf 516153) (lf 140752253911108) (lf 516153) (lf 516153)) (lf 7852564533) (lf 138546921832453)) (node (node (lf 15944730714125) (lf 1035953267077333092) (lf 15944730714125) (lf 15944730714125)) (lf 8707854109071898132676) (lf 3211553) (lf 131948912164892)) (node (node (lf 15637749927) (lf 1022407285701640218) (lf 15637749927) (lf 15637749927)) (lf 1859779) (lf 3285391) (lf 94566053691436))) (node (node (node (lf 1368199) (lf 1035930175722340410) (lf 1368199) (lf 1368199)) (node (lf 12819308695) (lf 1153040261258608652) (lf 12819308695) (lf 12819308695)) (lf 7584211023) (lf 98964972683316)) (node (node (lf 14027202705) (lf 138546787582030) (lf 14027202705) (lf 14027202705)) (lf 97926681115941660810297348) (lf 1024123) (lf 810743593928343580)) (node (node (lf 10403111055) (lf 1022401787203895308) (lf 10403111055) (lf 10403111055)) (lf 16174948553) (lf 3326265) (lf 8053768220)) (node (node (lf 1417261) (lf 1022431475360464928) (lf 1417261) (lf 1417261)) (lf 108202919607636519910162470) (lf 3473785) (lf 1135001672419590188))) (node (node (node (lf 1253521) (lf 1035930175722438714) (lf 1253521) (lf 1253521)) (node (lf 1531963) (lf 990888684977258516) (lf 1531963) (lf 1531963)) (lf 132506789224625) (lf 1080976069681348684)) (node (node (lf 98966248267908) (lf 126451891093588) (lf 98966248267908) (lf 98966248267908)) (lf 5436416069) (lf 1720444884832141422) (lf 98961684070428)) (node (node (lf 2885984291) (lf 1022407284896333838) (lf 2885984291) (lf 2885984291)) (lf 12691900403601495359512) (lf 3244369) (lf 1135033558256893980)) (node (node (lf 34637770711055) (lf 124809335062566) (lf 34637770711055) (lf 34637770711055)) (lf 132506789388489) (lf 94567060045852) (lf 95665565319214))) (node (node (node (lf 1155085) (lf 1026932871938080844) (lf 1155085) (lf 1155085)) (node (lf 1024053) (lf 1153018272770555942) (lf 1024053) (lf 1024053)) (lf 2007267) (lf 131950321729626)) (node (node (lf 5973155865) (lf 131949449314390) (lf 5973155865) (lf 5973155865)) (lf 5302231115) (lf 3293449) (lf 1135009369000722460)) (node (node (lf 11745419427) (lf 1022431474555158548) (lf 11745419427) (lf 11745419427)) (lf 2105553) (lf 3440987) (lf 8855247897879028072492)) (node (node (lf 7583703087) (lf 1044959920871243838) (lf 7583703087) (lf 7583703087)) (lf 1958125) (lf 131950455947292) (lf 1135002771931463726))))))
set_option maxRecDepth 524288 in
private def p16683 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16ce1ad84b88b5b0c04553408980460222273c4c109cd16a62648aba8b4f12fc5884583807e160a1ddc4b30775167e2238ac88b270e6454041e5899207922c6c0351589079e01f81e686cf13041b3400185c200021dfc399077d0e961cb83a481ab009406a416b804e05aa0b4c02702d10afe01482be810f008c04340838046020a042c0230109039601a80e481c700d407140978066025a04cc033013105ee01b817a82fb00dc0be4179806e05e206bc02501ad0b4601c82d085a700e416942cf80720b3a271c4c109c50ef61cc83bc8b17172c2c544ff8ba613fa2c3c5d30b2515ae2e9856a8a93167c2a445318b3e14c2285c59f0a1515362cf854c8a8f16d42a345158b6a14522b8c5870ae115a62c385688aaf161c2ab43fd8b520ff22c2c5a90b4d15e62de85ba8acb16f42b245618b7a16322a0c5410af1153e2a085608a6715042a7452d8b0a14ca295c5850a5513b62e284ec8a03170c29644798b6611e227fc5ad08f10136280804c89f313fc02644f789f20132277c4f70099003e277800e89db13b40074b3b8576107c24e831300fe074c0b183aa8afb17542e5857d06d513d626084f4899b12fc266436989860da21b2c4c306c90dae261836a874f0e5c1d343a9872e0ea21d5c39707552cae1ce8b2a958f01045634af3836e2bca573c4c715cd2ce62228ae8958713245614abf83322afa0c2c03f03090b5e02082d685ab010416a4171805e05c2134c4c904d1136626384d8812300ac048408f8056023a06ec02d01b9036601680d8813700ec04d43c5873a0f1255bc02d156d024e015809281b700b406d40df805a037a1d8c39b07610ed61cd83b487870e741e143c1873a0f020bac02f02e905ce0178172858700c416142c180620b02163c031058d0b1601882c4859300c416442638992098a132c4c904c9099e264826687670e6c1d943b787360eda26ec4c709b9136e26384da89af131c26b44d5898e1352597c42d165d2bf601f8afc80fb1034205807d15d9053e0a782469503110c1de4a5194a2076c5404b37888e110c3fa4b35954a162229ac5a90a692cce1818aa686cf0d1c1b34b3185260a443154b2f805600bc10181b5039d14de2e98536964b06244f041e583ca07ac1344089809a2c940444b2d80ae016c1034b2b88960f0a2c7c5a90b1d13ee2da84fb0099149e026852702d12ca62c685bd0b99079e0f38184964f15cc288c5c30a2116be2e585af08f1198e19583530cc52c760ab8b1d0a2915d62ba850f8b8a143a592cb1b09f12b1606180e48a072b142814341868201aa591c03d007e093a590c49f0b6316f42d88478963f1474283c5c30a0d2c762da852096371714281414f829e092a58cc03d007e092a58bc27904ea184a402c27f04e2201258ac04d02d6149e29384f8840b081403545298b6a14a2589c10b00d503c607880ff06ad2c46553849907e213322b7c5bd0add165e2d4859683c707e40f14b0f88b207dc0f74b0d8992135c240826295b3106c56c45598ba615622e8c4af0886137a1ddc2cd077511c623885d087cb0f94585c1a704b92c2604082bb06252c1e17a806a89fb13f402645c9868e0d5a2cec43d09bd0ff62ce83fc89e313c42e44b058662116a581c10d08e92b7e261830108462b7a580c1b908212bbe18284108af7174c2bd45d189860da41b383f515dd139626084e489eb11142724471897e17442ea84f509e2171c2be8470955b1324556447186d20d9c1f8847109992bfe14c8aea88eb132410d829904c9082e14984748413082c030820889c31304257844309c12bf61ce83a103092bee2cd84de8b3313d42cc83fc8b0710b415e81cd04060612279c4f30b052be62118ab189822be426685c709ea15ec2e88ab095f30c0c22284c108de11c426f8ab506c92bde2e5857c95a706dc183c4c904362b4a182c307060a008257ac4df156b2ad42be4af3886e0732578c20108b12bbe23984de95db0e7c1d0802095d7132410d826895d312c426f45558b521552573c36d086a136a572c41b06620bfc040831095c717242e585a295c32a942d0400b8872002a56fc5d509e215f42e884f50b8e1334238836495bb10f456dc4c109c12b66100845a95972b2c2e84ac989822b222cac5bd0b292b5e0d981e095ab02e41064ac9835e0a4c0fc84e789ce2b240f04ad38532098a26fc4c109bd2b462bd85d30aa12b3e085825c959b15ec565c5d30b8d14e62d48538959314e42d485d889fb167c27e4ac785620b5a0b0c02f033205840b94ac58b8a147a561c21904c52b0610b8248954712d45514abf82c205c215ac041056a0b5215ec19b03320732005c4c9036e1042000c00b00020d2c15e4abd807e0674035408d80560232293c5c50a4d001e00580070002013416784f70a97170c2a54339867201aa55dc1b703a6073413380750172023a55cc4c7085e128c26b4ab78192037255ac4f10ba92ace10c823a875f0e6c1d745098a2a16d42844ab18982111418184df08e60d92557c4c90436098a556c21b0372098a555c2f507d50fbe260857b0afa13d427885c70baa13341f784de88eb130427185d509e215f41808425155611d41b24aab8982111c0d784e10b370ff42ea85cb0b352aa624a825309792a9e261834506c92a962e985d095470e74227818307890f9602f8065041d0f8e1f1806907c9) (q (ReplayFast.packedGroup 6 0x2c66241848916311b2601686c896cf120c244839d07420924125829d03091d761cd839d0daf1d543b183c90eb91b5608280de8da725440928982855727dc15589ea8da30e6c1cf82f305891b360d181728d97080c23246c9819601d4576436986060da2363c4a309b91b1621e84a915b50ac62538bca84c70ac4162421d843612d412441bb843a06ec13146c38872074a35fc49117a11a9e05c80bf064516fe08685a9868e0daa2c8cb670bad11b623686c88ad310741e58b4889ff10a45be446d88da1b5a1f8c4b1068e0fc2236c4b108da137c2ea8af70d962c0c1b3446d8dae1114362446b88da0ffc23544d388560cec23144cf95ee171223cc4cd159a17121ddcacd06c905ae0c8816a873310fc1cc83cf07750eae1e984b887530f2421d8af084c31b54109cbd704c2128c25286cd0d8e1afc369821309d2134426786d70da212a421e825307a6105425d85bf0b1e16141d283a708b2115c57882b90576058c0fb832f0d4e1b0c5dd831e8427084c360826109461b343638ae70d860aec20f86d317be0e5c25286bf09022f5c2f083a909a61b2c261834508f20eac0b181670b521a9a23cc5890b2213fc2b4822706a10ea613084a50d7e136c21b827b0d4d084e1d48261094a1afc10984c509461b343638ae70d860aec20f86d317be0e5c5eb84d30d960d1418084ff0b120e941e984790da10ea613084a50d7e084c25186cd0d8e2b9c36182bb0da62f7c1cb8bd709b610dc21486a70da2059c1e98be70b120ea25f3c4c517ae13fc1a286ca84c309843654be589762f862bc85a48d9f04341b542618da62f8427486d10dae098436086cf16d70dd426e4af188362bc2367c43d09522f5c2028413086e10bc35386cd04020f4c22c85a50b42158455283a715b6059c1468ac30d7d09865f084e90da21b5c21e86d309520a4456d85d90b0a09842098437085e1a9c366820107a61162130cbe10dae1b4c25484e90da210f41488adb0bae15e42ec858517ae09841e384bb09ba0db4361841907f30a9422c426184c20c0c362426189ba2f8436b86d3095213a4368843d05222b6c2ea8af70bb213045eb836d0d8e1b0c1a2841906d609841fe826b04da0e5c35f86a716d61b32130c3f904c216ba23cc3c717ae0e5c20f82bb079611e4367855508960c34197846297c32f843688be38852135a5f0c6d315021b0c5eb841915721b341e986c70d960aec1a28301074a16242bd836497bf12b43644bdd8b020d925edc58f0b010c4e18985578aae16425ecc2f5059116ae2ab85aa97af1b4c24986c6979310f425483d317922b6a5a4c5d90bae163c2bc83a70976058c5a44bcd979a17625eac219156608d408280d88b17162c2d145c18b82175a5e9cbcf09752f461e983a4979f162c2dc4bcd8b0a11625e5c43316d52f26570845689df113c0f743298a3613ba190c32908060c825e3c21d0376099a5e2c10301b12f0e1dc817a962b02bc29081568a3714440714001800202121eac4a7076d0f46299851a82d700dc013815d07a205ec280852509de0f540b543d1804e0f441e48b149783032406c4bbf85ba13ea5dec4b5089e060c1e14bbb8806103c0e64485886e093625284dc848b09342428244977303e40618bb786a60392245c2170915020e06a800901052ed606580d8976701d40474bb18912120c1254baf834205ca583c1a302e1202e0188b06801b13f402685170a66039400682ce8b8315e425d45718ae2170224fc49d093e12444054bad84de1bb25d5c4b507892ea61728a1682fb05740be4ba784de21da02fc06100be09725d2c347068623425d1cba3104e12844764ba3892612544064ac785d62b1a5d0c4af09c22d145cfc5790bad2e760ae8168973707240b84b998462275a5cbc26b04f609f43554b95850609c413f8776820f041c06f4aeb836e2baa5c9c21b04d129ce1528a729723111c56d4b8f894a086426b840504cd2dde20f8b7684d30a5c0dc8268971b0c041894b8b8952138a5c4c10d04cd2e1e0c1824e970b10dc26b4b8380be0362273c44709cd2e060b3849f074d2dfe22384e496fb129426b4b7b836a07425bcc4a709152dde15d83aa96eb05bc11d4b3d894e2cf25b9c4cd1596138a1fbc3f706c92dc6039802096df0d6c1ab4b6d86b60d325b5c16f07612da610c82648b6b11242da4b678af212f25b2c40f03a123261a3834511912d8e03182c296c32b341b44b4d86862d325afc16f08660eda562c499158a2b342d64b5d836e098a112c5650af216c41a7822509792d6e254848f07e12d6620e84970999159e0db8ac287eb0d142b343f187de0d941f883f5099a2b2c26f45678932169c1f783650baa159a5abcaa506ca159e1fa84de8ac712741a1834d0ace158c2c7856b074a0d545aac3c705960f025a3c491068e0d6c5a34b5389e6176c2e84b5195ee0d925a7c49915892d361ad8354969712441d243bb877612e42c3c5870b6d2d261288234959310bc5644b478576170a5a2c491079612ea1f5c1ab07d52a9e1a3835b154e2d0e1aa856f0afd2d060dc8262967f0f2c2ddc41f0b75170e2e185ac967b05bc11a4b118baa2bdc2d645a795ee13c42d34ac989460eba562c42309992aee56684cc950310d426b45d3868e172e180836487cf06a41f345c586060d922e1c34d0b7b15942bf45bb85760e922dac1af07f9) (ReplayFast.packedGroup 6 0x97e612807503a5019620a83d30d7e162c22c401d803a13aa00fc0b9012500764108399003a297c104401d86ea007454184a51566003400f82c700ca097c140876684bf080414087590e260aec54640658f8a1e5c15d8a8d14be15c200ecbc704be29ac1b684d1071a2a0c10c806504ce007400c81ad03720b1c0488571146e0a043ac87670ed61c4c3a7854d072e10541e98301098611045e04a378f8a1af43cb82bb14de04a451b4a89987e099a541c8250f030a0413e878094d70a645c98571151120864108a698fa20a043b64a5f852e2ab2413c29b1895209637687c984f61af23dcc4ad0eeb0d6c25e457195061dd43e54399851a2f9452f84eb051a2ab41468aaf043609945838571073224cc49287cf125e2404413439981ba08241ba837b0f92209425583988ae30a3425a84091746050c124824f04a22fcc0ce83ed07820b2c53587b9174a12b41ad84bd0ae20d52480c41507920ea42c58b8089df060c2774825904a1d9c48080d306b629a2541c20103f21ff2407c4b5170d1ee6407827b0f71247e1e7891e94d7209c3e782870ed5297e275882186ea1b1a1f5c34506d50e661cc8821104d0e663e48ba3079e0e6452f880f0e862fcc1f580d314d5297e1cc880f15061ee2410c7cf14be1daa05fc0bf041d1f2649587610f92208452fc0d30402297a3bac1ff0ee92a0e100825315050e6621d83cf06b60e6425c8af10f4516be26183450b5d0e66249839895e32f845784b5195d20d1c5a885d498b301d40484bc195e216642d0400d86da0032559c21915652c1e25281bb0432159c1328ab380ca032c5598b07046d019610c8bd502e201940d18bc098af06ac17783ec98ab10b42344c53830612d45de8247078e094425d4c51878e1162625c1b915852f360ff8bcc96c3107424b83a6867b0c045b08b5886730cf419c4c37979a12a41528c3187a62ff62e086c4979b10f420a86c507a62f325fbc27b0d5d2c3e2278bbd03060f1c5874be5836e2aba586c1b5085a104216ac2ef05a9234e5f28458868310dc0db8b0c867f0cfc1a0403587a6234a001c03500052a9e2568aa697870ba462540e5818e039215fc2db057d2ede0638c308a9303bc2a445c3868a170a117c0f7045d15d60528c36810f02a40434099814a0262171c2e30ae92de61cd8b78973b03cc5db4b9b83162f0a5a2c4ab168900160d2800496f706245ce46bf882a1afa360c1a11735164e25785928b1b03b42c641e78336079a2a6c46d0d810bae039854c8207040c5da426385d6098a059c0b317f92d7e2538b5e957f00bc55f40d781f2035a589c20316f508e611c810104950eb60d38b12817702ec049400d886a1372002c2f50759000e006800500062fda627c03501e613ea626c06900c6081c226820e9897065c624c0ff09f5311e2168466988b02e4259431b81760c6c5d94c4385fe0c3216bcae308b507ce17682d683db07cc20481ec8d8f10bc3634c419586129461fc40509b90c86190831e896701d4046439989660d6c1cc4321887202341904c3d88960f021afc4fd0aee0d7a61dc06d013e021261cc15d02f130de03880989863008c05780ef1861140e28180848a3f147c0ab4c31806a0ca2608c0bb1821152608c815683ab30c406a41cb839610140ea42bf86960abc5dc8549057d0eb61d683e8986b047c58e42c585ea0b12619c31d011d30c628d850c985f02dc0474b79842e2de2616c0ab0616021258ec06f010903960778b1d01c930ae03980b3011d2efe01c8bbe8027004c00b806a8023004400a806a81072c6c041407980ee01e42084099865602622bac2af07720b422a6c0b3011908be062822f01a9021e0e1808682e7007c0b943b181de031c58e80e281af035c2ba835c859f06ac0d183b0800b153427e8005059d30a601482e109f9309e0388096984b07340e980b9011d308e1a98998857b0af40f38248984301ec576422b84562734118897a983f02844b44c1d88aa26fa60dc10113152c964ba80f91381234e1e788d2913703b406180e28277120c244813b026a093a40bc3c9113520561cd839d102a20641e788169393272459289d688bb11741f140f581fa03d44c04c19805e00ac0e94c17854e0aa44f24baf87360e845d74bc181b208da411c237049204060808bc0903f208c40f4c1588fe13a426b422b845a08ac4bb453d89fa14f412b4c1393760a944dc4c118636023a607c39b073e300a4e4c19103162722293c15d0a4d3036093811d12e5302e0828bb498130e6c1cf82c6980f029c057894c8107143c041470d8e1a0f2c3854c0580320362601c31d058d2fee0938bfa96d710dc23f8b6b09ad30063ae89b097ff08cc3664bfd80e6026a5fdc12912752fe627e852302ad2fde28b80e497eb1d7451341db83b625ba5f9c06717e52f2620a8bc88ebb0e6c1ce875c97e701a412e4bdf8206037a46fc8d70792237a440c88511020f2c43f4b2781ca2c9c1ae475d8eba2f7c3a8c3cf07a61d42411c3c91045037606580dc8a07140c0ab4bf185e22f425f7c39b073a06ac1f4806704b91b361cd83a10d992fb600c808e97d703bc07245498a92145a5f4c039006a26425f3ca27144212dc4fd4bdf87360e743ad83cb0ea52f5e502834b14412f461cd839f05892f2e1ce839f05ad2eee2f285e700d5178e2f085e300d50c5e18b82f10585))) (q (q (ReplayFast.packedGroup 6 0x13923e2c4a509ea245c3e18c6d09ea1f3c2e8890b09ea1f3c3e282930fdd229627a891090d312c41fa44f58f9e1f0c25288a50f9e1f0c25288af117e21a43e784a509ea1744149892d0f8a1ffa457c41d15622d6445d85c7087a2a9457488ae914b23ac452841d156121a62ea8af71665200621e84e48f9f129449b87cf1002209c13888768f8b129c14e87d90f891f3e252893704e221dc14c8933094a24dc3e184150ace24643e781af118212fc1cb8b790b9e2d6223cc34508f11f0e25388f911ca21a445b82990ace0a0c3e148f991f2129c45b82850e552aee14884e291f323e425488b7094e0a141fa874492130bbc0d283ec8f8b120423d87c491f3129c46f88b691cb09c445b48df850a1d621abc48d08f615bc2bc8357174e12f246ec44509bd22de25384a5124e242445b88f911b30c0c58f45c18952170463248d591aa23941e588dc806b00d446f486d91ce23ac1e988d88447088c632485f8b5a2f6c5bb446f83fe2482211c42308e611bc55d85ca90ab094c24a84ba907f217c42a8303107d215642a886d107e2c7e2228b508a4f10f45a843ad840224820c4c4a909bd025e0c4852680db01b404b42f385e600c401d80b5075915260508549163e309a53aca7514ee0d2c52e4c8788560cec23343b3878e0eca642c3470b89320e137826d0d792c0618083fc8b7b0e6c2de44c989922c02160c27105812f361498bcc96ef12745bb45bb893a16ea194c037065115a624b8568969312445a44225892a0892640c3c707960f044984c7f878e0f2c1e0892a979f2f3c5a2442f885e1e8a63ec2b9078e2b22490c419124131ee13782710ed931e6137826b0dbd2e8e1378ba298ef09bc13586ea8d9710b422686ca98eb10f422b4b2781e62c9a639c397083e1316262844703660ff226cc4a509b10eae24883aa82ff05fc6374c71886e2df20f7c1b5089a080c0f74c6f888a2b6a1eac447088a1f820fdc49307a907160d781fb038931b65658b5881b7005c06d4c6b88962d52578c49315e1133620b84cc81b7014406d401d803a1752634c03d0076054a633c5b70f712b0e561840516f92cfe2498b3e98cb12a42ce4c6386ce2ad45744c2f887a2ba21fbc4c309be175c1fb85d48b7b0e741f18a2687ab0d0c1ea434980ea30ba111c3d3082a12a424985d90bae0d242c78579074e088c25d434f869e16f41b2434987a60e5c25484c1092617642eb858f0af20d242d8459988920bfc2cc4b7986062de2204c40903a10ebe21383ae8b270f2c2c94b55895a0d6c1a1856f0af20d545aa85b298c317345ac4c5f882a0ff262ec0bb003e11a262dc02f005a08ea588c29317212bfe58884e2837b024462c81bd15fd315e2548af595ea16b2068c43301a1310e3628b3515552a5e5ec82c905e2118a1fbc5b115ee0fda1f2ca9704020f945484c3f85962a8a612c5d716712bbe14e8c528b0f06640c244cf87962d142c3859282ff133c2ea4115807e1324215844d172606e40bf8113022a2bba580c44d16012c362268b0c97cb0d2c54a4be1886a2df25d3c0e1174d2f1e17882c897831b8c13d86b2975b09ac37d4ba784a22b020eac0c301da07525d1c26b0dc52c8e3e083cb0f8d11060ff844108b51e8e018802f076d162655587a30b112bc61a18af0951b0d0c546401b803609c45914b8787b62ef21eac35b0b662e1c1a640d182de0f540688a68970307dc0e84b2397021c04142801a822b120c10d829915fe0454591811315d92e0600d8ad317012b365668b5890470a744114b8d8576310a5c3c3c705720eba5c0c283050a1af25bcc44907f90d2625c83490d7d14c60bc85310a2d1fb63dd81f90fd92dd615d8350877b10ec1e784ab07792dbe21983b28a072c7c0ab439980de029c08d85028567129c21982b2803b2bdc1cc401b80361dac00e8ba688a70aec24e8397060210642c7855507fa16ec229830c8aaf155c5c6401b803a006c5b78b7509d209bc3b34b75803a006c5b7826f0ed92dbe43c84e910e516ce24985b28f73124c3dc4b6d86862db2541c43f06251e8e2bd85ac80371e8c541801a95570aec35f47a386ea114427584a5001a1e8a3e2c183048d1e8e00d87c508a21e8c27547d9977a315c55147a384da1e8a3e2c45109d612942638437090a0db4159826f0e261d64167872481a30ae406883508f471e5c36387c5059e1e8a2d9c4ad0b65162e05780e48037007400d878f05021c02189c33108ad0b3e21f83d3082a0aec19886bf0b16115a00dc01d0036201c13e8700803711442758437098e0074252800d106a219c180801b056621ac032843f108d0ace10b8b5f05620acc59e82cf096a2aaa00dc8350832124c0fb81ff0fb206d40e8801b039a01fc435816307a60aec18983a6967706740f64a8384d62eb200dc16f1506006c6124b0784de1da2582c17704a2091a578c35b069d24a61a28928881f100c20781d2955b00bc01581ca858309bc13686ba85672d7c1588b7905660b02546c4ad16dd2a0e5af82b105830bd41604a69894e2dd2032c2bb00c90076534801d09d220a413e876c94df29ac14087d094d70a642b34a69803a13a414c856714d1081e0d38206946f06dc10c82668287050c124492986060daa490c43f16091efe14087be904324841e5892887330d141cc401d95a60072268c58f0aaa2cea1ccc30106d5) (ReplayFast.packedGroup 6 0x39c46184a704be098c18240e78f860384252831507a624d419d88a3083e230c19784a708f6097c13183c7079624c4477839701ce2e342a880eb177a200c0d7859881d70aec50340e781c2129418a87c307a624d419d88a3118623bc20f832f08f60f1c1e589311656112c35086a50fa210b4365846503ee066c19f8b8d01d61294070880308920bfc23d83150f860f4c49a83c7079624c4595817704be0b2c477869f0d460f641eb82210902154c2a885610a6e15645bb832d012a13e4295816902be0784073825b051a0922182c7c3062a0f2c1e983c705760c2407084a5042a24d43b6893108d6112c231842d0fa2007c3e2425f87960f4c49a89310896320210ac7c30612038418a8b59059e173c2c78b7702c609c414182850d7a1c0412f87668417038425288a3041609c441a420b81c21294451829901c2159c3cb828b0e25060620e818083fb2ca45a7411587a60c4a070c0e105060a1408a82710de629ac357418198ca10f41e985d90b82053e2c283f8822b0c5425480e1022a138c14684df088a0fd43e18c6106ae22a208ac7c318da03860c08315094a0454070814f06b6082a0a7c47b094a1f0c18a8181022a0a445c585d7095215e42cb8215088e176429c848d090212f412881fd02ee053a10ac7eb06b62d543fd87ee83fb0a441528ad681c30c1425288fd094a0c1434a8699062a04541488b8b0bae15e42b785d90a72060425484c10f860e5c246848108f60d0c2d983570f722a342d880f107ae0f6414e825101c208543fa8b370496038c0d981770a2e07840fe84fc860b0c5408a82911716175c2bc81810f8612941e585b3041709bc3a0411583020c543e184a50ac6045441f83cb0ba2175c2bc85b310b1045618a84a5022a16dc55288270609045625283150532164c34b8181041612a43e184a7090211ec47e835b0b660d5c3dc87fb1042175c12881150609158e0c08315095212942b18b8b0bae19c414c856706ae1edc14087408ce30c5425485631716175c2bc859703021f0c252847b0fae2f344388c6b10b1165e246848115dd158e0c08315095212942468481051a0a4c2b187d718a62a8c2db82cb0ad62d3442c4563851a0a4c0c083150952129452f83050bae0d5c3f5430589520f5426f4181862a12a4252818109c62c4414887e514be213a0c0c20b0faa0c5425487c3094a11ec2ec853903020f1c1e588e108962cac643817703ee2ef43f284470526167c56b87ad14d6213a0c0c5d70af2176418a84a9091a12ec252859704a2158c3f2818105321f720c0c20b0faa10ac25286710cde0c54254848108fe11f423d8593048e2b04470817701d2112c0c0859f060a1eb420881b70fbb213c13787328ac70c543e184a5090211ec2b147d5862a1f0c25384a5091a120423d886d11ce31942e08bcd0bb209443f285970ac70a744508246898b15ec5ab447196660fbe55a88dc841711c418a83ef095212942628887119e0a642b387ad14be082c3f244c588e20c541f784a9094a1314448834514be1f74149817f10f513162528471062a0a642c9856707de12a43e1847b083e0aec262835b168e1fec48689130896158a262c41f11e61edc3a085ad06022b44584447187de0c543e184a508e213144198865168e2162262c471062a0fbc25487c3094a11ec14884e30bae15e426287d5113a0f2c2d9888c8fab12941f7847b0f860c54238829109521fa414e84c50fba2f3444f84e30bae31ac44644c58952138c2ec858f0bae2aac59f8aff1226131463587d48fd30c5425484e30bae0fbc2528357111a1f5657f88f2898b227457f890c88e30c541f784a90f860e5c252848d0902221c42788cf083e0c0414884e30bb2175c26285790fca0a742c98c5311c10fbe3f487d5062a12a424683ef160611c23f4c7e9050a1ca23f4c7d5062a12a41fa87e9050a1c223f4c31509520fd424687c3083a2d3c5b985cd051a0a4c1ab88270fd11f563e1831504e21074254848d090222bc45283f5107e20bc5a78b730b9a0a34149857918a61f52457c84b105a12a457c8b73052220da452cc6d0ba1164e2e885930bad1f4e22284470fa5164e2bc8595062a1f0c240847b0b262c145a244e78366139a1abc31506b60d0c1ab48a182ee060c2c988e0909b0a1438247fb895231945cf83aa8fdf112c22787fa8fbf12a455d47cf89621cfa27ac2710df90c563e1831518da1f3c18a87ef09ea1f7c426886910ad1f7e3f787ff0f9e0c543f787c3083a2ac441387de8f9f1f3c18a47ff85262dfa12fc1b704bd1fbe18a82850ed50fae08682fd07d5097e216825f146d1f3e142874a8f9b1f0c20e848d08f113d6138831486cb06cc5bc4315894a24dc25284f510ea1f0c475831506ca1ffc2238917117e13041cb83030f9e0ff42108a6b0f991f3e181834517b9155e1f4846a89eb129458343fb868a2dd21f9c0af17f10d962528365160e21d21b2c3150982129447587c3072e22fc48b844506060a5c59985670b021f3421083fc822b04541234315894a0c543e681af0ffe06c452f8874862b13d425287cf0ffe080c23e847f161a113421688eb122e0d141fd83f3035a1f0c24681cd03a2058c03f855711420c5462383c706ca2f6c1d345578576155c5bb47cf894a06cc53588748f8b020451d44f589ea129448b87cf114a10f43e187c518da)) (q (ReplayFast.packedGroup 6 0x27620b0c011011900160b08005080230520b3c10102c905060d4821480fb0e6c1d0842a800b05040cc800502ce289a002c141000a01f40b0839b073a06ac1f4817905f6074c22e81a5058623ba0d2c6a50349074e0d58355080e10040cc8468828300140a082850c1e069620684890d92099c0f0417987360e740d582f482830504002816702c2101c244839b08020e8423f827f050a1bb411d86c108ca119c4f58393055227120a0c07d000a059c0b081ab04a2101c244839b08020e741d0847f17de0d5411d81630d8211a400d88db11c60a744764005800a01f412181a502c609440b3839d04e205e441f829d10ed00161d0839b00fa090c11c8259034a05c40b0815f046608840b3839d10f2200c147826f03a600140a041d3930a27fc11f81d51331050612183a1073601f411c8259034a05c40b08401081a074412d86a5028208cc1ce835508ba0bec12b41a58486074c0d2827105061e3a17ac2f507d1095e2058401064628644aa8a050586095a0e9c40d0802074a161cbd7130d08e603e840d08021b340e98238853b2f3c5b04257861622220e1c9411372070c4da4243881a0c1a0cfc9750256250209ac1d102e101f609a844900fa059423f8489046a2adc11586ed050a20a209ac161026a067c1ce83a1033606141018165048601f4206848908fe08d45578239972a06963e8826d10f1067e09a8165090612241eb413582c20e741d083c50472067c09a41a180c6018410a407d805e0584241848907360e840d281a102e2080c57e807d048d06960b38257034a0fe4224425793ee0a944f54239880e1004232839308cd04d609a8184840b0c64161414187360e8401781a1040a05c203ec39d0742079c0b28b19090612241cd847f175e1b0411b80c90296050403e416782ce0e6c1ce8285067505e61cd88de82cf0e6c1ce892712620f2c49b4165890612241ce83a10492079c5d8416186ae0e6c0bc801b11b608e41ab817909d62dac00d816702c209441ce841509220594471843b0956234a11cc35702f2006c476416187360e741f1816083e30e6c1cf82c48333006c477416186ae05840bcc5bd02cf0e740f8416186ae06641ce83d9053a05844f5801b02cb08043d741618332006c3d7801b033208240eb839d06ae05841bd83d9053a27dc50e80ff13ae063c0b38165047224bc12b843b075214ec29f85a50a0215042ca817906c20b6c1df4239873a006c471801b06ae05840cc847f07b2120c244839b073a0ea42d28595077a0c4c0bb823887b30e6c00d88da87af04dc12341f183e20a761e983c9125d07c61cd839d123e24920f5c45513d906665b5835709d6289c0cc89fb07b204dc14f8a008333120c244839b073a0e841248bb103ce27b40ff829d0fe60f243fb4161873606640b08baf078a11220ccc02f1632120c244839b074211fc11b819903421b040b881f1019207ac03e8823090612241ce83a1030a05020f5c0b503d608320f8c483081a1224200839d07420f5a0f5c483091207ac0f48246833311241e2819903e1112660b8c12885706840b843f9878a07c657e8135880e103414e8b67026a07c21e2c48309120f121f5c9c5183a26e21ecc9fb054e271a1ebc2bd17610d5e1eb83c10736248c1ce835712550f5e1cd839d07c50f16123813704950f0600d88e88777102c1cd8401073e0bc4192c325058d0d960668c2086af0b2c1e58a2683b7076c4f0435585f2085219dc76b0eb20f2c3b0432d90521db406988ee862b1d843b583cf0ecd081e05e82068627203447187af11d2240446d428b85120a2c5dd4305868e2d6a0c4c445031107d6028805506c5078e1818b50829f123c20b843d0952053c14f82a111a5053e2478417087a12a43628bfd029e17620dcc1af03c5060e21b84dc827f2e4c0dc844f0306203c09f81f485a311cc1b542cb8ec60b2c137886e8597297c3fc89330526244445d88ff068e12c40bf42b5821a318a0a0c2470282092a12fc39718bd08561ce839b07d1082e51b821914d2302c59e41fd80ea00820f0cc7b0e020a1443c41c7957e0f1448483c282d30d542e482d107a2038a070c037012d002e00580e10e6a129414288ee822b10fc08a415f885a2c4a005c0e1094a057c48d84a501c2057c48180e102be12944618c850afe15e400585b30629057e14280e10e9e03843e6872481cf07f42dd400b8f86039c0af800b01c2082c5628169174a23320b4cb5906020eea0afc15f01ce002c10580e1042a22ca0afc0e701c20a1439a407985021cd2005c15f0f86039c20e84bf062a0f4c1e380e1072e129c23d807911d2245400d8b590b9e171c2bd81c718fe0f0c0058263157e2ef4104857102d1071e22788bd0ffa0c0c49483650b6a04344398a370f9505a654783a314f5002e3e1831501ce0f4c07088e9122a2d642e3857b08fe002c1388872801728dc1f5800a80f3057c07083c70896134c00d88d1094e11ec1e08263067610ac23380e70f86107425f839709022d642e785c70af623345d281e100f20bf445386cf02d101e623f847d08220c8c03c81c70119078603182b50d4d05a6181816910a20d945de87e682d328dc13487af0b6a1f9a0afc0e70f860c541e580e1121e238c1a28acd0b8a22e2075c4ad1699039e07084a5062a1f0c1e98935079624c422583c711de006c26988a308f6) (ReplayFast.packedGroup 6 0x96c1cd839f17a20b1c131806300d20c24507803905b602242af82ab037e0cdc228820e8197000c12d81250236261406589b08133000c12d81c30132049408d897b0196269204cc25b001206a40e189f10006029c01181f103a602644f78039177e157c1cd839f17a20b1c03180690612022419b81bf0402114410789e483b725fc5da89aa83870a9c00140b38132096a004c25b17e2002204bc1ab1015021e5ff89c9139e0d4c120898c8043250c5ff89488013096c1cd839f0802002420583248013000c12d81fd001202bc50a4009810e288c04b839b04b60084131800301ea07f404381d31436260c50680250072070c4d780cd001202ca0e1c39b04b600841318a0d0072260c0128a1b03fa285404b800301ea070c58a8bbf1786062c4fa824113bd02ce1cd839d0e7602cc39c41c3932e002407240978042025c00140df935e04644c140b3879a0f2c1af4097824e260a010c329176a0ca406f800306fa100423f81c309ba08845ff825b03fa021c0e980030042076c04b810105b1025e203840104b607f42338489081a099c23f84dd04422ffc00181e90626025c17582030165025e4af809712c10c4e0cd8241076225620edc489081a099c4d6899f01fa025c4d0823d0546269a04bc027012d008604380211801025e01b8097050609b437f402183862ffc043875d0041032601e83128043096c0fe81d3000600c41d0839f143a0cec07e803d019207a4010807312dd070e12d81fd010e074c001803107360e741d0839f03e20d841d483bb06ae1d7401e80c913620084039896f038607a40eb86c113d6161c0ed43bb84b607f42038489073610041d0847f08ce1b0411a43a980060df608e89ae86c30ca406f43578eba0cee001825b073a2b1c0be43298676096a179c0ad014e251a16cc0fd01de265214ec039006e2772119c009141907c607e80fb13e507a6019800304b60e740e1815703ae14742918507158e074427e802713a215d44e741d1830e2bf44e441c38a06309a0cfc0af183d05f64d88a171332162c03dca1d1846283a001c07b027a000a09dc19b027503de1ce8815033e08e41e9881c8007000c16c807b071a25b2043c1f104b501f60638b2680f7000c12d839b073e25741628bf1138a01f44da8191004e00ec01889bf05ce01ec36889c101ee26e40e880b1010e14a4627898b01922bb403981c3048226dc14e8b7a810f08cc4ce850513860e6c1cf8c03058e2504184806f010d03de1cf89bf01ee02ac4a0839b1806270a07cc291107d03de03e819b00f626dc01b89c5137e0b9c4da8191004e03dc27c852d136e27140c8839b04c606940be40f78da227040798c1a80f727144df82e712ea07a44a080ab06ae01ec07b80f913760bcc4e0407b80fa26d40cd89b7006e27140c8802700620e6c1cf84f7163601ec4ce8355186901ee0cd89b700760e841cf807b06ca00844c580c106510d5e0f489c500fa101c206839b08020e741f584670386073c3e082390f8d0d5618482c685e3066c2418489049d095e0a2824e83d330ac18e89c283a326ec4e284b703d101f64e281d11376065c5f889bf05ce0e6c1d0839f0da2270407f84b703d208dc360807d046625040df82c704c626740558309137a048c01c808883d3101c20083eb08ce0b2a0e8c9c517e226fc1cd83a103461b345ff8171044225d436889c101f2270c0e8831d1855074601281bf05ce1034200894103a202ac095808304ae07a44db42d98006271c09e8970833f0e7440f88148283101c1cd8401073a0f8c0a084688273101c20082e48007096c203839b073a0e7c0018139158e067c5e882c7058a0bc416c838309a61d7216cca170656283a0cfc39d158e26f419582d88273000c09c839b073e096c1628099141e0e6c1ce819e85cb118c5fa419f8e3a067c38d420587360e7410242db85b6312216ccbf1137d081622f83e68273000c09c825b07360e7c162839d0e3a0e6c38d89c5033f0f2c390413980060ddc38b813906fa002650d8353132d000e12d80030012067c60789c2833f26740918940801300240cf41eb944e07ac50c419f84b60ddc0cf40998736098a004c25b073a2b1c12d82050006096c1be82e518120c241aa80a505b204e419a855f0ab614542838575013226b44c4800917390cee0338bd085cb07f4172833a86ab07f418e8a1486770e0c50c42e5873a2b1c195820598120c7450641fd87360e7c1788204833f0eec5e8407587360e7c03a831d16c630ca066c03d019a07f2001c25b17e204cc12d86d1137e2704172835512ea03e419d80a504b60e6c1ce8ac7137a0cac0cf81fd019a262c1a988ab115a07c44e283cd0005067e0cf83558196096a19dc9bf138200f4020898b0cc626f218cc3931449032e0658bd100ce036212dc25b14050c5e01d8b708627032457642f587360e7438642e9880211fc26b429d84422ada046cc05011908ce01d823283e70e741cf81f284b70dd450241fd87420e7c01581fc8337066c0f4c1e915f9095e01b818b09ed08de244847f046e2eba121c0a1015a258a11fc43d08861f1a11cc3cb07920b2a119c02d07420e7c03d80cb004107564c78999077226420d2c1a51379074e0e982e905ce284a0e9cba9143906a61cd839f062d06964db83b91389066651389e30772284205fc1a7017d05e65138a050746)))) (q (q (q (ReplayFast.packedGroup 6 0x1a742498087008e12a40178031165e1a6c63287fb0bae1a342bc8433076612e2043c0870c4d022634e866f011202561ad867a8113022402c802b00ba0d8c51e408980560dc41ba8a3e810f02043024085851209e431c408386022d4203ac665165e185a039c3cf177a1a0a038c67f07a619f2036c3971641012e5978686809309c463b404794be009432e826b0c99011632a865b0087128c21740258016085c62d4021836a10dc60c400f84fe1bfa004c00b0db21bf438086f30dea12a412987b90b6e2a942b58b110ba22d342a68c3f107d001e003800f1316002400182b90816100403a8993014a2564615831f071a266a007c00f009a003c004837700060ae42058401063e30ac50a80a512d9003e0048007090e12241cd83a1009626740638045000e012c4ce80c70092001c4ce800907360e84012895d014601c44dc86c1004226d402181f3001d010e1d08025073a079c0a9400f8006001c4de82af138a010c0238029136e06940ae800f09da14cc29782e3012a05ea025c007001201b402589be80db001c05280b112ba26e40a282f080970c6c4e14049800e002400c8c11138501164df80a5016225744dc802505d61b0406781bf0092001c4da819b136e01141108b7b0a361492024c6d502c9009601583a1073e0c5a004c009000e0094024838f070a270a024c0ab000e26fc1c88a18804b0024003804b004a01b40398049131601d61c5899680e727041c58a1a80db000c15c840b08020c9c1c58389138d0126054809f000e0114024800307360e74026895d137226f4010819b055e0d4c0d282d3111623d42a582bb0ae60d72026c39307162892012c0090152027c05580070049012e00480a9013e02ac00381f3004b26fc4b4813b13cd0026012894d014a002449c4025800e0e044a04009800e04f44a040078092000c05380a1000e002460389390042066c4a9894503e6252c15783b9004a24f40a3893f018e012c16983d117d5012e0f9894b06a60de44a740258012029c050814d127100260578009033e00940a582a313f900960048007033e066c241848902a2093a004c3a1000e0e6c36080a100060e74010800912de257c1d181f312ce0de44b5804b007e079c026824112ca009425b88b5059a23da026c96b12ce05540018959057e255c364815280970284004837903e6259c0018007004225bc1d0839b0d82257c1d18961077200944b88461017e2dac275402592d625bc1cd839d12ca12dc48e40098012120c06680070912066c12b4009807600ac0398aed000e066c01083a107361b04021809d0912002404d81d703ca012c0f980e90182000c1ce8989131a263c4c881d502ba0abc5cd883f004a14ba025c00700e6027404d81d7001200ec0158aed0182066c01083a107361b040228047133227844d889d70192261408c804b01aa14342808c38809726141d0839b0d822e62012c00300520e6c1ce815d074613b4088890480430be41024009800e01cc01d802b15da0e841cd86c101823044003819b008a011c04e89d513be057404d81d70a62038a003c0ad015e090c17989e700e630444f4400384b61b4412d839b073e0b1412d800907360e7c6018007004a062c01080890006012c0018021000e00940c88089030e06540368bfb008e0904026406d881a0e6c20083a1026a272a026c39d074206140eb819b009a25dc4a1898d12be01b4284889a809b0e6c1d0817102be1d72025c04b008e061c1cd83a112f225144e481250d9a05c411081bf0099009601080070096011c0c380890012000c1cd83a1130a00943668171044206fc093809912a60136041851e804b011c001825b139207444eb81d7031a09044f589990336226c4b785170a92142c4d8806d00ea254a010c0070112096c00481a900060e6c1cf8c0317fe041413189c9176a0904010802512a6032c0be402597fe272412080470322250c043898d133e046c0724021943a06444e940078112096c00481a903a6000c1cd839f000e284c0108c03020a253c5da89ad176e04044ca4021800e02cc505800304b600240d48a13015e28741cd839f01ea26040128bbf0a420b1c18e8085129d001e12d839b073e0d5412d80090352000c0e1800904b606a40e9808902ce02cc00381e9000603f412881fd046e00840ab84f7009a2c6c2a781f102d625f460589a882d706a41558bff020a2f440ed8bb500c601a419b832b133e256c22884551346083c0cd820d037e26840eb816a855725fc4b9832b028e255a11bcc0f04b507f6004825b0352074c04480b303d2000c07e839b073e009427d8521010a300c0abc37512a90216001812502ad001e0f4800301fa094412d81a900620e6c1cf8bd1058e0154033831d180e008427b804d1636153c19a8a09129a07c40ed89ab024a021461d800712d20d4c1b2899283e3046c58e4021804a009c0118021127507a614e824117d1070e04e819f180e01cc619416784b60e6c131800304b600240d48a17015e03f40e98a0f007202644a9802301962fe204cc25b181e0022044c25b00120264044839b073e0b1c18e81c312910266241840d09120e6c200839d0742061c04c8195032e06440c589e5139a276c0b8823702020af204cc9f70326063c4f589d702ce08da044c00303e2096c00481a903a6026450e8a17019627dc00180a70046) (ReplayFast.packedGroup 6 0x466190808e822b100c5b2411187fe102207dc11101f6296a089c4f50ed104460948127145903ee0958a3281db0f4c1e78892819f11443a886d68133033c04c40e9840207fc3b840e7855229ca072c2a914f10096287802481c70d4c33a40e18802102c19140d5972e1b6413686a881970d1c5a18c84819310642c28555061a31f422b40c780160e7425a848a8187125412987748183100426a40bf807a00fc1224013887a111c3b940118022004c08b40b38016086454440b181661e1c14c80b10f0e02ce13786b48163086c0dd826500ae1ad413e877c815f13a427f40ad843e044c1324073892215842bc83a70976058c128807281530f6c1d740a7893e206425088d681472b8404340a18602149a04fc4af096212a447d409d842e01ca048c4c316010066048809300322e0a011c41b0045009e0ac815b00d5008e01180270389008601083388137008419f409980422bb204ac021157901ae010806a8113009c0704087882a0452042c49908f101d62498b6c808b1244022403181da00c2039c00b04690176005823a80b7002c2b4405980162d2202bc00b1565012e2618452808f124461b4045895230c2021c00b17a900c606180d4805b0a14016402f98ca2cd435f402d84fe00a614186a8804b0b7c01480af01f613da010c021005a0094326402d804209f4305402b8852136a010c0430042009401840218086008402b805b00560834016802f15e6188c13d80250c8d010e025802100ae016c015820d005a010c0398047005e2f3402c804515e6187c13d808880b301cc0258bcd005a010c1358088809700b4010805700b600ac106802f00961964579862504f60262025c26b013100c601586570c8e09cc2fe402d808e00ac34d807303fe011c34e8031155a189c254804700561a6c0398447179a09ec588868d0c9617640058585005900c6015802100ae016c106402d805e00c43d183b508263142015c02d0056016402b805b00ba0a040128bba805b09ec015c047010a10a4012802b005a30640db804b0c7100b60238073010a0094214802100ea184c312849109522cb41298b110bae15e45a284bb0c420f1c22584e908c900ae012802b0c2609cc2ee402b808e01cc0428429155a00ac017840f004a010c018826b0c8619242548b110bb200b423083230c7631cc1808640805b2ab40fb8073052a111c0238085004a09ac32484a91622176429c8ad702ee175c2b28059161610a4016803100ba135c23d84810496091c31e81370c7e0d8c53a8af1024e1792042c627085a306401281b70c9609ac32d4073804a011c01086370c5201cc31984290bc200841438611004209cc60c81b70c5501ce010862900e609ec30840738042015c02d8451041a011c31b802f15e6026a023c025008e0a24320863d10d218fa023c09508a20214023808704fe184a023c047004a01cc58b861480e702140398095087a10e420b802b005e00c40e5840f03ee0c8c19782d7099901ce2468499092e01cc33440878042015c015802f00b610e40db820d039d021604e8293012a027c043866d010a1b12043c0a104fe021a050c095169e171c55286c515ba12c433c409f891e1264336409d812a0084316862f169e171c552809d012a0084316809f08a2132c02c80570056016c02e828d0142159c10686110bc6080404084eb147102860108635095218a4316862f169e17342bc8aa906b618c204fc021013e18b45988095004218bc5a785c7154a027204fc271013e0a4c04a8651169e171c5528add0962194a04fc64f04ea021a04ec6c50c69025604e809f012a1864012805900ae016c02e828a813f0094138842d183206dc13f8638813b19ac04ac095004a09fc138863881370084315826b0c51025601280950526026c2e38aa5172212a43338b390cf1026e015802f169e0a0c13f863b0c2606dc3614095804209fc31440859596133203ac6270086187a039c02f006210c41db4071887a1162025c27d0bd1011e0128084804302540258075008e008403884a907ea1872025c075004201c402d805d165e01cc04d84390866197c02583ed01ce0f2c5de868e813706d460c4073836a30645978047004201c4247805b00ba10cc1f68181008e00840388073029d01d60388021008e00bc0188619165e19ac0a783c707a62dbc334404b8096187a038c02100e20a0c3124071804219b4015802f036a01c45a786c30cc101c60108b2f0596105c023843d036a173c2e38585154a17444008693051a2c3a010c02b005e01c404a80210cc202743124021812a026c012809f008e12a402180210c32187c05080950c32011c30e847100e902861118046813f0084309409d836a1b0a04dca5f0cb609ac012864a812b09ec04a4099804a192204ac02504da297c31c4089804a190a043c0250c7501c604380710112297c328408984de17ba038c043008e130401280890952124c04a805b00ba00940448043005a00c404c86410cfa034c14382bb0c3a2cbc03883ed14c9026602185ad0afe159404c864301a62bc433940998b5a15fc2b285810b1e124c15d841f167e0e941fd83c701a62ef4322409580b2015c02d805d0bf217d45dd839705760d142d6885f0afe15942d8822906a10226021868b0c921a0424e82bb068a16b42bf856506a2034c30040878d3a19bc04a80890cde)) (q (ReplayFast.packedGroup 6 0x1e0128387004a001c1c68167008200fc01e839d1442266c0cc80e3142100960038167008200fc02a839b07420dd41b8837302d600d40f5815f144e1b04012875c806b059c020803d07360e7433b86890d2208e403d402980521baa003c37306e2001a019c39b073a00d4072400786ea0ba41bb8006804b271c0948954800f03841ba802502020094364803302ca009436484070802001c2318bf5138e04744d94007804a1b2401980b9020a1b54110839b07421b040798007081a06241ce83e3011a06fc2c18088806710342448267080e0e6c200839d08d205e41f18bff03d6073403a817c804b022c1ba8489019a06141cd83a101321b0402e813902820bbc0198bef004902660018407073610041ce846907c61d740f58a1d130a0d2c397408b81160dd42038489073610041d080990d82311402e80f508c6063c1158be701ee1ba44e281271309063e0d384070802118c244839b07421b0402e819481eb06fc244805d000e03d40c4840d07360e741d083e317de160c11580888133000c15c8407073610041ce846907c607ac04c82c301cb0e6c1ce88d481330e741cd8407080211a41f180e513d5022e2068489030a099c04c8375080e12241cd84010742022c360805d02ca2fbc172408b880e0e6c200839d08d2063c1f1808b03d605f2070c0e106dd063e203839b08020e7423483e3031d05e6203839b08020e7423483e303d62f9c165415f80060ae41cd839d02f2057a0cacad514be100423f84d700060ae41cd898713b205e440282311035063e0f5800307361cbc3a982bb0e1d009600189c7143227644c389b313f6063c012822e806700cc0cd829c831b000c4e18a15135e2544185839882331d5c13886f88113276404489e281e70b64079403980060ae42058c05023100ce01c803312cd062600182df05c2284a07ac0f5164903ce4e080f313150616606899d024225d206cc01700a203620b3c05500a608520acc6d31385051e122821d030904ee0a3813b14b9054e22583e8829b04c41224147824e04845364143828e28d40958a5c8277047452b411582a62a2c53f81df1499044621b843518b1034e5b580d281f709bc09d40d3836e10dc088811508210256087807515a61e0404a8ae700ea2b4c14080d301f502fe029805104ba02fa096c83f177a1f4a06ec4c1088e06bc57d40d381ba034a07dc77b0f7a1e743d387b1094212a41ad82530b22062206ec44511b20372069c7910f3e1e643bc879b0602125406940dd8f6a1e4c62b87a4812b01d40878ad308ea0dd406e815b02b204b4098821b060e0254202847b09b9037614c821b060e101426e847b01ba03ec259805f02850256127824917e60252087c07514be0a140b38075021e29bc1ea814d116206cc3f5414d87aa078c1ea81950349043e1428167021e230c4818303029a24da087c28502ce043c45881c30fd5043e0b3828507aa01d40f1818d0fc1034e069810e833f0fbc1b4416780ea0a140cf8a5f123623cc25887f11622175c2bc81671025062659c818911e1070e22281b3852613942ea8af71666232a0d2c2810f41067e53587be82cf245c12987b9119d05364148495065a23bc087c35b02cd03461e980b081931594068407584de0694064810f108e21cc42d8851039e219c599857f0aca15bc43b8af100ea03ac06982b9059a201c41f800b17c202a441a8b4710d5043e064826f034a043c0a6819f1072215c0d4cb3309e6176c0c4419f834a09bc064810f029a2364420884309d22b9c214834510562d1c2e5883d038a15fa0a6c10f1092236441b410f90a620ec0d4884b10c213a4573834310c620bc249835b1672175c2b28579069a12e415c82bb078e2b2442e40c984de0694064884710ee216c428834310ce17142bf85650af201d415c835b095a16cc1d583c7159221aa064c26f0192043c41c884910ae067c599410f868e06a421e8ae90baa2bdc2e2843d15d2175457b85d70af215bc2b28347106e210c249835b0f7203ac2d9836700ea0fdc07882dd055e0f3c087814c819309bc0d280c910a620ec21a8b390bae15942bc884b10c60d6c3fd81c310b903260d2826f1076214c21e8b390bb2163c41782ff1096218c55580c910b906c60d881b30ee5074621484e909a9032619880c8839f13a41e041c58aca15e40e1c4a303f506a625484b110ad069614281e1034a09bc4228303088a2d4442c41a584de21920cfcab518c9065615a8a3683230eb42d58ae4831b111c5818c62830f112c25a83dd188e0bb461e416982d211a206fc0df13850606226820318a905fe148817e81c3000c15c80e080d70f841ef806a82e70f4c02c406985920b1c034817282fb1bec3b282790d6d05ee52f846c828b10f46314135826a05120b8c3030afa31ba0b4c44b02d2155a0b5c40708020504231410b82162c2a0b4c2fb05ee11aa0b3c345069d058e56f85d082bf0664342415d85260a3c3804157882a234a0a9ca5103b20774525414b816e052a0a6c47702d1016e255805a818311fc06040ed81da05320a8c415083602c20a6c817112d052e5f68bc4828f04a40938a2e828b0b0435582830dfd04ee5cb82810eed039e0738a71054e2a1209bc137024e04a45154137946204ac52c413584de0a14140878c82371004205831e805b00b435d827b0dd5026624484870131) (ReplayFast.packedGroup 6 0x177c00bc00b002b2e141ba81828023021400b80150022045c6344011810a17ac020803b07020e0c30785ed05222a6c54e832b002102160568377010902b6634810d0bee180c30784a9033e17b2042c03f0c0e310405f403f8bee00fc2ff84170bda02142f8403f8be617b42fb803f0bf6180c1668303154e17c201fc041007e112c5d5405782260a14137887480ab07e435b405383fe020a028c37700ad013e04a86e8808713a4573403d8326065c22c4031841202aa008c05100aa014c027803102c2005c0568c710022181c13885eb146e159c0988a47055202ac0e48042802300f4056805100aa014c027803102c2049c0908a47148a04c42b38010815b014402980af04ba293a018ca29015e293c02880530062088412e4031806200f606c8a40806302cc01e8a4300621434288804114a62ee405640b3824a047c5238133148902be01f803d1486094405780b301b229042c685130a1e00c405a8a29024a047c523814d148902d605980d9148200f452180af007e163452585190a560144027805300aa05840df8b7b1492072415280aa816702cc1168a408167088406d40af807a290c0208a5306a602b60fa8a54815702ac5488371152502ae0558a9306b20072055c377152500a6140827b0051012e180804b035a1342054cab9170a02c204cc6c7011b060c058405d80ba043a044c2210129020e13082710a9901f604a80af021d01ae0198743095a1daa033c2991881017604a80b300e9015e1b8801c8073109c0358462803b0074033803900fa1d3c26084e90e321ca405786e30e6e0d0c258874b06b6287c1128c2480730074033836d098e00e43a780570dee0a4404140578e521d2414c821b16ba1cdc359874b06b6080452f821304120a4c5434039803a019c1b68075012a085c14c8b5d037a02b40dd8b4104ca010c02b820902da00e409b81011816051a01cc0e90fd9007603e806706da007401c808900ba023404c8033068a16b427985db02fe1f7c390408d8dea236437840898e261cd43b584930e4a1d0c2568b4706b61d642e180cb09460ae416680a90ec100e600e807d00ce0db404680ab00721c3c16586fb09520a4457f403980ce0db403e80ab013210f4033836d00fa02ac1a2830116a200cc01c873f052209b4249826b15ba310c35886e10bae022439c40ab8e5e1c140508726811b01f4033876b000e1cd41b687130ece162455c8758803b01f4033836d011a001c23a8a5f00660434109844718c62c44383801d0e4d023603e806706da023405780ab006602d438286db0e221c1c1a28253098a319a05ac03300ba16b427985db1622297c10940ab85320d040578824811b01f4033836d011a1c4c38280998e2206a4381408d811a130c14c8099006602ac165872f0dce232439e85ad06b615fc50f8224815700cc180843d16a22bd4393409986821dac3b387350dda1d0c35e825306b60f9203ec075012a019c057882706ea01f2046c299158501f66388b7d171e01f41048c0b01cd022e5be80048113085c06440838e121d2437b87290e9609b41358c430d661b8c159874480fb04ec088814280f71ef4638881080cf0dcc033400180021322037c41718e9019e08780670e9a1d3c03782710ded01be03785c7154a1c6459c873680df0a0c5ac86b30e8a09fc10586e280cf043c03387330eda1da40d4872280cf043c033806f068a2d6c434873e80df01bc13886f280df1c9c1f8849b092e1b7c395828304161aba033c10f000e1cd43b585a70ada16e439a860d0c121d0c1ad8a8d01d616cc3dc8a77154203bc16e825507e5017638a88d90e4d013614982910a9900e637d843d0dee1bbc04186f4806b2b8c541403389521f3a00ccc790de5001e00d8734800b03ec06a400395be108c2ce40018032001c00182b90002288c01c80050702046a002c0030032001c0028951006a00cc0038019020626bc091805c806b001c50d80190006260c1a5803500670c2c18c8a14800b00640a580050065000600380030572019c026811b0001019e1ce839b07c600641c8838f05f605aa000c39d07360f8c2288019000e000c50d82e1000a25440268a15061602ac19b855f0aba151c58d8067000230b44c1806f020626ba033c007073a0e6c1f1800512a200640338103024626ba033c00712a204ac4c1404d809a0062002c003000e286c170847f03a200640a58349130626bc1a580c50242035c39487310e660c140024025804a1c4202ec2f50e21009615d87548033001c01280c106fe009400c800706f6030200cc007004a11fc0e88b6b000e000c15c811b073a0e6c1f18a15144600cc02e830b0032254202ec39d073603b444a8239113100960128039800e0dec512403587360e744404025804a0dfc00280351796018c033800700060ae408d89c3143603f402e8bb50072063202ec0070006260c1a5807a806b017400380030572046c50d82e1073604044cb823300fa043c01a407d80fa21f446388cb067a231202ec003000e286c02e8005080e10044c1834b0112119c0038a0d142a000c15c811b00f602d405c896d02b20cac38a4089800e286c001898306960ae408d81a100f70e7403d87050e521ccc0b1872c80f7001c06f8bb302b10176275802480670e741cd83e3000e000c50d8a2313060d2c01940358e720aec3834025944a))) (q (q (ReplayFast.packedGroup 6 0x8409a402384d6003a010c01104a2096400b805702aa009c25480210dfe1d5c022876517421d7c25a844b07ba061c1e18bbd03ee05dc2738082804309c408c8045083a1bec01082ad03ee061c41f805b09c1008625485450a8601cc55283c7006a2b6a008c10904a2021c010804d0526056c0418011002e00ec14886fd0dfe1be401186fb0fb2033c0a7403b856200fc5af40238526020c0da828d040607bc2778177099e03e2008c021009a056c043825902120944045829301060a4401186fd0df612a4226803b026a13a4214804300221bcc23186ef0df2124c1e382bb084a01c2045c2910d550136010808b00990086043828d0042020c14787010ace081c35e81f9000e02aa010c109010e0964010808b0e0202343b380070302320a046c0030e2607840038be08117021c1468c4a804300ec010876700061c4a043c08701160a345c98109025e09745858b3a8117020c1498087051a001c041821b02120994097825d1616067408a4087810e05740414087851a042412e8b0b033a04f40f6407d8012018403e86fb17c6003a03ec00904fe000c37f8a810ddd01c65e98b4a800b297c0024063812a018637186dd0dda013c0d486de80ab13640838394803f02ec00f809318ba11ac031806102a5014e10480ab0106014c02a406f97b22f1c235405d811604d2020c38500f900de05780a6806b110c096403180160252001c041000610fc0388419006a1db43b480330bb2161422b846f01060f1c1e78030806b000c0388035006e017401985d90baa1614278808700de2d3c1e3872b056209fc36f405d806617542788b4f00521aba01bc03500ba1cc201ac73508a2000c21f807108322d3c01a85cf006e0c5202ec05d169d00d620c8035169d01060018071011a0104398407f80461ae2020c0510d8e1d541cb876b09820bfc21f841905760104187807f004600cc35c85d9086e16141fe845b035a2e02020c0410aa10236001807100a20284363809f014a008c01980a30119029626382ff0832002401180330bb215542c28311010e248403f80b103ee034a04fc6c7013e060c0118291179202c204fc00b013d02860038ab90eb20b3c39a409f85222f2413586e4802b1acc011874e80071c84392809f00061c8c3928017002a1b7201bc585006d000e38c80030e4901c603883310e320cc438b85c70af6174a038c0a1066201c2050c3310e420cc439180a10dba029400ac4a9004600cc35685d70af221541e9871b09460052052c3310e490286198872506621c8c00b809f80521ab2038cb4f0e2901762e38041954a00ce019821b087a1ffc40084df01060a3409f809e806f115c220805c806710f4574809c8047028405a8041005210f4038808300662b643a5843d052612c458885d90a7206e405285350046175c2b782e70b3e062c01b8201068e09ec05c82ad01e214f205ccbf901fa03bc2e4407180e200a45c9810d028a1d2a038c02900e102d621e8543154a2ba4050c0290e7d01c613686fc8083106c10080710b462bdc2d08aa50082028459c843d013a2e4c086873709be0c0c16840a18836080403885a1154a30bc38b40418836080403880338b0a00ca014c04100520f4c02886c7014100a601481bf026900c65de875e805306fc01880b5005100c60df845109d60a5c01840b5837e11442758c4b0061010620d820100e201042d040b3818e2ef455182b705a90286050826d0df1028610080a104f61b92050c4a9087a09346208435051a1c2c56d85d90b0a248438d409d813a1b8413586f4806717640198082813b02743a082710de9027637a801704da1ac2019c033162101f61c5801c80f3025404e80950dda2b4c3e4403d812a1b7c5698bf6805f014401e802f00f2060c2408b5d012a0a6c0418735179a1cc201ec07900a21b1c01e4079802e00ba01ec0950e5500be01780850072236c03e83010a4e231a017c02f00f21eba017c085007a1244017807c807b1eac03e8301087a10541cb84c314be1f8c0d7859b0ffd00be05083d3082a0e5c21e8c650ff600bc2e085d905c203fc2c7858501220d741d3845700e200f42bb83330382186c61440af89261254248880880db041c5ef801c80631144100803080d70db400b80af012a01ac363830900fa10f426f85d515ee175c2ec84c101661ba43a587210eaa0d14181806d04be09ac1b58211035a2e2437e40b381661b740d486e2816710f426f85d70af2088c0618738815f02bc00b8094815f001c57340ad97461bda04ec70104d61bb204dc4850129025e11e809c80330064057407d80fa0db404b8019015a026c24280af812a1b7a056c26d00ea1bca04dc6af04de1e0a00cc221012a088400c409786da10d4126809b012e02541b68435049a1b7c1b6843504a609ec26e8481015a011439540ad851a0a4c5ae8b410edd025e1b68435049a025a04dc36d0d8d025e04a873080fb01f4444884d110e025c3ed8885179a00e443f4097812e297c416407d910601f4382409784de1c12042c729010a0a043d3408584de2b4c425405d878e2ef40414041954a319201cc6c706ea2ae2008c0110071009e0088026807f004404b40218022008201dc09b0023004401d8095021e01d40a48c4106ea2b0a01dc011012a043c03a805d06ea2e3a008c01100760a642f5403b807e181c135826d0bce) (ReplayFast.packedGroup 5 0x12004c009012a02b2004c009088e110c26380750e8e02cc0414009800e002c006802304da0022006c007001602145f0801700120a4401c84a915b617642c7800d08520172006c00d04da009a006c00d00ea0052006c9070b76223a005c00904d6018a004c009012a1bda004c039000e005c5f08785105e021442e800910c20804032886280131bdc3c2882f0102021442e82bb000e10a400f8a3b152e0b24626806e800f0024003800b0012006c04a80170f5d002e00480070016006c13b88508017002400d802f09d20f04004c00909d20b2c008807f001600c4006400b84de0044274800905960dd4044804f0016137420283070f16210c0c88830802313a400482cb00d610dc1ba86c7002200cc3a587550e621c4402585d880230dd404d4009802613a41ba80110012121456980951759004e00e8011801213a41ba86c7005212a405880110f12004c3b98b110bae00843bf824d188208641ff841300e60f1c0158b22804312a4014800909d2004400987731622175c2bc82530f661ee43d4401394be1e22008c4e9005200241ba86c7016212a4263829104d61dfc10b800b001a13743ca8413002600440598059047e2b6a009c00b09ba104c10b86c701620e5c254801303622b6c2ec80590122009a004c3750d8e00a40048021052200ea010c00904d60072004c3750042060c2428ad3012a0022010c3750d8e00a425480b102a2008410b817318c9008604a83750d8e00a40588bcd02f600fc1ba86c7005202c4248843d09521ddc12982a1004100fe1ba86c7005200ee02380b0805309b401d84e900520a0437d403b86ea019c01ac27b00c500ae25a83c3038e025a014c2810051009e3dd80d10f79009601287308047088403d401d802e018a008c3c7177a2c8a001c003000b014426c4003800600ac002801102160072001c00503ee018424a8ab904a2000c2238443087a00ec0414003800612a4010872f0e9206a438f400395ce2ae43a980030e1500861e98156800b2ae40088005085200ac00e804108d606ac0b44005804200140294021804210dc0e581cd00ee2b9c02f808e80432ae400881a302ea10dc26d8acf003900460848155095209440138011004607dc05e8b0b055a150c5528b9109c22b6c0418445007e00d4010403f898e02cc38e403b8fb21d6a011c0230022009c128803900860144274803b04d609b4030800b002e00fc04c404380460044013825100860184135807c808700e4005801709ae10a401d826d015200fe02286b680771be402286fa8047009c08480230042018409a803b02de02dc0e54035807604d2013c13308e900860118061042e)) (q (ReplayFast.packedGroup 4 0x440b8810d0011003e011801d00360864008801d001e00642108397001a12c41818b3901ba17540418af70b7e09a2011c01d001e00d400c400f95a60052003c0150532001c10d8014800f00540038b5d1682114402940018002003a010cb87001d007e213800f803a000c007400996d2002200ec2850506007435986b90d7a0c14358401d95a60a1400ac015003e027400e801b001a0a445c585d515ee3214008401f84e2005638086fd0952005437b83f50de5000e001810e803b000c3b4401b80061d3200cc0030d75005e0018740802b000c37f401380061d7a008c0030e45003e0018764801b000c3b6400b80061d5a004c00300c201240168aeb001d001e001845109d500165a985a88007001c5738013000a002c030800d0022002401c8007006a09ac0018015053e094c1168a6305321bf200ac061006e005c1188a7d00d22a5401284a90029000e008800700061bf456986b8802f29845f9800305920094533400d801a0014003806d17be015200ac9f9044e08c42d78a7d0b7201a45f284bc8027001401e80188023001403c400d800a01e4006800500160184020800704a6000c54c400d8016010401c8007001a2f1c0128a9e801b001c573400b800a0252004c009000a02543a7400980120014003809505320d045e04005800e) (ReplayFast.packedGroup 1 0x3002a007400b801d003600340118219000e003c005801f0012020c13480210002043400982fd0009002600e829900360d1c00684b10526)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16683 : (runProg 6 (evenMask 217) (s16683,get4 s16683 0) p16683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6627 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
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
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h30 h32 h46 h64 h78 h79 h91 h96 h106 h111 h112 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u112 (R u111 (R u79 Z2431 79) 111) 112)
  have u107 := (R u112 (R u111 (R u79 Z2434 79) 111) 112)
  have u103 := (R u112 (R u111 (R u79 Z2436 79) 111) 112)
  have u127 := (R u112 (R u111 (R u79 Z2437 79) 111) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s16683 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5311 u124 124) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1197 32),(R Z6598 u64 64),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u117 Z2738 117),(R (R Z4038 u78 78) u124 124)⟩,⟨⟨Z248,(R Z5667 u106 106),Z248,Z248⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z7604 u64 64),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,(R u121 Z2934 121),(R (R Z4638 u109 109) u124 124)⟩,⟨⟨(R u68 Z574 68),(R (R Z5813 u107 107) u127 127),(R u68 Z574 68),(R u68 Z574 68)⟩,(R u53 Z1879 53),Z3359,(R (R Z4825 u78 78) u127 127)⟩,⟨⟨(R u91 Z958 91),Z6150,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u112 (R u111 Z2489 111) 112),Z3738,(R Z5087 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5411 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1288,(R Z6686 u64 64),Z1288,Z1288⟩,(R u53 Z2760 53),Z4170⟩,⟨⟨(R u4 Z339 4),(R Z5705 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z7836 u64 64),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,(R u57 Z2956 57),(R Z4730 u127 127)⟩,⟨⟨(R u30 Z658 30),Z5858,(R u30 Z658 30),(R u30 Z658 30)⟩,Z1972,Z3471,(R (R (R Z4856 u78 78) u103 103) u124 124)⟩,⟨⟨(R u68 Z1008 68),Z6242,(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u121 (R u117 Z2551 117) 121),Z3826,(R Z5146 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5538 u103 103),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u91 Z1375 91),(R Z6900 u64 64),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u53 Z2810 53),(R Z4282 u109 109)⟩,⟨⟨Z387,(R (R (R Z5751 u103 103) u124 124) u127 127),Z387,Z387⟩,(R Z1760 u106 106),(R u57 (R u53 Z3116 53) 57),(R Z4770 u78 78)⟩,⟨⟨(R u79 Z743 79),Z5970,(R u79 Z743 79),(R u79 Z743 79)⟩,(R u112 Z2076 112),Z3613,(R (R Z4874 u78 78) u107 107)⟩,⟨⟨Z1077,Z6330,Z1077,Z1077⟩,Z2660,Z3863,Z5179⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5562 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1464,(R Z7127 u64 64),Z1464,Z1464⟩,Z2905,(R Z4502 u124 124)⟩,⟨⟨Z493,(R Z5781 u106 106),Z493,Z493⟩,(R u4 Z1833 4),(R Z3233 u64 64),(R (R Z4790 u78 78) u107 107)⟩,⟨⟨(R u65 Z840 65),Z6050,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2268 u48 48),Z3696,(R (R Z4897 u78 78) u127 127)⟩,⟨⟨Z1151,Z6442,Z1151,Z1151⟩,Z2705,(R Z3982 u78 78),(R Z5266 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5376 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1230 u96 96),Z6630,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u117 Z2745 117),(R (R Z4045 u78 78) u127 127)⟩,⟨⟨Z254,(R (R Z5671 u106 106) u127 127),Z254,Z254⟩,⟨(R u30 Z1518 30),(R Z7656 u46 46),(R u30 Z1518 30),(R u30 Z1518 30)⟩,(R u121 Z2943 121),Z4680⟩,⟨⟨(R u68 Z589 68),(R Z5826 u109 109),(R u68 Z589 68),(R u68 Z589 68)⟩,Z1924,Z3385,(R (R Z4841 u78 78) u109 109)⟩,⟨⟨(R u4 Z973 4),Z6170,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u112 Z2494 112),Z3775,Z5111⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5417 u127 127),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1296,(R Z6730 u64 64),Z1296,Z1296⟩,(R u117 Z2781 117),Z4190⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5717 u103 103) u107 107) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u32 (R u30 Z1620 30) 32),(R u57 Z3000 57),(R Z4752 u78 78)⟩,⟨⟨(R u30 Z666 30),Z5864,(R u30 Z666 30),(R u30 Z666 30)⟩,Z1976,Z3491,(R (R (R Z4860 u78 78) u106 106) u109 109)⟩,⟨⟨(R u68 Z1015 68),Z6266,(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2584,Z3830,(R Z5153 u106 106)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5542 u106 106) u107 107),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u91 Z1390 91),(R Z6958 u64 64),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u53 Z2822 53),(R Z4302 u124 124)⟩,⟨⟨(R u65 Z415 65),(R (R Z5757 u106 106) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1764 u106 106),(R u121 (R u117 Z3149 117) 121),(R (R Z4775 u78 78) u107 107)⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z5986,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,Z2138,Z3637,(R (R Z4879 u78 78) u109 109)⟩,⟨⟨Z1114,Z6350,Z1114,Z1114⟩,Z2667,Z3874,(R Z5186 u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5574 u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1499,(R Z7163 u46 46),Z1499,Z1499⟩,Z2909,(R Z4566 u106 106)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R (R Z5785 u106 106) u127 127),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,(R u4 Z1838 4),(R u112 Z3304 112),(R (R Z4796 u78 78) u124 124)⟩,⟨⟨Z885,Z6078,Z885,Z885⟩,(R (R Z2319 u46 46) u47 47),Z3713,(R (R Z4901 u78 78) u124 124)⟩,⟨⟨Z1161,(R Z6478 u46 46),Z1161,Z1161⟩,(R Z2716 u124 124),(R Z3994 u78 78),(R (R Z5277 u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5394 u109 109) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,(R Z6650 u64 64),Z1235,Z1235⟩,(R u117 Z2752 117),Z4122⟩,⟨⟨(R Z279 u78 78),(R Z5685 u109 109),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1557 32),(R Z7681 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u57 Z2948 57),Z4696⟩,⟨⟨Z619,(R (R Z5832 u109 109) u124 124),Z619,Z619⟩,(R Z1948 u46 46),Z3422,(R (R Z4846 u78 78) u124 124)⟩,⟨⟨(R u4 Z986 4),Z6206,(R u4 Z986 4),(R u4 Z986 4)⟩,(R u112 Z2499 112),Z3782,(R Z5127 u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5529 u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u30 Z1305 30),Z6781,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u117 Z2785 117),(R Z4218 u107 107)⟩,⟨⟨(R u4 Z353 4),(R (R Z5723 u103 103) u107 107),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u65 Z1689 65),(R u57 Z3011 57),(R (R Z4759 u78 78) u107 107)⟩,⟨⟨(R u79 Z734 79),(R Z5868 u127 127),(R u79 Z734 79),(R u79 Z734 79)⟩,Z2033,Z3503,(R (R (R Z4865 u78 78) u106 106) u124 124)⟩,⟨⟨(R u53 Z1032 53),Z6286,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2608,Z3837,(R (R Z5157 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5550 u106 106) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1394,(R Z7008 u64 64),Z1394,Z1394⟩,Z2859,(R Z4382 u106 106)⟩,⟨⟨Z440,(R (R (R Z5767 u106 106) u109 109) u127 127),Z440,Z440⟩,Z1788,Z3196,(R Z4780 u78 78)⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R Z6014 u46 46),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,(R Z2161 u46 46),Z3671,(R Z4889 u78 78)⟩,⟨⟨(R Z1126 u94 94),Z6378,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2672,Z3880,(R Z5192 u127 127)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5582,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z7433 u64 64),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,(R u57 Z2917 57),(R Z4584 u106 106)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5793 u107 107) u109 109) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,(R u68 Z1857 68),Z3331,(R (R Z4815 u78 78) u103 103)⟩,⟨⟨Z913,(R Z6098 u64 64),Z913,Z913⟩,(R u112 (R u111 Z2481 111) 112),Z3722,(R Z5065 u109 109)⟩,⟨⟨Z1179,Z6510,Z1179,Z1179⟩,(R u53 Z2724 53),(R (R Z4012 u78 78) u106 106),(R Z5290 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5405 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1268 121),(R Z6670 u64 64),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u53 Z2756 53),(R Z4150 u106 106)⟩,⟨⟨(R Z303 u15 15),Z5698,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R (R Z7729 u46 46) u64 64),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,(R u57 Z2952 57),Z4703⟩,⟨⟨Z653,(R (R (R Z5836 u109 109) u124 124) u127 127),Z653,Z653⟩,Z1963,Z3428,(R (R (R Z4851 u78 78) u103 103) u109 109)⟩,⟨⟨(R u68 Z999 68),Z6226,(R u68 Z999 68),(R u68 Z999 68)⟩,(R u57 (R u53 Z2518 53) 57),Z3801,(R (R Z5138 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5533 u103 103) u107 107),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1338,(R Z6828 u64 64),Z1338,Z1338⟩,(R u117 Z2789 117),Z4258⟩,⟨⟨(R u68 Z372 68),(R (R Z5746 u103 103) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1712,(R Z3073 u64 64),(R (R Z4765 u78 78) u124 124)⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z5954,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,(R u112 Z2067 112),Z3540,(R (R Z4870 u78 78) u107 107)⟩,⟨⟨(R u117 Z1064 117),Z6302,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2623,Z3859,(R (R Z5164 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5557 u107 107),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u91 Z1422 91),Z7070,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R Z2881 u64 64),(R Z4410 u124 124)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5777 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R u4 Z1825 4),(R Z3207 u94 94),(R Z4785 u78 78)⟩,⟨⟨(R u112 (R u79 Z791 79) 112),Z6034,(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,Z2242,Z3680,(R (R Z4893 u78 78) u127 127)⟩,⟨⟨Z1134,(R Z6398 u64 64),Z1134,Z1134⟩,Z2681,Z3884,(R Z5234 u127 127)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5586 u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u30 Z1509 30),(R Z7488 u64 64),(R u30 Z1509 30),(R u30 Z1509 30)⟩,(R u57 Z2929 57),(R (R Z4610 u107 107) u124 124)⟩,⟨⟨(R u4 Z561 4),(R Z5805 u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,(R u68 Z1863 68),Z3352,(R Z4820 u78 78)⟩,⟨⟨(R Z938 u27 27),Z6118,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u112 (R u111 Z2485 111) 112),Z3732,(R Z5077 u103 103)⟩,⟨⟨(R u32 Z1184 32),(R Z6529 u64 64),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u53 Z2732 53),(R Z4026 u78 78),(R Z5307 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5312 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1212,(R Z6614 u46 46),Z1212,Z1212⟩,(R u117 Z2740 117),(R (R Z4040 u78 78) u124 124)⟩,⟨⟨Z249,(R Z5668 u106 106),Z249,Z249⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z7639 u46 46),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,(R u121 Z2936 121),Z4674⟩,⟨⟨(R u68 Z583 68),(R (R Z5816 u107 107) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,(R u53 Z1885 53),Z3373,(R (R Z4838 u78 78) u103 103)⟩,⟨⟨(R u91 Z961 91),(R Z6154 u46 46),(R u91 Z961 91),(R u91 Z961 91)⟩,(R u112 (R u111 Z2490 111) 112),Z3739,(R Z5105 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5412 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1290,(R Z6694 u46 46),Z1290,Z1290⟩,(R u53 Z2761 53),Z4174⟩,⟨⟨(R u4 Z340 4),(R Z5707 u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u32 (R u30 Z1609 30) 32),(R u121 Z2977 121),(R Z4731 u127 127)⟩,⟨⟨(R u30 Z660 30),(R Z5859 u127 127),(R u30 Z660 30),(R u30 Z660 30)⟩,Z1973,Z3472,(R (R Z4857 u78 78) u103 103)⟩,⟨⟨(R u68 Z1010 68),Z6246,(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2576,Z3827,(R (R Z5147 u103 103) u127 127)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z5539 u103 103) u124 124),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u91 Z1384 91),(R Z6916 u64 64),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u53 Z2817 53),Z4290⟩,⟨⟨(R u1 Z389 1),(R (R Z5752 u103 103) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1761,(R u57 (R u53 Z3122 53) 57),(R Z4772 u78 78)⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z5974,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,(R u57 Z2086 57),Z3614,(R (R (R Z4875 u78 78) u107 107) u127 127)⟩,⟨⟨Z1088,(R Z6334 u46 46),Z1088,Z1088⟩,Z2661,Z3866,(R Z5180 u124 124)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5563 u109 109) u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1495 u94 94),(R Z7144 u64 64),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2906,(R (R Z4520 u103 103) u107 107)⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z5782 u106 106) u127 127),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,(R u4 Z1834 4),(R (R Z3234 u47 47) u64 64),(R (R Z4791 u78 78) u109 109)⟩,⟨⟨Z864,Z6054,Z864,Z864⟩,(R (R (R Z2292 u106 106) u107 107) u124 124),Z3707,(R (R Z4898 u78 78) u124 124)⟩,⟨⟨Z1153,(R Z6446 u64 64),Z1153,Z1153⟩,(R Z2713 u124 124),(R Z3984 u78 78),(R (R Z5274 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5379 u106 106) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1232 u96 96),Z6634,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u117 Z2747 117),(R (R Z4046 u78 78) u127 127)⟩,⟨⟨Z264,(R Z5675 u107 107),Z264,Z264⟩,⟨(R u30 Z1520 30),(R Z7659 u64 64),(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u121 Z2945 121),(R Z4682 u124 124)⟩,⟨⟨(R u68 Z592 68),(R (R Z5829 u109 109) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,Z1937,Z3386,(R Z4843 u78 78)⟩,⟨⟨(R u4 Z980 4),Z6174,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u112 Z2495 112),Z3776,(R Z5112 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5521 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u30 Z1299 30),Z6736,(R u30 Z1299 30),(R u30 Z1299 30)⟩,(R u117 Z2782 117),Z4198⟩,⟨⟨(R u4 Z347 4),(R (R Z5719 u103 103) u107 107),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u32 Z1623 32),(R u57 Z3001 57),(R Z4754 u78 78)⟩,⟨⟨(R u30 Z669 30),(R Z5865 u127 127),(R u30 Z669 30),(R u30 Z669 30)⟩,Z1984,Z3495,(R (R Z4862 u78 78) u106 106)⟩,⟨⟨(R u68 Z1016 68),Z6270,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2585,Z3831,(R (R Z5154 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5543 u106 106) u109 109),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u91 Z1391 91),(R Z6970 u64 64),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u117 Z2833 117),Z4306⟩,⟨⟨(R u65 Z418 65),(R (R Z5759 u106 106) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1765,Z3158,(R (R Z4776 u78 78) u109 109)⟩,⟨⟨(R u79 Z748 79),Z6002,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2151,Z3642,(R (R (R Z4880 u78 78) u109 109) u124 124)⟩,⟨⟨(R Z1123 u94 94),Z6354,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2668,Z3875,(R Z5189 u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5576 u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z7168 u46 46),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,Z2910,(R Z4574 u106 106)⟩,⟨⟨Z546,(R (R Z5786 u106 106) u124 124),Z546,Z546⟩,(R u68 Z1848 68),(R (R (R Z3312 u96 96) u124 124) u127 127),(R Z4797 u78 78)⟩,⟨⟨Z887,Z6082,Z887,Z887⟩,(R Z2320 u46 46),Z3716,(R (R (R Z4902 u78 78) u124 124) u127 127)⟩,⟨⟨Z1163,Z6486,Z1163,Z1163⟩,(R Z2717 u124 124),(R Z3996 u78 78),(R Z5283 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5395 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1242 57),Z6654,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2753,Z4126⟩,⟨⟨(R Z280 u78 78),Z5693,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u32 Z1562 32),(R (R Z7684 u46 46) u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,(R u57 Z2949 57),(R Z4698 u124 124)⟩,⟨⟨(R u79 Z637 79),(R Z5833 u109 109),(R u79 Z637 79),(R u79 Z637 79)⟩,(R Z1949 u46 46),Z3424,(R (R Z4848 u78 78) u127 127)⟩,⟨⟨(R u4 Z987 4),Z6210,(R u4 Z987 4),(R u4 Z987 4)⟩,(R u112 Z2500 112),Z3784,(R Z5129 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5530,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1328,(R Z6789 u46 46),Z1328,Z1328⟩,(R u117 Z2786 117),Z4238⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5731 u103 103) u109 109) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u65 Z1694 65),(R u57 Z3013 57),(R (R Z4760 u78 78) u109 109)⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R Z5870 u124 124) u127 127),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,Z2046,Z3505,(R (R Z4866 u78 78) u106 106)⟩,⟨⟨(R u53 Z1038 53),(R Z6290 u64 64),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2609,Z3839,(R Z5161 u107 107)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5551 u107 107) u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u32 Z1407 32),(R Z7021 u64 64),(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2865,(R Z4386 u107 107)⟩,⟨⟨Z459,(R Z5774 u106 106),Z459,Z459⟩,Z1789,Z3201,(R (R Z4781 u78 78) u124 124)⟩,⟨⟨(R u79 Z752 79),Z6022,(R u79 Z752 79),(R u79 Z752 79)⟩,Z2198,Z3674,(R Z4890 u78 78)⟩,⟨⟨(R Z1127 u94 94),Z6382,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2677,Z3881,(R Z5224 u103 103)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5583 u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u30 Z1506 30),(R Z7443 u64 64),(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R u57 Z2921 57),(R Z4598 u107 107)⟩,⟨⟨(R u4 Z555 4),(R (R Z5794 u107 107) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,(R u68 Z1859 68),Z3337,(R (R Z4816 u78 78) u106 106)⟩,⟨⟨Z914,Z6106,Z914,Z914⟩,(R u112 (R u111 Z2482 111) 112),Z3725,Z5069⟩,⟨⟨Z1180,Z6514,Z1180,Z1180⟩,(R u53 Z2725 53),(R (R Z4016 u78 78) u107 107),(R Z5302 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5406,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6674 u46 46),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u53 Z2757 53),(R Z4151 u106 106)⟩,⟨⟨(R Z330 u103 103),(R Z5699 u124 124),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨(R u79 Z1593 79),(R Z7781 u64 64),(R u79 Z1593 79),(R u79 Z1593 79)⟩,(R u57 Z2953 57),Z4714⟩,⟨⟨Z654,(R (R Z5837 u109 109) u127 127),Z654,Z654⟩,Z1965,Z3430,(R (R Z4853 u78 78) u103 103)⟩,⟨⟨(R u68 Z1002 68),(R Z6230 u64 64),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u121 (R u117 Z2538 117) 121),Z3803,(R (R Z5139 u103 103) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5534 u103 103) u109 109),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1339 u94 94),(R Z6862 u64 64),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u53 Z2807 53),Z4266⟩,⟨⟨(R u68 Z373 68),(R (R Z5747 u103 103) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,Z1729,(R Z3074 u64 64),(R Z4766 u78 78)⟩,⟨⟨(R u79 Z739 79),Z5958,(R u79 Z739 79),(R u79 Z739 79)⟩,(R u112 Z2070 112),Z3581,(R (R Z4871 u78 78) u107 107)⟩,⟨⟨(R u117 Z1067 117),Z6306,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2634,Z3860,(R Z5168 u109 109)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5558 u107 107) u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u91 Z1423 91),(R Z7078 u46 46),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R Z2883 u64 64),Z4414⟩,⟨⟨(R Z490 u106 106),(R (R Z5778 u106 106) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,(R u4 Z1827 4),(R Z3208 u94 94),(R Z4787 u78 78)⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z6038,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,Z2245,Z3689,(R Z4894 u78 78)⟩,⟨⟨Z1135,Z6406,Z1135,Z1135⟩,Z2693,Z3885,(R Z5248 u106 106)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5661 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z7511 u64 64),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,(R u121 Z2930 121),(R Z4614 u107 107)⟩,⟨⟨(R u4 Z563 4),(R (R Z5808 u107 107) u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u68 Z1864 68),Z3353,(R Z4822 u78 78)⟩,⟨⟨Z940,Z6126,Z940,Z940⟩,(R u112 (R u111 Z2486 111) 112),Z3733,(R Z5080 u109 109)⟩,⟨⟨Z1186,(R Z6530 u64 64),Z1186,Z1186⟩,(R u53 Z2735 53),(R Z4032 u78 78),Z5308⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5334,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1224,(R Z6626 u64 64),Z1224,Z1224⟩,(R u117 Z2741 117),(R Z4042 u78 78)⟩,⟨⟨Z250,(R (R Z5669 u106 106) u124 124),Z250,Z250⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z7642 u64 64),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,(R u121 Z2938 121),Z4676⟩,⟨⟨(R u68 Z586 68),(R Z5823 u109 109),(R u68 Z586 68),(R u68 Z586 68)⟩,(R u117 Z1903 117),Z3375,(R (R Z4839 u78 78) u106 106)⟩,⟨⟨Z966,Z6162,Z966,Z966⟩,(R u112 Z2491 112),Z3756,(R Z5107 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z5414 u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1291,(R (R Z6698 u46 46) u64 64),Z1291,Z1291⟩,(R u53 Z2763 53),(R Z4178 u124 124)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z5714 u103 103) u106 106) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u32 (R u30 Z1617 30) 32),(R u121 Z2979 121),(R Z4732 u127 127)⟩,⟨⟨Z663,(R (R Z5861 u124 124) u127 127),Z663,Z663⟩,Z1974,Z3488,(R (R (R Z4858 u78 78) u103 103) u127 127)⟩,⟨⟨(R u68 Z1012 68),Z6250,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2581,Z3828,(R (R Z5148 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5540 u103 103),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u91 Z1388 91),(R Z6931 u64 64),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u53 Z2820 53),Z4294⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5753 u106 106) u107 107) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1762 u106 106),(R u57 (R u53 Z3123 53) 57),(R (R Z4773 u78 78) u103 103)⟩,⟨⟨(R u79 Z745 79),Z5978,(R u79 Z745 79),(R u79 Z745 79)⟩,(R u57 Z2089 57),Z3616,(R (R Z4877 u78 78) u109 109)⟩,⟨⟨Z1099,Z6342,Z1099,Z1099⟩,Z2665,Z3868,(R Z5182 u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5564 u109 109),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1496 u94 94),Z7150,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2907,(R Z4538 u103 103)⟩,⟨⟨(R Z515 u15 15),(R (R Z5783 u106 106) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,(R u4 Z1836 4),(R (R Z3235 u47 47) u64 64),(R Z4793 u78 78)⟩,⟨⟨Z871,Z6058,Z871,Z871⟩,(R (R Z2316 u46 46) u47 47),Z3710,(R Z4899 u78 78)⟩,⟨⟨Z1158,Z6450,Z1158,Z1158⟩,(R Z2714 u124 124),(R Z3986 u78 78),(R Z5275 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5381 u106 106) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1233 u96 96),(R Z6638 u46 46),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u117 Z2748 117),(R (R Z4047 u78 78) u127 127)⟩,⟨⟨(R Z275 u78 78),(R Z5678 u107 107),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1553,(R Z7663 u46 46),Z1553,Z1553⟩,Z2946,Z4686⟩,⟨⟨Z599,(R Z5830 u109 109),Z599,Z599⟩,(R Z1945 u46 46),Z3412,(R Z4844 u78 78)⟩,⟨⟨(R u4 Z982 4),Z6178,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u112 Z2496 112),Z3778,Z5113⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z5522 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u30 Z1300 30),(R Z6744 u46 46),(R u30 Z1300 30),(R u30 Z1300 30)⟩,(R u117 Z2783 117),Z4206⟩,⟨⟨(R u4 Z351 4),(R (R Z5720 u103 103) u107 107),(R u4 Z351 4),(R u4 Z351 4)⟩,(R (R u32 Z1631 32) u64 64),(R u57 Z3002 57),(R (R Z4757 u78 78) u103 103)⟩,⟨⟨(R u79 Z732 79),(R Z5866 u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,Z2000,Z3498,(R (R Z4863 u78 78) u106 106)⟩,⟨⟨Z1023,Z6274,Z1023,Z1023⟩,Z2602,Z3833,(R Z5155 u106 106)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5548 u106 106) u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u91 Z1392 91),(R Z6981 u64 64),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u117 Z2836 117),(R Z4310 u127 127)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1782,(R (R Z3179 u46 46) u64 64),(R Z4778 u78 78)⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z6006,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,(R Z2157 u46 46),Z3647,(R (R Z4881 u78 78) u109 109)⟩,⟨⟨(R Z1124 u94 94),Z6358,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2670,Z3876,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z5580 u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z7306 u64 64),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,Z2911,(R (R Z4578 u106 106) u124 124)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5787 u106 106) u124 124) u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u68 Z1851 68),Z3319,(R (R Z4798 u78 78) u127 127)⟩,⟨⟨Z905,(R Z6086 u46 46),Z905,Z905⟩,(R u112 Z2388 112),Z3718,(R (R Z4903 u78 78) u127 127)⟩,⟨⟨Z1176,(R Z6490 u64 64),Z1176,Z1176⟩,(R Z2718 u124 124),(R (R Z4008 u78 78) u103 103),(R Z5288 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5403,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 Z1254 57),(R Z6658 u46 46),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u53 Z2754 53),Z4134⟩,⟨⟨Z291,Z5694,Z291,Z291⟩,⟨Z1568,(R Z7711 u64 64),Z1568,Z1568⟩,(R u57 Z2950 57),Z4701⟩,⟨⟨(R u79 Z639 79),(R (R Z5834 u109 109) u127 127),(R u79 Z639 79),(R u79 Z639 79)⟩,Z1954,Z3425,(R (R (R Z4849 u78 78) u103 103) u106 106)⟩,⟨⟨(R u4 Z989 4),Z6214,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u112 Z2506 112),Z3787,Z5134⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5531 u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1336 u94 94),(R Z6792 u64 64),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u117 Z2787 117),(R Z4242 u124 124)⟩,⟨⟨(R u68 Z366 68),(R (R Z5740 u103 103) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u65 Z1698 65),(R u121 (R u91 Z3040 91) 121),(R Z4762 u78 78)⟩,⟨⟨(R u79 Z736 79),(R Z5871 u127 127),(R u79 Z736 79),(R u79 Z736 79)⟩,(R Z2052 u48 48),Z3531,(R (R (R Z4867 u78 78) u106 106) u127 127)⟩,⟨⟨(R u117 Z1053 117),Z6294,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2610,Z3854,(R (R Z5162 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5554 u107 107),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u32 Z1412 32),(R Z7030 u64 64),(R u32 Z1412 32),(R u32 Z1412 32)⟩,Z2878,Z4398⟩,⟨⟨Z461,(R Z5775 u106 106),Z461,Z461⟩,(R (R Z1813 u103 103) u107 107),Z3205,(R Z4782 u78 78)⟩,⟨⟨Z758,(R Z6026 u64 64),Z758,Z758⟩,(R Z2210 u47 47),Z3675,(R (R Z4891 u78 78) u124 124)⟩,⟨⟨(R Z1128 u94 94),(R Z6386 u46 46),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2678,Z3882,(R Z5227 u109 109)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5584 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u30 Z1507 30),(R Z7467 u64 64),(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R u57 Z2926 57),(R Z4604 u107 107)⟩,⟨⟨(R u4 Z557 4),(R Z5802 u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,(R u68 Z1860 68),Z3341,(R (R Z4817 u78 78) u107 107)⟩,⟨⟨Z916,Z6110,Z916,Z916⟩,(R u112 (R u111 Z2483 111) 112),Z3726,(R Z5072 u127 127)⟩,⟨⟨Z1181,(R Z6518 u46 46),Z1181,Z1181⟩,(R u53 Z2728 53),(R (R Z4018 u78 78) u109 109),Z5305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5408,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1279 121),Z6682,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u53 Z2758 53),(R Z4158 u109 109)⟩,⟨⟨Z334,Z5700,Z334,Z334⟩,⟨(R u91 (R u79 Z1596 79) 91),(R Z7786 u64 64),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,(R u57 Z2954 57),(R Z4722 u124 124)⟩,⟨⟨(R u30 Z655 30),(R Z5854 u124 124),(R u30 Z655 30),(R u30 Z655 30)⟩,Z1968,Z3469,(R (R Z4854 u78 78) u103 103)⟩,⟨⟨(R u68 Z1004 68),Z6234,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u121 (R u117 Z2544 117) 121),Z3806,(R (R Z5140 u103 103) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5536 u103 103),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z1372 91),(R Z6874 u46 46),(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u53 Z2808 53),(R Z4274 u106 106)⟩,⟨⟨(R u68 Z377 68),(R (R Z5749 u103 103) u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,Z1734,(R Z3075 u64 64),(R (R Z4767 u78 78) u127 127)⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z5962,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,(R u112 Z2071 112),Z3585,(R (R Z4872 u78 78) u107 107)⟩,⟨⟨(R u117 Z1069 117),Z6322,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2635,Z3861,(R (R Z5169 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5560 u109 109),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z7081 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2903,(R Z4418 u127 127)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z5779 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u4 Z1828 4),(R Z3209 u94 94),(R (R Z4788 u78 78) u103 103)⟩,⟨⟨(R u1 Z814 1),Z6042,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2264 u48 48),Z3690,(R (R Z4895 u78 78) u124 124)⟩,⟨⟨Z1137,Z6422,Z1137,Z1137⟩,Z2698,(R Z3978 u78 78),Z5256⟩⟩,⟨⟨⟨Z225,(R (R Z5663 u106 106) u107 107),Z225,Z225⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z7521 u64 64),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,(R u121 Z2931 121),(R Z4626 u109 109)⟩,⟨⟨(R u4 Z564 4),(R Z5809 u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1871,Z3355,(R (R Z4823 u78 78) u124 124)⟩,⟨⟨(R Z941 u27 27),Z6142,(R Z941 u27 27),(R Z941 u27 27)⟩,(R u112 (R u111 Z2487 111) 112),Z3735,Z5082⟩,⟨⟨(R u32 Z1190 32),Z6578,(R u32 Z1190 32),(R u32 Z1190 32)⟩,(R u53 Z2736 53),(R Z4034 u78 78),(R Z5309 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5339 u127 127),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1229 u96 96),(R Z6627 u64 64),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u117 Z2742 117),(R Z4044 u78 78)⟩,⟨⟨Z251,(R Z5670 u106 106),Z251,Z251⟩,⟨(R u30 Z1517 30),Z7655,(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R u121 Z2942 121),Z4678⟩,⟨⟨(R u68 Z587 68),(R Z5824 u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u117 Z1907 117),Z3382,(R (R Z4840 u78 78) u107 107)⟩,⟨⟨Z970,(R Z6166 u64 64),Z970,Z970⟩,(R u112 Z2493 112),Z3763,Z5109⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5416 u124 124) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u30 Z1294 30),(R Z6710 u64 64),(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R u117 Z2780 117),Z4182⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5716 u103 103) u106 106) u127 127),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u32 (R u30 Z1618 30) 32),(R u121 Z2981 121),(R Z4751 u78 78)⟩,⟨⟨(R u30 Z664 30),(R Z5862 u127 127),(R u30 Z664 30),(R u30 Z664 30)⟩,Z1975,Z3489,(R (R (R Z4859 u78 78) u106 106) u107 107)⟩,⟨⟨(R u68 Z1013 68),Z6258,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2582,Z3829,(R (R Z5149 u106 106) u109 109)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z5541 u103 103) u127 127),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u91 Z1389 91),(R Z6945 u64 64),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u53 Z2821 53),Z4298⟩,⟨⟨(R u1 Z398 1),(R (R Z5755 u106 106) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1763 u106 106),(R u121 (R u117 Z3136 117) 121),(R (R Z4774 u78 78) u106 106)⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z5982,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,(R u57 Z2095 57),Z3635,(R (R Z4878 u78 78) u109 109)⟩,⟨⟨Z1105,(R Z6346 u64 64),Z1105,Z1105⟩,Z2666,Z3873,Z5183⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5565 u109 109) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1498 u94 94),(R Z7151 u64 64),(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2908,(R (R Z4542 u103 103) u124 124)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z5784 u106 106),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,(R u4 Z1837 4),(R Z3237 u47 47),(R Z4795 u78 78)⟩,⟨⟨Z882,Z6074,Z882,Z882⟩,(R (R Z2318 u46 46) u47 47),Z3712,(R (R Z4900 u78 78) u127 127)⟩,⟨⟨Z1160,Z6470,Z1160,Z1160⟩,Z2715,(R Z3988 u78 78),(R (R Z5276 u106 106) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5389 u107 107) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1234 u96 96),Z6646,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u117 Z2751 117),(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R Z276 u78 78),(R Z5683 u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 Z1555 32),(R Z7666 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u57 Z2947 57),Z4694⟩,⟨⟨Z606,(R (R Z5831 u109 109) u127 127),Z606,Z606⟩,Z1947,Z3413,(R Z4845 u78 78)⟩,⟨⟨(R u4 Z984 4),Z6182,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u112 Z2498 112),Z3780,(R Z5114 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5524 u109 109),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1302,(R Z6747 u64 64),Z1302,Z1302⟩,(R u117 Z2784 117),(R Z4214 u106 106)⟩,⟨⟨(R u4 Z352 4),(R (R (R Z5722 u103 103) u107 107) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u1 Z1663 1),(R u57 Z3010 57),(R (R Z4758 u78 78) u106 106)⟩,⟨⟨(R u79 Z733 79),(R (R Z5867 u124 124) u127 127),(R u79 Z733 79),(R u79 Z733 79)⟩,Z2030,Z3500,(R (R Z4864 u78 78) u106 106)⟩,⟨⟨(R u53 Z1027 53),(R Z6278 u46 46),(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2607,Z3835,(R (R Z5156 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5549 u106 106),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u91 Z1393 91),(R Z6991 u64 64),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u117 Z2845 117),Z4374⟩,⟨⟨Z436,(R (R Z5766 u106 106) u109 109),Z436,Z436⟩,Z1787,Z3195,(R Z4779 u78 78)⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z6010,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,(R Z2159 u46 46),Z3651,(R (R (R Z4882 u78 78) u109 109) u127 127)⟩,⟨⟨Z1125,Z6374,Z1125,Z1125⟩,Z2671,Z3877,(R (R Z5191 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5581 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 (R u30 Z1503 30) 32),Z7426,(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,(R u57 Z2914 57),(R Z4582 u106 106)⟩,⟨⟨(R u4 Z551 4),(R (R Z5788 u106 106) u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,(R u68 Z1854 68),Z3327,(R Z4814 u78 78)⟩,⟨⟨Z908,Z6094,Z908,Z908⟩,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3719,(R Z5063 u106 106)⟩,⟨⟨Z1177,Z6506,Z1177,Z1177⟩,(R u53 Z2721 53),(R (R Z4010 u78 78) u106 106),(R (R Z5289 u109 109) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5404,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6666,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R u53 Z2755 53),(R Z4146 u103 103)⟩,⟨⟨(R Z302 u15 15),(R Z5695 u124 124),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u91 Z1590 91),(R Z7726 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2951 57),Z4702⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5835 u109 109) u124 124),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z1961,Z3427,(R (R (R Z4850 u78 78) u103 103) u107 107)⟩,⟨⟨(R u4 Z990 4),(R Z6218 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,(R u57 (R u53 Z2512 53) 57),Z3789,(R Z5137 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5532 u103 103) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1337 u94 94),Z6821,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u117 Z2788 117),Z4246⟩,⟨⟨(R u68 Z371 68),(R Z5741 u103 103),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u65 Z1700 65),Z3072,(R Z4764 u78 78)⟩,⟨⟨(R u79 Z737 79),(R (R Z5872 u124 124) u127 127),(R u79 Z737 79),(R u79 Z737 79)⟩,(R Z2056 u48 48),Z3536,(R (R (R Z4868 u78 78) u107 107) u109 109)⟩,⟨⟨(R u117 Z1058 117),Z6298,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2611,Z3858,(R Z5163 u107 107)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5556 u107 107) u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1418 u27 27),(R Z7067 u64 64),(R Z1418 u27 27),(R Z1418 u27 27)⟩,(R Z2880 u64 64),Z4406⟩,⟨⟨Z462,(R (R Z5776 u106 106) u124 124),Z462,Z462⟩,(R Z1814 u103 103),(R Z3206 u94 94),(R (R Z4783 u78 78) u127 127)⟩,⟨⟨(R (R Z780 u15 15) u48 48),Z6030,(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,(R Z2212 u47 47),Z3677,(R Z4892 u78 78)⟩,⟨⟨Z1129,Z6394,Z1129,Z1129⟩,Z2680,Z3883,Z5233⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5585 u124 124) u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u30 Z1508 30),(R Z7482 u64 64),(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R u57 Z2928 57),(R Z4608 u107 107)⟩,⟨⟨(R u4 Z560 4),(R (R Z5804 u107 107) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,(R u68 Z1862 68),Z3351,(R (R Z4818 u78 78) u109 109)⟩,⟨⟨Z917,Z6114,Z917,Z917⟩,(R u112 (R u111 Z2484 111) 112),Z3729,Z5074⟩,⟨⟨Z1182,Z6526,Z1182,Z1182⟩,(R u53 Z2731 53),(R (R Z4020 u78 78) u109 109),(R Z5306 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5409 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1280 121),(R Z6685 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u53 Z2759 53),Z4166⟩,⟨⟨(R u4 Z335 4),Z5703,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R (R Z7814 u46 46) u64 64),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,(R u57 Z2955 57),(R Z4729 u127 127)⟩,⟨⟨Z657,(R Z5856 u127 127),Z657,Z657⟩,Z1971,Z3470,(R (R Z4855 u78 78) u103 103)⟩,⟨⟨(R u68 Z1006 68),Z6238,(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u121 (R u117 Z2550 117) 121),Z3823,(R (R Z5145 u103 103) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5537 u103 103),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z1373 91),(R Z6877 u64 64),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u53 Z2809 53),(R Z4278 u107 107)⟩,⟨⟨(R u68 Z379 68),(R (R Z5750 u103 103) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1736,(R u57 (R u53 Z3110 53) 57),(R Z4768 u78 78)⟩,⟨⟨(R u79 Z742 79),Z5966,(R u79 Z742 79),(R u79 Z742 79)⟩,(R u112 Z2073 112),Z3587,(R (R (R Z4873 u78 78) u107 107) u124 124)⟩,⟨⟨Z1076,Z6326,Z1076,Z1076⟩,Z2636,Z3862,(R Z5170 u109 109)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5561 u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1447,(R Z7114 u46 46),Z1447,Z1447⟩,Z2904,Z4498⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z5780 u106 106) u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R u4 Z1831 4),(R (R Z3232 u47 47) u64 64),(R (R Z4789 u78 78) u106 106)⟩,⟨⟨(R u1 Z817 1),Z6046,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2267 u48 48),Z3691,(R Z4896 u78 78)⟩,⟨⟨Z1146,(R Z6434 u46 46),Z1146,Z1146⟩,Z2704,(R Z3980 u78 78),(R (R Z5265 u103 103) u124 124)⟩⟩,⟨⟨⟨Z228,(R Z5666 u106 106),Z228,Z228⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z7577 u64 64),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,(R u121 Z2932 121),(R Z4634 u109 109)⟩,⟨⟨(R u4 Z566 4),(R (R Z5811 u107 107) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,(R u53 Z1874 53),Z3357,(R Z4824 u78 78)⟩,⟨⟨(R u91 Z954 91),Z6146,(R u91 Z954 91),(R u91 Z954 91)⟩,(R u112 (R u111 Z2488 111) 112),Z3737,Z5084⟩,⟨⟨(R u32 Z1191 32),Z6594,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u117 Z2737 117),(R Z4036 u78 78),(R Z5310 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16683 ok16683)
