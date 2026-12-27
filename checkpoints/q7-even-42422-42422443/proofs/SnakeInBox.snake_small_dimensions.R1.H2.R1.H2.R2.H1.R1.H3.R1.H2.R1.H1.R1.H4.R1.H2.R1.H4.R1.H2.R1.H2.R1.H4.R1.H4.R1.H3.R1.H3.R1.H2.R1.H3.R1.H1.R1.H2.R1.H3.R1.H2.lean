import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s35527 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16712081633) (lf 1022431477239513148) (lf 90117)) (node (lf 127005338427555) (lf 1080959577006932014) (lf 8191201142220318539824) (lf 127005338427555)) (node (lf 17114325179) (lf 138553901154406) (lf 17114325179) (lf 17114325179)) (node (lf 6510288977) (lf 8855446073854818779212) (lf 6510288977) (lf 6510288977))) (node (node (lf 1646745) (lf 3457327) (lf 8560172032700990390284) (lf 1646745)) (node (lf 6936768500368374268044) (lf 1008918475643289676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416069) (lf 9298276000423524368428) (lf 5436416069) (lf 5436416069)) (node (lf 1117024664621465800) (lf 1117012562409193562) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 3422724115) (lf 3539301) (lf 8560136008302017871892) (lf 3422724115)) (node (lf 12282388643) (lf 1117019160485757030) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461164236816) (lf 981883680853704756) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 846754801915494414) (lf 1974385) (lf 1974385))) (node (node (lf 10805797005) (lf 1089614) (lf 7969822190140798730272) (lf 10805797005)) (node (lf 11511308765289616048152) (lf 123157516910646) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8120901657) (lf 9298239977124063477814) (lf 8120901657) (lf 8120901657)) (node (lf 7986798679) (lf 1022424878290599968) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597575) (lf 3260681) (lf 1022435875822960708) (lf 1597575)) (node (lf 3825606697) (lf 1008905279020367879) (lf 7969876246530466807864) (lf 3825606697)) (node (lf 1564833) (lf 8264952087519248678956) (lf 1564833) (lf 1564833)) (node (lf 1859683) (lf 9298276018015710412876) (lf 1859683) (lf 1859683))) (node (node (lf 13624369291) (lf 3277113) (lf 7305631307199385174030) (lf 13624369291)) (node (lf 91277957880799342247591950) (lf 126452897726542) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1663051) (lf 918829988206706734) (lf 1663051) (lf 1663051)) (node (lf 1958125) (lf 9298194964217533874272) (lf 1958125) (lf 1958125))) (node (node (lf 10268876947) (lf 3539307) (lf 7969714098252183502870) (lf 10268876947)) (node (lf 101716973740197) (lf 1144052852273938437) (lf 101716973740197) (lf 101716973740197)) (node (lf 745555) (lf 9371954894725486215220) (lf 745555) (lf 745555)) (node (lf 8892402629997261095088) (lf 1022413882368851988) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 158331889188880) (lf 15436144742) (lf 8560181050895361425440) (lf 158331889188880)) (node (lf 34638576115739) (lf 138550948364346) (lf 34638576115739) (lf 34638576115739)) (node (lf 6107586587) (lf 1144016568389845050) (lf 6107586587) (lf 6107586587)) (node (lf 13872496543863466164280) (lf 1022424878559035428) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1105927) (lf 3227925) (lf 7674485122781442850828) (lf 1105927)) (node (lf 3959791659) (lf 100064484245558) (lf 8191246185913173721150) (lf 3959791659)) (node (lf 14161600707) (lf 9371864818334892130348) (lf 14161600707) (lf 14161600707)) (node (lf 108203214755541699262988326) (lf 126450683117646) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9961593089371192508422) (lf 3178821) (lf 8560289127390813863950) (lf 9961593089371192508422)) (node (lf 8781505959783715618958) (lf 1117012563415990362) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082885) (lf 1008901980754280494) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389533805) (lf 9372063008604333998182) (lf 8389533805) (lf 8389533805))) (node (node (lf 1253401) (lf 3449251) (lf 8191201127926667378710) (lf 1253401)) (node (lf 31339772796967) (lf 139649520484396) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973254165) (lf 9371783759039157452854) (lf 5973254165) (lf 5973254165)) (node (lf 2023635) (lf 846759199962005526) (lf 2023635) (lf 2023635))) (node (node (lf 11476967587) (lf 810742499852582956) (lf 7010609514903689986084) (lf 11476967587)) (node (lf 68723570860085) (lf 15435874382) (lf 68723570860085) (lf 68723570860085)) (node (lf 745549) (lf 9150593969139103825978) (lf 745549) (lf 745549)) (node (lf 136904835801273) (lf 1022431475763118118) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 335897) (lf 3178789) (lf 7674584201973245181964) (lf 335897)) (node (lf 33538393350187) (lf 1144014369366392839) (lf 8560226107782356140102) (lf 33538393350187)) (node (lf 98530627489893313900199942) (lf 9371927868729675431980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 1135024762163855446) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5436088337) (lf 3342673) (lf 8560027921910960783380) (lf 5436088337)) (node (lf 16174686383) (lf 126452763508836) (lf 16174686383) (lf 16174686383)) (node (lf 52232238784527) (lf 8264961099116549947444) (lf 52232238784527) (lf 52232238784527)) (node (lf 8523751535) (lf 1022420478901846028) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393365) (lf 3539327) (lf 6789149504627947126816) (lf 12416393365)) (node (lf 135802505322647) (lf 102266661453876) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415255) (lf 981884781036519478) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566517) (lf 1022424877887946778) (lf 8389566517) (lf 8389566517))) (node (node (lf 6641602578041397330052) (lf 1116987274648551468) (lf 8191183122324250886182) (lf 6641602578041397330052)) (node (lf 16980091061) (lf 136354072559706) (lf 16980091061) (lf 16980091061)) (node (lf 69825364451407) (lf 1135019264605536332) (lf 69825364451407) (lf 69825364451407)) (node (lf 14093884496544902529086) (lf 1022421581366280248) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 155659) (lf 1144052860462170336) (lf 1130525564877914172) (lf 155659)) (node (lf 8486285992611741450374) (lf 1144009971319816197) (lf 7674728336952530599984) (lf 8486285992611741450374)) (node (lf 105015911309487) (lf 139654083887216) (lf 105015911309487) (lf 105015911309487)) (node (lf 12986944728738332016672) (lf 1035940071327170636) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1006739467) (lf 3244337) (lf 8191291194421656813580) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 1035940073541779532) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047094345) (lf 810743597149618222) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579047833768) (lf 9298194960918998990938) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10403094675) (lf 3457383) (lf 7969885233938512265236) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 1144040758115811430) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556881) (lf 1116991671688085556) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510795824) (lf 1022425976594284558) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12684845197) (lf 14362402902) (lf 7969840204539308245024) (lf 12684845197)) (node (lf 136901614297269) (lf 136351656640566) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930391) (lf 918836583800078394) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712130791) (lf 1130517866417356832) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335443) (lf 3195149) (lf 1022435875957178438) (lf 1335443)) (node (lf 11879653543) (lf 1035926877187244039) (lf 8560262128882793775160) (lf 11879653543)) (node (lf 1548449) (lf 9297969755648862617644) (lf 1548449) (lf 1548449)) (node (lf 811043) (lf 1008923970718318670) (lf 811043) (lf 811043))) (node (node (lf 81000834017446539126980612) (lf 3391803) (lf 7674593210272011567118) (lf 81000834017446539126980612)) (node (lf 97318524510351) (lf 981902375571374166) (lf 97318524510351) (lf 97318524510351)) (node (lf 99739700883462732043010058) (lf 1035923578652573742) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941675) (lf 9372081019704308629600) (lf 1941675) (lf 1941675))) (node (node (lf 1237015) (lf 3441009) (lf 6936723451720333836310) (lf 1237015)) (node (lf 134702591025317) (lf 95669054717996) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698602707) (lf 1144013269855141940) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 1022421578950361108) (lf 974899) (lf 974899))) (node (node (lf 1297089471455625232) (lf 16643981317) (lf 8191327234213792120864) (lf 1297089471455625232)) (node (lf 94905178124558541550600218) (lf 119860458373196) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825607806998102042) (lf 9150548933142830039098) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 13872496542763149099064) (lf 1022435873675477028) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 581639) (lf 3211543) (lf 5903633720499123699724) (lf 581639)) (node (lf 11745468587) (lf 1008906381015384118) (lf 8560262132181328658494) (lf 11745468587)) (node (lf 6778626117) (lf 1035922479140945964) (lf 6778626117) (lf 6778626117)) (node (lf 135805324288167) (lf 1135039055815114830) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 79174434898054) (lf 3342661) (lf 6493974571253223391252) (lf 79174434898054)) (node (lf 62125695688745) (lf 123154362826848) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912724033677) (lf 1080959575597547566) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 138001326563388) (lf 7315693645) (lf 7315693645))) (node (node (lf 5972893719) (lf 3219847) (lf 7674737329858134196246) (lf 5972893719)) (node (lf 31339772698647) (lf 112161863598126) (lf 31339772698647) (lf 31339772698647)) (node (lf 52232775721031) (lf 8486421108292781178934) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 1022431474689376278) (lf 2056371) (lf 2056371))) (node (node (lf 12013887651) (lf 918828890909671468) (lf 8191201135623248773156) (lf 12013887651)) (node (lf 1423205656064065580) (lf 17046683726) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1024097) (lf 1080966172667314234) (lf 1024097) (lf 1024097)) (node (lf 1007707) (lf 1044959919260631078) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1187975) (lf 3309861) (lf 7674638245168773726220) (lf 1187975)) (node (lf 33538124849165) (lf 981886982274367546) (lf 8560262142076933308496) (lf 33538124849165)) (node (lf 127008023060679) (lf 9150593961442522431532) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454227497) (lf 9371981935014948159574) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879456911) (lf 3473751) (lf 8191147083631627206676) (lf 11879456911)) (node (lf 16174686377) (lf 131950455947364) (lf 16174686377) (lf 16174686377)) (node (lf 100949364644900102929465358) (lf 8264979113515059462196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449927759) (lf 1022431474018287628) (lf 7449927759) (lf 7449927759))) (node (node (lf 14564139161) (lf 11543814188) (lf 6789194540624220913696) (lf 14564139161)) (node (lf 9076653869361651925142) (lf 119858847760436) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 1008906378800791606) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980582645) (lf 1130525562596212762) (lf 16980582645) (lf 16980582645))) (node (node (lf 810742502202318980) (lf 810743599364210734) (lf 8560136018197622521894) (lf 810742502202318980)) (node (lf 12685058221) (lf 126458870415456) (lf 12685058221) (lf 12685058221)) (node (lf 140202699612375) (lf 8486466156383682871372) (lf 140202699612375) (lf 140202699612375)) (node (lf 9408965512754617893054) (lf 1022431476971077688) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260675) (lf 936853182742134846) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 819754097153851444) (lf 8191291214212866113584) (lf 1384489)) (node (lf 12819341489) (lf 6715398563727063498796) (lf 12819341489) (lf 12819341489)) (node (lf 15101321425) (lf 1144026463994675276) (lf 15101321425) (lf 15101321425))) (node (node (lf 9597722763) (lf 3473717) (lf 7674512145478718750734) (lf 9597722763)) (node (lf 26941189349391) (lf 1135019265209892940) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564270279) (lf 6863008546213539004462) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 9298276025712291807322) (lf 892971) (lf 892971))) (node (node (lf 12013723795) (lf 3228009) (lf 8560289130689348747284) (lf 12013723795)) (node (lf 31339638579221) (lf 1135039056553410672) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080987069898653896) (lf 8265123228703135580212) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507191877809) (lf 1022439170734014478) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12684796045) (lf 15033475168) (lf 7969849211738563002400) (lf 12684796045)) (node (lf 12416622761) (lf 12482887738) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867454570696) (lf 8855355991966666555450) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17114783959) (lf 1130525562998865952) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 106501) (lf 3162383) (lf 1130525566220091472) (lf 106501)) (node (lf 12416524453) (lf 1135006071204577332) (lf 8560172059089269456956) (lf 12416524453)) (node (lf 1450145) (lf 9371765739143089799212) (lf 1450145) (lf 1450145)) (node (lf 57731139018789) (lf 119853479051342) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552835723) (lf 3178813) (lf 7674692289463813898254) (lf 112711552835723)) (node (lf 105015240155279) (lf 1135024762902249558) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698504387) (lf 8855401021365870575662) (lf 14698504387) (lf 14698504387)) (node (lf 1958059) (lf 1135039055815114852) (lf 1958059) (lf 1958059))) (node (node (lf 10256777044238889312262) (lf 3391859) (lf 8560081966206000955414) (lf 10256777044238889312262)) (node (lf 6936804533563976614036) (lf 112161729380396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14698569875) (lf 9150666023434607001652) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 1022431474555158548) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1319057) (lf 16912449541) (lf 8191147092427720228900) (lf 1319057)) (node (lf 105015911211163) (lf 131955086458956) (lf 105015911211163) (lf 105015911211163)) (node (lf 1126021967331868874) (lf 981886980059775034) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 136905775325369) (lf 1022413883576811558) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1630343) (lf 3326231) (lf 6789122472035066576908) (lf 1630343)) (node (lf 11745452195) (lf 1035927978779656246) (lf 8191246189211708604484) (lf 11745452195)) (node (lf 109964384813188) (lf 8265105209906579554348) (lf 109964384813188) (lf 109964384813188)) (node (lf 8781695141208057757862) (lf 9298140915524447191126) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1140973581) (lf 3293511) (lf 7674566191972782178324) (lf 1140973581)) (node (lf 91882494582086001678942224) (lf 1080987064797626464) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8707800064226900869260) (lf 9150620984139798331438) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 1022399588180606988) (lf 7315497005) (lf 7315497005))) (node (node (lf 3825475609) (lf 3441021) (lf 8560289131788860375062) (lf 3825475609)) (node (lf 101717107957911) (lf 123156980039726) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 981884780365332534) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056518695862450) (lf 1130525562327777302) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 55528894341157) (lf 1008900883457245228) (lf 8560172045895129923620) (lf 55528894341157)) (node (lf 16980091067) (lf 131955757547606) (lf 16980091067) (lf 16980091067)) (node (lf 53332690034775) (lf 9298239979323086733370) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056411) (lf 1022424879364341808) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1187973) (lf 3260711) (lf 8560117989505461846028) (lf 1187973)) (node (lf 97318390292645) (lf 1080966174076698682) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466154191170060422) (lf 1080958476085919788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 9372081014206750490710) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14026940557) (lf 3391835) (lf 7674674278363839266836) (lf 14026940557)) (node (lf 3691421747) (lf 138547525812324) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434569) (lf 9297996781644673400884) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449731119) (lf 1044959917515800588) (lf 7449731119) (lf 7449731119))) (node (node (lf 14698111123) (lf 12080685108) (lf 7674638256163890004000) (lf 14698111123)) (node (lf 1515577) (lf 136351522422836) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 9371954895824997842998) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 792721501991600160) (lf 2023543) (lf 2023543))) (node (node (lf 56628540203047) (lf 918829990555516974) (lf 6936804530807277813808) (lf 56628540203047)) (node (lf 1564735) (lf 139653010145376) (lf 1564735) (lf 1564735)) (node (lf 139653010940122) (lf 981896875664425036) (lf 139653010940122) (lf 139653010940122)) (node (lf 17114734817) (lf 1044959920468590648) (lf 17114734817) (lf 17114734817))))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1130525565012131902) (lf 1597573)) (node (lf 7046766631) (lf 963869285229969460) (lf 7674692312553558081592) (lf 7046766631)) (node (lf 12819308705) (lf 7527082324569524437036) (lf 12819308705) (lf 12819308705)) (node (lf 123709622460577) (lf 9371981929517390020684) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10403045515) (lf 3522871) (lf 7305586271203111387150) (lf 10403045515)) (node (lf 34637904994319) (lf 117656804573262) (lf 34637904994319) (lf 34637904994319)) (node (lf 15638012101) (lf 837765193437495342) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 1080987063388242016) (lf 811051) (lf 811051))) (node (node (lf 7748434236364146507923) (lf 3359083) (lf 6789122477532624715798) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 1135043454599921784) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080987069898621072) (lf 1008905279289163828) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16175145169) (lf 1022401787740766228) (lf 16175145169) (lf 16175145169))) (node (node (lf 103364831690892) (lf 1089636) (lf 8191237162221244547104) (lf 103364831690892)) (node (lf 1531963) (lf 12483067962) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843141784) (lf 981886979388588090) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16577650871) (lf 1022418281489170468) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1155205) (lf 3293455) (lf 1044959922616074328) (lf 1155205)) (node (lf 15637881001) (lf 1144013270459334708) (lf 8191327249606954909756) (lf 15637881001)) (node (lf 13356277955) (lf 8265060173910305767468) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 1144034160575987790) (lf 1892455) (lf 1892455))) (node (node (lf 7527046280383705464964) (lf 3309885) (lf 8191237152325639897102) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 1080983766262743130) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448837) (lf 8855419035764380090414) (lf 5436448837) (lf 5436448837)) (node (lf 2056363) (lf 1144052852273938532) (lf 2056363) (lf 2056363))) (node (node (lf 963853893275631750) (lf 3252619) (lf 7969822184643240591382) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 11543543852) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 680005) (lf 9372062981116543303732) (lf 680005) (lf 680005)) (node (lf 2007251) (lf 720658410395402262) (lf 2007251) (lf 2007251))) (node (node (lf 2885984291) (lf 17046683653) (lf 7231952429390097743908) (lf 2885984291)) (node (lf 9224218816401005428890) (lf 14362001486) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956382669815962) (lf 9371927876426256826426) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641107641) (lf 1022421580158320678) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 335877) (lf 3211553) (lf 7969714092754625363980) (lf 335877)) (node (lf 12550758539) (lf 1135007170581987382) (lf 8560226106682844512324) (lf 12550758539)) (node (lf 47834058006599) (lf 981879283478380588) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 9298167937122211463254) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731789) (lf 3178833) (lf 7010501419716539875348) (lf 2214731789)) (node (lf 11879702701) (lf 1135030260326170720) (lf 11879702701) (lf 11879702701)) (node (lf 44535523139655) (lf 9372026949020989390894) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484269) (lf 1022408384273760268) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805780631) (lf 3383707) (lf 6936714450018637217824) (lf 10805780631)) (node (lf 135802102669463) (lf 136351119769646) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610110881991) (lf 963870382527004726) (lf 122610110881991) (lf 122610110881991)) (node (lf 991349) (lf 1022418280818081818) (lf 991349) (lf 991349))) (node (node (lf 95119098552483) (lf 1080958476085460997) (lf 6789194543922755797030) (lf 95119098552483)) (node (lf 139100906021037) (lf 123159932829786) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701911) (lf 9372080998813587701818) (lf 69825498701911) (lf 69825498701911)) (node (lf 1139548161054703804) (lf 1130525564072607792) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1253521) (lf 3440941) (lf 8560136003903971360780) (lf 1253521)) (node (lf 130304007577765) (lf 1144016568860000314) (lf 130304007577765) (lf 130304007577765)) (node (lf 4899528773) (lf 9150620983040286703660) (lf 4899528773) (lf 4899528773)) (node (lf 136904835915977) (lf 9298167939321234718810) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7674638256168252850316) (lf 3375461) (lf 7231970434992514236436) (lf 7674638256168252850316)) (node (lf 12550840499) (lf 139647037456484) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192781) (lf 8043699249423435006004) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 1022407284896333838) (lf 17114718439) (lf 17114718439))) (node (node (lf 120409073868947) (lf 12483354682) (lf 6936804522011184791584) (lf 120409073868947)) (node (lf 66524279119897) (lf 112162400469046) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120901719) (lf 1144014369366769718) (lf 8120901719) (lf 8120901719)) (node (lf 8121147447) (lf 846764697520144416) (lf 8121147447) (lf 8121147447))) (node (node (lf 127004935774371) (lf 981880385338818606) (lf 7010609521500759752752) (lf 127004935774371)) (node (lf 69823216672815) (lf 16912449636) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338137) (lf 9298140910026889052236) (lf 6510338137) (lf 6510338137)) (node (lf 2072825) (lf 1022424880169648188) (lf 2072825) (lf 2072825)))))) (node (node (node (node (node (lf 548869) (lf 2040049) (lf 972880880249536572) (lf 548869)) (node (lf 127005875298467) (lf 1116988374025961518) (lf 8560136023695180660784) (lf 127005875298467)) (node (lf 12819292335) (lf 139653412798566) (lf 12819292335) (lf 12819292335)) (node (lf 6510288929) (lf 9150593979034708475980) (lf 6510288929) (lf 6510288929))) (node (node (lf 1646761) (lf 3522863) (lf 7674737324360576057356) (lf 1646761)) (node (lf 8707709976289488486564) (lf 1008918475777507404) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973286981) (lf 9372062976718496792620) (lf 5973286981) (lf 5973286981)) (node (lf 1117024664621465768) (lf 1135026961187111002) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5570207763) (lf 3359079) (lf 7674701299961603538964) (lf 5570207763)) (node (lf 12282388627) (lf 1135033558861054054) (lf 12282388627) (lf 12282388627)) (node (lf 123709085556937) (lf 1008905279020580916) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 1022420479036063758) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12684894363) (lf 1105998) (lf 8191183119025716002848) (lf 12684894363)) (node (lf 12416639157) (lf 12214632502) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769369) (lf 9372026953419035902006) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986798647) (lf 1022425977802244128) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1204363) (lf 3293449) (lf 1022439174357893188) (lf 1204363)) (node (lf 7046832169) (lf 98962757812229) (lf 8560172056890246201400) (lf 7046832169)) (node (lf 12685090993) (lf 810742497637990444) (lf 12685090993) (lf 12685090993)) (node (lf 827491) (lf 9372062994310682837068) (lf 827491) (lf 827491))) (node (node (lf 1155085) (lf 3309881) (lf 7674566188674247294990) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 131950321729614) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302231115) (lf 9298077843139431333934) (lf 5302231115) (lf 5302231115)) (node (lf 1941731) (lf 9371981940512506298464) (lf 1941731) (lf 1941731))) (node (node (lf 12147925139) (lf 3285391) (lf 8191075027137100775446) (lf 12147925139)) (node (lf 101716973740181) (lf 1144052852743716988) (lf 101716973740181) (lf 101716973740181)) (node (lf 680003) (lf 1035926877187637300) (lf 680003) (lf 680003)) (node (lf 974965) (lf 1022418280415428628) (lf 974965) (lf 974965))) (node (node (lf 1297089471455625232) (lf 16107044869) (lf 7969930276531855818784) (lf 1297089471455625232)) (node (lf 32439015923739) (lf 139650460008506) (lf 32439015923739) (lf 32439015923739)) (node (lf 6107521051) (lf 8265105217603160948794) (lf 6107521051) (lf 6107521051)) (node (lf 13872496543863466033208) (lf 1022425978070679588) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 122887) (lf 3277077) (lf 6051198665889813790732) (lf 122887)) (node (lf 3959808043) (lf 963870384741597238) (lf 8191291221909447508030) (lf 3959808043)) (node (lf 8338874188302428700867) (lf 981879282807193644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 138546787418190) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 81605370723237347941498886) (lf 3195205) (lf 5903633724897170210836) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 1144034161046044762) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 8855446057362144362542) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 9372081023002843512934) (lf 7584194637) (lf 7584194637))) (node (node (lf 1677910037) (lf 3473785) (lf 7674701301061115166742) (lf 1677910037)) (node (lf 31339772796951) (lf 98967723868206) (lf 31339772796951) (lf 31339772796951)) (node (lf 565269) (lf 918834384776822838) (lf 565269) (lf 565269)) (node (lf 2023603) (lf 1022420479572934678) (lf 2023603) (lf 2023603))) (node (node (lf 12013838499) (lf 810742499986800684) (lf 7231970443788607258660) (lf 12013838499)) (node (lf 68723570860077) (lf 16107044942) (lf 68723570860077) (lf 68723570860077)) (node (lf 1024091) (lf 9298167921729048674362) (lf 1024091) (lf 1024091)) (node (lf 9187586568371679461560) (lf 972868785621631014) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 598041) (lf 3195173) (lf 8191093036038052151308) (lf 598041)) (node (lf 33538393350181) (lf 1144014369970962486) (lf 8191327255104513048646) (lf 33538393350181)) (node (lf 98531217785703672605851654) (lf 1008900881242652716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 1144031961552814166) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436219409) (lf 3424597) (lf 6936768486617095995412) (lf 5436219409)) (node (lf 11879686313) (lf 126452897726564) (lf 11879686313) (lf 11879686313)) (node (lf 52232104501263) (lf 8486322028001467220020) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584211023) (lf 1022421578413490188) (lf 7584211023) (lf 7584211023))) (node (node (lf 14563877013) (lf 9060335621) (lf 6936723457217891975200) (lf 14563877013)) (node (lf 135801968320663) (lf 112162266251316) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631447) (lf 8855419040162426601526) (lf 122609976631447) (lf 122609976631447)) (node (lf 958565) (lf 1022425977399590938) (lf 958565) (lf 958565))) (node (node (lf 774711505958748292) (lf 1135001673023848492) (lf 8560118003799113007142) (lf 774711505958748292)) (node (lf 1548461) (lf 138553095848026) (lf 1548461) (lf 1548461)) (node (lf 69825364418639) (lf 1144026463994495052) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884496544902398014) (lf 882806688678707256) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 286731) (lf 3162371) (lf 1044938474623098940) (lf 286731)) (node (lf 8486322021408760414342) (lf 1144009971790233646) (lf 8560172052492199690288) (lf 8486322021408760414342)) (node (lf 140200551866543) (lf 138555109113976) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025179345) (lf 1080976068271964236) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1812045835) (lf 3309873) (lf 8560226075896518934540) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 1080976069681348684) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047159881) (lf 8486313017503677579310) (lf 7047159881) (lf 7047159881)) (node (lf 1117024664621220008) (lf 9371981937213971415130) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 12013707411) (lf 3539303) (lf 8191291198819703324692) (lf 12013707411)) (node (lf 1482805) (lf 1144040757645852679) (lf 1482805) (lf 1482805)) (node (lf 132505178579089) (lf 1135006070466002996) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312604388730732592) (lf 936826794463068174) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805747853) (lf 14630821978) (lf 8191201133424225517600) (lf 10805747853)) (node (lf 16711622839) (lf 138550679928886) (lf 16711622839) (lf 16711622839)) (node (lf 123709622509721) (lf 8043699252721969889338) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712130775) (lf 972865487086747680) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597587) (lf 3244301) (lf 1022439174492110918) (lf 1597587)) (node (lf 12416524455) (lf 1035926879402246196) (lf 8560289150480558047288) (lf 12416524455)) (node (lf 12416589985) (lf 9371756731943835041836) (lf 12416589985) (lf 12416589985)) (node (lf 1892579) (lf 1135024762163740750) (lf 1892579) (lf 1892579))) (node (node (lf 9887797121270329483268) (lf 3440955) (lf 7674638246268285353998) (lf 9887797121270329483268)) (node (lf 105015240155303) (lf 117656804687958) (lf 105015240155303) (lf 105015240155303)) (node (lf 13758980291) (lf 1080959575597367342) (lf 13758980291) (lf 13758980291)) (node (lf 1958115) (lf 1117019159478976612) (lf 1958115) (lf 1958115))) (node (node (lf 10256632912558071889926) (lf 3457393) (lf 7305658333195195957270) (lf 10256632912558071889926)) (node (lf 134702591025301) (lf 98967589650476) (lf 134702591025301) (lf 134702591025301)) (node (lf 14430134467) (lf 8855473082258443518004) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 1022424877485293588) (lf 811091) (lf 811091))) (node (node (lf 1297089471455625232) (lf 16644087928) (lf 8560262115688654241824) (lf 1297089471455625232)) (node (lf 94905178115550791936065562) (lf 123158993305676) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 9298122885732774887482) (lf 122610245066907) (lf 122610245066907)) (node (lf 16712130777) (lf 1022439172210409508) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 1171591) (lf 3227927) (lf 7305586270103599759372) (lf 1171591)) (node (lf 11611234467) (lf 1008906381149601846) (lf 8560289153779092930622) (lf 11611234467)) (node (lf 97926681079912863791333380) (lf 1135001672419491884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 1144050653250650190) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95667176464518) (lf 3162439) (lf 6789122476433113088020) (lf 95667176464518)) (node (lf 62125695688721) (lf 1035951068523839584) (lf 62125695688721) (lf 62125695688721)) (node (lf 130305886822541) (lf 1116988373153382446) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693613) (lf 124807724097604) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214797333) (lf 3375485) (lf 7969885235038023893014) (lf 2214797333)) (node (lf 34638307581975) (lf 11677581358) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 8855355989767643299894) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 972859989528608790) (lf 1859795) (lf 1859795))) (node (node (lf 8338730055520019054755) (lf 94566926106668) (lf 8560136017098110894116) (lf 8338730055520019054755)) (node (lf 12685107381) (lf 119861129461846) (lf 12685107381) (lf 12685107381)) (node (lf 8389402701) (lf 1116994970223149114) (lf 8389402701) (lf 8389402701)) (node (lf 1007675) (lf 846773493613166640) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253511) (lf 3162407) (lf 8191147079233580695564) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 1008908580038639674) (lf 8560289163674697580624) (lf 90673421238059478307651620)) (node (lf 127008023044291) (lf 9298167914032467279916) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738633) (lf 9298239994716249522262) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14026940559) (lf 3490135) (lf 8560081965106489327636) (lf 14026940559)) (node (lf 16174686353) (lf 136348368306276) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 837768493448773684) (lf 1712209) (lf 1712209)) (node (lf 7449927727) (lf 1022435872064864268) (lf 7449927727) (lf 7449927727))) (node (node (lf 1269787) (lf 11543830572) (lf 6936768493214165762080) (lf 1269787)) (node (lf 9076626847213796245654) (lf 123157382692916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 8486511180285328752694) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712114357) (lf 1044959918455324698) (lf 16712114357) (lf 16712114357))) (node (node (lf 1368103) (lf 819750798618968110) (lf 7674701309857208188966) (lf 1368103)) (node (lf 139100905971885) (lf 131956428636256) (lf 139100905971885) (lf 139100905971885)) (node (lf 1144037465621479638) (lf 9298122895628379537484) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2089213) (lf 1022435875017654328) (lf 2089213) (lf 2089213))))) (node (node (node (node (lf 1138821) (lf 3293443) (lf 1022431477373730878) (lf 1138821)) (node (lf 2751782949) (lf 837768495663366196) (lf 8191327243009885143088) (lf 2751782949)) (node (lf 12819341473) (lf 8264925065921484406828) (lf 12819341473) (lf 12819341473)) (node (lf 123710025113761) (lf 8855473095452583051340) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10403029131) (lf 3522869) (lf 5903633721598635327502) (lf 10403029131)) (node (lf 34637904994343) (lf 1135019265344110668) (lf 34637904994343) (lf 34637904994343)) (node (lf 15638012103) (lf 8264961095818015064110) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 9372063002007264231514) (lf 909411) (lf 909411))) (node (node (lf 14161207443) (lf 3260777) (lf 6051252714582900473878) (lf 14161207443)) (node (lf 33538930286629) (lf 1144046255673950320) (lf 33538930286629) (lf 33538930286629)) (node (lf 1008921229187940496) (lf 981883681524891700) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16175177937) (lf 1130525561790906382) (lf 16175177937) (lf 16175177937))) (node (node (lf 846764701211852940) (lf 15033171975) (lf 8191210140623480274976) (lf 846764701211852940)) (node (lf 12416622745) (lf 117660227125306) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 9150503897146556252218) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17114783927) (lf 1044959918857977888) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 172037) (lf 3211535) (lf 1044959922079203408) (lf 172037)) (node (lf 15637749925) (lf 1144013269854748677) (lf 8191246184813662093372) (lf 15637749925)) (node (lf 855787295642878112) (lf 8264979109117012951084) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 107598678076773038304280644) (lf 1080983764853276750) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11611021453) (lf 3195197) (lf 8191210130727875624974) (lf 11611021453)) (node (lf 105015105904783) (lf 1008926172358901850) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698504331) (lf 9150548926545760272430) (lf 14698504331) (lf 14698504331)) (node (lf 1859787) (lf 1144046255204073572) (lf 1859787) (lf 1859787))) (node (node (lf 118209782161559) (lf 3424627) (lf 6936804516513626652694) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 11543363628) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 729171) (lf 9298239976024551850036) (lf 729171) (lf 729171)) (node (lf 2023669) (lf 1022435872601735188) (lf 2023669) (lf 2023669))) (node (node (lf 15100813457) (lf 16912523388) (lf 8560081973902582349860) (lf 15100813457)) (node (lf 9224227824150620029098) (lf 136353133035596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1126021967331868826) (lf 8855419042361449857082) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16712114393) (lf 1022418281623388198) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 139271) (lf 3244315) (lf 7231844329804901122060) (lf 139271)) (node (lf 12550791339) (lf 1080963975053443126) (lf 8560181070686570725444) (lf 12550791339)) (node (lf 112163408068740) (lf 9150548925446248644652) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076843046387410583718) (lf 9371927891819419615318) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731791) (lf 3342663) (lf 8191075026037589147668) (lf 2214731791)) (node (lf 11216124826914795126800) (lf 1080987063388209159) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1062963875027697804) (lf 9298194936729743179822) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177933) (lf 1022401787203895308) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972959257) (lf 3473789) (lf 8191327230915257237530) (lf 5972959257)) (node (lf 105015777091751) (lf 11677761582) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 1008906378532208694) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 1044959918186889238) (lf 2007157) (lf 2007157))) (node (node (lf 88253503491431971867082756) (lf 1008900883591462956) (lf 7969885242734605287460) (lf 88253503491431971867082756)) (node (lf 12685107381) (lf 136353804124246) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034767) (lf 9372026955618059157562) (lf 53332690034767) (lf 53332690034767)) (node (lf 2056379) (lf 1022431476434206768) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1253509) (lf 3309863) (lf 7674692288364302270476) (lf 1253509)) (node (lf 95119232770189) (lf 1116994971095728186) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575462789254) (lf 1116987273641754668) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 108807456308923179341512744) (lf 1008926170010091610) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11879587985) (lf 3318163) (lf 7969822183543728963604) (lf 11879587985)) (node (lf 3959857203) (lf 139646433263621) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192783) (lf 9371783757939645825076) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 1022398488803180558) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627467) (lf 12214902838) (lf 7969786161343779700768) (lf 12550627467)) (node (lf 31339772813353) (lf 138550545711156) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 1035927976699265078) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523817079) (lf 1022413883174158368) (lf 8523817079) (lf 8523817079))) (node (node (lf 88858040197222780681601030) (lf 95666437734446) (lf 7231952435987167510576) (lf 88858040197222780681601030)) (node (lf 34638576148527) (lf 15435874404) (lf 34638576148527) (lf 34638576148527)) (node (lf 139653010940118) (lf 8486484170782192386124) (lf 139653010940118) (lf 139653010940118)) (node (lf 2089201) (lf 855787289937690684) (lf 2089201) (lf 2089201))))) (node (node (node (node (lf 1138823) (lf 3178761) (lf 1044959920871243838) (lf 1138823)) (node (lf 3288670245) (lf 981883683739484212) (lf 7969840217733447778360) (lf 3288670245)) (node (lf 1564857) (lf 810742496161595436) (lf 1564857) (lf 1564857)) (node (lf 15101272225) (lf 9150666036628746534988) (lf 15101272225) (lf 15101272225))) (node (node (lf 11476787339) (lf 3178809) (lf 6493974567954688507918) (lf 11476787339)) (node (lf 34637770711055) (lf 119855827861582) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564335817) (lf 9371783754641110941742) (lf 14564335817) (lf 14564335817)) (node (lf 1007659) (lf 1135030259721994336) (lf 1007659) (lf 1007659))) (node (node (lf 1220629) (lf 3391851) (lf 6936696430122569564182) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 1144050653250650117) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8855446076609772716176) (lf 8486511179185817124916) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175145137) (lf 1022405086275698708) (lf 16175145137) (lf 16175145137))) (node (node (lf 103364428988556) (lf 1106020) (lf 8560172043696106668064) (lf 103364428988556)) (node (lf 34638710399027) (lf 126456320278586) (lf 34638710399027) (lf 34638710399027)) (node (lf 1117015867454455960) (lf 1008908577555464250) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 2039929) (lf 846766896543399972) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1220741) (lf 3326223) (lf 1044959923018727518) (lf 1220741)) (node (lf 8560118009301034123428) (lf 837769595174993974) (lf 8560262131081817030716) (lf 8560118009301034123428)) (node (lf 13624713411) (lf 918828888695078956) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 123152013983822) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1171471) (lf 3162431) (lf 7969885230639977381902) (lf 1171471)) (node (lf 8781505959783715651750) (lf 1080983766396960858) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 9150566940944269787182) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 9298240003512342544486) (lf 1663147) (lf 1663147))) (node (node (lf 7896026202252887867526) (lf 3375481) (lf 8560117995003019984918) (lf 7896026202252887867526)) (node (lf 9002857885867424645268) (lf 131952938975276) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5570600981) (lf 9372080995515052818484) (lf 5570600981) (lf 5570600981)) (node (lf 2007219) (lf 1022405086409916438) (lf 2007219) (lf 2007219))) (node (node (lf 3422855203) (lf 17046741118) (lf 7674674287159932289060) (lf 3422855203)) (node (lf 9224227823600260169882) (lf 14630469710) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794715) (lf 1008908577824047162) (lf 794715) (lf 794715)) (node (lf 16712016089) (lf 1022424878693253158) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 204817) (lf 3244321) (lf 8191075021639542636556) (lf 204817)) (node (lf 6862972516324592599178) (lf 1135007170716205110) (lf 8191327254005001420868) (lf 6862972516324592599178)) (node (lf 56630151028807) (lf 8855419034664868462636) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 9371954913417183887446) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 3211601) (lf 7231862348601457147924) (lf 3288473613)) (node (lf 132503030849709) (lf 1135030260460388448) (lf 132503030849709) (lf 132503030849709)) (node (lf 44535523139599) (lf 9298276001523035996206) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906480301) (lf 1022413881831981068) (lf 15906480301) (lf 15906480301))) (node (node (lf 12416393367) (lf 3408255) (lf 7010501426313609642016) (lf 12416393367)) (node (lf 105015642841239) (lf 138550143057966) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653084887) (lf 9150548930943806783542) (lf 135804653084887) (lf 135804653084887)) (node (lf 8121131061) (lf 846761398985261082) (lf 8121131061) (lf 8121131061))) (node (node (lf 99517145063587) (lf 1080958477495304236) (lf 8560081975002093977638) (lf 99517145063587)) (node (lf 16980091067) (lf 14630551642) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701903) (lf 981896874993238092) (lf 69825498701903) (lf 69825498701903)) (node (lf 2089087) (lf 1044959919931719728) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1384593) (lf 3457325) (lf 7674728317161321299980) (lf 1384593)) (node (lf 103915728511117) (lf 1144016568994218042) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436416071) (lf 9371981911925203976236) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915945) (lf 9371954915616207143002) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1204243) (lf 3391845) (lf 7674692292762348781588) (lf 1204243)) (node (lf 12148170915) (lf 1080990363332509798) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192777) (lf 8855355988668131672116) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 1022408384407977998) (lf 16040911023) (lf 16040911023))) (node (node (lf 120409073868939) (lf 13691297868) (lf 7010591498306157215776) (lf 120409073868939)) (node (lf 11511025036863824265240) (lf 12214452278) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526963769431) (lf 9150620988537844842550) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 1022420480244023328) (lf 8523800679) (lf 8523800679))) (node (node (lf 100617059377319) (lf 95666437914670) (lf 7231970450385677025328) (lf 100617059377319)) (node (lf 1432213954964701238) (lf 17046683748) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 6510338129) (lf 9371927886321861476428) (lf 6510338129) (lf 6510338129)) (node (lf 16980517089) (lf 891816086956720188) (lf 16980517089) (lf 16980517089)))))) (node (node (node (node (node (lf 90119) (lf 2040033) (lf 1022435875286089788) (lf 90119)) (node (lf 127005875364007) (lf 1116988374160179246) (lf 8191210149419573297200) (lf 127005875364007)) (node (lf 17114325175) (lf 136355548954736) (lf 17114325175) (lf 17114325175)) (node (lf 6510223393) (lf 9298167931624653324364) (lf 6510223393) (lf 6510223393))) (node (node (lf 7379454317793767374980) (lf 3178801) (lf 7969885229540465754124) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 112159112331340) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047028805) (lf 9372080991117006307372) (lf 7047028805) (lf 7047028805)) (node (lf 1080992019110232232) (lf 1144034160576069722) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1812127763) (lf 3408231) (lf 7969849205141493235732) (lf 1812127763)) (node (lf 12550824099) (lf 1135033558995271782) (lf 12550824099) (lf 12550824099)) (node (lf 132505178579145) (lf 98962758025268) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 1022421578547707918) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403094669) (lf 14362001413) (lf 8560118000500578123808) (lf 10403094669)) (node (lf 101717107974313) (lf 126456051843126) (lf 101717107974313) (lf 101717107974313)) (node (lf 103972048137830297584074776) (lf 9372062982216054931510) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986667575) (lf 936836690067718176) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1335435) (lf 3326217) (lf 1044959921273897028) (lf 1335435)) (node (lf 7046897705) (lf 98964972798004) (lf 8191291218610912624696) (lf 7046897705)) (node (lf 1548473) (lf 8486313016404165951532) (lf 1548473) (lf 1548473)) (node (lf 843875) (lf 9372081008709192351820) (lf 843875) (lf 843875))) (node (node (lf 9887652990688889487364) (lf 3326265) (lf 8191075022739054264334) (lf 9887652990688889487364)) (node (lf 91277957943849737030778894) (lf 136348368306254) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107553867) (lf 1008901980485697582) (lf 6107553867) (lf 6107553867)) (node (lf 2056429) (lf 9298240000213807661152) (lf 2056429) (lf 2056429))) (node (node (lf 12147957909) (lf 3375473) (lf 8560009908611962896406) (lf 12147957909)) (node (lf 99517816152213) (lf 1144052852273938439) (lf 99517816152213) (lf 99517816152213)) (node (lf 679955) (lf 1080962874132430900) (lf 679955) (lf 679955)) (node (lf 958515) (lf 846758100450377748) (lf 958515) (lf 958515))) (node (node (lf 158336117121048) (lf 16107217008) (lf 8191291205416773091360) (lf 158336117121048)) (node (lf 94905178124558541550665770) (lf 13690847308) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232909905947) (lf 963872581550260282) (lf 52232909905947) (lf 52232909905947)) (node (lf 113643491687329514818043960) (lf 936838889090973732) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 188423) (lf 3293461) (lf 7231790286609372577804) (lf 188423)) (node (lf 3959775267) (lf 963870384875814966) (lf 8560226103384309628990) (lf 3959775267)) (node (lf 1613893) (lf 1008900880974069804) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 139646433263694) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9961593105863934074886) (lf 3227973) (lf 6789077440436839301140) (lf 9961593105863934074886)) (node (lf 1450033) (lf 1144034161180262490) (lf 1450033) (lf 1450033)) (node (lf 112713566560397) (lf 9371954891426951331886) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 9372081028500401651824) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214797335) (lf 3506553) (lf 7305793441184017317910) (lf 2214797335)) (node (lf 34638441930791) (lf 100067235512366) (lf 34638441930791) (lf 34638441930791)) (node (lf 12544308436063285182484) (lf 8265060179407863906358) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2056419) (lf 1022424877619511318) (lf 2056419) (lf 2056419))) (node (node (lf 11476983971) (lf 819749699107340332) (lf 7674692301558441803812) (lf 11476983971)) (node (lf 68723570810925) (lf 16643981390) (lf 68723570810925) (lf 68723570810925)) (node (lf 8389353549) (lf 9371954898024021098554) (lf 8389353549) (lf 8389353549)) (node (lf 1024123) (lf 1022435873809694758) (lf 1024123) (lf 1024123)))) (node (node (node (lf 598057) (lf 3227941) (lf 6789194529629104635916) (lf 598057)) (node (lf 26941055082509) (lf 918836587491065914) (lf 8560262136579375169606) (lf 26941055082509)) (node (lf 98531217821732469624815622) (lf 8486511174787770613804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 9150621006130030886998) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731956877) (lf 3359063) (lf 7674638249566820237332) (lf 9731956877)) (node (lf 11879686289) (lf 131948912345093) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929465414) (lf 9371765743541136310324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584210991) (lf 1022424876948422668) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416458905) (lf 117656804573189) (lf 7010510433512864399392) (lf 12416458905)) (node (lf 7010591510958326464662) (lf 12080234548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 9150566945342316298294) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 1022431474957811738) (lf 7852564533) (lf 7852564533))) (node (node (lf 810740302977712260) (lf 1144008872278605868) (lf 7010609516003201613862) (lf 810740302977712260)) (node (lf 16980091053) (lf 139652607492186) (lf 16980091053) (lf 16980091053)) (node (lf 123710025195735) (lf 8265105227498765598796) (lf 123710025195735) (lf 123710025195735)) (node (lf 14093884496544365527102) (lf 1022424879901212728) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 548875) (lf 3195139) (lf 1044959920737026108) (lf 548875)) (node (lf 8486322024707362447494) (lf 1144009971319816199) (lf 8560181059691454447664) (lf 8486322024707362447494)) (node (lf 140200551833775) (lf 139654620758136) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321433) (lf 1117004865827799116) (lf 15101321433) (lf 15101321433))) (node (node (lf 1812062219) (lf 3375413) (lf 8191327223218675843084) (lf 1812062219)) (node (lf 1433647) (lf 1117004866700378188) (lf 1433647) (lf 1433647)) (node (lf 13490512069) (lf 8855247898978539700270) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 9298239996915272777818) (lf 909421) (lf 909421))) (node (node (lf 14161191059) (lf 3178857) (lf 8191327227616722354196) (lf 14161191059)) (node (lf 33538930286643) (lf 1144040758250029158) (lf 33538930286643) (lf 33538930286643)) (node (lf 132506252353737) (lf 1144013269854961716) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194321) (lf 1022431474152505358) (lf 16175194321) (lf 16175194321))) (node (node (lf 12684894357) (lf 14630469639) (lf 8560136014899087638560) (lf 12684894357)) (node (lf 136901614297257) (lf 139650191573046) (lf 136901614297257) (lf 136901614297257)) (node (lf 136903762043081) (lf 8265060181606887161914) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130743) (lf 1022435873407041568) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1597603) (lf 3260685) (lf 1044959921408114758) (lf 1597603)) (node (lf 15637749927) (lf 1080962875541815348) (lf 7969849227131725791292) (lf 15637749927)) (node (lf 1515697) (lf 8264961094718503436332) (lf 1515697) (lf 1515697)) (node (lf 1859779) (lf 1144031961552699470) (lf 1859779) (lf 1859779))) (node (node (lf 11610988683) (lf 3473723) (lf 8191147080333092323342) (lf 11610988683)) (node (lf 97318524477583) (lf 1080981567373705302) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698520779) (lf 1135002771931119662) (lf 14698520779) (lf 14698520779)) (node (lf 2056431) (lf 1135033558256894052) (lf 2056431) (lf 2056431))) (node (node (lf 10256777027746147745798) (lf 3482023) (lf 7674593214670058078230) (lf 10256777027746147745798)) (node (lf 103915996881045) (lf 100067101294636) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 9150620987438333214772) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 1022425976996937748) (lf 811059) (lf 811059))) (node (node (lf 1319065) (lf 16643981319) (lf 8560289137286418513952) (lf 1319065)) (node (lf 94905178124557991190806554) (lf 13691027532) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245001371) (lf 9371909862027747311674) (lf 122610245001371) (lf 122610245001371)) (node (lf 136905775456473) (lf 1130525563267301412) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1237127) (lf 3277079) (lf 6125039685380314759180) (lf 1237127)) (node (lf 12550774955) (lf 100064484425782) (lf 7674737355146901635140) (lf 12550774955)) (node (lf 112713432342723) (lf 1144008871808450604) (lf 112713432342723) (lf 112713432342723)) (node (lf 9076870068535266394310) (lf 1144052852273938510) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 95667109314694) (lf 3227975) (lf 6936696429023057936404) (lf 95667109314694)) (node (lf 62125695672337) (lf 1035951068658057312) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062963875027697860) (lf 1144009971320258606) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8389501005) (lf 1022395190134030348) (lf 8389501005) (lf 8389501005))) (node (node (lf 3825410069) (lf 3391869) (lf 8191291199919214952470) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 117659421818926) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48934106488855) (lf 9150503894947532996662) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 1022435872735952918) (lf 1859763) (lf 1859763))) (node (node (lf 1351717) (lf 981879285692973100) (lf 7674701308757696561188) (lf 1351717)) (node (lf 12685107373) (lf 123159664394326) (lf 12685107373) (lf 12685107373)) (node (lf 1024077) (lf 1135009369001066554) (lf 1024077) (lf 1024077)) (node (lf 2072827) (lf 1022420481317765168) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1384583) (lf 3211559) (lf 8560081960708442816524) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 102263507681338) (lf 8560289168072744091736) (lf 90673421238059478307651596)) (node (lf 963880284776317062) (lf 9371954890327439704108) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 66527500738601) (lf 9372026971011221946454) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10805715085) (lf 3227993) (lf 7010591491709087449108) (lf 10805715085)) (node (lf 8855234388183685070992) (lf 138546787418117) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 53331750412365) (lf 8855274923874838855732) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735119) (lf 1022439170599796748) (lf 8523735119) (lf 8523735119))) (node (node (lf 1270064574753816586) (lf 11678031918) (lf 7231916398394055458848) (lf 1270064574753816586)) (node (lf 9076653869361651826838) (lf 12080414772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 8855446061760190873654) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549813) (lf 1022407286104293408) (lf 16980549813) (lf 16980549813))) (node (node (lf 30239724216359) (lf 837765197128482862) (lf 8191327237512327004198) (lf 30239724216359)) (node (lf 16980091061) (lf 136354475212896) (lf 16980091061) (lf 16980091061)) (node (lf 123160269373654) (lf 9371909871923351961676) (lf 123160269373654) (lf 123160269373654)) (node (lf 17114800369) (lf 1022439173552586808) (lf 17114800369) (lf 17114800369))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 972881979761164350) (lf 1204357)) (node (lf 3288670247) (lf 918833288956182580) (lf 8560289146082511536176) (lf 3288670247)) (node (lf 1564861) (lf 9297942734051098345516) (lf 1564861) (lf 1564861)) (node (lf 15101321377) (lf 9150621000632472748108) (lf 15101321377) (lf 15101321377))) (node (node (lf 11476770955) (lf 3424567) (lf 6124994650483552600078) (lf 11476770955)) (node (lf 26941189316623) (lf 1144026464464650316) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399365) (lf 9297978763947629002798) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 9372081016405773746266) (lf 909355) (lf 909355))) (node (node (lf 12013756563) (lf 3309929) (lf 6125039690877872898070) (lf 12013756563)) (node (lf 33538930286613) (lf 1144046255808168048) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080978823225868432) (lf 8855419039062914973748) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16175177905) (lf 1044959917650018318) (lf 16175177905) (lf 16175177905))) (node (node (lf 87971266199692) (lf 15033491552) (lf 7305793446681575456800) (lf 87971266199692)) (node (lf 16711622837) (lf 119859250413626) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454570648) (lf 9298077849736501100602) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16577781975) (lf 1022408385884373028) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 303109) (lf 3244303) (lf 1022439175700070488) (lf 303109)) (node (lf 12416589993) (lf 1144013270325116980) (lf 8191291220809935880252) (lf 12416589993)) (node (lf 4765294659) (lf 9371783753541599313964) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 1117012562409111630) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13758505101) (lf 3244349) (lf 7305793436785970806798) (lf 13758505101)) (node (lf 105015105872015) (lf 119855693725786) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 981880382990008366) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 1135043453861691492) (lf 1859755) (lf 1859755))) (node (node (lf 118209782145171) (lf 3473779) (lf 7305739397988488773654) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 119858310889516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973368901) (lf 9372026952319524274228) (lf 5973368901) (lf 5973368901)) (node (lf 2056437) (lf 1130525562193559572) (lf 2056437) (lf 2056437))) (node (node (lf 1843361) (lf 16912449543) (lf 6936804524210208047140) (lf 1843361)) (node (lf 9224227824150620029082) (lf 138552156323916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126021967331803290) (lf 9150566947541339553850) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 136905641238745) (lf 846767996055027750) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 204807) (lf 3277083) (lf 7305631306099873546252) (lf 204807)) (node (lf 11745452171) (lf 1080963975187660854) (lf 7969930296323065118788) (lf 11745452171)) (node (lf 112163609419908) (lf 9371909854331165917228) (lf 112163609419908) (lf 112163609419908)) (node (lf 9076870067985174806694) (lf 1008923970986836054) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473615) (lf 3162443) (lf 8560009907512451268628) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 1117015861816655968) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1062962225558880396) (lf 9371981913024715604014) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177901) (lf 1022405085738827788) (lf 16175177901) (lf 16175177901))) (node (node (lf 5973155865) (lf 3539325) (lf 8560262112390119358490) (lf 5973155865)) (node (lf 105015777091735) (lf 126455514972206) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610110882003) (lf 8043744286519220420662) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389599349) (lf 1022405086678351898) (lf 8389599349) (lf 8389599349))) (node (node (lf 88255274378863047984037892) (lf 94564711235589) (lf 7969930278730879074340) (lf 88255274378863047984037892)) (node (lf 139100906021045) (lf 138552827412566) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701915) (lf 9298276008120105762874) (lf 69825498701915) (lf 69825498701915)) (node (lf 2072701) (lf 1022435874480783408) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1384581) (lf 3326247) (lf 7969840193544191967244) (lf 1384581)) (node (lf 103915728511141) (lf 1135009369605242938) (lf 103915728511141) (lf 103915728511141)) (node (lf 1035945575395639430) (lf 1135001672419672108) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751456828358694338600) (lf 8486511200076538052698) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 14027071633) (lf 3375457) (lf 8560117993903508357140) (lf 14027071633)) (node (lf 3959873587) (lf 139646903238756) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434513) (lf 918833285265195060) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114734831) (lf 1022399588314824718) (lf 17114734831) (lf 17114734831))) (node (node (lf 14698111115) (lf 12214919222) (lf 8191147090228696973344) (lf 14698111115)) (node (lf 66524279136309) (lf 139650057355316) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777753) (lf 1080963973644058678) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 828750299010629664) (lf 8121147495) (lf 8121147495))) (node (node (lf 88859811084653856798556166) (lf 95666571952174) (lf 8191183127821809025072) (lf 88859811084653856798556166)) (node (lf 69823216705591) (lf 16107044964) (lf 69823216705591) (lf 69823216705591)) (node (lf 139652943790294) (lf 8855419052257054507084) (lf 139652943790294) (lf 139652943790294)) (node (lf 2089185) (lf 1022421581634715708) (lf 2089185) (lf 2089185))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1022425980218163268) (lf 1204359)) (node (lf 3825541157) (lf 981883683873701940) (lf 8560136028093227171896) (lf 3825541157)) (node (lf 12819243169) (lf 7896017206044386557996) (lf 12819243169) (lf 12819243169)) (node (lf 15101206689) (lf 9298239989218691383372) (lf 15101206689) (lf 15101206689))) (node (node (lf 13624270987) (lf 3211577) (lf 6789122473134578204686) (lf 13624270987)) (node (lf 91276186993368266130636814) (lf 8926298190) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15638077641) (lf 8043699246124900122670) (lf 15638077641) (lf 15638077641)) (node (lf 614443) (lf 1144037459110953056) (lf 614443) (lf 614443))) (node (node (lf 3556974613) (lf 3441003) (lf 7010483406417541988374) (lf 3556974613)) (node (lf 93091568025198314593337364) (lf 1144050653720461432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 8855446060660679245876) (lf 1728595) (lf 1728595)) (node (lf 132506789224625) (lf 1022407285298987028) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 103364831641740) (lf 15435874309) (lf 7674737335355692335136) (lf 103364831641740)) (node (lf 34638710399019) (lf 131953878499386) (lf 34638710399019) (lf 34638710399019)) (node (lf 1794139) (lf 102261292908602) (lf 1794139) (lf 1794139)) (node (lf 66527500640313) (lf 1022420480512458788) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1351813) (lf 3178773) (lf 5903597691702104670220) (lf 1351813)) (node (lf 1400875) (lf 918834388467810358) (lf 8560289152679581302844) (lf 1400875)) (node (lf 14161584323) (lf 8855355984270085161004) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 1135030259721961550) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 43433863553039) (lf 3350935) (lf 8191246159524894654478) (lf 43433863553039)) (node (lf 8781442908838841073806) (lf 1117012563281772634) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436448781) (lf 9298140893534214635566) (lf 5436448781) (lf 5436448781)) (node (lf 9224444023323630321834) (lf 9372026979807314968678) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 963870386017198214) (lf 3408249) (lf 7010609507207108591638) (lf 963870386017198214)) (node (lf 1499191) (lf 136350985551916) (lf 1499191) (lf 1499191)) (node (lf 729157) (lf 7896044233139708969014) (lf 729157) (lf 729157)) (node (lf 2056439) (lf 1022408384944848918) (lf 2056439) (lf 2056439))) (node (node (lf 2886000675) (lf 17046757502) (lf 7969822192339821985828) (lf 2886000675)) (node (lf 1548349) (lf 15033172046) (lf 1548349) (lf 1548349)) (node (lf 6510305357) (lf 8486511182484352008250) (lf 6510305357) (lf 6510305357)) (node (lf 16712016057) (lf 1022425978204897318) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 335889) (lf 3277089) (lf 8560009903114404757516) (lf 335889)) (node (lf 1417261) (lf 1144014369366392837) (lf 8560262135479863541828) (lf 1417261)) (node (lf 56630687899719) (lf 9150566939844758159404) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 1035945568885309526) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5435957261) (lf 3244369) (lf 7674584206371291693076) (lf 5435957261)) (node (lf 11879702697) (lf 1144037459580928096) (lf 11879702697) (lf 11879702697)) (node (lf 52232238784583) (lf 9372062977818008420398) (lf 52232238784583) (lf 52232238784583)) (node (lf 1957999) (lf 1022418279878557708) (lf 1957999) (lf 1957999))) (node (node (lf 14563877015) (lf 3441023) (lf 8191093047033168429088) (lf 14563877015)) (node (lf 100617327796375) (lf 139649654702126) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 9371909859828724056118) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566565) (lf 1022420479841370138) (lf 8389566565) (lf 8389566565))) (node (node (lf 99517413499043) (lf 1080958476085460999) (lf 6936804525309719674918) (lf 99517413499043)) (node (lf 12685058221) (lf 126458467762266) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 1008918473160114252) (lf 52232909938767) (lf 52232909938767)) (node (lf 69826438225983) (lf 846777891659677752) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1646737) (lf 3522861) (lf 7969876222341210996748) (lf 1646737)) (node (lf 103915460010125) (lf 112159246368844) (lf 103915460010125) (lf 103915460010125)) (node (lf 5973286983) (lf 9298239971626505338924) (lf 5973286983) (lf 5973286983)) (node (lf 136905372803273) (lf 1035947767908565082) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1543675923) (lf 3424613) (lf 7969840197942238478356) (lf 1543675923)) (node (lf 12148170899) (lf 1080990363466727526) (lf 12148170899) (lf 12148170899)) (node (lf 101553310987325458780586000) (lf 9371864822732938641460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718383) (lf 1022413881966198798) (lf 17114718383) (lf 17114718383))) (node (node (lf 981886983751221386) (lf 13691314252) (lf 7305739403486046912544) (lf 981886983751221386)) (node (lf 94300641405253634983526424) (lf 117659958689846) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8120967257) (lf 9298194941127789690934) (lf 8120967257) (lf 8120967257)) (node (lf 8523800663) (lf 855771896774901792) (lf 8523800663) (lf 8523800663))) (node (node (lf 127005875314855) (lf 1035923580733145134) (lf 7674692308155511570480) (lf 127005875314855)) (node (lf 12819325111) (lf 131956831289446) (lf 12819325111) (lf 12819325111)) (node (lf 6510338081) (lf 1008918473428697164) (lf 6510338081) (lf 6510338081)) (node (lf 2072817) (lf 1022425979681292348) (lf 2072817) (lf 2072817)))))) (node (node (node (node (node (lf 155655) (lf 1974497) (lf 999902478013808700) (lf 155655)) (node (lf 6715398561535624495238) (lf 1135002772535476270) (lf 7305793455477668479024) (lf 6715398561535624495238)) (node (lf 17114325167) (lf 138554572243056) (lf 17114325167) (lf 17114325167)) (node (lf 53332287299617) (lf 9371954907919625748556) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1138699) (lf 3211569) (lf 7969930265536739541004) (lf 1138699)) (node (lf 8707709976289488486540) (lf 112159246549068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973352521) (lf 6715425586424339398702) (lf 5973352521) (lf 5973352521)) (node (lf 1117020816129196200) (lf 9150621008329054142554) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10134659219) (lf 3424615) (lf 7674728321559367811092) (lf 10134659219)) (node (lf 12550824083) (lf 1144040757645852677) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353741) (lf 1035926877187457076) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992432) (lf 1022424877082640398) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12684845205) (lf 14362386518) (lf 7674692299359418548256) (lf 12684845205)) (node (lf 101717107974297) (lf 131953610063926) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509769) (lf 9372080996614564446262) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114800375) (lf 1022431475360464928) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1597579) (lf 3178765) (lf 1022431477910601798) (lf 1597579)) (node (lf 11342766245) (lf 1035926879268028468) (lf 8191327247407931654200) (lf 11342766245)) (node (lf 1548465) (lf 8855247897879028072492) (lf 1548465) (lf 1548465)) (node (lf 811075) (lf 981902372551442510) (lf 811075) (lf 811075))) (node (node (lf 9887797105876965343236) (lf 3359035) (lf 8560009904213916385294) (lf 9887797105876965343236)) (node (lf 97318524510375) (lf 136348502523982) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302214667) (lf 95664223141934) (lf 5302214667) (lf 5302214667)) (node (lf 1941707) (lf 9372026976508780085344) (lf 1941707) (lf 1941707))) (node (node (lf 810731505810817156) (lf 3408241) (lf 6789140491931134230550) (lf 810731505810817156)) (node (lf 101716973625493) (lf 1144052852877934716) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 1116991671688265780) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 1022420479438716948) (lf 974947) (lf 974947))) (node (node (lf 158336117121040) (lf 16107233392) (lf 8560226086891635212320) (lf 158336117121040)) (node (lf 94905178124558541550665754) (lf 117661435084876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 50033349713947) (lf 8855401027962940342330) (lf 50033349713947) (lf 50033349713947)) (node (lf 13872496543862660726840) (lf 1022431475628900388) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 319495) (lf 3162391) (lf 7674512144379207122956) (lf 319495)) (node (lf 3959775243) (lf 981884783251111990) (lf 8191327250706466537534) (lf 3959775243)) (node (lf 6778593349) (lf 94564711514156) (lf 6778593349) (lf 6778593349)) (node (lf 131407277777063) (lf 1135033558256894030) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 783705509597364358) (lf 3293509) (lf 6051252713483388846100) (lf 783705509597364358)) (node (lf 62125695688749) (lf 123154228609120) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323589) (lf 1035923578652753966) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501029) (lf 9372081032898448162936) (lf 8389501029) (lf 8389501029))) (node (node (lf 3825410071) (lf 3187075) (lf 8560172038198548529174) (lf 3825410071)) (node (lf 34638441930775) (lf 102266258800686) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761367) (lf 918834386253217846) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 1022425977131155478) (lf 2056403) (lf 2056403))) (node (node (lf 12013854883) (lf 837764097616855084) (lf 7969840206738331500580) (lf 12013854883)) (node (lf 1423171021246464044) (lf 16912449614) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 794701) (lf 1035930175722520634) (lf 794701) (lf 794701)) (node (lf 1040507) (lf 1130525563401519142) (lf 1040507) (lf 1040507)))) (node (node (node (lf 79791760605869320014184452) (lf 3260709) (lf 7231916387398939181068) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 963872583899070522) (lf 8191327260602071187536) (lf 33538393350157)) (node (lf 98531217821735768159698950) (lf 8855446056262632734764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227529) (lf 9298194958719975735382) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805715087) (lf 3424599) (lf 7969786154746709934100) (lf 10805715087)) (node (lf 16174686381) (lf 131950321729636) (lf 16174686381) (lf 16174686381)) (node (lf 100949364581849158054887438) (lf 837768491972378676) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735143) (lf 1022425976460066828) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563942553) (lf 119855827861509) (lf 8191102054232423186464) (lf 14563942553)) (node (lf 9076653869361651925158) (lf 117659824472116) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122609976533143) (lf 9371927874227233570870) (lf 122609976533143) (lf 122609976533143)) (node (lf 958517) (lf 1022435873004388378) (lf 958517) (lf 958517))) (node (node (lf 810742502000967812) (lf 1144008872412823596) (lf 7674692302657953431590) (lf 810742502000967812)) (node (lf 2072765) (lf 15033204832) (lf 2072765) (lf 2072765)) (node (lf 140202833862875) (lf 963882477154910284) (lf 140202833862875) (lf 140202833862875)) (node (lf 115457101795695841518534718) (lf 936849884207251512) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 286739) (lf 3227907) (lf 1022424880303865918) (lf 286739)) (node (lf 8486322024707295297670) (lf 1144009971924451374) (lf 7969930285327948841008) (lf 8486322024707295297670)) (node (lf 1144019321196298414) (lf 139654889193596) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123710025179297) (lf 1135019264605716556) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 2885902347) (lf 3424565) (lf 8560262104693537964044) (lf 2885902347)) (node (lf 26941189349415) (lf 1117004866834595916) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027399367) (lf 9371756733043346669614) (lf 14027399367) (lf 14027399367)) (node (lf 893027) (lf 9372026973210245202010) (lf 893027) (lf 893027))) (node (node (lf 10403111059) (lf 3211625) (lf 8560262109091584475156) (lf 10403111059)) (node (lf 31339638579237) (lf 1135039056419192944) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353681) (lf 9298122882434240004148) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194289) (lf 1022435872199081998) (lf 16175194289) (lf 16175194289))) (node (node (lf 12684894349) (lf 14630838362) (lf 7674701306558673305632) (lf 12684894349)) (node (lf 136901614297241) (lf 112162668904506) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762043033) (lf 918836585276473402) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114783975) (lf 1022439171941974048) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 7158066364012550996100) (lf 3326221) (lf 1022435876628267088) (lf 7158066364012550996100)) (node (lf 11879653541) (lf 1116991672560844852) (lf 8191237177614407335996) (lf 11879653541)) (node (lf 1515681) (lf 819749696892747820) (lf 1515681) (lf 1515681)) (node (lf 1859747) (lf 1008926169741606990) (lf 1859747) (lf 1859747))) (node (node (lf 13758472331) (lf 3522875) (lf 8191183109130111352846) (lf 13758472331)) (node (lf 131403519221927) (lf 1117010364392734806) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980235) (lf 1144009971320078382) (lf 13758980235) (lf 13758980235)) (node (lf 1958091) (lf 1144040757645852772) (lf 1958091) (lf 1958091))) (node (node (lf 84023517546404981246148614) (lf 3359091) (lf 6789194535126662774806) (lf 84023517546404981246148614)) (node (lf 134702322458773) (lf 102266124582956) (lf 134702322458773) (lf 134702322458773)) (node (lf 14698569923) (lf 9371981916323250487348) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 936830092997951508) (lf 679987) (lf 679987))) (node (node (lf 15100813465) (lf 16644104312) (lf 6789194542823244169252) (lf 15100813465)) (node (lf 103916399648923) (lf 126457528238156) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 8265123232001670463546) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456441) (lf 1044959919126413348) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1368199) (lf 3293463) (lf 6493974566855176880140) (lf 1368199)) (node (lf 11611234443) (lf 100064618643510) (lf 7969885260326791331908) (lf 11611234443)) (node (lf 918844288368394372) (lf 8043744281021662281772) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 8265123247394833252438) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1187857) (lf 3260743) (lf 7010483405318030360596) (lf 1187857)) (node (lf 11215841098488869093392) (lf 1080987063388209157) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 936861435992506508) (lf 8855473078959908634670) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389500973) (lf 1022398488668962828) (lf 8389500973) (lf 8389500973))) (node (node (lf 5972893717) (lf 3416479) (lf 8191327228716233981974) (lf 5972893717)) (node (lf 93696104730988573316399126) (lf 119858445107246) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232641372183) (lf 9371864823832450269238) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 1022439171270885398) (lf 1728691) (lf 1728691))) (node (node (lf 29140078338083) (lf 981879285827190828) (lf 7674728330355460833316) (lf 29140078338083)) (node (lf 1548475) (lf 14362116182) (lf 1548475) (lf 1548475)) (node (lf 1826911) (lf 1144016568390025274) (lf 1826911) (lf 1826911)) (node (lf 2089211) (lf 1022421580829409328) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1646727) (lf 3227943) (lf 7231952416195958210572) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 1035930177937129530) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1035937878814244998) (lf 1035922479141126188) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66528037642313) (lf 9298276023513268551766) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879456909) (lf 3277145) (lf 7231952420594004721684) (lf 11879456909)) (node (lf 1466419) (lf 138547391594596) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 9150422829054728552500) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735087) (lf 1130525561656688652) (lf 8523735087) (lf 8523735087))) (node (node (lf 12550627475) (lf 11678048302) (lf 7305703374689027883040) (lf 12550627475)) (node (lf 9076653868811560468630) (lf 131953475846196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 9298167919530025418806) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 138555110105268) (lf 1022408385615937568) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 56628003282983) (lf 918829990421299246) (lf 8560289140584953397286) (lf 56628003282983)) (node (lf 16980091053) (lf 138553498501216) (lf 16980091053) (lf 16980091053)) (node (lf 1144037465621479638) (lf 8265123241897275113548) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2089209) (lf 1130525564609478712) (lf 2089209) (lf 2089209))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 1022435875420307518) (lf 1335429)) (node (lf 3825541159) (lf 98965106835508) (lf 7010609525898806263864) (lf 3825541159)) (node (lf 12819308721) (lf 9371729710346070769708) (lf 12819308721) (lf 12819308721)) (node (lf 15101272273) (lf 9298194953222417596492) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624254603) (lf 3473719) (lf 6936651389728249266190) (lf 13624254603)) (node (lf 61026184060967) (lf 1144026464598868044) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564270277) (lf 9371765740242601426990) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 1035951066443448416) (lf 811083) (lf 811083))) (node (node (lf 14161240211) (lf 3342697) (lf 6493974572352735019030) (lf 14161240211)) (node (lf 31339638464533) (lf 1135043454465704056) (lf 31339638464533) (lf 31339638464533)) (node (lf 1080987069898653840) (lf 9371927873127721943092) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507057660081) (lf 1022399588717477908) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 103364831690900) (lf 819205) (lf 7674728328156437577760) (lf 103364831690900)) (node (lf 9150418326558640242840) (lf 123157785346106) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1117012018962432152) (lf 9371864826031473524794) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16577781943) (lf 1022413883442593828) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 565253) (lf 3260687) (lf 1130525566756962392) (lf 565253)) (node (lf 15637815465) (lf 1144013269854748679) (lf 8560226102284798001212) (lf 15637815465)) (node (lf 5033746499) (lf 8043699245025388494892) (lf 5033746499) (lf 5033746499)) (node (lf 107598678076771388835266596) (lf 1135026961187029070) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13758734477) (lf 3277117) (lf 7674728318260832927758) (lf 13758734477)) (node (lf 131404458745999) (lf 119855827943514) (lf 131404458745999) (lf 131404458745999)) (node (lf 44535388921869) (lf 8486484154289517969454) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056395) (lf 1144050653250650212) (lf 2056395) (lf 2056395))) (node (node (lf 819738705199775878) (lf 3539315) (lf 7674674279463350894614) (lf 819738705199775878)) (node (lf 9002839869819446395028) (lf 123156845821996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973368853) (lf 9298276004821570879540) (lf 5973368853) (lf 5973368853)) (node (lf 2007267) (lf 1044959918052671508) (lf 2007267) (lf 2007267))) (node (node (lf 2617548835) (lf 16912539772) (lf 7010591500505180471332) (lf 2617548835)) (node (lf 9224227824150619963546) (lf 139651667968076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1126020317460381850) (lf 9298140900131284402234) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 136905641238713) (lf 1022420480646676518) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 204805) (lf 3178785) (lf 7674566187574735667212) (lf 204805)) (node (lf 12550758563) (lf 1116992772072472630) (lf 8191291225207982391364) (lf 12550758563)) (node (lf 1630279) (lf 8265123224305089069100) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8486511197877514797142) (lf 1908841) (lf 1908841))) (node (node (lf 5435957263) (lf 3457359) (lf 6936714443421567451156) (lf 5435957263)) (node (lf 11216124826914660876304) (lf 1117015861950873696) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1062963875027648652) (lf 9298239972726016966702) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980484301) (lf 1022407284762116108) (lf 16980484301) (lf 16980484301))) (node (node (lf 10268893333) (lf 3359103) (lf 6789140497428692369440) (lf 10268893333)) (node (lf 101717107859607) (lf 131953073193006) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441748119) (lf 8265105215404137693238) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131109) (lf 1022407285701640218) (lf 8121131109) (lf 8121131109))) (node (node (lf 88255274414891845003001860) (lf 94566926286892) (lf 8191327236412815376420) (lf 88255274414891845003001860)) (node (lf 12685107373) (lf 139652339056726) (lf 12685107373) (lf 12685107373)) (node (lf 53332690001999) (lf 9372062984415078187066) (lf 53332690001999) (lf 53332690001999)) (node (lf 14020088513050675347516) (lf 1022439173015715888) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1646725) (lf 3391789) (lf 8191201122429109239820) (lf 1646725)) (node (lf 97318390243469) (lf 1135009369739460666) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 1144008871808630828) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 8855446081551400173658) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14027202705) (lf 3514795) (lf 7010609506107596963860) (lf 14027202705)) (node (lf 12282405043) (lf 139646433263623) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418185) (lf 7896125296833490157620) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194287) (lf 1022405085873045518) (lf 16175194287) (lf 16175194287))) (node (node (lf 14698373275) (lf 12483338298) (lf 8560081971703559094304) (lf 14698373275)) (node (lf 66524279136281) (lf 102266795671606) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288983) (lf 1116992771199893558) (lf 6510288983) (lf 6510288983)) (node (lf 8121147479) (lf 1022418281220735008) (lf 8121147479) (lf 8121147479))) (node (node (lf 88859811120682653817520134) (lf 981880385204600878) (lf 8560118009296671146032) (lf 88859811120682653817520134)) (node (lf 69823216705583) (lf 16643981412) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843297) (lf 9150566957436944203852) (lf 1843297) (lf 1843297)) (node (lf 16980582641) (lf 882808887701962812) (lf 16980582641) (lf 16980582641))))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1022431477776384068) (lf 1335431)) (node (lf 7046766629) (lf 1008905281503756340) (lf 7674701319752812838968) (lf 7046766629)) (node (lf 1564849) (lf 8043591158634331406380) (lf 1564849) (lf 1564849)) (node (lf 1013431976446263456) (lf 9372026965513663807564) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 11476885643) (lf 3227961) (lf 6936696425724523053070) (lf 11476885643)) (node (lf 91277957943850287122169894) (lf 126452763508814) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638143177) (lf 8265060175009817395246) (lf 15638143177) (lf 15638143177)) (node (lf 109412288176133264657432618) (lf 8855473106447699329120) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10182836929063844724740) (lf 3457387) (lf 7305631311597431685142) (lf 10182836929063844724740)) (node (lf 93091568025196665124454420) (lf 1144050653250650119) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 712787) (lf 9298167918430513791028) (lf 712787) (lf 712787)) (node (lf 16174948529) (lf 1022408384810631188) (lf 16174948529) (lf 16174948529))) (node (node (lf 1318945) (lf 15436128358) (lf 8191246169420499304480) (lf 1318945)) (node (lf 34638710399003) (lf 136351925076026) (lf 34638710399003) (lf 34638710399003)) (node (lf 6376087579) (lf 1135009369000886330) (lf 6376087579) (lf 6376087579)) (node (lf 13872496543863466164312) (lf 1022421580024102948) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1613957) (lf 3195157) (lf 6493893502061884063756) (lf 1613957)) (node (lf 3154485291) (lf 918834388602028086) (lf 7674728344649111994430) (lf 3154485291)) (node (lf 13624729795) (lf 9298077842039919706156) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 1144037459110920270) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9961448974183116652550) (lf 3547567) (lf 8191327224318187470862) (lf 9961448974183116652550)) (node (lf 8781505959783715651726) (lf 1117012562409111559) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5167947789) (lf 9371927869829187059758) (lf 5167947789) (lf 5167947789)) (node (lf 7584194661) (lf 9298276032309361573990) (lf 7584194661) (lf 7584194661))) (node (node (lf 963870385950048390) (lf 3424633) (lf 7674692293861860409366) (lf 963870385950048390)) (node (lf 34638441930803) (lf 138550008840236) (lf 34638441930803) (lf 34638441930803)) (node (lf 729109) (lf 8264979114614571089974) (lf 729109) (lf 729109)) (node (lf 2023651) (lf 1022418280549646358) (lf 2023651) (lf 2023651))) (node (node (lf 11208532131) (lf 783720902088310828) (lf 8560118002699601379364) (lf 11208532131)) (node (lf 33539064504365) (lf 819278) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389402715) (lf 8855446063959214129210) (lf 8389402715) (lf 8389402715)) (node (lf 16711884985) (lf 936839988602601510) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 598033) (lf 3326241) (lf 6789140486433576091660) (lf 598033)) (node (lf 26941055131685) (lf 1144014369836744758) (lf 8191291226307494019142) (lf 26941055131685)) (node (lf 56630687948871) (lf 9298140892434703007788) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 1117010363385938006) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 3293521) (lf 7969732111551181389844) (lf 3288604689)) (node (lf 11879702673) (lf 1144037459715145824) (lf 11879702673) (lf 11879702673)) (node (lf 44535523106831) (lf 9372080992216517935150) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211047) (lf 846753702403866636) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805780629) (lf 3473791) (lf 8560027928508030550048) (lf 10805780629)) (node (lf 135802505322663) (lf 100067638165556) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441649815) (lf 8265123229802647207990) (lf 119311441649815) (lf 119311441649815)) (node (lf 1024117) (lf 1022421579353014298) (lf 1024117) (lf 1024117))) (node (node (lf 99517413531813) (lf 1116987274514333740) (lf 7674674288259443916838) (lf 99517413531813)) (node (lf 1548469) (lf 131956025983066) (lf 1548469) (lf 1548469)) (node (lf 69825364451415) (lf 1117004865827618892) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529118) (lf 1022420481854636088) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1384601) (lf 3440943) (lf 8191237151226128269324) (lf 1384601)) (node (lf 130303739076749) (lf 963882479503720524) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028807) (lf 9372026947921477763116) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803241) (lf 1080983764853358682) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1812111379) (lf 3457381) (lf 8191201126827155750932) (lf 1812111379)) (node (lf 12550856883) (lf 1117019160351539302) (lf 12550856883) (lf 12550856883)) (node (lf 101553901283135817486237712) (lf 963869282075787316) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144046262788341934) (lf 1022418280012775438) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10805797013) (lf 638981) (lf 7674674284960909033504) (lf 10805797013)) (node (lf 11511308765289750265880) (lf 119858981978166) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 8120901705) (lf 9371981917422762115126) (lf 8120901705) (lf 8120901705)) (node (lf 8523800631) (lf 1022421579755667488) (lf 8523800631) (lf 8523800631))) (node (node (lf 100617059360931) (lf 1035923580867362862) (lf 7969840213335401267248) (lf 100617059360931)) (node (lf 12819325103) (lf 136354877866086) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 8486511192379956658252) (lf 53332689952801) (lf 53332689952801)) (node (lf 2072801) (lf 936852083230507068) (lf 2072801) (lf 2072801)))))))
set_option maxRecDepth 524288 in
private def p35527 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1894375878327494e9e12193a187ee4e829d2c1f10c7d4e8e173828aa7431bbc3f0c7c50fc14e7e0a692dca73b1734532487f90fe0a7a9cdc75d0d8e188c47c888d0c6e150c18f53998eba1b1c3ebc7c50fad4e5e173824d050921ee496887aa5cf00e401f850709ad4a0e12192828fc31f5c97387e091af24b446b48a78bbe1f7a40cc819114d4e560f582baa7270c243a853918f96090c1f983a4a71300ec01e9388a71f00ec01e938d85f20f4c19c48ff8636224647f892d11214e2e01c803d05b609241425389872a4e1e1ef833090f323f44a088789267250428e8932a70b07447ce538384263f229b5d36b00cd4e06033936b01554dfe379864ea6fb24b447f48318086251c41880c0a6f71b9c31e481f9272207c033485f91c2068c45e885ea6f31d743638623066e0cd40e683bd0c6a1f5c47e894112a14dde0ad808485570aac1044847928e211a498c94f12621cc2537c4df0a9a2a62515ca6f078228aa9bac1a31d2b3a54425483f929220fa9b9c5c51c0d4dc61e08c32a6df30ac9b6c3c118694dae728881ca6d3216c0d553678b9a37ba9b2c0fd02594d8e9b185d10ba617547165363a6c638fc2ee8e5aa6c7177c2f08e289c9f38bc2f18e4ea6c3394c2eb8e389c4f17642ed8e269bf337e42dd85c11c0937e673c85c71bf14b5e0ae813690534b5c414450f8a1e021244ac94111294d7e3b2935d928224ce499873091db24e4476535b90ae4d664a388309d2b24e442d4e2b9c563a5472685dd1ce14bde3c0855125ee18f2728c949105138ae72885df1c55394672885e31c6d4d5e0b380f301094d561e183c113814d4e07a8084a6a30114424812ca69f2adc55a808490cb24e44324af995ea2be4042534d82d20212715c5e11c554d2e17582e901094d2612083c307514d1e16d93458dee0afa9a1c14702aa154a9a0c529088211b299fd3310b6e1af499ec5310a5e093c125802ea6070c1c18284aa8b2b1f2c1fa859491cf250447349198d3e1c149818918a5db03dc04248af917e22ba484c92d1211255e3e583f525d91f864ab88a70f8e1f8439483a4a6774a644a553398e0e0b1415d5337a6161af2992c3cf02ee4c9297cc62525f14cd61e79324a6671dec37387dea6631acc3a585b6a65f117c31e532d81d203222b3c56706dd4c4e24c8084a4e71f4c93983b924ea0c141839312a6572174410c82100cd49ce3e986bb04ae0964939532990b6227e49c889ea5eb0bfc97a48a391e6228a993c6e10fbd247e48f869e929b1f4c0bb85b50b661aec3a783ba902b20544a648199032252c3eb53258fa6094c1ff83b6a6431b6c9905323849a0f5c990c0b7050d4a5e3e9817b09664a5c96c47e58f8e1f9296cc7d304b205ec1dc52918fa64a422cac77f0fc5164603392d9070115c62c880810b2915ae2b887410ad54c7e37787c70efe0fe43f0531d8f8e1dec37387e08c871894321531b8c5618bc10453199032246434f53178d3e252c4ac8918a62b253c4785313896612c401744ab895e12ac017531187b21b64141530f8cb218fa986c90712b94c2e316862f005d4c263be85e30fbd4c1e112821f236d4c1693b8924a607256449253018dc24bfe3e387e0a5fb13ac97dc2c70e11220e9738956902f205c441487f90fe241e4a089069237246c34f52f988be190a97bc909125a23a2972c7e725ca0a7a97ac6b10d5a0ff41d952f385ce0a0a978c3e305054bbe05b8288a5db0bd41d252eb8d221a74384829109d14ba612182f507591f7e3e387dea5cf25644a54881925a2202972c881125a257a971c2070df6082a970c107024d4b7e3c6838b0f854b761bf92db80ce4b66450882192462082323c43908dd0abe0278647055e082219dc03d044e06fc0f2433186621cec19d52d79292216296ac5290b654b4e06c81a0821704340858750a5a30be41d952cf826e1e6409c52cd85ee0da2938c79724e14b2e2478514a5931d0c3a78568a58f15542ad8750a58b4b148b4822522ed4b16110822323094b0e96191ab0912468a961c48b090e469a960c03b02c2021295fc1bf03c522a61e188a8a57b4adc35e87d102f9466e1148227050546568ca91a108f2466a8cac47f090a465295dd26f08e64ae6246848f09994ade3e9824d0d794aa612492a8a56b002c000826303a54ace027822b01094ac6110837aa55f06140c490cca55b16b435e52ab895a1af2954c6fb05794a9e028849301094a960bf818306714a8e24e87bd0e321a22431c94910c54a86113804f037e082a106c2ab009e08a410648cb928e232a94fc50301094a7624e8084a53701e42c9529992b2229a28bc7c705ea1dfc1d692890fc11446288807d0a2d4a5e3a785b8a52b1b641f28286a503188c3b286cb25014a4e17c8338a5230ed41db873b0d521f62947c84b127220d2946c7d1095a16da945c7cd0dae12b43ec87390b6d4a161ca833491eb49dc47a527f8ec21b3c1e287d691531f1c9428819129649fc454881512b61f8c3f287230d1a1f5a93fc3a70e4a49fa944c95b250f253c45452858f8e229c4ab83a70e521f8a941c2f307494a060e88636a4ff0ea434887d6a4fb1f4c1e783b2a4f715f41ba87a2a4f31a7c4ad891b929e246a93bc95912ad49d62db874f077149ce2db852f0a6200ba938c62b0df6081432a526f887e11d2341c7930fd11a0634080830d05) (ReplayFast.packedGroup 6 0x516e1248286a8b3092415f545781b202aaa2ac1d10635514e2248636a8a30f4ca2143af875e1d4246fc88b11bd513e3ca8750a89b0244017544b8f121952a24c3ff2881511e2bc8552a88b055c09b544385f20ed21a1c34326b94b9637892e4a883094ca07543f86ea50f647e87a2a87702dc36d824905b20a1aa1cc82512954cae99581a0a86f020c03f859aa50b1dac94254358d760a1aa19c2f5074d4cde0ae813c82f705ec0bc83b1266d50c634987dea85f0be419a53db87ae4f6aa16c159026d4fbe28f93eea85701e42cd542982ee49caa13c4ad281150960bb928ca847090417983aaa8431b64a0fc3ef0fb1507647e88aaa8370f9c3ec5419849a0ecaa0bc09b01995056126940ea82707741415411895a16c2a07c3cb25a1503621e844ea8170ffc9e954098db602dc26954078ece4d72a02c8bf11b9500e32b84570c9950062ba879e9107220c3eb53ff8df619329fec1c303c14fee0bb83cf24e54fe621c846ca7ef188c48d53f58df21e3c32a864d045a1a2a9f9c22d040d4fc608792cea7df15e42a853ed928e4fae3cf93e9920624ea9f3c93112b54f961b88332a7c7026406353e1821e056c09b53df84721a129eec7570cb61e829edc24d07714f661e983b8a7af0afc160825104154f56445881ca7a7094c1d953d1813203329e7c0df279b207444582d4a797196c977c6c925dd4f26112821712714f1e4068832a78b026406453bd85be0b7404253a385e60eb29cbc0eb01954e0611781e8a6f708dc342537985ca0b8c0425365821e04da9a4c7590afa1e7a99fc81d11160b5a997c5e525ef14a42d852ef889218ca975c57b0f3d4ba612183aca5cb08fc48e52bb82a24b7295ac5790f3d4abe0189380a5071f149bc52758fa24cfa4acc6f125d5253e3e392e49293189497b49478f024cba4a0c051257524fe3e992748a2f0fd428b49398c4a4ef249bc7cb250524d60229364925f18949bd492d8daa4e8a495c6d5272d0aae02782aa92471f2c9a449218db64bba48fc3f325d1244e10d92b49223060495746418c4a19021d4c7cb075118ce3118632823f00cc08f463d8c4a18f20eac03503a9075e01a81d683a700d40e9444b806e112a054c0310151029601880a4814f00c405340ab806202aa097c045025d04b6022812c82630114098412b808a04aa05fc043017d030e02180c28183010c06040c5808603120fac04703e907de02381f683e7011c0f944638092118a232c04908c91186024846088cf012423347e38f8e1f8a31fc6250c7d21de4a7887691f7253c47d482592b22092481c959120523964ac88e48023248c0084871924621c2433c92310cd20b6491882c91ef248c4894837924620da467c923119d203e49c880e919b24e448848c592722312437c93910dd212e49c884a908324e442048bf9272233244cc8bf1131224e45f889290fb22fc43e48eb91ee23aa48ec92d123d245e496892a91fb250449f488f9282223a471c94111c523264a088fc917b22f44644915917a245a470c8bd11c1234e45e88d291e723cc48a48b991e622e2445c8f3111521ce479887290d323cc434480d92922032461c949118522ce4a488b28953251c254480b928e202a45dc947117521ae4a3886a8e6324dc39848d5926a1cc2412c92f0e611a7e490869e9047247434f44a991aa12a2033c82500cd207641180669037207403348119036019a008c8110021204e4098010901f203c008480d901a00429e1c1cd0c6d4c3e36f8625261d23c64ad894f11e216a21d2c7cb07490eb63e583ac874f1f2c1d343ab8f960eaa3f3c7c70fcd16a63e485a88c6b188c31a46378c4618da9dcc05127714ede02593b6a75f18b49d752d7809a4b5a996c04b26594dfe315937ea6471b6c99152e78da64b9a9a0c05126814d1e1249346a59f013496742af84520aba971c04f25c54b8601d92e08c8f01443235311849a4c42984c6ed26114b563e892d4a5a31f4c96852bf844e4afa951c2392545081e02782068413013c104420b809e082a107c04f041d11c6028847088eb014423a446f80a211ba236c05108d911ce0288472a4df014493747e98f9e1fa2341c7cf0d05078e01e81e28b6b1f442da45b38fa216ca1ddc7d3077516e63e885b88b631f442d845b78fa216da0e5c62f0395110e3168442819b012c06646558c56195209cc04d027104ee026813a827f013409f413d809a04f2065c04b0195031e02580c68193012c06440b9807202e2093c03b024d04de02681368ca718ac32946518c561942327c62b0c9d1936315864c83c300f40f041e9807a07a20f2c03d03c9079e01e81e6889f00fc2274453807e114a228c03f08a1115601f845487671f4c1d943b58fa60ed21dbc7d3076d0ee63e983b8a4ff1f1493f47d98f9a1f629ddc04b277536de3e28db6803f00f400f538b8daa4e2a998c7d126614c6e027931a9017202c008444188e218b42208750a7831ad412c82570ea214ac296802ea77f06740cb809301714ef6373863ea77703ac9db53b9887e11ba9dbc09d01914ed6025804f057936de3e487cb1b6d4ece5e385e317a94ec636581d104d54906028856a9ccf1dec3be8e66871f0e3c92053af8922125c2215241871a021200fc06d003e0792859d0b32486137c92053ad809a013c1b753ab872a0cc240cc7c510314ea693b88f8a74b)) (q (ReplayFast.packedGroup 6 0xdea693c62b1a4e112470d8e138cb23852693c6650cb611247094d258c56348c693865f1a49573e08c930aab9b5734812848120654e0eae793831f5d57b618c94848e371c6c34055eb8ffa1a02af4c15302963ccaaf3c3570415579607295c4abc700f401c8288abaf1ad43a6862f0e6e0a1c14195812bad578606c95df81160292aeec62f2945576e0b1859aabb3038c06a8f0cabaf0cd40f24d319a6234b2aead5d51e4e0c4c78e55d5862a0c5c7ce55d39f6e0c5478f55d1a002181c80255cf843e08647ca55cd8912121480f4841908222d2ae5c0d901c23ba2a62c83f298957261939584ab8f011c0218efaab8b024406355998e065662ae1d5c31fb608547e455c3844608647d8559b8922566a9efc71d27bd570648e88ad075556fe14a8f14aa371afca8d4d318cb234c2adec65b1a5556ee0688820ab734d6405f55b7814a56d641481a2ab6753ac42b55858c5e5612ad8d5b11d2e199474f55b18cb6197c74c488da5322232ad7cf591eae0c5c78c55ad8c623e02ad5c145025956a602480451e8d569e39f874b0c5618b4237856eab2b5694aca8f8cab4b1814301902eab4718bcad0c23303c9567e27c8449203d56763168450ab3718ac316855908e1566614a82d0ab2f0d2479d55958c023e1aac0c03b2b01564e32c95919f5e3cdc18b8ff0ab1f1254228558d892a03c4264851a959718ac03b807500721a14359862b007e2b2c5638ad109aa19645408ef1097e4092ac5d3b5261556260788512ab0f178c5de558584620792ac1c95d2639393e3ed93631c9d40ae7bb8f6d062e3c6a7a7d02b206a15347a755818212024c985557f8c56020403f8684aafb03dc28c557b82ea05c401755798dc21dcc97f540588c2501427e5577903a228c95855758d421aa415f4309838e0c22ab9c0f50a2555c641f811eaadf08ac10552e182ae4b82ab6c1bf03c155ae11482370ca555a617f879706d1559e182825707654fce32a93f30c99559636d8288aa231d5ca8851c9a0ee472413292008e2f1c7c21947118e2e1c4435e5563895a16d2293c5270b5155863bf92feaabf00a40f2555d906e2152aadc78d06d1556644187de928f18944a3555782b204e2aaac5e90fd1554ea998704a7db1b8c312865f27d955460ad813c914f1df44535369903e4da2aa7c6650f3d55361898634aa972574aa4c8fd0f3d551e457896125fd55162f292d4aa87543c31a55418bca5042a9fc0db059e02947288886aa7b543c3cf553b8f3e4fa431e5539a5fe1a541d25537911e23f49ae831d0a6e1e8aa9ac7a12a6723f449455318f2a19321d1c699074624c2a97c1d111aa4df431a552da90e4bfa188c311104954ae24c8454aa530bc4412552788be4c242f1895f11ae1392a92c2f70ea1548e37086c309f21c12a90c2410749547e32b82c50e0d54760df8206aa371b843b9866529f64bfaa8cc44509a94f964af895d26fa23f431a87a1039a4f92a8bc7430665541ea83895eaa2b23ec4934945928a2572a89c6650c6a543c3d055118cca18caa87c8fb1279519e9be9466aa1b0bf40918334aa170a2c14381dd049e00baa84c6590c65541e48b8706aa0b1d043e155038ec20f043eb4c9da60a1f7a4f8c9ef13e250a464e53c3888a4f0aa80c16b075953fe0bb94fd8a524a32a7dd3050e0922669d281f1121622641a74c5fa9f616ec2e48c5ea9f7315c2e18c6aa9f3044408987ad8f6a1eb43a854f781a60682a7ac11302221d4241dc8d3107553ce128820129e31bec15d54efa9d62042a61c15d2985512e342944b0d15135e26b86a7099d217e070885f09f953b608f837b11462112a75c847025553a601880dd1021131e263844e8c8b191423754e78d521aec26954e5864e049a428c8d310a1538e37c87e885a3207444582d0a9c303dc28d54df81e21462a6ec12b001e07caa6dc6a10d5e134a629c57d0aee314aa6cc08300f61462418c08d1061535e23f881ea9ab1e5c37d82050c9d534e35386bb050553461c88432a99f1b641b6c76d0fb10d961b6874306c9533611c849f0f821a2aa65c14f01fa153409754c98c2e146aa4ec0e52939045608a8750a98f070c0f254c5823e002405254c38abe04e2a60c6170b3552fe00480a6a97b075ca5dc1f710d62182a5cc869108952de1a481b703ed52d621c8450a95b0224a5654b39ca220caa58c439089d52be38c8518a95b0304a55883290a704140b6812d1096214aa55ce51014d52a604880e501911cb63a6873f06d51c9e393872d294f4bfca52d2890749528e11781e4a94308c40f1549f8f1a0d9a989c03f2625527604880b89ceb17242e18e74a93714a42b6494591fa1e82475c8eb12895266412893aa92f0414095549581aa034c8b85493811a0302a48c0e101ae426a86dc033006e00d486d548f890e40ca7e2d0291f8a18ec81c548d8d9e1d7c3eb548b8eb21d9c69c54898ef64c74986892ea90f23f44ae5485836e074aa41c27703c5520679b83191f5d51fe22884cca8fb00fc01c84d0a8f71cec1dc546f85fe51baa3cc159027951de37787e6a8eb087c410547385fe0ff41da54718d92514aa37c40904a60eeaa36c7730fc50dbe102836ea8d7043c09c494f8dde253aa34c2ff07fa0ecaa33c1cd0c6951960e887650c6924de1e08936a8c70f34a0c54618eea4d72a2fc3010411517617b83890665) (q (ReplayFast.packedGroup 6 0x5c2611c868aaa0f1b8435f95790cca541ab83c65b27494ce637d94d5040a195c99c570584921b5435e5703a4e2599ca6a57018eca1994b7a55418a525502a51c6db2aca528c1435535aa6a1c1aa87c6cb0eca1994b7a950f28c95bfe33296feac031afc32c96012df15bfe1fc96f5290e55e2b7ec3c5047e0b1c93f93b1110721f44aa450f91064bfa286c50d0a1d5beea81933b126d5be632c93a4aa430bcc1df9520adef004442a816cadeb0dd43bc87a082f71f4c0bd52798f8e49e2ab0c6c12ac15bce24d9632917f037445f4117828e045a191c1610645575e35195d68007012400154ed829a53b29e0c7d3278111060288440aa8f1dfcaa35661820a5982b4ec7732d39549e0a281a2a9ef0544a7b469b8dda549a1d1c69b074522663c18898a9631254a5847278d261c9ab76c2f52dd95a4624f9690a6a701349a956b987de5ae2b10c14d2c415a1606b9684ac3f036cb0f562981ae58a2b17c0d72c5d588e0a49622ac4f035cb1355ed842657b2565c6a3159552b606894aca96b1264a5a53dd8eea4f72b5bc4970b2d15860ae8560898f08ccb6e43ed893a131a1b6c3ed06d90f561ea96b6ac8b059cb22567582ae592ab18c60b2c6159ce11c9674abe708b4b3955738c3255caa42c2132909544635f9510ab731a8caf954e582c25392322c4930c89251e3748946a90708bca41549581ae5252a48c0e329214f263bd93c8a8770f8ca1d49398ef624e249ac143126924be3bd892e855708a4155491f8f96247a442c0d505aa56e4442551d844e5472154c0e905515bc624694b4addf125cace54e38f1e538a9dcc48f2771191e2468646a57f00f495f554787ea551c4ab56ed84820fd41d252798c4a49e498e56c585fa5b12981c4ab260605bc1dc556191065582b75c1eb06cd1a363468691294d5ba63cb8654adcf127c2cd4567a4e208142b3534d846a4d32b72c22f03c15b8e24e871d046e1a2a2b0c56102755b8624380e310215b7e36b87d8adbb126434356db8f2a194ab6cc0450292207ab6bc08300fa1bec37982ec818706dc0ea400d801a030ab6ac0eb27895b4e2c4856aada31b5439056cf81d24f8a969c82925a556d6ada968cad9b1e2c2b956918e321eec345529d81e25a42050c2372539027e050809f0d795b2e25a9662ad9303d428d56c78992598ab62c2fb005d5b0e36986bca6a705649a952b7a7b64adcb60c17302de4c2ab5fc62d0c561d2c39f85692d7b123c23745dd97ae2f242ee8be485834d6442380c1001204aa15cc2c10d620ae2b5dc6250dbe4c62b5cd4630db21cec3ec56b7a5a21db435487d8ad431e34b5056b592c21f92b59c5b50b6e14a42f956b18dfa101c1298431057d5abe17f83fd28c5158e0ac8563027214c42d844cfa96a133ab56d37d0c6d542617f93d291eb1afca844609a64e23d430456ab81ce4f122b1c1590ac651ac2db56a98a5217a42d856a785c24d12b52c38325995a8e2188720a7db1e042bc93ecad430e2c1b4569f8d82540ab4ec7552ab15a6e1218516a17f42fc93384df24c55a6632d8948ad2f120421a84dd2c9922feb1f84dd117d5a564778584ad2703849b45691899202e2b2ec65b0701045e1be965d0255045608b8114ad1f12f4b46c08901a2029a139c2730d79118626e8460ad17007400a816309360212b44d5b5014d5a1e2488084ad0b0234b14563b828a58eab41c8d300cd5a0625a80a6acff1ecc3d594f4acfb211445183808517059c2cd428185021aa4145567b825e59e64288464acef1e5c343567582d21f041cb56738c96082ab38c64b2cdf124c237566d899a37e2b35c48f08d959a60b487c1093e165ab33c49308d956cead981a0accb007400a849526a5598e21c848d089d590e24b859291b7022c05348bf91ba236c45f8e512c86118623d8460acc305149ba812cacbf08e4042565d9146213ab2dc0892cb303440605657a9ea04e2b2ac1a126520dfab29c35b06c21d42b28c49108d9593e42c81aaac9b153c230564b820e04e2b24c233254d591e4de89bb0109591624d86190b31590e00680a6a9af0124a6b5641802a007404243298026006c042432186520c843a8563f88f6137427e54c59ca25312b1ec4bf014d58ee022932aaae7126cab956398876113ab1bc49b0ab211b2b1ac2390d0d0c8e093832306561d42b19c4c908a9025604a80970d7958c624d815d0aba164ab17c4e1018158b624c8450aadb089cab6562b90b60682b14c4df0181589e04484bb015158960ae946aa99f00e40768084a993126ca64536787d6533a6fcd6251bf217249b356258b8637e2b11c54d0259130e07884c3012e02e2b10c0ff062e047ab0fc2650151385610b8e14ac3b05742ae8138ac372074451837aac3321cc0fb5617805a00a42288081024d58560a2810526ea04aa2b1c563022604e2b09c10f25ad4a6e03e929aac23084c0db81d68007233c410800308c1583e06f9368ac1b1464289960b8da61352154c09b0552031a9fcc48d27f14a7607b929cac1300dc2418820ac0f023405f56059e3e18ec79656038a9a3d4ab00c6352bff23ec48255fd81324c2aafdc449204957ce35a95f2abf30e24ac255f7809a013c39655f5abaa3e647ef83191e453c360698f0cabe70a24aee8286abe31c0c7c3541f8db21cdca0f55ef862a053408f4e1b828603f40954e15868a) (ReplayFast.packedGroup 6 0x5fac9fc97191bfa19947004e3db06e38f4104583987865232c1bd5550d5e5aa2c1ac2f32872540aa78c24905b253c2475c7591d4a396474d85790eee511c33288ea9c7b1bf42e78e3d28764fb2c19c6bf1239592ebc881252c965a92c18c737257e0ccac17c5c317b160b60bb93daa7db1d646f28e011bba4fb46ff582b8bd21bf2bc6c3012f1960a6a5482bcb04f52a41435825aa56115424a872092474cec491582395be2b7401757f39a8a17346b756999b7a36fa565c7d1275a1d44316862f26622b2cabd4e3d8b9a396471e8ea11d36147c2bc97f30dd25a62c10c6bb0b6d60763e885290f326072c0fc03d00760ce2c0ec76d2a49601e61c8c6b18ce1b34c0355558f225552c0dd6752f216066377850e9983330c3328cc0b02f1bbc97f579ba6625e6c2db5815844e0822ac3d587179932963778ca4b0271b84360850eb0231994c07d511301b14f43cf580ba5c20da2c04c33b050154e6455895d2a711c9e34c8726b00f1b842874ca58dda3292c02cbd93007170c5f7580197e22f642f08bbcafff36bc2e18dc28153022406880a8ae0b1bdcb8257fd892e166a04fc09f02f90f6e1ed817725155fee22b97eaaff305dca2857f7895a5aa26decda31b36519c6de57f5aa6e2542981c3e926055e6e29785312f361af2a3ec077007e00e4038960d28f95fce22b845f24e23a82205c2f907a6102a981c2db04924c82490c3e905f2093495b892103ba4c0abf8c16b032d5fbea338d1aafdb5cdc9f9541987b25062a8cc0a32a315c96bb384d4a7a7195c32f94d51d2d34fe3ac8ce91b7634fcb8082f10c461de4b92440b88164f4aa94c7792a510e1e17b8125070e0cd2bf5c6f90c995fa63bb97e7a9324ad2bcad79502594d46406814326a11c2e162870aa58f4b1c2b84d8b9b16171c2e08dae9b1736342dd8d8aafcb147ca23545984925164b9694a9037e0a12bf1c5070da65f8625684d2afbb5f744a857df82ee094c9ec57dd91fa5ceabbfd77f12a55f6e3cf97d98a7a18caa30c62528c14f063cc93c0afaf17342e18dfaaebb134cbae84d4afab32fc1028e8aafa75b143a857d1824a592abe7c75f0f8a147cbba57cd89d6187aa29c1cd28a5492e381924aaf9713bc921549b8b121e2ca4d41cb8602072c0ff81c10d5e5cb2a8fc2012a3d5f26318844aaf8f00e401d8194af8b12249b455058e7254129ecc2f927b15f0e244881eaf8331dc32c8c7aaf7f1e2432657bd8e761d0c3e157bb89ba18f2bdcc79f0a6a5442bdbc65729a95ed602780510ca921c60f9887110995d2e36f974aaf67197c95a57b18ef20bc4a9b57af837e0daabd6c6df0cbe1dd431f5789a6fa5e22bd5c3d328515ea60bb9544a6b74d6c0d157a781165a2606c9688af4b03fc08f57a38cbe1dd43d057a1ae325024bcfc6110a065c6c22857758c4a5dd2bcec87310254e4e015802d27255e6e12a8251005d5e6625984b12d8a00bc0ee8332a8bb1daca2e57978d9618caa73c3e9016e539c990579580222132bc9c5e52e395e4695f8330af1f14a43a8578d860600ba95ac75925695e2e3cb8652ae771d64b9d578988925442bc3c4a12a315e161028366af031994bc057838dae0db295ac77725695e0636286351202232443e892904d61a54383577f90f609b247fc6c503a21994a8986350e5223fabbec6bf0cca1c12bbdc6e30cca1afc22484ef2ef35444bbbd5150e095dd63c0935caee707ac1b88366aee3197c7565769816e06bcbb4576f90d2204abb6c6f90f1e193abb5c109024d54de3ac9536aea3125c22756ad888a5ab20d7c3e9035e0494ba650f3aea243cabb4c6db0d62536cab295e303be4a7abb3c6a70d760a22bb2c4d7091a133abb1c03d00720a02bb0c17d0212067237ec6fd081a1a0abafc0b5015e031aa23c777288d5d762818450aeb702d426b52ab8da64aaabacc79526fd5d5e07780b88da31b4448e575583ba0a22ba9c185064e0a02ba8c53f0a864882ba7c1df066143ce877853d21e55d3605b819cae97197c383574984a60eda75dc5b30b6a1d3c35d83b89d633ac432d8ebaae8f199475f44cb8b2e187a262c4c509961af2a89c6bf2a255d1635f86652a225d0ea8a8706ae83209447c443b8876114ab9fc6e50e0d54262049508ae7b019c47084fcae771ddc2bc87a2ae73058c093573780a211ac01757358cb23b0ab99c4eb09ad240e4818924ae63057409c54f1840a53c21b7c79706dd5cbe32f8eae9abb1de43bb8d5c91d723ac3cf572d85764cb416152c9a5925cae96b8572a7d31dd436f865f0c7e4fa43d057298d8a09b2b93c4d709a600fc2555725927a5c8e3e485211261519e3ac93ec912f19943ab86bf2a0e55e4162895f28ce0a0a1a6c24305ea07c41a6829f1102225aa8bc7332a2d504e1259412ae434df448b863504c61c1aa8fc6fb0576547c32741cb84a207fc0e5571f8d8e1d7431a571dae3655ec2d985b50a6212cc017571b8a5e12c42d85719895a02dc36d84d4ae2f0be49ed529f8a124a7ab8ac4b1096655ec0178123032d5c46b88874f0b615c4e19894d3050206142db570faa0e55e416482cb12be5c3c440804700860a92b88c5b50b621ce4297833303ba55eab87d57912be4df4a88895d11fa541c33287732e161e7c0aa960911424ac2b86c24d05055c2e33296f9928a55e243fc1f110fe5be2ae0c7cb2b81)))) (q (q (ReplayFast.packedGroup 6 0x13540e686c72d5a257aa53c2f52ffd2356a2987f33006529c3bc8db711aa39dabc0c7590cca5ee246ace790eb25e0446a8e730a6654f629c9510a67709041e1983926760e92a88c6652a7a544246ac6c10eb22354498937d127a39cc33297daaf03188c73954a785ea2e5aa29c1291ade170c6af46d189461b429e5c75927954f4e94483aca5b707c4bd6433f91fa5f3c19f973aa5ab0d1c3d14e3b8ee64c9a453c6e1114d37f63ac851f2fd1366e95f836a99871afc163946510f321e49d8491b858e3f6a46fc16b0b9e16d2448c1d128ca224418f488d85e609040e883ab111a0c7a449c6f30f2e38f2186c3f70dde090ca534129b0b62f9c35f891b0a4204a4c26877307ce1d6446f83fd2d5e0bfca0583d5166e2d445b581d111260b1ca89830d2f01237e46f8b96861f199435f87730eb20c3a48dc129309a237cc2d83e712362b2c72b8bd899830b1ca834acb9b5e2b2c6c6977b1b352b2e33286bf0dc21dcc3ac97830dae33a43ec87392822173c3ef830f92be2574c2b937d11fa18d418787a0923739cc72b8dba91bf61343b987c70eb2246c5ec852130b61b845f386230d7e199456583f719820bccc2b935d2e46224c2e087df125224f42f087070e0a1e7c3d080e30afe088416788df09f9330648d8bd9025217045b5978317552b2e33287730eb255e44af895d26fa23f4c074a218dde330ca1d82d90492380414186c928a50de61df8378923761343b9833d0eb2246c1f8985b2af2257c4ae937d11fa2b2c5f386652e16541ca8d98572a221e7c11080e305e600dc241815506f6288496d4acb82520f9c4ae88fd309a1dcc3ac936705ee5e0c3b6836d07060e1cc2e86a32a1a0cccc0e92bf02720dac3cb8acb0cca4f92565ce552f663a5a48dc129309a1dccc2d86e115962dac179985f12360fdc5f398570fbe173c4c8899516a24b54ac3491b85e61b8438087c72af2257c4ad9857122e37f436198611c76128c277891b0e0a090c9e98cc0b0c337f43808e3b0a2213bc808585f85e60f9c37087730dae1f6439c94110b9e1f7cbe8d85717cd2b2e3fe8acb2fa1617636286c31871616e09498598ffa2faac2bc6650c461dcc3e3875912be25749be88fd2f724d72a97c6bb057d224e3b987c70c461994a97437985e609043b987c70c461b2c0e888d50e624df443d8893115e51949d8826f06360e94336866b01b60de41fb93ccafcf1ddc3ac97e6b09b61345f857d187ce0bdc1c1876d26ce0cd419997d130ab4afc1b258538756614694c88f8959714a43cc82f70eda2b2ac27c2f707060d9ac26c7eb02515f9e31186652fcd612e37687e6b093256c9439520b08f1bc42519318b08b0f8cc13412982522fbac1dc2e10571545e17f8e95879e502a6dece95026104a66de83fd1b7a04a4a8b83f117e21dcc2019844ad771ac41435517861636f41f8980502520cf43ac8bf10ee6100c1ef8b51172e1bbc12192ff12be256c9be88150b9a60e45d58b37016e5c645f384450d8e5c3c31b8beb039a24b26ded8051cae36f29d6c6d50509405e0ff83669b7b5aecc1d90171b7a17345e6851f0f8a1d645cb8b6b17560fdc1798b5128762cdcc1c895111fa518495a97b717d136f609496bb3076405cc0285cd07060f7c17b8b972a2e2eac1fb836716a250ec6de5017a75a5aec3b99017308b2e5c5a88b6b2df60f04179868ca02f1e6c094983b0ae260142e68bcd0af2202480b98450b9e1bdc3e88991132a2eacb8e825125556116c1d984517994eb6094983b275961162bc879b307615c409485f3248d4eb6c0293ad2a2f0f7c1c182f70e66545c19a981f2fa20d9402781bf30894eb61ef838305ee60ecc028129275a5a941b397d11b7a0cc401e81dd308b17ccb8e58438eb216041bc87a2b077601472b983ab08305d425985b8a5ab14a496a85b12e3a05d40e5583f83fe5cb2c1ec65b127160eec0285292d761dcc3ac85cd30762e5c5de8b6b17560f0417986ed095a4a342d8816b0b9e1f7caac895b0d224a1c1d5583b8f3214a417b83832d4a4eb40998be7172e2ef45d5983b0d8e1bb42568b370b620f0c2e7969cb0770f7c2569719281200fc24a937908665c4c0ef9352b04f0b9c36a93470492609abfdc24304823314a1d8c6cafdf196ca3246438dce190a9d0c3c304821b3c9d056bb82522fc2b4cc4d527874f0c496412997de04a472b982eac975424ab382089caf05dc714c3cf28e536f61c1964a82531014c028129306e36f45f7879307c61fcc3cd8e290df2538c2e78e570b9a363472cc4ad28125c6424a93f927e9395e5f586c1179a38f44a8950316d538f63bb85790a3e239c47e855128064ad2714c7f32d321fcc681cbeb0d822f3471489512a065fbc6814e298f8a1e6c2b88b6b07820bcc71e4dbdb00a04a4c1b8bef0f261fcc6de94e30b9e2fac3608b971cae254447388fd179a147c2bc8777256a154432b97fa9b7b1f143f98beb0d8236f472b895312a2252c48489170eb22dac1798e290a3e5dd45f44e57aa0660e46104e299c52314472b86e304821dd432f96bb0e0a136431e4e3d8eb2147c2bc877720064d72475c8fd0eb21dd432f94610a661e7a094d8050f260bdcc1b83df07065a943f9836702525f44bc8833103be077471e94e30b9e60ec72c851f11d560eea7185cf0f262f3428f944711ca24ec2e692b50cae) (ReplayFast.packedGroup 6 0x14a42998cc51a3a55e4631895b077a0f9c94396ed300d34767038e9d2ef638fa631c529198a0bd412783f12af2615c74d8c631a8a362c46f4cc59d4a3a9c63383e71a8a34741df87268a6714a43bc824f07e212b469f8cc51d5238fc2998e9c998b12b417a8779049e0fc46818241198934fe7538d3f18cd2b2e2ce8dc51b7e370c1f38acb1b75327e34f8c138ffa2fba34fcc13049e380480a8407172e0bd4981869f17d62f9c3e286230cca37f42e68de48d3f2fac64f8be70dca090c36085e90a521f1431196a90b6612840b5869f115e247a64fc5cd193d4c0e3bc8759095a5c64b54844517d62f342bc951117cd48b63329778a02b304c3ea879b10113a7e37095609c5f1994b904c1398260f8c7004c138fe6380417386d51c5e093c0948759081e092414181cd172e0bd474f8c131a4225441ba83c1111e0c6a74fcb6b1d330f043934e01849e0fc45cb8e01166d3966369947c9c5f093c1f88129172e0bd499d8b371c5e39562e68baa9c5f4c0c3f9840e9c030bd499d4379ae6e1952127c1291702093c1e783789bff1a84a6d84d5092a1462567c06b024d0de656787eb17de170c5ec8379049d35b611a92c099271fac5f74acf97e2324c567824f0ffa5ae46b44acf849e324cbfc94492f061ff46f78d6d159e39da6f7c5c11755324ec018c9282f30c1c0bc83b49b6f197cb7c4d6d87f22d426b4cbeb17ce2cdca878b6a9abf00fc01c84d49aa7166c2b74c9397b2093c1e7837982ee0ed43a7837895a70fe4c0b437982ee60841db424f849e0de43f58bf08e63147cbf3453387ce0bd4bbd8e072f064a2cbfd8d2102d60eb4a0e970086f304a41bc8d6902520de412783e7192635b42998d5f0e6238ec2f08d52959f37bcc0085110be25f2c7174379972e0bd41bc83f514435f44abc4379849e0f9c6498759172e1dcc2998e77049e3a641bc8c670db2148417a87cb0c46209447c972312b60fd451092fe86f314843ac8ad3159e0de468e97830b8238026c5d8492af135ae294944e99c312b4b6f87390b6114ce094853317011cc633286bf0ee604a43ac9857061e0bbc670876d27c91c9e1ba83f505ea1dcc3e595390e4e5ec2299c24f19262e5c17a83f50e6235ac1ba87730f961d645f59579061e257447e87a330c214ca6b5d85f30b11cc65cb83f505ea324c39888de9aaf3a6470093cb1d3d35163b683f505ea1dcc9b387d9198a1a9c69fc2411a053116abc931d1d3d237e68e8ca51a311cc65cb83f505ea324c127873126ce3312398c24f0eda0f845cb83f505ea1dcc3e5875904821f643538d030a3a14a46228731126222bc4ad83ad11be1652681c3f505ea16c42db85cf02d64f4c3f14cc598ce318c652d8572af1324e3fe824e98cb0904aa34c458f3615c431190150af23952525c65f0ef2241c47e97ad068a1e82524c51f1c76257447388fd034d274e6d781291b161b5c1b68d3e867f128c382940309c9093e5f7824f172e0cfcc17455387be0cd20d3c7790af25cec1a38552834b069402d81a6867f04a45c08a4913a62fbc3f98bcd0a3e292c4a888e711fa0cfcb9d8be9068e538c2e79446949760e45254a4993a604a45248d6f1aae35c41fb8c93188a252c93b93091aa53116c1c85cd185a50ec6a24a4993a60fd47548e5b07ea0fcc6628a49182760e42e68c6d2876381a524c51f07ea0bd43bc87cb0eb225449ae86231d39274ec1b812917020fd45f848d584a2547a127c24f172d14ce299935c849f093c5f7472981aa4cfa127c79b11aa329440487291492093c379862b26761de43e581290eb217344e98571188a31946098de50a3e15e480a935d12ba4c246ee4c659c0e304ea1d8c12988b1e6c2b887790f961f443ac8c6d18a230e428f85792556405411e935d115625741d6859502d6173cab149d38de618ac29489d307c6609c5d58c1387c61bcc05b9719284e24b4b7887192a3a19424e9c7d118da30e4622928d25561bb40b5823d0a2d093e99d87590b9a340c4e983e305ce5d8c1278acd1bfe50ec990933d1825093e3e58759049e381c6f2931d0a3e35aa127c2e707c61f2ca1d93211826093c125851d0a6214bca3095833045274e3e58c6d18ca274c628931d0a3a35aebba895c9a0714a44e983e305ce61145d58c13a8224a3499085cf02d608f41d688ad115e24244b085951d463314b838e9c93a71f4463689d313a2319461c86e7263a4a344ad816b02ea05c49438517123e4c2c11e8c130dee4aaa652c7290fe62fbc99d8a4b8f361734c1b8a4b166e39645d54a4bb06e17349f68a4b07c602dcb8c94271a06125428c80f501ee067421997530331292e6328c671872311425694672d523142524c12917011ca609482f50f3632946b8880902520bd41798ce107be292c5248d6f0e521f443ac97f31b6e35ac31586f3255648b43f192ff0b9e1bbcb8e8251192548b64af895b26fa2054c1c8c2d1ad25c6405b86c7278536de1ef8129263a257c4ad937d102a60e461680b7125a35a40e6865b2e3d32963f9812905ea35b41798ce107be35bc3cd97f3095a354cb5485711aae15e4a33922d1ad60f0c616971928125bc424a93f491ab1e6ca2988d51012600ca5387791b6e1d6473c8daf1cf64cec62b83e3194a34441ba83c12a723fccbd84ca58daa0b9c1f18e791bf24c0c99080b7194a1aec4968e7325fe)) (q (ReplayFast.packedGroup 6 0x1c9c1cc801a837306e42dd85b48d33546c3008e328d271abc26a434f8f961bbc121891c837306e42da834f07ea55e44ae88fd05ea171c65287790d261d6493d46939a265e0c6f8434f8b6a06e43bc86930eae15f4407869906ea1e8c49d92770ffa0d3a407c5c70b691a663fe8d152f0637d2349c1b917b516d63ff824e8b571ffc09443c98eb65bd21d3c1492f290d3e1fa83a6848f1cac2d387cb04821b1448e41b98e4e1ffc0dc928b02d60d3c123824e869f1c9c0dc8ce10b9e16544ae88fd0ef24a2c2d584ad1a06090412196df0ea65e0c3fe87ff049e15f43d18375184e50ec64641b98ffe06e4127824702d64cc41fa957912ba23f412787cd0e4e1de43cd82f50f960cf43ac857d194a1e8c1b8837516da1db49b3836d2a1a1a9c2db85b50a3a1d3c294935d258e0ccc09f8f4b257e0d247e1424785ea0fd4abc895b250e0eb41208245048e1a64a19891f12ba23f444a87d50ef21f2c3ac857d194a4d743cf87a30a4a148c338865f06ea0f2445a886f03ea0d3c022880f13aa4d9c51141b98ffe1ff4127877905ea1f2c0dc816b0d261a9c2db85b50a3a173c2ca8e5b12b91a4e2be87590e4e1de41b687d90e7216cc2e78cfb0b2906e62be875907ea1de417a87cb15da1a9c36c86930d2a090497f89dd187a31c44ec895d287e06e2349c3f505ea1f2c1d685171a0622ac349893295db15f43ac83f50ef20db4576869525fe33ee4ae88fd0f460dd42e38cfa95db0fd417a83ad115e25845764e5b8eb24d7431185c71c1538ce3ab954e95db0fd457692fe9c030bd41d6891f182b090460a4def909e04b26f3c2490dee0b6c15d49478cbe251a67bd57925fe1bb4724472787be0f9c3ac83bd0e4e33dc1f183bd18520904aa386ed1a1536de37685e10fcd33de3bc868c98c71bb42f187e6988b1bbc67b468d85ea0fd434687d7188a318a6b4c7950df6193a699c07b00f20e5a13cc27104f21af2336c17f2e9e02120dcc6230eb2257c4ae895b26fa4d7494392ef28e2149429183ad0cda06e40e982472edd33de3768cac998b0424b9c46778de619421bbc6770f2a1bcc234864c80371f6c094801b06ee30741fa82f5194a2f6a60ec80717bd0e9e97f86ed1c650dde3ed801b0252201c1d38d691a660ddc1fa88071a6655e44ae88fd17aa5cec1ba8b7286ef1d641fa95790b9a3a6417a933b12ba23f44718ca50dc21f1c3bc8129036a307428f8579256a5cec9ae86710cde0ddc34c86270a2e05ac0cb811b25c237bc2a24c1d983a33dc6628611284d34ce1fa82f50f8e1de43ac8db71a6639ac1ba851f2e7624f449d893124ee1a4c97f4db79d322dba6b4c1290fb6006c1d38db707ea0bd44038d68998b0bd43e38cc49bcb10b41414db785ea0fd499d87c70ef20cf40948759036a36dc3708ca52af225742e688e311fa37946f3851f0af24ad4b9d935d0ce219bc1bb86990c4e145c0b581970236048c0928545027637be01b844b118621640d28f7d1e723e2c20f80450c2e3dc440d80e31f09379617a87c70ef21d6466284ad0c22502459c4db785ea0fd499d88070b9a2ec425697a116753316a0895630a3a05ac9ae86990a2d0e9e40383a7198a0fd417a8d69980e32945fc4cc5aa823a64458c5cd16c50e9e40388b1074e35a2458c8072a821794aa2932f116232863708aed8dda2f0a458c16b036a0bd41fa933b0ef24bfc28b895d0d22090c47e85cd1762351465043a787ea55e44ad928712ba23f444a895f122e0bd465286e1061617943e387790eb206d4aa2816b0a2e0e9c48f86910d32091c1228241079233149ae88b51162197c33885250a4621bc0fa834f008a2bb44054d69836a55149978e4902d61bb428b82430482335c6b48c7c994306d461d8d69194135ae377969a9ad31a9c35d95e30d5e0b64a6993b503ba5c5200dc01b1742355e2e18b949a8b1d643328acb2a2a33163cf87050aea5f32524c0af095e134a00dc129003629224e9c7950ad9006e0bb81b52f8e4fec4e9801b1d7601bc01093d9095a1844354947e9927197c4974a498252324c6628807174655045ce8b931492178c5c84d3f82ae04ea649c12919262e8a68ec44726d1324e6498cc59742327e2e68b8e9927201caa08b9d2af2257447e8b93256a19945cc41298252093c5c04c1391fa1d643118c1298c71a342874c4592961a5494c895682f716b40bd4c13af024d72567c62b1ad5237e37d95308a670bd41d6424f849e14cc2008bf1182637bc56788df0a66093cbc1841f264635a2609c8df0a66093c5678c1317b20f3c210801a9827093c1f883db2f0639dc6889579061e39ca567c7fd11bf600c46f4acb8eb2604200dc1772f8e49cc4e98199003601a4b8b80b8944312b4b5949d382ee5f1c0cb9273003b007456748df8a660f3c5ec8991132a50a234fc857034914ce29987eb0d3e2fba299c53317e1225e093807f03c914ce44b853305ea093c1f88a2117d514ce44b869f0a6636fc4e98dc2912f304c34fd82f0a671a7c64985328e631d6422495108a671a7c64f8acb05ea14cc1f18779049e0fc40948759081e0924a1d82d917de1b649b39295050652a419d92a90e62347444b88df1d2e0dd46db4731849e0fc47538d5727523112299c69f19261a7c64f8acb0f960bd42998beb18c6396c3988e9c98c7093c1f88a208a671de412783f10eb2) (q (ReplayFast.packedGroup 6 0x197c36f95352f46250c48b870501c624f440a87d7121218f431287c5123a10dc9f48215008e50142e685c328ce117427e88dd11b2238443284a90002244c033915f02964382a02c6c10dbe18943e287752f46197ca9a89430b9a242448b891d0c7a1c1421b847b09b2038ca0254338fea3ae2a15c65f0cb23ad2187c30f1c7550763b98acaa8070f9cb6f53f7a84e5e7cb8c53f5892211c29f6c6e129f64c9a9f2d3cd0442088c3d053d38fe617c29e1c22526d14ea624e965ea723176499ec77d264d4c0e3b987de9097212c43794dca5f7022405f47b98f72155c3a852ef98aa550463052c7a84a3682955d36b2bc14aa636597eea4f71d34c185015890a5f227e1d82b2e053e2e3e892aa98c71df46314acf8fa22b3a7c2c40329e1190e3bd86429efb1794a4d4f718d9651927a5c04729dd3ce63ab93e49d4f196c7594e9b8936144a04fc1b507c602dc36d974d0332042404f4e778f1e5faa736c3e3190937b61f98b5c99f705ac0c945e78bce504265ec68f2a051cae6f685c70b9a39da127c77905ea1f2c34c87eb0fea1fcc127857d0b923a6a34ccd0303721a642e48129100e33ec65e8b7506ea5f74b4f469d877e321234cc72b1a061a743ac81b90ef20bd43e587ff0ffa093c2be8e6d0a3e1a641ba973b127a24c474bc62317f539b67368c7d1cc5340e7538e97049e17242e38d030fd62ed275dc41b06653a9e68187f32f063a5c12785c90afa1de417a87cb1d37301c63e8bf89d3317242dd8be29d2f1fd4681c1b90ef20bd43e58e97049e15f42e385c91d3238943fe8d031c3d3a6674b824f0b925e0c3954e978d3a06e45eb8579100e1de417a87cb181231f45fd4e778b5639c267bc08119ed33ee34e81b917ad1a7634e8cfb2d5212b43fa87eb049e38062e385c9176933ee7008cfb049e17243954e6b8b9a2eda72dd6f10c99396603c85129c031ff47004e4980fa50aa70ec9171945380667d824f0afa06e43bc8cbd17922fec6ffc6bf1beb199471995331945340e63e8e1099f71a74aa081b90ffe2edc2e68c0e99ef01e428a4cbd837230224eec6df0cbe2772651c6e309e61c1263ac6df0e091a7634e8c75191b172461e4c7d8eb254f42d04c758d3a30fc5f187eb0d39204e4798812987f16ec61ec7f5025130de600865f180d2776aa993488d3b06e45f2869d13b92b4e17a939093bb06e445548b5a5320eaa455c5c3181d1cae0dc8c0e8d3b1ff43ff824f0afa06e43bc869d1d1e0f9c39547318dc638e2395c7591d0a199435f8e330e6254444a18dfb088a4df436b97830c6a345c0e681d118c202dcb92469d8b76093a34ccd351a52168631194991c650d3e12183a485cb1b8c279977c8373006c2dd82e5037227745f142e593ba06e43bc834f11561a742d0824107ea27740dc82e5069e256c9438e0102d61f2c17a895d0eae1de4311935d0a3a4a344af801b0d3216545da45a187ea27740dc82e5069e256c9438e0102d61f2c17a895d0d3a1d5c3bc862326ba147494685a08e4f13cc97d46998b8e37822dac4f30e11168e27c86c30e110d3e4ee81b907ea1de42d187cb05ea257434e86230ef21d5c9ae851d12be1f4400d85f7069e1bdc17085b5095a4a346818e5902ea05c411e958b255516d617289dd003606e42da82410d3116d64af869d0f960bd44ae86230ef21d5c9ae85a10d9627740dc87271bc21bb42da47278b8e006a2d0c2e513ba006c0dc8698869f147417289dd03720fd43bc82f5069e12b46818241194a31f21a7c2e513ba06e43e5834f18fa09042d046d18dc21c1234ec95b250e0b944ee801b0bee06e41fa87db05ea1a7425696b302d60eb41208c748d3b277400d81b90d391a662e38c3e8b6b1f2c28e872b0b6a24722d3c6c3187d16863958c7d1c3a39242cac6ed0da10d3e1fa82f519490b963ac834f0fa2006c2fb87270ef2165405b86db095a5c64a1384952b3a114421e8d03047a4c8435e82e705ca37fa2cac7790372006c4ee834f0b2a22ac4af895d11fa0bd41fa85a70b42242439387cb067a1a6434e86232e0e4d7428e857d194a147c3cf87a30cae0dc42e38e171c3a37ac17397592a3a5c4a34ec5c71c1d1a662e38ca28b6b1a742da45a78ef206e400d89dd1156257447e927a8b4327740dc8b728b2b27740dc83f50ef216542d085a3a5fe1bb45e345a18c460b64a1d89dd003606e439383f50ef20bd43e5895d11fa4d742e382490bee15f4652851f0f3e38746f586570cb61b5437b96d11c2e22d4143459593ba06e45fc434f8eb20d3c00d85f7037237e21a7c7790372006c4ee943b0b2a256c943895d07ea0bd43e5834f0d221a3c1d6935d0b422f8a1a7c7790372006c4ee943b0b2a257c9be895b0db602dc39383f50b463a0c65e86230d320d3c74684a12d3116562ca8ad30baa32f22d1d43b13ba06e439387cb0b4e0b9c9908c45047a145c2d193f717f1169e4ee801b03720fd43bc8bf90c461a642d38cd6984f16fc2e58c3695db057c0934a238bb634024eec5c900351a66abc895d11fa1a624ecc0352ede58422d3c2f50f962b4c6b5895f0b4e25724ead7f11ad524ce0df95a0923f188c364834e916b237c234958891570fd462292fe8b4f4d742d3834e912b301c407c8070251006e00d81b907ea1de417a87590252170c5fc86232e46256c4038cf68b6b1284681401b8372) (ReplayFast.packedGroup 6 0x130c6c785c31b625504a088da50b9e147c2bc855108be3672261c815089a60e412785cd098650ec2018c2e8987100c26149d59736093c2018d72928b23ac094801b8036113248ecb99049e2e0a489c77527d624e2475c5c9089922de6e4824f1ae922ce1e596af2f211cae450837a8d331bb42f087de889b1db45fc401b837a17342e1801b100e39fa00dc8072ff217dc7058dc92a82006c0fc8b86837b1db400081bd089a093c34c8bf90dc21dcc3b684a9058a07cc1c18b8a8d331fd43b68001181d14e64af895d26fa23f4a0e44a98d7e199431e444d889a1fd43b683df037a000439d873928662c9c5918dd90d7e1994a059415281e51440b7956702e6337c64286bb005e1b94163863d2e8a1dd43bb84451d8639c4b9b8442889b1cec3b68001037a0f7c5fc8ba10d7e1994a059415095209865ad82c7167d06f600081bb8ed61db460540018ed61ce42e681bb000206f4a088bb2837b06ecbfc87f50ed600042e687530c2217940fc81bd1cbe35dc6e58eb71c1a1df434684ad28120f0c63941f9836a0f7c399984f07065a940f99675033a0cc413b9790837b303431197f90f8a2f145cf8bd317120bd428f93090efa4f9a000c1bb0d82170c2e681f90dbe1dd432f82610bca00040f981bd058a18f2000c753000106f61ef87530e6606f4c2796a5175a4fdcc0d426183761ce42e69411175a07e43ba86df036a0f7c3608d451286242413041f98e021dac0fc868103761ce436085cd0f8a1fd43a98bf3089a50445d7444d8cca188cbfc8b9b07be173c30685e5089a39a42bc8dfd24920e6c91d444d8cca12a443782c506e207ca0fcc1bb2ff217343fa873903f20dc41c1844d0cca1cc426194112a82173c71d895d11fa5cec6d286991ab1130e6c78d031a8d11360dd87f507be06d40fc832b033a0e4c21687330e721cdc39a832107060dc4bfc86c10b9a1d4c226872b0a7216c4a6984c30c3e15d43d48943127a4df440a87d7116630ecc1c8d8e91671734b8f8263166114e62e7886f176d11360cb8175033a00e41b887390ea65044aa0974d016a173c308860d01921134437873108d2357436087c50f42250c49e937d102a18cc3eb85390a7a150c71785a1220a0e6c61a486f8ee6251471d444d895a55d426682b9009e4acc100844d2af51cc66bc824f1b9d11a637186e5195d07e60dd87390fea1dac38083df0d82173439981f3058a11a43959411095a4a340fc8611046e502434596d70926126432a84d7030a5e42395d7f9175a12a454a8d971a06353c54b984f04065c742f28de30e561b8c3bb863c89531dcc370863c88d31c040f983df0cae19945d681f98e721ccca0884ad251a1844a0481f909ae536c72d41f98e6602d40c2886e83771b042e185cd0e021ccc0dd865708d2197c3328df1156a2adc73e84a906560cbc091812503e61cc40fc82c518b2028c0c294511b620904c1c83c32efd12a60da83df0e660674ba680b5095207cc437c3312f2208bc45944a98e761ccc1c18391072635849a7824f1b62502ca0795670d521ac435d92b927e511a60dd86570b8617343fa876b0e663a047498ac11bee2af41ef81b50cb212a4743886f07060cac1c883931aca067494f80b5010a22dc326849108d217d430f48b787be1ac437d940f197627546da486f836a0f7c380873303e621bc198819d2e9a4afc11780ef1167193c37d82ec90df1dac55e8ac10e660cbc09181250e6231740fc80a3030a21bca2889531b6a21ec12083c32e5107e645996f109ae07e494f86a10452193a459c64d2ad64a7ca6d41f989aa135c35784ab253e07e4327473187be5da436d9379016e5d9c95c864c83771b042e185cd0fea1dac380875303762afc7408e93158237dc55e83df036a1b8425487071252249c46488150c665c7c3eb84450a7a111c2a181cd0e6210b4198812510de135c30b96e3253e48a484791ab042203641348151255d21be05b818518ba5144c1c8db48e6307cc19590eb299a439a254c6e1036a0f7c3b5873b058a07cc1c1832b1aca065cba6816b18ba0b1c65d940b1b6a090428b41bb8d82170c2e687c50fea0c2c3a984370ee61b841ef81b50e62250c49e893b26fa245c40a92770e0e1c143eb87df2af20b1427584a90b9e187c2ba886f2e3e31f410d81bb0736074c1e38867116d21be6f894e718b11cc63a984370dc21dcc2e187a10f3e0dc429e81f3058a5d145ed463d8e0e5d14494853d11fa38ca254c6c10ea61cec16383c31c5e36c4a058cb4886f170c39897d70b863a143608753086e250c49e8917102a1c1c38287d7058a13acb9094e718c110de74287530e664ad472984370f421e7c1b8853d03e60b14ba24437958a2b0c38087750ef23a2c6b3984f07065a9410181fd040a07cc0998135058a4a7c255974528121114bad82ec86835bacbd6400186e200049f441bd8d821f1432f86df03e60b1438381bd1252241cbd641f387be07ca130d7ad0e7600040f5873306ce1b043e287530b9a170c0de82c503e706d421941bd8cbe1dd436f87072a6a24a446488fd11d62b2c95a83411a8e3564aa08d608003197c3ba86390ed61c0434086c10dbe0c2c3a987390e6e1cd4399837106560c8421797a32a6a250c49e82150b92245c40a80010e0a1f5c0de8261051e038c1678889110e21bc45981f3049e0f1a000c7750d82))))) (q (q (q (ReplayFast.packedGroup 6 0x4ccc195895c8fcf30ec5cd41bd837600040fc8bf502521dcc20381bd1cae1f9c3ef8539100e2e723f3c6ed0dde32620dec1bb0b862fd409487e7100e06f45ef47e78b8607e41fe8b948b0305dcc1093d8865723f448381bb00021cec399983d2ee64f720fcc1bb03722fd4094877300021db4399858103f22e2c5ad8403080e613c60081eb0cb61b9c31f890712ba38ec19541f983762fd4094800103f21b1cb4e86ed0dc21b9c2c081b90fce201c5a5840717f91f9e4038b868b0300040dd81f90ee60fdc37787e712b620549cc876d101e14e4603439b82a206ac994837a83f31db400081bb17ea04a40fc839b03721dcc1858753136226d44078581180d203e0dd8bf5101d0e6e1cd8c710657201c60341f9877a06ec0dc839917ea04a400085c3078632bc1f883f7073607e46388c1d036a340c19583832e9a17345bc4d0398de07cc16c8cbb8b9a2d220fcc73312d625a45968b351652613c0ff979303f132be1e181bb0ee6170c00081b907322fd409487e30b9a14e46578807167532be4038bb1170e0e0c5ef8c6f8db602dcb8c84ad2eba00fc01082e2929f090c4a7458198d2541cb85951b0afe16046374c71b0ae38ea637c22101c655da634c7731c76521c7194c59969651245c84c2f974251245ad4bf597ea1db42e489b3136e2e842dd97ab17c52fd60dd877303722fd44ae85c911fa06ec000876d0e721ccc4d989b7171615f49a48e330cae196c6038c010b76171c3798e3d26fe19345f18bb517aa080c235957b25192fd60dd81b90ee61db499987df0dde17246008b8b080e2d6a3b5c5db178906ee3b585c9037522de1e1868c8fcb0fdc3f2476b8ed622dc5f64ad78b9a2eca45bc807116d251643388a0923b1ce4399972b0ad122de45b891c91d719645ff48b7916e173c39c85b10ed612b45d985cd037522de0dd891d116e00043b5873911d617242e6939915ae2b5470183bd251a05dc6e083c30cda31a2475c8eb185e1b843b5894b24ee4ccc3f287df0efe1df44a28e651ab61dac2038bf507ee32ca4a2c8eb185e1b844a592770fbe1dfc3f2891d07e24ccc3b5873b0e66251462c83cb25b2395ca2481790766559c6bd8a570d625fb262cc76b173d25163b583f717fe2e242038b58916f25143b588b717c1275639b87350036275248ec9450ed62f8245bc8eb185e06ec2e688b70ed62f4caa08bb2916f247437080010d7e1dac3a987330efa55642e68c5908be22da62cc76b123a4c242e6800112ba239c4af937d0ea61afc370877d2ab2147c39985510a7a18cc32c88b797fe0ef45d989af13565eac45b8b9f07862cf2617c76b18092fd61c1876b0e6636a41fe96a5309e59d44594abf8dc21f9248ec76b178923ae0dd891d11d61dac4a28be10ed61ce42f38ab78b922fb24a2c5c30375248e39c9424924312b4b548739251a1ccc1c184052d4a613c1ef832f303524760dd88eb0ed617243fa85cd1c0523ae3b58c0c8cdb02dc39c87370e6a1cccb8c928d284e0cbc24a8321072619b2398d7bb0e090006000876b17ed190e3bf868c865f0f7c05b94272e321254321819d065e0494336d3790501190e1ef81ad036219b2226c95111fa254c48487750ea61cec399863f2ee61e8204fc6f71f1500062268c7d157e1dcc2268001129649dc04f86ef263e4bfc1fb85c317b62e6472b8b82813f190c5a94001889a17340008733013e1cc41f488ea8e631cc45cc844d30722ce2475cbad116f509cb8c81af0a06142401f96f108a20084bb480850caa08b4326409f8e62113445b83e9013d22de2e18db13072316204fc731089a17342e18ab71be25da439b8735013d006e36d801a8e6311341e985cd0e72170c5ed942502ee2a1c54292728c875124000891d080f0e0c201840689b3124c119868a85c706d41ef87390e6e1cd4bb481af2e9a027c19794272e260b8c94f44078e761cccbc241ef924660e200dd769124100064a28407089a2fd461780011d5e371c3b986ef07ee4bfc4ad88150b9a60e47048c6f27ee31f2000c8eb0001000e02480470c8500065fa8945080e000419e81f10e6222dcbd6930d263d00064a2876b0eda2024226800300360002001c9450ed61db440484070dd61dd46178bf5089a1ce41f88003127a24ec40a92770b9a4bfc7088dcf282260e4308942718ed000e21083f1128a1dac3b688090eea30bc5fa84070ea61ce439980031d66197c3cf92b50aea398c2f285690b624ee430f40038dd61dd4226830b0ea64bfc4ad88150b9a000c6e48e0b30724fdc63840038dd61dd497f895f122e2424360865f2f5a5e8c3cf94890e0e1c1495a81ef0afe160414782cb256249e445084d9000530be6178bda97eb101c2268c2f157e2fd473e8c3b1ac24c7c4af890925b639fc4038c7d8b9204a261dc3cb0e660e0c1fe9473309e592c459822902fe10ca5facabf0796101c72b88eb18762fd45268a4f28512fd698f895f12124b6c5fa4c3b95c62b84a1448eb900e23ac0944c2f8b86113255fc94517f52ad644f962a93ab5da404f45b98802503c35887e889871cec39c83d302ee0ee435d85b8880f23ac09484c3080e1fd4666440791d604a43fa8407098623ac094844d100e00060008eb2928b23ac61e44078986512420184070e61130e475812916a62514a2483f10ee6113439c89d5263a25744ad88e70b9a) (ReplayFast.packedGroup 6 0x6ec0de8950970b1b8c0bc8bc89487070412d48958376201c44a49f18b862f9244acc7d112927563698507095a13324decdd90b8636e2326c8950c9a244e2e681fc8c9b193445988948c9b201c0bc81bb000219943268e8f0b862252326c1bb0002196c33281790c9a3af44038001112a06ec32d81790c9a172475148e59b06093c6e9464d82f206ec00086650e66195c472864d0de63022472c1bb000219940bc88e51811241e3bb93ee91cb5bc425686d3099a225428388b398fa06ea44ac76d02f2303a31ec6c70cca1b94163863c8fbb24f440a9399077a26f45d189bb285116066a08a6314be5eaa226c00102f206ec4a1893d12764df440a88e50b864e64c1c85c9077a04a42268665100e2c5463f8b130cda3a3a226c0010d8e1d4c319971f088a07341c183310076151c0bc81bb0e761ce4399967506d6013c101844d09872754630444d80761ddca0884ad251a173c9f78457088655ea0fec1fd073b0e74203cc8d03750e763b68bb486571604beb41fd82f22eda0fcc65708ae39da0d3c5cd1a9105e61ce832b02f206ec0dc81fd034e173c39c87dc82f30cac1ce81a7098607e40fe85cf0e721ccc22683f10b9e0a341fc897316ee0f2c94b940f02f2559c35897ed16fa178c5bd432b873a130c0fc81fd1cae101c44a83f70656327a44ac39d034e07f42e787390b9a50445a4482397420fdc5ad44c386560e7426185cd1749130e000839d0656069c0dd87730dda176c97f81290b9a14e44038bb0873b0cac0d381bb00021db45da88b30bb65dec44a432b834e173c39c941103f907e60fe81a7037600043b6873903f20cac2e7839d0cb64c744af895d26fa23f49e592b509850e762e78c1d18010cae0fc81fd034e173c0dd876d0e720fc4195839d10462f542bc8bf490471ce43b681bb034e173c0fe81f906560e741f88733309e07ac60e81fd034e173c0dd80010ea61ce448985790b9a130ea088ba6873b1f741ce432b8b9e0cf40dc83f9073a1734a088b4928922e3a0fcc1fd034e173c0dd876d0e7207e4195839d0fba06e426147dd8b9a50445bc44c383fa16745fe81a703fa173c39c844d889a51242e69411171d11360fe81a70b9e130c5a3439d971606e41fc8c2e865707e40fe81a70b9e06ec1ce8b850372130c5cd41f983fa069c2e7873903f20cac60e839d834e173c0dd89f100010cae52181f983fa069c2e781bb00021db439c873307e20cac600984f03d65044c1e95ff03f10cae0d387dd07e207f42e787c70376000431187390d8e30ec32d832b089a17242e69399025216c448384a1073a208a61dc1a703fa173c39c8c1da82217345d74bf5837600043b687530e6630045fa984e9487069c2e781bb00021db460089f18cb61dcc3a987390e6627c247dcd5103723662459c76d178d07f60d381fd0bc21db45e385c303fb06ec00087530e66290c0fe8c590d8e2d3c2018407309e2f740f5865b122660f448288fb2fb107f63b68be31876290c1c181a70b9e1ce4399898f131630745ca83cb28d24bd41fe94730d521aec12c82572ad2613c087802f116607f4b3a81852e6e19342b484432d22134ca954c1d80021bbc521833d03760c2c3a98c1c98771bbc521833d037600041858753187631645ca8c1d84860fdcb8785c9183a04a262cc76d17c5290e3b68be316fe000462c81bb169e4c7c2e48a4302513166a248b95037606e45bf4bf583d6244a5aac65b2a75244e32d8912969b1db46cf49f1a9124c7422b895d0ad223f4a00494f87ee541a407c26f01b609aa3f3c3f7129d0f4e2be812883f32ed49e58c00834f069c0fc876d17420f4c2e087e687a700040dd880f034e1db460381a70eda2ed44f88b4d03762fd409492e7034e07e43b980010c461db44db83d300362cfc3658bc7094a1f1c34c895f25ca30ba5a6c1a703f21db45d049f1834e07e43b687e71741203e29c8e3a8fcf069c3b687e717c5069e0dd80010ea60d0c0d347e78e7216021a1c6c70ee6196c999895f12ba4df40dec8fd2fb5069e0fc8739169a1f9c5a689f1051a00040dd8773034e1f8c4ad881527320ef429c85cd037a07e45fa81290fb61cec39c834316aa203c2c0840e96ab1ce440385811b4d0d0e0dd87730fc6257447e88e700021d4c29c81bd0b8607e43e386230e660d0a5a6c1bb0ee62fd409485c3034e00043f18a438a7230724f8c1a70b8607e439c89f117361604a248cb693e300040dd87730fc6256c40a9399077a1d4c363895f26fa257447e97db0cae239c29c81bd0b8607e45fa81290fb61f1c3118733169a27c41a1c5470a3e5f94b9d834314852d365a69449100e32e25a6c8071b6527c62e6873b0e662d545a695410bca4cbc35797b50c9e27c4a24820114ca5c724f8c9f1081d2d564078b4d900e32c4a248da6901f550499786bb100e0ecc6c841a783761dcc0fc81a712ba2d320d3c1bd0376170c0fc8bf5025200043998b550b9a14e45fe81a7101d2ff61f883f916ee5fe45bf41a787e2069c4838b9528822d3a483d5412a8a05dc5c741a791fa239c52189070a3e069a521cb870de65ed471e8d551a7a290c9fd4b5583761dcc0fc8b4d8fbe1bb43778c58920f2e4ca248b4c901f2e6ca248b548fcf16045cd41bd837a06ec3b980010d8e07e43a9880f0fc6257c4ae937d11fa5f6c32d87e6901f06f40fc83f10fce)) (q (ReplayFast.packedGroup 6 0x54349858e690b9a3842734c087096a02bcb448ef09ccb39942df93729ccb39ec2e58dfa9cbf397c604873f0d6a1d34351862b0c5e4b841b4872d1bfa100c155833b082a0a0c73286591b8234bcb7e8cd49ccb3fc47d7900d06262dd272fc03b2bee1f5435986a30c5a1cdc1ef950d2616397c4048dc72fae02bcbae4e5f8e6e1d341ef8333039a1ad41ef9469181220142e48e5e9cc737e46e3c62f0c5a371a44ac6b30d46225272fc6c10d6a18ac7518dc50dbe19642e6971f1c0e232449489510e0e60e4162932118d9396e37286df19a9394e69486591a5d38e620a83669c5b0e0c39f86b50e9a1a8c315862f06d21cb4201841524f6466c10443418c561e6c34087550e7e1d34336900d12a6105448483409bfb1cfc3a683690e5a100c6fe4e1d98121cdc32b92df1b69382e3518737031e1f62701c1d11f5d37f6116931a9beb18ac03e807b0d093746083802e9b9318ac316966e9b6b18ac6da4dc7aaf64cc26e0c62b2f8136d66da86650cb23b026dac62b2e5e3ada6d6c73f0e9a0ac4156836684eb18bc13a8da7845e078a6d2cf932be23dca6cfc6b30d4618b46ccc4951aef134c2294d659f023b947b080d902964aaa6afc2871abb5434056930a91770b6498d489b821e57f21fdd61d20750a760a892dd06fe034c06f889b053a0a8445d824307f535663ba87570cb64fac31f4d55ab7e3f226a8ce491a93126c28c4cc3847e330a6a3c49d0fb9351606c8d3d82960682681c49b0a1a166a66bc12917d919fe1e987a28cfb19f433f8084996f14a4a084cb180d632be03785928f231e442948c62995b01ac03787ed0b353266251869a992b1bb49814c8d8d8e4ccc32c8e1d12bd31c6035806f0b2d1be637c878f2f6931be01e964898c70134028857298b31d0c9644c4ba78e030261fc79906021d4261dc34903ed3076083944497fb0144b434aed83322bb40cd4bf58d761aa46af495797120fe45ac463787a25b7c39d83b286371b643ec42a392b64a1c4ae888f12be21ec9be86cb04820bcc1df876503a23dc44ab826b0636203c18f8637090a088c9cf400d80ce207c4698835001a118a14ec2a30d2a0a725c2c3c304820fdc5aac6ef0ed90f6636c83d9049a51ec3ec4b4d878a556258ad289075524e698e930d127126f624784708f031c943eb44378f0210da491c0010fa21acc25997d28407080cb744921a512318a489c521280d22ce3119832912b02bc26a48198c461b1c98b93988fc320641d547dd8c561a1a3b6c7e10eda1c94a52476da5fe1c8c3f046f587865bb2336c6c10fad10fe32a864f087e599a31ec239072d179e11981e2860b0c1412b83ba89b7000475d44c383a23e7a21bc6e925f1101e049802e873b1f44bc7432b800200f401d833683774d8c9b0417985de130a000c1bb000230fc0bc400180020cac0bc8739073a179c0dd81290eda10da1cec1790eda0e742e68bc686570cac0dd81290eda17245f141fd880a5a92000c1bb0c7a05e43f981bb02f230f400081bb080e15e43bb81790eda37fc7468b0f1622171c0fe97ab12421932226c6570cca39dc758440783760cac09485c90376136c3b6840b09b61db45c5844d03761de419583d30252101c0bc80010eda1afc33286e51bea38cc4a189170e0e0b1c5a68401282a312a205c24f1715101e0bc87f51166101c0bc876d08161fcc66b440b82f2136c0dd876d08161fcc326cd81049e3742203c4db02f206ec000876d080e1934a248b8b0d7e1de412787f502520f4c6fa8d9e8c9b1fd409483d30d7e325465687791be918f61958c7c880f101c0bc44db8376136c195812889b7136c2dd81bb0afa05e4000876d086e17245f18bd52aaa1bd437c8c0718021dd46ff4581888e19ac31944db880a05e2261c2432a0111360bc876d0fe6301a21bc5c9178d0cbe32d81bc86571fd40bc42e3852a478212fc77708be1ba45aa41bd8eee4baa0bcc1790eda303c44a864d02f206ec000876d0e7217340de85c90b864e64094825f05c6093c19784370656365a21bd541086e50946d644378fba4ad2197c77927320ef42e481290b865f5c5628ac3137a006c630863d289232fa171c895000219342e681bd0b864e640dd85c90252097c0bc876d05c65f5c6b3832f137a0ff421b432f82f22b0c56283bd0786130a171c5cd03fa00040de9399077a05e449182e3065e0f0c0bc838314be298c3368c30865f0e0c2c042e38376000436381bd0b9204a4aa08739112a19342e685c32732097c0bc875305c64b1c6d686e3256a31bc4a1972118690b8e00081bd03761724094939902f20f0c1978a5f14c60b8c618432f800206f49cc83c30376172409488950c9a17342e1825f02f231bc62692ef28ce4ad42268c7a84bf05e40dd873916262c5470f8e8f251a50946e9824f0786360c63f8383065d06f644a817918122e1448980010d8e19344a9937d0376254447e92b52e3e245c4a587c502f2188c3838705058a13ac5fa8ca30252170c0de931904be539c97741bd97ea00043638953122e193438284eb0ea64df431984451226135ca5481bb12a223f429e87a90b86328c094870701c65c7c10d81bd0ef24ad40bc830b0942136c26686db25de38bc1cd83df036a427a5fac1bb122619344a888fd256a05e40dd85c30b9204a471681792a8238e20dec0010d8e19343a9895326fa) (q (ReplayFast.packedGroup 6 0x5b7251cc6ab0d661d343518cf314724adc6154c179416283cb604b259daa3dcc1328f6c93cf279c4f296c0911308b4104441d9eda3ddc1898f7a8823127c3ee43fb8d461ad414183fb1fb50b5e20884290682104420e888905ae1ad43a686a30e6e0ccca3482831a762c8670e8dd8883b1cfc3a68c17083a0d9a444c41105ae1d3439b81b508520ccc44485831cfd222635186b505062d022c1d5f5078a062c7ce8fcd04ca3b82208cb2711123744208927f12a64df47b88bfa882337441a085830822222412e82d7164e1cfc3a6862b1d722c845928dc11ee23ebc7cc8f971eda23e46aa815101be4a641e78dd92a420fc41b3932b045a200c23b868688231cfc3a68411182e0d9a6e8cc770b05355610e82211f2d305e315862f182d31de1ef8b749113160c736858311120d0260bc2e905c20822444c3e3100e172463647299f3e3f8418b8f288b071d3439f83411cbe1ad4a34873705ae1d3419986a3050610cc1f884030b062dd43948dd91b8237d2394d27f078a252c7ce929903a254846e7458398ee32146158c17186a1b1cb7d43fb8e6e1d341998ff11f5e4034189826318550b5eafb8b2706821c0419e873f0e9a18bc316803d07f657740f281e70676568c108825d06ce0dac7f88fdb082a1084adc900d1f260b5c0a88889113e0dec18a80ad1ba23cda1fdc3410c5e3a1c3a687371c720cd46fe803d2bee2c9c1a087010d561ad43518e2f1fe21c847ed900d100e38b41108157020e4c2c1fd8b21164a3aa47638d5504ba0a1c815908f012211dc81c8f150b061ca26aacb270e7e1d3495f8c8506ce099c2018ef119be02446aa43fb807a57dc3a68737066a0d04716810726163fc47ed8221100e0c2c19e873f1c4a4afc1b384211f26037c1cd86030bfa0fec81c4e25807a1ad435182870162389271cc73f0e9a0fa495f8e38a1cf1cfc39b87190f85423e24d874d0e6e0cd40b1902a85af088406f82d6964f0d044018b26a05700f435a86a3050e077c07880849d7713242274e8d8c5618b42af84709cc71acc35184cd1cc53a1e11782e703c5397e17482e12636397a593cb270682201c734c5c919ad38b63968e2d067539961e293849c4b371c7324dfd90060d02661d6c107712c9e1a08eb90c563b0c32d88031d8d0aae39f874d0c5618bc1b482ab0e591caead68f6c868318ac60483410e5636d43fc88bbae6a3ae2395cb270c5e1cac18588bb1fe2330ca0f81e71f5e0c4c1f3900c99872c9c45d8ff10e560c2c1a0873f0e9a330c1b3833b1f5e370418983e32019330e1a083fd1bb210541a08b23164e22ec7f8872b061657dc39f874d0c5e18b4806831506260efc79b8faf190a0cecadc836b015a374245dc72b06162c9c1a08c090e7e1d346fe95a311760d9c2018cc325c257d270ecdc1190a37d61df8f9c99870ef41f183e7190a3ae46618cde91772c9c6fa957f0c561a04afb834118121acc351822d0ff2201434293131d723aa424e959f099a3892395cb270e7e1d343958e1d1cd208dc20f842706ce22ec93d4e69964e38beafb85e78e9a0cac35a86a30c5e1cdc1ef83332a1a179c98580ad050d3876315868106821fe469d472b8e560f9c395834107be34ea395cb2706821cfc3a6862b0c5e1cdc3958d3b066a0ccc70e81df1cd20d0435a94691bb22c8c8068b272bee1cfc3a686a30c5618bc7ed82872bae3dac1cf901b0806082466f836b1aaa041c048930a9c3b1cdc593874d06660d04604873f0c5e321493d81e306ce08bc2018fdb058e337a395d00d164e3fc4604833d0e7e1d34317862d0e6e507c3fc87ff1c3a0cd4199927b03c60d9c7e48083042208bc210804708a2576c7ed8f93204a40e406f81512c121caa70ed41f0c5634a46978c2b1a72348435f86df0eae1dd4b90894326912c9e1a08c090c560e2c1c195850d0236d47d78b271a76507c6158425201a098c2168fda964f1094315838b0d0230246da83832b0a3ebc1a086b50d461cdca34900d29022c9c3ec8dc19d7207446424b27a01a1ad4351941f05060a245938dd9082e560480d839f1ed50d0660486b50d4618ac360834106e20e2c1c195850d0236d46e087611c3a51a480683c1078a2e6c6eb8c350dbe1dd414182c52a69387621283409b8336d431586812b0a0dc436086b50d4634a46978d390eba1b7cbd18425085a250c80682831c5e30aa1a0c3410aa63a1c6e08ff11e6e3874ac88b749c3b1ad4317862d2bba07940f3808307c640349908315089e33f4afd8d289b8330241a085531d0e3a34afb873f0d6a1d34351862f0c5a36d470e88051ca63704aee81e503ce0cec041807f07c60a1c1b580ad005e04d42c94e538c56394a6e0cc0906820cf4afa842708520f8c8158dc117f636d43cd862b0cb2199c33481d1160e2c2c7cc8f9702a2037c96e4e8d8c5600f451a8af52b262c22745c31729d93a1e3158681100a0d042a995a30cae30243608e7f0ec257d41de83e30cda254c9be89171d0e3dc474e8ca31c893a1e6368ca3189939fe2e48d208aa71d3439b8552868357dc39f86b50e9a1a8c315862f0e6e00ec1a08dfd020e4b8498583df0666179c11980ad050e39a616c82091cbf107c1b343419cbe0d0440285c91d390d0672f8c090c563abc01d95f70faa1ad439b8db510123adc7f885f7036a0d047c983bd02a251a46e783c11a52) (ReplayFast.packedGroup 6 0x82c10782b5041a4a84108822d1e063f34199900d01aa28cc6948e530cba4f321b9c8bb1fbe242c16b862b0c5e0dcc48d8fb70416083c15a820d254208b47818fcd1f3a57d480688851eba56047708265011254fa442c08d110a19645fd491b91763f7c18582d70c5e0d247a1891b026e01fc0ab81e52ba9246e18588bb1fbe18ac317862d020e5754ad181e5201a020c31d846f1ff9242e026804f121519ae48d80ad05ae1aac35a86a30c562ad457b95b915e60b64335828295e71ad43a68cdf191e0f045798c9a95ef1ad43a6869d28162bce60b83b88d3b37f46ec869d1a7528e645d8a38956b22ec315862f283e1ff40f387f90d023a1c51cd01b083e0fea48dc0ad11761d3439b83331236283e50788bb0e9a0cac6618ba2941f283c5a083c3181e093c3fc8c0c941f1cdc45d874d0666073435a86a30cc60a1c4f3c74d06561cdc6ae4663a83e18ac16282d905ce333466f8cd921d61b1c72d866292370b5c31592a10d561ad4317806d0096283c0f182d90579205eacb8f6e8cc75d0cb8f44c38c56130c76180ad19aa22ec16b874d0e6e198c7ef881712360cd493d8c1d1215246e3158c7b1d5e18bc0f393851a5d205e31582d70d561ad435182d905060a1c335d2a13051198e315874d28162e6c5848b0d11761ad4351873707860f0463d8d2f05b2357a261c0ad0c5633543a6940b0ff22e6c1278ec0815b02b4315862f05ae0a34107866b09861bac0f88fb9083e108420a8f6f102e373c6ec86630eba0734b008dd31006201c6eb8dc50c06356240bcfb71f621ad43a683b91236205c76c826713cd205e7db88bb1f661d343178737102e061419a81e71856098c7ca491b8e9a1ad41dc88bb1f661a8c12e95e3050e205c3a686b5077222ec39b8a39030a50ba40bc1852ba5130e056862b161a2c245cd88170985242e7a183491f6d130e3158eaf0d6a1d34317940f28c634bc63d81e70985226635a874d083e109c1d94817882a330a335c62b0c5e0b5c146820f283e1ff43fc8e870d023f2480d81f1083e31ec48d8ebc815b22ec3a6862b0e6e02b440b8ab5283e1ff43fc8c7b0cd63af434083e106660b1c6428fda902f02b412182f50c5618bc16b828d041e22ec37581f111324e947e48fb31f722414485841f08424a1c40b8fb11ede0eb415280df020a53dc046885726b2211c06095ab08be37247de4ab58c563b0c315824f1d8217244028ea28cd718ac7578c7b1a4234ba331cf9511761ad43a686a30e6e3edc14183331b8102b632b82f5051a22ec16b873f0d661ad43a686a30c561cdc331879b0ff2200c3e18ec50cd638740f88eaf16121b1cb7d8d2f07be0cd4a8681632dde4c2c99d85cd18f63864056932109a2126c9bc466b8c5618bc16b820f11763ecc7dc8225083e108420a8fb11ede3edc06f815107822ad41c046638c5618bc16b828d041e22ec7438db50ffa353c7d98fb9044a107c21084151f623dbc7db80df02a219ac3318b1b1d6e2c7c763865d1e09198e32d866315e62bdc7828eb88cd736d43158b0716163abc7608ec30cd63c161e1933e9a9f0a3416b862b049e423a45dc2d71c5e106c8d58f051a9e0fcc45d8fb89a9f353c355842d0d6a0b5c717841b057618ac8758cd5199a3376401865b19b93c166a7874d084a1ad420d83b30c56373c5cd865b0cb2375c4018dd2917746ac3a684250d6a106c1d986ab085a0b5c71782bb0c56457c8cd8ff522be46ac0f8862b0d5610b435a82d71c5e106c15d874d084a0ecc8828d4f1e0a3a1c75e87f9072a22ec1e08e529e0b106c31586ab085a1ad416b8e2f05761d3421283b322be46ac8cd8fcf052a3c140f891050d461ff476183c318f6579414351ab9a9e0b5c3158d791afe196c32c8d851006360a8cdc3f32209457e6a786ab085a1ad416b8e2f08360aec31590eb19aa3334401865b211d44165cd81f11935353e3a684250d6a106c1d986ab085a0b5c71782bb1a9e3f248068fdb20360a4c64d8c97073e0d2c7b593e11ea53b1645d8ec4a1d718ac66a8cd90cb23332847cec11b0a07c466e502bac0a3cda7f0c62d2f06114a794ce6d204d3a9e7318f829d0f36d43158c051d4e3af273fce7f091612248174e7fa91e40e2736d0330c763f02731cf6f0c763e4a72fc4850916408271ccfa12c223eea717c62b0c5e55ba716c62b0c5a11ba70eca63161a07c450748bb8c5622ea6fac72b1f25353e3de8d4e99871ad43a68cc29ba3361c67283c11a813556315849d27bd353e31582390d021a1c6a38d5500de01dc3fe88071cc50d066a78e23049e365a16bc3410ffa0b5a690cf7130a25482642c62f1b4d2c9e77284bd203d2c867b982631ef50b5e16b8b2704720d0435a862b07160e0c3438d472b0a127c2128e1d28d22c846fe9585084a3e7470e8807085e3decae88e9d1a4207446364b2185ae0e0c69d958506821ad470e946916412c9e16b8b27190a37d41c184251ba240326fac2d7164e1ad46fa8383084a4034a348dfc9c4b20549cc4df585ae0d0435a86a307060b9c21295850505321616b842505ae2c9c1a086b50e9a40346fa95851f5e32140c283b91c3a37066fe8dc11a7537f66fe936e9c3b1ad435192f29bfb0f141e18cf2990b2c9c16b95851f5e403435a86a31de20a241348c85185651a49b64df587060b5a6e8d585290234ea6aac62b0472)))) (q (q (ReplayFast.packedGroup 6 0x1f04b1a42939f760a4c7dd8887085a3f4410a8a5d203e038c16a8a618c561c0438190250f7a1a0252ecfbb085a3f4410a8047006618ac95190251236298440d80df14b929860a58a5d885e3e02149c293085a3f4251cc0e103451c6e10a82191fa21c6c8124a338a8e18ac316854b0a9e40849fa901c941f0d5c19e8e1b1e89283602382191035282602380451f760d5c7a2471b8c561ef438d491b88ee397c23f89059d1a407245dc74d0e6e09d419a95dc9133186c81048858f3618ac38d46eb8c764092373c18f1ff119ae35986a30cc71334a4e465d990a09740524641811218ac316962f2cb2407c27196bd203918fe220901c8bcf3fc47d7831320190fee35187370fb10eee06980df1df90cb63158681180a3afc640942b1c050b5e32d865918090a763a6877f053a0b5c74a862b173633ac37392ff12be256c4848815261e4e6467687fd19e10b5e19e88171c5e4afc02782d707760cb420a8f9c87770b5c1968f9e85af1aac35a874d07fe0eec33582be853b0cf415a8e2f05ae3f7c7f8829d079e0cf471792bf1f320cb659781d117310a7631583cf173633ac32d8ce7053a33ba16bc6b507e21d3493e833d1c5e4afc3158b9b165e2e645b081d106ea0fec5cf865910062e7214ec7f9100a200c6788ce919da176c646420f81be0682106c1d1186902b6056820d065a2fec10783f111760b5c3158b7518062e8c6f6829d0bce2d040e88f9907f60dd432c8c0d100630222f3c2d7015a0fc4107820d065a2e8c6f6829d0d6a1a8c16c92f0865b02b41f886b50e9a49f214ec6ab0d6a18ac95095dd0575083e315862f05ae190410788bb053a083405683f10d6a503c37585e7068a18fc7d8866319aa28246668a0d19be0cb4320862b0c5e0b5c10786b5015a0fc4a07820d0bce0d141a38f3d009a198c5078fb6865b08843a68737065a10a478f92831ede053432e8659279d198e10680ad07e62e8a31fc1cd053a0834056862b190a0b9c33183f31bb22e6c6e78dd30eba58022f3c6eb039a1ad405683f1281e18ac31782d70c82083c45d820d1f66466c2f386631909179e320862b0d6a02b41f8940f041a18bc16b820f11763ecc8cd8ccd19aa179c31f8cdd21d5179e31582d70c8218bc10788bb1f6638742f346eb91761d3439b86ea8c8302b41f888bb05ae1aac35a874d0c561cdc32082bb25421bae1ef83328dbf0994a9f4641815a0fc445d82d9084e1aac35a874d0e6e49ec1998c8505750a76a0f820d015a22ec315829d0ffa1fe41f086811d0e49ec31fcff1068a3f221fdcf991f5e0d1415a8f94853b18bca0f81e7041a02b445d82d70c561ff43fc86811d0e3fc41a28fc9102e0f9c1fd420d91760b5c3a68737041a18fca0f8c31190a109c44c8333053a35041df8ce48c7f0b5c6c3820d084e22646a0863f1b060b9c6188c8507860a7231fc20d1132109c16b862b1afe18fc64b86eb1af2361c36382c511761d3439b86590e0e24a449388c9102a5c7c9cc81cd0666374231fc2d7041a22ec3a6873705b230c4642842711320ccc6e8829d85ae35e445d874d0e6e0ccc51c420d853a0b5c3158d7f14ba29846bc88bb0c5e08346c3875d0c7e360c4018d850cb61dd47f88fdb0dbe07ac10792a1051a22141de842927323e4c4a9895102a2037c48488fd27ca190423e879e8c7f0b5c1068d87053a18ac6bf8a5d14c235e445d873f0e6e19647f88fdb04421b7c950863f110a1dd42148d851f261f0c06f92bb2dde111c81246df853a3f6c05683f105ae1aac35a82bb1f920a4c64b463f85ae18ac6bf86df1af219640f592a10c7e221448283bd1c49083614e80ad07e222ec16b86ab0d6a18aca0f87fd0ff230c46c18e871fb60b1c64b82bb25423ebc10683fa853b0b5c315829d1b0e1ff43fc8680853b0a74519490b8c5620144038680853b0b5c6bc875d0d8e1aac05683f10d6a0ad415d8c970c5635fc3758657077a10a49cc895312a24df44408909122e23f4b8f8633053a201c40187191ae236143ba879f0c7e0a4c7e986071ee50a7616b862b1afe1bac15a865714ba298405688bb1b061a0438387050f36086c14984811f660a747b740ad85ae02b452f8a631216361c48d88051ae216fc6e38d66946728cc442491b85ae02b46bc890b1b0e1d743158d7f1b0a196c3ba891b0e361a0440387191ae228cc44283bd082a10a49cc8f7f202625443039548910b0b5c6bc88bb0d6a1d343518737110928e69c28ce494670b5c53188bb0bce568a48dc2d70c5602b46bf87751af2196c4858d870eba297c53188bb20363fc420a841f084228e48068fdb1f26073411080df2e3e4df44a1879f1986180c6a083c10735242e351862b0e6e1ff43fc8e870d02406c20a87d8910b0a0c1998c311cca3392106c2d71af2507c1f08c3103a23392056c20d084e02b240bc62b0c5e08a41054729902e3dda1b9c32b146902b61068c77015a0c2c106862f079e0f8c6e781e7186a07441b9466b8e52130e01d862f0c5a0264084802e815b0c2c10680ad117618bc1f181e7098610547e787291f3e4c1c0c881871dc63d7c132808b2a7d130e10683e3168234845fd4373882a3e7a15ac62b0c5e08b4105420d815a130c3358ff511760b5c3a68737041a3d0c15a8c1d06690ad61b98b74841b0dcc45d8fdf05ae1d34315862f0e6e01141a481471f6e) (ReplayFast.packedGroup 6 0x3047b080ff01563f940a68103023e2114451811b11760cec7e88fbb25620d14210900e8527022c06d80a4820703047b080ab1fca04040a6811b006618ac317862d062e0c547d08ff911760794ad181e704fa3f44041902504ba3b9406d95df020620aa060c0ab1fca03047c08293062a060c7fc42938156046c359874d0d4618bc316873705263b9416a8fa1066e0b4c7fc95b904d2270c4e0957b09aa307c2e08c1885ab03047c082930156046c35a86a30c5e22ec16a81e703060a1a16ac0ab0e9a046c39b833505a7030416a4293818206047c040c18182034c20c40c181563f940a680c1034104063158211044a08848128fd10e3a127434240c181563f94765862110b603047d0829306160402149c0ab1fca046c45d8fd104420534019862b0c5e18b4ad181e5204a020c081d4d714b904060558fe50236188476580c11f4222ec7e8822110b6227c42c883f029a00cc08f838106f6001c07e810302021de43ac881f1e8a24c42bf891b127a1e7a060c85b113e2164431883f029a00cc10e8317023e0e041bd8007001e040c08087790eb2207c0e981d7104a1b2c47c8580815718ac05582d31fa203047c0814b041e216c14992a320490a4e1698fd1044603047c080df0296108c019866b103d03061698fd1018202ac1498e51030606047fc8ee504ce036c052808908335b5478342d381820a4c41f862f05a63b9401c8093290606247d08ff9063206047c0814b023e03ec07e930b009a3d12169c2931ca210641698f070112029412e8c850c7e3e82169c41905a60a4c5078fa108563e040a594c50c7f09a4579441981b21d1216ac1831f010b4e18595851f420c6457940c185a63e041498e511ec2030477282d508563f4216ac0db0832577a169cf6101823b941498e510296578432e841905a63fe2060cf6101fe108c0558293107e0b547c0814b023e0c2cac28fa10c7e030410d821f1fa23554812463f815618fc3e090250cd7246c55a463f81e200e48108e5f0c7e11f4812815b203a08e49534423808e28247178fba85ab0b547e884230dce197607f8293107e047c18583192b0a3e82211c165015603c401c829310c6053c0a190211e8a126c95993531f7608c47d0818f1ff2098caf642d5815600e407f8293107e08d416a811f029e050c8108f4509364d4a16ac62f29063e8418c86e681833d8407f8293107e3e040a5811f061656147d083191ff20304169c4231fa103067c0814b1ec200cc06f881f106a52a47839607052a0a647dd900f06a638ba055c29310c600cc1698fbb008e1c6c0608fd1042a02ac7c0814b0cba0a3414a8f072bca19ac05582d31f7603047e88215008e0b540198ee508323592335c0c11fa20b4c7dd8033008e0a4c431871b042a02ac7c0814b0cba0a54783828d27a1197680f8a6105aa4f32055c0c11fa20a4c43182d31f761c6c72886b30d4602ac77281811c161334998853f113237e2055c0a308322c9c05544198c5e097413294a11f410306149886305a63eec38d8e5108323c1c4458ee5011203047c080a504ba32143358fa081831064783888b1dca0224149886305a63eec38d804705aa407c7288033029619747d0968d0426207c42d8835018213b40d1488b884618bca418fa105a63eec1498863107e3fe418c95ed04ba222c0498f6101fe047c0a5874491171acc35184cd2ead1066149886305a63eec38d883f0096283c7d084191f02052c445803901224c2c07d827b1ff2198e18c811e84f71acc351827b0cc5222e1698fbb0526218c38d8a0f1f423b944458af388463fe2507c04b046a0a4c728862f007a56140f194830616097477294c52bbe050c7b0889b1e891066149886305a63eec7d084191dca19ae3358ff9111709a4af6466b9dca0a4c43182d31f761c6c72881831ec22c9c46d4419831e19ac20c8ff88e37407c31780e301ae03740708fd11e0e3b947c0818f290619ac7fc8fa108330974af642d385aa407c115931b05a6038c06b8fd1055a3c1a16ac47705a90b4e1698e2f06ae3d140a18a09067a00cc410884d1c350b4e115931b051a18bc20c884f109a222c41b82d31fa20ab478392fb018a3b9426f9483203a3e846e4821f20490b4e115931b051a38bc315862f0436088c7d090252bf2078c340825d0e020b4a149c849052610665078e2e852700cc7dd804705263d140a1871b156a206c20c8af7203d10667dd82931e8a050c38d8033008e2ad440d80fd160e106477280db01b22bca583c8490936123c810962320392bde07180e115e73f443a2c42b1f01106601c8fbb05263d140a1871b0066011c4248ab51036046c39f874b0e9a1d14315873708324084ad38441203a532c1a5900f082e3f4406f80d51f023c1c02580910302573a20ccfbb05263d140a1871b0066011c4248ab5103605a420c85471466408c3058592883303f40a1812f0696403c20b84191fa12ad6315862d08ee0b5431f87c1204a11fc52ec46f20391f0611c87c11a8d18fe23b873f0e9a1d143158737204211f4ad3863e85ab18ac16a901e910f034497d42938526403c44384171fa1221e149900f110e106606f8418910f3eec10a8293201e011c0198a5d156a221c40d4ab592361ef48124a5d8526403c7dd8047006618ac443881b08ee246cb1a9024910f052c20cc4191f010b5624395cd2042)) (q (ReplayFast.packedGroup 6 0x56da1fdd021096e3e040a981010bee001c795901f01c20fec7b08137030a3c1c7728b272b690fee35186b3099a1d2c0038f2b02d616dc2bf819107f616062c085998b8217345f14581976a170c5d4457f820212dc7c0902102a617dc7728b272f4d12de0da8100871f151c2a6811e8203001c795838f020e055c2bf8101041e00ec6e38598871f15fc080820f0e7e1acc3a586a30e6e3d142b784b7071e1f646fc92b92b4d0e3e0809021000e3cac2bf820f096e108c7c086030a8e061c0c88f611dca0364b30420f8e7e1d2c02680510add0406107862b2b364074080804f1f760e3c812863b13410e3e080806d00de18ac08bc7bb0d0d04062bf820f0aba3d1425b80071e56058c2a3859901f6108c7c08101028a37ba080c0071e5615fc107855d1e8a12dc2118f8102c616640918117071e566c80e86b30d4618ac45185810b0a37e431084cd09aa3f9424d81910b363fe43cd810088471acc35187370845166601d86a32616049c44a836d1bf1045e1c7857f041e15747a284b72b3640740038f2b02c600ec35986a30c5618bc31687370b323fe43ec85851bf2133444a84d5093600bc07880b70b3603ec091808503ce1e6c08b86219c5e59cc3758fba871f1a8c2bf820f0aba3d1439b833d0b321f647fc84b7000e3cac0b1803b0d6618bc3168df9099a225426a849b005e03c405b859b01f6048c04281e70f360e3c08bc2111f423f9418981168b3315fc2a380071e5606340c381911f023d84772814501b20414045812b2c2a214c42485bd2955161673a8ea10b763a222c0c6a30e6e506a2bfc57f000e3cac0b185808aff001c79596751e8a00ec810857f1b8e4cc4028817f203a3e042a68603179916060038f2b007616046578dc68b0317b4107457f800e3cac35986a30e6e15fc7c0842383160634211457f800e3cacb3a8f4520421a8c315860317b22f342e0854d1756250480e44b7800e3cac01d8dc6884713543ec8df88703012ca264101867a0514315834902023eec1c092a106263e8220cc145020a56ca209c71f29c1101e24d859885a318acad842b5820e4c2a14bc1072c3909f638c8680841f408c1078f610b3e1acc3a585b1000e3cac351862f0e6e09f4a0f836d0fb2079c0c68fa11f0217f414b427d8d661a8c13e84d50e9616c46fc42979ce634440e88c5684fb408c1078f610b3e1acc3a585b1000e3cac35a874d0d461cdc0c581911f023fe41dc87d90bfa2acc6d78e7907820e7c1e18d11201e315c20d89e6841f001c795820f030a3b92107c0071e5604dc783902302fe3e042fe864126b21a7a0e9c5fd2a4d04de02584c2823f4074081c62b0c5a26f2060c25d04d2099c7d08c851fa102ae1e98584800f001c0558fe50236088410e8fd111763e82003c0c1203e02ac7f2814d000e3d1407e81371dca074c08f88430206219c071871b1fa23eec155881683a702ac7f2862f06160c5c18a8fa11ff209f40f34137800e3d1407e80450182407c0558fe5029a046c0198ecb0d561a8c31780dd0206047c1858317062a3e8445d833b2b46079c7e88fbb0e5a4094ae6872104ba507c1a48703255e35d41688d81096e0a5c1478818820703f4022901f01563f940a680330c5618b441e8843108e208423b95cd08f640742388547025e0cf41a482b51f75001e060901f01563f940a68033009a040c107884305aa001c78380431036394409b8fa1062e588408f8f6101f6074c149c62f0c5a00e420341378182407c16a8033020602ac7f2814d000e3c1c021881b1ca2083c421804d0c5e18b401e81370616047c07d80ff005e3d8404981d39dca2c9cb4641378156046c45d8fd100863f940a680330c5e0cecad181e71f76409412e9598800f030480f82d5041e210c081804d01563f940a680330c5e04dc7e880071f4200f444d8f6101fe047c18583150676568c0f38ff91f76409412e827d141a3b947288292800f083c42181371fa2030480f82d5020601340558fe5029a00cc18b9621023e3d84003800f1136206c01c88631dca09940e94137809a02ac7f2814d023622ec7d083172c42047c7b080fb113601ccb678dad026d0b5607180e11fa210c47c0420f8182407c433820f01c6035c38d8fd11e0e3eec169c229055a4c6a107c0c1203e040c0558fe5029a00cc39f86ab0d461cdc4108049008e010c80e8fbb1e0e083c041849109264c6c81090250f860ab43ce8fd10e421c0c602420f8066030480f810301563f940a68821009238b480e410388ee121c23d8905204103060608f6101fe02ac7f2814d02060c2c08f88451146046c3a68737066e0cd4080862b29da0cf49508fbb1c2a403c10784131f01083e0608f6101fe02ac7f281030616046c3a68737066e053408f883f10b222ec107410381823d8407f80ab1fca0534081811f107e21641698f8105aa083e1078fd085ab02ac08d88bb01823d8407f8fe5029a040c08f88451146210c43381010c5653b41c0833d110a205c8128e390e3e1994ade42d388620b4c7d080c11ec203fc0558fe5029a040c08f8843105a3f4416a8ee504ca0a4a16acfd105a63e840608f6101fe02ac7f2814d0206047c42288a31086219c080841905aa098c37342d581563f940a6862b18463094a4282d51f764094958833d0569106616986b50d46063c14142d581563f940a6965c85a7) (q (ReplayFast.packedGroup 6 0x5672060c431036a1cfcb7787370f861a8c0c7818d0fb2062c0af803f0096371c07386ab0e961d341998183092a0214108820b0fd215a4404967501820a4c67f420ba7a614620c1c73f0e6e1f0c35586a31cfe1c840c190391fe2403481690331fb63bc40aa82210092038c13384bd255d063eb77804b007e1cfc35586b30d6a1d34351862b0c5e1cdc310959d010612546cf94091492063cbaf81e326160ce407d8431085e108439082bb0f8657d41058183067a3fc47ed8f37044253b20c1c62b1a4a13fc16b86651a5500361c78137001a001c2808ef30306186c29f8f0e8307140478a81830c423bcc35a86a30c5e1cdc2148431085e154c78187d91dfa4c8477f81e7062a3be41318c29183e16fc6104183807e1a8c315862f0c5a1cdc99881832af605dc78187d9009e014477d8f090c7610bc2a98a2b1609140634f86e6871f0e3c0034137801a001c3168ef72c5a1a7c7c986df1eda087c01a804b007e18ac3178f8709121c74b778f8d026e3dcc6d2871b01c6140443296d91e76041c9858091164a1cb411595e68e5b3dbca42859f86164b82280c0e311ba5bbc7c6862d0c02167c28041378e3a5bbc7c68f871f26012c01f873f0c5618bc316873705a63dbc09b80dd1daa024401781071e7610b47bb87c305561e741a48d7b0c8e3a9a09bc6df1eda0b4c7b7871d2dde3e3409b8f931f0e122410f8035009600fc317862d0e5a3b54048802f01f6041c79d81491e960d2c1a48f7f08363dda396cf6f008e3d547c98f8709123db410f80350c5a022c396881b1ca25a04229472dadde3e340aa842d1eed1c76b778f1b0a7e3e3238dcf771f261cfc39b85750f3a1f0c38d46df9f261b7c7bb82250d3e3e1c244873f0c5e18b439b96ef1f1a1f0c0aa879d0e36520c6428ed504ba114cb7880dd096a3e0c02492ae8e371aac3518da50e42301236fc69f0c5e08c40f186b328121882335c239258113fe3158d311a49030606480cb010e0a343f980ad0be20fec7768fab0dbe3f5a006c007001a03040da80072b3a125431586470c5a58b426180832dde02ec00386e70e7e1aac3518737085e1f0cb5186ab0d6a18ac3178429086210842a982bf03ca57d469282d71a5634b46458d1b09e61b9427ec6bf2459130e81984df20590fee2ed9800818318ac3238f8309be1a7c7c3400d800e18ac00680c10c8e3e0a060c0070c5a030424a83fb089e12d42a594ad1dcd0306003838f01821ad43a6862b0a9640b427e8621096a060405b818f1c163d8c7fe83b909fe130c7238b9b0786312227fce43188e0f0c6ce44c38912035c32c84c309fd03063158647204d003600380c10cd61a7c00686e7831613f2006c38f0d3e115c35580bb0d6a18ac7988421202600340b286e701e61c6c7948fc105860a6c654471b807e4acc24b86eb8a7e40ba373d013206602ec35586b50d4618ac3908fd3057e0a646538ca90cb232aa006d0131e6200cc819847f0d5602ec02186b51fd208940a686e71fa60afcaec8299001a4f3432c8ca68dcf3fa47989033007e1cfc3a6862b0e6e22ec7d38337062e341c6828a171cda196c1148d090f86125c9ab469f892a5672343c87310711976315865c8cd718b47c3849507f6113c76a84b52959197638e937a8c830d5c717438f8c5a58b2060c45709d611ec003838f018213f40c0818b1e3215fcace463f99ce342c1e18c1a8aff125c29f8f6689fb1acc351862d1aed03067aa80c101ae13ac35986a30c5a134c76a844f011212f40538497105e3e34470860109f9030601f86a30e6e06243ec8bc709d618bc31680c12af6045e2e18bba818318ac037806d009e030455081171d4d0e3e35984eb007e1d2c351862f0c5a05ac04685b70afe18fc2e585bf1bb62a6c524802f01f60e3cb14463f8afe18043a586b302d616dc317863f1c6238dca0f8fe1188634040f381d12dde3ea231fc5bb0afd188631684528aff18b42bf859f896a114a2bfc47b01ae13f446c93592d09152e3158646898720c446c44b788521f621fdc62d05ab125475d42979c4e393a149cf4f052615242a58f46852740a42a78f4c823f0564a354101809a043c14940c19f0e3e340268051041e3cec5378f82800f001c79581011ec203040bf8f808183047c81181011ec20a5c78380071e56034c0c381851ff23b9406080890c820296a5980a4823f001c79581011ec2061416a4101823e0404306811f0202185c14b8f072046167c3a586b302d616dc80f84e117750e3eaae816c85ab3b9414b8f07023e0404305959b203e2c9c80e84df29590a5e080811f052e18348114297871e407c16a82971e8a28cc02580071e56130c7b081010bee598425b8f80852f0e3c80f804b000e3cac08f81010bee00ec08382972616408c04380911dca2c9c06e80a7105e2384b1f901d09223a321c7c11f0c2e040208fc1010bee408425b8f8102a60fec2bf8f61023e3d14082838f025a211c34f411f800e3cac310810107f600ec0268107261602447838611096e3e04069857f1ec204042fb902102a6068c42b935929260fec81196bf09c6047a310c0071e5612dc2bf874b1f023b9406c86211e8a4b8435986a309aa16dc1b685808c4315fc7b083fb096e3e0481081010bee0e3cb30457fa04212dc7c08153020217dc0038f2b026e061c0c28f071ff23b9406980c10112) (ReplayFast.packedGroup 6 0x126c0b1859284f7069406c81f11da2017cae580d31d9a04dc1698ed90a023bc42bf8ee70c7609ec00384350096033c3a6862b0e6e3b3c196854d1dd6126c9a688bb1dba0cdc1558ed7062e0d24671432dacf224d20f8c0d9034a04dcae585011de2034c76682d31db215fc773863b04f6012c44d81f084f7001c315803d04f62b820f8c1a501b204dc0698ecd05a63b64ae585011de215fc773863b0d6a1d343158ed303e23b841dc8b9b073e3b8c158939684f718c476b41f1834a036409b80d31d9a0b4c76c95cb0a023bc42bf8ee70c76001c13a8ed70c6218ac5f941a5826e03840678007088a1ad43a6862f0e6e00e4a418553089a09ec7d3804b01220b4c8008fc1082e07c47b283b9034a063c2a583391e62404c18c839f16c107c631794831f4e001c22286b30d46560479895ed04ba133405c41a581c2154c7a48137000e18bca418fa703e218c48198237089a012c01c80912616033c3a5874d02320cb44238857034a0484042849f2b490cb60708553026e1134025803901224c2c07d82d31f82016c095834b0659105e0708553000e18bc09b94831f4e11341698fc1009600e4048930b01f6111413d805b10c2219c42185e71e9253ac31083492026105c7f445e7a00200e432041f181c218bc09b94830aa63e9c22682d31f82012c01c8091261603ec003844504f6400402d86b50e9a07c480983b30bce218443388430c423d24320c18f0cc63cc2310c05b069653aa2f3c1b700ba033c39b961103aa09741e283bf01725b7c6e641f1826e105c2a980e1026e11341698fc1000e111413d90010c5e520c7d3805b00ba1d3431587371fd20ccc1898d232c22218c44e837b1c2a07c480982b11911154e31781372906034c003873f0e6e14042a98f151df218c42bf85e71e1e188432386410f863bfc3ce8bf68c8f3c3c784873f0e963bd42b7854d179d188606985530bce15fc7848007026e140478a862f29063be43188efb0c7610b47878f150e7e18ac39b87c31dfe1e7475545e781a6154c2bf8f09000e04dc2808f150c5e520c77c86310072033c315849b0bce3bd42c18efb0c762b8c9a682ab1dfe0d246b945e78936001c06985530afe3c2421a81370a023c5431794831df218c401c805f019e18ac026815d269a021477f82291df618ec72085c5118e405425a95890a2a58c43f888d11e2202b42f184648b8b06dc02f805d10e621a447981f72c220dd433a4583809e205c9a682aa8aff18ac31696bc8aa7024499681368a970ac40634501893a19721ddc871025504de09b94a9077509f6315827c89ff037c0d5438f88fe2082196d013001b0ac4af24007800e5bbc00642d18c5e570ca419382851318ac14487dc856b08e49894289a1ce1a12105c62b0cca197c571418f809a0ad20c1c76511210036003862d2c5a001c34f800c826f037c06c8eda818b054c0a28f4c801b003400395a51cfe060c144820b089a031409b8f0f1df20b441964137801a001c01f86a30c5e18b409b81532bd205147a68107009a00bc5248452826f0314006800703060a24105844d026e39fcad28501031e087c111842d1f2d063e00381830512063c021800d2b4a4da20c7c035031e154c0c28f56818b0034105844d000e060c1448e7f2b4a3c5481c8faf0086054c01a81a310ae216c9ac881f09fe0a34ace80c5091a130a196c153006a160a105c0070d661a8c31684532952134a09bc00703060a2409b820a85131acc317862d03c65024229420b801a11341448e7f2b4a001c1058f151dfe3be4112803526d20b46024854b1e11082e168800d089a0a2473f95a5000e1acc351862d0a02082c196838f1eae0c4c7ae81911aed0e3e73f800d0512113416895a50a020cb41058043030e06142f3855327850cb60218fe91fe23d647cc821f030a00d440d8edd1ca25a3a144c15302a23faa105c04305a2003422687371cfe5694003803f0d661ad4351862d0a020e3c0c381850fb20a2410584d3089e01bc2468dc72d82154c196857f0986160e10f93688aff1a8c39b87d919ea342c2e28d00865b3e9c7d1832d1f39154e01a80311dad1406021800d000e18ac28081a3051a215c42e93590c8e13fc41080351f4e5a147d144ff84224c6c9c1438f80863dac7ac8f57044a00d49b442d1801a1134ad280070d661a8c31786212bd2134ca04959d2de201bc04181e305a20a3427f85010aa60e3c2bf8f18871f1d3439b83370d46001c3108a49007e4c2c07d86b32812134c006844d2d8206243ec964f2ae20e3a2a9d5f5031256ba280d35b2c0d13fe787853f1de511360708f0c85a31acc00386212812567404196f1096a0b44006438f9de63cb47938f31065b137c31f42d18c5e078c98d9383031e571caf48e7f2b4a0b44b4986ea85a33bcc7968f3109be217a0c7c033006a3c7209bc0072b3a52a46cf40c1a072580c816400d800e18ac09b838f001a10bc323804b01ce5bbc0c7815f031a062c27f86a30e6e1f6401f8dc70e7e1aac359862b0c5e1f0c10581e7086206d421080c10bce567424a84d30e422024168832d1d621134bb8432d865a3ad2168c1b50c56160c1688c0518f2196463942d1984e0b4227fc03f0d661ad4351862d050e0a241178d990109082e3a6862f0e6e082c19940c1831e062c0c686b50d4618bc21882870182082e0f181838106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x99c8d8428b879a154a09cd157063245e200cc0190fde04e43fc8018827304e451a8b2306e62bd42e18ac3051610340da97c6881b07441e2816b02ee29e41798241116a4e6a1b9c37313c90e8636d828486e70f8c2a94139a712006609c8019007600e40cd4139803204e2145c5c915b904e621497c68033006458e87590cba29e4320816b05161ffc2018139100e2c8c58986c10cda254c4a58909122e4a641d08425084e10341d582ef06e5103601c803d047a1a54120933913ca2c2414297ad0d424e521d0c139089a154c51a942313c90a2e00c8b1d07a601cc03b859b15ba197453c864102720a2c01d8039007a11348e3907521fa154c51a89e5062e099490d842d23fd0a2e1f385c9164504e61de844d0aa628d41df89e4803326ac1d0865d00e601c400a8013003201d403b840d02fa25ccc158fc305a6165c09c898708e2267c309857913021ba401d8039007a00fc28f845f210a474c884924f2296252485d81431c36121410f828b109910364d5865d067a25dc1278972874326ac3f9865d00e601dc2be8a71049e294c20687f50b3604a41e9824f14a61f2c3ac803b007e01d403b868b15ce53543118afb0eea196c9a4910f24ba4554924893d0a760e84498457d987a01d403b868b0b9201cc03b85f70b3615f401d803f0dd61994887854324b91c6e52c824f14e91bf613489c08dd71fac57746e7949a093c53646df8eea197c9a446858cae1994a6a8ae08cbb1a1432e469f8d8e1b3c4eb4685879e4cd4038803b007206749e296b08c2701c43094663948e286c1ba8abc8cbb545c52f8b1d289228d41ba807500e60e5c01d8039007e01dc1e790f3033a06d42cd4647836a0672320ca5f163a093c53c40a58112034405292fa8bcf28d450f85d5143514067b883bf10f10b4e16980850b9e1bf428096471302176c4c885e70ffe26ca2f3c5db1322178c4c395410b0717344bd456f8f32000417b839c8aa70b64bb145018b9e1bf416980851316591c2f08980896f0bdc1c1832a88570fbc215444d80020bdcc0f442b84921b64af1437385e60dca169c5cf0dfa0b4cb23441d809e012c35d86af05850b4e16983819312178c4c142d380a201342e787990ae614a4155c9830bc2263a04ec09d01990a2e01880432b7509d6a5c9620836f0c5c88041a78cca1b843638773264e257cb4e886f26fa5532081d4872e75003e007925709be4942007c4e309c24932006c137000e003c0068f3b0316150c78b40538d461cdc25b400d801e04dc00384450d661d2c35a874d0d4618bc39b8103031606140c88f550fb216dc7bd83b9034e520c0298f87099a035c25c8ef700ba048c0db8d95073e00347bf41b7836e10b420e41b78b8633e2029c137001e040c0c5862f034e520c7b681851eaa04143a686b503220ee47bd86a30e6e1f640298007088a18ac2808df504ea3bdc046857f1f0610d45fc828b1ede3a9c0db8b9b07822762145c817085a0aaa13ac62f2906001c222818b0a0237d43a681850d6a06441dc8f7b0d461cdc3ec862b05a601742bf8ea702462e6c69183c11d59069e0078103030a04dc0c5874d0d6a06443a586b30b6e1a8c39b87d9000e1cfc315862f1ee603540718ef71f0e01742bf81231f0614f47c682752b920cec0f395a306d61ca49908e63034e35f213ac6a30e6e1f6435a82831eda2c8430b8c5e8207003c09b8007020606040f8c5431e35040e081813703e23c6a081c74b0e9a04640d2800f0072033c3598e0b0b6e09d406a81030c32126c14585010b06001c222862b0b0a37e444a930b00a207c4815428b800e150c7904275800e01742a18ef2834b001c2a985431e65040e3a586b30b6e001c22286a3099a160202ec0390c5e18b41c0400f834a036c145800f0aa63f52007c44d0516152c08181a501a204dc0678007088a18ac280856f001e0cf440b842b1e763bdc7c68f931ede3a9c7c1834b0a9a3dfc72e82b10e564f8c13a95c90325003e2b781a501a204dc00782d308563bda007c56f089a1404145854b020604dc02d805f00ba001c2f3842b1f1a3dbc7538f83086a1534232967b11a2003cb0c45e78ade04dc2158f3a8adf1134280828b0a96040c09b82ab102e15bc218873f0e6e1f0c7bb862b1f1a3e4c753879d1af515be155881708621ca22a5c73f0e96152c2b7444d889a0692145c1a50516113606e81371f0e036c2188fd285171134067849b0bce1464401828a8c27004c06445e7893611340d280db026e033c7b9871f0a3111360d280db01a2037409b8007088a1acc351862b089a184c2f386190206182c79d8ef71ee63e0c7c7850105a6153c25f8ea709aa37a22f3c0dd026e179a309c5e70e7e1d2c305857f0ae5179e30d8f86889b069406e81370e7e1d2c226856f0ada15fc30a8f86889b069406d80d1026e001c22685e70c8214f4003862b1f1a3c3c7ea86130a020b4c1498fc5097e37a2320c007088a188635986a309a9179e0d280dd205e154e29e80068a97123cad3444d8c5618b423a427b892211ba0f8c543000d06960d28ee901c63b6c09b84311da9069609b8ed5000e111435986a309aa55cc29e8eea826f017c00380d901a604dc0d295cb1d9a14041698ef11db215fc77384350c7607c476896d51da6041413d844d08ca2144ad5444d8afe3b9c2a3854f0a9a3bb4775860b082f) (ReplayFast.packedGroup 6 0x256c94388150b9a12a425b801913de2854215927f0a6f2994b5789c8895317249738cd688e300fc2e684a90dde1f7c4bd89810b86176c238898a8953006401f8a0313de27cc2e1857d13ee11c64ea8cd688570fdc49b4343807600e4323429d80320a74500803b00724c7c4ad881515ce4e642e483bd0c8e2b4218ec03b007a0ef49d59354853b00643bf87c7053a200c50181b913da0064501833d0ebe01cc01c803d007e01d449589bf07420e5c4f4927f078a0dd44a8831d28790a76401834308564c7c4ad88150b9a0a741958a14853b17343af803b007a000414e828b291a17241de8cd725ce4a4c532442ba63e256c40a85cd0efe0cf4039803f00ea0c2c93f8803072e10ac546971913bd10ae4ae88fd0ebe00ec01f83750f4615d48794343803200e401e83430856200c2e189f714362af498f81b912b629a440a892b24fe2732215c5c315710e86000938e86874e2414e86cf068606e42e18abc86871dfc3af801906860ef41e589ed07f260621a1c001007600f494985c314d10a76000803b007200f414e81b906864a4c4e3892d14e10d0e1ee83cb138d0a7601c803d180a277c1ee892c80330a742e6897b007e00e426b83430e0200640388077100a14621a1c0191006269214ec29d13650b4e4af89170da10a763fc801885171dfc45b4285807600f423840198742006421585e70eaa01cc038807500ee0a74169828b0686252c93b8c95050a195ca6a8a9e850b006421585e7053a1dcc145895111fa254c9be83a10eaa0a14c069796853b0e8421582850032179c14e84a914760904c1c895312a2252c9be88fd24ee154c51e8537283a294a2a9c6230f8e16545204537807e29042e1857d148e275409444a9853a0e84142842b0bce094ca248a1124fe254c2e6937d147a4aa47b88a510cca18ac37d8a531f161a5214ec3a10c460a1400c842b0bce1dcc3e3855312e20a741de85e7003206e41d0828508561d543b9803b007a512419883710a6e29c4370951304c612a229bc0190856179c0dc85c314d24e74195c039007e1a1214ec03b007a14dc1b893870856179c3aa80190ee60e8431187c72732254429b832b26ba14844a9937d18260a142a981b904ba284c516866304a61bdc1ff82e1057607ac14e8f8b0b9a2852195c5e706e20e8421580190f8e1dcc14286230aa606e4177832b1d2a284a29bc5e7074210ac00c939912a223f43e38773050a188c2a987550faa4f743d1973b0a6e4d74177865d06561dbc5138a19159e170c50d465d80e601d41cb80010c8114de01d803f0a6e14d4877842521f1154e93f83c506ea0bc4bfa43a1850a006421585e70eaa1dcc3e38073007e01d41d0855312a223f432e8397149a28941ba83c5063a1e8a34ac5c3148d0c76447837505e254dc18e85411fc519761d085e728921b9a2a9c42b050a1b3c2f387550aa5184e0bb8a1a8aa749fc3eb83c3144a512453643a18bce006403a807300e201dc169828b129649dc64a8a9c851710ac14286cf0bce1d543eb83bd2a12113432e4285850a0a2c4b442858bce10ac00c8285077a154c4e381b926aa11344e242858856179c3aa8039007a0e844e3824927160b6453882850cda1b6c4a98a652f1229b21d0c0190856179c3aa87730f8e06e41d089c52716154c52983dd0cda28444a9895105e629349be8c128743006421585e70eaa1dcc039807100ea01dc169861307421a3637086c12ab10e8601c803d0d1a09249c582d907422a2a346c42b0b8600e401f89c9139a276c342c4ad2c15184e03a807300e201dc16980190856179c366969d0dc21bb430945e7885600e401e85e713be092416c82850db618de2e68a8c8bcf10ac3af801900e601c403a80770c6e179c1698a570efe1a345398685264a2af2342c5c3085518de21583c5078628bca248a728bcf10ac36785e714ae170c55e8637078a0f0c51797df14e518de00c877f08561d7caac86ed1549179e21586cf0ebe006420185e70fae254c4a5937d24ee4ccc57f94d5040a1e5c32b984f145e3dc457545e7877a0f142268a2e8857179c342871d0d0a179c375842b139210ac31b872d13991a162f386eb007200f454889e304921b6c16c82848bcf179c4d946378dae00e401f86368bcf0f9c2f34637895a13522f3c6eb0bce2bac34a8a25150a18dca848a6d077e1ffc575807300ea01dc2cd83d30ffa1a2c573923b0cbe1a1231bc6e704a60ffc31b472d8ffe16ec094469587c2512422686e68bcf00643ed872d07ce1a543a285cf0f82285467087ff0bcd1f063ab80190ee61b2c01d8039007a01d403b87fd06621f0434583710dc21994a89953504c6099483c47458e5a0f9c34a87ff00320f4c63487450f831ff4a24844d14a6093c538469587ce1a540e8830b0e5a01cc03a87c1072e01cc01d803d00ee166c1e990df238e0c548de47c183a20f9c396801900e601c401e807500ee0b4ca84830f0ffa29c43ff83bf0b360f4c8e347458ffa28b2396ca8d2f0628bc0e883e72f0628bc39683bf14e65b7c39d940a8e5b00ec01e803f2386150c86b46eb8dd626ca374c7ff0dd11ca601c803d007e46e4837826523e51c7621589de8dd71a54374c5c719ad1a5601d8039036a0f9c0ce465da4fe1f5c1e18a128c830f7cc0f461395464e2c4e5457d8bb63252238c3e127551036311935e86e7)) (q (ReplayFast.packedGroup 6 0xa3e0388077053a0fac3fa8519089908264c0801912da082414e89a4841308f410489b28027004c0388019018e25c401d8039007a0a3c8488291050243ec216831321e10a4620a842722060a64872428f92e20c6418b828f07c64862147c039007a0f8c2168280841313bc361807100ee0a7425a851512e200ec01e803f0f8a1d8410487d7051e12fc8e78319220d0a3e01d8039007a411c18c9060841313bc36186f1094601c403b829d096a14541f580130032031c4b8801700ea254c4a588d7122e1c2438286570522139c7858457308e39dc147820921510a4627786c3003200ec00b803d00ea0a641488295308e3efc8088f2f1f4a081c1a983171fcd0fae14e823d002a01c403b8b2307d62b7428c844d0b962a52226c039007e135a1f5c015053a2c4c11e8b230d82006450586e5007200fc1f58953122e17342e18a9515865c6426b92fd13c90fae00a829d162608f459186c112e21d8401d80390fae0ef432343e587e65bea1a6c78306990c4600a80191416195c32d976d13f90a763f98015137508f63f5823c851704a456a42858eca515211ec3e7002a2bd43fc8b1d0eae1ff458986650d7e006450586e500ea01dc345803b047a28d414289e50bce0b1421687071252232431a81b7836e487418c90f4850b0064038803d00ea097416381d105da46ca11ec01515ea1fe458e87570ffa2c4c33286bf0032282c372803b007a0c44198844d13ca0dc452f82c70ef254d2007c00f216e42e426e90b4802b005411e87f9135508f6142801507d60a2c00c807300e200e401e80750f3608f419e839707ca0bb429d83d1053a2b9c4eb8a25058e0dd48f891af04d2419214ec3eb05161d5c14e8583058e5bfc4e0458380ea01cc3cd833d072e00e401e8a2d13b607441ba91b504ce417a14ec07107d6006403a82ed05164c7c4ae88fd00e61e6c19e839707f21dcca838a2d13b60dd414e43e5847a06e414583f9050a005436c83e52ec6578c162824d0b06541c536423d802a08f41e886130db21652309c613002a08f41e8807507d601dc3cd868b0ee60a1414586ef003201c4176865d133200e401e87570d7e19948d9953520da480c18986fc8cbb0fac4d2461387d6269400a82c50bce0a2c1638968847b01d41f58077002a1e6c3458773050a0a2c01d803d0b0608f416282c70bce275c4e389c10eae19941fb830d2df20c4c18a90e08bcf0f94bb145838ee60fac145803b007229c451683f705e60c34c0b83bd12b64a1c974816b033508f603a83eb00ee00543cd868b050a0a2c37785830db20f94af1823d0d62179c5268a6d07ee55e44af895d110223f43ff829f158e07ac36f8ae10f2e193a2f3c07507d601dc3cd868b0ee60a2c377803b0eae1afc33295070e0e54d41fb8929142623240db86348b070fac145801900e201d4176858313ae253c4e3458380ea0fac03b879b0d160a2c2c18a6d144a0fdc6c54583807a1994a8391b307ee07445094285802a0fac14586ef007600f41f08311096e0e841988371050a1dcc29d8a53149a27143ab86bf0cca0b1ca9a453b87d60a2c1fc81b914e2271c6608a6c850b00f401d801507c20cc41d084b706220a1414586ef0072277c52b8a73047e145c2178cfa885712f49044015802a26ca1f5c0150ffa26ca186c2f306190a763ab803d0e5246bc31887a08517005400c8a070ffa0a2c00c8015140e0f8400c8015140e0a2c18889bf14021b8414e8001007600f4226929313d631944f64311807600f41f59763085a0cc214ec001002a0064503803b007a0ef4226929313d627b40dc828514050a2e00c828b140200543fe8a06851700644f48019002a281c4fd86bf0dc21c043b2803b007200f403a8077053a26fc1f28281058a1fe4501868b05161dcc3329535036f0c4c0db429d8032005450389fb03a21fe4145c01913f61afc38087650c461f1c01d803d007e01d403b8a030d161dcc33295130c6a43848e888f90a760c4200ac01912da0a2c00a85830ebe0a74370842b058e1b0401c803f09ae2fd42758709124e205433683bd28d110ae2c1828b0cba25a2145c0150ebe0a74360828b085612dc30985e7138d184e2c183e30db600e401e803f2e49154e1e085528857006400a842b096e27a2215c019053a27b4b4f8953122e160c14589bf0db61b043708039007a00fc18e82c50e1213ac26883e32ecd0c761f19762851700644b680150ebe0a749d084b714265bf453640158ebe0a7400a831d05164e84163842b14750a2e18e80150ebe00644f6828b13d50c762c18019007e0c744df85c32e3227da18ec015053a1b0418e8a3b07ee154cb7d83bd14220004c0f9389149a0bbc6528a56863b1d7c14e86e1007200f41fc842b2ac20b141de8281138e06e418e89de8857160c14e86c10dc200e401f931f12be245cb998708802b00644b6829d0e02160c32e842b058e0f3c038801900ea0bb401d803f002a438c2a191fa802b160c32e83a108560f3c01c8015078a170c3098aec88570a7436086e1003226fc4e2877f07f21d7c287842b0b92274232ec039007a09341e695648c6f00644b6455387ee154a195c77d0655179e9aa93a68b2b0934af1455384862d52254c3c30ed90cae2ec87de853b0a744d28803065511c61e7946888570ef41a1432b92e610ac23887730c6e170c1958abc8857) (q (ReplayFast.packedGroup 6 0x1ffc491c5bb19ad0f6e36587fd05861fac7478e930cca3dc4464937d1252250c1ed97011acd0f6e16187eb07a21ff47479509112232fa161c7ff0ff2335c2e387eb07b62a5c3d040998df6094c204820528de5cb404c82c2923708cc11c833692271b0c27c8c74920b5ed4580440d85e6103247fc145034123e624c843d08a1238607f8e8a91bb02fc19982fb040d236607e95ee909700c406d8820906b052423e854d01550eee02781bf102d02fe17b8332801700cc0a580df1021002610a884b106a02fc004800b077522ee0b19642916f03449ad8886916b0fdca3b489d845e0cca44dc11b06e20cd2280c2c70a01226604a80b88c9319249504891858e5cfa446c031006e4204837879d20f91eae3d5810a911733dc30f410b82165ce2442c8051351063e2e78cb68027004c0c7487f8026330a43cc0131b8d21c60098d028cfb004c33e48658026248a430c01317f9006e009801a90bf004cbf6437980260de20bdc01302f5214e009978c907f004cbcd483d80264f02418c0132f3120b600997369033004c94f481780265c723f8c01328511fa600997148a1b004c28647c180265c423dcc01326a51ec600996c48f4b004c9a647a180264fea3c8c0132af5028600980a08f07004ca85476f80264ef23b6c013277d1d7600993788e8b004c9ab472d802649d2394c013269512ae00984aa8e3b004c985402f802600ba042c013010910ae38e84bf08551c7683484b920cd1c6e133826320c118de1e4863712751c1e009849b25d904ae0a3812a8dfb1e2c3dc46f18f92244a1a9c21b06a5074e06c81d28dd71d3c62c41bb8bee06ea12fc75704bd060e3658182807f012401f407589de01d2144c49d05111406120850087f71f6c1fd443f8d5e10fa373c62f187d19061df86408dcb000495246df81fe57ba0fec79303f911a63708468870f00041c346cd800250ba363c0012a190cce00083328673000419c433580020cd234fc0010edd17a62f487908d2b0004ad042dd88060b740fd82b88d0b000479c4663804a516232ec77513b9191e3ad88fe8c831d9444646378eb654a2319c7572a25159e3cb85668c27349c00345e7887259aa2cac013093e08dc9ab44418c9611022c1c001067514ee0bb893e8a6f1da43ec45358ed201ac028804d00de1ccc39c8d528557265415585c712f90aae4ca82ab0b9226da155c2ab004201bc25686d728fd139e2109242895f014402685292d990aae2f884af132a0aac272c98f0b7e26da155c2ab13061fe43fe8051009e012c02684e709ca10c4210842f05720d9485989570afa257c48b89a705ca266a273c06b00a2012c03786030b3642fa272c0510096469485284df233d12de30091a4895f2b7c2dd8ac486b70d6c3a8433780020cda226c55d266d104e1e98bed0aee2f4a1f5cb97171e172c5d043a18742421c23e9082874311ec243908481374eec06580c90a32144c04d86f72d850e361fd98010ba62f921bdc01327510d4e132961f0016075201fc47f007d0d360a6831706f50d0e11883212b421a2cb1a86f304050cfe01880dd10390c7611883272abe5392188c03101a2204217ec163092e165c3d88451087a0c8a14ec38d293d0a4603e807b0d110a3e1b2945f06d10a2e2f18bca847b126c20942098902122492940778dc6245c46b84ef067d01d625186e309c901ce362823f058e09aa038cbf117020fd45cb403f806a51d201ec00105fa0ce201dc149025900e6140828703820792013d09d22c20a548b44019a2fe427426f917c802f004c0269376802b009c2578a492b1e1352009c013000200541778640802b00fc1048015077a17241a1828a802b004c25b801500e2005c3fa8a5e802f00f401c82092732252c94c807312a223f401d837100ea006400b8013096e081c3ae8ad30ef20c443d04073802612dc01f801914062b4c52b4071807e08242e4828a807b00e4104803d2732082411e83bd0b920d0c535403d802612dc11e8a3b007e29cc3bc801913da005453c803b06e201d400b8207041200e43ae86c70c461f144a9895126fa242447e935d2e0e2e6cbb686570c6614d43d2403b802600ec01e9386807308f45368013002a00640398071007600e400b803d00ea01dc31b828f15f212dc1ee831d040e2934198892d058a0fcc1b883952e122b9cbb686e5069a2b82147c9d7051e004c9c48209078618dc00984b7149a2b4c45789550fae1d54575428f8d3e082211ec3a1002508260098001007600f49c68209047a00645038013007600f453a828f14b20fcc148829d07be0cc420d91f8853b08f400a8b230032281c104831d13c60b1c3f98b0e852308f401d8013077a0a3c01e8331072a1c6c58b428f896e004a104c209047a006400a8b2300e201d43f982ec841308f410482e7161d082611e8019140e004c10482c5058e278c1ee9762841308f4577870100ea01dc01f868b047a006450386e5002a2c8c009801700ea0e8425b8a75040e296412183f32eda21fc581403fa712004e14e89a500e201dc14e83eb0fea14643f78209007200fc00984d71519004e1f587f50fde2604009828f0cca2662009c07100ee0a7428c823d003201cc01e86c10d8a281c56c89e309e6004c2cd83d323a90a3e4c083eb0fea08244b8823d051e2a445408ca31252249c47e8815079249fcb4f85371479) (ReplayFast.packedGroup 6 0x11ec10446618cce19bc3308eaa93df2d445b58bef2dfa2cda4f6c9ed243e450c1a491ea93db27b489b8345225927b61a3834b23bd27ae1a3834b22c127a659c8bf916da2d4c5c18b990d8a0f92475c66511d5279e0a28151226d046608c871c93cb18b49c949118312061448849e3a22e1c0c89249bf808a26fa4efc0e12f89270602289c08e93037c3a449c5938a43424eec3452229276e39e8748922304e448847cf82961f3a4ecc1451b7a06824ebc4fb09e2377239ec0e30e792756111821b0442272c8df49aba1021c0c83d481fa09e45b488b91771356426c0188147090a207a4e8c9d1241611e490649d1890a11fc90349c9939627224e6c1c303ce18bc3a849cb867626424e4c21d044a46ca4e3c03726552716864870321a9270e8b4870323090e3623f838c903f207c044882b2c7927060248047225526fe0238043212926f643181d6935701144d549bb809e08a4042413982720c5418b9158922324448658313218d26ce2a393f892ef25dc5f649ab8086424a4d2c0892c5d267e0a6814b02864462498c04b12610ca619480b8933706c428c48fb836206d46a448e191c20364070906891c3413c06e91708e8f1d1c84d80d1209d211642288fb11c125b627c84f3174923ee06e80d72079238682b80d12145211606c80e101a641023e7c151028a43123e4c6050bfa4842072c04b01ca02123a4d495292242aa300c4950c011d1e06c80d3207d180607886008e7b0354851473588f64992356c04f0d591b7e02190988d73035406d903c8d5b1ec401781bf06711a961ca88088c030ca494e438f80920e3a2b4c10f02750fee3dd96e6871b01140198811108e164c2a3893486b70d6c1fd835b07190fee2fe85fb1f110e367c8860520610d6e1ad87d10f9e17dc14b835b12da17dc1fd838d0c0240da1fdc7d10d6e1a943e6966c871b059cb21435b86b610a41c6900886b70d6c0c089aa86b725b43e787cd0bee0d6c218842f07f620243cd85fb1fb23fbc7b48f35062a088436f814d2cf90fee3a4835b077a17dc3a3873d18c6267c2188569085e0cd421087cf0d721ab435287d30f9a200c39083fb01da533c38d821104660d9c141869d0e6a3fbc7b48f3520323eb44cd88e08e6b1f443e985d50bb61f221fdc749077a0cd43e887cf0d721a943e987cd050e1a741fd87348f9323ec71a47359dde3f647f78f691e6a40641338315029a21121adc7c912da067c2fb835b0862267c3a3873d18c615a460e842f077a1d2439e8367020e049c0d88333044e02122b4c7cf0e7a1ab435287350f9a15a43908809085e16343e145698e8e1cf424f84930ad11f264d989a5084210bc2188749077a0cd439e836912da1f443e786b90d6e1ab43e987cd0bee26aca5482bf0bf637e480c8f131fb2502414c87c893571f4435b86a50f9a17dc4d549b38fa21adc35287cd0bee062c4d5c4d31bf126964b684290bf640224cfc7470e7a05640b3856c93370d1c1a28f511f8e056438d496da0620e363e887cf06c317dc1fd838d17910d6e4cd896d08420d841ad499b884217ec7c843618bf63e3a1adcc1d06c20d6cb3a496d884225b21add2e100020d6a4ccc001064a1d4213bc2772ead26464c88999044608548f149999322476410c91f69323085c112822123b5262e18a8319236d0f1e18a83c691730894be142078452081a422d7a5073e211445c83c6907b0bfc41e4987a3ea4894381922a930347b41a4922692f70c1c3754977980a13e42798dde8c6f189432f863692e719946904009852a00221adc55706b51e062e7984a874b0f0c12086cf0f020e924b8c0010c561e5ca92416582ca03d41bd44a9848212a24b6c5fb0c0246a24b4c6cf1709255e12083c32a8d255623d964c83c307040f0482f893a52ba255c479086a137cb13846311a620ba157c1bf055e013c24c92bf04f212acb1c494f81c212f40e9885710b2211c72894bf2b552526a7a95569283059c2c9493f8f8a60d246ed51d045a237249ed197097e415a49bd245239a18c491f45d18ba217542ec8c4e8ba331842e88c54926303a4042492b809a013c1b2471b809e08b404241c38386079a1fdc5f707f514ce120853286e71c6c4954269a3920dcc131826920d50dce1b99062925b09a43188b3885db01f404182ec925747141329072837706ec2ec85d5179521965af83f916851f2643287c9168d21966438c11077e32423e4c3f516b90fce1fb83f31719000e5148003146d1c2eac385db0bb22ee214bd363052d19fe8bd915b062e433a1fdc3fb0baa2eea14bc297037639ea321c7610782190a319d1c1242e0c5c87b43db85f6078a1eac22126d10ea612183f707510f46258886485870b0c1ed87eb171a0ff41ea42c38ffe1fac1e88bb70b820b0c3f58be48b7b1d6433f43db87b61fac5ba43d18ff20f441ed87eb2dbe24acbc187fd0e7630ac69c8d291a6a502c36283d30ef238cc3328c8f1286245c44843db8ff21ffc3f585bd07b638442e38e9c87b724ac1ed45bd87b616f449587eb1c461fac16185c11d2516f631183db2d5e0b0c3f587ff19ae1ff4495892d0b7a37ec70f87c90a42199431b45bd8c6616f474746338d921de41ba86652e0218cc27c8943039a245c3859310925b16ec6b3492ba646107cb5c43db87b61fac5a043db87b61fac16187ff19ae16ec74243db87b6)))) (q (q (ReplayFast.packedGroup 6 0x36da4b6c5f90bfa46224aad18b0c0648e23c5c70d0f1524f65ce81b9170d24de6068ba3049e2e32448cb45049e2d1a42fc5c7176520fe5d081b91715134e269870d0d7920c600384bf09723ba240fc5bb0b8e37da3e0c007088a02dc310409b81d6026a3c5c7130d791cf60b197fc8dcf001c2428479205919fe56484491505193e05a86208bab22bcb5a45a1973a0fdc5ab45598b762f7a27bcdf3089239f201fc7f9007e200c5f5803f0b92301a278c5d517bd131649e82b68153131405484f31bc5133e27084dd214100fe213803e898b13e40544435a51e221a196c47b06590fce21a847908c90fae465846487cb30dc60543af90ae21644238e51297e04b2052c1052b5500fe01f8701014a29a420a9836871b214c1b440a587ce276201fc0a50fde1fe4155803f144a02be43c8df8802b02bc00a42fdadde0bf200dc3e900350de617f897a869b1b14448431180860c42145c5e105150c2610e834c859f084ca5b429981be1cf2061c213018508f630b823c838f1d5c2d041c39192304a0d3c3e90f8106863ad81a6832b1e5442f4115800220c204bc79506f100fe3c587b30b1e0294514839d0a521f443f782ab082a0fec3fc83df07c60f3c01f94a9031216dc94686a70d5e025c4f184b1107e214c4f4896d07d6070c51d83f3126d00fe1e787ef0f660f8c1ef878b014a163c1fd84290b1a28a43e8852912aa0e7415584150f7e065408a81a10ab215744e6803e815338fc2778e06807f1ea4330879b0a8e02a44b689fd061200fc27b41a18a521f442d888172e361abc37381c70c9e1baa054c6610a521f443c5858d0f36151c2568cb709ae133c2ae89d103861ea419e89f7015200fe0d0803e8153270c4e292c513aa4e7c2788a56814b163438080a50a22537c53740a58b1a1c042888a6b29be53645368a2913ca15642ae87d10f1614a494681872fee1fe42c787bf07f610543d983af07be0f8c4e689f70f521ae425a878b0b1e16343cd854707ca0cf41678a47014a00fc1c640a593ee1ea436f86b903424b14054867f014a04c414c909287cb29944e88a47139629341f2881f098a0b1c4f785c916b528a63fc89d886c30d84c0049d99d326012167c33d0f520b3c4ec838c859f0a344fb86df0f5212d416792c50149279665b851093a32794228481f8dbe1ae44e8881f14524caa537d6ef0c4113962728adb0b862aca536c49b133529ae0758d488c9f193c23749cb9396087a534c3e710110ebe3e983ae871b1ea49629177222e43241c6916e93b30ae4532956d067a00fe4ec803f226208944fd40a5814a02a4098904904ca444a054c84f11460dfc82880a921390b3e15c8a652ada0cf40d0c2cf007f06844ec885d226a44ec01f912694cb0ae49ff93d725c61a4c41bc02d08a102a6424884d1ca220dc05482c7110d0b3e11089fa814b2ce405282cf0cce4f5251cc605147120fea97883e9483122433a47cfaeee18d2262cbf917f62e642a98b52856f1f3c52042b3888a001c15b82b3098929860dc8d6094bf490c925920494bb297483f84b92111297625e84bf24ad0aee35086a9057528de8d691750e06469249eca371279270e4e1917e94b3037c06990ac93af43a48888703221513ee900923d0e0648d227bd2c5138a295c01984fb09ee275a52bd19d22fe27148d3847f14a700cc9cf4a51993a1c22526c6bf0d8a2ce2523cb7516562dcc5b08969168529067098e0c947b376c2e18de092ab0f7c08544bba46212ec83c474789ba255235cc6b90e8d28ee65d8b5a946f12f425c9052864b0c9411994c6946b1ec419c43e596722cfc5948b2b165e2cb435f83e4946739545f749db96e62cac1e18b608d73037c35c46938d421a4a3a4c74913b528be1ca8332945b085c8f44a2b8c0a4da2514c14502a244ba513c23327f919ee33d80849433051c50c4093812602e2512d6ef143f1a8c35984cc87b70f6c19a4a13942646321edc3db066104663a6874b0231286e3d883349403041c69f496d92da28042778bbc94330d2400446df808a1b7a4f1c4972c71272604189c8866f0bec19b49d58092011488f49ab806e00c44d549c980fe165a2b4c15d0ad1087e4e489d5235e087c8fb44fba58a270c4f18045273d13c627884fb1779285e11b89308b2305442c84a158d461ad41434a13a2d61c0c8c34a118d4e50d245fd1ad20ba469c45f91a0933f1a84b5d47cf8cca197c70447a98f9e267a052d05d014a429a3d3c49108e512ae0038ea71dee3e1c7c184ab1da91c8e3d387230f51283e12095c086971afc3ab95431c6509fe899921706964772139c27f04e50c6659783c1167d04e609c90c721960c4c8664315862a0c6487d8317238928361f1875d0865282e8d290a309c6467218ac319062a0c4c86e41b7836e472a2d3c6c10d8a169a504d42b2e8e3ab2503c7610cd927ee0a89654863346ec8788319243127361f189cc917f449425e88be91c300cc01b80312089198647089fa84131984104926108f24962501c14502a244ea36fc0490dbd267e4cf90c3028e432a184c33d061227b2500c96d175527f60248045229122fe2a788be93cf27f44f349c993aa27224fec14502a244bc381913a935726ac83348e181be23824fdc8e101c6036c82b49f7806600d4018904293e718142fe926a903f207c8b448eb91d62fdc32f8bf28413) (ReplayFast.packedGroup 6 0x94414347858ee6356a3b0c7730efa36a2396ca611d01103628f840c8e17178caac46a5a5b6240c1a643a987ee0ea234ec6651ee1107625984b1083a00ba03bc6c300ed1a6e2778c988a931b043aa86e10cda55644a98951121223f432f892f0a921e7a349c761127d1a163c282f526b917e645a92890a090ea6c0b9289075117ae06a8a18897712ec91b438d92560e322e8c23106c911b64488b58889f1cdc39f87c2838307046d343a5892a50320ffc08113b5024604895e503fe00ba0f0d56d03c10e7e2e485c715250e5e3c6848e8633126438d42a785ee0cd214bc1c5054e096a0f7c48508f249920ddc7b70f5e1d420d3c031072e2672040c319077e0f145d04079810201e400382970bde14f481a408190f201e603c851701021e8403c9804810302042f9807913b2558c519408180f2601403c85d1010201e40d385f319ae0e542f5816b19ae5c6c0ba87b114360cccb3a8185039a271403881bb2822541432b839f08da07bc1d28da31b8a4cf46df41bbae36114c342851114ba381461c83c31b19020603c81a70be6174466b81e92e3648e48c586850a7e054c87f8171030a59d40939077228202040b080d9089e06aca08885b2a0a23b4a5a88352465069e2f9807919ae06ec1ca8171022a069a0ddc0790ba201e42f988172e3617e422981bb0d0b48bc29e92388bf302dcb8c9617033917ae03c880319ad17463858bf08b43199434245178ff2335a1d2c95f12b64df494388152e3e0e946dd446d98da27a461944198706615405f43ad88660e2c404439f98d6370c1208dc31d523a946b786e10a2d0a064f3936884c72e5c5f88bef166e25a45a841e984c607a41e2937084c7347c67483c3184107a663583bf1b8506ee5cb8bef07822daa03fc76105e61f8203cc2810b4217ac03c8199037612dc3fe958d12aa1fe403f841f2dc60eb4948846d0a225e0c9c0841322a61cb41cf8b9880ff065c25b87fd2b1a03c44aa87f90d3a1744288978325c201fc093802903ce098c8a991a9229e17e406f849d2e121c6c4c0841880ff1a74040807f0d1607a42fc82638c06314c131915c8bf31cb434d8b388ba312dc236c7fd016e1442140c5a10bd601e4236819d021212dc4aa87fd0d260a042e885f88d27042407b8693024e5e0c2884693810214622fcc69312aa1ff43fc82810d3a099c59c8c530b761a922e8c5fd0bf2174482c826722e51cb692d926d0c62475a236c1850b4212dc2f587fd2b1a01e414b846c8e4b05240aa91188d9305440a291388d4b316c62e8c6918c11a76909860322e91a6e909826323ad1a4e82d8603211917ae03c89d88b5f4b4ca2b4397a09a0e5c82e45a180f217aa282c3f725d10eb61d689d489db239460242d385a62afa03cc0790fc504360868c0889a708141b244a18b4230220f0c1e10579123e000952485034a5414093670496225a03cc48f00f217ccab1410d927a301203cc171091e0434250819d0be65c6c67088172822202403c81610d4a049a03cc74f29b2541424e882f268201e40938333037e58b4349944a89430434ac681850be62734236c4a10c0611b2250d10d0a86496a247c10d0a2111b6869854123310eb62fc85fd23210e5e31d9054865f051c890410d8f420432134c25307fe5a9a101c3c1061904363f18803021a080c510425f83b60cca101c10d0a0a12b43fe87d102d605d42f989cd2e36255440b941108da1c34269878b12da07240e287410caa290c228960b030a0ce434e82691816300412f83ac821b04343f140958d7a0254521410d840606643e8897b13a21b54173870d0e5a0434a0987e8821b065c093810d1385080e40182030fc50a1e10082bc84d31c945b083c50631097e32d8bf88407080c0b887d104be17cc4e689550e3e1c4c386871912f60674a72826918a66094846925b23ae24b4936425f840605d40b887fd0fa21c5c2f989d1139a5c6c40b871f0e1a25ec0ce81270f620ccc0e683bb03821e2c25085af27760af4207897104bd080e10187e2816702cc07c42038d360b9c36a817502e21ff42f989d1139a205c20d870d2826092cc1392bd05060a1c25081cd046256241cb848f0406097e2e4825f065e13b234dc7e30b920b9c38684eb08661b540ba81710ffa1f442f989cd102e504c12592bd050612842d793bb039a0eec0ec94c70d3e0af43a8840f0f2e097c34d832f8ec60cba1d6c823075a1b223f1c5f3096d1c961e083c316551b263f1946d0efa39ba1d6c95d12b623f494386c90e4a0eb4678875b1ba91b26364883f1b5606f46ea483f85e60eb2364cd0f037a34da354c6a905790eb69748c15075918d641f8c0a84bf3b1c7388eb91d8639342bd825e865f399c62287df12be257447e832e89db390c70784ed0d350cbe31a8dab17360cbc6ea469b9c86398434d8eac8c6b18d46f58e21065e385a31ad37d0d92247c31a8cdb0cb6334a4f4c7cb18ce314459c8c2d157e147c3be86230ec60bd49f349e58c461f2c1799741250110363e5840c93ab464c3019246938b0bdc1c4945d0f1a366a4b6c251013d12de4e284b692ab25b44aa450b8a16141404249d1810239624bdc70d12f527363858bd70bae2f224e1c5f30b6512de4e184b72351134e25686d50fa2205c05b824b09a527162fc85fd0bf6468a4e1c6030c0a499a4bdc71301e22262478c4a511e2)) (q (ReplayFast.packedGroup 6 0xf9430985cd0b8637c20f3c0070a7a40e20c6c007088a287c43c8580826f01a403785188183083c00187dd00a201343158aad15d22bf416b80c0815b03dc24d87a4803f126c2cd401d800618acaf54003800600740378069003e186c01f8003003e186c00e87ef0555007e00e8003003e02b40c08e0b26621392056c0ad000e111400f801d00d201bc35986a309aa14643fb8100815b1cdc0038445003e00743518a1f020202b43ec401f803a083c028804d0006001c222861d0c2a287c00f4101800e0e7c33f40ad800601760c681a4803f0a4c4ee401d803e000c00e80f50936186401fc8030a31007e001801d01ea017400f803e80bb007430e8002807f20bc227401d803a21e4056401f885e000a00ec42900070174001801d00d2007c38f86171a91007e00183950e9a00fc0808333190a0974317948300ba1eec00e804f003e01443738041009a012c0f484aa8203000c1ca805d0f760074027801f00a201344c595dd02021b9c00f898b1eee267c7b6410180a21b9c003803700820134006932a803b01744028003003a21e401f80ad8d4614dc4028007088a287c6fc401f803e089410c8fb2803f3fc410b8fc8803b03dc38f8d48800700fc3a6801d072a000c19a8333000e111431787c1112a048c0f1806d0e39000e00e862f003e001c222801d0c42000c0c2933100ba287c30b803f0d4614dc35a828318be105c1ca8003003a001c2228a1f0c4203c402e86a3007e225400987bb030a4cc44e586170a6e18acb9c85852d1608ec0f584330fde0fc40568939090a152a001c01d0c5e000c00fc7c103cd000e00381f1007e00743518537072a001c222805d0f76272c3f780ad08660fc4afa8a1f0c2e1884078879b006e18ac09b84d1032e040400f81eb009e21e42c2931d1272257c2428909000616442a18f22803f04dc4e5823b13b6007c2fe85890b9228c22c4c1370f36001c01b862b0c5a21e447685ef27ea3fb437385908a9707a42bf95a88513099c2d7401f800e00dc68e8d18803b00fc351853700ba1efc402874d0c5e007c00e83330512078c03680ae851328540c293311bf1007600f86a3007e14dc402801d015d007e351805d007e14dc3df88050e9a0cd4144801f015d0a2601f86a30a6e201435a862f0c5a0a0c3b6819700d20a2220bcb211ed900fe402854b00ba00fc20b41e9826e262c0f4454b80ba152c24d8805007e32c42c9815d0f7a1fdc2c480ae8f7b017401f88050a96126c2c9815d19624a6c2c494c8882f105c2a54589800e11143108189112a04622a5c80500ba001c2228a1f007e1fe465880ae807f162401f44d18296054479143958f7e0172144c7911bf1017602e844f100a0e541449594872b0e5402e8805089e0a240038445143e28444188baa872b27f4402805d13cd07a64e3800680bb06940b089ef00ba10940cc405d834a5724003844503221ef41ca842d00ba3db46fa8b2116710176315862f034a064435a874d0772201435185370f7a0e5426883892ade048c02e95c9270627dc9988007088a07a4512854b002622546fc454b800e111472f81372b8e00dc062932a89a320140d284d1003a4b843f7854b00f127de003853d20090e5635a81912b921a8c6f241e9872a07a2268c1a5100a001c22286a309a2061c50f95950a6e19fc05744d1900a001c22286b30d46282c268933113ed282e0d28805000e11143518a1f266206445054a258c0640e250cc06f00d2144a508c0070cfe21e43518189141714dc6fc49fda662001c2228a1f100a27de3fc8df893df0e54bb549dd800e29fc2248aaa8e4b1c9400340c5818a27724f4c2330665279e2278289a1ce536414449dd9f1a052479d49db808e011479e427380de01a428d409584e602524c0cbc513022dea4eac57100f1274696680bf06ca1e5cc0a49cd870602fa4e1cbed1592196c56647dd80de01b43ee499f9ede3cec0068007006e56a440e88731d4e0b3a4c5c98b1eee051c79d498b828a054479f4981972206e45e4497b8916120c911433794860cdc12d493d82a224f24aac7d1255924fe2f894fd0be51f8e1e6831b08421f8a04ec09d0d7924f60a38155224124be49787790efe3032497cb890ee62e3239ad17b06924592392c479090640a2364c489090e1cd2197c7250d920cbc8c0492d965e2d0459681b916791ebe5db8bb3171e06e45bc446d88da24dc1fc83f716ed15b6430856c8f471dcca9687a2868b1ebc6dc427f868a09fc89e834923c90d1e1128a2c868b09fc1a38345225122263258888851f1e6414744cf899e282a481d12322ea460c8b385eb214923d648188f524d2121492a488d911a2212495c26503a9240e24389028e4b054c392491fa1361c0c85349038902122492e48f58906122c92c48ed8b1e1634042467b808a010c84b46798cf219ea472c9dd2231224690c913f23fa224485848b59316436418990ec8d97507c36548918bd6479a004d09f2236458c004916a907f197c3328cc6906b43f418b91c68d97093436c899f14221af201cc6db007117560e886cb04dd07e60fc81bc869f0fdc2ea834e8e4f1b8c39347cf8d7e1f3a3f1c73b28311a9632f86a48f0b1df43c247318dc6197c39847c3888a23d23dbc6fb2f7d1e163bf87848f5f3a4c1278d6684db1b14163823f04d90d2e6ef81b91a850a1e332834a84a3) (q (ReplayFast.packedGroup 6 0x335c3c6817908061fbc5f887cb0fc2063c5b5984f2d4a1644102967517d2108c312877b26662f642d2935c831f1bf45cb824117de1d7c1e186cf0b962544447895310f64df419e812913262f9c0e882851ee24a04407831f044a111c52941798e221bf45cb8b5117de2fc40bc8b6b05e60f042e68bab04061df45e680c1031e27620bcccd717e22d4437e826303ba05e44018bea82f31bf45cb83f717ce335c0008bef0ebe26541b78be90f120fdc4ec80130fa25c64a138817092a173c2288abf087a256c2c98293250e05e21b7d31d13b2004c4af971926fa1f0a12ac71d1701025e3cc9339040a49c437d88d504aa11ac04b8853026a0dba38ec0711d3e2fc237eccd70ff21bf2388c7ef19ad1bf64ca83cf0fe227620f8c1f102fe510a355c10f2859133e47c84ce8ac3041c09d85610d551b9e23d8a2a8d7b0c9cab646b582c659d460e810725c24b3c2ab848e814b214405246b386920514a4b46ab8aae0c8a351c49d0e350e3e112838e878f0f1c42088d887af0f5c3519323083e559a351c3d7016e0934a514687860e05bc9ed4101979204045fd467f849e2f12327c3c31659193632f86591b9518c624d94c0879b0f34b86426b8d9e172c441826a8c5f000441e83dc8c5b013492043dd879651a20eec3dd05f607745178cd68b571ff45d88ba70c5a15e43be85ab12ba23f47198bac8c5b1fe45d945aba72216aa315c7550ee6604a2c4c7730b4255e209fc13f0222162204ed41701391886a4393488c27188c33289188bdf173c0b58b151929177e1c189d08bbb1a1c44345cb8d9e1f5a2d7c2992e790b5e2d782d7199e199466845498eea15222d7cccb107e33222c9c9d9251a004a064c023019116461ef811889ef1cec1b3428b8bba13dc2ee828b0bbe2ee22c4cc1d2aa20cd22c2c41127764d1a2bfc24f173915be1278b5e8a972e3c5bc824f1765141e3fc8b3c88172e842058c0a86970d2c6c444f785162eea270c72d1b6113762f08bc68007000c4aa409d800602720ddc003037513460019652899f000c4cc439780060e5a261c00312d9027e001809e8957000c3c5448f8006123a04ac003012912a60019656889f000c4a442af80060aba224c0031131042e001810a8853000c3d54279800609e204dc00301350d0e00183428847000c2b7439d80060e7220bc0030df91046001970487d7000cb3f432180060c82191c00306450e7e0018710872b000ca7c434f80061eb2168c0030d790a4e001875084fb1dd4398427b89c221ac0fb82a084e32e4c0dc8b7c84a323dcb4a423b8c9a3012107c00327e2595a105c945061107c61e586cc83df30342bc8bd683d32f745bf8099169d079e5bf83f9169d07066a581b91b2106967478d63037236ca0c8cbd326122f120c6c79511aa20b446f4123973e0fd45c441218ee61df45e9411987060a9a080c449001d03162e784ce80ff0f0403f40c18dde0d3a048c04b012101763b289e480a71bec128401f890607ba00ec2710381004e7008a32801b060448840078d9e12a2001c003003a01bc03580130b3600343518737000e01743ec4007803a004c0068007088a0404272862103024cc200ec00d0182059c0098003003e014c00e800d0d561a8cb514053801a0314029818c818b0034060801314d9007600680c102ce004c00e40c1834a21e4009800d000e1114211401d80065b9a009c1b5001b000c00384450c5618bc009801d00da013c02887dd001a3a9c7c98acd15c61cac0f1941f160a172c3e08a88801b0074001806b00da01bc009862b0c5e00344e1860301821f040f1859b00061f74028804f000e18ac7d48fc50c622b8a060c01d001a000c31580131386171c0f8400d800600743ee80510dce0134006806b00d2013c020806f0026001c01b84450d663d4c06281452c1a0b449b4859b144902be1f58810803b004c0018007088a00740578a1f0936576c0578007088a225443c801d143e126c310801300061a8c39b859b02ba04640c487d913b102be00980c1000602ba060c01d0026000c724943701823e4c0908e9b20650486001860519ad03060018410803b004c0018007088a1a8c39b801d19ae030431085c90b760694ac09331024206443ec4121800618ac74885850cb63a0a060c01300060074057ccd70b8e001c31585bb015e21e409040af800621e440f401d83ce000c0038445003a09f450f401d80260074057401380061cfc3a5801303d20304305820e8183001c06085070246173422487fb15e1030600187dd00a2013c003873f0d5603040f3820b0a7a3f1448241e98006004c39f874b03d21834107cc6318e107c6001862b151e2a2432d8a8683d3001c2228a1f024612e429e902e8247014400187dd041e2774027862b151e2a242bc8fc4818b012c0288007088a287c00187dd20663c5425c84c314f9004e3ff80130c2e004c315862d04f60312090c4f70cb637c2062c007088a287c48580c502421acc3a585b1100e07a2090c6b30e9616c40038445143e40cc816903b0972137451e40c58c1a004e403823b0afe08ec30881a50bee001c01b84450d661a8c316872503e25d7432787c1112a140c0c8871d002621fc0918121001a0314ad4964104224da40ff8f7a83e31acc3a585b1000618ac34081f08477001c2228a1f000618ac340887903e3079c0f4c0030c56) (ReplayFast.packedGroup 6 0x12be0078d6c80f3003c03c445f801e142a22ec00f2e4d116e0078a1a888f003c51a443f801e283215ac00f056910de0078706880f003c2ca437b801e0dea1ffc00f0cd50f56007887087a3003c33e4381801e0f4200dc00f003505ee007817a86df003c4294337801e20f208ac00f02290ca6007881885b7003c40b42ab801e1fc2134c00f0fd104de007850c8143003c3d84085801e1e92037c00f0f4101b6007879080d7003c0504069801e1e0a028c00f2625013e007876e809b003c3ae404b801e1d12020c00f0e5100be007802e807f003c0424021804227ac39a402191ca4472007c137007e0104028800f0096008458883290806200422e404b801e01440258268804301440268137009e0ca41f880211242260a027c00f134d00860078051026e100c4d3897912ea0b6c035400f80a204dc026877d0042003c275804f00961b843ef895b250e01b43608273058a0ae41ff840300d225e44ba806b8dea25aa034c00f0e020144034806f00d509ce3708a5084d309a44d3405180a201b602089b680a300fc403800f00d201bc28a89a7026e1b04370800f09d60084026877d264e257c48b87050e1200fc4028051154e27d432f82c704e62a82028c03f100a003c30881370d821b842758021009a1df4993895f122e1c14384890900da0b1c1398051160219945714051809a0084028804b08be10dc14a90bc84e700fc402800f0c2204dc36086e109d60084026877d264e257c48b87050cae1c241628051009e194c32887410d625044139836f13c109ce09b86c10dc2003c2758021009a1df4993895f122e1c24162969d077a4c842e189ce80db00fc402800f0c2204dc36086e109d60084026877d264e257c48b87050cae2424028804f140a251c4ff86530e8250442e189f880d750ec28a40418ffe00fa010c021070100fe034800f00de00fc66b8041055601ac2dd8ac080d704dc2ec806b00d201b403784e50b7609cc3fe8a1d15760c3c9a742ab804216ec5544041808204dc3ed80210be50106007806900de01041f387fd19c2146a026c02113110106734802119ae0cdc035800f080e04dc3ed8051009e2ac42ec91ed24c6202438c83d524da18ec582402180d60144026806f004215ac21f84af087e1394007806900de116a010c00f00d201bc21f8519087e1ff41558447026e1f6c4db85f102d6173c09b802100de05dc4bc8041115225ac2289718808304dc1f883f700810aae21f82aa88bb296c53b81b91631111e21f844688b714d41f387fd2dbe146a223c1370fb60aaca7e85f0887f003c30b86110c590e061c0813684e709cc00742db84920b6c37b93b484e75e0c1b6871304e504de09b844687ab014402787190ced04de3fa87f3026d0aae50c800e826f04dc0074041865225ba007c041001e1fbc4d7400f801e0aaa020c041001e31f2194c04f009660ea14cce3b0ee61882020c9b7001e1fac155400f801e1ffc4db400f801e0ca4261880509d20a6402083d50d362a9a1eac5cf2666257c4848947130501062e786c12666257447e895f122e242430a860d0bee0104025804d087e1d544a38c932f46197cba5896308ba24f49e485af0da10a662e1806d065218e400784c3100a01bc27487010d121b042e7933312ba23f44af891712121dec30a860d0bee0104025804d09961d5464997a30cbe5d2c49e879f0da20b1414c845b08fa179454c896509be0f5448f445b8082012c4b38a9b08b60f5426f90a689d3201c4d344cb9582179455744c38fea111a194c9831342003c194843f900a26ba194c051009e01b4037879b100e0ca4345978a86df0f8c9904329900e1be4028804f06de195cb6d8653087e130c0dc8615065225e2261c6150652093c53d443f8b9e298c5228a55149e104e2bc8c6886df18543ff836f0bca26dc2e1898e86df1be42e78051009e104c32a843f0d621b741b7877909860f3c29d85f486df1e6c5318a450f0a0dba209c5cf0ee20ca42658a6308262912265c7710987093c26143298e821d0c035806900da01bc1e785f5305a0ca2261ca7b14ce104e376836f8fbe257447e92b4865305dca1283290331003e00787f51306003c1b780710df20144025898f134217a44c485d708be497c27989a70fda32b420990be86df16ec038400f86de003c2e189b6801f0dbc00789b6895f12bc2cd400f8556260c4c7806b00de17340078a97036a201465b84ca801f173427484c3001e01ac03788050b2d13a6028804d2da65ea4294954112f215cc54781b90f3228fa261c3812a8225f2007c0510096008403790bf0a7a1144007436f8ffe1fac4c187f9088e335c3fc836e888f01ac034806d00de591a1b7c051009a01ac037859b0ad6012c2ed90bf066f0f4c2bb8aae863f06ec31e42ef8dc616d2142c199198a0672131c7732a9655e212ac3df139902e607880b8840b1b3419b420380021ec414941dd8dc6128c27784e8831f160c1494039a84e5c6424a80b729b255f401c41798ebe143a038c5170dfa2e5c4ca8bef19ae1d7c0bc87ef17e2063c5c080710efe077459b83c32dda095445789d900262fac4b084c3177a1e0440b41dd83ba05e20c7c179031e2cdc0eed43b0025063e66b838b02f2100c37e8b97031e0bbc179955b16d61644b3a842313b1063e5f786fd172e0f0c3af85cb129649dc4a886cf0482))))) (q (q (q (ReplayFast.packedGroup 6 0x3fec0a080d701ba3c040488ede8227034c06483571fba0d8c1ae833d1d9218a431184a102260a4a069c0c906ae3f741b1835d067a3b24314862301a60546149848f0227160c9708f9b1e4a0c5c10581d681a70d8c1ae8ec90e72044c069814102933fec249844081a70d8c76480d31ffe03842278f7881a708b424e87b91ef203640698edf1e020ab4af2414180ae400c23e804901920d5c7ee80111d9218a4311811f1fee0abc05f8f9b25c200d4792881b062e26f208fc057200611f4024833d0022189c31280372c12019c45088d308ca15e42a0837d0b3e3c92064c3571fba3b24064821d0442044c7cd8fcb055e3fdc07fc057010f14f4801405780ae021c07f8fb506ae3f74153821d06763e6a07fc0871d92085c109821901fe3f747cd900b0f32155c2af8351082e127c1a140ff842e0864063cfdd2cd2402a043c0c7010e015cb128196818f021c19e86290c4a05047da81f710ea234c02b86270a8e15742af90071ff611842338fff09c63c04a5496d50325021e19e86290c4a05047da81f710ea234c7648627010e151c2ae855f00c2401c7fd900b08c2119c24f8fff09c6186404d8f00810f0cf4314862502823ed40fb886d008e015c792803302ba3b24313811f1eb603fc4068087011a022c7808edf01ce031cb98802b0606150c7fb84972ea2165c07282b30539050602b8f2502823de40a4814d092e053e30d8940829305047bc83571fba0d7402b8f25067a05240a6c5431fed05262ab815d1d92125c0a4900b069e186cb73414b8452012a0a4c03302ba01840a188d1019e228c01f8309044e3e6a0a1c55f1ff60124008806108fe5a0a0a0c05706ae0a9c7ee8f2502ba0cf40a281491fee125c0a18d3d10ae216c465889f06123e6c0308140828705740a185968293015c0a3c5431e49051607080df1ffe3f2c114843682871e6c4fd41419266402a064cec9042e08747da8f9b06ba0d8c0c74063885a3f2a030c6270c4a151c2af8ffb08fe119202dc21504323f2c203900a80af3b2435a40118c52189403080111ef2052c0a881451e4a3f747a08057067a0d5c9708fb52976015202bc0111ef205147a0814b1e4a05447ee8153200605047648560802300442178fdd029a051c7928c1d1e810156314862300ad004602d80610c52189419e80112006053c0a481551e4a3d047ee817f020e0d5c1ac8f5b1f6a07dc4368e5100a9015e185832701910156764818b1dbe022c053963d096a12f47fb8fff074a0c8a008c0631e82050c792805b00ae0154314862702fe062c7ad8edf020a022c4058011104e215405385c102d913ee04584d983163b7a087c17f1eb503260eb8f9a80c70cf402b805500c218a4313862501923c0403180fb021e041c7ad8f25011a05344068fdd10da0d5c0fb8fb480c70cf4031806102823b2431486270c4a555ca6192cf0a8e155c7fd848f08ca234443981f709f50326031806102823b24313862501ce0324aab94c3259e151c2ab8ffb091e1194468887309b213ee7da83571fba4b840a68f2489b318a431281f503ee0a3419e80c700464b5a107d449041d0fbe4148a3887b31afc2d043d782d638a21e6c3cd0ffe22aa1e6c53b0b76170c75443618ff214d41e682c30fd60f5c2dd85f707a62f6c1b08c6887af1fe42dd8be0879b1ff42ac8536878f13cc3bd85db27d90da62949841001d02c65b081b916bd01a6058806886371fe4b6f928b09ca1ccc39d842f023e0da20d2d3670349092e1259754834b1fac18796af0db214dc3ff87f907ae1a1c0378399034a1c041f7825d0f9a0c6c3f196b907b2139420d841f0d960f340c285f1123a14441b084d9096e13ec51b89d7130e584c4f987c9078e1c0c8a6430f8b4a1e6c18787eb0a7614dc2da83450b8e15dc6fd45b587de069418787eb0a6e1ffc2d785c7176d16be38080388b4b06943f5830f0a761c041f785370bee1fe474985c70072388a2cac6e30f9d15de36c8015016e0fbc18d873b0e6613842178421086260241b344e1aec20662187c7f9061e13842b9c7ff12462f82270c1a50e020fbc3ff8039061e50843b4885f0a6d0c3e29b85c7061e1ffc2b984e1175915ce0d2870107de00e228cc19f0c11138618781a50cca1dcc1f787ff0a6e0f4c2e382991bfe173c6708ba4861f15cc29d8773034a1e6c1f787ff0a6e15dc71d830f0b8e257447e85bd06e213846f880b72dbe50ec6d88cb50e661cec17985f902d614622bbc5370bb62eea2b9c53b0ffe14dc1e98a23034a31a4689453b8b7614da0d2c1a50a6f1fe429ac7ff19ad146e9218605232513c611385d089530bdc000967509520d6419a41a58ffa06920efc38503be02fa250c799091d06962fb83ef0db216ec1fe9783016e5b7c1eb85370e661cec3a98c050fd650ec01c84a10bee3a3c68a8db3034a32e41e984f10ee60bcc37785f90f4605ac1b885198332066c210980a87fb171c5d843658706613c1b287992ce9083e1e5820e84d70f0c120826a841f00043e984711c520ff4274838704ae083c2ef41f1885e10840f841bd8bb206f4a4393328a2b13f4bc386128037006c1eb450f828a4dd4098450d890e122c930450b82ba10da275c6ef0fc9080eb0789df0e11003e0078202812f003c04b44e9801e18ba056c00f01590596007816489cb003c4ea44cb801e19e2261c00f11d9) (ReplayFast.packedGroup 6 0x2c7a086290c4a058c1ff871b1fba30ec7da403d807a3de4460884700163d0429e90030a863c940b180c701be03840a280611f963ffc7da8f5b015a1acc7ee40c7807a3de44618859001623fc7a040858c4e189426f846280c7088411180c680c3036402dc1851dbd00f64608037007a400c2a080171e4900f646388730086231441588bd118200dc0058f41008a00443148627007a3ffc03080cf01e6039c07680671f963c0476f805b0442086cb1380891f6a3f747cd825d10161af407e8f2480c300f47ff8167118e21cc02188c1119600dc0058f410c4a01847fd969707e6401c2a3860f0be61fbc2b84061917a231c0058f41008a0044312862309222184108806701ae038c7808fcb142e26ec042822f20163ed47ee85c51f3500f60b388c710e6010c46088cb11e6002c7a086250c4603d424d8619007e166c4a082110f36151c33a83f320163fec0b2871b0079010e0058f410c4a120c240848508f2400c7ff900b1ff6059c07a86a302ca00f663780299f6a3f741678f9a802f002c7a080450c52189c0c5817f1dbe3d6c04581051015002e0058061029a002c0218fff00c6005c7bc86070bfe400c2269006802f034c7ad800b183a3c9400b8fcb1d920564a3c942d005600a4011811101d2402c01e81071fba116c43395a1108603fa074c00b01d1018e0058c1d00863ffc00b8fcb0c4a188c031815928f250b408880ef11ee219c083900b044612243818672820f008c014802b1e4a3b2401e8fdd08b6088408995a11f3503be0058063285a04440118029005651e40ac80d31eb630747928ec9108603bc805803d1fba116cad080ffac423e6a01ec52d03760c7c01e83210f2a131a077c00b00c603a6a3c8c1d1e4a00cc00b8fcb00863ffc0718223028602ba031c0171f9600447bc806310ba13fa031c0431ffe002c31388cf00c64cdc22685470abe401c2308ffa81a7002c60e8f252c2602be29f90028087002c0219003015e3de435592d7183a00ac16a819a815f010c801800b033e584c96b8c1d00560b540c940578c4e189423e80ae809710e432283ed2be6192c0e293b905a1010e0058c1d00a1005e0058043092a005c7ee804b1ef205643dc806b042208bc8058f9b00ae400c048890f10c6044c030cc1d1e49015e0ac800b1d92015c09d83eb2c89012e02180171fba002c0308a011e4a034c801850b0ad208441178f5b00963e6a069c00b00c2280402840618086005c7ee849500ae400c301806080af03dc0ae850b00d626ec108822f20163ed402b8f9a802f08d400b40618aea010c24a80610a8e03dc0088157095e01ac01f89bb1fba402c108822f1f6a3e6c02b900301871e7424582510121010e021806380163074030d00300a314fc7924047a7f23fea021c0471ef210b47ee8fff00163b240ae84970086402c11b8a1700a23c040778edf00c204ec1ca859680c3189c2a3855d0abe401c7fd89a510761182021c15d01c2002c00886290c4e089424480611f3608bc01f893101de3c0476f8043006253a40448143101603ec09d4061844a002c01a81430ad228047ad8f25009709d40894047885a3f7400580472006125c203804b0296402c1a3822f1f6a3e6c99b8057806a1894311806102861714468404781e605642168fdd1ffe00443148625090e015c4dd803f1f6a084411b822f008e402c7cd8091006a243448a88f300ce21ac19f80d703ea3b7c780828d2b89015e24381590016189c3128499091a402c7fd8091121a232c23285470279002e00880572006002c7da80d302b60d547f980ff1fee018c1088219042a402c7e5805100d603cc07480ef1ffe3de47808edf0c0e0a6c45b4063820e3c9401980ff1fee034c0058fb5008e015c801833d002218a431281f710d621cc031823101863f2c00b8fff090e53a440e8edf01ae52a47804017892a03dc00b40c381a6018c118833d0c5218940058fb503ee21ac42b81071e4a00cc07f8ff7008e015c80180112dc23ffc24a87b9002e3de40788d451dbd018e19e86290c4a002c7da81f710da218c07f8ff701a6056c02b90030c463e6c061825d00c6121c2458fff201601ac11c8fcb0c02099476f411f90c6394431196c72cc63b7c25a835280c70cf4314862500163ed40fb886d10c6188c7cd80c301a6041c43a891510e63c9401980ff1fee056c0238011103a033c15a900b0ce60b34031410781a6002c7da833d0c521894311810725c253941858f9b042652f2069c0572006034c792811f0a823fda08fcfdd00163ed410b833d0c5218940fb886d10c6034c79281131f360a9c02b900310ea2454048900b093220dcad041138c52188c18b81d681a7015c8018fdd067a18a4312800b1f6a085c0fb8875122a02448058ec901fe3fdc97080c9893202fc26782330f1a59da048c6250c461e74112848b0ce9002e1ab8fdd00ae400c19e80110c4a188c005900b0f3a08942458675122a22941bf400b86ae3f741b1835d067a3b243148623019205441b1835d1d921ce4005814901223f2c064822d06ae3f740898fff01c6034a089c49d0f723de406f80d3823e23e47fb400b81223f2c064822d06ae3f7402b9003067a004431386250a8e15947fd804908fa119446888cb11464ac418592e11e4a00cc00596e11ef23ffc24e87b88123034c09a813300d63ffc08985650a56)) (q (ReplayFast.packedGroup 6 0x11c02f8043006603d47bc80c71ff603ac78081632cb6138c803860b07f5012e019803d1fee1254021803b10e601840758f01011221a401a800b1e82011476486290c4e4d64405888701f60a3414a97391f6a015406488dc808f010c01d8035007a3fdc019849500163d0402280110c4e189402388cb26b221ac0148fcb01b62074479804b2016018407a80eb1ef23c04063965b1ff6138c23290070a8e182c45d404b808600ec0b180330c4a188c07440298076058c01e8ff7006612540058f410c4a02b407b8437137608bc0144047808600ec01a8033007a3fdc0058f41008a00443128623121a204406c80db1ef23f2c30c84070e7a402c3cd8674808700ec0b18033042210dc7e5822104363f7418e8f9a8077400c021803b1dbd010e0218033007a3fdc0058f412d8e062c0c28ffb1ef23d6c23e80a500c900ee019803d1fee028c01d8f9b009608c4023404b814600ec7cd804b007a3fdc0058f411d9218a43128fdd00a2015c805962d005a10f421c8325112e1a547fd8293019211f4032864911a23ed44398c3a80af010c01a801101860244301890d002e3de2028c035007a3fdc0058f41008a18a4313802b01f60424b168f5b2016022c4098090809700cc01e8ff71d9208440238fdd044a088410b900b1f963ed4b16802b055d011e0b094e5021259940cc403b807a3fdc01984950076086c10e8fcb1fba03dc257403b808e180c01d8f78808f010c019800b1e820044023900b0916030c7ee804b10ba23bc055861d0c223de40e99006809700d401e8ff7006612540058f41008a0044410884b019e12bc7e54047806a00cc01e8ff700163d0402286290c4e18940238fdd00963de407a815f02fe0c647ad8fb5020a022cbce82ce8097010c01a8033007a3fdc0058f41008a004476480d900ae143c7fd833d0692012c7da4047808600d401e8ff7006612540058f41008a00440b0816507fe01ac7bc80cf1f96015c0d18ffb023e216201dc10f008600d40058f41008a18a4313810501160e9a01ac03d1fee00cc0188edf0992125422a4033807a3fdc0058f4100223b2431286231ffe00ec801849700a23de40708047006600d40188059133a3c947cd8edf02c606147ad80850c0a598451c854710b6165c466879b1482402c3da84cf021502163c487950b2d011e7ff80511ef2038401e8ff700163d040088627010a401c2ff80471e4a03f40d188571196211c3a380872b55011e7ff80511ef2021480385ff008e3b7c04680e1007a3fdc01d9003092e002c7a0804500223b240b181090346253c42d854705fa165c7ee87bb1172402a042c03b200618340288f791ffe181403840479ffe01447bc808d007a3fdc02381851e4a002c7a080fd002228e442b88472b56037470d4047811a3c040698f2500163d0407e80511ef23c047ff803d1fee004451c88571196211cad58547008e11ec04240d380a23de47ff8011030a3b7c1f7968e811b3ffc0058f411eb6041406b8f01011a034a06bc0511ef2002c7a08f5b1ffe038401e8ff701ae022c76f86052cc2585406ec547008e3ffc0288f790022038401e8ff70076400c24b800b1e820114373821100c603947e595e502d20ac4156827e81af002c7a08105008a18a4313880d10b201447bc800b1e823ffc07088fe80a300f47fb803b2006125c7ff800b1e82011400886290c4e059c0288f5b020a035c76f803101ba022c406880b104e037c78080e7007e084440d847b11b65b2c7fd40df80163d0408280d281af035c0c58f2481af00ec80180df007a3fdc7ff800b1e82035cb788ffa81bf00f47fb84970a8e053a028c03d1fee00ec801849700163d0402885471282183c803854f008d01460058f4102fe3c9407e8033008a18a43138935109220340c08edf0112014206bc6270c4a0cb2028d6ab1e0100ee0288f790a7e3c940058f4100760414087403b80a23de429f8f25008600ec0bf84fb1eb500ee0058f41008a18a4313803b1092203401884d881a7035c01e8ff700163d0402280110c52189c40680671092137c096808793663fea033c6290c4e312a02dd6ab1eb5014602d8050808700f47fb800b00863d0202dcfff0c0e0384243803d1fee002c7a080110346215c46580651ff6598c25a93f90a8e59841d7805b1eb5019631386250a9a1192021c5470a9a011a01ec087028e00f401b86270c46058c021900b090a112c0328f7901c63f74069800b1e82011400886250c4602b47e5822301be019c48a80e98cea1e6c31840e380ca3de43138623007a010c8058485089612d401b80ef1f9612e411e8ffe80cb188c313803d0086402c242844b031603a2021c163007a00dc3138623093e010c22584b501c63ffc0358fcb01da3f740778f7901ea186403296c881df08840058f4101be58ea076c0e31ffe189c311803d0086112c0b1837b01e203a625f8ede81c7188c313803d008612e422540d389723ffa032c3d10b35010e0b186290c46019402f848108f23ffc7fd806b1f96031c7bc804301ea21b463788631f36075413284d8818f127c00880c71e0203ac030886b10ae06a42fb882e818f058c0358fcb093e002c7a080c707fe1c6c7ee85eb1f69031e314862501e23b7c0638fb5052a17740fa40c781e23b7c0058f410022192cb3887a7005a151caf98889067a0a3421a813080c3) (q (ReplayFast.packedGroup 6 0x5b7c04483cd0cca0d1468b8c6107a625cc1df81d10a020a1c1f886470eea0dc4bea803280bb1fac5db40438fd61ffc3fe83e7034a0b0c01e87f90086017403386d7095a4a2c29b816b00ee31fc69a8241077e02b203bc6bf0cca0f4c3e580771a1a30ac27986e3048213f428a84450a86061405a84cd1a9220bc88740778d7e19940b5875700ea313427986e3194613f43e78929088a073447e84cd09aa1c8c6a88185062620d203ac2f30d3a09041df985280cf1d5c6208e1f19fa19940e88de30152165202ed783174e108c1a0404387ce069416187f90a8e010cbc1836d0d4e13941a084210ac61062021c03d0eee1ff43e583d30a3e010c70f8cfd05e6071a021c7f90a8e0f9c272851f007a093c3bb81a50dae12b4945842103020c6c26a8ce51862111402e403d8ff21fac01e83e70086019c0618e2280cf1fe43ff85c717d9010e3fc87ff17da171c3fc87fd180a00f43f580af1c961b8c3ff8bed09e63adc31182c31bae06946418241149a2c6c58f8e232f0653f45b88043291605ac179864103a20eac507811d0f9e22b425386690cce21ec033880f26d500f601e81a50a0d00f61f387f900a200f40918075015e1fe43ff8bed0fd61ff43b585f319c213944bb851109cd01d63fc8051007a048c3fe8c050ffe2fb43b58abf12be256c94380b9178a245c46b80af00a21fe43fe8c050d8a1ffc5f687eb05de328c32b807516e254843268b9b0df635a43ca88df040201dc23582db1b2601b449f40758ff21ffc5f687fd180a13cc057852907ce0144bc1836d0a221a9c2db816b00ea35342998d9280eb0b140ee80750176115caba808511be106c9508331030a0dca05cc123180a2fb43b58abf12be245c3628b590e4e2f1201ec0af0ff21ffc5f687d501720144064842316e21dac01e89ad13522fdc5ac82a309d503261f3805101721fe43fe8c050ffe2fb406185ab019217645e940c98d8a03241638b58819313e437085a304e624943be876124ee13ac65940c3815e1fac3ff85f319c102e605c87f90ffa301405787ff17da030c32b94d511d5031e21184a881871b1406380c317ed031ea918ca31bbd030e4948925119249dc7b8939116e2108c5e940b988061fe43fe8c050d8a02bc3ff8bed0fd60f9cb6f8ce106361cec2b38bc511d60f1c5ff40af8ff215ca056c2f3075622b49be887b250254642ea40a785f6097a052c08300f6246c01f83ff13d101e60f888070fe6029c052807881570e4c1c8803e814f1fcc17c80ab07724b4405380a50fa651241ee93650e1a1c643898807083612ac199951d2eb24ee42b5817b0be102ae38f80ab0842029c12680ab07620964056845f01720662056c2f90156201c1268257015a1ff4401807b19ae144ca7f8e98815b020c0f184da8157029ca2180ab08be04dc0bb87fd1bf102aea2182f929a205fc37282310669029e1c981250d99029617c80a5250a0be4052833502d20ce411883d4814b058c4018630813708ac1138332812308d444e408d970e19945c1408b8602405a044c3cd1d1d021e5a585e1169d021635086a880ff52a415c40419356268a014d22b242a45448f785eb2181003e403816300820ba417582e105ce200c2188427085a107c38787f30e2a15c41bb8cd702c610dc430800f0d6e1aec35a828f0052156c2aa85f1070216b45108449050900a600e846d06f20eca00ec51b0bf617f48c7400f86ee125c0b18437099a003c1ad86b505a2112414782850d8e00740148332801f058c2ad85550be24ebc3e896b302ea003cbb54021804218144f6406b82022eda033c80f014e09ba032c24100fd018e16482cb104101862be930505c9017e297844280b71f2c34240598fa20da202bc47d0a1901563d9842880a301bc1b0404b9716193c5bb404796ea2d841fb8b4280872dc46eb83bf190500f65cf87f9174100ee4328ce4806b22d431940338e6613da014c74f0e8615b43754017880a1a0a008c1632d6d002e00b8f25015e005c00580290339002e0058f01007a3fdc01984951d92186404d400b8c4e18a40058f41002e3c9407e8035008a00a476f8089101a2124419880b00763fec0198011008624d470d88870a8e116419e828d062207b47da951d1f36018c10e8fcb015a3f72021c00b1e82005c79280fd006a01140148edf01120344033403b80523b7c0058f41002e3c9407e8035007a3fdc02286290c4e10e4b28854700763c0404493508077010c01e8ff7087200a476f80332c6e401cb288547296212d401d404380523b7c019803d1fee3b2406c80db01a252c47bc8fcb1e02130447d82a9073d00ee00b8f2500163d040088935075e21240e98e511ef2236c02d4029806600f4b798ff6802f00f47fb8033092a005cb198ede802f00f47fb803b02c600cc24a800b1e8200443118047002e3f2c05680f700d610dc4dd822f00523f748058fb51f3621b4439847f0692218c4278ffb2c22179c1858547024e03ec0974017808e017c01e8ff7007600d4019800b1e82010c805847f1ff610e4b319637096a401c02588271ca2005c42c81d31ef1012e01980a72d1a022c78096d51eb5010e021803b02c600f47fb8033092a18a4311804b1072014401f8061046621b47cd88631255012e023805f008600f47fb803b006612540058f4110e6018407a8f790096215c47f40518076) (ReplayFast.packedGroup 6 0x4401881a7073641c2008d3692c364612004c2f7070e0234a138025139a0e0c08c81b52a821f4425481fd067a12b42fb8419257e2714201836b0e821e5ca08928d0b9e06149e897e309ae2114bb2867b0d020044016832f083e00244c888910d924da2012c043067a0aacaa087d1096a02040ff87f5070e12a417b89cd036a04641c1808d004a020c03d821109e2089c052809103b6100c1b58805100e0b6c06587410f2e27242e789bf0e924a34239832f030a00b400c86c907424b0c02b8289241d00b64c289b9132e26a420989a2804b010c15581ff070e0bdc0468383023206d44e695410fa212a4040833d03c6106495f89c5005a0094201836b0e821e5c9468475019a06144e097e309ae2114340801108a20cbc23b82ed132200644c2897f1352268ca33899c80334cacb0d8811213a00641609118811b142428180a90c220b6a02fc05f00d9022602189d880ef010c60740658af61ddc474894303f21542030c6bb0d5e12cc258983f06de1074298829280b7147c3b1805a80b313cc169404b8f8e49dca18882480871ffc02140458ade2dc201ecb910cfe2dea00dcbe309ba303a002c00517ca01bc49b4005925e001c3aa87d50dc200145bf81b9172a27642c0803d003619b459a83c516d251240f392ff0a722f6a002c007125e018403786e10eaa1b043ea846d0b9a172402c854b00e250ec00682711302178c002804512ba012c47388fd25aa5f92030c06f000e1d5403087010cca02340dc8b9880c3098c02cc57907a6003413840059c764c242ed8271000a01c201ec94b24ee55e41f88e3b0b9e254447e8953122e1b843aa86c1079e25340f38b7f28825d245258b6902e605bc5ee83c90cae06341454007807a302c55b80070ffe302a003c7f50d823034370875f00ca01645cf80891712001c1f8806116e20f7c1c189cd00ee07cc0e68b3d058a09aa030c7f50faa019460686e10d821d7c02c80891712001c1f88b9f07ee2d640428bd30a3e04843e383c100c25a7c179800b287102162f28529265e0b6cc2081ca800f1fd460686e10d821d7c0328059173e001c04240898fea303437086c10ebe019402c8b9f12ae021659e8077a7ee2b5a032c5c317c101866058b9f2d3e252c93b830b0fea3034380806117c20f8c032816b2a8a0642030c7f5181a0f8c6058b9f2d3e252c93b88a717a64a644a989170d82154c5ac864317120bcc1e086e1167a0184201809717fe18943bd869280b30aacbd483bd17a604843858bc480a700f4605403987c600e2026c423001901261c182f70f2e100cbc24045aab218d2006c00d100e01da006c7ff2f520014aa08f7d0fea201c2768c05047617340e040058bca55042fb80851efa5514bd4932f05b6028c0da861f0b0e162c3fa853713c61abc35d86a72e3605d438087d1001a0f7c0c383e3084a109c0c4841511c2169c3d48661009a4edc04e94f32e5a0a4423783bb0412087c05681ab050221640248045000a39448a2963d209501361de82bf08d211b4497893702f2102a006c70113c61abc35d86a72e3605d402c976b050a52a402687490112024c03d8d330866103c02981e1052211bc86d821f04121b7c140800d146e284c062863e81130a0c05981d9007d0136026975680b31c044f186af0d761a9cb8d817502e201643ca86810142061412580a901560b7c20f846d01120adc2e68a088113022492240ad8e021a0426288be81571c0434080890f5e23ac496842b2116099c25d40a9807e02ac05340a18e021a04050819d0d5a111c19a94a904ee106c15e846d011223ac92240a3810a1c042f29541014606cc30c92cb0ad5028e2f280852e36185c2f2852913a615acb5e861e81131ebc2778980810b1c0403bc5e52a825514355961311164d9203ac7990739019e1f481df035e1b6c05b832904961172032cc0516e22cf4360806480a359d408c813e808701441f385170b76010a030c241048e0eaa021c0430ffa018428b96df07f9010e030851700861ff41fe40438e72018403b803d00860c3c3fe8b6f173a2cec5ef83bf04820bcc94594110bde2f0a030c085007a0f4c03b80430a2e01843ed87f9061e019ca0187390e76022459c8bdb17322db46c58ce100ea0fc42e78b53053223ac2b385f281131dcc6348e330b9e250ca08937d16d21a7459a4067861e2d8c5c78b3100ce2eb2042c5c70a2d01de28b80770b76171cbc18ba880ef069403083e1139a0e0c15380430fb61fe421192bf09ca10841b2406180a2018401e804301621f6c3fc830f0ffa0f9c496810d00ee06e40338b8280ef2ddca878b9880c3014401e81290b8e5e0c3fe80771b22010c3fc803d1b1e01841a54077af06010c3fe803d0372352c5c180611a8501d602186ef007a1dcc1fb8243061a4bfc1de895b25164a1c0b593a280cf090433282f3077e1a7403a8183120205ac08d887d0336028c2ea404380861fe4374405d8afe2e1a021c7eb00863844021805d0a7600f43fc81a507ce1ff43ff97832dbe335c39c8e8516723acc694824f251a090436283bf17060bcc0b583ab1c8a22b427989170cba328c1778eaf0cae0b1ca6a8ccc80bb010c1618dce80870b0c02187eb1b2e00f43ab82c32f0633cc3ff8dc50ffa374c3328da10dc613cc0d2820d0f9d010e161803d0ff206941f380430fd61ffc02e87fd2f06)))) (q (q (ReplayFast.packedGroup 6 0x1bc2e0804480730aec03f945a80231c0401c400380060042010c0210021033e9d68010819b224c00840cb8b0a0042064c7011335027e04f8010818f4d1400840a78e02029a051c701014502fe6f380108177104400840b990060042055c6f700210256379801080f31b5400840758da6004202ec807002100ee390801080672d3caa08b48806317844784007900e001a011c799004500861e58078803f176c01e401180621724008401d8a42149429196f6802301c4018875f0b8617345ef8bb100de55045ce8bd10a3e2014602805d0fea1ddc0008c0916de0044007d309007900263be840c8007200c4038cd70e3e109c21687f301561b4c20f843109ca29240018cb7096e003c0cb80090f32008c0be801f28d1002617482e7084e1c7c21682e11006201c66b8431000612dc00783db033a065c20f801d0fe6584c23695672906081c05c80210075000e3f988070be202ac369871f14921fcc4018431084e201c2728cd70e1e10b417382e1083e1f44a7e806f095a5f840018095030a0a5c12d820501720724004803300e902ae40388030156335a05cc7170272181418a4077802e01da05bc3bd07860aac5c740658a3e1f1c3be93e7272101662ed8058802f00943f780530fea01c400b89170fe600c4172803c802f02e43f98031002e13cc01e4017928601942e780b7002e015c05d87f308021fbc2dc94e300a6028c05f40b780ca02dc02285d3007902fe1e4802c816f173c05b80bf00f6175c01e40bf8fe600c4294941100521b0c20287ef29c6014c32e8036816f1fbc0564065817e1fbc01e80530fe600c405b80292fee01ec3ac94670a3e019401b40b78bee027625a8012813702fc038406baf6e00da01ec03d00e21724035403d80d6201c5e186c1013a00f43fa8bc91942026c5b280b71722540c2a982f312a625445a58917001a100c04b8bbb178218943bd86f0816f01ac01e8e57022d027601e806b100a2f143aa88070fea2f24650812117861b0404e8e57041e5abc1458b65169a2cca04ec06b100a2f143aa88070fea2f24650812117722f0c3608b91013a2d941e0830d2ab215245a585cf05162f04b8d9702813b201c3fa8bc9100a04845e28bb9178609540e68579050e2efa04dc805013500f603585c3177601bc402803c8137108c00384e9013a022400ac42307be1b0417b8799014200541f885890b862f6a00ac2f7036a0f7c12a984f002a06fc04d81e2813b108c05b40878dc21d643b998130d825a740439541013a0fdc64f40879aae0fdc04340b78b862f7a036c06d2519005636d80b7002a1382034c7d1070e031a000c25507060f7c3638067257e164417b87d1009a01441b2836b0e82000202dc62300b500be36d941300d200ba062c7570cb606f2061c5792e76147c44d8544817f16ec022405d80ba301200bc7ef0fea0f3c97a801708e2395c2f6801f803e0cda05dc7f500e202ec3c9874308020f3c1da817700ae16fc5bf40bb8b921fcc3c787870e860f3c05d940b0062014c01b80270d4a017a05dc40128c502e63fa8070800f001c602400d801a100c04240b5aa8239aa015d2710abe134a011c02b004604d41c64043860a5d241db83b50d62096418382ff0329006e021801a8167010c71540b180864eca057c0430b2502b6021840a8157010c70040a98086208a053c0430759029602182608147010c1f240138086004a050c0430b0102760218a3a8103010c040409380861662048c043185d023602189b480fb010c4d8407b80862f52035c043178d017e0218b5a80af010c5c5404580862f8a020c043174100de0218c008063010c603402d80862dca014c0431769009e0218b3e804b010c5fc401f80861a7a00cc3012f5d004617987c512ba256c9ae8815197900260228b60800312841cb8057091e0d7c00084d112e2100c10783df070e16440da87f507060c2c19e85f7100e107c3408991001200441458903005229641cd82d7215e0b8c8fa4011883e201c340899107be1b1c0da830b0bee50442d885b324de045421d8185004e009435c8597003e46541cd897b244100261c1841f091e0d7c4b88397100e1a044c884a100ae000426889bf0b220f7c0da87f506160cf42fa86110c1a017c0048749003216dc016818527f22234020801080330cbc937843b11ea006401b898500624974929854d228d015e20183df036a52a49e8819880230f7c3fa85f500be26fc1c18591036a0c2c19e85f7030a01ec23b841f0d72201c3068681065e2644008404187be1fd42fa805f137e100c1c18591036a0c2c19e85f7030a01ec23b841f0d72201c30682d7065e015a013c4b3019a49bc25684b108a61abc35387d100fa11dc22481990b5a201c20f80258d02264435c89c10bee009430b806b008200640138a03117d009e02183e511d60b5c59d89691739009634089910d7227042fb832f111a0094b0d932b004e0b5a016c3df017e0e1c3e887f5005a10cc20c843f100e0b64046402d8b62173c2c885b7030a1f44247839708461fd4185833d08060d7c9e889c100f611dc20f86b90c22201c3068681005a0cbc4c88018811b1bfc13c82ec80f70f7c1c3803f083e184407c405f85ee108c04183850136029c153967506d61d043cb8473036a09a400485b708aa017a02bd3692c36009a018c885133a196c32f8ae4804b) (ReplayFast.packedGroup 6 0x1dc00480530ee600741f88023006e1894bd681eb309e004a011c00f001600847c280970d8a009a00ec04500ee002402987730a42007200cc003008a00441cc895b250e01dc00480530ee6006400fc05f01521414397801d806200f200cc01f00220e644ad928712be2424010800b0f320024029807708060074015802d00920064c27401d8042100c4af890900ee002400e8052803f257c48480770012014c01082430482017c0138403003b3e1405f8019806e07acc1e8024802700b417986f0800700441cc895b250e0084005879900ee108c01682f30a0a017c20180190006004c01382410055004e12480128033256c9438077002200840058423005a0bcc282805f00120e644af8917001a01c400c802b28763e1401480370146244a00cc0210806003c005800900ee1a441208097004e028ca1d95230051004e3e880bb0156031c03c80cb007652a433180610d2a033a008c00b02d6006401480110026167402e8088803305ac00f401380260024029875912b601dc3b9808d00fa006404783a3048a0072009c16b12ba002c0108697004600a4009842300860112011c4a30079007e049800b0b8e5514038401992be01dc3e3800f11660092009c00b00ee00240298773005a0bcc3788011a9fa0112007c00f00ed002e03b800b001f1bb401e400b801601ec03b800900a61dcc010833d011a01f401e80b12612257c4ae888111ae245c47388fd001e00dc3cb851f2fca241cb9d92b5019a38f4082845708b24d0c09586570df65e2c426805f03d6018c1c780bd09ea2564150400f801e01dc03d803d2612257c484800900a6251c02e400f811201c400b85f3001605ac2e395630051002e03d8017001e256c98a800b008a02cc009400b8fa2007c020800f12ba23f447388e312be220403d80770012014c3b98021067a023403e800b0f2e004401682f712e214743ac973b256a0dc432b822529aa017c05486ef04860ea41de80690666030c1b58019090a07ac16d829f054a173c06a93432c35004603d800f003e01044ad928712ba01dc17985050022017a005c95f1212002402980370046002c03b800900a60314012402b85e602041d54023928e00f200fc07701620084007895b262a01ec72b80450027010c293400f80ee003c03d401191fa0024029802100ee1f1c3ac851f256a5184035400b80ba01c2004c077011a01f43cd8057001202e440283df07c601c40168027001601ec9c882a30049002e02b800907c6009c12083df005a0bcc1de804b00220eac0b594fd001600a2008c00900961054010838b00460f7c01683bd003e017c3c6808b083a4bdc2e780b907c6009c36280770dc222b4457891712c2025c99980368017201404e40098042012c004802d00d21e341c482f706d607ac03b842300f61df496687d1091e14bc363805701722014201841f00e2017c2ec85c70fce00a401780a48013015c1cc807700220024054880500160204a1d8012801701dc02b880500e202e4179800b005601ec3b3806480570084008800907e2008c03b8057100a01c405c83990152005c01e802b006a029c16282d9004e090436282ef124e21dc9d88024806b00f4010807700ae0c2c008800901721e341f883990152022c0d881ad006a020c01c94d5006e049c01281e50cb206da01cc80500e202e403b8657099600dc01286bf078d00d603b80570616004400481ad036210c44028071004202e401e84f3073202a41f8878d019200fc8fe81fb05ba0d9c01c94a92f7a009c5138372805701dc02b8011001220140388021017213cc2ed839901520fc42ba858d0b1e00ac027803708661dec28c401187160082004c30b00961f44010801700ee004405c880500e2016c180800900b21eec02a858d0b1e00d403684310362032401e84c30bb613c42ae8a5e80db029c21f96e480b35ef432b880500e202e40258077007a016436186c5005216bc013400980ae01dc05c86e1100a01c403d832b12ba0024012405b8042004418596a1293e4b8419d80348023015c18583990042100c02f801f0102201403880b90096171c0088028803f015c179880500e201dc00f80c080af012c0108e570081012e40280888087129401e4021804202b440280130086017c01080ad00ee015c3bf80b900820fd4980895b12ba0bd43e3804b0cae009431187630cb2016c9ae9723006e01ec28e80450f6e35a4235820100d9012e012807700ae1dfc01080ad017201041fa930112be245c40280710d7e328c01e40438042010403b80570efe02b405c83f5260220146b5816b12ba0bd43e380250c461d8c9ae851d015d00861cc807700ae1dfc03f8029008602e4029804b12ba23f4037802d00420242037c37500ba16f2010c05700fe00a4021804b12ba23f44af89090172014c03a800300ee1dfc01080252e0e00dc04a803b00ba195c9a48070809701dc3bf931f00be094c04f803d0d320112021c0d1100a014c03b839900ae1dfc021802d05f202441e583f9302e0f64012404381a22014029806f008a015c03b8375008601ec08188a6808701dc3e3806f008a148402b80d1100a014c31b803706ea1d9c17885f70dc21dfc00b808d00fa00f400d8699094a012c437895d12b6249449d866f0ce20f3c0da86f1262a610c34785a9040605ac7ba841b00850346037809a80ff)) (q (ReplayFast.packedGroup 4 0x18ac1f885e30dc200545c98b9b012e021a00ac003140e254c48486c1007a245c13e888110f60cf4b578e57131a2cd40f4834d058e01cc11f826d0ce219bc38481cf04f653a2000c0030012003c00380170002005400cc013000900061ef8000802b01740044001939a073410783830ee6002400185c30b9a017400a86c700a200040338bad174e15e4143400185ee1dcc0018755001200644ad88150cda006c00083d917b5006e00180a1016e2cc200cd30107e2106200bc0030012003c00380110b3a013402e800503de2f5c3bb83df139a07341438bfa8027170c001401193e2000a007c8050011003672b8ba28017000c5c983c116cd002603885c90007003400880770012014c3b9800f00061f7c00580172f52006a006c01100ee00240298773001e000c97f87df0016005c054800d0035004603b800900a6000c038857d0079000e00180410042004472b805d01350046010800300820bfc4ae88fd12be242400587990012014c0088409013200dcbd681eb06ce0dc410797a30eb600b2008c0030082256c98a895f122e003c0058021002e5abc01380a50d8a1c2401e84ef09e600a40389541008a006c29084a507ae16a2001c95b250e01dc00480530ee60e640088003008a007c00c8003008a00444ae895f122e2424010800b0f32) (q (ReplayFast.packedGroup 3 0x1a342f18b672a8222c2002c001002600545b48009001e001c0018005007a1dcc72b801726024c241f88047010a002a00bc77312be25749be88fd15962db200ac009001e001c0098003000a1b84360801503425a741e083c5002e395c5cc4015801e00040098003000a00f42e785e3002a0f041e280171cae002c65b8c9e802f2e54b578b34802b00f42f18009001e001c0098003000a1b843b986c10f8a281c315895312a20fc4484891704fa00542a982f303862f3c2e68033002e025c5ee401780061b0400495411692025c5d740158012003c00387730026000c0028a0712a223f4c21895312121b0401e891704fa) (ReplayFast.packedGroup 2 0x21fd4004400180120174001800f0032001474b8009000a002c00180010a3e0042000c009001e001c002800116ea002c00980030d821a4c00640138012000c3bb8011816a2f5a005c011000b000c00780130012001c3b980010eaa00f400a8b69000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35527 : (runProg 6 (evenMask 217) (s35527,get4 s35527 0) p35527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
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
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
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
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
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
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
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
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h15 h42 h46 h64 h78 h79 h96 h103 h106 h114 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35527 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 Z3307 128),Z6546,(R u1 Z4 1)⟩,⟨Z956,Z4238,Z7649,Z956⟩,⟨(R u96 Z1583 96),(R (R Z5049 u15 15) u79 79),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u46 Z2465 46),Z5689,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u68 Z172 68),Z3540,Z6861,(R u68 Z172 68)⟩,⟨Z1123,Z4486,Z1123,Z1123⟩,⟨(R u4 Z1831 4),Z5190,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2713 u114 114),(R Z5825 u114 114),(R Z2713 u114 114),(R Z2713 u114 114)⟩⟩,⟨⟨(R u1 Z395 1),Z3783,Z7135,(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),Z4700,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2056,(R Z5365 u103 103),Z2056,Z2056⟩,⟨Z2859,Z6061,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z680 78),(R (R (R Z4078 u15 15) u79 79) u103 103),Z7439,(R u78 Z680 78)⟩,⟨(R Z1420 u32 32),(R (R Z4959 u15 15) u79 79),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u42 Z2258 42),Z5504,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 Z3013 57),Z6318,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3355,Z6610,(R u65 Z27 65)⟩,⟨(R u4 Z987 4),Z4287,Z7707,(R u4 Z987 4)⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5081,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨Z2507,Z5705,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z219 65),Z3585,Z6939,(R u65 Z219 65)⟩,⟨Z1152,(R Z4536 u103 103),Z1152,Z1152⟩,⟨Z1871,(R Z5252 u114 114),Z1871,Z1871⟩,⟨(R u117 Z2737 117),Z5845,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z467 78),Z3809,Z7197,(R u78 Z467 78)⟩,⟨Z1316,Z4729,Z1316,Z1316⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5402,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2908,Z6122,Z2908,Z2908⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4104 u15 15) u79 79),Z7472,(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1459,(R (R Z4977 u15 15) u79 79),Z1459,Z1459⟩,⟨(R u46 Z2302 46),(R Z5541 u103 103),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R Z3074 u64 64),Z6370,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3415,Z6725,Z88⟩,⟨(R u53 Z1032 53),(R Z4326 u103 103),Z7779,(R u53 Z1032 53)⟩,⟨(R u65 Z1700 65),Z5137,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2637,(R (R Z5738 u103 103) u114 114),Z2637,Z2637⟩⟩,⟨⟨(R Z303 u15 15),Z3632,Z7034,(R Z303 u15 15)⟩,⟨Z1180,Z4640,Z1180,Z1180⟩,⟨Z1951,(R Z5292 u114 114),Z1951,Z1951⟩,⟨(R u53 Z2755 53),Z5867,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z546,Z3861,Z7254,Z546⟩,⟨Z1343,(R (R Z4920 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u42 Z2151 42),Z5430,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2937 121),Z6193,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4126,Z7522,(R u65 Z843 65)⟩,⟨Z1507,(R (R (R Z5007 u15 15) u79 79) u103 103),Z1507,Z1507⟩,⟨(R u46 (R u42 Z2353 42) 46),Z5569,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨Z3098,Z6426,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3488,Z6800,(R u4 Z155 4)⟩,⟨Z1078,Z4367,Z7821,Z1078⟩,⟨Z1787,Z5171,Z1787,Z1787⟩,⟨Z2672,(R Z5805 u114 114),Z2672,Z2672⟩⟩,⟨⟨(R u4 Z352 4),Z3696,Z7093,(R u4 Z352 4)⟩,⟨(R u96 Z1217 96),(R Z4674 u114 114),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z1986,Z5320,Z1986,Z1986⟩,⟨(R u53 Z2808 53),Z5990,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3886,Z7412,(R u68 Z586 68)⟩,⟨Z1386,(R (R Z4938 u15 15) u79 79),Z1386,Z1386⟩,⟨Z2225,(R Z5482 u114 114),Z2225,Z2225⟩,⟨(R u57 Z2953 57),Z6262,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z911,Z4180,Z7585,Z911⟩,⟨(R u96 Z1539 96),(R (R Z5033 u15 15) u79 79),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2415,(R Z5661 u103 103),Z2415,Z2415⟩,⟨(R Z3233 u64 64),Z6498,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u128 Z3311 128),Z6560,(R u1 Z12 1)⟩,⟨Z966,Z4249,Z7661,Z966⟩,⟨Z1590,(R (R Z5053 u15 15) u79 79),Z1590,Z1590⟩,⟨(R Z2479 u64 64),(R Z5693 u114 114),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3547,Z6871,(R u1 Z176 1)⟩,⟨Z1127,Z4496,Z1127,Z1127⟩,⟨(R u4 Z1837 4),(R Z5202 u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2717,Z5830,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z418 65),Z3789,Z7153,(R u65 Z418 65)⟩,⟨Z1282,Z4706,Z1282,Z1282⟩,⟨Z2071,(R Z5370 u103 103),Z2071,Z2071⟩,⟨(R Z2883 u64 64),Z6074,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4088 u15 15) u79 79),Z7448,(R u78 Z686 78)⟩,⟨Z1424,(R (R Z4963 u15 15) u79 79),Z1424,Z1424⟩,⟨Z2274,(R Z5521 u103 103),Z2274,Z2274⟩,⟨(R u121 Z3027 121),Z6328,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,Z6634,(R u65 Z31 65)⟩,⟨(R u68 Z1002 68),Z4295,Z7725,(R u68 Z1002 68)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z5086,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5718 u103 103),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z251,Z3591,Z6965,Z251⟩,⟨Z1158,Z4592,Z1158,Z1158⟩,⟨Z1893,(R Z5263 u103 103),Z1893,Z1893⟩,⟨(R u117 Z2741 117),Z5852,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z493,Z3828,Z7217,Z493⟩,⟨Z1329,(R (R Z4904 u15 15) u79 79),Z1329,Z1329⟩,⟨(R u121 Z2121 121),(R Z5407 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),Z6134,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4109 u15 15) u79 79),Z7480,(R (R Z783 u15 15) u32 32)⟩,⟨Z1471,(R (R Z4994 u15 15) u79 79),Z1471,Z1471⟩,⟨Z2321,Z5556,Z2321,Z2321⟩,⟨(R Z3078 u64 64),Z6382,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3424,Z6749,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),Z4342,Z7789,(R u117 Z1053 117)⟩,⟨(R u42 Z1729 42),(R Z5143 u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2648,(R Z5748 u103 103),Z2648,Z2648⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3641,Z7070,(R (R Z329 u79 79) u103 103)⟩,⟨Z1189,(R Z4652 u114 114),Z1189,Z1189⟩,⟨Z1963,(R Z5299 u114 114),Z1963,Z1963⟩,⟨(R u53 Z2759 53),Z5914,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3868,Z7272,(R u4 Z555 4)⟩,⟨Z1349,(R (R Z4925 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2194,Z5449,Z2194,Z2194⟩,⟨(R u121 Z2941 121),Z6210,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z854 65),Z4142,Z7528,(R u65 Z854 65)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R (R Z5011 u15 15) u79 79) u103 103),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u46 (R u42 Z2360 42) 46),(R Z5573 u114 114),(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6442,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3495,Z6823,(R u68 Z160 68)⟩,⟨Z1093,Z4390,Z7835,Z1093⟩,⟨Z1799,Z5175,Z1799,Z1799⟩,⟨Z2679,Z5810,Z2679,Z2679⟩⟩,⟨⟨(R u68 Z366 68),Z3721,Z7115,(R u68 Z366 68)⟩,⟨(R u96 Z1226 96),(R Z4680 u114 114),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2001,Z5333,Z2001,Z2001⟩,⟨(R u53 Z2818 53),Z6006,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4050 u15 15) u79 79),Z7423,(R u68 Z592 68)⟩,⟨Z1390,(R (R Z4944 u15 15) u79 79),Z1390,Z1390⟩,⟨Z2236,(R Z5488 u114 114),Z2236,Z2236⟩,⟨(R u121 Z2973 121),Z6284,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z916 u114 114),Z4190,Z7595,(R Z916 u114 114)⟩,⟨(R u78 Z1543 78),(R (R Z5037 u15 15) u79 79),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2439,Z5675,Z2439,Z2439⟩,⟨Z3263,Z6510,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3323,Z6577,(R u1 Z18 1)⟩,⟨Z970,Z4254,Z7675,Z970⟩,⟨(R u96 Z1634 96),Z5058,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u128 Z2488 128),(R Z5697 u114 114),(R u128 Z2488 128),(R u128 Z2488 128)⟩⟩,⟨⟨(R u65 Z202 65),Z3568,Z6895,(R u65 Z202 65)⟩,⟨Z1132,Z4506,Z1132,Z1132⟩,⟨(R u68 Z1853 68),Z5208,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z5835,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3795,Z7170,(R u65 Z427 65)⟩,⟨Z1291,Z4716,Z1291,Z1291⟩,⟨(R Z2077 u103 103),Z5390,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2895,Z6090,Z2895,Z2895⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4094 u15 15) u79 79),Z7456,(R u78 Z695 78)⟩,⟨(R u96 Z1431 96),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2289 u106 106),Z5528,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3037 121),Z6340,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3382,Z6664,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),Z4308,Z7746,(R u68 Z1010 68)⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5101,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2576,(R (R Z5726 u103 103) u114 114),Z2576,Z2576⟩⟩,⟨⟨Z264,Z3598,Z6995,Z264⟩,⟨Z1163,Z4616,Z1163,Z1163⟩,⟨(R u117 Z1914 117),Z5281,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2745 117),(R Z5858 u114 114),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3835,Z7236,(R Z518 u15 15)⟩,⟨Z1335,(R (R Z4909 u15 15) u79 79),Z1335,Z1335⟩,⟨(R u121 Z2128 121),Z5412,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),Z6146,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4113 u15 15) u79 79),Z7509,(R u96 (R u78 Z798 78) 96)⟩,⟨Z1487,(R (R Z4998 u15 15) u79 79),Z1487,Z1487⟩,⟨(R Z2342 u110 110),(R Z5560 u114 114),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3088,Z6402,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3430,Z6782,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z4350,Z7800,(R u117 Z1062 117)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5158,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2662,Z5794,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z335 4),Z3649,Z7076,(R u4 Z335 4)⟩,⟨Z1205,Z4658,Z1205,Z1205⟩,⟨Z1973,Z5304,Z1973,Z1973⟩,⟨(R u53 Z2763 53),Z5962,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3876,Z7290,(R u4 Z563 4)⟩,⟨Z1370,(R (R Z4930 u15 15) u79 79),Z1370,Z1370⟩,⟨Z2210,(R Z5456 u103 103),Z2210,Z2210⟩,⟨(R u121 Z2945 121),Z6224,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z882,Z4162,Z7544,Z882⟩,⟨(R u96 Z1530 96),(R (R Z5025 u15 15) u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2402,Z5582,Z2402,Z2402⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6462,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3503,Z6837,(R u68 Z164 68)⟩,⟨Z1103,Z4406,Z1103,Z1103⟩,⟨Z1815,(R Z5179 u114 114),Z1815,Z1815⟩,⟨Z2684,Z5816,Z2684,Z2684⟩⟩,⟨⟨(R u68 Z373 68),Z3735,Z7122,(R u68 Z373 68)⟩,⟨(R u57 Z1239 57),(R Z4688 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2036,Z5338,Z2036,Z2036⟩,⟨(R u53 Z2822 53),Z6022,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4058 u15 15) u79 79),Z7428,(R u78 Z632 78)⟩,⟨Z1394,(R (R Z4949 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2240,Z5493,Z2240,Z2240⟩,⟨Z2999,Z6301,Z2999,Z2999⟩⟩,⟨⟨Z935,Z4208,Z7633,Z935⟩,⟨Z1553,(R (R Z5041 u15 15) u79 79),Z1553,Z1553⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z5681 u114 114),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R u128 Z3298 128),Z6526,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3341,Z6592,(R u65 Z23 65)⟩,⟨(R u4 Z980 4),Z4278,Z7691,(R u4 Z980 4)⟩,⟨(R u96 Z1638 96),Z5076,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2498,Z5701,Z2498,Z2498⟩⟩,⟨⟨(R u65 Z212 65),Z3579,Z6910,(R u65 Z212 65)⟩,⟨Z1137,(R Z4520 u103 103),Z1137,Z1137⟩,⟨(R u68 Z1860 68),(R Z5224 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),(R Z5839 u114 114),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z436,Z3801,Z7191,Z436⟩,⟨Z1305,Z4724,Z1305,Z1305⟩,⟨(R Z2081 u103 103),(R Z5397 u114 114),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u128 Z2902 128),Z6106,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z4098 u15 15) u79 79) u114 114),Z7465,(R (R u78 Z702 78) u110 110)⟩,⟨Z1447,(R (R (R Z4973 u15 15) u79 79) u114 114),Z1447,Z1447⟩,⟨Z2293,(R Z5534 u103 103),Z2293,Z2293⟩,⟨(R u121 Z3041 121),Z6358,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3388,Z6682,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),Z4312,Z7760,(R u68 Z1016 68)⟩,⟨(R u65 Z1689 65),Z5131,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z5731 u103 103),Z2613,Z2613⟩⟩,⟨⟨Z277,Z3603,Z7013,Z277⟩,⟨Z1176,Z4634,Z1176,Z1176⟩,⟨(R u46 Z1935 46),Z5288,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2750 117),(R Z5862 u114 114),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3854,Z7243,(R Z541 u79 79)⟩,⟨Z1339,(R (R (R Z4915 u15 15) u79 79) u114 114),Z1339,Z1339⟩,⟨(R u46 (R u42 Z2141 42) 46),Z5416,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u121 Z2933 121),Z6173,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4117 u15 15) u79 79),Z7514,(R u1 Z817 1)⟩,⟨Z1498,(R (R (R Z5003 u15 15) u79 79) u103 103),Z1498,Z1498⟩,⟨Z2347,Z5565,Z2347,Z2347⟩,⟨Z3094,Z6414,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3470,Z6788,(R u4 Z150 4)⟩,⟨(R u117 Z1069 117),Z4362,Z7806,(R u117 Z1069 117)⟩,⟨Z1770,(R Z5166 u114 114),Z1770,Z1770⟩,⟨Z2667,Z5800,Z2667,Z2667⟩⟩,⟨⟨(R u4 Z345 4),Z3689,Z7086,(R u4 Z345 4)⟩,⟨(R u96 Z1210 96),Z4666,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z1978,Z5309,Z1978,Z1978⟩,⟨(R u117 Z2788 117),Z5978,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3881,Z7401,(R u68 Z577 68)⟩,⟨Z1377,(R (R Z4934 u15 15) u79 79),Z1377,Z1377⟩,⟨Z2220,(R Z5475 u114 114),Z2220,Z2220⟩,⟨(R u57 (R u42 Z2949 42) 57),Z6250,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨Z891,Z4173,Z7567,Z891⟩,⟨Z1535,(R (R Z5029 u15 15) u79 79),Z1535,Z1535⟩,⟨Z2407,Z5586,Z2407,Z2407⟩,⟨(R Z3209 u110 110),Z6484,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3530,Z6846,(R u68 Z168 68)⟩,⟨Z1115,Z4418,Z1115,Z1115⟩,⟨(R u4 Z1822 4),Z5184,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2700,Z5821,Z2700,Z2700⟩⟩,⟨⟨Z384,Z3775,Z7129,Z384⟩,⟨(R u121 Z1268 121),(R Z4692 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2044,Z5355,Z2044,Z2044⟩,⟨(R u117 Z2843 117),Z6046,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z644,(R (R Z4068 u15 15) u79 79),Z7434,Z644⟩,⟨Z1410,(R (R Z4954 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u42 Z2245 42),(R Z5498 u114 114),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3003 57),Z6309,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z947,Z4224,Z7643,Z947⟩,⟨Z1571,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1571,Z1571⟩,⟨(R u46 Z2455 46),Z5685,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨(R u128 (R u96 Z3303 96) 128),Z6538,(R u128 (R u96 Z3303 96) 128),(R u128 (R u96 Z3303 96) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u128 (R u96 Z3308 96) 128),Z6549,(R u1 Z7 1)⟩,⟨Z958,Z4242,Z7650,Z958⟩,⟨(R u96 Z1584 96),(R (R Z5050 u15 15) u79 79),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u46 Z2467 46),Z5690,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u68 Z173 68),Z3543,Z6863,(R u68 Z173 68)⟩,⟨Z1124,Z4488,Z1124,Z1124⟩,⟨(R u4 Z1833 4),Z5191,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2714 u114 114),(R Z5826 u114 114),(R Z2714 u114 114),(R Z2714 u114 114)⟩⟩,⟨⟨(R u1 Z396 1),Z3784,Z7139,(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),Z4702,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2067,(R Z5366 u103 103),Z2067,Z2067⟩,⟨Z2878,Z6062,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z681 78),(R (R (R Z4080 u15 15) u79 79) u103 103),Z7441,(R u78 Z681 78)⟩,⟨(R u96 Z1421 96),(R (R (R Z4960 u15 15) u79 79) u114 114),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2261,Z5505,Z2261,Z2261⟩,⟨(R u57 Z3014 57),Z6322,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,Z6618,(R u65 Z28 65)⟩,⟨(R u4 Z989 4),(R Z4289 u114 114),Z7710,(R u4 Z989 4)⟩,⟨(R u96 Z1643 96),(R Z5082 u114 114),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5706,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z228,Z3586,Z6940,Z228⟩,⟨Z1154,(R Z4538 u103 103),Z1154,Z1154⟩,⟨(R u53 Z1874 53),Z5256,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2738 117),Z5846,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3823,Z7199,(R u78 Z472 78)⟩,⟨Z1317,Z4730,Z1317,Z1317⟩,⟨(R u57 (R u42 Z2091 42) 57),(R Z5403 u114 114),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z2914 57),Z6126,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4105 u15 15) u79 79),Z7474,(R (R Z780 u14 14) u15 15)⟩,⟨Z1464,(R (R Z4978 u15 15) u79 79),Z1464,Z1464⟩,⟨(R u46 Z2304 46),Z5552,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3075 u64 64),Z6374,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3417,Z6734,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z4334,Z7784,(R u53 Z1038 53)⟩,⟨Z1706,(R Z5140 u103 103),Z1706,Z1706⟩,⟨Z2639,(R (R Z5741 u103 103) u114 114),Z2639,Z2639⟩⟩,⟨⟨Z304,Z3633,Z7038,Z304⟩,⟨Z1181,Z4646,Z1181,Z1181⟩,⟨Z1954,Z5294,Z1954,Z1954⟩,⟨(R u53 Z2756 53),Z5868,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z548 4),Z3862,Z7259,(R u4 Z548 4)⟩,⟨Z1344,(R (R Z4921 u15 15) u79 79),Z1344,Z1344⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z5443 u103 103),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u121 Z2938 121),Z6194,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4128,Z7523,(R u65 Z845 65)⟩,⟨Z1509,(R (R (R Z5008 u15 15) u79 79) u103 103),Z1509,Z1509⟩,⟨(R u46 (R u42 Z2354 42) 46),Z5570,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩,⟨Z3102,Z6429,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3489,Z6803,(R u4 Z156 4)⟩,⟨Z1087,Z4368,Z7824,Z1087⟩,⟨Z1788,(R Z5172 u114 114),Z1788,Z1788⟩,⟨Z2674,(R Z5806 u114 114),Z2674,Z2674⟩⟩,⟨⟨(R u4 Z353 4),Z3710,Z7108,(R u4 Z353 4)⟩,⟨(R u96 Z1219 96),(R Z4676 u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1995,Z5322,Z1995,Z1995⟩,⟨(R u53 Z2809 53),Z5994,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z587 68),(R Z3930 u103 103),Z7413,(R u68 Z587 68)⟩,⟨Z1387,(R (R Z4940 u15 15) u79 79),Z1387,Z1387⟩,⟨Z2228,Z5484,Z2228,Z2228⟩,⟨(R u57 (R u42 Z2954 42) 57),Z6266,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R Z913 u114 114),Z4182,Z7586,(R Z913 u114 114)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R Z5034 u15 15) u79 79),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2418,(R Z5662 u103 103),Z2418,Z2418⟩,⟨(R Z3234 u64 64),Z6501,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3317,Z6561,(R u1 Z13 1)⟩,⟨Z967,Z4250,Z7665,Z967⟩,⟨Z1594,(R (R Z5054 u15 15) u79 79),Z1594,Z1594⟩,⟨Z2485,(R Z5694 u114 114),Z2485,Z2485⟩⟩,⟨⟨(R u1 Z180 1),Z3550,Z6872,(R u1 Z180 1)⟩,⟨Z1128,Z4498,Z1128,Z1128⟩,⟨(R u4 Z1838 4),Z5203,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2718 u114 114),Z5831,(R Z2718 u114 114),(R Z2718 u114 114)⟩⟩,⟨⟨(R u65 Z421 65),Z3792,Z7160,(R u65 Z421 65)⟩,⟨Z1288,Z4707,Z1288,Z1288⟩,⟨Z2072,(R Z5371 u103 103),Z2072,Z2072⟩,⟨(R Z2885 u64 64),Z6077,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4090 u15 15) u79 79),Z7450,(R u78 Z689 78)⟩,⟨(R u96 Z1427 96),(R (R Z4964 u15 15) u79 79),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2275,Z5524,Z2275,Z2275⟩,⟨(R u121 Z3028 121),Z6329,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,Z6642,(R u65 Z32 65)⟩,⟨(R u68 Z1004 68),Z4296,Z7730,(R u68 Z1004 68)⟩,⟨(R u96 Z1649 96),Z5087,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5723 u103 103),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z254 u14 14),Z3593,Z6976,(R Z254 u14 14)⟩,⟨Z1160,(R Z4600 u114 114),Z1160,Z1160⟩,⟨(R u117 Z1903 117),(R Z5264 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2742 117),(R Z5854 u114 114),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z514 u15 15),Z3829,Z7220,(R Z514 u15 15)⟩,⟨Z1330,(R (R Z4905 u15 15) u79 79),Z1330,Z1330⟩,⟨(R u121 Z2123 121),Z5408,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),Z6138,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4110 u15 15) u79 79),Z7481,(R (R Z784 u14 14) u32 32)⟩,⟨Z1472,(R (R Z4995 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2334,Z5557,Z2334,Z2334⟩,⟨(R u128 Z3084 128),Z6390,(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3425,Z6757,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),Z4344,Z7794,(R u117 Z1056 117)⟩,⟨Z1735,(R Z5146 u103 103),Z1735,Z1735⟩,⟨Z2649,(R Z5751 u103 103),Z2649,Z2649⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3642,Z7071,(R (R Z332 u79 79) u103 103)⟩,⟨Z1192,Z4654,Z1192,Z1192⟩,⟨Z1969,(R Z5300 u114 114),Z1969,Z1969⟩,⟨(R u53 Z2760 53),Z5923,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3873,Z7273,(R u4 Z557 4)⟩,⟨Z1358,(R (R (R Z4926 u15 15) u79 79) u103 103),Z1358,Z1358⟩,⟨Z2196,Z5450,Z2196,Z2196⟩,⟨(R u121 Z2942 121),Z6213,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z859,(R Z4146 u103 103),Z7529,Z859⟩,⟨(R u96 Z1527 96),(R (R Z5021 u15 15) u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u46 Z2362 46),(R Z5574 u114 114),(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6453,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3498,Z6826,(R u68 Z161 68)⟩,⟨Z1098,Z4394,Z7840,Z1098⟩,⟨Z1805,Z5176,Z1805,Z1805⟩,⟨Z2680,Z5812,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z367 68),Z3722,Z7116,(R u68 Z367 68)⟩,⟨(R u96 Z1228 96),(R Z4682 u114 114),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2030,(R Z5334 u114 114),Z2030,Z2030⟩,⟨(R u53 Z2819 53),Z6010,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z599,(R (R Z4052 u15 15) u79 79),Z7424,Z599⟩,⟨Z1391,(R (R Z4945 u15 15) u79 79),Z1391,Z1391⟩,⟨Z2237,Z5489,Z2237,Z2237⟩,⟨(R u121 Z2976 121),Z6286,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z917,Z4194,Z7599,Z917⟩,⟨Z1544,(R (R Z5038 u15 15) u79 79),Z1544,Z1544⟩,⟨(R Z2448 u103 103),Z5678,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u128 (R u96 Z3294 96) 128),Z6514,(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3325,Z6578,(R u65 Z20 65)⟩,⟨(R u4 Z973 4),Z4258,Z7679,(R u4 Z973 4)⟩,⟨(R u96 Z1635 96),Z5066,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2489,Z5698,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z206 65),Z3570,Z6902,(R u65 Z206 65)⟩,⟨Z1134,Z4508,Z1134,Z1134⟩,⟨(R u68 Z1854 68),Z5215,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),Z5836,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3797,Z7188,(R u65 Z428 65)⟩,⟨Z1299,Z4718,Z1299,Z1299⟩,⟨(R Z2078 u103 103),(R Z5391 u114 114),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u128 Z2899 128),Z6092,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4095 u15 15) u79 79),Z7458,(R u78 Z699 78)⟩,⟨(R u96 Z1432 96),(R (R Z4970 u15 15) u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2290 u106 106),Z5529,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 Z3038 121),Z6342,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3384,Z6666,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),Z4309,Z7751,(R u68 Z1012 68)⟩,⟨(R u96 Z1653 96),Z5108,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2581,(R Z5728 u103 103),Z2581,Z2581⟩⟩,⟨⟨(R u78 Z268 78),Z3599,Z7006,(R u78 Z268 78)⟩,⟨Z1169,Z4624,Z1169,Z1169⟩,⟨(R u117 Z1917 117),Z5282,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2747 117),(R Z5859 u114 114),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z529,Z3837,Z7238,Z529⟩,⟨Z1336,(R (R (R Z4910 u15 15) u79 79) u103 103),Z1336,Z1336⟩,⟨(R u46 (R u42 Z2137 42) 46),Z5413,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u121 Z2930 121),Z6150,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4114 u15 15) u79 79),Z7510,(R u78 Z799 78)⟩,⟨Z1495,(R (R Z4999 u15 15) u79 79),Z1495,Z1495⟩,⟨(R Z2344 u110 110),Z5562,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u128 Z3090 128),Z6406,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3445,Z6785,(R u4 Z144 4)⟩,⟨(R u117 Z1064 117),Z4354,Z7801,(R u117 Z1064 117)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5162,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2663,Z5795,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z339 4),Z3651,Z7079,(R u4 Z339 4)⟩,⟨(R Z1206 u32 32),Z4659,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z1974 u110 110),Z5305,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2782 117),Z5966,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3877,Z7389,(R u4 Z564 4)⟩,⟨Z1372,(R (R (R Z4931 u15 15) u79 79) u114 114),Z1372,Z1372⟩,⟨Z2212,(R Z5457 u103 103),Z2212,Z2212⟩,⟨Z2946,Z6226,Z2946,Z2946⟩⟩,⟨⟨Z885,Z4164,Z7547,Z885⟩,⟨(R u78 Z1532 78),(R (R Z5026 u15 15) u79 79),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2403,Z5583,Z2403,Z2403⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6470,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3505,Z6842,(R u68 Z165 68)⟩,⟨Z1108,Z4410,Z1108,Z1108⟩,⟨(R Z1816 u103 103),(R Z5180 u114 114),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2689,(R Z5817 u114 114),Z2689,Z2689⟩⟩,⟨⟨(R u68 Z377 68),Z3756,Z7123,(R u68 Z377 68)⟩,⟨(R u57 Z1242 57),(R Z4689 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2038,Z5339,Z2038,Z2038⟩,⟨(R u117 Z2833 117),Z6030,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4062 u15 15) u79 79),Z7429,(R u78 Z633 78)⟩,⟨Z1396,(R (R Z4950 u15 15) u79 79),Z1396,Z1396⟩,⟨Z2241,(R Z5494 u114 114),Z2241,Z2241⟩,⟨(R u57 Z3000 57),Z6302,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z938,(R Z4210 u103 103),Z7635,Z938⟩,⟨Z1564,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1564,Z1564⟩,⟨(R (R Z2452 u79 79) u103 103),Z5682,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R u128 (R u96 Z3299 96) 128),Z6533,(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3351,Z6594,(R u65 Z24 65)⟩,⟨(R u4 Z982 4),Z4282,Z7692,(R u4 Z982 4)⟩,⟨(R u128 (R u96 Z1639 96) 128),(R Z5077 u103 103),(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u128 Z2499 128),Z5702,(R u128 Z2499 128),(R u128 Z2499 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3581,Z6934,(R u65 Z213 65)⟩,⟨Z1146,(R Z4524 u103 103),Z1146,Z1146⟩,⟨(R u68 Z1862 68),Z5234,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2734 53),(R Z5841 u114 114),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z440,Z3803,Z7192,Z440⟩,⟨Z1310,Z4725,Z1310,Z1310⟩,⟨Z2082,Z5398,Z2082,Z2082⟩,⟨(R u128 Z2903 128),Z6110,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7466,(R (R u78 Z703 78) u110 110)⟩,⟨Z1448,(R (R Z4974 u15 15) u79 79),Z1448,Z1448⟩,⟨(R Z2294 u106 106),(R Z5535 u103 103),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3052,Z6361,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3390,Z6702,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1018,Z4314,Z7761,Z1018⟩,⟨(R u65 Z1692 65),(R Z5132 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,(R (R Z5732 u103 103) u114 114),Z2623,Z2623⟩⟩,⟨⟨Z281,Z3606,Z7017,Z281⟩,⟨Z1177,Z4636,Z1177,Z1177⟩,⟨Z1937,Z5289,Z1937,Z1937⟩,⟨(R u117 Z2751 117),Z5864,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z543,Z3858,Z7246,Z543⟩,⟨Z1340,(R (R Z4917 u15 15) u79 79),Z1340,Z1340⟩,⟨(R u42 Z2145 42),Z5417,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2934 121),Z6174,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4118 u15 15) u79 79),Z7516,(R u1 Z819 1)⟩,⟨Z1499,(R (R (R Z5004 u15 15) u79 79) u103 103),Z1499,Z1499⟩,⟨(R u46 (R u42 Z2349 42) 46),(R Z5566 u114 114),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R u128 Z3095 128),Z6418,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3471,Z6790,(R u4 Z152 4)⟩,⟨Z1070,Z4364,Z7809,Z1070⟩,⟨Z1771,Z5168,Z1771,Z1771⟩,⟨Z2668,Z5801,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z346 4),Z3690,Z7087,(R u4 Z346 4)⟩,⟨Z1212,Z4668,Z1212,Z1212⟩,⟨Z1981,Z5310,Z1981,Z1981⟩,⟨(R u117 Z2789 117),Z5982,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z580 68),Z3882,Z7402,(R u68 Z580 68)⟩,⟨Z1379,(R (R Z4935 u15 15) u79 79),Z1379,Z1379⟩,⟨Z2221,Z5478,Z2221,Z2221⟩,⟨(R u57 Z2950 57),Z6253,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z892,Z4174,Z7576,Z892⟩,⟨(R u78 Z1536 78),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2409,(R Z5655 u103 103),Z2409,Z2409⟩,⟨Z3211,Z6486,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3531,Z6857,(R u68 Z169 68)⟩,⟨Z1116,Z4420,Z1116,Z1116⟩,⟨(R u4 Z1825 4),Z5186,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2701,Z5822,Z2701,Z2701⟩⟩,⟨⟨Z387,Z3776,Z7131,Z387⟩,⟨(R u121 Z1270 121),Z4694,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2047,Z5359,Z2047,Z2047⟩,⟨(R u117 Z2845 117),Z6050,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z645,(R (R Z4074 u15 15) u79 79),Z7435,Z645⟩,⟨(R Z1415 u32 32),(R (R (R Z4955 u15 15) u79 79) u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2248,Z5500,Z2248,Z2248⟩,⟨(R u57 Z3010 57),Z6310,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z948,(R Z4230 u114 114),Z7644,Z948⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R (R Z5046 u15 15) u79 79) u114 114),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u46 Z2456 46),Z5686,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨(R u128 Z3304 128),Z6541,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R u96 Z3309 96) 128),Z6550,(R u1 Z8 1)⟩,⟨Z961,Z4244,Z7657,Z961⟩,⟨(R u96 Z1586 96),(R (R Z5051 u15 15) u79 79),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u46 Z2469 46),Z5691,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u68 Z174 68),Z3545,Z6864,(R u68 Z174 68)⟩,⟨Z1125,(R Z4490 u114 114),Z1125,Z1125⟩,⟨(R u4 Z1834 4),Z5192,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2715 u114 114),(R Z5827 u114 114),(R Z2715 u114 114),(R Z2715 u114 114)⟩⟩,⟨⟨(R u1 Z398 1),Z3786,Z7140,(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z4704,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2068,(R (R Z5367 u103 103) u114 114),Z2068,Z2068⟩,⟨(R Z2880 u64 64),Z6066,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4085 u15 15) u79 79),Z7442,(R u78 Z683 78)⟩,⟨Z1422,(R (R Z4961 u15 15) u79 79),Z1422,Z1422⟩,⟨Z2267,Z5507,Z2267,Z2267⟩,⟨(R u57 Z3015 57),Z6325,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,Z6622,(R u65 Z29 65)⟩,⟨(R u4 Z990 4),(R Z4290 u114 114),Z7720,(R u4 Z990 4)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z5083,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5707,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z249 u14 14),Z3587,Z6943,(R Z249 u14 14)⟩,⟨Z1155,(R Z4542 u103 103),Z1155,Z1155⟩,⟨(R u53 Z1885 53),(R Z5261 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2739 117),Z5848,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3826,Z7200,(R u78 Z478 78)⟩,⟨Z1322,Z4731,Z1322,Z1322⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z5404 u114 114),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u57 Z2918 57),Z6129,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4106 u15 15) u79 79),Z7476,(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1469,(R (R (R Z4991 u15 15) u79 79) u103 103),Z1469,Z1469⟩,⟨Z2308,(R Z5553 u114 114),Z2308,Z2308⟩,⟨Z3076,Z6377,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3418,Z6740,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z4336,Z7785,(R u53 Z1041 53)⟩,⟨Z1712,(R Z5141 u103 103),Z1712,Z1712⟩,⟨Z2645,(R (R Z5742 u103 103) u114 114),Z2645,Z2645⟩⟩,⟨⟨(R Z306 u15 15),Z3635,Z7042,(R Z306 u15 15)⟩,⟨Z1182,Z4648,Z1182,Z1182⟩,⟨Z1957,Z5297,Z1957,Z1957⟩,⟨(R u53 Z2757 53),Z5871,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z551 4),Z3863,Z7265,(R u4 Z551 4)⟩,⟨Z1346,(R (R Z4922 u15 15) u79 79),Z1346,Z1346⟩,⟨(R u42 Z2160 42),Z5447,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2939 121),Z6202,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4130,Z7525,(R u65 Z849 65)⟩,⟨Z1518,(R (R (R Z5009 u15 15) u79 79) u103 103),Z1518,Z1518⟩,⟨(R u46 Z2356 46),Z5571,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6430,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3491,Z6818,(R u4 Z157 4)⟩,⟨Z1088,Z4374,Z7825,Z1088⟩,⟨Z1789,Z5173,Z1789,Z1789⟩,⟨Z2677,Z5808,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z361 68),Z3716,Z7112,(R u68 Z361 68)⟩,⟨(R u96 Z1222 96),(R Z4677 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1998,Z5326,Z1998,Z1998⟩,⟨(R u53 Z2810 53),Z5998,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3938,Z7414,(R u68 Z589 68)⟩,⟨Z1388,(R (R (R Z4941 u15 15) u79 79) u103 103),Z1388,Z1388⟩,⟨Z2230,Z5485,Z2230,Z2230⟩,⟨(R u57 Z2955 57),Z6270,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z914 u114 114),Z4186,Z7588,(R Z914 u114 114)⟩,⟨(R u96 Z1541 96),(R (R Z5035 u15 15) u79 79),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2428,Z5673,Z2428,Z2428⟩,⟨(R Z3235 u64 64),Z6502,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3319,Z6562,(R u1 Z14 1)⟩,⟨Z968,Z4251,Z7671,Z968⟩,⟨Z1597,(R (R Z5055 u15 15) u79 79),Z1597,Z1597⟩,⟨(R u128 Z2486 128),(R Z5695 u114 114),(R u128 Z2486 128),(R u128 Z2486 128)⟩⟩,⟨⟨(R u1 Z186 1),Z3563,Z6875,(R u1 Z186 1)⟩,⟨Z1129,Z4502,Z1129,Z1129⟩,⟨(R u68 Z1848 68),Z5204,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),Z5833,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3793,Z7164,(R u65 Z422 65)⟩,⟨Z1289,Z4708,Z1289,Z1289⟩,⟨Z2073,(R Z5372 u103 103),Z2073,Z2073⟩,⟨(R u128 Z2893 128),Z6078,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4091 u15 15) u79 79),Z7451,(R u78 Z690 78)⟩,⟨Z1429,(R (R Z4965 u15 15) u79 79),Z1429,Z1429⟩,⟨Z2276,Z5525,Z2276,Z2276⟩,⟨(R u121 Z3029 121),Z6330,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3376,Z6646,(R u65 Z33 65)⟩,⟨(R u68 Z1006 68),Z4298,Z7736,(R u68 Z1006 68)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5095,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5724 u103 103),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u78 Z262 78),Z3594,Z6979,(R u78 Z262 78)⟩,⟨Z1161,Z4608,Z1161,Z1161⟩,⟨(R u117 Z1905 117),(R Z5266 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2743 117),(R Z5855 u114 114),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z515 u15 15),Z3830,Z7221,(R Z515 u15 15)⟩,⟨Z1331,(R (R Z4906 u15 15) u79 79),Z1331,Z1331⟩,⟨(R u121 Z2125 121),Z5409,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z6142,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4111 u15 15) u79 79),Z7486,(R u96 (R u78 Z796 78) 96)⟩,⟨Z1473,(R (R (R Z4996 u15 15) u79 79) u114 114),Z1473,Z1473⟩,⟨Z2336,Z5558,Z2336,Z2336⟩,⟨Z3086,Z6392,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3427,Z6780,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4346 u114 114),Z7797,(R u117 Z1058 117)⟩,⟨Z1739,(R Z5147 u103 103),Z1739,Z1739⟩,⟨Z2660,(R Z5752 u103 103),Z2660,Z2660⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3645,Z7072,(R (R Z333 u79 79) u103 103)⟩,⟨Z1198,Z4656,Z1198,Z1198⟩,⟨(R Z1971 u110 110),(R Z5302 u114 114),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2761 53),Z5954,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3874,Z7280,(R u4 Z560 4)⟩,⟨Z1363,(R (R Z4928 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2198,Z5451,Z2198,Z2198⟩,⟨(R u121 Z2943 121),Z6214,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z864,Z4158,Z7533,Z864⟩,⟨(R u96 Z1528 96),(R (R Z5022 u15 15) u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u46 (R u42 Z2365 42) 46),(R Z5575 u114 114),(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6454,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3500,Z6827,(R u68 Z162 68)⟩,⟨Z1100,(R Z4398 u114 114),Z7846,Z1100⟩,⟨(R Z1813 u103 103),Z5177,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2681,Z5813,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z371 68),Z3727,Z7119,(R u68 Z371 68)⟩,⟨Z1231,(R Z4685 u114 114),Z1231,Z1231⟩,⟨Z2032,Z5336,Z2032,Z2032⟩,⟨(R u53 Z2820 53),Z6018,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4054 u15 15) u79 79),Z7426,(R (R Z621 u14 14) u15 15)⟩,⟨Z1392,(R (R (R Z4946 u15 15) u79 79) u114 114),Z1392,Z1392⟩,⟨Z2238,Z5490,Z2238,Z2238⟩,⟨(R u121 Z2979 121),Z6294,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z922,Z4198,Z7624,Z922⟩,⟨(R u78 Z1545 78),(R (R Z5039 u15 15) u79 79),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2449 u79 79) u103 103),Z5679,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R u128 Z3295 128),Z6522,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,Z6581,(R u65 Z21 65)⟩,⟨(R u4 Z976 4),Z4266,Z7685,(R u4 Z976 4)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z5071,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨(R u128 Z2490 128),Z5699,(R u128 Z2490 128),(R u128 Z2490 128)⟩⟩,⟨⟨(R u65 Z207 65),Z3575,Z6904,(R u65 Z207 65)⟩,⟨Z1135,Z4510,Z1135,Z1135⟩,⟨(R u68 Z1857 68),Z5220,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),Z5837,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3799,Z7189,(R u65 Z430 65)⟩,⟨Z1300,Z4720,Z1300,Z1300⟩,⟨(R Z2079 u103 103),Z5393,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u128 Z2900 128),Z6094,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4096 u15 15) u79 79),Z7461,(R (R u78 Z700 78) u110 110)⟩,⟨(R u96 Z1433 96),(R (R Z4971 u15 15) u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2291 u106 106),Z5530,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z3039 121),Z6350,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3385,Z6678,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z4310,Z7756,(R u68 Z1013 68)⟩,⟨(R u1 Z1663 1),Z5114,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z5729 u103 103),Z2582,Z2582⟩⟩,⟨⟨(R u78 Z269 78),Z3601,Z7009,(R u78 Z269 78)⟩,⟨Z1172,(R Z4626 u114 114),Z1172,Z1172⟩,⟨Z1924,(R Z5286 u114 114),Z1924,Z1924⟩,⟨(R u117 Z2748 117),(R Z5860 u114 114),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z535,Z3839,Z7241,Z535⟩,⟨Z1337,(R (R Z4913 u15 15) u79 79),Z1337,Z1337⟩,⟨(R u42 Z2138 42),Z5414,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2931 121),Z6160,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4115 u15 15) u79 79),Z7512,(R u96 (R u78 Z800 78) 96)⟩,⟨Z1496,(R (R Z5000 u15 15) u79 79),Z1496,Z1496⟩,⟨(R Z2345 u110 110),Z5563,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3092,Z6409,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3446,Z6786,(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),Z4356,Z7803,(R u117 Z1065 117)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5164,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2665,(R Z5796 u114 114),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z340 4),Z3661,Z7080,(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),Z4662,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z1975 u110 110),Z5306,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2783 117),Z5970,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3879,Z7390,(R u4 Z566 4)⟩,⟨Z1373,(R (R Z4932 u15 15) u79 79),Z1373,Z1373⟩,⟨Z2216,Z5473,Z2216,Z2216⟩,⟨(R u57 Z2947 57),Z6234,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z887,(R Z4165 u114 114),Z7552,Z887⟩,⟨Z1533,(R (R Z5027 u15 15) u79 79),Z1533,Z1533⟩,⟨Z2404,Z5584,Z2404,Z2404⟩,⟨Z3158,Z6474,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3506,Z6843,(R u68 Z166 68)⟩,⟨Z1113,Z4414,Z1113,Z1113⟩,⟨(R Z1817 u103 103),(R Z5181 u114 114),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2690,Z5818,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z378 68),Z3758,Z7126,(R u68 Z378 68)⟩,⟨(R u57 Z1248 57),(R Z4690 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2040,(R Z5352 u103 103),Z2040,Z2040⟩,⟨(R u117 Z2834 117),Z6034,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4064 u15 15) u79 79),Z7431,(R u78 Z634 78)⟩,⟨Z1398,(R (R Z4951 u15 15) u79 79),Z1398,Z1398⟩,⟨Z2242,(R Z5495 u114 114),Z2242,Z2242⟩,⟨(R u57 Z3001 57),Z6305,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z940,(R Z4212 u103 103),Z7640,Z940⟩,⟨Z1566,(R (R (R Z5043 u15 15) u79 79) u114 114),Z1566,Z1566⟩,⟨(R (R Z2453 u79 79) u103 103),Z5683,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R u128 (R u96 Z3300 96) 128),Z6534,(R u128 (R u96 Z3300 96) 128),(R u128 (R u96 Z3300 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,Z6602,(R u65 Z25 65)⟩,⟨(R u4 Z984 4),Z4284,Z7695,(R u4 Z984 4)⟩,⟨(R u96 Z1640 96),Z5079,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u128 Z2500 128),Z5703,(R u128 Z2500 128),(R u128 Z2500 128)⟩⟩,⟨⟨(R u65 Z214 65),Z3582,Z6935,(R u65 Z214 65)⟩,⟨Z1150,(R (R Z4530 u103 103) u114 114),Z1150,Z1150⟩,⟨(R u68 Z1863 68),Z5250,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2735 53),(R Z5842 u114 114),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u42 Z456 42),Z3805,Z7193,(R u42 Z456 42)⟩,⟨Z1311,Z4726,Z1311,Z1311⟩,⟨Z2083,Z5399,Z2083,Z2083⟩,⟨Z2904,Z6114,Z2904,Z2904⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z4101 u15 15) u79 79),Z7468,(R (R u78 Z704 78) u110 110)⟩,⟨Z1449,(R (R Z4975 u15 15) u79 79),Z1449,Z1449⟩,⟨Z2295,(R (R Z5536 u103 103) u114 114),Z2295,Z2295⟩,⟨Z3072,Z6362,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3412,Z6716,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z4322,Z7766,Z1023⟩,⟨(R u65 Z1694 65),Z5134,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,(R Z5736 u103 103),Z2634,Z2634⟩⟩,⟨⟨Z291,Z3613,Z7019,Z291⟩,⟨Z1178,Z4638,Z1178,Z1178⟩,⟨(R u46 Z1939 46),Z5290,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2752 117),Z5865,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z544 u79 79),Z3859,Z7248,(R Z544 u79 79)⟩,⟨Z1341,(R (R Z4918 u15 15) u79 79),Z1341,Z1341⟩,⟨(R u46 (R u42 Z2147 42) 46),Z5422,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u121 Z2935 121),Z6182,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4120 u15 15) u79 79),Z7517,(R u1 Z823 1)⟩,⟨Z1500,(R (R (R Z5005 u15 15) u79 79) u103 103),Z1500,Z1500⟩,⟨(R u46 Z2350 46),Z5567,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u128 Z3096 128),Z6422,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3472,Z6791,(R u4 Z153 4)⟩,⟨Z1076,Z4365,Z7810,Z1076⟩,⟨Z1773,Z5169,Z1773,Z1773⟩,⟨Z2669,(R Z5802 u114 114),Z2669,Z2669⟩⟩,⟨⟨(R u4 Z347 4),Z3691,Z7089,(R u4 Z347 4)⟩,⟨(R u96 Z1213 96),Z4670,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1982,Z5311,Z1982,Z1982⟩,⟨Z2806,Z5986,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z581 68),Z3883,Z7408,(R u68 Z581 68)⟩,⟨Z1381,(R (R Z4936 u15 15) u79 79),Z1381,Z1381⟩,⟨Z2222,Z5480,Z2222,Z2222⟩,⟨(R u57 Z2951 57),Z6254,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z895,Z4175,Z7578,Z895⟩,⟨(R u96 Z1537 96),(R (R Z5031 u15 15) u79 79),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2412,(R Z5656 u103 103),Z2412,Z2412⟩,⟨Z3231,Z6493,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3534,Z6858,(R u68 Z170 68)⟩,⟨Z1119,(R Z4472 u103 103),Z1119,Z1119⟩,⟨(R u4 Z1827 4),Z5188,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2709,(R Z5823 u114 114),Z2709,Z2709⟩⟩,⟨⟨(R u1 Z389 1),Z3778,Z7132,(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),Z4696,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2052,Z5362,Z2052,Z2052⟩,⟨(R u117 Z2847 117),Z6054,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4076 u15 15) u79 79),Z7437,(R Z651 u79 79)⟩,⟨Z1418,(R (R Z4957 u15 15) u79 79),Z1418,Z1418⟩,⟨(R u42 Z2254 42),Z5501,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u57 Z3011 57),Z6313,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z952,Z4234,Z7646,Z952⟩,⟨(R u96 Z1580 96),(R (R Z5047 u15 15) u79 79),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u46 Z2458 46),(R Z5687 u114 114),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨(R u128 (R u96 Z3305 96) 128),Z6542,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u128 (R u96 Z3310 96) 128),Z6557,(R u1 Z9 1)⟩,⟨Z964,Z4246,Z7660,Z964⟩,⟨(R u96 Z1588 96),(R (R Z5052 u15 15) u79 79),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2472,Z5692,Z2472,Z2472⟩⟩,⟨⟨Z175,Z3546,Z6869,Z175⟩,⟨Z1126,(R Z4492 u114 114),Z1126,Z1126⟩,⟨(R u4 Z1836 4),Z5193,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2716 u114 114),Z5829,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R u65 Z415 65),Z3787,Z7146,(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z4705,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2070,(R Z5368 u103 103),Z2070,Z2070⟩,⟨(R Z2881 u64 64),Z6070,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4086 u15 15) u79 79),Z7447,(R u78 Z684 78)⟩,⟨Z1423,(R (R Z4962 u15 15) u79 79),Z1423,Z1423⟩,⟨Z2273,Z5508,Z2273,Z2273⟩,⟨(R u121 Z3026 121),Z6326,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3372,Z6630,(R u65 Z30 65)⟩,⟨(R u68 Z999 68),Z4294,Z7724,(R u68 Z999 68)⟩,⟨(R u128 (R u96 Z1647 96) 128),Z5084,(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5717 u103 103),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R Z250 u14 14),Z3589,Z6944,(R Z250 u14 14)⟩,⟨Z1156,(R Z4544 u103 103),Z1156,Z1156⟩,⟨(R u53 Z1887 53),(R (R Z5262 u103 103) u114 114),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2740 117),Z5849,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3827,Z7204,(R Z490 u106 106)⟩,⟨Z1328,Z4732,Z1328,Z1328⟩,⟨(R u57 Z2095 57),(R Z5405 u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),Z6130,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4108 u15 15) u79 79),Z7477,(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1470,(R (R Z4993 u15 15) u79 79),Z1470,Z1470⟩,⟨Z2313,Z5555,Z2313,Z2313⟩,⟨(R Z3077 u64 64),Z6378,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3422,Z6742,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z4338,Z7788,(R u53 Z1043 53)⟩,⟨(R u42 Z1726 42),(R (R Z5142 u103 103) u114 114),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2646,(R Z5745 u103 103),Z2646,Z2646⟩⟩,⟨⟨(R Z328 u79 79),Z3639,Z7068,(R Z328 u79 79)⟩,⟨Z1186,(R Z4650 u114 114),Z1186,Z1186⟩,⟨Z1962,(R Z5298 u114 114),Z1962,Z1962⟩,⟨(R u53 Z2758 53),Z5872,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z554 4),Z3866,Z7270,(R u4 Z554 4)⟩,⟨Z1347,(R (R Z4923 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2189,(R Z5448 u114 114),Z2189,Z2189⟩,⟨(R u121 Z2940 121),Z6206,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4134,Z7526,(R u65 Z851 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5010 u15 15) u79 79) u103 103),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u46 (R u42 Z2359 42) 46),(R Z5572 u114 114),(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6440,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3493,Z6821,(R u4 Z158 4)⟩,⟨Z1090,Z4388,Z7834,Z1090⟩,⟨Z1791,Z5174,Z1791,Z1791⟩,⟨Z2678,Z5809,Z2678,Z2678⟩⟩,⟨⟨(R u68 Z365 68),Z3719,Z7113,(R u68 Z365 68)⟩,⟨(R u96 Z1223 96),(R Z4678 u114 114),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2000,(R Z5329 u103 103),Z2000,Z2000⟩,⟨(R u53 Z2817 53),Z6002,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3942,Z7420,(R u68 Z590 68)⟩,⟨Z1389,(R (R Z4943 u15 15) u79 79),Z1389,Z1389⟩,⟨Z2233,Z5487,Z2233,Z2233⟩,⟨(R u57 (R u42 Z2956 42) 57),Z6274,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R Z915 u114 114),Z4188,Z7591,(R Z915 u114 114)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R (R Z5036 u15 15) u79 79) u114 114),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2430,(R Z5674 u114 114),Z2430,Z2430⟩,⟨Z3237,Z6509,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3321,Z6570,(R u1 Z15 1)⟩,⟨Z969,Z4252,Z7673,Z969⟩,⟨(R Z1605 u79 79),(R (R Z5056 u15 15) u79 79),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2487,(R Z5696 u114 114),Z2487,Z2487⟩⟩,⟨⟨(R u1 Z192 1),Z3566,Z6876,(R u1 Z192 1)⟩,⟨Z1130,Z4504,Z1130,Z1130⟩,⟨(R u68 Z1851 68),Z5207,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2722 53),Z5834,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3794,Z7165,(R u65 Z424 65)⟩,⟨Z1290,Z4714,Z1290,Z1290⟩,⟨Z2076,Z5388,Z2076,Z2076⟩,⟨(R u128 Z2894 128),Z6082,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4092 u15 15) u79 79),Z7455,(R u78 Z692 78)⟩,⟨Z1430,(R (R Z4967 u15 15) u79 79),Z1430,Z1430⟩,⟨Z2278,(R Z5526 u114 114),Z2278,Z2278⟩,⟨(R u121 Z3036 121),Z6338,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3380,Z6654,(R u65 Z34 65)⟩,⟨(R u68 Z1008 68),Z4302,Z7745,(R u68 Z1008 68)⟩,⟨(R u128 (R u96 Z1651 96) 128),(R Z5096 u114 114),(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5725 u103 103),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z263 78),Z3596,Z6989,(R u78 Z263 78)⟩,⟨Z1162,Z4612,Z1162,Z1162⟩,⟨(R u117 Z1907 117),(R Z5267 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2744 117),(R Z5856 u114 114),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z517,Z3833,Z7227,Z517⟩,⟨Z1334,(R (R Z4907 u15 15) u79 79),Z1334,Z1334⟩,⟨(R u121 Z2126 121),Z5411,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),Z6145,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4112 u15 15) u79 79),Z7501,(R u78 Z797 78)⟩,⟨Z1479,(R (R Z4997 u15 15) u79 79),Z1479,Z1479⟩,⟨Z2339,Z5559,Z2339,Z2339⟩,⟨Z3087,Z6394,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3428,Z6781,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4348 u114 114),Z7798,(R u117 Z1059 117)⟩,⟨(R Z1760 u106 106),Z5157,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,Z5789,Z2661,Z2661⟩⟩,⟨⟨Z334,Z3647,Z7073,Z334⟩,⟨(R Z1203 u32 32),Z4657,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z1972 u110 110),Z5303,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2762 53),Z5958,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3875,Z7284,(R u4 Z561 4)⟩,⟨Z1367,(R (R Z4929 u15 15) u79 79),Z1367,Z1367⟩,⟨Z2207,Z5453,Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z6222,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z869,Z4160,Z7540,Z869⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2401,(R Z5576 u114 114),Z2401,Z2401⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6458,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3501,Z6831,(R u68 Z163 68)⟩,⟨Z1101,Z4404,Z1101,Z1101⟩,⟨(R Z1814 u103 103),(R Z5178 u114 114),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2683,Z5814,Z2683,Z2683⟩⟩,⟨⟨(R u68 Z372 68),Z3729,Z7120,(R u68 Z372 68)⟩,⟨Z1235,(R Z4686 u114 114),Z1235,Z1235⟩,⟨Z2033,Z5337,Z2033,Z2033⟩,⟨(R u53 Z2821 53),Z6020,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4056 u15 15) u79 79),Z7427,(R u78 Z631 78)⟩,⟨Z1393,(R (R Z4948 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2239,Z5492,Z2239,Z2239⟩,⟨(R (R Z2998 u106 106) u114 114),Z6298,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨Z924,Z4206,Z7630,Z924⟩,⟨(R u78 Z1546 78),(R (R Z5040 u15 15) u79 79),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2450 u79 79),Z5680,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R u128 (R u96 Z3297 96) 128),Z6524,(R u128 (R u96 Z3297 96) 128),(R u128 (R u96 Z3297 96) 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3339,Z6582,(R u65 Z22 65)⟩,⟨(R u4 Z978 4),(R Z4272 u103 103),Z7688,(R u4 Z978 4)⟩,⟨(R u96 Z1637 96),Z5072,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u128 Z2497 128),Z5700,(R u128 Z2497 128),(R u128 Z2497 128)⟩⟩,⟨⟨(R u65 Z208 65),Z3577,Z6907,(R u65 Z208 65)⟩,⟨Z1136,Z4512,Z1136,Z1136⟩,⟨(R u68 Z1859 68),Z5221,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),(R Z5838 u114 114),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3800,Z7190,(R u65 Z431 65)⟩,⟨Z1302,Z4722,Z1302,Z1302⟩,⟨(R Z2080 u103 103),Z5396,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2901,Z6102,Z2901,Z2901⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z4097 u15 15) u79 79) u114 114),Z7462,(R (R u78 Z701 78) u110 110)⟩,⟨Z1444,(R (R Z4972 u15 15) u79 79),Z1444,Z1444⟩,⟨(R Z2292 u106 106),Z5531,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u121 Z3040 121),Z6354,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3386,Z6680,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),Z4311,Z7757,(R u68 Z1015 68)⟩,⟨(R u1 Z1672 1),Z5130,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2585,(R Z5730 u103 103),Z2585,Z2585⟩⟩,⟨⟨(R u78 Z274 78),Z3602,Z7010,(R u78 Z274 78)⟩,⟨Z1175,(R Z4628 u114 114),Z1175,Z1175⟩,⟨Z1928,Z5287,Z1928,Z1928⟩,⟨(R u117 Z2749 117),(R Z5861 u114 114),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z540 u79 79),Z3841,Z7242,(R Z540 u79 79)⟩,⟨Z1338,(R (R Z4914 u15 15) u79 79),Z1338,Z1338⟩,⟨(R u42 Z2140 42),Z5415,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u121 Z2932 121),Z6162,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4116 u15 15) u79 79),Z7513,(R u1 Z814 1)⟩,⟨Z1497,(R (R Z5001 u15 15) u79 79),Z1497,Z1497⟩,⟨(R Z2346 u110 110),Z5564,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3093,Z6410,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3469,Z6787,(R u4 Z149 4)⟩,⟨(R u117 Z1067 117),Z4358,Z7805,(R u117 Z1067 117)⟩,⟨Z1765,Z5165,Z1765,Z1765⟩,⟨Z2666,Z5797,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z341 4),Z3684,Z7085,(R u4 Z341 4)⟩,⟨(R Z1208 u32 32),Z4664,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z1976 u110 110),Z5308,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2787 117),Z5974,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z574 68),Z3880,Z7400,(R u68 Z574 68)⟩,⟨Z1375,(R (R Z4933 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2219,Z5474,Z2219,Z2219⟩,⟨(R u57 Z2948 57),Z6238,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z888,(R Z4166 u114 114),Z7558,Z888⟩,⟨(R u78 Z1534 78),(R (R Z5028 u15 15) u79 79),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2406,Z5585,Z2406,Z2406⟩,⟨(R Z3180 u64 64),Z6482,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3528,Z6845,(R u68 Z167 68)⟩,⟨Z1114,Z4416,Z1114,Z1114⟩,⟨Z1818,(R Z5182 u114 114),Z1818,Z1818⟩,⟨Z2698,Z5819,Z2698,Z2698⟩⟩,⟨⟨(R u68 Z379 68),Z3763,Z7128,(R u68 Z379 68)⟩,⟨(R u121 Z1265 121),(R Z4691 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2042,Z5354,Z2042,Z2042⟩,⟨(R u117 Z2836 117),Z6042,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4066 u15 15) u79 79),Z7432,(R u78 Z635 78)⟩,⟨Z1404,(R (R Z4952 u15 15) u79 79),Z1404,Z1404⟩,⟨(R u42 Z2243 42),(R Z5496 u114 114),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3002 57),Z6306,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z941,Z4222,Z7641,Z941⟩,⟨Z1568,(R (R (R Z5044 u15 15) u79 79) u114 114),Z1568,Z1568⟩,⟨Z2454,Z5684,Z2454,Z2454⟩,⟨(R u128 Z3301 128),Z6537,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,Z6606,(R u65 Z26 65)⟩,⟨(R u4 Z986 4),Z4286,Z7699,(R u4 Z986 4)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z5080,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R Z2502 u110 110),Z5704,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u65 Z218 65),Z3583,Z6936,(R u65 Z218 65)⟩,⟨Z1151,(R Z4534 u103 103),Z1151,Z1151⟩,⟨(R u68 Z1864 68),Z5251,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2736 53),Z5843,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3806,Z7195,(R Z461 u14 14)⟩,⟨Z1313,Z4727,Z1313,Z1313⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5401,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u128 Z2905 128),Z6118,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z758,(R (R Z4102 u15 15) u79 79),Z7471,Z758⟩,⟨Z1450,(R (R Z4976 u15 15) u79 79),Z1450,Z1450⟩,⟨(R u46 Z2299 46),(R Z5540 u103 103),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3073 u64 64),Z6366,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3413,Z6719,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),Z4324,Z7770,(R u53 Z1027 53)⟩,⟨(R u65 Z1698 65),Z5136,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,(R Z5737 u103 103),Z2635,Z2635⟩⟩,⟨⟨(R Z302 u15 15),Z3620,Z7028,(R Z302 u15 15)⟩,⟨Z1179,Z4639,Z1179,Z1179⟩,⟨(R u46 Z1942 46),Z5291,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2754 53),Z5866,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z545 u79 79),Z3860,Z7251,(R Z545 u79 79)⟩,⟨Z1342,(R (R Z4919 u15 15) u79 79),Z1342,Z1342⟩,⟨(R u46 (R u42 Z2149 42) 46),Z5424,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u121 Z2936 121),Z6190,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4122,Z7520,(R u65 Z840 65)⟩,⟨Z1505,(R (R (R (R Z5006 u15 15) u79 79) u103 103) u114 114),Z1505,Z1505⟩,⟨(R u46 Z2351 46),Z5568,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u128 Z3097 128),Z6425,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3475,Z6795,(R u4 Z154 4)⟩,⟨Z1077,Z4366,Z7820,Z1077⟩,⟨Z1782,Z5170,Z1782,Z1782⟩,⟨Z2671,(R Z5804 u114 114),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z351 4),Z3694,Z7090,(R u4 Z351 4)⟩,⟨(R u96 Z1216 96),Z4672,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1984,Z5312,Z1984,Z1984⟩,⟨(R u53 Z2807 53),Z5989,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3884,Z7409,(R u68 Z583 68)⟩,⟨Z1385,(R (R Z4937 u15 15) u79 79),Z1385,Z1385⟩,⟨Z2224,Z5481,Z2224,Z2224⟩,⟨(R u57 (R u42 Z2952 42) 57),Z6258,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z901,Z4178,Z7582,Z901⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5032 u15 15) u79 79),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2413,(R Z5660 u103 103),Z2413,Z2413⟩,⟨(R Z3232 u64 64),Z6494,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3539,Z6860,(R u68 Z171 68)⟩,⟨Z1121,Z4480,Z1121,Z1121⟩,⟨(R u4 Z1828 4),Z5189,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2710,(R Z5824 u114 114),Z2710,Z2710⟩⟩,⟨⟨(R u1 Z392 1),Z3780,Z7134,(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),Z4698,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2053,(R Z5364 u103 103),Z2053,Z2053⟩,⟨(R Z2857 u103 103),Z6058,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4077 u15 15) u79 79) u103 103),Z7438,(R u78 Z679 78)⟩,⟨(R Z1419 u32 32),(R (R Z4958 u15 15) u79 79),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u42 Z2256 42),Z5502,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u57 Z3012 57),Z6314,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z954,Z4236,Z7647,Z954⟩,⟨(R u96 Z1581 96),(R (R Z5048 u15 15) u79 79),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2463,Z5688,Z2463,Z2463⟩,⟨(R u128 (R u96 Z3306 96) 128),Z6545,(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35527 ok35527)
