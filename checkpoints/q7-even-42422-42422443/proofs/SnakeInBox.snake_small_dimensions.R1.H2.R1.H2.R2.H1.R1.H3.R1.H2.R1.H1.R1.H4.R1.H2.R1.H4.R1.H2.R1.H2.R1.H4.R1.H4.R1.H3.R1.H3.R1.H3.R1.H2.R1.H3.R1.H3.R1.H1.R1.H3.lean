import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s18515 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1144046255204073500) (lf 155659) (lf 155659)) (node (lf 130304812916909) (lf 7010438369321756573716) (lf 130304812916909) (lf 130304812916909)) (lf 12322920480632667160590) (lf 8523849825)) (node (node (lf 11476885643) (lf 9297996777246626889772) (lf 11476885643) (lf 11476885643)) (node (lf 101167217803412) (lf 855785095008075832) (lf 101167217803412) (lf 101167217803412)) (lf 16711884953) (lf 3359035)) (node (node (lf 5972893719) (lf 7600977394952135344186) (lf 5972893719) (lf 5972893719)) (lf 139100906021037) (lf 128108608413863) (lf 102263507337244)) (node (node (lf 125906229436579) (lf 1144046255204073568) (lf 125906229436579) (lf 125906229436579)) (lf 8486466154191170060422) (lf 17114718383) (lf 1135043454465704056))) (node (node (node (lf 7158066364012550996100) (lf 963865983540641822) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 792721505414152214) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 53331750412365) (lf 925793)) (node (node (lf 43433863667727) (lf 7896026214343152943150) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825655861) (lf 1044939577892864062) (lf 3825655861) (lf 3825655861)) (lf 68725718605901) (lf 3490135)) (node (node (lf 50031738740763) (lf 9298276008120105762874) (lf 50031738740763) (lf 50031738740763)) (lf 8523341871) (lf 9150666052578913616040) (lf 131950455947294)) (node (node (lf 8486322024707295297670) (lf 720658413146783756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15638012103) (lf 1085498367919390896) (lf 810743593928343580))) (node (node (node (lf 1630343) (lf 927853678659469342) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651726) (lf 792721505682587674) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1080978823360086160) (lf 3227925)) (node (node (lf 11879456911) (lf 8043600170231632674868) (lf 11879456911) (lf 11879456911)) (node (lf 94905178124558541550600218) (lf 7969840217733447778360) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 17114521807) (lf 3506535)) (node (node (lf 51129237020685) (lf 9372081008709192351820) (lf 51129237020685) (lf 51129237020685)) (lf 105015844192430) (lf 1941613) (lf 1116991672560844852)) (node (node (lf 15637815465) (lf 6493992581253686394892) (lf 15637815465) (lf 15637815465)) (lf 13893197963) (lf 2089175) (lf 1116991671687872540))) (node (node (node (lf 1384593) (lf 1080990361923141662) (lf 1384593) (lf 1384593)) (node (lf 1080961229026328720) (lf 747687708834709540) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1540278906820018198) (lf 3211559)) (node (node (lf 1220629) (lf 1144013269855109172) (lf 1220629) (lf 1220629)) (lf 8389107771) (lf 130307766132933) (lf 3506557)) (node (node (lf 1319056) (lf 9372081014206750490710) (lf 1319056) (lf 1319056)) (lf 13356277955) (lf 16980484269) (lf 1117012563281772634)) (node (node (lf 26941055082509) (lf 720660612304289806) (lf 26941055082509) (lf 26941055082509)) (lf 121509793849485) (lf 1040507) (lf 117654187327516)))) (node (node (node (node (lf 1138821) (lf 783720896249823262) (lf 1138821) (lf 1138821)) (node (lf 130303739076749) (lf 792721505279934484) (lf 130303739076749) (lf 130303739076749)) (lf 14027448519) (lf 1040505)) (node (node (lf 24740957921293) (lf 981879283209945132) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638441930791) (lf 990893083829436472) (lf 34638441930791) (lf 34638441930791)) (lf 12765696388745191374874) (lf 3506491)) (node (node (lf 10805780631) (lf 8855364999165921312826) (lf 10805780631) (lf 10805780631)) (lf 138551150198956) (lf 128108608659657) (lf 119855827861532)) (node (node (lf 8412526037914533249156) (lf 8855473108646722584676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 5436416071) (lf 7584161841) (lf 95660598870044))) (node (node (node (lf 565253) (lf 819754091852234782) (lf 565253) (lf 565253)) (node (lf 105015240155307) (lf 882793497961725974) (lf 105015240155307) (lf 105015240155307)) (lf 101553310987325458780586000) (lf 3547567)) (node (node (lf 927820697673220230) (lf 9371783754641110941742) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 136901614297269) (lf 972891879459455056) (lf 136901614297269) (lf 136901614297269)) (lf 53332555702301) (lf 3391835)) (node (node (lf 119857170497674) (lf 8855401037858544992332) (lf 119857170497674) (lf 119857170497674)) (lf 69823216705591) (lf 909355) (lf 1080958477629521964)) (node (node (lf 3288670245) (lf 8117261023746805940236) (lf 3288670245) (lf 3288670245)) (lf 15638077641) (lf 679987) (lf 927837185984806940))) (node (node (node (lf 598041) (lf 1144026463994478622) (lf 598041) (lf 598041)) (node (lf 3288719405) (lf 882793498230161434) (lf 3288719405) (lf 3288719405)) (lf 14832836757) (lf 3375389)) (node (node (lf 14026940557) (lf 9297996781644673400884) (lf 14026940557) (lf 14026940557)) (lf 105016045559963) (lf 17047437518) (lf 3539307)) (node (node (lf 10478164998020038606860) (lf 9298239990318203011150) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 139650796011694) (lf 7315693613) (lf 100064484393014)) (node (node (lf 3959791659) (lf 7010555458514021908492) (lf 3959791659) (lf 3959791659)) (lf 44535388921925) (lf 1761463) (lf 1116992771199516700))) (node (node (node (lf 1646761) (lf 1135043453861691422) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 792724804620124198) (lf 3959857203) (lf 3959857203)) (lf 14564384967) (lf 3359023)) (node (node (lf 12147925139) (lf 981884780768084022) (lf 12147925139) (lf 12147925139)) (lf 68723570860061) (lf 129757943210180) (lf 3441023)) (node (node (lf 2617548835) (lf 1135026961187078234) (lf 2617548835) (lf 2617548835)) (lf 55530236715075) (lf 7449927759) (lf 131950321729632)) (node (node (lf 90673421238057828838834188) (lf 828750301896310798) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 130306960662733) (lf 114852565098911132447113276) (lf 1144031961552699420)))) (node (node (node (node (lf 1204359) (lf 94564442800158) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 936836693356052500) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14027448463) (lf 8389599345)) (node (node (lf 81000834017446539126980612) (lf 1135001672419639340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11437260579666835947558) (lf 972880884343177276) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14832853195) (lf 3211591)) (node (node (lf 12416393365) (lf 9150566947541339553850) (lf 12416393365) (lf 12416393365)) (lf 4228341815) (lf 132506789388489) (lf 126452763508764)) (node (node (lf 56628540203047) (lf 9372063014101892137072) (lf 56628540203047) (lf 56628540203047)) (lf 5973286981) (lf 132507191877809) (lf 136347495153692))) (node (node (node (lf 1613957) (lf 100062001020958) (lf 1613957) (lf 1613957)) (node (lf 131404458762415) (lf 990879889018814486) (lf 131404458762415) (lf 131404458762415)) (lf 132505178595529) (lf 3260681)) (node (node (lf 1140973581) (lf 1116988373153349678) (lf 1140973581) (lf 1140973581)) (node (lf 1116994424628740264) (lf 1044956070567280732) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 14832853197) (lf 3539291)) (node (node (lf 981886983751221386) (lf 1080976068271931468) (lf 981886983751221386) (lf 981886983751221386)) (lf 34638307647519) (lf 109412288176133264657432618) (lf 837765197128482862)) (node (node (lf 11342766245) (lf 846764700271607820) (lf 11342766245) (lf 11342766245)) (lf 6107537483) (lf 8389566565) (lf 1035923578652311580))) (node (node (node (lf 1253511) (lf 1080983764853276702) (lf 1253511) (lf 1253511)) (node (lf 132503030849709) (lf 990879889287249946) (lf 132503030849709) (lf 132503030849709)) (lf 14765719700) (lf 3440927)) (node (node (lf 7674638256168252850316) (lf 9371864822732938641460) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 104466222637210) (lf 6510321745) (lf 3252619)) (node (node (lf 34636696870927) (lf 1080981565830070358) (lf 34636696870927) (lf 34636696870927)) (lf 4228325425) (lf 16175177957) (lf 102263507648570)) (node (node (lf 12550774955) (lf 8560081960708442816524) (lf 12550774955) (lf 12550774955)) (lf 51132458639373) (lf 8120901689) (lf 1116994970222805020))) (node (node (node (lf 1812045835) (lf 783720899605282860) (lf 1812045835) (lf 1812045835)) (node (lf 93091568025198314593337380) (lf 846773497706807344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1761431) (lf 3522863)) (node (node (lf 84023517546404981246148614) (lf 1116992771199860790) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4094009373) (lf 1892455) (lf 9059942428)) (node (node (lf 1351717) (lf 9372026973210245202010) (lf 1351717) (lf 1351717)) (lf 125907840311491) (lf 7449731119) (lf 138547391594592)) (node (node (lf 97318390292621) (lf 891800696679612430) (lf 97318390292621) (lf 97318390292621)) (lf 130305886822541) (lf 16980345020) (lf 126450683084828)))) (node (node (node (node (lf 1597579) (lf 810743593928343582) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 7010510426915794632724) (lf 1433647) (lf 1433647)) (lf 13893165199) (lf 1024113)) (node (node (lf 7527046280383705464964) (lf 9298276000423524368428) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819308727) (lf 891817190561988670) (lf 12819308727) (lf 12819308727)) (lf 1810525) (lf 3211601)) (node (node (lf 1269787) (lf 1144016568389992506) (lf 1269787) (lf 1269787)) (lf 4228309039) (lf 9150666052579048063144) (lf 138547525812252)) (node (node (lf 6715398561535624495238) (lf 720654015100207116) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7047159881) (lf 132506789224625) (lf 1080958476085461020))) (node (node (node (lf 581639) (lf 102261024309278) (lf 581639) (lf 581639)) (node (lf 131404458745999) (lf 6936804516513626652694) (lf 131404458745999) (lf 131404458745999)) (lf 1080978823360118984) (lf 3260685)) (node (node (lf 5435957261) (lf 9150666020136072118318) (lf 5435957261) (lf 5435957261)) (node (lf 1116994424494424216) (lf 7010609516003201613862) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 138553297944780) (lf 3514795)) (node (node (lf 33537051025421) (lf 9150621000632472748108) (lf 33537051025421) (lf 33537051025421)) (lf 105015911309487) (lf 1958091) (lf 1144009971790233646)) (node (node (lf 11879653541) (lf 936836692819181580) (lf 11879653541) (lf 11879653541)) (lf 14698520779) (lf 2040039) (lf 1144009971319816220))) (node (node (node (lf 1253509) (lf 136347495694366) (lf 1253509) (lf 1253509)) (node (lf 132503030833297) (lf 7010609509406131847194) (lf 132503030833297) (lf 132503030833297)) (lf 1761367) (lf 3227941)) (node (node (lf 10134659219) (lf 9150566944242804670516) (lf 10134659219) (lf 10134659219)) (lf 1548349) (lf 843875) (lf 3219847)) (node (node (lf 1288063580368977934) (lf 9150666042126304673878) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 499769) (lf 16980484325) (lf 1144026464464650316)) (node (node (lf 12550758563) (lf 720657313769357326) (lf 12550758563) (lf 12550758563)) (lf 121510062301387) (lf 16711884985) (lf 1080976068271767580))) (node (node (node (lf 13624254603) (lf 819749696624312364) (lf 13624254603) (lf 13624254603)) (node (lf 101716973625493) (lf 972874287273410608) (lf 101716973625493) (lf 101716973625493)) (lf 12691900407449987383320) (lf 3408183)) (node (node (lf 963870386017198214) (lf 9372026953419035902006) (lf 963870386017198214) (lf 963870386017198214)) (lf 68723570810909) (lf 13208364209366475784230) (lf 98964972404764)) (node (node (lf 88255274414891845003001860) (lf 1135033558256894048) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 56630687948871) (lf 16175194287) (lf 1144039658604183652)) (node (node (lf 103915728511141) (lf 1044923084010487822) (lf 103915728511141) (lf 103915728511141)) (lf 8707854109071898132620) (lf 2089199) (lf 139646433230876))))) (node (node (node (node (node (lf 286731) (lf 1135043453861691420) (lf 286731) (lf 286731)) (node (lf 130304007577741) (lf 720660612706942996) (lf 130304007577741) (lf 130304007577741)) (lf 114912858300615) (lf 1040509)) (node (node (lf 13624369291) (lf 918828888426643500) (lf 13624369291) (lf 13624369291)) (node (lf 103366241058964) (lf 891813892027105336) (lf 103366241058964) (lf 103366241058964)) (lf 1117012018962432152) (lf 3391803)) (node (node (lf 5972893717) (lf 918836585008037946) (lf 5972893717) (lf 5972893717)) (lf 139100905971885) (lf 1908841) (lf 102263641554972)) (node (node (lf 125906229502117) (lf 1135043453861691488) (lf 125906229502117) (lf 125906229502117)) (lf 8486466157489772093574) (lf 16040714415) (lf 1144050653720461432))) (node (node (node (lf 106501) (lf 981880382318559262) (lf 106501) (lf 106501)) (node (lf 91277957943850287122169870) (lf 828750302433181718) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 62127843434573) (lf 3162371)) (node (node (lf 81605370723237347941498886) (lf 819750796135940142) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 66524279136309) (lf 936856485370658884) (lf 66524279136309) (lf 66524279136309)) (lf 51133398229021) (lf 3227993)) (node (node (lf 120409073868947) (lf 9372062984415078187066) (lf 120409073868947) (lf 120409073868947)) (lf 8523341855) (lf 893003) (lf 136348368306206)) (node (node (lf 3288670247) (lf 7010438364923710062604) (lf 3288670247) (lf 3288670247)) (lf 14027399365) (lf 1085498367650955440) (lf 819750793317302300))) (node (node (node (lf 598023) (lf 112156629106718) (lf 598023) (lf 598023)) (node (lf 8781505959783715618958) (lf 828750302701617178) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 1080978823225868432) (lf 3277077)) (node (node (lf 14026940559) (lf 819754094670823476) (lf 14026940559) (lf 14026940559)) (lf 94905178115550791936065562) (lf 139652608213198) (lf 3359083)) (node (node (lf 51131384569877) (lf 1080977167783559246) (lf 51131384569877) (lf 51131384569877)) (lf 1144019321196298414) (lf 8389533805) (lf 1144013270325116980)) (node (node (lf 15637881001) (lf 6789140486433576091660) (lf 15637881001) (lf 15637881001)) (lf 14698504387) (lf 2089143) (lf 1135006070465789980))) (node (node (node (lf 1646737) (lf 1117019159478976542) (lf 1646737) (lf 1646737)) (node (lf 1080961229026295952) (lf 846766900637040676) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14564384967) (lf 3227943)) (node (node (lf 10182728842672787832836) (lf 9372062981116543303732) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 33539064504349) (lf 130307766132901) (lf 3539325)) (node (node (lf 10805772432) (lf 1035947767908532314) (lf 10805772432) (lf 10805772432)) (lf 13624729795) (lf 15906480301) (lf 1144034161046044762)) (node (node (lf 90671650296583557193433100) (lf 6125012664882062114830) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 121510062301381) (lf 1007707) (lf 1080981565829988380)))) (node (node (node (node (lf 1204357) (lf 810742494416699422) (lf 1204357) (lf 1204357)) (node (lf 130304812884109) (lf 828750302298963988) (lf 130304812884109) (lf 130304812884109)) (lf 131405666967751) (lf 8523751521)) (node (node (lf 42334217805837) (lf 8855419034664868462636) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638441930775) (lf 1044936279357980728) (lf 34638441930775) (lf 34638441930775)) (lf 12765696388745191309338) (lf 3522875)) (node (node (lf 12416393367) (lf 963872581281824826) (lf 12416393367) (lf 12416393367)) (lf 1135011022429913260) (lf 136905372803303) (lf 8926265372)) (node (node (lf 8412526040113556504708) (lf 9150666049822886068324) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5973286983) (lf 7583965233) (lf 100059182252060))) (node (node (node (lf 1155205) (lf 1080962874132037662) (lf 1155205) (lf 1155205)) (node (lf 97318524510351) (lf 891800697216483350) (lf 97318524510351) (lf 97318524510351)) (lf 101553901350691461298454544) (lf 3383707)) (node (node (lf 7600842263877932630150) (lf 981880382721572910) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 136901614280873) (lf 990906277968969808) (lf 136901614280873) (lf 136901614280873)) (lf 68725987057693) (lf 3440987)) (node (node (lf 119859250946194) (lf 981896875395989580) (lf 119859250946194) (lf 119859250946194)) (lf 34638576082975) (lf 811083) (lf 1116987274514333740)) (node (node (lf 3825541157) (lf 747685508469276684) (lf 3825541157) (lf 3825541157)) (lf 15638143177) (lf 13651140117477859147826) (lf 963865983540641820))) (node (node (node (lf 598057) (lf 1080977167783411742) (lf 598057) (lf 598057)) (node (lf 7583703087) (lf 891800697484918810) (lf 7583703087) (lf 7583703087)) (lf 14564237461) (lf 3490077)) (node (node (lf 11879587985) (lf 7600977391653600460852) (lf 11879587985) (lf 11879587985)) (lf 103916399583387) (lf 17047404750) (lf 3285391)) (node (node (lf 10478164998020038557708) (lf 9298276019115222040654) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 4228358201) (lf 8389501005) (lf 1116992772072472630)) (node (node (lf 3959808043) (lf 7231916387398939181068) (lf 3959808043) (lf 3959808043)) (lf 51132727140421) (lf 2039929) (lf 1144014369366392860))) (node (node (node (lf 7379454317793767374980) (lf 1144052852273938462) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959873587) (lf 828753601639153702) (lf 3959873587) (lf 3959873587)) (lf 119311441649815) (lf 3408175)) (node (node (lf 12147957909) (lf 9150566945342316298294) (lf 12147957909) (lf 12147957909)) (lf 4094074925) (lf 129757943210148) (lf 3473791)) (node (node (lf 11208532131) (lf 1144034160576036954) (lf 11208532131) (lf 11208532131)) (lf 55530505183301) (lf 7449927727) (lf 131950455947360)) (node (node (lf 90673421238059478307602444) (lf 846764700405825550) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 121510062301325) (lf 139104127525053) (lf 119853210615836)))) (node (node (node (node (lf 1597575) (lf 1080958476085461022) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488486540) (lf 972865490375082004) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 131405666967695) (lf 8389599329)) (node (node (lf 81000834017453136398098436) (lf 1144008871808598060) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11437260579666835947542) (lf 990895282852692028) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832853147) (lf 3375437)) (node (node (lf 14563877013) (lf 1080966172667281466) (lf 14563877013) (lf 14563877013)) (lf 4228341807) (lf 136905372803273) (lf 126452897726492)) (node (node (lf 88858040197222780681601030) (lf 9372081028500401651824) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7047028805) (lf 132507057856721) (lf 139646432690204))) (node (node (node (lf 122887) (lf 1116992771199516702) (lf 122887) (lf 122887)) (node (lf 131403519221903) (lf 1044923084547358742) (lf 131403519221903) (lf 131403519221903)) (lf 132505178595473) (lf 3178765)) (node (node (lf 3288473615) (lf 1135002771931267118) (lf 3288473615) (lf 3288473615)) (node (lf 1116994424628740248) (lf 6789149506826970382372) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 16980353243) (lf 3195229)) (node (node (lf 15944730714125) (lf 1117004865827766348) (lf 15944730714125) (lf 15944730714125)) (lf 69823216672815) (lf 1958125) (lf 95666437881902)) (node (node (lf 11879653543) (lf 855771899526365196) (lf 11879653543) (lf 11879653543)) (lf 6107553867) (lf 8389566517) (lf 1080959575597105180))) (node (node (node (lf 1384583) (lf 1117012562409111582) (lf 1384583) (lf 1384583)) (node (lf 132503030849705) (lf 1044923084815794202) (lf 132503030849705) (lf 132503030849705)) (lf 14497120404) (lf 3490079)) (node (node (lf 1204243) (lf 927840485727911988) (lf 1204243) (lf 1204243)) (lf 855787295844155546) (lf 6510288977) (lf 3424633)) (node (node (lf 34636696838159) (lf 1117010363385905238) (lf 34636696838159) (lf 34636696838159)) (lf 516153) (lf 16980517101) (lf 1116994971095728186)) (node (node (lf 11611234443) (lf 8117396131735627300876) (lf 11611234443) (lf 11611234443)) (lf 100344827939109294114947084) (lf 13872496542763149099064) (lf 1135009369000722460))) (node (node (node (lf 9597722763) (lf 9371729710346070769708) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 855780696961564720) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1777753) (lf 3309873)) (node (node (lf 819738705199775878) (lf 1135007169977778230) (lf 819738705199775878) (lf 819738705199775878)) (lf 8389107757) (lf 57731273252903) (lf 94567060045852)) (node (node (lf 55528894341157) (lf 9298276025712291807322) (lf 55528894341157) (lf 55528894341157)) (lf 125907840344261) (lf 16175194343) (lf 138547525812320)) (node (node (lf 103915460059301) (lf 936836692953399310) (lf 103915460059301) (lf 103915460059301)) (lf 130306960629901) (lf 139104060407996) (lf 131948912312348)))) (node (node (node (node (lf 1335443) (lf 819750793317302302) (lf 1335443) (lf 1335443)) (node (lf 34637904994343) (lf 720660612841160726) (lf 34637904994343) (lf 34637904994343)) (lf 16040714383) (lf 1024097)) (node (node (lf 918828891447050372) (lf 9372062976718496792620) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416639127) (lf 936853186835775550) (lf 12416639127) (lf 12416639127)) (lf 53332555817037) (lf 3244369)) (node (node (lf 32437673631771) (lf 9150666026733141884986) (lf 32437673631771) (lf 32437673631771)) (lf 4228309023) (lf 8855486620552901755048) (lf 139646903238684)) (node (node (lf 8486285992611741450374) (lf 6124958620587021942796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13490512069) (lf 1085498367919587536) (lf 1116987273641295900))) (node (node (node (lf 1171591) (lf 1080966172666970142) (lf 1171591) (lf 1171591)) (node (lf 7010555477762724118670) (lf 7010591492808599076886) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 941365585509941392) (lf 3293453)) (node (node (lf 5436219409) (lf 9372026949020989390894) (lf 5436219409) (lf 5436219409)) (node (lf 1531963) (lf 7010591507102250238000) (lf 1531963) (lf 1531963)) (lf 14698602703) (lf 3457381)) (node (node (lf 51129237069837) (lf 9150666036628746534988) (lf 51129237069837) (lf 51129237069837)) (lf 140200551866551) (lf 1958059) (lf 819754097153851444)) (node (node (lf 12416524453) (lf 972865489838211084) (lf 12416524453) (lf 12416524453)) (lf 13758980235) (lf 2040023) (lf 837768490630152220))) (node (node (node (lf 1384581) (lf 138546787385374) (lf 1384581) (lf 1384581)) (node (lf 797232803100295312) (lf 7231979445490303877146) (lf 797232803100295312) (lf 797232803100295312)) (lf 48934106488855) (lf 3260709)) (node (node (lf 10403094675) (lf 1080962874132398132) (lf 10403094675) (lf 10403094675)) (lf 4094124085) (lf 1876069) (lf 3375485)) (node (node (lf 10805772432) (lf 9298239994716249522262) (lf 10805772432) (lf 10805772432)) (lf 499761) (lf 15906676941) (lf 117656670437462)) (node (node (lf 12550758539) (lf 6124985643284297842702) (lf 12550758539) (lf 12550758539)) (lf 114912724082829) (lf 136904835801273) (lf 1117004865827602460))) (node (node (node (lf 10403045515) (lf 9297978762848117375020) (lf 10403045515) (lf 10403045515)) (node (lf 103915996881045) (lf 990888685782925360) (lf 103915996881045) (lf 103915996881045)) (lf 16711885015) (lf 3424567)) (node (node (lf 963870385950048390) (lf 9298276005921082507318) (lf 963870385950048390) (lf 963870385950048390)) (lf 68723570745373) (lf 131407277777095) (lf 98965106622492)) (node (node (lf 88255274414894044227608580) (lf 1144040757645852768) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 98530627489893313900199942) (lf 17114718439) (lf 1135039056553410672)) (node (node (lf 97318390243469) (lf 7674638246268285353998) (lf 97318390243469) (lf 97318390243469)) (lf 8707854107422429315212) (lf 2089151) (lf 1117019159478976540))))) (node (node (node (node (node (lf 286739) (lf 1144050653250650140) (lf 286739) (lf 286739)) (node (lf 103915460010125) (lf 7010456383720266088468) (lf 103915460010125) (lf 103915460010125)) (lf 14027448523) (lf 8523817073)) (node (node (lf 7453250302387237781643) (lf 963864884700430380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 846777897163456660) (lf 936849888300892216) (lf 846777897163456660) (lf 846777897163456660)) (lf 1794139) (lf 3440955)) (node (node (lf 5973155865) (lf 8855355991966666555450) (lf 5973155865) (lf 5973155865)) (lf 103916332548268) (lf 57731273498697) (lf 113258757996572)) (node (node (lf 6641602578041397330052) (lf 1144050653250650208) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1646665) (lf 1974385) (lf 1144052852743716988))) (node (node (node (lf 172037) (lf 95663954444318) (lf 172037) (lf 172037)) (node (lf 91277957943849737030778894) (lf 846764700942696470) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 62128917192783) (lf 3416479)) (node (node (lf 113811198713999) (lf 9150404811357684154414) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639543) (lf 990899680899203140) (lf 8120639543) (lf 8120639543)) (lf 68725718605853) (lf 3277145)) (node (node (lf 120409073868939) (lf 9372080998813587701818) (lf 120409073868939) (lf 120409073868939)) (lf 34638576148527) (lf 892971) (lf 783720902222528556)) (node (node (lf 3825541159) (lf 720660612170072076) (lf 3825541159) (lf 3825541159)) (lf 15638012101) (lf 1085497268139327664) (lf 837765192095219740))) (node (node (node (lf 598021) (lf 1080976068271767582) (lf 598021) (lf 598021)) (node (lf 8781505959233624260750) (lf 846764701211131930) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 6107619411) (lf 3293461)) (node (node (lf 10805715085) (lf 9371765743541136310324) (lf 10805715085) (lf 10805715085)) (lf 94905178124557991190806554) (lf 14631485646) (lf 3391851)) (node (node (lf 51131384569869) (lf 1117005965339394126) (lf 51131384569869) (lf 51131384569869)) (lf 139650796044470) (lf 8389501029) (lf 837769595174993974)) (node (node (lf 1400875) (lf 8117306059743079727116) (lf 1400875) (lf 1400875)) (lf 14698504331) (lf 1892567) (lf 1144013269854748700))) (node (node (node (lf 1384601) (lf 1117024657037197342) (lf 1384601) (lf 1384601)) (node (lf 1080961228892078224) (lf 855774099891798052) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1777879) (lf 3375405)) (node (node (lf 10182836931263069331460) (lf 837769592691966006) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 33539064438813) (lf 128108474179749) (lf 3383707)) (node (node (lf 10805772432) (lf 1080983764853325914) (lf 10805772432) (lf 10805772432)) (lf 111063963566275) (lf 7584211023) (lf 125353251864672)) (node (node (lf 90673421238059478307651620) (lf 7010456380421731205134) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 130306155323589) (lf 1007675) (lf 1117010363385823260)))) (node (node (node (node (lf 1335429) (lf 819749693805658142) (lf 1335429) (lf 1335429)) (node (lf 6936768500368374268044) (lf 846764700808478740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 114912858267791) (lf 1040497)) (node (node (lf 80999653353768227677749252) (lf 1080958476085887020) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 31339772698647) (lf 855787294031331388) (lf 31339772698647) (lf 31339772698647)) (lf 104576584816600607743361050) (lf 3547567)) (node (node (lf 14563877015) (lf 8855401027962940342330) (lf 14563877015) (lf 14563877015)) (lf 138551150149804) (lf 132506789404841) (lf 9060483100)) (node (node (lf 8412526040113757855876) (lf 9298276032309361573990) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 7047028807) (lf 132507192074449) (lf 6442696732))) (node (node (node (lf 1220741) (lf 1116991671687872542) (lf 1220741) (lf 1220741)) (node (lf 97318524477583) (lf 936836693490270230) (lf 97318524477583) (lf 97318524477583)) (lf 132505178595533) (lf 3178761)) (node (node (lf 927837190414786694) (lf 8855419035764380090414) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 136901614280857) (lf 1044949473497514064) (lf 136901614280857) (lf 136901614280857)) (lf 68725718491165) (lf 3473755)) (node (node (lf 119859250946186) (lf 8855419052257054507084) (lf 119859250946186) (lf 119859250946186)) (lf 69823216705583) (lf 811051) (lf 1144008872278605868)) (node (node (lf 7046766629) (lf 792721504743063564) (lf 7046766629) (lf 7046766629)) (lf 1663051) (lf 8389599349) (lf 981880382318559260))) (node (node (node (lf 79791760605869320014184452) (lf 1117010363385823262) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7583703085) (lf 936836693758705690) (lf 7583703085) (lf 7583703085)) (lf 14832672917) (lf 3522845)) (node (node (lf 14027071633) (lf 918833286473154612) (lf 14027071633) (lf 14027071633)) (lf 105015911211163) (lf 53332555800657) (lf 3482023)) (node (node (lf 17044242358287) (lf 981902372954128470) (lf 17044242358287) (lf 17044242358287)) (lf 4228358193) (lf 8389500973) (lf 1135007170581987382)) (node (node (lf 11745468587) (lf 7674638245168773726220) (lf 11745468587) (lf 11745468587)) (lf 44535388872717) (lf 8121032793) (lf 102261024309276))) (node (node (node (lf 1138699) (lf 6641611587432091074604) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 855775199403425830) (lf 1482805) (lf 1482805)) (lf 1761479) (lf 3457327)) (node (node (lf 810731505810817156) (lf 1026920777310273590) (lf 810731505810817156) (lf 810731505810817156)) (lf 4094074909) (lf 127558718357668) (lf 3506559)) (node (node (lf 11476967587) (lf 9150621008329054142554) (lf 11476967587) (lf 11476967587)) (lf 11953832472922519257092) (lf 8523735119) (lf 136348368306272)) (node (node (lf 97318390292645) (lf 855771899660582926) (lf 97318390292645) (lf 97318390292645)) (lf 130306155323533) (lf 16980476124) (lf 1117012562409111580)))) (node (node (node (node (lf 1204363) (lf 1116987273641295902) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 990879888884596756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 13893198023) (lf 1024121)) (node (node (lf 774698310208405636) (lf 9150666019036560490540) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437260579666835849238) (lf 1044938478381236284) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14698504347) (lf 3457357)) (node (node (lf 12416458905) (lf 1116994970223116346) (lf 12416458905) (lf 12416458905)) (lf 4228341791) (lf 136905372803241) (lf 131950455947292)) (node (node (lf 88859811084653856798556166) (lf 9372081032898448162936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5973352521) (lf 132507057856689) (lf 837764092583575580))) (node (node (node (lf 188423) (lf 1135007169977434142) (lf 188423) (lf 188423)) (node (lf 96218744414351) (lf 6936723451720333836310) (lf 96218744414351) (lf 96218744414351)) (lf 132505178579145) (lf 3195149)) (node (node (lf 5435957263) (lf 1144009971320225838) (lf 5435957263) (lf 5435957263)) (node (lf 9150418326558640242840) (lf 7305739405685070168100) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 139103053766861) (lf 3318163)) (node (node (lf 33537051025429) (lf 1135019264605683788) (lf 33537051025429) (lf 33537051025429)) (lf 69823216672799) (lf 1941707) (lf 1026916381478387758)) (node (node (lf 12416524455) (lf 882793497290637324) (lf 12416524455) (lf 12416524455)) (lf 13893214411) (lf 7852564533) (lf 1116988373152940060))) (node (node (node (lf 1646727) (lf 1144034160575987742) (lf 1646727) (lf 1646727)) (node (lf 132503030849681) (lf 7010510430214329516058) (lf 132503030849681) (lf 132503030849681)) (lf 14765555860) (lf 3522847)) (node (node (lf 1543675923) (lf 8855364995867386429492) (lf 1543675923) (lf 1543675923)) (lf 103366643761306) (lf 1585320401323098192) (lf 3449251)) (node (node (lf 1288063580369010710) (lf 1135024762163822678) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 516145) (lf 16175177933) (lf 1144016568860000314)) (node (node (lf 11745452195) (lf 8117414146134136815628) (lf 11745452195) (lf 11745452195)) (lf 100344827939107644646129676) (lf 16712016089) (lf 1144016568389681180))) (node (node (node (lf 10403029131) (lf 6862999537914772619308) (lf 10403029131) (lf 10403029131)) (node (lf 103916265447589) (lf 891809493980594224) (lf 103916265447589) (lf 103916265447589)) (lf 66526963769431) (lf 3424565)) (node (node (lf 963853893275631750) (lf 1144014369366736950) (lf 963853893275631750) (lf 963853893275631750)) (lf 8389107741) (lf 13208364209916567371846) (lf 95666437472284)) (node (node (lf 88253503491431971867082756) (lf 1117018059967332448) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 15369609413) (lf 17114734831) (lf 139646903238752)) (node (node (lf 95119232770189) (lf 972865489972428814) (lf 95119232770189) (lf 95119232770189)) (lf 8707854109071898132676) (lf 2089087) (lf 136347495694364)))) (node (node (node (node (lf 1597587) (lf 837765192095219742) (lf 1597587) (lf 1597587)) (node (lf 26941189316623) (lf 738678309885607958) (lf 26941189316623) (lf 26941189316623)) (lf 8781587041621250719886) (lf 991345)) (node (node (lf 918828891648401540) (lf 9372080991117006307372) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 855785096552431766) (lf 972881983854805054) (lf 855785096552431766) (lf 855785096552431766)) (lf 68725987057755) (lf 3424599)) (node (node (lf 50029859676187) (lf 9298239979323086733370) (lf 50029859676187) (lf 50029859676187)) (lf 8523341879) (lf 9150634525732254580904) (lf 139647037456412)) (node (node (lf 8486322021408760414342) (lf 7010402336126691033100) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14027399367) (lf 1085498367919587504) (lf 1135001672419213340))) (node (node (node (lf 1237127) (lf 1116994970222805022) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 7010609507207108591638) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8855378520966094717072) (lf 3162383)) (node (node (lf 9731956877) (lf 9298276001523035996206) (lf 9731956877) (lf 9731956877)) (node (lf 94905178124558541550665770) (lf 7010609521500759752752) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 17114554583) (lf 3408231)) (node (node (lf 51131384569883) (lf 9372026965513663807564) (lf 51131384569883) (lf 51131384569883)) (lf 140200551866543) (lf 1663147) (lf 98964972765236)) (node (node (lf 15637749925) (lf 990879888347725836) (lf 15637749925) (lf 15637749925)) (lf 13893198019) (lf 2039991) (lf 98962489376796))) (node (node (node (lf 1646725) (lf 139646433230878) (lf 1646725) (lf 1646725)) (node (lf 1080961229026328744) (lf 7674701303260138422298) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1540279456911474758) (lf 3309861)) (node (node (lf 10403111059) (lf 1116991671688233012) (lf 10403111059) (lf 10403111059)) (lf 4094124077) (lf 57731139018789) (lf 3416479)) (node (node (lf 10805772432) (lf 9372026971011221946454) (lf 10805772432) (lf 10805772432)) (lf 466993) (lf 15906676909) (lf 1144031962022789206)) (node (node (lf 6862972516324592599178) (lf 7010429358823966933006) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 121509793849541) (lf 136904768684216) (lf 1135019264605519900))) (node (node (node (lf 11476787339) (lf 837764095133827116) (lf 11476787339) (lf 11476787339)) (node (lf 103366442524836) (lf 1044931881311469616) (lf 103366442524836) (lf 103366442524836)) (lf 14564384921) (lf 3473719)) (node (node (lf 1677910037) (lf 9372062982216054931510) (lf 1677910037) (lf 1677910037)) (lf 103916399665325) (lf 15638257863) (lf 100064484048924)) (node (node (lf 99517413499043) (lf 1117024657037197408) (lf 99517413499043) (lf 99517413499043)) (lf 7896134315035445444742) (lf 16040911055) (lf 1144046255673950320)) (node (node (lf 130304007577765) (lf 7010609502809062080526) (lf 130304007577765) (lf 130304007577765)) (lf 1695823) (lf 17114718399) (lf 1117024657037197340))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144052852273938460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304812884133) (lf 747685509006147604) (lf 130304812884133) (lf 130304812884133)) (lf 114912858300559) (lf 8523817057)) (node (node (lf 1155085) (lf 8855401020266358947884) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 972878685319921720) (lf 1499191) (lf 1499191)) (lf 12765696388745191374922) (lf 3473723)) (node (node (lf 10268893333) (lf 927843784262795322) (lf 10268893333) (lf 10268893333)) (lf 138551150198964) (lf 132506789404901) (lf 117656804573212)) (node (node (lf 8412490009117514285188) (lf 1144052852273938528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4899528773) (lf 7584161873) (lf 1144052852877934716))) (node (node (node (lf 303109) (lf 1116988373152940062) (lf 303109) (lf 303109)) (node (lf 97318524510375) (lf 855771900197453846) (lf 97318524510375) (lf 97318524510375)) (lf 62128917192781) (lf 3514795)) (node (node (lf 783705509597364358) (lf 837765194645454894) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8120639541) (lf 990900780410830918) (lf 8120639541) (lf 8120639541)) (lf 68725987057741) (lf 3359067)) (node (node (lf 102264984453258) (lf 8855365009061525962828) (lf 102264984453258) (lf 102264984453258)) (lf 34638576148511) (lf 909387) (lf 94566926254124)) (node (node (lf 7046766631) (lf 7010456379322219577356) (lf 7046766631) (lf 7046766631)) (lf 14564335817) (lf 958547) (lf 918829986595848220))) (node (node (node (lf 598033) (lf 1117004865827602462) (lf 598033) (lf 598033)) (node (lf 1450033) (lf 855771900465889306) (lf 1450033) (lf 1450033)) (lf 14832836805) (lf 3162391)) (node (node (lf 11879456909) (lf 837768493180338228) (lf 11879456909) (lf 11879456909)) (lf 105016045559979) (lf 17047437526) (lf 3457387)) (node (node (lf 10478164980977407000588) (lf 1135020364117311566) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 139650796044462) (lf 7315693645) (lf 981884783251111990)) (node (node (lf 3154485291) (lf 7010510422517748121612) (lf 3154485291) (lf 3154485291)) (lf 1679437) (lf 1892535) (lf 100062001020956))) (node (node (node (lf 1646745) (lf 1144046255204073502) (lf 1646745) (lf 1646745)) (node (lf 3691421747) (lf 990882088713158692) (lf 3691421747) (lf 3691421747)) (lf 14564384919) (lf 3457325)) (node (node (lf 99516071190675) (lf 9371783759039157452854) (lf 99516071190675) (lf 99516071190675)) (lf 68723570860077) (lf 130307497435301) (lf 3408255)) (node (node (lf 1335331) (lf 1117012562409160794) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 8523735143) (lf 131948912312325)) (node (node (lf 90673421238059478307651596) (lf 792721504877281294) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 114912724033677) (lf 2072701) (lf 1135024762163740700)))) (node (node (node (node (lf 1138823) (lf 963864884028997662) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 855771900063236116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16040730831) (lf 1040481)) (node (node (lf 81000833945388945089052676) (lf 1116987273641721900) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34638307581975) (lf 936852087324147772) (lf 34638307581975) (lf 34638307581975)) (lf 12765696388194831515674) (lf 3195205)) (node (node (lf 10805780629) (lf 981886979791339578) (lf 10805780629) (lf 10805780629)) (lf 1564735) (lf 136905372803301) (lf 125353251864604)) (node (node (lf 1368103) (lf 9298276037806919712880) (lf 1368103) (lf 1368103)) (lf 5436416069) (lf 132507192074417) (lf 126450682544156))) (node (node (node (lf 1351813) (lf 837769590141796382) (lf 1351813) (lf 1351813)) (node (lf 105015240155279) (lf 972865490509299734) (lf 105015240155279) (lf 105015240155279)) (lf 114912858316945) (lf 3227913)) (node (node (lf 927837190347636870) (lf 1080959575597514798) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 833265998702641304) (lf 990910676015480920) (lf 833265998702641304) (lf 833265998702641304)) (lf 12839492374438441861196) (lf 3490139)) (node (node (lf 981886983751221386) (lf 9298140910026889052236) (lf 981886983751221386) (lf 981886983751221386)) (lf 69823216705567) (lf 614443) (lf 810743599364210734)) (node (node (lf 3825606697) (lf 828750301762093068) (lf 3825606697) (lf 3825606697)) (lf 5302231115) (lf 8121131061) (lf 95663954444316))) (node (node (node (lf 1187975) (lf 119853210615838) (lf 1187975) (lf 1187975)) (node (lf 91882494582086001678942224) (lf 972865490777735194) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14765719748) (lf 3408159)) (node (node (lf 14027202705) (lf 8855355988668131672116) (lf 14027202705) (lf 14027202705)) (lf 104466222637226) (lf 6510321753) (lf 3424627)) (node (node (lf 34636696870935) (lf 1026938369496318038) (lf 34636696870935) (lf 34636696870935)) (lf 516157) (lf 7315497005) (lf 1144014369836744758)) (node (node (lf 11611234467) (lf 8117360102938608271372) (lf 11611234467) (lf 11611234467)) (lf 51132727140365) (lf 8121032761) (lf 1080966172666970140))) (node (node (node (lf 1006739467) (lf 8043564137036567134252) (lf 1006739467) (lf 1006739467)) (node (lf 31339638464533) (lf 828759099197292592) (lf 31339638464533) (lf 31339638464533)) (lf 14430036119) (lf 3506479)) (node (node (lf 47832447049751) (lf 1080963973644025910) (lf 47832447049751) (lf 47832447049751)) (lf 8389107765) (lf 129757741613220) (lf 3539327)) (node (node (lf 11476983971) (lf 9150666044325327929434) (lf 11476983971) (lf 11476983971)) (lf 13758931139) (lf 8523735087) (lf 136348502524000)) (node (node (lf 103915728511147) (lf 882793497424855054) (lf 103915728511147) (lf 103915728511147)) (lf 121509793800333) (lf 16980476092) (lf 1144034160575987740)))) (node (node (node (node (lf 1335435) (lf 1144008871808172062) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 1044923084413141012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 13893197967) (lf 8389533793)) (node (node (lf 918813498284261508) (lf 9372026947921477763116) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11437260579116744491030) (lf 882809991307231294) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 120960977551514) (lf 3457359)) (node (node (lf 14564139161) (lf 1135009369001033786) (lf 14564139161) (lf 14564139161)) (lf 8523341883) (lf 9150666052579048063176) (lf 136348502523932)) (node (node (lf 88859811120682653817520134) (lf 87971265798170) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 7047094345) (lf 132507057660081) (lf 94564442800156))) (node (node (node (lf 319495) (lf 1144014369366392862) (lf 319495) (lf 319495)) (node (lf 105015105904783) (lf 7305658333195195957270) (lf 105015105904783) (lf 105015105904783)) (lf 132505178579089) (lf 3244301)) (node (node (lf 3288473613) (lf 8855464071760653877294) (lf 3288473613) (lf 3288473613)) (node (lf 1116994424628641944) (lf 6936804525309719674918) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 16980353229) (lf 3375457)) (node (node (lf 51129237069845) (lf 1144026463994642508) (lf 51129237069845) (lf 51129237069845)) (lf 69823216607263) (lf 1941675) (lf 1080959577141149742)) (node (node (lf 15637749927) (lf 891800696545394700) (lf 15637749927) (lf 15637749927)) (lf 13758980291) (lf 2089209) (lf 1135002771930857500))) (node (node (node (lf 1187973) (lf 131948912312350) (lf 1187973) (lf 1187973)) (node (lf 132503030833321) (lf 6936804518712649908250) (lf 132503030833321) (lf 132503030833321)) (lf 120960776175764) (lf 3178789)) (node (node (lf 1812127763) (lf 981883681256456244) (lf 1812127763) (lf 1812127763)) (lf 104466155389082) (lf 827491) (lf 3187075)) (node (node (lf 1288063580369010702) (lf 1144031961552781398) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 4094107697) (lf 16175177901) (lf 112159112298572)) (node (node (lf 12550791339) (lf 8117423153333391573004) (lf 12550791339) (lf 12550791339)) (lf 114912724082885) (lf 16712016057) (lf 112156629106716))) (node (node (node (lf 11476770955) (lf 8855247897879028072492) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 936845490254381104) (lf 103916265447573) (lf 103916265447573)) (lf 12691792317210438467608) (lf 3473717)) (node (node (lf 7896026202252887867526) (lf 9150666024534118629430) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 33538661785629) (lf 13208364209916567371814) (lf 95666571690012)) (node (node (lf 88255274378863047984037892) (lf 1117019159478976608) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8412634141899923931268) (lf 16175194319) (lf 139647037456480)) (node (node (lf 103915460059277) (lf 990879888481943566) (lf 103915460059277) (lf 103915460059277)) (lf 8707800064226900869260) (lf 1720444884832075838) (lf 138546787385372)))) (node (node (node (node (lf 1597603) (lf 918829986595848222) (lf 1597603) (lf 1597603)) (node (lf 34637904994319) (lf 747685509140365334) (lf 34637904994319) (lf 34637904994319)) (lf 1712209) (lf 991329)) (node (node (lf 1171471) (lf 8855247898978539700270) (lf 1171471) (lf 1171471)) (node (lf 1515577) (lf 990896382364319806) (lf 1515577) (lf 1515577)) (lf 53332555816989) (lf 3473751)) (node (node (lf 50031738724379) (lf 9372026955618059157562) (lf 50031738724379) (lf 50031738724379)) (lf 4228243487) (lf 9150666052579047833768) (lf 8926265374)) (node (node (lf 8486322024707362447494) (lf 720657313635139596) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 14564270279) (lf 8892402629997261095088) (lf 1144008871808172060))) (node (node (node (lf 1368199) (lf 1144016568389681182) (lf 1368199) (lf 1368199)) (node (lf 8781442908838841073806) (lf 747685509408800794) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 1080978823360118928) (lf 3178773)) (node (node (lf 10805715087) (lf 9372062977818008420398) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124558541550665754) (lf 7010609525898806263864) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 17114554575) (lf 3457383)) (node (node (lf 33537050976269) (lf 9298276018015710412876) (lf 33537050976269) (lf 33537050976269)) (lf 140200551833775) (lf 130857723052202) (lf 1026919680013271092)) (node (node (lf 12416589993) (lf 1044923083876270092) (lf 12416589993) (lf 12416589993)) (lf 14698537163) (lf 2089191) (lf 1080962874132037660))) (node (node (node (lf 1253521) (lf 1080989262411497502) (lf 1253521) (lf 1253521)) (node (lf 8855234388183685070992) (lf 8117540254620284813338) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1540279456911474710) (lf 3162407)) (node (node (lf 84672462880915) (lf 1135006070466150452) (lf 84672462880915) (lf 84672462880915)) (lf 4094124061) (lf 107598678076773038304280612) (lf 3441021)) (node (node (lf 1319064) (lf 9298276023513268551766) (lf 1319064) (lf 1319064)) (lf 4765294659) (lf 16980484301) (lf 119855693693018)) (node (node (lf 1417261) (lf 720658413281001486) (lf 1417261) (lf 1417261)) (lf 112713566560397) (lf 1024123) (lf 1035941170838618140))) (node (node (node (lf 13624270987) (lf 8855274919476792344620) (lf 13624270987) (lf 13624270987)) (node (lf 103366442524820) (lf 846777895753318456) (lf 103366442524820) (lf 103366442524820)) (lf 16711885001) (lf 3506487)) (node (node (lf 3825410071) (lf 9372080996614564446262) (lf 3825410071) (lf 3825410071)) (lf 139100906021045) (lf 15638257831) (lf 100064618266652)) (node (node (lf 125905692565667) (lf 1135039055815114848) (lf 125905692565667) (lf 125905692565667)) (lf 8486430125394151096454) (lf 17114718415) (lf 1144046255808168048)) (node (node (lf 103915728511117) (lf 720658413683654676) (lf 103915728511117) (lf 103915728511117)) (lf 44535523106831) (lf 8523849849) (lf 1135039055815114780))))))
set_option maxRecDepth 524288 in
private def p18515 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf64581436d8bca28fa160c5e3164d06a601381a8832f0e9c58141798bca0b020bbc02702ed05d6013817881e3009c0ba402980520db2048c02301210236011808c811f008c04740938046024a051c03501e100ce01980a2832b00dc0ca4193806e065a072c0370325009601280e482f7009c0bd40e3804a038a1bdc03906f513de26c84f68cb71b2c32d46398d9618e2331c6d10cc5190636886408cab1a3432a464d8d1a1932350c6b90d41194e35c86528c971ae432546b58d9a1b1a359c6d50da519d636a86748ce71ad4339465d8d6a1972347c6d90d65197e36c868e800f1b5c003462d8dae197a298c6c90a610136316804c8d530cb42b785e1023e072c56b468b8d161a3437785f68a530cbc09082bf0b521784160852f0a5217dc37386dd0d52123a15ec5e505790b162f282c4857f179415f45e98bbe17a22fbc5e10bed122e2f1848a891f178c24744878bc6121a244c5e3091112362f1848c89bf135c26f4b6f80762dba599c03b16652d9e2aa8b66968b07345a24b09807a2c2204ac0c701292c2e0208b0a963300f458c4af3805a2bca57dc02d15f5066601f8198833700fc0cd419d807e06720d0c03f03410e06020838086ff01041bf437d80820df21c1c0410705067e01f819e830f00bc0c3409b8056026a04bc02b012d03b601680ec815700ec05540af807602ba07ac03d01e903de01e80f681f700f407d40f9807a03e2056c03b0159029e01d80a6815300ec05440998056026204ec02b013903ce01e80f2830b00bc0c2418d805e06320c4c02f0311062e017818a86ef00c41bb4b5780762dc2311c55716ad001e311800696ef029c03e807f0a7d2dd6249812a96e726844ff813314352ad654784d315212ace53f835d14e116d615085b502e62ad42798ab296e3030c2038b6f80fe02a25b6c1d7067209020f2c54902e60792514c9b3141e050454f49ef93de28a40a68a4896d72944518814d13ed2da6007801102512d9e2bb842d0b412d962bb84330b412d3626c856b032213da5a3cb4d0b6e2d1a333c6cd0ccd2d8e016802f05052b7e5208a09026626b2564c1cb15bd28fe0e58ac8940f28fc4d58133140d2d861508b5f944627a40a68a4296bb07bc29f4b558ae6167234bc6cd0d2d1cc619083170e612cee4d88133148916d60b985b48d7709a4138467796762d522dac54909ae16d417582670542137c13886bb0d9a19da5adc1c905ba2b7a5acc5e10ace17da5abc02b005e09440e6821096ab099c150829096a714ec2d046e58cda1a1a154c02d005e0aa2334c6e50cd10aa6154828096a308ac11782d6969f015c02d825a969b2d242db878496971b3435d462f8da218bc02646cf8c062172323c6d70c8d19ee36a867a8b571b5436785aa8d471b44351463d8dae18f231ac6d90c692d263078770968f180c30d87748d4b180c30d87768c6311e402686310d49196635186d10d3504b63688658825704b400a812a968b09442bc824096870b045a0848e835306a40ba4ad18bc609ac0908ad109122d06345868d0d611a7636a869c967f033c03542c38bca047c25182c2967b1a343454b3b8cfa1afe36686be967309241114b0f8bca09ac19382bc8db7189436d4adf8bca0c445874ac78bca0c540908ac7057e14bc56f4b378bca04842454b35819e110c0348264958f0c545634b1189b22c42599c0c101510a5e077829689eb0de427a4b318aa617ba597c519165b06fc15c4b2b874a01aa594c3b90962125a591cb2305a92c9e2228486964b18c40264b238a7a125a590c44508bd1b1e3638530963f0efc362415981de02840ac4b1d83ae14fa353c6e50d4d2c6e2bb8a609633037407d42618382096a12ec26100c2097258bc55706191b162bb853e87830f041de802089f3136427c46c3876a19c2315c62b0d8614c2357c53104421b1436e866a8c4f189c3574b158dba1aa21e1c08302460f0c010443f887e1aa2589c01d02511a5636686948ce3158c53046298c5219c2588c37909f12b5e56b85f6961f09ac15e4693896617b21e9c48707a61a9c3728692961b045c15c466d8d9a19b2375c66d0d9a1baa318c6cb0c612c2e1b0837e8197032c0b24095805607fc04a4b0981e6172407a4b0789a6162c2154b05805a0444035436380820d8c1da837c9607101421d4b0195320e345504aff82de0772530c1d10a7d069e0d381ad14c12bf601f81b500d52bee06d80ec95f30d042c0834495ef049c09482cd15eb125429f4af381b604440764af18d02025c0e6856315df0ee429f4aed873a10242204aeb80820e840354aad8b12162c5564ae9840a1a02573c2c9024d2b96062815a8d0300ac04a45a78362169a0b1c11502c5169e01f816b0339148e2ef86810d1218ac31386db0d5e122424585a70a4617a2571c32b15c302840ab4add8bca0ec408f8add0c561a0435382c385862b7e2d4848c95bb19240a44adb8ab217ba56cc5e1065e2b4c56585f68c4b1b94340443f8c4a1b9a21cc43900c610fa0f4c54f03d12b5e56582c095ab0ee424b4ad38bc20cbc08d82e503920b02568c12105892b3e0778154959b0dd42774acb8dce1a0e36e868283d3022c0f44ac984d20af2159c3a50a3d0ac6159806505612b1e2f1812105812b1604589b095870bc40b0c08b0291057e0af805f02c1146602f806504c9145e28b80690a31) (ReplayFast.packedGroup 6 0xe4c5958aa092e30e1423e8b8715362e2c23e8b8715360e145bf8b01022e2a040328375090225c42904b8b80be10ea5c3c38507120e3c54c8b7f152d2cae4b88440964b2a044b8c59912e100ce03780328a17120c2ed835d1501130e1c78a9b07222a741c38a99070a118c20483830a1610e425885bf0985142e1c38a99070a0e3c54d840907222a7423183830a16017c2df843b0962130a285c38507260e441c38aa1153a2a6423183830a16120a524ca8112e30d74539495b80e602f4054493d878215f2250c4a1094a1f5a494c0311655249e43e82f3122d247e0598a76923b044413b82b8921b02d44f3490982220a0a36ac39b0da9241616d82eb05da1e522b6c2d505a216f45c34147828e12cc2b648018c1e2002169c1d105a5221e05089988adb15b444386030dcd221e2b68bae90ff031404e457d8afa14fa3ecc07502511f3e03d81288a4f02f404e4147828e15b429347bf866e1a2e2b785f68adb15b4259868a8f3305344f642738cea09ca35bc5ef0a6e0b52345c14712ca16dc30f896e8c9302844f645ad86361f622b6c56d12fe18542db897c8adb186c30f8bbe835b06b459245418c1e187c4c8452792ca183c4b844d58ada17da239c33d0c910f5619d82d086cf18e4321434f84d20b6c15f4147828e150424c8bb3096e0d3c2d683d506ce122c23985a90a4e1a2c5de434f828e12141a784c708e624742e4834488e70c8c18a891e869f1f3c2a0814717661214095815f0d622cf41a782d90d4e1adc32a864d096e12640aa87bf029211cc5d4890888e7244c4828799098224342398a4f09a6116c5268409149511ce24c8473088e13541e68a488f33244c21c87ff14990d3e2f78a450ac20d3c3cc82df05e221fa3e7c31b12111efe16c87cf0f320afc18182690f7d1e663e78b8b0f31098e02f82628fc70ce4324c1d705ad117e353864882c3221c400414788be150424c814705b20c0425b816106ce1f8c08e88878c1e1fca3f1c48b0c1e0ec449841618d62193424284c702c226042dd860912f905863078801127a058444b414788be12142638541093212dc2f785610b76051c493860906cd051e0a386090c1e25f23ecc0ef12b51a7619e852888bf170c2a0845f0b5a04743f984b70fb20b042e087e28b5b126425b85ac88bf221c08e86d30fe61aac34e8ba309821f8c22280ef08be11d42db87fc910f1ac432a864d0da60c6c2a0815501de2e8c26087e3093212dc4948ac3110e2eb62b083010bdd2e8e24289518b8213124a4c0dd01e915064a885410dcf1b9c4c9454192a215045dc849909122e8c4a4495192a2235630188d492a3150424c861b0fe604744a845418dce15024adc2a104ce0a4a48ec48502be2ecc0958a468dcf180c307897e8a832ebc2a08bad0dce24262e186d28fff242421089048dcf0c6c3588b3d0dce247413582bf05be1ffa2a0c6ab0d3a12142e085c30da615044bf895b088a03bc22f8475177f16dc4c74baf91aa264a5d6c121175a2472373c31b09321b9c5d6c61b12251b9e1708bbe8d2b15842f743d58912121c08e83b10fb10d9e49e86e71001051e49e88970a9e121426386b10c9a1ab434a8897127a20041d8811d01160f540a3836701c211942294ba1875614825cdcb9b0bdd252624c85ad091612dc1d98948931707341094943839a14fa493c7fd0dce24ea2a0c54111ab186c4c048cf919e108446a45ad975e122c26089268a831b4c24c84b90636150408e861b0fe515064a8862712861b842c0833d03ae16dc29485c105b213141da853f0a82156c2f485ad0b62262a4a8c489091611141d9861b1759250e35886550c3622bc5d08155128603bc4a84ba787622cda21fc43f091518a61e0853e8a6318a429842e985d2047c5d34bbf84d62e9a5dec48b0a5e0ec416289049777152c49842f98b660be25dcc11d0ffd2ede08380f2976b064411046018c02184c4c84bb1864e247a2ffcbb10c2617fc4c04bb3824204743e74bb1932218044be4baf891612241d884451251249e1d983b1124d2e861988ba0975b250c4a8c4c112a12c3e0e482e7161d088e050857104452eae58c82d0964303bc5904ba984d60afa5d3c523057d2e9608680f897471114260895a97430ecc050848b02ae19543584b9f876a13125cec06100ca05725cdc537059d2e66166853e972f0dbc2274b9580be110a5c9c11b057d2e46164812a840f081c29f4b8f821203ca5c6c1830aba13ba5c5c2dd039205e25c4c5830a7d2e1e0eb8348970b01f40574b8383a20b3a5c0c0770d01192e325814882c3126c08e816096ff0d841be4b7d86ee113a17cc2f90bd12dee2ac85ec96f31b2c20e43738ab60dcc2744b778ab213a25b8c07b014d2d0e0e1851e967306fc1574b338482090c0ea819c8c8f0444076452983ae0b3a197c32f0d1614a2026c64700992c9e2af85ec960f01ec5994b0380f602a2160c49b07620b02578c55b06ea13a256ec55f096a17b256bc0c301592b462af85ee947f118c24148f98abe12dc2f648ef8766121a373c11d0762122a36ec1cb05891b660e0851e8daf030405646d586c20e02369c6d30b6e23dc30f88ee8da71b4c47c409f813e2ce2369c60f11dd1b462518adc82b30c6c0ac46cd8bca2d0a1e9c5e307a51b2e01d8b7685870ec416146c9864e2b42363c02b15e11ae61ca8b068d1b)) (q (ReplayFast.packedGroup 6 0x289a002c00114e6001454b8393070e0e3c5508a99153616645764005800229cc2838031000a2a6c1c4839715322a840e08aea800b00c40008a7301ca2a742838385000e00140e0859900d600f401d8a2713da112c50780d51656110a002cb01008a0f1c0008a73070a00c4283804100d606e453281b314da05a40df8a81000a26cc550800701ca2a7402480470096112c507804304de05d401285050c7e190c3168639032a023c10c806d00de27b420680aa808b000453983850062141c020806b037229940d98a6d02d206fc5408361000e039454e83770896136c50780430089001e0728447153900060038a9907122a6c00089b3070e2a5c1f380c9000a039454e8385032e110c2c685930a7e01dc04c81f706b62a32022c26f02e9010e5078a9f177204dc523403389c20dda003c0e5153a00044d980050a0e0e14231850a800b0e145508b01072e0e4c54d8a9701920f9c1b083770876102c2018b87013900060008b0115420e4c54b80e5153a141c1c280030daa16e4241400381ca118c54e4001800229940de80e5153a141c1c2800315320e1c54b84e50baa14742e284828007000453281bd005e091c0728a9d0a0e0e1457585d509fa11a428f851d070615445b2400181ca2a74023838503c200040018a0f011a2a5c1c3838f15322a6c0028449153e0f44048806f13da103427e8469070500160468a97000207840198003141e00140db8a6d02d2012c31b8633025a06a40bb826d06d2141c022804301da2bec069800700e2291a046c003141e03942258a9c800b00b40728a9d0a0e2bac54c838708962a5a001c08701ca2a740708003145200142238a96800b000c04380e1049d000e000803303c2141c046800301262a641c38a97125200f401d8a2713da03540378390800701240238003000a0d9a049c0330002141c02081e1011a24a454b838500d6002c0728a9d0092024c32180e301aa289c23580f48127011c02586390cb6024c1b58176811b012402581b7038629b4540816904de009432280f0800300cc0f0808701ca2a74024804700960e145508b0107262a5c1b0844b088e283c51481670c6e0234049800100060f1c07183770c86136c32d817682cf021c0728a9d07262a5c223844b1452283c01885070092012c1c286410cc6038c01280d30002001406a826f0732289c540850508d62bf407b8a6d050e064a019c1e100662a84580839707262a6c54b80c313da01bc1b080e5153a0e1422583910732283c06a84db144e0ddc235842f16fd00ce0f083d7152e0e3c54d80c313da00cc507846f087a2a5c1c78a9b070e2a64030817101ca2a74025838502ee05ec0b4826f14da2a0428085db02ce147c261c59309dd11be1eb8a97071e2a6c06189ed070e2a640f080e5153a0e1426d836b02ce13c42808a6d02d2198221ec06f010e011c0968637011a093e2618a2880670f5c54b838f1536030c4f6806f00c207840238033025a18dc21e808c806701841eb8a97071e2a6c06189ed006600141c38a9903c2039454e804b070a05dc26d836b02ce13c4280866114d9059e030851b0a3a10cc23d8382806701bc1c38a9903c2039454e804700960e14237808d0c6e18ec319812d0ce618f427d817702ce05a4536850103360864019824f07fa16141c1847b0a3d13ee1c38a99008e0114021804b070a136c1b4800702ce05a453685010336146c10c8585049d11be037843d870e2a640728a9d0a0e011c025838508922a7c1e8813b0122291c31b8afb025a09b40bd84db0baa13f428e43d783c20f5c000806f13da030c54d808701ca2a7402480470896111c5078a29153e038c1e786430c72024a1ebc06103c2021c0728a9d0a0e0124023844b088e0e445078a2901aa023451386370c820094136826f1502176c14d82b48733021c0728a9d008e012c2258447072228a4002808d02ee197431d4391810e039454e8049008e112c2238a0f14520d9e046836701c503961ca838b15362a6407280c313da0e44204843c87230e5454d80e507222a5c1c58a9906c20e14217837d0b8a0dfa072c46f144e0e4454b838b15320d84020839515360e645508507070a24a40db81bd038607045368a65150229cc0b4828d0cae0f1c1f383d707ca26cc0f080e513da10341bf84fb164a14fa072c04700960874037863501c9195e1b08baf06ed10f61cc8aa107222a5c1c58a9906c20e141bb84e514ca136c1ca8a9b00960dfc21e84f10a0203240678a6d136629cc0b4821d0cad11be1c2839515360e2c54c8391152e0d84237465783c2065432b81768cc3011c025821d00de065431ac0910c6a1982237c40908de0df2283c38512e22a741c88a9707162a641b083951536017c1cc8aa11616141c1f1805100ca1024220859914922c142284b0b92e22a741c88a9707162a641ca8a9b070a102458545078886141c1bb4bb994520f9c5d9c075012d2ebe204843c97470204094443d86fe141c21e4b2580fa02a20bac049009605d432280248caf18b432b46458cba19124b8c47d12e22a6c1c78a9707122a6436a839709fa2a824b8c971164a10245804b878aba14fc0fa84ea9657283c0248047078e0f9c4d98a2900de038c1b3808e964b12044b8811700be01941c28b25088614841ba8a97070e102454c497188fa045c540805f070a2e1c54d8971152e) (ReplayFast.packedGroup 6 0x2efe165853e977b09244514179862a05e24b8c555085a25c21fbc42d076a0fda438c24d049621c25dcc11b14892ebe17f869c891b1794188826b091a14b25c3c13f13492dfe1808b82928715844a14b798ab213ba5a0c031005e13ba205c2a708152cae1e2809a82d705ac1084b258af20d2258dc1c70492079a589c40701352c2e0e8830c96132bf454f4b01826626f257ec2c91525227e29e821090ef227c124887695df04644624aed8676230a201c05f08052bae5a0834e8b570c4c0e581788a5b0c445d4452b8b060efc29f40d585b60352246c52d0d0a123429585aa959b14643dc452d8bca1aac35885ab167a14b4162479d85be0b743ce498b803200740934971876a0fe24adc55515dd079e045854f03cd24a6032805f04b5247e18f890d948e283c09989b28d6b153c35a4909837e096a471c13f02822a4a46ac135148523160e882fd05a9230e17e8b8287e3018402f82b687bf0f7c1f8853e91770ec42464897880e025a274c4e900ea0852439c0c701392006299853907e91ee60df82b68c6f18dc16a47ab8f5629ea3dbc01916251ed6520813913591eae504813714811e963d587a5112d1e9e3d388e3054223f23d9c0c90c691ec629d853d16f11eb628c80ca8f57093412488ba8f532a1c1a88a788f4f0a9c15288c48f4b092c439404380e62c0c06180428f43156c16b47678a3e13aa0cac19500d20e940c284ea856713ac15984ee8df70adc140419589de06540c244f98d7e13e2325c64b0d111be603a809a8def155c2d046f585220884336c66d0cf914c606c80f489bf15c412481c70a61083e2bc82510aae1674107850302e2137a2a2c3b90aaa2e6226fc5450b62137a2a3c46b04f914c61d9853104450bae2ad807083cb0bac12481c703c907a62a384d702e6071c17b862b0cca07a236cc1cd0aae14fa366c557077e2c6a0abc56f0142055c2fb455b802e006c09442e384d20b8c5c944a18382156a1e9c3b107a5023e06c808e85d3129417440a38202028a1c4c5570711127624e84a08c2f186446a46018c2e180235cc0bb0d71035e0de80d68d77104456b4645875219121ebc3a507ad03962b480e486db02d448f41b181762432055c0ab0f4901ce039836c813306c404c469186760b3a06ac5af01a91446128898a86e714441b94679888a1b322d1c0c90139130e1d48b43098613f21cec39d08120e0a06bc3a50b45028e22d80d7014519de0618411160519ce2c1841c8cc7031c31a466181822dc22adc5990096156c290465f81920fac5d9465d846e14fa32dc5330a76083a32bc083010214fa322c5990db11416064850489cf139c1bb401f803e061a320c411018610ea31fc577076a18f62aa853e8c77048c010463983d6090e06086ca8093018c024423b848614ec11d46378a6e17ca302c60512fd055e0ab86530dd90afe17182be8c6b01d4340455b8ab62b32319c1f50a7d18b6001809688df032423745a58822140606180a8842f045c280420d841a14dc10b45a389ca14722bec117056d15061d584828a4b06141b18188818b0314340451b8b8616042df82630479142e2e184c68a0f143c2a8859c817b01cc05e80968a0b0f9c04b450183860ae227ec1c30a3913ee13b8af2880f01dc03c853e87af13941bb424f8362093a1c3c55707ad0dee086894886db02f4340435f880e104c29f4029870e0d7c1bd80290cbe1a42119c2db06260db2115c303000907ae11582330a7d078e0f1852503d513d620b8b6e89e311ec22944e9841e0854063809689c323d4188891889b712dc1bb4165821e0592237c3eb012d11ae1588909056d11a63b3862e88c7018402f82b8887b019c03482b8881b041c06c80ec88170a944614403802a025a1f6c1bd04210f6e222848887af09642d043a18c4220021ccc319169a064433b43978df21bec03543938dea1bdc035439187460dda1c7c6210a810e2612b81c30b390e162b085ec86fb18343f9436b8d622cf415f4369823621621b3c60d13090d8e2ae84e884c706d40ce424f82d6061210cc0c70d0106a60ec82ce832b13bc0de84e88327044c57d417b818e033c1fb41678b2e164429f40ab8156059c3dc417788a60fbc22840ab815617043d540d381a61eba0bac55302d30bfc2f740ab81561e220b3c60f0f5d04262d285330b45039626c84f4815711643d781090f5a131c22280e50f66170c3d180ef0c360c6c3db85530bda17bc17f87a10542099c1498679162a02aa084c7af0212183c3dc412d82a627aa084c4bf0f5211642e187a3025a03ec07c801d00ce04241be831b0bf616fc54c83790f6104b62e187a301de170c3d1831b02be17ec51340f1821603e2072c6210f5d038e0dc825a81ab0a9c35d40cd8f5e0334069c61f0f69033630785b70f7102ae24c8487096e0ec43d3409982d60662049c0cd02c902461c0837d06c615f2003c073017a1a0404b895b014e0ed42c18006811f041c584408d87e60f8429f407183b20b52037c5930b1a14fa019c3a50aaa00ca036c0650905012e06784428093017c241404780ca098a022c3a10705010e299853907f1001e2b18942800b15842f9400387b60fb429f4001808e012428380e5153a00045398005019e03040638a9b13da26cc1c4838f00de2a6454b844b088e283c5148a9f00060f3c04786370c82038c06980d501ea))) (q (q (ReplayFast.packedGroup 6 0x22c2348c7f502be0be40ab888f12661be404589b28bef03944b3885905f212f44a985c311e22c6407785b182be289a2b4c0e512ce1fd40ab888f11ba0bdc4be82f902be09345468a73061a198c28c89b315f6022c51484b51265083e44788b1049223c442c8a711252198407989eb144a028410740e58ad226140ab888f0fea0bc407282cd05920cf442c815f02d322c41248a7104ba198c33089b113d6022c05089330c7e2512072c569130a0be407289830b8623c42fb855302d2057c46e82b10b6117de2b489850b8623c4072898302ae223c3fa82f105f225f412685f7157a0bfc46e82b105422aea2fbc569130a170c47880e513060be40ab825d0a322b345d780cb11ba16c61508a8081cb1fd42b48985090a04642f384a50bee24cc2528157111e153417885c10b7e170c4a9897711e21a4435686270d7e1b842f485b10c3225d44be8af10a0603945a68945181622c2348c5c112a6111425284888bef0f1c17c8157111e1fd437c84b917e113660e3824909b115a63fa85f5023225ec2fb83b10ad117de2fa897b02ae223c22f856991f224ca17cc2f9130a0c8c42c445f8946122c22f8ac28a970bfc4bd42f98b860be2274c56916210be6478831b10b106de0db829c85270c8c2748984830712b42a582f882af060c18087f502ae0a4c4b3885902be04744bd88dd09d2170c47882b105422a041648a428527060c180815710b223740af897b097e251427485c3097a23c4158895304ce0a8454080ef067a0a4c458867f02b3194c0ac44e986362fb20c1c1830d2a25ea21fc60d12f9060e0e8869111e2055c46e82b105421fd4176815f14fd05f60af8a0c82af055c5eb8b991305055e46282fd11860c3c2ab8157087e1dbc3b6817d12ce060c4c28aed11e21a74458885912660ec408c87f50946122c358865515c20554107c94501de13044a9418382ae1dbc2ab82fd0eda10fc0be896712661fd425188c503a213a40c1897502320ec4461830f09161ab43138b4b0dda17dc2b788b102d2083c4c141578aea26142bb89450af222c4461830f118a04640ab8858887f230c21f85fb130910fe60b89830456126421f4c178bea30562f3897a887f230c462854512ce0c3c08c81d10c7e19c44a283ad087d304e25287f495c70bf45714c118932122c1d884b712650af615e85c3062223c2607c32717db170c478492597da1f5417a89248df7016c017802d00b21bea571cb6302f91b764fa8153145d0ece195812107662b8c3278b150d06123c2d486dc82fb05f446245118aae1442606c1f1043105f60be88c29817075c31f44f98aae196c2d0446189f211825ccc61912f90f0e2bc895a82fb0b345cc84e902fa0f0a604c5950a7d301e2aa8b1c95c30c7c5704c0584321682601c39f07011a5e03d812687a7103c29f42278946153c04583d2825f005c00d812e836706cc0b782270331100634b840097a30c8c3ea424f83f2093a5c4c5bb01f125ee5e689830c062612477c1ff0cc51eae18080048d6b026c04e86f910e621fc00a805f01da1eaa325c9af0282282a246c09b0df2076c16a4291802a017c076427183ae2e220c7c44511dd05261d8811f0952122c358864d0291041e5e68107031e18243cf82710aa6187c47c8693112624dc4b58b5b023e192a138c6090c3e2f420c7c6090c3e1fe2083c609020e16bc30f8bd711c1041e2b082a506221824135861f0c3a23e42f68bd70d261fe45e18981093223844b582bf023e1a1424686750cf61114138829112ae05c40c786b5116a041c2e2897a8d6b15e40e682510d69192e04584a30c951e7e16f82dd0f3d1ad635a823e8713095c1c44bcd8c3e2f32600c2f116351e860ec87a08f3b0b843ce43f78aaa0fda5ffc5550b39041e5648bdf0d0e173c0834bdf84d62f7c5644bfd854a0a4a5fdc3a708752fe630e899297ef2d9c26242e78a9a0b9a5fac4bf08752fce0b781a0968315645a04bf18116275a5c9c26b064e2e4a5f7c1cb05792fb616f82e1100d2fae29a85f297c30b7c5f041cf839e06623e1c2df05b61f0a1b0c36106ed2fa62bb841c8c5315dc31442bf823e0afa5f3ca9f028a26ca465c42711952f9625985f0887f10fc26a4be38af208fa5f0c11f175122ee08f84a311752c3e0f681fd0a7d041e35f8b4c81ef041c07b494383a2096a2c1c58312851b7e08f884e8db7155c2ce42e785ce2c3c36d85e88c0b17fc302898684e709cc36f43898376196c1c44bdf83221a1433d82908d3f006c09344f989f21a7a35ac0bd042118461d4843a8bff172c30885fe8bcb0efc36c43af8bca07241d786b497bb0bfc167853702d12f6e32b81268f7f154c2f946eb84461bac3df42138a76084a5ecc55704210dc61b883648ecf155c1094195830a06543b34bd5926a251c211897e91a7234c46644e1862e13825e5cbcb17aa1f32107c1cd041d2f5e2b083030bdd2f5617087f691a7236c21188d297a7026c37c8079092d2ed62a985ec915f071c1248bb48a63041c29846af915e0bcc17887f689b313642b581910d5d22be44882f50f2d2236438888d049222ba5e5c2f505be245a493cbcb124d2f4630e8980979f18fc2644b1d8af22c725e6c6090c2a261a36cc5790db12f2e17082dd11212f262c08b1c978f18544bf4bc58c3a215a5e1c2db05be1ef25e0c2f505de1ef2585cb0b05ad) (ReplayFast.packedGroup 6 0xb5a3fac059005a00c402e84bd0fbb120c2294799948e1e64513417d967605f21b5c36b09111dbe50a8b0114a11d9617f8b628e7b00ac0178b410ef21c6c0b9808b13850e6e01f803b0a7a14e4122436187360d82376c323062a22a2375c1f117011b9630f87d08bef03042fb46e18b0a0992360c5d1008511de22d84768cb30e54214865908ed1a462c486908cd3133c33446bd83862c12348c5cf023d1a1e26980428d07173408f466f80a20572334c5cd0085194e08983a70905127624e8653093e128c49a4653893a1fdc24d87dc8c9f0fac2d146498b162592300c4a9095624ba2ffc10f15c917de1178b708bd300ec01f82448bcf0c6c188883e8bbf043c0654165817e059215bc06700d20ada2d8c06700d20aba174c11105d116ae1bb8452875f185c1d7456988920a022b2c61f10091566311872c8a9b1854402454b87521672296c1b9030d148e304804287f712c459483b90aaa0fd41fd84370c69144e30f84df8c42047a25acaaf09a62aaa247c5370a76167222fc6150085117622e85ff17f111760218601132910fe4bd860f179a186c4ca43af930e18844c9438f96160b421b4c60f0e4d0d9e3a1860f0e790cee3bc860f0ec90be63c186150f0909ce13985e885d309dc15742e38a26145403542db88ca120a162c5770a6a10142cd418f888a1af43608b150d42063c267845c857f187c08f42bd812e02742ab8406852703645db422184420cd419988268443229419b8832823f047c49d88f90589047e11083c7023e25bc149809b078a21940a386f9092d0a4e02187fd0442225404584a910ca057c0a389bc84430a4c48d8bad058905560aa822113210a4e0218155071d089614b866d04490556432829310ca047c4b784bd12b2170c47b80ef064e0554327868317520b7c3fe411f80860e3c3fe82db0b8623dc15e891b023e09ac5f082e90d12263c31382e2857b0af445c82db0ffa010c24f869d08e60b640af8b09028e219215ec043057e0be448d8bad112a0af43fe83b108be047443242e380861ff424f82e285f3010c3fe849f023e0b7c2d586890a46189c4c782e389160ec415e42db8b8623dc18d8864858b010c15fc61b131d03962b580e4857b23e449d429382361ff2110c603131d083e2b581cb0525010e17c804312fa083c4b38221130605662a9869280870d9c1078967097a254c2e188f1008624543fa81590ca6216408d8ace852703941ae8bde8443088447885c31829088642c87f500862454149811b041e259c0ac8653182e261425e8acf12a5083e1078985087e0af44c18553057d083e15e8983008624540ac862705b6157c499820f0442254a107c20f057a260c16d855f12660ec42ac897509ae010c48a8561111e07242a9897d02b2189c2b283af0d0e2164090848f0b52303c1624221888a088216dc2bd13060afe0ac86270086245442c8121182217b215ec859008624540ac8627182604841708523158d088645d87f4841f13044a2415982b208844c1415982b225f41b3820f17d9088e18a82e2841f1a240218915041e237416d852d06d21fd2107c20f0d12010c48a8bd7111e072416e82bc841f083c4c28043122a09ac5f6420f887e056602189150fea08844c1820f0aae1a245eb88dd04d21a4c4b38159057d08863fa86890086245417085e712f6170c4788b9310b1083e344888f008624545ad88f10b8626143fa8ad310b1056618a885881cb0c9456481910dca088204fc1d905ad025620380948087010c072809f02af17ec168409f813e23c40ac88dd05420ac4072815f10b2010c17c8157111e1fd41868a8114860cf4163811d1162259c1248a6f04ba15d42a98243041d0566072815f013e23c442c804305f2055c44782ff08e61fd44c188b10bbe15341248159148e265c52082c704ba15d4111863f12b6251426f896684471fd40218157111e24cc439808b134905660ab888f0492071c17c811d12ce12fc4a28223097a19bc0ac895281cb039419d854b11b90cee4bd898502ae223c04f88f10c1a25f413682b1054203940af885900860be42a987f514862a0408e8349058e259c2bc8b1d12b60f14499809b011626ba072c9850c1a25f4598897a813f055c44780430fc622c412482f902be027c4be825d14e60cec1b3409f81ca21643fa815f00860be40ab888f013e259c08e8a47058e0cec264863f126605a61d8845e813f039442c87f502ae223c178815f00861f8c4588249038e0be40b482d7067626142b784b512b624cc0f386650ad219a404f820e8ad3154c4bd420f92b61fd40ab853f1656083a25ac5770dd62512107c157111e14fc4ad83bf12662514045888682d321643fa815f02ae223c458824900860be429b853b03b60b1c5398a470432090c48f89ed011e05342d840e590b21fd40ab888f05e2057c02187e31162092416a8a4514e214dc29d81db0432090c59d89eb02fa05340478a248087055c44788590fea010c16682c902be0bc407288f1067205a2072c0e512ce1fd40ab888f05e2057c02182f9050e083c4c2834909261254584860d12fa2c742bc85450aa624cc2568982841f03944b387f502ae223c178815f00860b24091833d041d010e2fb898501ca259c3fa885905f2055c447815f05e22a3430182cb13060bfc2b485530d220ee425a895b0c7e2c7402189450c92)) (q (ReplayFast.packedGroup 6 0x9c32147278c42245a392c6210c321dca391c61d0c42010a38fc24d049621ba052c0a501a10ebe2c2860d075d040e05989f281fb040c07e8a2e8e37093412587248e23086c10f89da8e1f0434241470b937604e452745718f22022c40a452f93d629140a68a2489cb04d409c899e88031e640a8814f13bd0cae30787ee864b126c5d340a183220de40504297852e0cac19387a2852f1e24192878a844b157429f40a1814215c414b82250cfa14bc200404b8746012a1ebc07b0102090200fc4e5003e0f5a380c315166e048457546fd95e6176422846fb90f203bc44246df91da03bc4a743d195460f444dc46a989661a4c29a84968d17006c07643cd94b629741e689a688f30e5423c46798cf21e3436f88388cf319e43e6811d121d19e608d81210fd5196654384d3150900fe01e803f053918f608e881283bb07743ff891283bb07744818425120118ee0b9882a8bd314dc29985e8865b0cb448c88f5064a22d2196c32d114e0ccc472432d865a0ca4451436b888a0daa31bc3b10cf1137655084dd152d18b65408a6504de283a315ca9d09a62a6a11bc23716ae14fa274c2ff0c6d063e0c88379031e13a2314c067172912760de81c30501073e0e681ce871706fc0dd820c8147101c316404d806a028c1c5804c88ef04041c5847688bb1174304849c8c470cb43454601837209f22f3c3a9088513fe27f85a682f70ed40bd80c10daa10722f0c61b12c115be1db83648ab3143c2cd454985562c12286c075024d1276306811e85c7127422b89688013002417144eb801218a226bc00912790f0600483c080430024010406b801201aa253c551030d12862ba8b24890f16042bd819a88df00241d38b3e87ff040422d83ff0cb1076604081d8804f00e40134457893e180218ec31d0bcd115608881130bb910ee32b8af6884714dc3d843c987521282127c27b049d0e960fd866287270d4c53f438d8c1e1daa1b4c47b08a10d9e299853508390cee0a98a2c864326f455583cd15490be61d283750a39076600481d90c750ad62dc85a68553106c20b853e85470a04186429b88ce2e92085c10b053611c407c42438dae106c12142338a1a2d52054cb57015a02a4220843b00fa15e431e4027871a009a10ac50508de115a107c5eb156907a603a84930251079603180610a3d077e0ef89870952201a0efc4a7095a1fe20d6c2fd04f9009e01381ac83bb109c2118906839727a4535821d14dd05562a8850f09d50396299853b042901760a98a208013017400486150c361db2004c05d00121e04004861f0ee101760048b4680b7188402cc61d0b6e010a02bc31117bd00c62f68561060900be0e580e4805b1874005c5130085002600581550011002e2db800980121dd4005861f0f05002e004877500161ce401680310e3e23e427887630eb21d7416086ad0cce00bc3a18bd70eca1cb43aa871b0f3e2c6a017c0090e3e1d8c47c87590eea00c401684f10eba0b043588b3d0d5a199c5a0877900161ce411981e50eaa2eb4396402b8aa615d42ce4009805e183422a80090df62d0430785f50bc2002c59882d906761ccc385856f0e3e1d7c1d886a903d21d445d68726801b182415a40098c12183c021800906d21bec2fa8bd706cd002602e86fb168217d4005802b03be2d3c017805700121cd4387873f04920032017c6fb0c1e23e43ab40098c1e002c00480590016077c5a7860f005600bc4e0808b0e15002602b805d00b6002202ec6fb00160c8439887650e5d016e005860f00b3092439940578c1a1152004c00b03be2d3c37d85f500b2015c015805b00ba00241c9872f001b022c0ba82a906862722004c6fb16620b642dc805900ae016c02e8009072e1c440ba82a90e02083c37e4009838e15bc37d85530a92135c00581df169e17840158009001a00c4600808b0cca272c4e4862b079213741d689cd13a2163429f82c703b905a6163853e80170a8c00585f5005a00c40b484f105f22d0447c871f0676183c30687490eb61d5c3af8769088a0ec431183690e16022c2518559090e0d9c3588175167a2d6c3a846fb8c062d222acc059005600bc02d826d02e60a8415789c282d30be4005860d05461c7c47c82a900161154311855306d217bc18287e30232183c3ab875f02d21c2a22ac60f0ed10be65a382a380160a8c15ac60f00850a8e304800b80161c8c3c182a30c3a1df2151c00b0e460a8c3ac82f9005a00c425b84548547002c2ac87230f06016402d873b0f0a1d043a786fb0e860ad4151873c8e831c8c02c802d0062017422985c909051c7e01680310e3d1cee00587750e46184c3c1472b86362b3a391c00b0eea1c8c30d87848e4700c401684f100161c8c38f87628e47002c24284c682ab0164016803100ba055238fc4b308a9002e2db800b0e46187c38f42e7942626ec0998a4e82ab17043ee400b80b2015c0ad85b70016170c37d400b8b86002a098c3150f3a2a32005c05b0b6e016415c87fd0fea1cec0aa872b001618543a6400b8e8a002c00484b302620b9c3a3472b8b6e1cec02c805b05720c6c2fd8a8082ab1cec02d80590572002c00487530e821d2c0aa84b302621d84173c1211485055624c87810b660b9c39586230c32055239dc73b0e820a843a5473b854a0a9c39d47fd805a00c422a47c385c21f0a3fac33d0fea075c00580090252) (q (ReplayFast.packedGroup 6 0x15763d48a9c845308a41a345438a862eea2a4c4d314590d462698a4c86970d2c546835114fd14565cb802089c3036c01044cd8eb22a7a1f2c9b1027629120bfc55d02fd0cd6270891910720cd447243d387ca0f4a22dc10108b512b6104833781920cdc2d1445b820a288a19bcb8100050cce4d5845b137d0cc65f58496852f2ca45e940ab852e02ac198833706661e2a194c32909590cc63e583310f2512d60648bb2895b1b4c5d8886686531b4c19483351075116e27989b6886f1c4440143fb8a6e08fa1bec37d0ff10dbe5188aa708b62aba1abc4cd1525078618a88e683bf078453141238be2048c30b413186ae12d2091c4cb0246077c3578a93098e048c0988b2303be10dc25584ad0c0624dc1b783fa8957180c3fc44378d5e261c448885b0fee0c8c54684cb059a18fc37c8ac512690dbe31f836f03b1077e2638841026105e65e087f705da237a098c131024605e44938a928263048c3d28179024610dc36784c7024605e421b84cb0aee0efc30181df126e04c42aa842d068e08a42d04437930e224442d87f715b2159c21f85b912f105e621b8123098e132c2f283bf069e1b6424b81c5023205e4301885d0dda2a320bcc917130e216c459862302f110de5e58123898e20dc09184371646132c25a842d0df2212a21bc123106e2a4c179c2f30f3a1d4a155c51505561772091c357098e12ac59184cb024610c4219843f0b3211442a48646886b10dc21a806a895720dc255882e90cb019c5c544ab8f3a0bcc17884ab110120de263883710831b342654837906e21022f2c4cb0bca0d1a41bc837105d21662678a9c86af13442678aa8869b036c5ed434b86ae0d341a58a6e86af2a041ab8a728b330d642cc85dc9097183c30d89bd1282201c045889c8c2f0ebc30b4841952620de3078924899b2a442668a8e905f133c54848158c0624623d2c7a512311b16301896a869f155c36240d581aa0d3a3d8c577085a1ec45b342bf976a0afa402c4b9088e0fda24dc7db09361fb2083c919020e23d23ffc0030b411c463048806879f24dc0458892843f18244c0421d893e12a4496421b843a0f3c10d821f13350f3e1e7899c843b1c44099821d0436087c4f1421d93ca087452a47118e22286410e89dc8153030c05447fd8c2a216a3fac5750ded1fbe08b8b2c8fbb186c30f88688fb30e9c320467587560e9c08440d58d0a19d406a47b18c7210723d2c603122d1e8e12b825900d51e7e29a85390b411b9e2aa85a08d3f180c42d43d987b21682189c31317dd185e30b86e68c472b2c3114421802e1a7a118c8450842212a0f5cb6f03d508a611482310a7d1e66310860d0ff116ce4f88a2b029a292a1dbc7910c121e4a11ac07d0469085e2ed8216803f06f400f4371876e0dc2139c5b304e5136618c84d880bb29cc02e89e68f2b1884306885c8f1316f45c4478586320c4c41746ed863e1bb2108c40704211e0e18a8bd08ef30c0c039460b8b0a1e94305887089cb183449b4141934205044ff43d1933205044ec43cf843a271a108c2110d010f2e26384cb077e125a11ac23515fd0c8619083cb07a1034606883ce827b1e0c2728a15027a280a272c7830ef213923c1ca0d0ef22a4a3c0c6630e851dbe3b78781134a05045014781827604dc4cf474f8e9e28423a0c0db0fb105fe0bf84ee8e732ac439c8a16806300c418343ed949a1d0450843cf87da01aa1e5c3cf079626d21accab306b60d62050c33101411df603082ae8ef3050c09b8a448c6716fc2e1863285e71e743ca82f30fa51dd61dc8b9e8423158c0fb853e839f241417888748133073c04c821086b30d6453740f781ee2aaa3a8c7511525120e02a805109051dc6171876e8edb0e9c31484828ed307fc43947658b162aaa3b1c3a708851d86520875f944205344f340f781ee28423aeca2d13e60534526475b85ae0c22321caad0c851d66518815313ed1d5e54d8a2d029e29320a2ca71135a051453d43bb94e226b409f8a08810b0eec0424755827a05144d2475385ea0bc4440435186a229c2252c2c90611115e24984b885c7115c17184ad094a24aa272c13514a103de09b8a4c81b3036407b417d84022d72036c17d09ca2e1c501406980d201b23a8c9bd027229423a7c9b902822aaa3a6ca31153e053c528474b822e10f4241473b94f61cec504474983e2080c29f4747937e2a540a28ab08e8b170c1f842138a66084a3a1c7430e8a267c0a28a148e8b050c47189bc8e8726c44718a0c840f285c4df813314a507ce0f982068e8304cc4dc473f839a2e1239ec56307f101fe03f80ae8e7705044d64739828226fa18bc31d105e0c5c41b43c187821072319c5811665092e126824b10d90a3e51c8abf051e2ada104c2090c651cd629a889e8e5f0d9401041b196ee0eac0d844258b0a234c21288ca81771cbc05d80b713711cce30e80428e6327e43988a32873f0e7c51f473182a62a82200c14f148906c628f8517037a2de201bc035006d040e3cc840113c2054c50d4039836202ec0814037807200dc51b44dd89ba299232eca0313fe05344ec428595f219741a041b9837206fc142472f935a02e453b472d8e5e1cb2213c427084a210219dc33b13e51cbe05c80b513311cb64dc80b113e50db61b384c486770cec54d41b186da06c44fd464394ee161c53e4027837206fc1404025804a) (ReplayFast.packedGroup 6 0x2542086c6790816290a06ac06100c60ef426080490b7e0acc2d54069808e00c418384b30d6601a42bf895081a3144c42b4069832e087a023c15f04120c1c018819704b20fb4354821f008e01a41d1815f0fde04cc10f85c3109501a60af820907da2b7c39a858b02e2047c03482e709a619e446d885712260c5406a406982be082456f821f088e25440af82090a7a087c1838561082e1304241806902fe06c41b1850901a2135c08680de808f057c1048197043e085c0be85810bfa011c596849e842f0c1c018815f0412065c10f82170bfa0bda10bc15f15be087c2b081f309de0b9c10b8711040e10f42df8b4289df087c22384ef0b8201a60af874b00d204cc5d08691040d096610f84b70872103c20284c102fa1db456f82e7042e081c2f385bf03c9085e2c48682832f0c1c2b0819703fe07dc3a3880901461bda0cbc7471012057c1048307006215840cb83ed0dee166c0fc8251042e09641d1c2e70d0e1e04099425984ae158422383ab09de16fc28e42178412057c2638347121a17242cc4197860e00c425b87471012085c12c817d032e1a341d18452842f00c43a3880902be082456f86db0752085c376868c842f057c10486d9042e1c443c0c5c305611d1e10486a9060d1bb623186ec842f057c1a382f68413085c104830516ea150e2f88750842f082418281cf025612545ba815f042e036c5798193107e049c3a38358842f1efc24a878110a61be43d9843f0aaa05ac10ac5750a7d0826095849516ea057c10480db15e6064c41f8543000a0ae43a8812701021d1c3b3420996ea150c10480050ea10826095815f0a86214c03a849516ea057c3df843f0aea155c3a4820909f2167410a821706b1150e1838b7500ad10961aa8a2884e71c2c1f284990872174c5478bd50d0e10940ee854304d209ca42aca8f0d0e29fa3a3c08102ce04c4021886310aa1d1a431c58f0b2a195a42ac5cf0b9a2b022e9c70b156a0d4426985d2877311241f283b9092d211e47c884690a701b4249874290a30b9c34383ec852302bc14880ac909301245948bfa846308c442b414d93fa28f40a68a588d0f174434346298c5229c2423cb7b16f92116594881a907f036c286483b8c7e208a0f1c83b10a2204c0f18844861707fc3aa830a8e171c2c5484823898a20862e084c8829315c4423883d0292214a199c3330b9a174454543338ae20ccc43143f787ee0ed436a87b0903f21b425c4819808619e42e88a56901315d42bb84c88ae315c4423414b904e209440f88191012208c0a58820902f215441f884903c6205a43ac12b008619e42e88a5f149e04ec4dd48718b822fda437c203018e225c3ba874890db0fdc226897090b729e42698a768ee312e43b840d186c613bc0fc80d0906f20bc41b47a58f4a212e289840a8dd71bac53f484185920c1241bc1070c3e183c47e892306222a02417c40b0f53183c3d3477d8c3e183c3d388bf113609245374107820e010a10fc513043d1d4628987a88d1707445c0428f8ea20a3c51e828d15710dd61ba8452833f067c0d080650d1508ce47c843882d714dc5a940998aae05ac04c823303411d5647c881a82df031c0b74751851e0a2c1448a3482df13cc44b416b82de05aa051c0c90145102e20580428da31b444d746eb91aa282a368c1391485013653a89ad14e629bc53c8a21148229a40118289034a116c02646b383ee082c29f43e58ea21d541f24137948e04dc50746238ac2157c37c40fd81fa188c08089fe8c5318a452045af8b5e2a3a337c06701d91936124888a83bf26c40ef8a708c5304d450445d3827226e22d7ca4d026a284215cc2ed0571141e3be8a948497092c43b41cf85be073a097c1a9025d109621288d2843b08743144425884a233a279c0c70dd602321eec45107ba114a24fc13306a6243217bc2f71219107e203821485ef0d5456f42e59542137454c8a6d09e6262215cc2df05ea2322137c04f0cdd099e2b5826682ab05540fc8506807f014c02882b9007d089e259805683c70b940e4808b0da1052e222849f0b5e11d417b82c10116089c35686ab0d62107c33386b30c9a16842cd814b048e140c0f1826f0ba51dc605e87708ab315442ac481d945213ec540481b81360a4404e47cb948229ec09d89ac8deb2a2437a8a428f4b290c54481371415192e3258a888deb04ec4d746a78e760d54312426184c2166a332c71f115918963b782c914510a9e15388c1054a2362133c1910632099c15086f485870c642b588ae854f0a9c3d241e78392079c33286a70c4a0b0a3d2c8d9054223aa017cac90d12189c01789390f4a25b22d5c8f90b550e664b188e911560e6446b47a980861c8c5e347a5888a22ea02bc0310be100be02b835d005d0fd604e8681066e02341ef855500f20fd23cec1d712851e1606d8a28820f1824083477d94a604d450b421f8086187410f475982260e7a3a9c57904a21bda169c30105a51c4656f86ed86ba04ce50589af0266290a367c5350a72166a198c4b3066118a64b284a312610ee629a85390772225a311c0fd1425109e3c284268b630a9c1508832884f2074188881a871716c4314877d088508c62138230829f293c54e814f145d09e61c5820d04f20ae20b6c16d0a59179654e8a4f02a227d22c8cb570b2e164431c42bf887e188415f45998dda0c5a20dc41b0c71))))) (q (q (q (ReplayFast.packedGroup 6 0xaa403f403f82be00fc0a0802b0b8611cc1588209041e085c37a8153089207040868bad0bf62a0404f85c10b7e068416b81db014e088432c839d0296191447c81b68297057c15882170b7e170437a8153038215d40d0810d042e0ac40af88f90d52072c0a5422190620c6441242178b6220a4152882c841f0824206802b028200fc239815f041e040c148838f05ae10442a9824302d5083e2fd803e8413057c0a0803f040b170c15881cf8bf6127a0d9c8331062184c41a40a7815e090c5b280a6807f00fc0cecb31087d066e45288a108ea228a0a9c6d114fd041607f8105145d03562638b1f099500fe0a0843f033a03540a0802b05ae10fc06a81530056050401f82d30d52131c232840d0b8a066c158855302be14f40d9841b020620bc47c846d17d219140dbc333150d066e35485c9098d054e0af814102a60ac424f4153828217240e7403f81aa050421f8209033a103421f8553028200ac169809f02be15dc0cd8b6716ca16842ce81d7086200fc158877d040900fe01f86bd036e054a104c0d502be050417b41cf82be1dbc21f84b3098d07062f58b1681ab00ac163815f028210fc2a981cf0aee0aa40cd853f077e101416284c7038208242068465123a172406a882f0cb2010c304885c81ab057c5af840b054e047406a420982be05041f685c908ca0ac417386870265073e0a0819d8d5213220cdc5770a7e10142d0414182820674015819b1735067e598821e833717ec10f8141033a2cc20a0c1cf033a00ac104875108ae124c411886d16ce201421683b5033e05040cd42098ea200ac16681cf08ae124c31f85fb099106760e7819d043e07ce02d814701a1067601581f30602073c2f582c90596124c2ad8b69093204642c2880910462efc1fe863f055213ac20a82c5075a101406e85030b42070410485c30b7e13040ce824512521504107815f056219641a9862a841f057c158872d08160e64543848b0d5a199c107833b072a10ac34d86a3150611dc511420f9086204460088248413131c2e484650b8a067412282b102be081431586590f4e181c11042058562057c021840b0c120f3c4d741f38ea2073c22b802b0596124c41d41cf839e150c0e787bf02be073c3a18afb00be0144032806701b6064c015843f03e606a416780810f3a2e8c0b5851517e907ce0af81cf087e15d43a18afb15e6036c015833d0876155c4948358839f00ac0e781f305922dfc0af820515f6064c03382090f6e211a104c2c916fe087c0af85bf040a2bcc2e18afb0a32017c0328193097e08cc34981311606102c2998b33111a29ba102c62506a61a9c597864a83e7073c3a841298106125409441cf976a00ac1868557087e15d45df849510460c342ab802b087e15d432b8bbf092a04a406d80dd05920b2c0af82a901c204320cfc5290cc1066e26484c7085a11b45f44153853a171c0cd41418b7e15fc26083b5083a1b5422940e181c228a40a98141099903861e889f6805700ac18281cf15a2067c0e780e1005608240af881b060a027423186eb10e618a4030806315b614843488506833f067c0e7c75101c2073c40480e100560c14104815f03e6206c2aa8407066e30120f9c13d0c9e12e42aa84f30b41073e0158305039e08240af8845052e2ca421f864f013a12f42d7846300921bac3438a9081c3057c104802b060a03843a88ad1066201b41f284490e1610340e785ef043e1e0440c820f046610444d88a7f0a5e17442b841b183aa1cba070c0e1033f154c01583050bdd0386015830502be082403683e501c2065e40f882282ff2a342008a2481c300ac182815f041201b41f284490e16073c21f84bf16521e040868855081a219407680150bf6140408140d586a2293a015c02b0d2a038406a843f0ea205c42e08809098a21bc5b340e1841200ac0af83e501c2035425c82b9081a1d444368511052214bc086c7dd0ffa010a070c0e10ac200ac2f740e18056082406a815f00da04f425c83e107d610fc3a888090e921fd206ac02b04120cc406a84bd087d035601582090662057c06a843f021a00ac1048331165203843a881718aae15d444b80c9070d03863c084bf01c200ac104833105722ca40af83e504e6124436c8291081a057c2fd85bf0b86040c0cf87dd051e20c2086c04907710356015820906622ca40af8853087e03543a880490aae15d444b40d5887e1d442ab8575112e107c1c34069821a144c5e28042808f17ec081402b80560c1c10486a9043e170c158851301a900ae02383070ac20824015830b03ee01a401786f680d3028c017c6a9101100ae1838031096e00ac018804708920c1c2b08209005e15d43fa817d04a2090c248844d00d104363ae810d023619e408e861f122104365218687149d01a6206815f0bf6170c08184270c5619e41e68842805f00ac0188047060e057c2598809098e1bdc12b8251123a0d1c2e4883680570c1c01884b700d215d401883070966208c202817d060e00c42598823060e01a401583a90c8200c4023844d096615d420682d90412057c20284c10b0607cc2fd85bf0b86040c26180d50c3e2134413883d005e20ca06ac15f021901a60188047060e057c259844d1012131c26485c5080a0d3c2c181f302fa123c1a385c9098620da023c307008e08140cb80310ac201a410f8307096e14e444b84b301aa) (ReplayFast.packedGroup 6 0x25401f82d9015a243408186a90a16109c24f8275004e08ec0da8632804f041c12380270afa0b9c2e6820707920fb426980a6820f052402140a79072213c42181e7102102363b7809d00921142019c02f007e0c2404a8473014e00cc3a8807f8aea15540578b8500fd00ce01f80a7061200bc04a803308e612e425f8b850bf60b5a019c10d007e029c0398033011e00bc184809508e602b43ad874d011a2e12056c5fb005d029e019802f012a023c023810c806700bc2e0802f012a00fc18485c3005600cc3ba80a7015a042c07c80fb0502017c00a8ae9039d029e23987510aea155429f81db014d02b6184810d0ea2040c2ba855502d100ce0178095007e170c019810b01f2017c04e81ce806700bc04a803f061211cc0868751008e149c3b8876f097e2e1405686d7009200ca017c02f087e2b7426483b50abe04a410f846d0f6100be094802b087e0bfc04a803f05b208242f5802f011e041a0a5cad703a602a42c885790a95041e10f86a90b9213241a28107015e040c40b8607029100be21f82090bd604a401582ff012a00fc10f814b005e2c4a0a5c5c902960d14085849e8297087c35485c909920d144868317020602be20b80ae825310fc04a86a9098d02be2bb84110c72168204ac095015e12f42608822815f00ac21f82ff16ea088204ac02b012a036c01f80af11de20fc37c86350f6607a417f82cb00c2012422783df0bf207fc22e40af805602bc09482ff16ea2dec5da85bf0a2e17ec28980430c3a215c4898315033504a604a81290926065c3a84129815e025401580eb12921d4401f84a5012a0c242e180db025215d45df8555029600fc252802b012a09dc08681dd03e604c40cf8b0703c907ce021861511e60c6c1528a8083bb19dc06c85970b2613342ae86690e61052e25f87cf05c6133408640af898e124c1044095815e170404a84930056052c17f812a829702bc04a803f0612115c1658493098a18fc0f940af812a00ac5ba82ff087d02560a582090b7e00ac04a82ff0bda2dec5938bb50256188c28b84bf14521ce42e184390e9e07742c380ae812b082401f820b0df202543a8420b807e0c24165802b029608243a8810d0b86170458c80e104160a8c3a28b71160612fc3d0851b004e15f4228420b8cee15d42e185bf0b4e082c0138b07097e0aa43d084a684171684084823d09c612745b880630a390826110843e83ff085c084857305f220020a5c03f094a17b42a9814a83df163c60441e5822619d416d41d3882210e20cfc4cd09a20cea0cdc81d0b9e2a820cac3ab0e1d02be3698327046100ce2ba807f0aaa12e425f8453015e0064019417d979e12e20b8c55507b214fa019c5510aaa00cc1c8810882df10d40b540d988ca194a046c53d0a6e12fc20883f905c501be29d8537069900fe015830300de07fc10581f7007e1d44104817080df01bc0f7808d007e00ac18187510aea05f4248883b097101be0af803f00560bf4181806f04f61cd42e185c101b217ec3a885750aae050436c853f03a6029c04cc103021901be01583030ea2023401f802b05fa0c0c086806f10e212e2037cb7515be155c2ba859d0fea124425e84bf0b8601bc36c873f109202641a085e50436243418d819a811b057c01583030ea200ac18182fd007e023410081ef02de15d4128814100560c0c047810d00fe011a0a0c0db028105be3b787510aea2bd4095408d82be00fc015808d04ee05bc3e5835d0de905be015830305fa00fc04680db0ea205062ba855717b5023639d85fb084900fe0158303087d00ae01f8141032a00ac046819f175a07940af813d0c9e0f5415886eb173617f4425855302dd067e0ca819f02810796568881a832b050401f802b06021d5410781410056057c180808d007e170c239823304ba09142f5864f096e0ac4003809d01362c4c031806100be006400b80150bfa15ec2bf8487030a065407981e506fe040c321882b1026217c43085b50da50916158815f0f4908ce2a98575012a2c4a107c14100560c0401f8233043e091456e820f099109162f58b1309662022119c14104432ed410f4141828202340158157087d085e2aa87ff0b42074419b4141828200fc186820b03fe00ac0e8843f04121d4204ac5750aaa0cdc04a85a0841f15542bb809516cd05e656a84c8811b00fc0158179041e023431185ee811b085c16583010df202342fc821e842f124c32f8623101205be0b785a0841f00fc0bc8623005617cc18088f90df108262ba87fe82f31d4401f81790926115c1f083f302be00ac404808d177e13cc3388b81059a118c1a541a1977a21e20bcc7510342057c01f802b041210fc2ba85c300060ac40988179081629fa104c03f005610fc2ba8003036e198c3a4886f092a1b3c5b483ab08fa1e8a0dbc5a10dee155437c40038f6612d40e8800283431d440158141059600fc477830d04161ffc2ba843e82831d4401f830d02e210fa01fc141005600fc0db815f0342082415882171502087c23985130441082601f82058b86087a0e5c1cb05160a2450f41cb944e0a3453641c18f6a29c20dbc141005606841688141036e10340af81a1020600fc0158751043e2eb42df84730b8609740e08291028e17ac2bf84110d96079432141c18562057c42586f4836f00fc0a0815f040a087a0d0c03f029717ec10f407f8a7e)) (q (ReplayFast.packedGroup 6 0x106020803b007a16ca0e3c61b0e19070649f895f058225ca048c563012104ce1248266820f1f0c08382b90fa5041e17082ef05721eea056c02b0f8102ae05686a91042130405585bb08ca1724238815f068a013406983b702061e0c208862a815b17042dd821e8157170405686a9099217242dd84650b8a11c435b82ff0bd6009c0af82b1026602ac3d486588157103c202841104e214fc1a48bf3015603340818a6d0f1606443c740ad89d21eac2dd802b057e02b2069c0d30f9a041c3de8269178607043c683150fc2015c24c82270f9a1fac33c836a8267034c3e681070f7a09a45e181c10f1a0c543f081b900621fac33c849906d5041e5eb81070b7a02b606987cd0f2e072405681c10f1a0c543f081b911f21fac33c86370fad041e0698bd70f2e07043c687cd062a1f843e380ef04d62d6c3428b3d0cf61bbc08380430b6e1fe45ac81d481a7034c0ee87bc81a707043c687e101a606e40e385b70ff2075c0e787c7063616b4306867b0fe61ba42a985b90a5604ca0eec0d3037216dc0ba837c838f034c3d781c705fe2f920e3c0d303722eb43cb8249038e073c3e387bd04ce07562dc87f0839f034c2de81b881a7073c3fc85c3039e1fe40e0815f0fc21e343e3831b01de034c19e84731632289a069c7c711f21f5c5d687970a9e1fac1d881cf0ff2178c06984d90b7e1fc20e7c1c10bea131a0e0c5c10ff216ec29141bb80562f5c0dc81bb0cf204ac0af8059004e2914178814b10f906ee0af802b03720bfc5d78ad116622eb412e888d091a07041dd80e9011b17ec04641b983721ccc0ac87f28373009c5f2405983721e5402c81b982be215c3c6804d036e16dc42e41b78a46215c2fa869f036b2ed4259819a8367191c0dd801b0a4906c600a866e8153104405441ad95fa2daa0d1c555076a15dc5b384070e92086201fc0c7007d067e249819d8b6e066e2dd84c6832f057c0264195849a188444140d38b6e034a0c5ca4906a60d54537417d8316005c04d417b852603c413f41718aae29820b6c9290a5a1ee413e41698ea61b645ab8b4482a71c7c326866482970b7c5dc414995ae08e411b40dd8a6e14ec2cd40bd817a03720a2c01f050105062d48460814f10dc053854c826713545ac87de825f155c57184a1118504a62a8859e81bb037408141118aae231421d88c2820f0c6c5fe40f5818207aa06fc20310e5037607c840301f503660f6816c81a310bc0bd40b5816a0ffa05dc49316d102b63cb82dd0f99029e3048603100502563bd861b0ed501f60de827c809b00ac0138003011e042c13f402d81ba1432001c02d00fa15d400180c7057a155420382190b8221ba001c00300fa15d43738095009a01f4016857507e20af204ac5c300f9000e03e8575005a032415e83e7085a000c01b8b29098a119422740038056009c2ba8095000615d42e181b70cc60e9412b846b035902562ba812b107e125414183a5095a06da01fc1fb01c500de06483eb057900b60168027007e00ac03680eb00fa0f942e187b902a611242df827d0b4e17ec59881cb006e06cc2c88102807f009c016803f05a217ec03e404d804e0d6201fc027005a01b403e85fb166200fc088827905e605fc086403f80fa009c2fd834a805b009c015804d007e124c03e85751662115c0168095025e06e414185c304fe15f41ba83dd161e14b2016c07d007e01340138493005a025606d808c805b009c598857508ae124c013802b0506170c0b8816b04fe06ec2be802c80fb009c0ce403f812a00ac0138069176a1d0c06d804d00fa023425e84bf0b862c1c053810d033e194c01f40a7976a1abc3a180eb00661ee41c9403f807e00ca04ac027009a05141aa8032811b04ac5d182ce80fb2e0c0a0404d809a036c03e8493101210ec2a9855508ad01f601385fb00d317c421f404d804e00ac3a1885316ea2024175827f059a0a0c02680690a5a15442fd85ef02f901a612882990bf60d22026c1bb16ea0b340138767030e154429f82990bf60fc415b834909ea1a3411f84ff021100fe26684cf0db900de38585d30d8100ce5f38a8c805f12ec298402782be009a016c45108a60f8c25c4027812a00ac0178033004e1de4016808f0ede17ac47c803f0d5200da01fc08f021604cc26084670296214201bc08f021604cc2628411082e02bc20d83ed15be1a1c34882e7032a081a016c03311f200bc2e08027005600cc17f8095007e1aa42628037005a154c0574037804e00cc04a86a9098a105c2088419005e15fc1fe802b0ef200ec17f803f00d217ac0578639055202ec03e8235006e0234053827701d2113439785c303aa0a143ab814f009a134c44640a781760fb41738adf01fa281c26983950d72162c0d184690d350236154807d082e106401d8449088e012436580df036101a6019802f012a2ed402d85fb043a1d32013c03311f2009a016c02d03c5009e01785c1005600cc17f802f012a00fc16c802704ee023c0468233013a168c354804900d10236047808d08921aa42e185fb0206041c053861f10720c4441840a7953a1744540408d8bda1bd429a808d01b21d6424b836c811b2ed4354851310e9009e019802f012a00fc04685eb004e08cc04d8769013a168c589801500c6018402f85fd0af6147c07a81030c860342013c095005e009c08581ce804f00ac01982ff005e) (q (ReplayFast.packedGroup 6 0x16f410f40b5843e16f40af85ed0aa617c417f801b01620ca454f885908f60f2a058c5f105fe02c4310801b866a006a058c6210bda158459386f90f3217c417f853301620f5c0af8127066a1e12058c6f90f320cb430589c90c1a0f3a008c011153d027e3128742812f0ed41e940918d6609fa044c47f090200ea03fc001145101ae5c083f48097001c03583e50096009c2fd85bb0996131c20b849680ab104c11b805506bd012e03f804b02ca2a7a03fc06b07ca01fc01882d70a6e17b41c7407f80d60f94025827706a61bd2035c1650097057c3b7403982c602fc0308115055e2ed42f680570a6615845b6824a806b165c0254023819200ea008ca0f02862a32000c5cb0036016408280db0526057c0118a27000226cc00381e9107e1d0454f84850b7600d446186f90cc61ecc37d85b7078e00e419d84cb07fa10a434d86990d461a3c25782fb151a13ec03f801108f22a7201ac9ed00ea289c06d819301da2a74227806700be141434580970d020cec1e38b97012202d454c402380360a4c0af8a27006a008c2e58059020a067c03584fb00022a0407f807f153a022431881ab01822992044c0b1017227b433b8a9a80ff064c225847b0baa09ec26e84ed0dbd01ae04380328037057c52381290b960164082806b02be24341498103017a05fc51389b3006a008c09d8a9f000202dc03f8a81089209dc226814f0c8e175c0d985b9020218c400d8aa104c6069a03fc05902be0414035890d0526040c4d9813b153e02dc00081290b9602f40bf8023144e00d404f811b053e03fc0448a65035618bc34d818b00b2040c078875700fe1b5c12183fd0832108c100842905ae022c43e407f96a208b403f40b7816e02e45398a9b01e316440e986bb08220fa407a4089944e03fc4d98023020a2434224814f018203c405b808914e6093c0fc81cb10f103c600080350c6103060d781a514e6093c53640bd827226ca04fc05902be0414035890d0526040c0608a730252018408d80bd01e20b5c0eb809e81e30164082811b0b76289c077890a813f243404f82d103320ba40e58a80817b239416b81d703a2068203fc1cb11c901ae02c81050236057c02c800702660414081807f00d604bc07880f901f62a3405e805f002a2ba43ba83f304220a0429d82d70c5a231a099c2930bfe040a094c059020a00ac013812905a205ec099811b121623940778a3d027204d44d18a010bfe289a099c105004e29640998007134e04fc5238165140904ce0828027005604a40bd805902be040a094c1050b82057c094412f820a17040af85bb0253010c02680ab0c09048e191831f062a0c6c45a89190fc623d2069c45f01a5041606984ab01a616dc22f40e18ff2180c069400d801a1592050c0a101de0de40a040d381a61fda065c0e10fca032c2db87e881c3187c3f040cb8c1e1f82061c57f0d8502ee21685770aaa09845b3409984a207345ec40958b8617241e540858f361f2409987fa8103143c094407f826e2a7a035ca47026a283a02ec67b0ca1015629d853701861b2a029c053012a1e4a029c0590b6e187c3c84003800604ba028c00302dd013e00183c0808f000c091404580060762020c00308dd00f600186bc8013000c004403b800601aa008c10508b62a1a007c011004217042db81750b861dd400787e10c361f9a010c5b7004d004601085c1002100a62a48a2e80431704001857516ce15542ce85a1075216dc2fd85bf05a20b3c0228677004213f41b881d91045008600183a90aaa09fc13e81bd01ae10d428e8b8d0ade039c0c08021066e195c0ed8084802317ec16782d10b7e16dc34e85c30102230c10c81a90aaa0fdc001816d12520dcc3dc838304fe0dc4270400f8aea155429f8c0702e205d422c8bbf00fe003c22c8b6716521312007c2c71252032c07c80988007003c00187210c420162007c00f002200a4028804f02ba000c01d803d00a6010412f804701760172023c5fb002101060078003175a0152007c00f00230104001838d0efd003e008800f024e00ec028804f02ba00f402340138156131a002c76f0e860b24070400380061a94009400380a20014027815d007a16dc0014013800a09bc01e800302b61dcc2db801282b705640ce8005009e01440ad803d000505562db81b4824302ac1e540bb8e361ca41248736812b183c02c4029867a00a202ac72501290106310860d0eed00a61cd85e91791004e352860f0f0d00161378005038e1c6459887150c421c32002c0050022003c57386f105b200140e3871900a2013c009803b007a014c02a804101761c5c0ee839703ca078c381830504d2079c19f85fd019a015c18984990d121c3431386210e2a055426d89ef03d61c2409083b3064a0f6c01441eb8b7e1c4c25e84bf0e0e0de438241e7838e1c642b087030de20b64002871d068e07342e387130ace0cbc384852b0e0a0de42dd870683c700140e3871906020ce40f141e5809e01540288053072e00ec01e86ff055e2d820f1c6f3009e00ec01e8053019a096c124876083bb02ec38b8005038e1c640eac2ff0b6e073e2de83448177187c3864005800a0044007826f024e00ec01e81030de1001637881c70e3200ec01e826f0206001438a80bb176900165b481c70e32073c18084930009073e027805102b6161401d803d00a61bcc132824d00b9) (ReplayFast.packedGroup 6 0x13c034c01b098d01262db8bd7175a012408280690036015c01e87ed09361f6c3e883b10e02014a034c04900d200f45eb805680d3041425b8bb509bd017630787d4809f006c0558bad025501265eb802a8037006c02480450b6e01260ac8513037101162dd84ca80730c7418b832303c100c60a7810309a610443ab401b896612fc018801b164e015c01c88cd0c1e2342018c159097e011401e811f0062219c25d895d017a16f408c86d30b5a01743954031817a00c4249804e8063012402280bd09261eac3078add006224c2024c161008b0114259804e808b0124176804502be12fc2c283bf175a01a42de82710abe01f40388195096600e203ec55f02be09b428c80df167212cc136849715f6027c1a9864a80e3157c53885eb006218842724069975a01140af84bf0b0a09b412e80bd096616f41a486fd0315012625f8798808b161401e800a807f1164061886903821aac358867b0caa16b43958aef015900f630f81050b9609b4015403b8c3e1fb2009c2bb025616dc009401f838615f2007c08f0501000e00f8041000600ec007803f156900ee001800f021219d40248113007601840b582cf008a0d6201dc03b007a01f2024c00f000605ac167810904fe1274022401f8006003c08485d5003d00fe1ad885a803f16ec001800f02d6007c16a400f801e01242dd80c9007e022400fc5b7003d00fe12a8003007e0374167800f0b7a16dc1a4403f801e012401f80e90b2a163c287806908760b3a034c0d90bae09f2024c00305aa14ec06e85d70ab2036413e400f801e119401f800f022603240ba800300921504367843f0aea1a740b8825a801f000c007813100830134069400f82ea0384007845702ad00fe01f85c3019209fc02085fb059d01063ce85b707e100fe14181750006010416a853b03ae036401f855900da029a020c28302ea000c02082cf0a7603642ac843e808305d4166804108a2124c264863f08ad01062328040808b0a642ec857c808309fc00f81170bee0b3400180d5099614cc29a841d0bb20e7a00fc01f098d000e0ba800300e1007e249815f008d000e2fd85c3001e010400185bf018201a416782d10a7a033c022848f097e0e74308836500c2007c2a3404182ae010406d808c808301042fd88c2808301a42e1827f07e20a0c34e85bf008224242fd82cf091e035c22940c18b820302067c0cf01921e72070c175087d03060ba8071887e01a603482ad04fe039c13e807108aa01a4156827f01ce1634088407180ca11542c9858d0a1e061c0d4843b00e101a602082ab0b76030401d843100d1030621980698b6e132a020c04104fe17641d3804104fe045c16d40418226010406086530b821124034404181920102060c5bd0bb209f415a85d50b6e030424784a106922ffc3ec823e8183230c16785290bb2175413e80c1091d03260df86008183033c07140098012042205fc5bb0b6e011a05ec4b3024102e629983fa816f068c4b840b58612003c186405780ae1f14058c60f0209015e2db80570159025630d810480af187c0824039870a00c601c84a309520f1c02b808b02be006c2f685350aa6025401884970ede168c35a864901ed00c62f685530be2006c01886f908a201fc1b480b106f62682058c09f0b7a1bf42db80b10516192a058c8f50c1a1b4a04ac5f100361d5404a8af3108226bc1a989b2812b006c3aa840d134217b429a8497012a016447480ab01de253202bc15f00ae006c0588af315f617c401885ed0592154c28c818a81630f1c02b86f90036021e3a18305013e1a9c1a9864b037e11442ec8b0c80af00e425184a90d52222201cc15f0036013c02b85f105b22c2401c8af306a62a2201cc04f00ae00e404385f105b22c242f6855300361a9c1a9851915121bf459640578072022c04383c700362dec025876f081a2dac02b836108960dbc055880e80af006c01c808b010e012c3b7840d16d6202c1e38321012a2ed440682a107161bd201cc3c700362ed401c815f137a168c3b286b480730f1c00d8b7b009e015c0588039137a001c37c809d01361ad4528805f002a02d405b863b10bd02de52889f716d6054408e80f3153e0ce40a940b58c7a222a01cc01b16f621fc3d68b9d139e00e405a888b102604741768355135227545c889d6816b05cc05a4039939e00e41ae89d2816b0d74124835513a622dc4eb811506720aba058c0b110fe2e740c689c4816326f40be8a6680af0f1c0af89bd0df21aa2027c057003717b42a9801b009e041203dc3a10209006e00d85ed0aa617c417f807b00fe073c2f6855300f616dc03fc1bb043d01ee2f68553009f144c00d81d50be1006e2f68553003616f4102401b8bda154c2f880b50bda154c10f807f074217b42a9821f0be201fc17f801b0c420ca200dc5f105fe006c4c5842104562c9c37c815f0bda154c10f80b708f614cc5bd8a290896036c13d81270b72175403d84cb1806013c59a876301620f5c030819905c901fe2f882ff164e08ac03f40b78bda154c10f85f105fe2c9c11580b700ff03840af801b066a1be403f40b78bda154c29b85330be20bfc593822b02be006c0988677166a09042cc8859153d006e2f685530be2006c05ac5b7004e144c082401b8bda154c05a85f105fe02dc00d815f0bda154c593822b166a04c435484c708f6087a05bc5ed0aa6)))) (q (q (ReplayFast.packedGroup 6 0x46c014803700da1034224852f156a02a40d885a4806f004c010815f019e291408d807d005200ac00380570a5e2a3402e85bd15f20a6c01b8ab480fb057c067802100260f9409e840d000e14ba02bc013148a054400389ea805301f4010802b0b6e00a436288150042015c30180b901a22cf43718183019624da068c2230025032e01084b1005616ec05884ca8053008406684850256004c010811d006a057c52240138052004a006cbe30019008e011800c8133026400640bb832e003201fc03f001900be017800c816b02d400640b7842a0032001c003001902c605b800c8103020400640af82e20032056c169001902ae3a9800c806f00dc006405180a20032053c1ef0019029606a800c809b0134006406b80d60032051c3c3001902863cf800c812b1284006408f92e20032046c5450019022e36c800c81131b3400640858c7e003203fc167001901ee2bc800c80ef155c00640718aaa0032034c585088501262c284408087094400640418212003200dc01b009100f601e80ca803f176c00f400d808216dc0064041823e185400680a50c3e16dc08f400b8016183c3068323036d002e005804100260c6c02185bd00fd010e005804100260c6c30d85bd11e901062db800b801e002c2e180410c3e186c053831100e1010602180410c2a0c4403e405989a22a6a029c05b017100a62db80288037006c30188928037186c029805902be01a42e1801a80d31704005888501de0a1c082887d0166052c58c8a2480af186c30188e080a70bd404a403d832e009e0478104804304140478095020a183c2db80848017170c01085b700860104005803d004d010630a808a807b170c2db85c101562eaa013c5b701960084005802700f6016407780430b860a9451d83f102c60102013c31b00b1002e2db80210086002c03d85c30b7e0c3c19e80590c2a0124044808b00a60a940778191058619b414a4021801616dc065807b0b8616fc2e0861b0c3e01c403b80af004e02340108069031e0b0c056866b007a2c5406840218b6e0082013c5b70c3e16fc30d80770b8601c403d84bf015a00a4050806900431a74010808e801716dc02b800b1706009c047c61b0c3e02c2005c0570b6e032c03d85c30b7e0cf4014861b0c3e01c403b8069014202b4366800a80af16dc065807b0b8616fc021805901460cf430a8089011603bc152831b00a602842b5819100ae0a54366867d0cfe023c35f86a11642173427b40a38b6e02ac5c1407b8b6e1704051845f00f502ae01380d2814716dc2e0861b0c3e02aa04cc5790aae07343a980a3013102860c8856b0141017630c80ba809f013c49b860300b9013e30d860f009d008e32d820d09f20e2436d83a90045035e0bb803a807f0d1460383488017002c01f40b5801602d2068c00b0381033e0058106819b002c15c40cb80161d42064c00b08ad030e005875a8183002c17940bd80160b8a05dc00b0e4d02e600583ae8167002c18440b18016200a057c00b113102b6005894a8157002c4af40a780162482052c00b12fd023e0058968811b002c4b9408b801623ca044c00b12f10216005880680ff002c47f407d8016245a03dc00b12a901de005898c80e3002c47d4069801622f202ec00b1269015e005894680a7002c459404f80162502025c00b0619012600588908077002c25c403580160c1a017c16b00ee3032014c00b021900960d684cc803b012c5b5401b90f2002c30d887a801f002c21f40098b7623140cd8b290b72012400480730c9e026c04e8019078a018c1c08673099500260cd804903ae16ec004852b099500262dd800f020a00ec00485bd00690026005819b0b7a01244628b290ada16ec29a84cb001e014c0eb82d702be009400e80090c2d003e0cd8049118a075c2b6815f0b7a2ca42dd800f099614ac017803500362e240098b73004a112401440358016004c30d80ef0c1e23fa017c5bb001e002c30785e0801f2ca4462800b0b7601642de802f0c06255449a889111e6022c007402f8b7601642de83cf12ae23d4007c0ef001d00962dd84cb08221024012802f00190096136827704ea042c2eb85d908a603f432e8a1d16e6286c4ef8a2b146600d401280b30ebd00be20885970b2602e42ee82b50ad1002600d800904a609540f780890bb900260528008803b16e42dd82770bae176422986d506ce08bc0848643028d003e0eb85bd0b762684265802f0536042c3c480fb001e14ac2298067003a139a024c5bd165216ec462800d02be0d2416b84cb0a6e006c0578b890206004a01ec5550aee00f2009c00b00b2186c307886a801b185c005c0130092002c00680490c3e01fa024c1550aa6003401385ee807b2d9c06880ba80370ab424080eb0bba0514229401380360672006c03d0162004c3f481050b76003201ec0130b82032a01dc60f0fd1004e082801b00260cac00d8013020a16dc01d4013802601ec03e8013820a187c009803d088a041400680490f3607245da85c309321f243648052802700f400d8012807b00f408286e5007a04142db805c807b023c5da803d0932111408c84890d62195422c80690b8601c201ec057007a023402482d7038a075c066804f0b6e16fc2e18084811f02345ee405580aa0522046c5fb009d01f608285b70a2501c602981050e56187c2db87c8809f116403440498092) (ReplayFast.packedGroup 5 0xb2c16c88c30026012402685bb1632029403886f900320094002800b009e12a40004019800e014c05280710df2013433b80190092002c5148059000100660058a9e802f001c02980030596124c00e400d809200e40598032801300341a440058026012400284710069001e0af8053009a00ac0048077000e00562dd80a48013005c0218015000e0024029804b0166057c3b780270035005e0298049002a001c061809500860cdc03580c701020184031804b001216ec011809b0032005c1bb818708a6007c140402380a601243ba80b5007d007e00f8040802b0024011800700a600b443f8071018a01e405b8049002a2e3c039801305aa030401f8039029900b60398013000e0b540048053009204f402680c10a5e0a6c06b805100a9008e0af806c800f0024029853b02be001c011802d00d9008e003853b00a600b40af8009000e02cc163800b1219001e0af853d0a76014c057808b000e07dc013800900920d0c2cc890c800f014c29e853b015e001c0af8043001201b40f881f501220ab4011402d866e00ba00ec0530992021401d4009803a014c0af804d00920a4c2db8009005a11240098031008900b6004805302be01342db80130092048c000400980a6057c02685b7003a057c029804d00920d141a4802d001215b200ec0570bfe007202bc05b0796014c02b405b80a616dc026401d80a600740478053004e05e200ec053004e0f2c00e80578b76013200ec01d017a125c029810f0bbe024c050401d80920a4c009815f00390156024809d00be2e22028c4b1027900de01b803d06d2131a01bc13d00da00dc26340498b7a010e39180ba8013012c00480b2807b124c0cd403596320b5a016c00d067202b200dc0090192124c04284c8801b01dc0e68099008602ac0568055001a0d1415a801a805716dc01e4029811a1be2013c0210b6e02ea00dc01b0056009a00dc15f05fa1c8c001400782be00840148035003603340098007151a103406d8a250d2e04b2003c12b0926004c4298011005a001c0968a24803717ec0248029003604ac24a8075068e01ec04586c70cc6026c030805f00a2028a024c05b068a16f4391401b805204ac010803510a6006c01480db024e020c01a806f15e6012403f8358809300a4095849315f6017c033806f032601240348097089d006e01480db0042033401a812b0926049c0418afb00ca064c037898b08420d5c02b818500ba0084066803503be006a02ec08300be019437080a708aa00f202bc06500ce1cf402b805d01ca08945be405d83fa2c3c2fe822880af084c1068225031100de01d83ef09e100a601a815f019e0084009807d148a)) (q (ReplayFast.packedGroup 2 0x60298049000200240078053000e00041648003000a064c01e80be800b014c0008049012a001c164830f00a600f401b8029013d0006000800f007a001a000c00f0b760014000800700a6132c26380b1024a022404d8086800b0004007800700a6064c2dd84cb098e011c044804a8003005c00380530006) (q (ReplayFast.packedGroup 1 0x12400083450002001c001806f107e014c0268b75000a0032001c001000e014c024804d16ea000c01c8011145202cc0fb800580ee0052001c049068a) (ReplayFast.packedGroup 0 0x10802b02be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18515 : (runProg 6 (evenMask 217) (s18515,get4 s18515 0) p18515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  intro h16 h32 h64 h78 h79 h96 h106 h111 h112 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s18515 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4900 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1117,Z7044,Z1117,Z1117⟩,(R Z2003 u47 47),(R u64 Z3267 64)⟩,⟨⟨(R u65 Z218 65),Z5113,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1338 u89 89) u122 122),(R Z7435 u16 16),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,(R u106 Z2284 106),Z3589⟩,⟨⟨(R u4 Z555 4),Z5521,(R u4 Z555 4),(R u4 Z555 4)⟩,Z1535,Z2649,(R Z3994 u78 78)⟩,⟨⟨Z899,(R Z5849 u112 112),Z899,Z899⟩,Z1815,(R u117 Z2847 117),Z4722⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4928 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,(R Z7190 u16 16),Z1151,Z1151⟩,Z2032,(R u64 (R u32 Z3284 32) 64)⟩,⟨⟨Z301,Z5213,Z301,Z301⟩,⟨(R u32 Z1395 32),(R Z7459 u16 16),(R u32 Z1395 32),(R u32 Z1395 32)⟩,Z2356,Z3722⟩,⟨⟨Z615,Z5584,Z615,Z615⟩,(R u32 Z1562 32),Z2718,(R Z4108 u79 79)⟩,⟨⟨Z969,(R Z6749 u16 16),Z969,Z969⟩,(R u68 Z1854 68),(R Z2909 u128 128),(R Z4768 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4991 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1179,(R Z7295 u16 16),Z1179,Z1179⟩,(R Z2081 u112 112),Z3415⟩,⟨⟨(R u68 Z366 68),Z5319,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1471,Z7692,Z1471,Z1471⟩,(R u111 Z2444 111),Z3791⟩,⟨⟨Z670,Z5707,Z670,Z670⟩,(R (R Z1600 u79 79) u96 96),Z2753,Z4302⟩,⟨⟨(R u68 Z1015 68),Z6794,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u117 Z1913 117),(R u123 (R u121 Z3037 121) 123),(R Z4796 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5047 u79 79),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1232 u96 96),(R Z7398 u16 16),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R Z2215 u47 47) u59 59),Z3500⟩,⟨⟨Z440,(R Z5402 u112 112),Z440,Z440⟩,(R u32 Z1504 32),Z2598,Z3878⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),Z5816,(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,(R u65 Z1689 65),(R u117 Z2788 117),Z4638⟩,⟨⟨Z1088,(R Z6917 u16 16),Z1088,Z1088⟩,Z1959,(R u57 (R u53 Z3116 53) 57),(R (R Z4869 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4904 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1121,(R Z7070 u16 16),Z1121,Z1121⟩,(R u111 Z2008 111),(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z242,(R Z5165 u112 112),Z242,Z242⟩,⟨Z1346,(R Z7440 u16 16),Z1346,Z1346⟩,(R Z2318 u47 47),Z3595⟩,⟨⟨(R u68 Z577 68),Z5538,(R u68 Z577 68),(R u68 Z577 68)⟩,(R (R Z1550 u78 78) u96 96),Z2695,(R Z4020 u78 78)⟩,⟨⟨Z914,Z5853,Z914,Z914⟩,(R u4 Z1825 4),(R u64 Z2877 64),(R (R Z4734 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4937 u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1157,(R Z7194 u16 16),Z1157,Z1157⟩,Z2052,Z3339⟩,⟨⟨(R Z329 u79 79),Z5234,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1424,(R Z7474 u16 16),Z1424,Z1424⟩,Z2363,Z3735⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5676,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,Z1566,(R u53 Z2729 53),Z4176⟩,⟨⟨(R u4 Z982 4),Z6775,(R u4 Z982 4),(R u4 Z982 4)⟩,(R u68 Z1863 68),(R u57 Z2928 57),(R Z4773 u78 78)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5001 u79 79),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u32 Z1184 32),(R Z7299 u16 16),(R u32 Z1184 32),(R u32 Z1184 32)⟩,(R u106 Z2175 106),Z3451⟩,⟨⟨(R u68 Z373 68),Z5338,(R u68 Z373 68),(R u68 Z373 68)⟩,Z1476,(R (R u111 (R Z2451 u79 79) 111) u112 112),Z3809⟩,⟨⟨(R Z676 u16 16),Z5748,(R Z676 u16 16),(R Z676 u16 16)⟩,(R (R Z1604 u79 79) u96 96),(R u53 Z2760 53),(R Z4342 u112 112)⟩,⟨⟨(R u53 Z1032 53),Z6820,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z1925,(R u123 (R u121 Z3041 121) 123),(R Z4810 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5054 u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),(R Z7411 u16 16),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u123 Z2223 123),Z3536⟩,⟨⟨(R u106 Z476 106),(R Z5481 u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,Z1510,(R (R Z2607 u113 113) u122 122),Z3883⟩,⟨⟨(R u1 Z814 1),(R Z5821 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1715,(R u53 Z2818 53),(R Z4658 u112 112)⟩,⟨⟨Z1101,(R Z6935 u16 16),Z1101,Z1101⟩,Z1964,Z3183,(R Z4875 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4914 u79 79) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1125,(R Z7076 u16 16),Z1125,Z1125⟩,(R u111 Z2012 111),(R u64 Z3275 64)⟩,⟨⟨Z251,(R Z5176 u112 112),Z251,Z251⟩,⟨(R Z1363 u59 59),(R Z7448 u16 16),(R Z1363 u59 59),(R Z1363 u59 59)⟩,(R u111 Z2323 111),Z3644⟩,⟨⟨(R u68 Z586 68),Z5563,(R u68 Z586 68),(R u68 Z586 68)⟩,(R u32 Z1554 32),Z2704,(R Z4030 u78 78)⟩,⟨⟨Z935,Z5870,Z935,Z935⟩,(R u4 Z1833 4),Z2895,(R (R Z4748 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4959 u79 79) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1164,(R Z7198 u16 16),Z1164,Z1164⟩,Z2062,Z3355⟩,⟨⟨(R u4 Z335 4),(R Z5295 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1442 u96 96),(R Z7484 u16 16),(R Z1442 u96 96),(R Z1442 u96 96)⟩,(R u106 Z2379 106),Z3741⟩,⟨⟨(R Z651 u79 79),(R Z5689 u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,Z1570,(R u53 Z2736 53),Z4198⟩,⟨⟨(R u68 Z999 68),(R Z6783 u16 16),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u53 Z1879 53),(R u57 Z2951 57),(R Z4779 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5032 u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1212,(R Z7303 u16 16),Z1212,Z1212⟩,(R (R u106 (R Z2185 u105 105) 106) u122 122),Z3463⟩,⟨⟨Z384,Z5362,Z384,Z384⟩,(R (R Z1496 u89 89) u125 125),(R u64 Z2468 64),Z3854⟩,⟨⟨Z719,(R Z5798 u112 112),Z719,Z719⟩,(R u32 Z1611 32),(R u117 Z2780 117),(R Z4394 u112 112)⟩,⟨⟨(R u117 Z1058 117),Z6827,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1942,(R u64 Z3071 64),(R Z4823 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5066 u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1310,(R Z7424 u16 16),Z1310,Z1310⟩,(R u123 (R u111 Z2234 111) 123),Z3543⟩,⟨⟨Z517,(R Z5491 u112 112),Z517,Z517⟩,(R u32 Z1514 32),Z2613,(R (R Z3976 u78 78) u79 79)⟩,⟨⟨Z864,Z5834,Z864,Z864⟩,Z1744,(R u53 Z2822 53),(R Z4666 u112 112)⟩,⟨⟨Z1105,(R Z6939 u16 16),Z1105,Z1105⟩,Z1969,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z4884 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4921 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1129,Z7098,Z1129,Z1129⟩,(R u111 Z2021 111),(R u64 (R u32 Z3279 32) 64)⟩,⟨⟨Z277,Z5190,Z277,Z277⟩,⟨(R u123 Z1374 123),(R Z7454 u16 16),(R u123 Z1374 123),(R u123 Z1374 123)⟩,Z2348,Z3690⟩,⟨⟨Z599,(R Z5571 u112 112),Z599,Z599⟩,(R u32 Z1558 32),Z2714,(R Z4044 u78 78)⟩,⟨⟨Z964,(R Z6716 u16 16),Z964,Z964⟩,(R u4 Z1838 4),Z2904,(R Z4764 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4972 u79 79) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1175,Z7238,Z1175,Z1175⟩,(R Z2077 u112 112),Z3376⟩,⟨⟨(R u4 Z347 4),Z5307,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1446 u96 96),Z7588,(R Z1446 u96 96),(R Z1446 u96 96)⟩,(R (R Z2398 u78 78) u112 112),Z3763⟩,⟨⟨Z660,Z5699,Z660,Z660⟩,Z1590,(R u117 Z2744 117),Z4250⟩,⟨⟨(R u68 Z1008 68),(R Z6787 u16 16),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u117 Z1905 117),(R u123 (R u121 Z3027 121) 123),(R Z4783 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z5039 u79 79) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1224,Z7353,Z1224,Z1224⟩,Z2189,Z3491⟩,⟨⟨(R u65 Z415 65),Z5394,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1500,(R u57 (R u53 Z2518 53) 57),Z3868⟩,⟨⟨(R (R Z730 u16 16) u47 47),Z5811,(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,(R u64 (R u32 Z1619 32) 64),(R u117 Z2784 117),Z4510⟩,⟨⟨(R u117 Z1067 117),(R Z6886 u16 16),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z1952,(R u123 Z3088 123),(R Z4845 u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5095 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1328,(R Z7429 u16 16),Z1328,Z1328⟩,(R Z2268 u42 42),Z3574⟩,⟨⟨(R Z544 u79 79),Z5505,(R Z544 u79 79),(R Z544 u79 79)⟩,Z1519,(R Z2639 u59 59),(R Z3986 u78 78)⟩,⟨⟨Z888,(R Z5845 u112 112),Z888,Z888⟩,Z1782,(R u117 Z2836 117),Z4690⟩,⟨⟨Z1113,(R Z6944 u16 16),Z1113,Z1113⟩,Z1974,(R u123 (R u111 Z3254 111) 123),(R (R Z4888 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4901 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1118,(R Z7053 u16 16),Z1118,Z1118⟩,Z2004,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨(R u65 Z219 65),(R Z5131 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z7437 u16 16),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,(R Z2293 u112 112),Z3591⟩,⟨⟨(R u4 Z561 4),(R Z5525 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1544,Z2666,(R Z3996 u78 78)⟩,⟨⟨Z908,(R Z5850 u112 112),Z908,Z908⟩,Z1816,(R u117 Z2848 117),Z4726⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4929 u79 79),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1153,(R Z7191 u16 16),Z1153,Z1153⟩,Z2033,Z3317⟩,⟨⟨Z304,(R Z5215 u112 112),Z304,Z304⟩,⟨Z1398,(R Z7462 u16 16),Z1398,Z1398⟩,Z2357,Z3727⟩,⟨⟨Z644,Z5585,Z644,Z644⟩,(R u32 Z1563 32),(R u53 Z2724 53),(R Z4110 u79 79)⟩,⟨⟨(R u4 Z976 4),Z6755,(R u4 Z976 4),(R u4 Z976 4)⟩,(R u68 Z1857 68),(R Z2910 u128 128),(R Z4769 u78 78)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4995 u79 79) u112 112),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1180,(R Z7296 u16 16),Z1180,Z1180⟩,(R Z2082 u112 112),Z3417⟩,⟨⟨(R u68 Z367 68),(R Z5320 u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,Z1472,(R (R u111 Z2448 111) u112 112),Z3801⟩,⟨⟨Z671,(R Z5734 u112 112),Z671,Z671⟩,(R Z1601 u96 96),(R u53 Z2755 53),Z4310⟩,⟨⟨(R u68 Z1016 68),Z6795,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u117 Z1914 117),(R u123 (R u121 Z3038 121) 123),(R Z4797 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5048 u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1233 u96 96),(R Z7401 u16 16),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u111 Z2220 111),Z3501⟩,⟨⟨(R Z462 u42 42),Z5416,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1506,Z2599,Z3879⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z5818 u112 112),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,(R u65 Z1698 65),(R u117 Z2789 117),Z4646⟩,⟨⟨Z1097,Z6919,Z1097,Z1097⟩,Z1961,(R u57 (R u53 Z3122 53) 57),(R Z4872 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4905 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1122,(R Z7071 u16 16),Z1122,Z1122⟩,Z2009,(R u64 Z3272 64)⟩,⟨⟨Z248,Z5168,Z248,Z248⟩,⟨Z1347,(R Z7442 u16 16),Z1347,Z1347⟩,(R Z2319 u47 47),Z3596⟩,⟨⟨(R u68 Z580 68),(R Z5552 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,(R Z1551 u78 78),Z2697,(R (R Z4022 u78 78) u112 112)⟩,⟨⟨Z915,Z5857,Z915,Z915⟩,(R u4 Z1827 4),(R u64 Z2879 64),(R (R Z4736 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4948 u79 79),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1158,(R Z7195 u16 16),Z1158,Z1158⟩,Z2055,Z3341⟩,⟨⟨Z330,(R Z5285 u112 112),Z330,Z330⟩,⟨Z1435,(R Z7475 u16 16),Z1435,Z1435⟩,Z2364,Z3737⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z5680 u112 112),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,Z1567,(R u53 Z2731 53),Z4178⟩,⟨⟨(R u4 Z984 4),(R Z6780 u16 16),(R u4 Z984 4),(R u4 Z984 4)⟩,(R u68 Z1864 68),(R (R u57 Z2929 57) u59 59),(R Z4775 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5008 u79 79),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u32 Z1191 32),(R Z7300 u16 16),(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u106 Z2177 106),Z3456⟩,⟨⟨(R u68 Z377 68),Z5352,(R u68 Z377 68),(R u68 Z377 68)⟩,Z1481,(R (R u111 (R Z2452 u79 79) 111) u112 112),Z3823⟩,⟨⟨(R Z678 u16 16),Z5750,(R Z678 u16 16),(R Z678 u16 16)⟩,(R u32 Z1607 32),(R u53 Z2761 53),Z4358⟩,⟨⟨(R u53 Z1038 53),Z6821,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z1935,Z3052,(R Z4812 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5056 u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1248 57),(R Z7412 u16 16),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2224,Z3538⟩,⟨⟨(R u106 Z482 106),Z5485,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u32 Z1511 32),(R (R Z2608 u113 113) u122 122),Z3884⟩,⟨⟨(R u65 Z840 65),(R Z5822 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1724,(R u53 Z2819 53),(R Z4660 u112 112)⟩,⟨⟨Z1102,(R Z6936 u16 16),Z1102,Z1102⟩,Z1965,Z3204,(R (R Z4876 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4917 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1126,(R Z7077 u16 16),Z1126,Z1126⟩,Z2013,(R u64 Z3276 64)⟩,⟨⟨Z254,(R Z5177 u112 112),Z254,Z254⟩,⟨(R Z1364 u59 59),(R Z7449 u16 16),(R Z1364 u59 59),(R Z1364 u59 59)⟩,(R u111 Z2325 111),Z3671⟩,⟨⟨(R u68 Z587 68),(R Z5568 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,(R u32 Z1555 32),Z2709,(R Z4032 u78 78)⟩,⟨⟨Z938,Z5871,Z938,Z938⟩,(R u4 Z1834 4),Z2897,(R (R Z4750 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4963 u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1165,(R Z7200 u16 16),Z1165,Z1165⟩,Z2066,Z3372⟩,⟨⟨(R u4 Z340 4),(R Z5296 u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1443 u96 96),Z7490,(R Z1443 u96 96),(R Z1443 u96 96)⟩,(R u106 Z2380 106),Z3743⟩,⟨⟨Z657,(R Z5690 u112 112),Z657,Z657⟩,Z1571,(R u117 Z2737 117),(R Z4226 u112 112)⟩,⟨⟨(R u68 Z1002 68),(R Z6784 u16 16),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u53 Z1885 53),(R u57 Z2953 57),(R Z4780 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5033 u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1215,(R Z7305 u16 16),Z1215,Z1215⟩,(R (R u106 (R Z2186 u105 105) 106) u122 122),Z3465⟩,⟨⟨Z387,(R Z5366 u112 112),Z387,Z387⟩,(R Z1497 u125 125),(R u64 Z2471 64),Z3860⟩,⟨⟨Z722,(R Z5799 u112 112),Z722,Z722⟩,(R u64 (R u32 Z1613 32) 64),(R u117 Z2781 117),Z4410⟩,⟨⟨(R u117 Z1059 117),Z6835,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1948,(R Z3076 u59 59),(R Z4824 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5072,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1311,(R Z7425 u16 16),Z1311,Z1311⟩,Z2242,Z3550⟩,⟨⟨(R Z540 u79 79),(R Z5492 u112 112),(R Z540 u79 79),(R Z540 u79 79)⟩,(R u32 Z1515 32),Z2623,(R Z3980 u78 78)⟩,⟨⟨Z882,Z5835,Z882,Z882⟩,Z1750,(R u117 Z2833 117),(R Z4668 u112 112)⟩,⟨⟨Z1107,(R Z6940 u16 16),Z1107,Z1107⟩,Z1970,(R (R Z3208 u125 125) u128 128),(R (R Z4885 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4922 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1134,(R Z7173 u16 16),Z1134,Z1134⟩,(R u111 Z2023 111),(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨(R Z279 u78 78),Z5191,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u123 Z1377 123),(R Z7455 u16 16),(R u123 Z1377 123),(R u123 Z1377 123)⟩,Z2350,Z3691⟩,⟨⟨Z602,Z5581,Z602,Z602⟩,(R u32 Z1559 32),Z2715,(R Z4046 u78 78)⟩,⟨⟨Z966,Z6718,Z966,Z966⟩,(R u68 Z1848 68),(R Z2906 u128 128),(R Z4765 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4975 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1176,Z7239,Z1176,Z1176⟩,(R Z2078 u112 112),Z3378⟩,⟨⟨(R u4 Z353 4),Z5309,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1447,Z7634,Z1447,Z1447⟩,(R u111 Z2438 111),Z3780⟩,⟨⟨Z661,Z5702,Z661,Z661⟩,Z1592,(R u117 Z2745 117),Z4254⟩,⟨⟨(R u68 Z1010 68),(R Z6788 u16 16),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R u117 Z1907 117),(R u123 (R u121 Z3028 121) 123),(R Z4785 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z5040 u79 79) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1229 u96 96),Z7362,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2198,Z3493⟩,⟨⟨(R u65 Z418 65),(R Z5399 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u32 Z1501 32),Z2560,Z3873⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z5812,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,(R u64 (R u32 Z1621 32) 64),(R u117 Z2785 117),(R Z4594 u112 112)⟩,⟨⟨(R u117 Z1069 117),Z6888,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z1954,Z3098,(R Z4846 u78 78)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5100,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1331,(R Z7430 u16 16),Z1331,Z1331⟩,(R u106 Z2271 106),Z3575⟩,⟨⟨(R Z545 u79 79),Z5506,(R Z545 u79 79),(R Z545 u79 79)⟩,Z1520,Z2645,(R Z3988 u78 78)⟩,⟨⟨Z890,(R Z5846 u112 112),Z890,Z890⟩,Z1787,(R u117 Z2843 117),Z4716⟩,⟨⟨Z1114,Z6976,Z1114,Z1114⟩,Z1975,(R u123 (R u111 Z3256 111) 123),(R Z4895 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4902 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1119,Z7059,Z1119,Z1119⟩,(R u111 Z2005 111),(R u64 Z3269 64)⟩,⟨⟨Z225,(R Z5158 u112 112),Z225,Z225⟩,⟨(R Z1340 u122 122),(R Z7438 u16 16),(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2295,Z3593⟩,⟨⟨(R u4 Z566 4),Z5528,(R u4 Z566 4),(R u4 Z566 4)⟩,(R (R Z1547 u78 78) u96 96),Z2669,(R Z4008 u78 78)⟩,⟨⟨Z911,(R Z5851 u112 112),Z911,Z911⟩,Z1818,Z2859,Z4730⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4930 u79 79) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1155,(R Z7192 u16 16),Z1155,Z1155⟩,Z2038,Z3331⟩,⟨⟨Z317,Z5219,Z317,Z317⟩,⟨(R u32 Z1401 32),(R Z7464 u16 16),(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2358,Z3729⟩,⟨⟨Z645,Z5586,Z645,Z645⟩,Z1564,(R u53 Z2725 53),Z4124⟩,⟨⟨(R u4 Z978 4),(R Z6764 u16 16),(R u4 Z978 4),(R u4 Z978 4)⟩,(R u68 Z1860 68),(R Z2911 u128 128),(R Z4770 u78 78)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4998 u79 79),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1181,(R Z7297 u16 16),Z1181,Z1181⟩,(R u57 Z2095 57),Z3418⟩,⟨⟨(R u68 Z371 68),Z5326,(R u68 Z371 68),(R u68 Z371 68)⟩,Z1473,(R (R u111 (R Z2449 u79 79) 111) u112 112),Z3803⟩,⟨⟨Z672,(R Z5735 u112 112),Z672,Z672⟩,(R (R Z1602 u79 79) u96 96),(R u53 Z2758 53),Z4314⟩,⟨⟨Z1023,Z6802,Z1023,Z1023⟩,(R u117 Z1917 117),(R u123 (R u121 Z3039 121) 123),(R Z4798 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5051 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1234 u96 96),(R Z7402 u16 16),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u123 (R u111 Z2221 111) 123),Z3527⟩,⟨⟨(R Z466 u42 42),(R Z5424 u112 112),(R Z466 u42 42),(R Z466 u42 42)⟩,Z1508,Z2602,Z3881⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5819 u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,(R (R Z1706 u105 105) u113 113),(R u53 Z2809 53),(R Z4650 u112 112)⟩,⟨⟨Z1098,Z6923,Z1098,Z1098⟩,Z1962,(R u57 (R u53 Z3123 53) 57),(R Z4873 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4906 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1123,(R Z7072 u16 16),Z1123,Z1123⟩,Z2010,(R u64 (R u32 Z3273 32) 64)⟩,⟨⟨Z249,(R Z5174 u112 112),Z249,Z249⟩,⟨Z1349,(R Z7444 u16 16),Z1349,Z1349⟩,Z2320,Z3620⟩,⟨⟨(R u68 Z581 68),Z5555,(R u68 Z581 68),(R u68 Z581 68)⟩,(R (R Z1552 u78 78) u96 96),Z2699,(R (R Z4024 u78 78) u112 112)⟩,⟨⟨Z916,Z5866,Z916,Z916⟩,(R u4 Z1828 4),Z2891,(R (R (R Z4744 u78 78) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4949 u79 79),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1161,(R Z7196 u16 16),Z1161,Z1161⟩,Z2059,Z3351⟩,⟨⟨(R Z332 u79 79),Z5288,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1436,(R Z7477 u16 16),Z1436,Z1436⟩,Z2368,Z3738⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5683,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,Z1568,(R u53 Z2732 53),Z4186⟩,⟨⟨(R u4 Z986 4),(R Z6781 u16 16),(R u4 Z986 4),(R u4 Z986 4)⟩,Z1871,(R u57 Z2947 57),(R Z4776 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5026 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1197 32),(R Z7301 u16 16),(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u106 Z2180 106),Z3458⟩,⟨⟨(R u68 Z378 68),(R Z5356 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1487,Z2465,Z3830⟩,⟨⟨Z716,(R Z5789 u112 112),Z716,Z716⟩,(R u32 Z1608 32),(R u53 Z2762 53),Z4362⟩,⟨⟨(R u117 Z1053 117),Z6823,(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z1937,(R u64 Z3069 64),(R (R Z4819 u78 78) u112 112)⟩⟩,⟨⟨⟨Z175,Z5057,Z175,Z175⟩,⟨Z1288,(R Z7414 u16 16),Z1288,Z1288⟩,(R u123 (R u111 Z2232 111) 123),Z3540⟩,⟨⟨(R Z487 u78 78),(R Z5488 u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,(R u32 Z1512 32),(R (R Z2610 u113 113) u122 122),Z3885⟩,⟨⟨(R u65 Z843 65),Z5829,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1734 u42 42),(R u53 Z2820 53),(R Z4662 u112 112)⟩,⟨⟨Z1103,(R Z6937 u16 16),Z1103,Z1103⟩,Z1966,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4880 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4918 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1127,(R Z7078 u16 16),Z1127,Z1127⟩,(R u111 Z2014 111),(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨(R Z275 u78 78),Z5187,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1366 u59 59),(R Z7451 u16 16),(R Z1366 u59 59),(R Z1366 u59 59)⟩,(R u111 Z2336 111),Z3675⟩,⟨⟨(R u68 Z589 68),(R Z5569 u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,(R u32 Z1556 32),Z2710,(R Z4036 u78 78)⟩,⟨⟨Z940,Z5872,Z940,Z940⟩,(R u4 Z1836 4),Z2898,(R Z4754 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4964 u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1167,Z7217,Z1167,Z1167⟩,Z2068,Z3373⟩,⟨⟨(R u4 Z341 4),(R Z5297 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1444,Z7515,Z1444,Z1444⟩,Z2382,Z3756⟩,⟨⟨Z658,(R Z5691 u112 112),Z658,Z658⟩,Z1572,(R u117 Z2740 117),Z4230⟩,⟨⟨(R u68 Z1004 68),(R Z6785 u16 16),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u117 Z1900 117),(R u57 Z2955 57),(R Z4781 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5035 u79 79),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1218,Z7323,Z1218,Z1218⟩,(R (R u106 (R Z2187 u105 105) 106) u122 122),Z3467⟩,⟨⟨(R u1 Z389 1),Z5369,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1498 u89 89) u125 125),(R (R Z2476 u16 16) u47 47),Z3861⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z5800 u112 112),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,(R u64 (R u32 Z1615 32) 64),(R u117 Z2782 117),Z4418⟩,⟨⟨(R u117 Z1062 117),Z6844,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z1949,(R u123 Z3086 123),(R Z4825 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5074,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1325,(R Z7427 u16 16),Z1325,Z1325⟩,Z2248,Z3566⟩,⟨⟨(R Z541 u79 79),(R Z5493 u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,(R u32 Z1516 32),(R Z2634 u59 59),(R Z3982 u78 78)⟩,⟨⟨Z885,(R Z5840 u112 112),Z885,Z885⟩,(R u106 Z1755 106),(R u117 Z2834 117),(R Z4670 u112 112)⟩,⟨⟨Z1108,(R Z6941 u16 16),Z1108,Z1108⟩,Z1971,Z3211,(R (R Z4886 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4923 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1135,(R Z7188 u16 16),Z1135,Z1135⟩,Z2026,(R u64 (R u32 Z3282 32) 64)⟩,⟨⟨(R Z280 u78 78),Z5192,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1388 u89 89),(R Z7456 u16 16),(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z2351,Z3719⟩,⟨⟨Z603,Z5582,Z603,Z603⟩,(R u32 Z1560 32),Z2716,(R Z4048 u78 78)⟩,⟨⟨Z967,Z6722,Z967,Z967⟩,(R u68 Z1851 68),(R Z2907 u128 128),(R Z4766 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4976 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1177,Z7248,Z1177,Z1177⟩,Z2079,Z3382⟩,⟨⟨(R u68 Z361 68),Z5310,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1469,Z7643,Z1469,Z1469⟩,(R u111 Z2439 111),Z3786⟩,⟨⟨Z662,Z5704,Z662,Z662⟩,Z1594,(R u117 Z2751 117),(R Z4286 u112 112)⟩,⟨⟨(R u68 Z1012 68),(R Z6789 u16 16),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R u117 Z1909 117),(R u123 (R u121 Z3029 121) 123),(R (R Z4792 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5041 u79 79) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1230 u96 96),Z7364,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R (R Z2210 u47 47) u59 59),Z3495⟩,⟨⟨(R u65 Z424 65),(R Z5400 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u32 Z1502 32),Z2576,Z3875⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z5813,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,(R u64 (R u32 Z1624 32) 64),(R u117 Z2786 117),Z4618⟩,⟨⟨Z1070,Z6892,Z1070,Z1070⟩,Z1955,(R (R Z3104 u122 122) u128 128),(R Z4847 u78 78)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z5108 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z7432 u16 16),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,(R u106 Z2272 106),Z3577⟩,⟨⟨(R u4 Z548 4),Z5507,(R u4 Z548 4),(R u4 Z548 4)⟩,Z1531,(R u123 Z2647 123),(R Z3990 u78 78)⟩,⟨⟨Z895,(R Z5847 u112 112),Z895,Z895⟩,Z1813,(R u117 Z2844 117),Z4718⟩,⟨⟨Z1115,Z6992,Z1115,Z1115⟩,Z1977,(R u111 Z3257 111),(R Z4898 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4903 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1120,(R Z7069 u16 16),Z1120,Z1120⟩,Z2007,(R u64 Z3270 64)⟩,⟨⟨Z228,Z5161,Z228,Z228⟩,⟨Z1341,(R Z7439 u16 16),Z1341,Z1341⟩,(R Z2316 u47 47),Z3594⟩,⟨⟨(R u68 Z574 68),(R Z5535 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,(R (R Z1549 u78 78) u96 96),Z2693,(R Z4016 u78 78)⟩,⟨⟨Z913,(R Z5852 u112 112),Z913,Z913⟩,(R u4 Z1822 4),(R u64 Z2876 64),Z4732⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4934 u79 79),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1156,(R Z7193 u16 16),Z1156,Z1156⟩,Z2044,Z3337⟩,⟨⟨(R Z328 u79 79),(R Z5228 u112 112),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u32 Z1407 32),(R Z7470 u16 16),(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2362,Z3733⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5659,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,Z1565,(R u53 Z2728 53),(R Z4162 u112 112)⟩,⟨⟨(R u4 Z980 4),Z6770,(R u4 Z980 4),(R u4 Z980 4)⟩,(R u68 Z1862 68),(R u57 Z2917 57),(R Z4772 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4999 u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1182,(R Z7298 u16 16),Z1182,Z1182⟩,(R u106 Z2173 106),Z3422⟩,⟨⟨(R u68 Z372 68),(R Z5333 u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,Z1475,(R (R u111 (R Z2450 u79 79) 111) u112 112),Z3806⟩,⟨⟨(R Z674 u16 16),(R Z5736 u112 112),(R Z674 u16 16),(R Z674 u16 16)⟩,(R (R Z1603 u79 79) u96 96),(R u53 Z2759 53),Z4338⟩,⟨⟨(R u53 Z1027 53),Z6809,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z1924,(R u123 (R u121 Z3040 121) 123),(R (R Z4806 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5053 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1239 57),(R Z7407 u16 16),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u111 Z2222 111),Z3531⟩,⟨⟨Z469,Z5430,Z469,Z469⟩,Z1509,Z2605,Z3882⟩,⟨⟨Z811,(R Z5820 u112 112),Z811,Z811⟩,Z1712,(R u53 Z2817 53),(R Z4657 u112 112)⟩,⟨⟨Z1100,(R Z6934 u16 16),Z1100,Z1100⟩,Z1963,Z3158,(R Z4874 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4912 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1124,(R Z7073 u16 16),Z1124,Z1124⟩,(R u111 Z2011 111),(R u64 (R u32 Z3274 32) 64)⟩,⟨⟨Z250,(R Z5175 u112 112),Z250,Z250⟩,⟨Z1358,(R Z7447 u16 16),Z1358,Z1358⟩,(R Z2321 u47 47),Z3633⟩,⟨⟨(R u68 Z583 68),(R Z5559 u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,Z1553,Z2703,(R Z4026 u78 78)⟩,⟨⟨Z917,Z5869,Z917,Z917⟩,(R u4 Z1831 4),Z2892,(R (R Z4746 u78 78) u79 79)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4952 u79 79),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1163,(R Z7197 u16 16),Z1163,Z1163⟩,Z2060,Z3353⟩,⟨⟨(R Z333 u79 79),(R Z5294 u112 112),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1441 u96 96),(R Z7479 u16 16),(R Z1441 u96 96),(R Z1441 u96 96)⟩,(R Z2369 u42 42),Z3739⟩,⟨⟨(R Z650 u78 78),Z5685,(R Z650 u78 78),(R Z650 u78 78)⟩,Z1569,(R u53 Z2735 53),Z4190⟩,⟨⟨(R u4 Z987 4),(R Z6782 u16 16),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u53 Z1874 53),(R u57 Z2950 57),(R (R Z4777 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5029 u79 79) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1205,(R Z7302 u16 16),Z1205,Z1205⟩,(R (R u106 (R Z2183 u105 105) 106) u122 122),Z3462⟩,⟨⟨(R u68 Z379 68),Z5359,(R u68 Z379 68),(R u68 Z379 68)⟩,(R (R Z1495 u89 89) u125 125),(R u64 Z2466 64),Z3837⟩,⟨⟨Z717,(R Z5796 u112 112),Z717,Z717⟩,(R u64 (R u32 Z1610 32) 64),(R u53 Z2763 53),Z4366⟩,⟨⟨(R u117 Z1056 117),Z6825,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z1939,(R u64 Z3070 64),(R Z4822 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5065,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1302,(R Z7423 u16 16),Z1302,Z1302⟩,(R u111 Z2233 111),Z3542⟩,⟨⟨Z512,(R Z5490 u112 112),Z512,Z512⟩,(R u32 Z1513 32),(R (R Z2611 u113 113) u122 122),Z3886⟩,⟨⟨(R u65 Z849 65),Z5832,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u106 Z1743 106),(R u53 Z2821 53),(R Z4664 u112 112)⟩,⟨⟨Z1104,(R Z6938 u16 16),Z1104,Z1104⟩,Z1968,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4882 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4920 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1128,(R Z7080 u16 16),Z1128,Z1128⟩,(R u111 Z2018 111),(R u64 Z3278 64)⟩,⟨⟨(R Z276 u78 78),Z5189,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1367 u59 59),(R Z7453 u16 16),(R Z1367 u59 59),(R Z1367 u59 59)⟩,(R (R Z2346 u105 105) u125 125),Z3684⟩,⟨⟨(R u68 Z592 68),(R Z5570 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,(R u32 Z1557 32),Z2713,(R Z4040 u78 78)⟩,⟨⟨Z941,(R Z6233 u16 16),Z941,Z941⟩,(R u4 Z1837 4),Z2901,(R (R Z4761 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4965 u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1169,Z7220,Z1169,Z1169⟩,Z2072,Z3375⟩,⟨⟨(R u4 Z346 4),Z5299,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1445 u96 96),Z7578,(R Z1445 u96 96),(R Z1445 u96 96)⟩,(R u106 Z2391 106),Z3758⟩,⟨⟨Z659,(R Z5692 u112 112),Z659,Z659⟩,Z1573,(R u117 Z2741 117),Z4240⟩,⟨⟨(R u68 Z1006 68),(R Z6786 u16 16),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u117 Z1903 117),(R u123 (R u121 Z3026 121) 123),(R Z4782 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z5038 u79 79) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1221,Z7343,Z1221,Z1221⟩,(R (R u106 Z2188 106) u122 122),Z3488⟩,⟨⟨(R u1 Z398 1),(R Z5390 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1499 u89 89) u125 125),(R u57 (R u53 Z2512 53) 57),Z3866⟩,⟨⟨(R (R Z729 u16 16) u47 47),(R Z5801 u112 112),(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,(R u32 Z1617 32),(R u117 Z2783 117),(R Z4486 u112 112)⟩,⟨⟨(R u117 Z1064 117),Z6852,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1951,(R u123 Z3087 123),(R (R Z4842 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z5084,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1326,(R Z7428 u16 16),Z1326,Z1326⟩,(R Z2264 u42 42),Z3568⟩,⟨⟨Z543,Z5503,Z543,Z543⟩,Z1517,(R Z2635 u59 59),(R Z3984 u78 78)⟩,⟨⟨Z887,(R Z5844 u112 112),Z887,Z887⟩,Z1761,(R u117 Z2835 117),(R Z4672 u112 112)⟩,⟨⟨Z1110,(R Z6942 u16 16),Z1110,Z1110⟩,Z1973,(R (R Z3237 u47 47) u59 59),(R (R Z4887 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4925 u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1137,(R Z7189 u16 16),Z1137,Z1137⟩,Z2030,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨Z281,Z5204,Z281,Z281⟩,⟨Z1394,(R Z7457 u16 16),Z1394,Z1394⟩,Z2352,Z3721⟩,⟨⟨Z609,Z5583,Z609,Z609⟩,(R u32 Z1561 32),Z2717,(R (R Z4094 u79 79) u112 112)⟩,⟨⟨Z968,(R Z6733 u16 16),Z968,Z968⟩,(R u68 Z1853 68),Z2908,(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4978 u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1178,(R Z7294 u16 16),Z1178,Z1178⟩,(R Z2080 u112 112),Z3412⟩,⟨⟨(R u68 Z365 68),Z5311,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1470,Z7688,Z1470,Z1470⟩,(R u111 Z2441 111),Z3789⟩,⟨⟨Z669,Z5705,Z669,Z669⟩,Z1597,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4290⟩,⟨⟨(R u68 Z1013 68),(R Z6791 u16 16),(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R u117 Z1911 117),(R u123 (R u121 Z3036 121) 123),(R Z4795 u78 78)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5043 u79 79),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1231,Z7388,Z1231,Z1231⟩,(R (R Z2212 u47 47) u59 59),Z3498⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z5401 u112 112),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u32 Z1503 32),Z2582,Z3876⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),Z5814,(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,(R u1 Z1663 1),(R u117 Z2787 117),(R Z4622 u112 112)⟩,⟨⟨Z1076,(R Z6902 u16 16),Z1076,Z1076⟩,Z1957,(R u57 (R u53 Z3110 53) 57),(R Z4854 u78 78)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5111,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z7434 u16 16),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,(R u106 Z2282 106),Z3578⟩,⟨⟨(R u4 Z554 4),Z5508,(R u4 Z554 4),(R u4 Z554 4)⟩,Z1533,(R u123 Z2648 123),(R Z3992 u78 78)⟩,⟨⟨Z897,(R Z5848 u112 112),Z897,Z897⟩,Z1814,(R u117 Z2846 117),Z4720⟩,⟨⟨Z1116,(R Z7038 u16 16),Z1116,Z1116⟩,Z1984,(R u64 Z3265 64),(R Z4899 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18515 ok18515)
