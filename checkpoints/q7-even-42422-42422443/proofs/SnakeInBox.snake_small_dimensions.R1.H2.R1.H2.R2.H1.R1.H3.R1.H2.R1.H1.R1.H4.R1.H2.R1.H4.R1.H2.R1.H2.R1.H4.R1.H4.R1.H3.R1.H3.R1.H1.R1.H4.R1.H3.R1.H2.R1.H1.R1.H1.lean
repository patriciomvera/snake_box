import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s35151 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178801) (lf 8117540273311982485564) (lf 90117)) (node (lf 87971601793166) (lf 1008900880973791260) (lf 87971601793166) (lf 87971601793166)) (node (lf 14161600707) (lf 138550948364346) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 16846225512) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1646737) (lf 3539307) (lf 1646737) (lf 1646737)) (node (lf 3825606697) (lf 1135043453861691420) (lf 3825606697) (lf 3825606697)) (node (lf 51132727140421) (lf 125359358771296) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177901) (lf 720654009865863182) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879456911) (lf 10603446277) (lf 11879456911) (lf 11879456911)) (node (lf 34637904994347) (lf 8855274919476792344620) (lf 34637904994347) (lf 34637904994347)) (node (lf 1098999269854691524) (lf 1044959917650018318) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8121131109) (lf 1044916484390387732) (lf 8121131109) (lf 8121131109))) (node (node (lf 7969822190145161576596) (lf 13825064967) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 135252279607446) (lf 9298194936729743179822) (lf 135252279607446) (lf 135252279607446)) (node (lf 6510207007) (lf 1022435873675477028) (lf 6510207007) (lf 6510207007)) (node (lf 9335178535360133824700) (lf 118757993938976) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1204359) (lf 3522875) (lf 120959567364166) (lf 1204359)) (node (lf 15100813457) (lf 139646432870428) (lf 15100813457) (lf 15100813457)) (node (lf 56630151028807) (lf 126457528238156) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789404841) (lf 5903633720499123699724) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476885643) (lf 3473785) (lf 11476885643) (lf 11476885643)) (node (lf 3959808043) (lf 10603626526) (lf 3959808043) (lf 3959808043)) (node (lf 1062970472097415308) (lf 139654083887216) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523735087) (lf 103363622961166) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013723795) (lf 1080958477495304236) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 119311441748167) (lf 15234924564) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 96767089967126) (lf 8523800663) (lf 8523800663))) (node (node (lf 51129505521691) (lf 1117010364258517078) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638710399027) (lf 1035941170838618164) (lf 34638710399027) (lf 34638710399027)) (node (lf 53332555800609) (lf 1022438073504071728) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178765) (lf 107763145932836) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1351813) (lf 3457357) (lf 1351813) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 13825064988) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466154191170060422) (lf 117661569302606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909421) (lf 90169349013516) (lf 909421) (lf 909421))) (node (node (lf 1171471) (lf 113258757996549) (lf 1171471) (lf 1171471)) (node (lf 33538393350157) (lf 117658348077086) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750412365) (lf 9372063007504822370404) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510795824) (lf 6936669407425293664276) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84023517438318590189256710) (lf 117656670355508) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879686289) (lf 1135002771930906670) (lf 11879686289) (lf 11879686289)) (node (lf 103972048137830297584074776) (lf 1022408385213284378) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164280) (lf 8117360110635189665818) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51131384569869) (lf 1035953267681312868) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 1135030259721961524) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 124807186874428) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 101166881374256) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598033) (lf 3318163) (lf 598033) (lf 598033)) (node (lf 11745435815) (lf 16912449564) (lf 11745435815) (lf 11745435815)) (node (lf 15638012103) (lf 9371981930616901648462) (lf 15638012103) (lf 15638012103)) (node (lf 2056395) (lf 120955675049996) (lf 2056395) (lf 2056395))) (node (node (lf 7600842263877932630150) (lf 1089564) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318390243469) (lf 9150611968144450551838) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 1022435872064864268) (lf 1728659) (lf 1728659)) (node (lf 2007267) (lf 90169885884436) (lf 2007267) (lf 2007267))) (node (node (lf 2214797333) (lf 1008908580038639674) (lf 2214797333) (lf 2214797333)) (node (lf 31339638464533) (lf 8855401021365870575662) (lf 31339638464533) (lf 31339638464533)) (node (lf 9150593986187843141784) (lf 1022425977802244128) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1007675) (lf 120956614574106) (lf 1007675) (lf 1007675))) (node (node (lf 34636696870935) (lf 1135043454465704056) (lf 34636696870935) (lf 34636696870935)) (node (lf 1432179320012783646) (lf 8412634134196832010298) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 108203214782563847118798918) (lf 15235334214) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326241) (lf 846777890384609336) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155655) (lf 3424565) (lf 13288128574) (lf 155655)) (node (lf 53328528793629) (lf 1144008871808172060) (lf 53328528793629) (lf 53328528793629)) (node (lf 11953832472922519257092) (lf 9298167921729048674362) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642341) (lf 8117206980551277395980) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7379454317793767374980) (lf 3441009) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879653543) (lf 6862963501421172195358) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947084) (lf 138553498501216) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484301) (lf 8560027918612425900046) (lf 16980484301) (lf 16980484301))) (node (node (lf 792721505079378060) (lf 1008893184392282117) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 34637770711055) (lf 7896125292435443646508) (lf 34637770711055) (lf 34637770711055)) (node (lf 1098999269451923604) (lf 1022401787740766228) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7852564533) (lf 127553281785876) (lf 7852564533) (lf 7852564533))) (node (node (lf 10404224882845061103626) (lf 1026933973798649934) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 66524279119897) (lf 12482723892) (lf 66524279119897) (lf 66524279119897)) (node (lf 8523538463) (lf 16845668388) (lf 8523538463) (lf 8523538463)) (node (lf 140204511772910) (lf 6789194542823244169252) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1597579) (lf 3547567) (lf 15570108496) (lf 1597579)) (node (lf 11208532131) (lf 1080966172666970140) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 139651667968076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388489) (lf 6936669403027247153164) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550774955) (lf 8855274911780210950174) (lf 12550774955) (lf 12550774955)) (node (lf 5436465223) (lf 8486529217773582450784) (lf 5436465223) (lf 5436465223)) (node (lf 16175194319) (lf 108861181181966) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 837765197128482862) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 138550008840236) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804250415255) (lf 1022407285433204758) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130775) (lf 10066984982) (lf 16712130775) (lf 16712130775))) (node (node (lf 33537051025421) (lf 15436128358) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178115550791936065562) (lf 1080981565829988404) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101296856) (lf 11812167728) (lf 15101296856) (lf 15101296856)) (node (lf 3326221) (lf 120957285662756) (lf 3326221) (lf 3326221)))) (node (node (node (lf 188423) (lf 3260753) (lf 188423) (lf 188423)) (node (lf 125905692598437) (lf 1080977167783411740) (lf 125905692598437) (lf 125905692598437)) (node (lf 4899528773) (lf 9298122896727891165262) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 96766418878476) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81605370723237347941498886) (lf 138547391594503) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 90673421238059478307651620) (lf 123155906297886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750395977) (lf 9372063008604333998182) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507124990128) (lf 84672327663636) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10671562903) (lf 125351036878855) (lf 10671562903) (lf 10671562903)) (node (lf 16174686353) (lf 8855274920576303972398) (lf 16174686353) (lf 16174686353)) (node (lf 16711885015) (lf 124804905025562) (lf 16711885015) (lf 16711885015)) (node (lf 136905775325369) (lf 846761397710192666) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1302559) (lf 1117018059967332359) (lf 1302559) (lf 1302559)) (node (lf 68723570810925) (lf 1117018059967332404) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076771388835266596) (lf 12617277500) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 882802289357127728) (lf 3277079) (lf 3277079)))) (node (node (node (lf 79791760605869320014184452) (lf 3391845) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 127005338427555) (lf 1080987063388209180) (lf 127005338427555) (lf 127005338427555)) (node (lf 1044953874296258756) (lf 125358687682646) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7584194661) (lf 8559955861018387841038) (lf 7584194661) (lf 7584194661))) (node (node (lf 1140973581) (lf 125353251864604) (lf 1140973581) (lf 1140973581)) (node (lf 130304007577741) (lf 9150368781461153497132) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564352197) (lf 15234859020) (lf 14564352197) (lf 14564352197)) (node (lf 2023651) (lf 828743700665794580) (lf 2023651) (lf 2023651))) (node (node (lf 5972959257) (lf 1116994971095728186) (lf 5972959257) (lf 5972959257)) (node (lf 93091568025198314593337364) (lf 125356003328046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725987057693) (lf 1044959918857977888) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 792721500716531744) (lf 2072701) (lf 2072701))) (node (node (lf 4228112411) (lf 86864908501020) (lf 4228112411) (lf 4228112411)) (node (lf 12416589985) (lf 8265069188806141919290) (lf 12416589985) (lf 12416589985)) (node (lf 131407277777063) (lf 127558583386192) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260709) (lf 12348686392) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 548875) (lf 3227961) (lf 15570108478) (lf 548875)) (node (lf 10625756950164884652048) (lf 1135002771930857500) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13758931139) (lf 9372080998813587701818) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642281) (lf 6051198665889813790732) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812062219) (lf 3359091) (lf 1812062219) (lf 1812062219)) (node (lf 12416524453) (lf 7895990176750040891422) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 136354743648356) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 91268994875406) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 837764097616855084) (lf 1812127763) (lf 1812127763)) (node (lf 96218744414351) (lf 9371864818334892130348) (lf 96218744414351) (lf 96218744414351)) (node (lf 48934106587207) (lf 1022418280415428628) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 84672461881366) (lf 16980549861) (lf 16980549861))) (node (node (lf 86871821664394) (lf 14362386518) (lf 86871821664394) (lf 86871821664394)) (node (lf 11511308765289616048152) (lf 1135009369000722484) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1843297) (lf 124805710479398) (lf 1843297) (lf 1843297)) (node (lf 3416479) (lf 828752495550857252) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 927853678659469340) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 9371954907919625748556) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803273) (lf 84671790792716) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81000834017453136398098436) (lf 3506557) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11745452171) (lf 8265060166213724373022) (lf 11745452171) (lf 11745452171)) (node (lf 113813078204559) (lf 9298194964217533874272) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 127552879132686) (lf 16040911023) (lf 16040911023))) (node (node (lf 83417800140907063963435012) (lf 11678031918) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914660876304) (lf 9298185928430976794668) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 972895731106496662) (lf 124804636737558) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2089207) (lf 6936696432321592819738) (lf 2089207) (lf 2089207))) (node (node (lf 33537319477269) (lf 17046741118) (lf 33537319477269) (lf 33537319477269)) (node (lf 1126003273486450842) (lf 15301640244) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101264032) (lf 124806918438968) (lf 15101264032) (lf 15101264032)) (node (lf 3260687) (lf 96768163708966) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237127) (lf 3227993) (lf 1237127) (lf 1237127)) (node (lf 1026915284114751620) (lf 14362001436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436416069) (lf 131955220676686) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 103363488743436) (lf 1941707) (lf 1941707))) (node (node (lf 113810124972175) (lf 3489890309) (lf 113810124972175) (lf 113810124972175)) (node (lf 90673421238059478307602444) (lf 136350046027806) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 62128917192777) (lf 1022399588180606988) (lf 62128917192777) (lf 62128917192777)) (node (lf 958515) (lf 6936696429023057936404) (lf 958515) (lf 958515))) (node (node (lf 14429642899) (lf 136348368306228) (lf 14429642899) (lf 14429642899)) (node (lf 1532083) (lf 8265060175009817395246) (lf 1532083) (lf 1532083)) (node (lf 136903762043033) (lf 1022435873004388378) (lf 136903762043033) (lf 136903762043033)) (node (lf 1121531563521933528) (lf 990876586591371290) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2214846491) (lf 1117019159478976517) (lf 2214846491) (lf 2214846491)) (node (lf 16980091067) (lf 1117024657037197364) (lf 16980091067) (lf 16980091067)) (node (lf 130307497435301) (lf 127558583386174) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195163) (lf 8560181059691454447664) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1384583) (lf 3359079) (lf 1384583) (lf 1384583)) (node (lf 1384489) (lf 1035953265466703900) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 138552827412566) (lf 13758980291) (lf 13758980291)) (node (lf 8389501029) (lf 675618013592076302) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731789) (lf 136348368306204) (lf 2214731789) (lf 2214731789)) (node (lf 130304812884109) (lf 11543150636) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443482329) (lf 1022401787338113038) (lf 16443482329) (lf 16443482329)) (node (lf 2056403) (lf 846758099175309332) (lf 2056403) (lf 2056403))) (node (node (lf 12416393367) (lf 13691297868) (lf 12416393367) (lf 12416393367)) (node (lf 12416508055) (lf 138550143057966) (lf 12416508055) (lf 12416508055)) (node (lf 16980386013) (lf 1022408385884373028) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 8117414157129253093408) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 4228112399) (lf 10603446300) (lf 4228112399) (lf 4228112399)) (node (lf 12617908384) (lf 8412679170193105797178) (lf 12617908384) (lf 12617908384)) (node (lf 135805189808295) (lf 1022438076188426328) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260711) (lf 990895278289043516) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 120959433146436) (lf 1204357)) (node (lf 10805829777) (lf 125351036878876) (lf 10805829777) (lf 10805829777)) (node (lf 125907840344261) (lf 9371873843126332932172) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608659657) (lf 666609716033650700) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 15637881001) (lf 9150368773764572102686) (lf 15637881001) (lf 15637881001)) (node (lf 990904631520952460) (lf 138553901154406) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584210991) (lf 828740402130911246) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403094675) (lf 11543814188) (lf 10403094675) (lf 10403094675)) (node (lf 8781442908838841073806) (lf 8265105209906579554348) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426915254343) (lf 124804502519828) (lf 65426915254343) (lf 65426915254343)) (node (lf 8523817079) (lf 720658407912374294) (lf 8523817079) (lf 8523817079))) (node (node (lf 837756402512576650) (lf 1008923970718318599) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 16711622825) (lf 1008918473160097844) (lf 16711622825) (lf 16711622825)) (node (lf 6510288977) (lf 15235072038) (lf 6510288977) (lf 6510288977)) (node (lf 3227913) (lf 846766894060372004) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3211591) (lf 303109) (lf 303109)) (node (lf 55528357437477) (lf 1035940071326973980) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023044291) (lf 9371972922318135263308) (lf 127008023044291) (lf 127008023044291)) (node (lf 8855486620552901755048) (lf 720652911562194956) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 774698310208405636) (lf 3408255) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 8486430102297896402974) (lf 1417261) (lf 1417261)) (node (lf 1071970524325265550) (lf 9298194966416557129828) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1974385) (lf 8117243013746342936596) (lf 1974385) (lf 1974385))) (node (node (lf 10268876947) (lf 1135002772535476270) (lf 10268876947) (lf 10268876947)) (node (lf 11879702673) (lf 9372080991117006307372) (lf 11879702673) (lf 11879702673)) (node (lf 1108003719927611542) (lf 15234940950) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2039929) (lf 8117288053041151606810) (lf 2039929) (lf 2039929))) (node (node (lf 51131384602653) (lf 1026943869269082208) (lf 51131384602653) (lf 51131384602653)) (node (lf 1548349) (lf 16912449588) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 15235219512) (lf 1876195) (lf 1876195)) (node (lf 3195157) (lf 11140579366) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335879) (lf 3244381) (lf 335879) (lf 335879)) (node (lf 10846892702916925472774) (lf 15301640220) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047094345) (lf 8412724217184495861838) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 8560172032700990390284) (lf 1958091) (lf 1958091))) (node (node (lf 113811198697611) (lf 102263507337244) (lf 113811198697611) (lf 113811198697611)) (node (lf 103915460059301) (lf 8855446048566051340318) (lf 103915460059301) (lf 103915460059301)) (node (lf 101553901350691461164236816) (lf 1022418279878557708) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 679987) (lf 87970862596116) (lf 679987) (lf 679987))) (node (node (lf 1677910037) (lf 918836587491065914) (lf 1677910037) (lf 1677910037)) (node (lf 12550824083) (lf 8855364992568851546158) (lf 12550824083) (lf 12550824083)) (node (lf 16711885001) (lf 16845586458) (lf 16711885001) (lf 16711885001)) (node (lf 1121531562716496056) (lf 990876586591518746) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 34636831121423) (lf 1144046255204073477) (lf 34636831121423) (lf 34636831121423)) (node (lf 34638576082975) (lf 1144052852273938484) (lf 34638576082975) (lf 34638576082975)) (node (lf 9003056068993060733092) (lf 124807857963078) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178785) (lf 118759067680816) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384581) (lf 3342697) (lf 1384581) (lf 1384581)) (node (lf 7046766631) (lf 1117019159478976540) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 9298167937122211463254) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 693632412101591054) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 837756401035460638) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488486540) (lf 1135001672419278892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16443449493) (lf 1022418280012775438) (lf 16443449493) (lf 16443449493)) (node (lf 1728691) (lf 990873288056487956) (lf 1728691) (lf 1728691))) (node (node (lf 14563877013) (lf 1117004866700378188) (lf 14563877013) (lf 14563877013)) (node (lf 101167016493206) (lf 8855446057362144362542) (lf 101167016493206) (lf 101167016493206)) (node (lf 6510272591) (lf 124805576114212) (lf 6510272591) (lf 6510272591)) (node (lf 1139548161054703836) (lf 107762877497376) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 87421577519247) (lf 1144001175226662940) (lf 87421577519247) (lf 87421577519247)) (node (lf 4765294659) (lf 125356808634426) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 1044959922884509788) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440941) (lf 108864268189756) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 118759872987196) (lf 155653)) (node (lf 87971601760398) (lf 1080958476085461020) (lf 87971601760398) (lf 87971601760398)) (node (lf 8338874188302428700867) (lf 139650460008506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243913) (lf 5460875833932270125068) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1384601) (lf 3285391) (lf 1384601) (lf 1384601)) (node (lf 7046832169) (lf 1144050653250650140) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 126458870415456) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 720654011073822734) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715085) (lf 10604290078) (lf 10805715085) (lf 10805715085)) (node (lf 34637904994343) (lf 9150422824656682041388) (lf 34637904994343) (lf 34637904994343)) (node (lf 990910679371776148) (lf 15234875406) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 8121131061) (lf 9932767252) (lf 8121131061) (lf 8121131061))) (node (node (lf 1269787) (lf 13825531982) (lf 1269787) (lf 1269787)) (node (lf 135251876954262) (lf 9372026949020989390894) (lf 135251876954262) (lf 135251876954262)) (node (lf 8523620383) (lf 1022438072698765348) (lf 8523620383) (lf 8523620383)) (node (lf 2089087) (lf 120957017227296) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597575) (lf 3162431) (lf 127556637229126) (lf 1597575)) (node (lf 1008894837821472912) (lf 918836583665713180) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 56630687899719) (lf 131955086458956) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915977) (lf 8117243009348296425484) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (node (lf 3959775267) (lf 1134993975837884446) (lf 3959775267) (lf 3959775267)) (node (lf 1695823) (lf 138555109113976) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1044913185855356942) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161207443) (lf 1116987274514333740) (lf 14161207443) (lf 14161207443)) (node (lf 62125695688749) (lf 126455380754476) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 16845537300) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 101165136543766) (lf 7986798679) (lf 7986798679))) (node (node (lf 15944730714125) (lf 1117010364392734806) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638710399003) (lf 1135020364117164084) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555735073) (lf 1044959919931719728) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195149) (lf 1044925280483409956) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1613957) (lf 3178833) (lf 1613957) (lf 1613957)) (node (lf 88255274414891845003001860) (lf 1008919572671741980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489772093574) (lf 8265105228598277226574) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 7231916387398939181068) (lf 892971) (lf 892971))) (node (node (lf 43433863667727) (lf 125353386082309) (lf 43433863667727) (lf 43433863667727)) (node (lf 59926672416781) (lf 8265105202209998159902) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843434573) (lf 9372081021903331885156) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124990184) (lf 693635711844433940) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10256777027746147745798) (lf 1089588) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16174686381) (lf 7527109347266800336942) (lf 16174686381) (lf 16174686381)) (node (lf 12691900407449987383320) (lf 1022413882771505178) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 13872496543863466033208) (lf 96767358402586) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 85837127663781805736280084) (lf 1080989263820882020) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860077) (lf 1144037459110920244) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731139018789) (lf 1022435875286089788) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162391) (lf 8560136023695180660784) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335897) (lf 3342687) (lf 335897) (lf 335897)) (node (lf 127005338443943) (lf 17046683676) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270277) (lf 9372026966613175435342) (lf 14564270277) (lf 14564270277)) (node (lf 2056363) (lf 127552744914956) (lf 2056363) (lf 2056363))) (node (node (lf 7600842271574581174406) (lf 229383) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 130304007577765) (lf 9150620975343705309214) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134467) (lf 1022438071088152588) (lf 14430134467) (lf 14430134467)) (node (lf 2007251) (lf 8117360107336654782484) (lf 2007251) (lf 2007251))) (node (node (lf 3825410069) (lf 1026922978548154426) (lf 3825410069) (lf 3825410069)) (node (lf 33538661720085) (lf 9298122879135705120814) (lf 33538661720085) (lf 33538661720085)) (node (lf 1810525) (lf 124805307826208) (lf 1810525) (lf 1810525)) (node (lf 2072827) (lf 127553684439066) (lf 2072827) (lf 2072827))) (node (node (lf 2080595991) (lf 1144052852743716988) (lf 2080595991) (lf 2080595991)) (node (lf 12685090993) (lf 8855355991966666555450) (lf 12685090993) (lf 12685090993)) (node (lf 108203214782563847118798886) (lf 16845946950) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178789) (lf 103366441533496) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548871) (lf 3473717) (lf 655422) (lf 548871)) (node (lf 10625473221738958618640) (lf 927837185984806940) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 97926681079912863791333380) (lf 9371954898024021098554) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227529) (lf 78074720927756) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 12416524455) (lf 94568603549726) (lf 12416524455) (lf 12416524455)) (node (lf 112713566560397) (lf 139653010145376) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484269) (lf 90169483231246) (lf 16980484269) (lf 16980484269))) (node (node (lf 1204243) (lf 1008893184392282119) (lf 1204243) (lf 1204243)) (node (lf 91277957943850287122169894) (lf 112161729380396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098999269854576788) (lf 1022405086275698708) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16980582645) (lf 5903651740395191353366) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008776339) (lf 1144027563506122757) (lf 102815008776339) (lf 102815008776339)) (node (lf 1405154423310975000) (lf 1008908577555300404) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8523472927) (lf 1022413883576811558) (lf 8523472927) (lf 8523472927)) (node (lf 17114808566) (lf 6936768495413189017636) (lf 17114808566) (lf 17114808566)))) (node (node (node (lf 1335443) (lf 3178821) (lf 120960775323736) (lf 1335443)) (node (lf 11476967587) (lf 1116994970222805020) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 8412724216084984234060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388457) (lf 693631313797922828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234443) (lf 9297996769550045495326) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 8855464099248444571744) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175194287) (lf 9530114062) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 918829990421299246) (lf 1220629) (lf 1220629)) (node (lf 11215841098488869093392) (lf 139649520484396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118211661586583) (lf 1022418280549646358) (lf 118211661586583) (lf 118211661586583)) (node (lf 2040055) (lf 120956346138646) (lf 2040055) (lf 2040055))) (node (node (lf 51129237069837) (lf 16107217008) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399648923) (lf 1117010363385823284) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709823844512) (lf 16845766704) (lf 123709823844512) (lf 123709823844512)) (node (lf 3162383) (lf 127554355527716) (lf 3162383) (lf 3162383)))) (node (node (node (lf 319495) (lf 3342673) (lf 319495) (lf 319495)) (node (lf 774711505958748292) (lf 1117005965339246620) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436416071) (lf 123159127523406) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 101164465455116) (lf 1958125) (lf 1958125))) (node (node (lf 81605370723245044590043142) (lf 86870478536732) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 90673421184014633310388236) (lf 125354929586206) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62127843418185) (lf 9372081028500401651824) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507124957360) (lf 6125039689778361270292) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14429659287) (lf 125353386082356) (lf 14429659287) (lf 14429659287)) (node (lf 8855234388183685070992) (lf 9297996778346138517550) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564384921) (lf 137999044558874) (lf 14564384921) (lf 14564384921)) (node (lf 136905641238745) (lf 7969840201240773361690) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 18144022454295) (lf 1135032459349426276) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570810909) (lf 1135032458745249844) (lf 68723570810909) (lf 68723570810909)) (node (lf 130307766132933) (lf 15235252284) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293463) (lf 7969876242132420296752) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 1117015860944044060) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 126458199326806) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 81373390077966) (lf 8389533805) (lf 8389533805))) (node (node (lf 2214731791) (lf 125353386082332) (lf 2214731791) (lf 2214731791)) (node (lf 103915460010125) (lf 837764092583641132) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564352149) (lf 16845471756) (lf 14564352149) (lf 14564352149)) (node (lf 2023635) (lf 8117396136133673811988) (lf 2023635) (lf 2023635))) (node (node (lf 5973155865) (lf 1135009369605242938) (lf 5973155865) (lf 5973155865)) (node (lf 93091568025196665124454420) (lf 126455514972206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 68725718491165) (lf 10738229280) (lf 68725718491165) (lf 68725718491165)) (node (lf 14020088513050675347548) (lf 8117360113933724549152) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 34636696838159) (lf 837756396002066460) (lf 34636696838159) (lf 34636696838159)) (node (lf 103366442483872) (lf 9298086856935755857978) (lf 103366442483872) (lf 103366442483872)) (node (lf 135805324288167) (lf 811088) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309861) (lf 118759604551736) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3277113) (lf 8560181070686570725444) (lf 286739)) (node (lf 10625756950164884619280) (lf 102258474123292) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840311491) (lf 113263388508236) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751456828358694338600) (lf 6493920523659648335884) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9597722763) (lf 3424627) (lf 9597722763) (lf 9597722763)) (node (lf 15637749925) (lf 95668115193886) (lf 15637749925) (lf 15637749925)) (node (lf 130305886822541) (lf 139653278580836) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211047) (lf 792711605111881742) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422740499) (lf 918828890909671468) (lf 3422740499) (lf 3422740499)) (node (lf 131403384938639) (lf 113261241024556) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973401671) (lf 1022420479438716948) (lf 5973401671) (lf 5973401671)) (node (lf 2072821) (lf 6125039690877872898070) (lf 2072821) (lf 2072821))) (node (node (lf 102265185853586) (lf 14362001415) (lf 102265185853586) (lf 102265185853586)) (node (lf 1515689) (lf 1144016568389681204) (lf 1515689) (lf 1515689)) (node (lf 6510321753) (lf 1022435873809694758) (lf 6510321753) (lf 6510321753)) (node (lf 3383707) (lf 828752496758816804) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 13690830876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 8486529206778466173004) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803241) (lf 6493974566855176880140) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 112709673787531) (lf 3539325) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550758563) (lf 7896134291938117009438) (lf 12550758563) (lf 12550758563)) (node (lf 131405532684431) (lf 9372026976508780085344) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718415) (lf 5903633724897170210836) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182728842672787832836) (lf 1026916381478387758) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702701) (lf 9298239971626505338924) (lf 11879702701) (lf 11879702701)) (node (lf 1108004270019068054) (lf 1022435872735952918) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16577781975) (lf 720660606935629850) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129505521685) (lf 17046683655) (lf 51129505521685) (lf 51129505521685)) (node (lf 1126003273486385306) (lf 15435874356) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123709823844512) (lf 1022435875017654328) (lf 123709823844512) (lf 123709823844512)) (node (lf 3293455) (lf 8560118003799113007142) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1368199) (lf 3277145) (lf 1368199) (lf 1368199)) (node (lf 1026915284316102788) (lf 1117010363385823260) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 5973286981) (lf 136353267253326) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 990868890009976844) (lf 1941675) (lf 1941675))) (node (node (lf 113811198713999) (lf 8925904924) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318390292645) (lf 138549069316126) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 1022401787203895308) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 720657308400746516) (lf 974947) (lf 974947))) (node (node (lf 14429708439) (lf 136347495333895) (lf 14429708439) (lf 14429708439)) (node (lf 1466531) (lf 9371864819434403758126) (lf 1466531) (lf 1466531)) (node (lf 15101272265) (lf 1022438072027676698) (lf 15101272265) (lf 15101272265)) (node (lf 1121531563521933496) (lf 10335272986) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18144022421519) (lf 1117019160351539302) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021037) (lf 1135039055815114804) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229124) (lf 2056254) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3244315) (lf 108863462883376) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1646727) (lf 3408231) (lf 1646727) (lf 1646727)) (node (lf 2751782949) (lf 1080989262411497500) (lf 2751782949) (lf 2751782949)) (node (lf 13758980235) (lf 139652339056726) (lf 13758980235) (lf 13758980235)) (node (lf 7315693613) (lf 82472901722126) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473613) (lf 136347495137287) (lf 3288473613) (lf 3288473613)) (node (lf 6936768500368374268044) (lf 1008900880973856812) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14832836757) (lf 1022405085873045518) (lf 14832836757) (lf 14832836757)) (node (lf 2056371) (lf 8117414150532183326740) (lf 2056371) (lf 2056371))) (node (node (lf 14563877015) (lf 1008918475643289676) (lf 14563877015) (lf 14563877015)) (node (lf 16577405079) (lf 139649654702126) (lf 16577405079) (lf 16577405079)) (node (lf 139103322218701) (lf 1022413883442593828) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852565098911132447113276) (lf 103364830920736) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88521357615255) (lf 1008893184392282140) (lf 88521357615255) (lf 88521357615255)) (node (lf 12349472928) (lf 8855401027962940342330) (lf 12349472928) (lf 12349472928)) (node (lf 9076870068535266394310) (lf 1044959922616074328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309863) (lf 12616974396) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 127556503011396) (lf 1335429)) (node (lf 123705863954577) (lf 131948911951900) (lf 123705863954577) (lf 123705863954577)) (node (lf 15369609413) (lf 117661435084876) (lf 15369609413) (lf 15369609413)) (node (lf 128108608659625) (lf 8117234002149041668108) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10403045515) (lf 3408249) (lf 10403045515) (lf 10403045515)) (node (lf 1400875) (lf 9297942726354516951070) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 139653412798566) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735143) (lf 8560117990604973473806) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 1008900883457245228) (lf 12013707411) (lf 12013707411)) (node (lf 1071953480082866318) (lf 9298122878036193493036) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 48934106488855) (lf 1022435872601735188) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 8117288050842128351254) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236565) (lf 1008923973335646294) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622825) (lf 1144026463994478644) (lf 16711622825) (lf 16711622825)) (node (lf 6510288929) (lf 1022418282294476848) (lf 6510288929) (lf 6510288929)) (node (lf 3260681) (lf 846766895268331556) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3227975) (lf 565253) (lf 565253)) (node (lf 55528894308389) (lf 1080976068271767580) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023109831) (lf 8855473095452583051340) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150634525732254580904) (lf 8117288045344570212364) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 918813498284261508) (lf 3441023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055131685) (lf 9150512888952648220702) (lf 26941055131685) (lf 26941055131685)) (node (lf 130855776895118) (lf 9371981942711529554020) (lf 130855776895118) (lf 130855776895118)) (node (lf 62129454063665) (lf 82473304375316) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83572884127876) (lf 102263507337268) (lf 83572884127876) (lf 83572884127876)) (node (lf 16174686383) (lf 837765192095268910) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 16845553686) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 87971265249306) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 33537050976269) (lf 1026943869403299936) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 17046683700) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892579) (lf 16845832248) (lf 1892579) (lf 1892579)) (node (lf 3227925) (lf 120957419880486) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598023) (lf 3342685) (lf 598023) (lf 598023)) (node (lf 10847144904496058220550) (lf 15435874332) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047159881) (lf 8855446074954330406990) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 107761535320076) (lf 1958059) (lf 1958059))) (node (node (lf 113811198828687) (lf 113258757996572) (lf 113811198828687) (lf 113811198828687)) (node (lf 95119232770189) (lf 9298167906335885885470) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 1022420478901846028) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 738671706910261268) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 918836587625283642) (lf 2214797335) (lf 2214797335)) (node (lf 31339638579237) (lf 9371873826633658515502) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711884953) (lf 1022408385615937568) (lf 16711884953) (lf 16711884953)) (node (lf 1121530463204868280) (lf 1044919782925271066) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214846479) (lf 1144046255673950320) (lf 2214846479) (lf 2214846479)) (node (lf 69823216705583) (lf 7600977394952135344186) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 1022435875957178438) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 120958090969136) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646725) (lf 3359083) (lf 1646725) (lf 1646725)) (node (lf 3288670245) (lf 1117024657037197340) (lf 3288670245) (lf 3288670245)) (node (lf 51132458688581) (lf 9371954913417183887446) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175177957) (lf 8117261024846317568014) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436219409) (lf 918821194328277022) (lf 5436219409) (lf 5436219409)) (node (lf 8707709974640019669132) (lf 1144008871808237612) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14832672917) (lf 1022425976594284558) (lf 14832672917) (lf 14832672917)) (node (lf 9224480056518695862450) (lf 9932619796) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12416458905) (lf 963883579015348302) (lf 12416458905) (lf 12416458905)) (node (lf 135252279705766) (lf 9298167915131978907694) (lf 135252279705766) (lf 135252279705766)) (node (lf 8523620439) (lf 1022424878559035428) (lf 8523620439) (lf 8523620439)) (node (lf 1139548161054703804) (lf 990879885126402080) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 720663361889681550) (lf 94561490010140) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13356277955) (lf 126456320278586) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 15235514460) (lf 1908841) (lf 1908841)) (node (lf 3457325) (lf 972880879511273532) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 120958896275516) (lf 548869)) (node (lf 87421510402190) (lf 1116987273641295900) (lf 87421510402190) (lf 87421510402190)) (node (lf 1613893) (lf 8412724206189379584058) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 5903597691702104670220) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1646745) (lf 3375473) (lf 1646745) (lf 1646745)) (node (lf 7046897705) (lf 1144052852273938460) (lf 7046897705) (lf 7046897705)) (node (lf 51132727140365) (lf 131956428636256) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676941) (lf 8117288046444081840142) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 10603446279) (lf 11879456909) (lf 11879456909)) (node (lf 26941189316623) (lf 9297996777246626889772) (lf 26941189316623) (lf 26941189316623)) (node (lf 1098999269854691476) (lf 16845488142) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8389566565) (lf 118757188632596) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437673631771) (lf 1008919575289135182) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515577) (lf 927843783054671924) (lf 1515577) (lf 1515577)) (node (lf 8523538511) (lf 1044959919126413348) (lf 8523538511) (lf 8523538511)) (node (lf 14093884496544902529086) (lf 127554087092256) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204363) (lf 3309887) (lf 14496235600) (lf 1204363)) (node (lf 1335331) (lf 12482723868) (lf 1335331) (lf 1335331)) (node (lf 56630687948871) (lf 136353133035596) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915945) (lf 82472767504396) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745468587) (lf 7600896314765679738910) (lf 11745468587) (lf 11745468587)) (node (lf 44535523139655) (lf 139654620758136) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194343) (lf 9529966606) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013756563) (lf 1135001673023848492) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688745) (lf 131952938975276) (lf 62125695688745) (lf 62125695688745)) (node (lf 135804250415303) (lf 1022401787874983958) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114800375) (lf 103364159832086) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537051025429) (lf 15033475168) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665770) (lf 14362001460) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287299617) (lf 11811971120) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 11006509092) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3211601) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044227608580) (lf 1026933971449659420) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489704943750) (lf 8412679181188222074958) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909355) (lf 792710505600253964) (lf 909355) (lf 909355))) (node (node (lf 81604190059559036492267526) (lf 126452897726469) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538124849165) (lf 8855401012569777553438) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192783) (lf 9372026979807314968678) (lf 62128917192783) (lf 62128917192783)) (node (lf 1085498367919587504) (lf 8117261028144852451348) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10256777031044749778950) (lf 123154362794036) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 132503030833297) (lf 102266258800686) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272279) (lf 1022418280818081818) (lf 15101272279) (lf 15101272279)) (node (lf 113643491687329514818043960) (lf 828746999200677914) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85837127663781805736280076) (lf 1117018059967332357) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723570860061) (lf 1035953265466703924) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304280644) (lf 1022438074309378108) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211543) (lf 103365904662576) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598041) (lf 3514795) (lf 598041) (lf 598041)) (node (lf 15503532199) (lf 1026943867054456860) (lf 15503532199) (lf 15503532199)) (node (lf 15638012101) (lf 9372062995410194464846) (lf 15638012101) (lf 15638012101)) (node (lf 1663147) (lf 5903624714399380570126) (lf 1663147) (lf 1663147))) (node (node (lf 7600842271574514024582) (lf 1105948) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915728511117) (lf 9372026940224896368670) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134419) (lf 1044959917515800588) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 96766955749396) (lf 2007219) (lf 2007219))) (node (node (lf 5972893717) (lf 1026922978682372154) (lf 5972893717) (lf 5972893717)) (node (lf 64325524299797) (lf 9371909855430677545006) (lf 64325524299797) (lf 64325524299797)) (node (lf 68725987057741) (lf 1022435873407041568) (lf 68725987057741) (lf 68725987057741)) (node (lf 2089211) (lf 6493992592248802672672) (lf 2089211) (lf 2089211))) (node (node (lf 34636696870927) (lf 774706000279355420) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685090977) (lf 7896134307331279798330) (lf 12685090977) (lf 12685090977)) (node (lf 108203214782563297027211302) (lf 124809065988176) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 12348538936) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155659) (lf 3522869) (lf 14496235582) (lf 155659)) (node (lf 87046200935750735069642768) (lf 11677319196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953940559313576148996) (lf 9298239979323086733370) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66527500738601) (lf 5682263784414951669772) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 15637749927) (lf 8486276979910565527582) (lf 15637749927) (lf 15637749927)) (node (lf 121509793849485) (lf 126459138850916) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 7305658328797149446158) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 783720902088310828) (lf 1543675923) (lf 1543675923)) (node (lf 97318524477583) (lf 8265060173910305767468) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 1022407285298987028) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 6936669408524805292054) (lf 16712114405) (lf 16712114405))) (node (node (lf 102815008776331) (lf 1144027563506122759) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511308765289616048152) (lf 1026922976333217844) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1576312651909808158) (lf 1022420480646676518) (lf 1576312651909808158) (lf 1576312651909808158)) (node (lf 17114808558) (lf 8560081973902582349860) (lf 17114808558) (lf 17114808558)))) (node (node (node (lf 1597587) (lf 3195205) (lf 127557845188696) (lf 1597587)) (node (lf 12013838499) (lf 1135009369000722460) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 8855446073854818779212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899593) (lf 8117261023746805940236) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452195) (lf 7600977379558972555294) (lf 11745452195) (lf 11745452195)) (node (lf 5436465167) (lf 9371972933313251541088) (lf 5436465167) (lf 5436465167)) (node (lf 17114718439) (lf 118756785979406) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004465171) (lf 963865986695086126) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124826914795126800) (lf 9298167914032467279916) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804116066455) (lf 1022420479572934678) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 127553416003606) (lf 17114783975) (lf 17114783975))) (node (node (lf 51131384569883) (lf 16644087928) (lf 51131384569883) (lf 51131384569883)) (node (lf 103916399583387) (lf 1135024762163740724) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709823844512) (lf 1022420481854636088) (lf 123709823844512) (lf 123709823844512)) (node (lf 3211535) (lf 6789194543922755797030) (lf 3211535) (lf 3211535)))) (node (node (node (lf 581639) (lf 3178841) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 1135020364117164060) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5973286983) (lf 125358150811726) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 846753701128798220) (lf 1941731) (lf 1941731))) (node (node (lf 113809185431691) (lf 94566925828124) (lf 113809185431691) (lf 113809185431691)) (node (lf 90673421238059478307651596) (lf 126454441230366) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192781) (lf 9372081032898448162936) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506990739632) (lf 6493974571253223391252) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10671546515) (lf 126452897726516) (lf 10671546515) (lf 10671546515)) (node (lf 1466419) (lf 7600977388355065577518) (lf 1466419) (lf 1466419)) (node (lf 123709622509769) (lf 1022425977399590938) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905641107641) (lf 8117414153830718210074) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 18144022454287) (lf 1135032459483644004) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570745373) (lf 1080990361923141684) (lf 68723570745373) (lf 68723570745373)) (node (lf 134705812644005) (lf 16845865020) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326231) (lf 8560172052492199690288) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187975) (lf 3457381) (lf 1187975) (lf 1187975)) (node (lf 15503581351) (lf 1135030259721961500) (lf 15503581351) (lf 15503581351)) (node (lf 5302231115) (lf 131955757547606) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 5682272792713718054926) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288473615) (lf 126452897726492) (lf 3288473615) (lf 3288473615)) (node (lf 130304812884133) (lf 918828887084269612) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832787605) (lf 1022398488803180558) (lf 14832787605) (lf 14832787605)) (node (lf 2023603) (lf 101165002326036) (lf 2023603) (lf 2023603))) (node (node (lf 10268893333) (lf 1144016568860000314) (lf 10268893333) (lf 10268893333)) (node (lf 12416606375) (lf 131953073193006) (lf 12416606375) (lf 12416606375)) (node (lf 1567305453124812828) (lf 15235022880) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 14020088513050675347516) (lf 96767761055776) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2080563215) (lf 918821190502694940) (lf 2080563215) (lf 2080563215)) (node (lf 12617973936) (lf 117660227125306) (lf 12617973936) (lf 12617973936)) (node (lf 128108608413863) (lf 1859664) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162407) (lf 120958627840056) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3309881) (lf 1044942872669454404) (lf 548883)) (node (lf 10625756950164750401552) (lf 426012) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15369543875) (lf 8412643151291691417676) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404901) (lf 6936642381429482881036) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403029131) (lf 3473779) (lf 10403029131) (lf 10403029131)) (node (lf 12416589993) (lf 8486285987109820284958) (lf 12416589993) (lf 12416589993)) (node (lf 130306960629901) (lf 131956831289446) (lf 130306960629901) (lf 130306960629901)) (node (lf 8523751535) (lf 8560081961807954444302) (lf 8523751535) (lf 8523751535))) (node (node (lf 5570224147) (lf 927836090164428844) (lf 5570224147) (lf 5570224147)) (node (lf 792729753094504590) (lf 8265069181109560524844) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 7986683991) (lf 1130511268542185492) (lf 7986683991) (lf 7986683991)) (node (lf 2007269) (lf 6789122477532624715798) (lf 2007269) (lf 2007269))) (node (node (lf 102265185853578) (lf 14362402902) (lf 102265185853578) (lf 102265185853578)) (node (lf 1515673) (lf 927853678659469364) (lf 1515673) (lf 1515673)) (node (lf 6510321745) (lf 1022438072832983078) (lf 6510321745) (lf 6510321745)) (node (lf 3178761) (lf 8560118002699601379364) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3342661) (lf 106501) (lf 106501)) (node (lf 1351717) (lf 1008918473160097820) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 8855464088253328293964) (lf 118211393151171) (lf 118211393151171)) (node (lf 9150666052579048063176) (lf 6936696424625011425292) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112711552835723) (lf 3359103) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550758539) (lf 113260301500446) (lf 12550758539) (lf 12550758539)) (node (lf 130855776895174) (lf 9372081019704308629600) (lf 130855776895174) (lf 130855776895174)) (node (lf 17114718383) (lf 6789077440436839301140) (lf 17114718383) (lf 17114718383))) (node (node (lf 10182836929063844724740) (lf 1035923580733145134) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 132503030849709) (lf 9372026947921477763116) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076770979996205891734) (lf 1022438071759241238) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023655) (lf 7231844337501482516506) (lf 2023655) (lf 2023655))) (node (node (lf 33537319477261) (lf 17046757502) (lf 33537319477261) (lf 33537319477261)) (node (lf 9224218816401005428890) (lf 16107044916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 1022438074040942648) (lf 827491) (lf 827491)) (node (lf 3326223) (lf 101166210285606) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3342681) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 1144031961552699420) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 138552290541646) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 9395748876) (lf 1958115) (lf 1958115))) (node (node (lf 96217938911371) (lf 3489890311) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915728511147) (lf 139648580960286) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553901283135817486237712) (lf 1022405085738827788) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974899) (lf 720657309608706068) (lf 974899) (lf 974899))) (node (node (lf 7895918115861830975622) (lf 138547391594548) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466515) (lf 113261375242286) (lf 1466515) (lf 1466515)) (node (lf 16711950553) (lf 1044959918455324698) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521802424) (lf 107762474844186) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 34636831121431) (lf 1117019159478976519) (lf 34636831121431) (lf 34636831121431)) (node (lf 16980091053) (lf 1144046255204073524) (lf 16980091053) (lf 16980091053)) (node (lf 9003074085041039229092) (lf 15235317828) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277083) (lf 1044931877553176624) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1187973) (lf 3424615) (lf 1187973) (lf 1187973)) (node (lf 3288670247) (lf 1117018059967332380) (lf 3288670247) (lf 3288670247)) (node (lf 13893198019) (lf 8486511197877514797142) (lf 13893198019) (lf 13893198019)) (node (lf 8389501005) (lf 5903651735997144842254) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435957261) (lf 138547391594524) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488486564) (lf 1026915279751774252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16443449541) (lf 1022407284896333838) (lf 16443449541) (lf 16443449541)) (node (lf 1859795) (lf 8560136008302017871892) (lf 1859795) (lf 1859795))) (node (node (lf 10805780629) (lf 1026932871938015237) (lf 10805780629) (lf 10805780629)) (node (lf 12013854871) (lf 8412724199592309817390) (lf 12013854871) (lf 12013854871)) (node (lf 16980353229) (lf 1022418281489170468) (lf 16980353229) (lf 16980353229)) (node (lf 139104664395965) (lf 990879885126254624) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88521357615247) (lf 1080950779503951900) (lf 88521357615247) (lf 88521357615247)) (node (lf 103366442483872) (lf 9150548933142830039098) (lf 103366442483872) (lf 103366442483872)) (node (lf 9076870068535266394278) (lf 15235481688) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375405) (lf 882808886426894396) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1044943972181082182) (lf 1597573)) (node (lf 15100813471) (lf 136347495333916) (lf 15100813471) (lf 15100813471)) (node (lf 8412634141899923931268) (lf 123158993305676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 81373255860236) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 3154485291) (lf 837756396002246686) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097464460) (lf 136355548954736) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449927759) (lf 101164599672846) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 1026915281966759980) (lf 14161191059) (lf 14161191059)) (node (lf 1071953480082833550) (lf 9371909854331165917228) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839151175) (lf 1022438071625023508) (lf 5839151175) (lf 5839151175)) (node (lf 8121147479) (lf 87970996813846) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 1026938371845161046) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 13825065012) (lf 16711622809) (lf 16711622809)) (node (lf 6510223393) (lf 1022425978875985968) (lf 6510223393) (lf 6510223393)) (node (lf 3293449) (lf 103365099356196) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3260743) (lf 1155205) (lf 1155205)) (node (lf 55528894341157) (lf 1117004865827602460) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 9150621000632472748108) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579047833768) (lf 87970325725196) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918828891447050372) (lf 3473791) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 33538393350181) (lf 9298086841542593069086) (lf 33538393350181) (lf 33538393350181)) (node (lf 130855776862350) (lf 9372026978707803340900) (lf 130855776862350) (lf 130855776862350)) (node (lf 13577312605488510992464) (lf 5903651739295679725588) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1237015) (lf 112159112134708) (lf 1237015) (lf 1237015)) (node (lf 11879686313) (lf 11677368366) (lf 11879686313) (lf 11879686313)) (node (lf 66526963769431) (lf 1022405086678351898) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 90170288537626) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129237020685) (lf 1080987064931844192) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 1026943867054456884) (lf 33539064504349) (lf 33539064504349)) (node (lf 1859779) (lf 1022425979681292348) (lf 1859779) (lf 1859779)) (node (lf 3277077) (lf 127554489745446) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204817) (lf 3244383) (lf 204817) (lf 204817)) (node (lf 96218610196643) (lf 16107044892) (lf 96218610196643) (lf 96218610196643)) (node (lf 13490512069) (lf 9298167932724164952142) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 9395896332) (lf 1859787) (lf 1859787))) (node (node (lf 6420178585566483398790) (lf 117656804573212) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103915460059277) (lf 9371954882630858309662) (lf 103915460059277) (lf 103915460059277)) (node (lf 1761491) (lf 1022425976460066828) (lf 1761491) (lf 1761491)) (node (lf 2023669) (lf 738671708118220820) (lf 2023669) (lf 2023669))) (node (node (lf 3825410071) (lf 963872583764852794) (lf 3825410071) (lf 3825410071)) (node (lf 33538930286629) (lf 117659421818926) (lf 33538930286629) (lf 33538930286629)) (node (lf 136904298930377) (lf 1022413883174158368) (lf 136904298930377) (lf 136904298930377)) (node (lf 1024123) (lf 10335420442) (lf 1024123) (lf 1024123))) (node (node (lf 4228128799) (lf 1144046255204073479) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705567) (lf 112162668904506) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892455) (lf 1022438074980466758) (lf 1892455) (lf 1892455)) (node (lf 3244321) (lf 127555160834096) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1253521) (lf 3441003) (lf 1253521) (lf 1253521)) (node (lf 3825541157) (lf 1135039055815114780) (lf 3825541157) (lf 3825541157)) (node (lf 42336231399437) (lf 9372026971011221946454) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980517101) (lf 84671925010446) (lf 16980517101) (lf 16980517101))) (node (node (lf 9731956877) (lf 927828393717252126) (lf 9731956877) (lf 9731956877)) (node (lf 8707709976289488437388) (lf 102266124582956) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16443482261) (lf 124804099866638) (lf 16443482261) (lf 16443482261)) (node (lf 2007157) (lf 107762072190996) (lf 2007157) (lf 2007157))) (node (node (lf 14563942553) (lf 13825064965) (lf 14563942553) (lf 14563942553)) (node (lf 135252279705750) (lf 9371954891426951331886) (lf 135252279705750) (lf 135252279705750)) (node (lf 6510272543) (lf 1022425978070679588) (lf 6510272543) (lf 6510272543)) (node (lf 1139548161054572732) (lf 1044923081460154400) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 720663361889681550) (lf 837764092583575580) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 13624713411) (lf 131953878499386) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243941) (lf 16846127196) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522861) (lf 990895278289190972) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 90119) (lf 3375413) (lf 127555966140476) (lf 90119)) (node (lf 1318945) (lf 1135001672419213340) (lf 1318945) (lf 1318945)) (node (lf 55530505183301) (lf 8855446063959214129210) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500754985) (lf 639588117061419020) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1646761) (lf 3408241) (lf 1646761) (lf 1646761)) (node (lf 11342766245) (lf 774706000816341022) (lf 11342766245) (lf 11342766245)) (node (lf 51132458639373) (lf 136354475212896) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906676909) (lf 87970459942926) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879587985) (lf 10604306462) (lf 11879587985) (lf 11879587985)) (node (lf 34637904994319) (lf 9371783753541599313964) (lf 34637904994319) (lf 34637904994319)) (node (lf 1098997070428668052) (lf 1022399588717477908) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8389566517) (lf 120956211920916) (lf 8389566517) (lf 8389566517))) (node (node (lf 10404098780955983101962) (lf 1026933971449659397) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 66524279119913) (lf 963872580610506804) (lf 66524279119913) (lf 66524279119913)) (node (lf 5839118367) (lf 15235055652) (lf 5839118367) (lf 5839118367)) (node (lf 140204511772910) (lf 91270471270436) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1335435) (lf 3350935) (lf 14764703824) (lf 1335435)) (node (lf 2617548835) (lf 1008908577555300380) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 138552156323916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803301) (lf 5903651734897633214476) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 102265185058846) (lf 11611234467) (lf 11611234467)) (node (lf 5436465227) (lf 139654889193596) (lf 5436465227) (lf 5436465227)) (node (lf 17114734831) (lf 107761669537806) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161240211) (lf 95666437521454) (lf 14161240211) (lf 14161240211)) (node (lf 62125695688721) (lf 136350985551916) (lf 62125695688721) (lf 62125695688721)) (node (lf 119311441649815) (lf 1022405086409916438) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130791) (lf 10066837526) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129237069845) (lf 15301910628) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550665754) (lf 1008923970718318644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890961569) (lf 15235153968) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260685) (lf 118758262374436) (lf 3260685) (lf 3260685)))) (node (node (node (lf 122887) (lf 3244369) (lf 122887) (lf 122887)) (node (lf 125905692565667) (lf 1035941170838618140) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 8486466157483194499150) (lf 1646665) (lf 1646665)) (node (lf 811051) (lf 8560081960708442816524) (lf 811051) (lf 811051))) (node (node (lf 81605370651179753903570950) (lf 131950455947269) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 90671650296583557193433100) (lf 9150548917749667250206) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62127843434513) (lf 9298276032309361573990) (lf 62127843434513) (lf 62127843434513)) (node (lf 1085498367919587504) (lf 8559982885914686996500) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10256777031044682629126) (lf 125353251864628) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16174686377) (lf 8264979110216524578862) (lf 16174686377) (lf 16174686377)) (node (lf 14564384969) (lf 1022420479841370138) (lf 14564384969) (lf 14564384969)) (node (lf 136905775456473) (lf 101165404979226) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 85837127663780156267462668) (lf 1117018060839911524) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33538661785629) (lf 1080989262411497524) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280612) (lf 1044959920737026108) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227927) (lf 11811668016) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598057) (lf 3375461) (lf 598057) (lf 598057)) (node (lf 11745419427) (lf 1035951066443415580) (lf 11745419427) (lf 11745419427)) (node (lf 15638143177) (lf 123159664394326) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 8117234003248553295886) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187857) (lf 123151744991239) (lf 1187857) (lf 1187857)) (node (lf 130304812916909) (lf 95669054717996) (lf 130304812916909) (lf 130304812916909)) (node (lf 14832836819) (lf 9396051980) (lf 14832836819) (lf 14832836819)) (node (lf 2056439) (lf 828743699457835028) (lf 2056439) (lf 2056439))) (node (node (lf 3825475609) (lf 1080966174076698682) (lf 3825475609) (lf 3825475609)) (node (lf 93091568025198314593337380) (lf 123156980039726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555702301) (lf 1022438072430329888) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056379) (lf 90170691190816) (lf 2056379) (lf 2056379))) (node (node (lf 2080595983) (lf 783713199668314140) (lf 2080595983) (lf 2080595983)) (node (lf 12685025441) (lf 113262180548666) (lf 12685025441) (lf 12685025441)) (node (lf 131407277777095) (lf 124809334456400) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227941) (lf 1044936275599687736) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286731) (lf 3211577) (lf 14764703806) (lf 286731)) (node (lf 10625756950164884652056) (lf 1008901980485435420) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11953940561512800755716) (lf 9372026955618059157562) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642313) (lf 5903624713299868942348) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1812045835) (lf 3539313) (lf 1812045835) (lf 1812045835)) (node (lf 11879653541) (lf 9297933719155262193694) (lf 11879653541) (lf 11879653541)) (node (lf 130306960629957) (lf 131956697071716) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007367613317292) (lf 8560036925811680657422) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1812111379) (lf 94566925893676) (lf 1812111379) (lf 1812111379)) (node (lf 131403519221927) (lf 9298077842039919706156) (lf 131403519221927) (lf 131403519221927)) (node (lf 5973401683) (lf 1022408384810631188) (lf 5973401683) (lf 5973401683)) (node (lf 2040053) (lf 693636810148102166) (lf 2040053) (lf 2040053))) (node (node (lf 837756402512576650) (lf 14362001413) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1405189058262794264) (lf 1080966172666970164) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1576329145255313438) (lf 1022425978204897318) (lf 1576329145255313438) (lf 1576329145255313438)) (node (lf 140204511772910) (lf 96768029491236) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1597603) (lf 3227973) (lf 127558113624156) (lf 1597603)) (node (lf 11476983971) (lf 1144016568389681180) (lf 11476983971) (lf 11476983971)) (node (lf 118211393167559) (lf 9298167931624653324364) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899561) (lf 8559982881516640485388) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550791339) (lf 112160789856286) (lf 12550791339) (lf 12550791339)) (node (lf 5302181903) (lf 8855473106447699329120) (lf 5302181903) (lf 5302181903)) (node (lf 16040911055) (lf 120955809267726) (lf 16040911055) (lf 16040911055))) (node (node (lf 29139004497941) (lf 11677319173) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795094032) (lf 9371954890327439704108) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1108004270019068102) (lf 1022425977131155478) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114783959) (lf 6493974574551758274586) (lf 17114783959) (lf 17114783959))) (node (node (lf 18143888187405) (lf 16912523388) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126003273486450858) (lf 15033172020) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 15101296800) (lf 1022425979412856888) (lf 15101296800) (lf 15101296800)) (node (lf 3244303) (lf 8560081975002093977638) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1171591) (lf 3211609) (lf 1171591) (lf 1171591)) (node (lf 1026913085091496068) (lf 1144027563506122780) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7047028807) (lf 126457662455886) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 8117414146134136815628) (lf 2056429) (lf 2056429))) (node (node (lf 96217938927759) (lf 95666437472284) (lf 96217938927759) (lf 96217938927759)) (node (lf 90673421238057828838834188) (lf 131951999451166) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843418129) (lf 1022398488668962828) (lf 62127843418129) (lf 62127843418129)) (node (lf 974965) (lf 6789122476433113088020) (lf 974965) (lf 974965))) (node (node (lf 118208171532435) (lf 131950321729588) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959857203) (lf 112161863598126) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930391) (lf 124804905173018) (lf 136904298930391) (lf 136904298930391)) (node (lf 136904835801273) (lf 103364428267546) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 34636831121435) (lf 1080990363332509798) (lf 34636831121435) (lf 34636831121435)) (node (lf 12685107373) (lf 1117019159478976564) (lf 12685107373) (lf 12685107373)) (node (lf 128108474179749) (lf 124809065988158) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162395) (lf 107763951239216) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253511) (lf 3539301) (lf 1253511) (lf 1253511)) (node (lf 8486285992611741450374) (lf 1144037459110920220) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893214411) (lf 136353804124246) (lf 13893214411) (lf 13893214411)) (node (lf 7584194605) (lf 5903633721598635327502) (lf 7584194605) (lf 7584194605))) (node (node (lf 5435957263) (lf 131950321729564) (lf 5435957263) (lf 5435957263)) (node (lf 130303739076749) (lf 963864884029063212) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832836805) (lf 1022399588314824718) (lf 14832836805) (lf 14832836805)) (node (lf 2056419) (lf 846758097967349780) (lf 2056419) (lf 2056419))) (node (node (lf 10805780631) (lf 963882479369502796) (lf 10805780631) (lf 10805780631)) (node (lf 12416606359) (lf 136351119769646) (lf 12416606359) (lf 12416606359)) (node (lf 15101305037) (lf 16845635616) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 101165807632416) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 4228112407) (lf 927828389891653660) (lf 4228112407) (lf 4228112407)) (node (lf 12617973920) (lf 8265105217603160948794) (lf 12617973920) (lf 12617973920)) (node (lf 131407143297191) (lf 2056272) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227943) (lf 127555697705016) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3326265) (lf 13153992772) (lf 1138821)) (node (lf 10805829785) (lf 123151745187868) (lf 10805829785) (lf 10805829785)) (node (lf 13758963909) (lf 9150512914241415659596) (lf 13758963909) (lf 13758963909)) (node (lf 136904835916005) (lf 666609714825691148) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 15637815465) (lf 8855220868584682405918) (lf 15637815465) (lf 15637815465)) (node (lf 1062970472097464516) (lf 136354877866086) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211023) (lf 96766553096206) (lf 7584211023) (lf 7584211023))) (node (node (lf 10134659219) (lf 963864887183458348) (lf 10134659219) (lf 10134659219)) (node (lf 1071953480082866342) (lf 117659287601196) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 5973401623) (lf 1022425976996937748) (lf 5973401623) (lf 5973401623)) (node (lf 2023543) (lf 6936696430122569564182) (lf 2023543) (lf 2023543))) (node (node (lf 102264984453258) (lf 1008923970718318597) (lf 102264984453258) (lf 102264984453258)) (node (lf 2039993) (lf 13690830900) (lf 2039993) (lf 2039993)) (node (lf 6510321697) (lf 1044959919260631078) (lf 6510321697) (lf 6510321697)) (node (lf 3211529) (lf 101166076067876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3162439) (lf 172037) (lf 172037)) (node (lf 29140078370853) (lf 1026932871938015260) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486173379) (lf 9150611993433217990732) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052579048063144) (lf 720652910354235404) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 8265069173412979130398) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813011087502) (lf 9150621013826612281444) (lf 113813011087502) (lf 113813011087502)) (node (lf 16040714415) (lf 675621312126959636) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182836931263069331460) (lf 1116988374025961518) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 11879702697) (lf 9372062976718496792620) (lf 11879702697) (lf 11879702697)) (node (lf 1108004270018969750) (lf 1044959918186889238) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2023639) (lf 720660608143589402) (lf 2023639) (lf 2023639))) (node (node (lf 51129505521677) (lf 1026943867054456837) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126002723126591642) (lf 16643981364) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843875) (lf 1044959920468590648) (lf 843875) (lf 843875)) (node (lf 3178773) (lf 103365233573926) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204807) (lf 3178845) (lf 204807) (lf 204807)) (node (lf 56628003282983) (lf 15033171996) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973352521) (lf 139651802185806) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 882782498147827724) (lf 2056431) (lf 2056431))) (node (node (lf 113810124955787) (lf 9060122652) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318390292621) (lf 8486511167091189219358) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 1022407284762116108) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 811059) (lf 8117288049742616723476) (lf 811059) (lf 811059))) (node (node (lf 1253401) (lf 139646903238708) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 8265069182209072152622) (lf 12550824099) (lf 12550824099)) (node (lf 15101272217) (lf 15234973722) (lf 15101272217) (lf 15101272217)) (node (lf 9187586568371679461560) (lf 108861986488346) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214846487) (lf 1135033558861054054) (lf 2214846487) (lf 2214846487)) (node (lf 138551150198956) (lf 1144050653250650164) (lf 138551150198956) (lf 138551150198956)) (node (lf 8707908163813707907236) (lf 16845930564) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3490077) (lf 11811815472) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253509) (lf 3457383) (lf 1253509) (lf 1253509)) (node (lf 3825541159) (lf 1080990361923141660) (lf 3825541159) (lf 3825541159)) (node (lf 13893197963) (lf 8855446079352376918102) (lf 13893197963) (lf 13893197963)) (node (lf 8389500973) (lf 6936669404126758780942) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288604689) (lf 138546786828295) (lf 3288604689) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 1080958476085526572) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564237461) (lf 1022413881966198798) (lf 14564237461) (lf 14564237461)) (node (lf 1859763) (lf 103364025614356) (lf 1859763) (lf 1859763))) (node (node (lf 12416393365) (lf 1026932874152804428) (lf 12416393365) (lf 12416393365)) (node (lf 16577257623) (lf 8486511175887282241582) (lf 16577257623) (lf 16577257623)) (node (lf 138553499295948) (lf 1022420480512458788) (lf 138553499295948) (lf 138553499295948)) (node (lf 139104127525053) (lf 10737926176) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521357582479) (lf 1134993975837704220) (lf 88521357582479) (lf 88521357582479)) (node (lf 1597507) (lf 123157785346106) (lf 1597507) (lf 1597507)) (node (lf 9076843046387410583718) (lf 16846094424) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391789) (lf 107764756545596) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 13288210502) (lf 1138823)) (node (lf 15100813465) (lf 138546787024924) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 125358016593996) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 5682272791614206427148) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 3959791659) (lf 927828389891833886) (lf 3959791659) (lf 3959791659)) (node (lf 8707854107422429315212) (lf 138554572243056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 8560136005003482988558) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111059) (lf 1035922481221517356) (lf 10403111059) (lf 10403111059)) (node (lf 1071952929991475342) (lf 123156845821996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839052823) (lf 1044959918052671508) (lf 5839052823) (lf 5839052823)) (node (lf 8523800679) (lf 90170020102166) (lf 8523800679) (lf 8523800679))) (node (node (lf 33537319477275) (lf 1035945571099918422) (lf 33537319477275) (lf 33537319477275)) (node (lf 1531963) (lf 1008919572671742004) (lf 1531963) (lf 1531963)) (node (lf 53332555800657) (lf 124806381568048) (lf 53332555800657) (lf 53332555800657)) (node (lf 3326217) (lf 11006361636) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 1144026463994478620) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 9372026965513663807564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052578913616040) (lf 6936714439023520940044) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 918828891648401540) (lf 3539327) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055082509) (lf 9371873817837565493278) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071970524325265550) (lf 9298276031209849946212) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13577312605488510992432) (lf 6493947549655459119124) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10256524826167014998022) (lf 113258757996596) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132503030833321) (lf 1008901980485484590) (lf 132503030833321) (lf 132503030833321)) (node (lf 12691792317210438467608) (lf 1022407285701640218) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 13872496543863466164312) (lf 91269800181786) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 51131384569877) (lf 1035953267547095140) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 1080987063388209204) (lf 68723570860085) (lf 68723570860085)) (node (lf 1859747) (lf 103360737443900) (lf 1859747) (lf 1859747)) (node (lf 3293461) (lf 8560118009296671146032) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335889) (lf 3277151) (lf 335889) (lf 335889)) (node (lf 11342766243) (lf 16643981340) (lf 11342766243) (lf 11342766243)) (node (lf 14564270279) (lf 9371954909019137376334) (lf 14564270279) (lf 14564270279)) (node (lf 1859755) (lf 118756651761676) (lf 1859755) (lf 1859755))) (node (node (lf 7600770206283894702214) (lf 229381) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915728511141) (lf 8486529181489698734110) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728707) (lf 124803965648908) (lf 1728707) (lf 1728707)) (node (lf 2056437) (lf 8560027921910960783380) (lf 2056437) (lf 2056437))) (node (node (lf 5972893719) (lf 12483338298) (lf 5972893719) (lf 5972893719)) (node (lf 33538930286613) (lf 8265105211006091182126) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930329) (lf 1022420480244023328) (lf 136904298930329) (lf 136904298930329)) (node (lf 1040507) (lf 118757591285786) (lf 1040507) (lf 1040507))) (node (node (lf 17044242358287) (lf 1144046255808168048) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216607263) (lf 8265060181606887161914) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731273252903) (lf 1044959921408114758) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277089) (lf 846777889176649784) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1384593) (lf 3457387) (lf 1384593) (lf 1384593)) (node (lf 7046766629) (lf 1144046255204073500) (lf 7046766629) (lf 7046766629)) (node (lf 51132458688525) (lf 9372062999808240975958) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177933) (lf 6493974567954688507918) (lf 16175177933) (lf 16175177933))) (node (node (lf 10805715087) (lf 963857190736281630) (lf 10805715087) (lf 10805715087)) (node (lf 1433647) (lf 8264979109117012951084) (lf 1433647) (lf 1433647)) (node (lf 16443285653) (lf 1022435872199081998) (lf 16443285653) (lf 16443285653)) (node (lf 8389599349) (lf 990873288056635412) (lf 8389599349) (lf 8389599349))) (node (node (lf 14564139161) (lf 13825515598) (lf 14564139161) (lf 14564139161)) (node (lf 1107986675349635222) (lf 8855473078959908634670) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8523620431) (lf 124805576261668) (lf 8523620431) (lf 8523620431)) (node (lf 1139548160517701820) (lf 10738073632) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 87971601793174) (lf 11543085084) (lf 87971601793174) (lf 87971601793174)) (node (lf 13624729795) (lf 136351925076026) (lf 13624729795) (lf 13624729795)) (node (lf 66527500755045) (lf 15571116136) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457327) (lf 12617121852) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p35151 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x378a8b5c5270405459e5988af50ea9459642687c391461f0a57ac17b15e9456632b8661009e015425c91590e9e45948b391699bde378c2558d04a2cf1bc402880550dce14d44bd8df70a36378a8b2c0511a75458e1069147a28e1f1a8b0c84f0f7322943dc515f95f645761df8b06a2b71f7410a47b3900a21843d9515980a6014437386f306fd455e0868140a2ab312c2c28c66a2a731cc2bc8c56a14715ec2bf8c408f47428c3d1515180a2014c1c1514f8e12224e44f88930db5453644b8850a2971f643d5c8a30f5545264289147912e1f728a1cca7226b31c42c28c5497970e5c3aa4b8d914a1e8a598c17d15eb041c04449cd80a2014c1bf498987860efc48749778dbe1b9c1cb8752873b195c1ce86270d850e761ce89658cae252e31886c2873b26241ce897712ca27343b38dcd0692252a4b2c6570d91252e4a5839b12c60efc4a3494b92ca0efc4a54989873a25dc37386df0ea618c44c449cd9396273489849899b9a2e344c483bb077e2bd45984b8d8cae1d9c8a186c895eb195c1a186c893132f2c1e28a18873b25dc37387670dbe26243138dcd073a1d546dd817d02f2348c1af8bcb171a0fd41e1834315e9262637386df0ea205fc3a949778dce1b7c1cb8755228e25dc0be8d6e92ef451c36f86e7072e1d4c3188633226a35bc33086570d9237bc4bb8107011242040278de3097234142558988a28f0e5c89a91470dce1b7c3aa85551901451e2ce8deea28b1e8c45287c49377156c3aa49b9937226ec044514392ca258c89847e58fca1e5a8a0c5430f3701a43cd8852a27f01a426c9139a2721e6289ec45702d216942a184d92277214489cc897108d25de6f78661008600f424d8dd719d6120c4bb5137809e0c7a3f3c8970fcd44d637386570dbe189c36283e30ea544ce0bf8088832b15242994193832a00940c9513186920d1c044478987060dec08f817102a9142e13d823e8a07140c371850a8e5b10041fd85008d5b1d9439686ad0f1142c63b190b0a22344443c4512f9052208243bc88d10ed22d645a88190f0b1d7c3c286d5074944b683488a6a2571afc1908316a253040406f5127855e435a892c4250bc11dee33e877aa24711bc24b512188ca02223e7c8a30f9d447e3ef911d8f3601a288dc7dd1023225c4085119852618f240ac8611029445e2a29100a22b17b431d5113829202223c9c7930fe9444637683ae8efb15c43be510f8d561b223bec3d10ef921fe43f86488f0f1a9c3c3477d8ece1c4c3be48a98e5e1e1a3c8c791115144361a890bca2171e4c453876ca2131d9c15783b2a20f437c333510581b612ea881c41b092d440626e8532a1ff1b9437c8504a1fb02040428222a1f710ec81850f98d521b0a81fc767207d43de15a818d21ad40e63b39038a1eb137c2708030876f1d9c1db50f382a607fa574c76715d143c639b81530705097612e831e8a6f054c298c5370dd614c2877c47708ea00c2876c75f0e3e1a6c3c245e58b6e1792875c5bb0d5e10ec39985f8a11b11bc84650e9851a0a1c2ea50e38cfa438a873c5bb0b7e09ba871c76707a2438a43dc79310f61922872c649114e22dc43d50e38e261dea870c2a92095437e2398471006143760168190a1b717f42f150d98b7a16fc01850d78ece0d441db4841911a210286ac5730d121dfa869c66f098611b40548488a1a31afc867c8a91156221a846c68d2119433634a90cb8ebe1e12864c6850ccd431e2dc87110d061752862cf771df606bc72a50c381b64306157831aa17f16e4343908ca17b1cdc0a9837ca17742bc45a50b986fa42de37c853890eb227c43a50b58cb6195c1d750b386860bd2858c5710e261de2857c8b7114d1ffe44687fea15b0394071802500fa0552409c38f00d2204c3cdc8830f3542ae1aa86fb02460df2854c3fb087d0c3e02985e9061e09ba853c041050e08a412740b9807a0b9405c50a58f72428e45287daa14303c4105509f823a046c37d509d8e6e055284dc03f06aa04ea818c73520613df622d84571ef9426601f81770111425e2dd85ef0ccd425602a83ff08de10f2849c053054a0a9c13750919ac2112c6b142b7845e0ada847c45d092d42363b382a90ccd422e008800108113d96141827f1ec94226029828b0111421e08c813aa10b0a041c55083823205dc09d508180aa1184044507f9f0a1aec7bf507d85d641e283dd07901761a3417a5079807a02e283bc3e91f8d1f9645287e4906f228c41b50758eca1c9435a8788a0e7041405d50718ec61a0c388877a87370e6c837c39d011141b61cb83eea0d71adc25f5069916e206212fc3530726097c1bd5067842e0524101506583f20e0a831c153040941863b382a9079e0eca828c7630e264142822c6792089417e389905e8b9316d438486730b91417e1a8876707a21dec32983aea0bb1d8c345871307aa1dea82dc5b90ba541663e388970f5d415e39b86faa0ab0d4437d50538ec61df2828c68b0ef5413e2dc841b0bb54136383867707921db2825c76706a20eba824c70f0ea9411e45c881b9156206a822c0a9059d410e1a783a4a0831d8c3bd503f86a20abc1d745c9847a172281ec4650c7940ee3d588a3108540e61a883b0a06f1bfc33a876c8f1b1d943c65035916e22d2819c0a9038940c62dd86b104da17e2574c7310f1d18de150829f15d118d631a80870c6d) (ReplayFast.packedGroup 6 0x21943eb487f911a21fa43cc88d111521ae44f889c9013227c4044863913e21aa413c82710c5216e413885a906b209c41a4861904e21e242ac82710a9212e413884a907f209c41f482590c22092402c86110091fce43087f28fd721843f5482d914a20b23e8c8a50fa1208e45188228fdb228c3f646db912a1b6a43ec8910db5192644086488f3f21f432440698f3e01a23cec79d00d11e5e3cb80688f2b1e5403450db8d2616dc86d43a58ec20e921d3c761074d0ea63b083a88ed71d743b547738eba1dca3b8c75d0ee140de3ae90368b8f16d42e351b780aa46da8d9c04f2365464e2de9192a3331d948cc5129809e44a28e4c67f22f1464633f9190873b1d8c1ce477b8ec61dea3c3c7650f0d22a63b288a8a13b014484e430f85120c3a05cc105017143a62dc90e8a153015485450c38d6e430a86ac76321a9420e01f9082a10f00fc843426f80a609ba220c0550881111602a8444887f015421f443d80aa10f2221c05508851e2e3b2878a8f1f1d943c7424d8082093205ec03d017902ee01e80ba846716fc11944038b7a100a09dc03f0275038602780e081cb013c07245f98b7617e20aac05102a9038e02780e281bb013c06e40df809e037a05fc03d017d17562dc85d48bb316e42ec45f78b7617da2fac5bb0be917ce2dd85f28497010412542538082094a127c041049d09460208250883b010c20e43af8ece0eba1d8c76707610ece3b383b2876b1d9c1da504d8eba41322ebc5b90bad176e2dc85da8f031d8c3c0477f8ec61dfa3bcc7630ef146b63ae91aca1cf014c87342c185820af472051c781f6112c2a851c581ba02748e1c09f0ccd470622085bd08021bea8dfc4e309ca00c28decf731ffe169480151bb8cbe197405290d8a3731a6c2f151b787fe10fa8dac6e10dd21d428d9c09f01bd46c6339823d059146be1a890f0a35b1d7c65351ab80aa14c28d4c5bf0cbe093c17b49bb8e1e26ea8d3cea5060a3ee28d2cf43033a39228cbc7290a661b8c3aa4f758e521c3c77cc5490ea92e06350869b17011d6e26e85068eb31d6436e875a9ca7394c77c81af1ee9464e22f84630805461e0cd81af1c59460e0b981710ea9443e354909388de12ea71bd1510056047c137838292db1cac31983990ea5252e71b8ed3037a3dd247cc01f0042064245fc70f0ab21d42436c6a9129520864108829117d202e3ae886c80d701ac2e9c33b221d01ae1ce880b00d6010c2e98989233223e449389471276255c3388705121b0a8448649618e5645b2486c3db232523e61ce880b00d6262447c839705720f5c8cb48f9807a010447c9183121923e68cc806b230e23e41ed89b091f3466401e804100f224444b6834305ee1cac1cb83df2216424c1f988f9070208740a989610af625728d1c21d07e5262601e80410772466c4c4893b079224428cdc34305f9464e35088b58eba22d240cc03f0086464a3c9c7931031461e03591870e0e1d7402185d3121a244448e90430ce221b2035c06b00f2006c8cd51a18b6a219c40385c706ce17ec1c28752a33f1c14338876d8eba1db289cc5bb227146761a182a905ed466e395835122da09bc30e9158a3331c943c347fb911a1fea8cbc03f008246567ce8ef706c23f8a8c9c5550a05464601e80430941463e0d18d3c8edf1d743b750438542410a8c6ced9034638f289cc61d0e4e44e28c5c2d50ccd4626885825506420c2a8c2ced922f738f40d18f3aa2f31aa4364510b8c3a42be35286c4a0eb08f47c748b58eda42bc45a49e393ae38d40d18f3093af066c0d78e2890db442c40c480ba2b218744eb85fb0086174c4e591850d5645e4492833b20ea278c8bd89550d361c7c3af86730b6a1c242e3886710d621b445b889f111a206443887f91016178c12a831705360abc4b5834f077646228c2c955072e1cac49c807900d6456430e801b04de46142fd80430ba6272c2da870906f60d341a8896b0ec20a848c389250ce60eec2e3886710d621b445b889f111a20643fc880b23130ea4167836b034623d28c3c03d0082460a8c2c0430ba6272c01e804112aa08f44929183868645d417b48bf917e43b28c0c33b22d145fe1b3917d90da2234405517b847a25528bcc03d00820cd415282f6a2ef21ac44f87f8a2eb196c3645173847a35da8b8c2731b2d45b61cb837aa2d30e5c1f951598e1e41ba89cc6a50be941be1cb872b0ea5174e2dc870d0c4e174a6c4c5490a5d25de446886c873b0e7401e80430cc2126c4b8803d008625966f78dd7090633aa428c69b0bc11e6644b879900d1204e425820d104e1f822a8c4d70a8344e4034439d8a821b7c373896512ee18cc32b86c9073a45648b3861d0b821ae439c8def1ade03e4428874f1b76059c1a480890aa205cc0bc8d3b1a46012401b906f1bc6112c1a182531b1209f440947e580d21f9411f507390d6227c456506f888200bc19d86f30dce09bc1bf48519bde1b7c37391671ade03e439c8df708ae05a42d284d7108e225c42885428a831b7c373896512ee18cc32b86c922b2459c30e86b90e72128c6f78d6f01f245b43aa8df702d216942a0844322d2040483745419bde37dc22b84a30de21b9c286854110a2225c42384d920e645a429a810122df05c4044507388f210fc85480291bae120c8398ceaa2db37bc8b68551011204042568d04a2db37bc25184430952)) (q (ReplayFast.packedGroup 6 0x20d641a87a8a607020c2b0530180fa1582009c13f0026096297fc6dd0dd6141297ec64b0cb2127297dc68d24ad4be60be8560881717f420552f78e9e18f2868c66b21a14bd62278798a5e71cc43c550b78e6e054c85b90f0a5e31cd4358826d0be94bbe328866505e90e0613e80390092057488e437987021bb41bc438d8532119c3a7863e84b7089c02e805f0fe620543f5825b071a17fc12152ed8ac21c3c39386faa5d713a427a86faa5d3049404a83ab032d1b6e43b86daa5cf172c20e52e58f8e050a971c1250df54b860868132a5bf04cc947888ca5bb08b412752db8b9e18fa96cc37306de1bea96bc3750df54b5693f8132a5a7043c0d18132a5a31ec442f52cf812a02ea3f6c0a103211f8e12d87ed0fc54b3604680c7015a4b2e5c687aca59304c49478140a58f0d5401840c9811a0322958d2b10f5d1f4e088818702821f1c3e947a1830e1f3c3d04785812603f406f46d7a06a41a43c246d38ec21b4c43f881d117a1e12369c6d30dae4b168659047a08e0e92961c28f049d4346868876aa5831cac1bd52bf83a6056c95981110f5e1f1c0a051218086448295ec4570b4a03e42a84d15806e00ec68a52bb90d61d0295cc57b19014ade83985c4a56b03b40758f68a56702440634e7f81f203bc73f4fcb88ae11447e552b18f8e04fa957c7350bf14ab635082a111694aae22b8de89b27376c6c985df1be54aa68df8532a54f1be429952a5825200c283dc45d20f54a8e43588baa543089c11f529f85c2093294ecd1f06c6361294dc6770ee14a663b3835120ad4a5e15483b2a30f461c18d5295820602fa949c0ff01c54a46357826b0bf14a3e3dc87c4a51b1abc333528b812a0642944c09b03214a1e07e80bea50b077c740436990120da2941c27f22394a0637f876ea4ff1e9c3de527d855e0eda93dc6a116f149e61368382a4ef047c0aa5275916e09bc0138190a4e71a2c82052718d1649be1ea9040a4db0f44329904aa4d71abc399843b0be549a6233863ea4cf08f438485c6a4cb0efc44852558e56495291bc3cf2451227e1e89237113e4102931c3970e161d52930c71b1125497e0838222a4bb0d4c137525b872e3dd292cc2a50635495e1528666a4ab1c3c5e5525387561bea928d0ef0ccd42d63c5878d0dda42d2927c3c514fd493623792218d5e4882923c7070cee491a925c7250f15492633b876a96ff1a845bf520d8e0e4832923c3c90ee542b635190aca48b0ad41d952438bf617d2920c3cb247f1c1c3b7486590ca229a88fd11f041548f63cc87aea477199417c4c0d8206126a5e9d23b17a60ef4606523b87960f145c7523980fe020c111489f8c96194c44f52378dba1b9485a878e966748dc1e583c7166548de5e983cd15ed48d6040841ca4671374297523189ba1412176c2ed0ccd48be3dc8796a45b1a1c2ed522b8d6e199a914c2a9075d489e33887050ed5039604e80e4a44b0acc15a90f4a447025c83c41c591621f5c0e25221887612d28e8c61723a1487e4148846a17742ec3b6521d845a092a90dc3fb087948663b6912d074d485e26e8500a42b072c7935213823e4272908c64b0ca212d2907c41f096948361e58772a417102441a8068a4131a0c38887789133212444c44198d0a106482d5207855e0c7a8f2c68323c9481604d80dca4071c2c8d484670ea9480638785590ea947fe3c8889aa3fb05fc2b051fb853218e28fcc7010bfe1d028fbc8050f3947d60bb813aa3e70abc1d751f1813603928e8c68523a147be2dc841b0a0e47b684f813aa3d71e74402832ea3d315bc2d951e782861f0c3ca51e58e22416a8f1c56f083613742a287150a01440e23786850ade440a8f0c6852205477e04d80dea3bb11bc25a51db8e4a1e3a8ecc339066e022235ac6b50f1940ce1049032a3af15948eac6750ed5474e342871523a3106c82d51cf87a241c28e6c6832161472e3449040a38f1a242ba8778a38b3a1c0ea8e72a3730a3c12951a98e161d4a8d0c2970c7146761a0833d0111466e3ce88050661461e07f8088a2db14f439f5157852e18f289ec725224b1acc3c751118202038a856c29d10fd12de32c84b6a0f70fec22050438e12468271bc04d238d2bd602791c493af16e48d448b786aa38da3c4d1510f1122ae01e907a914b03e489e48a38e46449244fc765222122762db91b8912f06cc8c348958362275a448c76120852236024915690a316dc428488b8d02466a441c6812339220614a8af490fb0d448b6450b8072142a438c05121590976156825c8b8b16d42e24131806e04c22f0c5b70bc1090601c8240848700e4121423f807208fa205c03b0815102601d8408881b00ec20640af806a02ba055c035015502b601a80ac816300d405841438092050a0a0c0490281051e0248146828b01240a2413f809204fa09ac0370269031602380c48193011c06440c7808e031a065c0470195096e025825a84b3012c12c4137806e04da207c03b081d091601c8244826700dc0994429809a10a2215c04d0855109e0268426885b013421645e38b6e178a3fbc8ab0fed21a6455886890cb22dc43e4849916e21c2418c88310611fc644187f08fd3220c3f447a791061e9a3d8c8830f6120f644188489077220c41e482f912e20ba3f7c8970fdd1f1e44b87c68f77225c3dd4829912e20ea406c82910191ff641487fc8faf) (q (ReplayFast.packedGroup 6 0xbd2a10c09301c1365e0da8cce9b17362c6d182751b2d362e14182791b15507e2ce859b1bc9507668d85a51a31506e3e48140a833358c0cd8d4ea82f21fc40e83a8a82b29e46ff54138d763682a08c1b31a6929e62dc85bb14f1503e0ad81611a664f4468d540d8caa197425a8d2f0952502e2898c40a813057c28b940782824f8e8b2853e94f329e49f18a718c0218245384bd18bfa2f42a02c0e92239500e4298542a803421c0378860a7a305b49e853ff8f5603129fec7a304194fee3ec87c3027d4fe62dc85bf1d4d299e2dc85bb14ce17fc53253f79b6a1cf46f853f5995632a43048cae995717fc3008caa900f41a440353f3804a02ea9f8cd451a7e0d8468453ef82b605029f6c04d009234ba9f5c0bb27d3009409d53e79bfe37d439e8db8a7cb119c31d53e38b7216ec53bca770bfe29ca9f0c0d109754f7e9ef85a50b4637c29efcde70b4237929eec5b90b7e0a4c1274345868a1b229edc8d311ae022253dcdf51bda16946b649cd8dd21bdc4e64861807e218253cc5b90b7629d653a8a7b0bfa29e21d3c8b910360e9a9eac5b90b7601cc0388638a7a70f6c4108890a79f37e46b481a1036625246aa8d1f00de421a9e5d3cb19c606bc68e53cb836606dc66749499bf206844a453318f324f328fbd1f7065547068538316a22b161455b4ead8b16310a753c291049d0cd619a86c492a70a2413749499aaa37e40d981b71a3e3394430c119012a436240bc085010618e23c0c7110f011e6e34a87192195184e5f6857b17ed14b6230911480af012402b8e728a571e6c29f44ffa43e134a02dc79d102a421202cc64b0ca60c6a02bc04d00963aa4748852b0bda17bc2f884ff00ae1d44998875280af340c682804b1d220134754852b0be213fc2f6852d00ae3ab41ba826525d6416c2ec8687278d015e29685c100963a441b88e9d009a3aa429585ed1d62177402b805b00b21cf43098861102e0e3a296c04b1d220dc474e8d031a0a0134754852b0be213fc99785ed1d62429c745852d1d5a1cf44a993cb06c204ec735452d80963a448538e8b1a0634140268ea90a5617c427f85ed1d620dd437d92eb09d614b227fc04d1d52012c748852b0bda3ac42f88d051a061b9438a8371214e3a7474584ff1d5a4bac27c852d9d4e14b4735452b80963a440268ea900a23414681837706ea0dc474e89490a4e14ac7ba8ead0e2a429c9e78e8b09fe3ac24a4ce9d00963a440268ea920f63a9c8e0870f0e2a429c74593cf1d6213fc2e18ead129213e49e953cf851a4f528e0c04d1d5241ec74e804b1d2234148e0808708be11849008ead279e4f6685393c727af1a1c82d53cf9d623a9c74585d9279d4f56230863a89ff1c5438793cf0e7a3a9c4a984ff27a70d8473553d1822e04ea88ac28d22294f3e39e85c3139114b61b085c3129114ae295852d0df54f363ee8212a5af427496b53cb82da05c49e4ce6b06c23a729e3c2290495471e38991c6a78b041483c53c386a21cd41be53c186ae0acc1d753bf82ea04ea9dec5db0526416a5a6c4cd098a2d329ddc179210d4d063809340a77319fc9dbc10309394ed607f9204a76701440278204a7631b2c1f48758a75f08749d6c5450b614eae1488252a753137494c53a78d4a187436153a58a0e124428247d58f621f529d1d1f50a0d4e86395837ca73f1c4c3bd46cda2621b2e366864b0d954e7633f86c2914716dc4514ae98d4e2ba29cdc16f02a94e663b59397a3fe1cfa9cac72f0f154e4e2f0873f083e14ec29753918d661e32424c849114d4e3e45788790d794e3621d87330a5d456e3cc915aa7171cac82a53898c121cfa9c3c71320814e1604a83b2a70710142e250558ece415245dc8bb10d61cfa827c715209d4e0615483cf20954dfe137837aa6fb4cfc2e3537b8e6e0df2401c0f3065602ac5c68802a6f34cfc39f53778aea1dfa9bac73f113217829b9c74110d622229b8c67d21614dbe30a86a50d854db63988786a6d71a9c4545369a546432a9b3c21b0b614d961498252a6c7140428186eb09c24d868fa8754a6bf1bac26f875126bb119420e535b8d2a19b426686bca6b30a7c1d253578bf60c8435f53558bf6474a9a9c7350df54d463899052a69f08742d7534d85ea0bec1a080baa6971044201534987960f1459d533da67a22f259ec66b26921db43838b3ca6930f2c59e534790d2221a95dd2bb11754d1630485c7267e1d029a1c4dd0ac14d0630485c4a67f21a444d488f8ffa223a99ec8790d7d4cee38383bf0ed94ce620d8508a66f048409187478e961d1c37d533586120962999c0eb039a082a11fc361047d4a36220843d212a4a32998c74f0e920dc42fa532f8246048437d532d812603f483c80bb0f0a037423786b725f54cae41f87b4a6531ac418b5327804e03fc0fb826701b94c9608681348943192c32c849a893312843288498a64712542468666902703e440984d2a64304c41c5931f902a1efa189c31325f54c7634385d4a63703e43ee8847041a134c0e484a30f094c662f384b3087d4c5e0788035009204343cb87b926214c56329866509394c4e015802703e6063a988c1af02654c3e5c6882d015e103c15c85c104a54c36087819b02654c2e03380630f7220b4099801508114b9e232867f25cd4c263a792f7260f19ec31d53058d0a19fc1c644bd907e1f3225bc4b70979) (ReplayFast.packedGroup 6 0x4c860b19320a57b05a495e50338ace40ca058c4510161546e22b952aaa3303a4a8c550383be540a8b1c11122c5163e048858ea6a7439c9a954b58b2e52d2a68c15b29a151163269444a62f056c98b533382ce4cca4ebc64d13ad536622d9526a8f7058ca8d413182c604c2a3bc0ef29b151c60779476a85703bca3d540f81de51c29ffc169281d4c460b09310a59b03a4966423f84fa08fa984c46726114bde14c92f6a3f31c6c8fc4835852620d29b7c4612a61173e14985cea5b70a4c96d52a184e64a829a0c66926814c66326942a9147118498c469d8d3a228a95ac67b26dd4a4639a9290819303a4064529f851e4a7a8e8c0ef256939fe07d8e7e913b1c348e8488d8e3e227243ec1591119214638f885090031cac43e432f81da0cbc9ff8800aa7303f4a9c546b812651aa02bc04700ad508607e9420a6ef1a249bb521b88ba486a1cec64f073942a622e90a8aa871adc06d831eaa8341a41d246418c82190c9625133852a44caa9fc28f049554f614b863eaa771c542ec54cba26218f241ac465299502c607a8483081e20d4058553981261e1435b80dcaa6f07e4a9a86b7240954d60fc91deaa671c342ea55318bda10faa97c4ad03da032aa96c6510975173e2e7824eaa57166425684d2aa531a04363552782d61cf42a15525807620bc3cc800b0811548e08294f4aa430404902551fa076134a187c027061e51faa8ec65b0cca12faa8dc361026d546624392ccaa2f1ef409a5515839a3832a89c64b0cb60bd2011c0230839544605180a10ccd02ce0598030aa1f1aa4237867f0ccd54360808af4aa17433c36055098dc61bac3aa550795aa31cc2c38c56a79b03ac9e65505a10e140aa81d47502224ac2980c7ab0f86031c006813e863b02049804315863a196c18a47818d061e02a80c2a50666016417c54ff8c3a1d62a76d4ed092d53f61e18a26a9e30d44a7854fb81fe477aa7cc6e506f953de08194f5812a41e2a79c67f052e448424b54f1872e0df2a77c66b267553b63469079093150de0869436a93711441fc84a929354b860ac92e0a92752342549492a9d70ae412854e9887a520422052e3824e4b8aa72c485037a0234a72504f8d0a413aa73c11b2179539607480aca9c70b6c33354b387f252ca2c6c5950b1953863e48142a9bf089c12c54dd8076114488e53fda7fa02b2a6dc45f011153660489476995732ac64a54d7809a456aa6ac47909a5534e88e87df041953460cd81cb0419533e1b0945485fb1f2409f42f385e6194c17e54578336515aa66c17d28cd4d4e015826f06aa4d4aa65c5cf0c7553260fa932ca98f451c10954c5834652daa61c4610881530638a824ea97f092c9eb824ea97b124405d54bb820602ea968c10320f1163e07784ad0b2a031c968858ea97303d424180aca96f023c05654b582c2075ca245493908e21144148b8d292652ce2258426a2c7056c0e59163028152c60ae8285295f04fc1c7944d902a1f2aa1bc159289a50daa56c0e9090612b496654ab83e649daa54c08d01d2031aa53c6270cf61b12a52d32f02a9446e105911b071d528e22f843ca9431f6c10a5449821a5122a4fc09301fa02eaa4ec1f928d9526e28f8426a9330a4c840549789a6211c421882f0f56102400880c6a92b13ac27c92d8a927004405652f5809a4bd2a48c01900420222a47c017003e0222a46c44b0952134a98fd31f026d522e24380ac87fb0ff420e5489801a02b2a43c13b0e1e427aa42c04d07f2482aa41c2990c75520635785f4a61b0584986547f812e0264333547d806e08543ed87dd0f721e640048132a8f712b40ed80c6a8f30c2406253c7850e4f1aa3bc4ab018d51d60ef92b2a86700dca19547383ee4cb2a38c08d090602ba1a2c681068951be2b89350a8db05cc93b546b81fa41e2a34c4dd0a71519e01e8103011120e622483f9084e10244168838a8cb1bfc3b650f98cf643e2a31c4b10966199a098c10f06c204c2a30c02f086e09ba168c083010a17b431e42c7858e190c16852db88ca4b6a8a4c20d229214faa2fc5cd214d51763ce945b902a0e2aa2cc03902be012422d9282a8af056c08881cb22c604fa8b0c1650266458429f545584fa0e2aa29c26f004e0372a28c29905221752a27c4dd0a921c3c28352df82b204340f181a725bd51369478132a89720ec88e8005084d4cc607b9330a89306cca23c20d214a04ca706c0910189225644a8e0d033e38524f3c9f913d60f6c4f354458cbe16e42df942b017601fc082824f05e921ce28d8d3690d321a443954438136436295fc0eb257d50fe6a885a51a9d50ae32f943e9b5b50ac6ba8dad06c63442a20c0eb19f949be34586e124dd50fe17d92c305f150f635d8d62a8771bd437084050a0d2e862ef8ba0a8730564a1bc10d027d45c62fe8c3c979316e42dd8bc5978a2f243008bc69ae335c48b88d84a86b05a40b08d1aa86744743de8132a86303f404980dca7f74fec105542f808200f417d542d811e02aa961c5b90b7e4b0a5e8c57508392f3e5e88bcea85750ac689835d1a1950ae1af83611aed35c613f82791ae135ee01d80391af51f9611387e49b2f365c0d8819f1a11365e689819b1a8d29ae07880f919bd299e5338a6a946f28e42ff8a3699b7365c66d81af1a25365e0d88d96a853007c03680baa84f29e46aa54259bd216946f95423a7f2)))) (q (q (ReplayFast.packedGroup 6 0x45e2b48c659093d5a3e3b0829f0cde21fab46c185159d5a2e9a09389080a14ec28053898e024e2260ac4c5099a30525cac4cd172959563b19654ad13118c2844ee38cfe119c2318ee327394c2614c9308ad0f15142d44a03ad0e2bdc1de8a02ad0f0eec1e08a1aad0b036c19996838d6e4962b40c58918e159fe10e956cacfb0cec8d1567b883e2142b3cc5330e6642a2b3bc4dd0a8a14c429986dd0e6642a4283522fa45e04d2b3ac6010d394e3626e8545271959ce21d8538ace31aa49ce566f9dee3b640cf81b51d924b3c70e566d877a2a8a5a0c3bd168159ae33f85d2acd31ccc219852e85a70b4c1718666accf06a471e56658d02174ab31cc9524d63142b30c61f0e661a9421985f2aa4f0ceca93565f8e7e14ec2d5565d8cc60c6ab2dc3c72cb30a74191958cacaf190485d56558d6e495a165c29d06460b2a896c3a5225a1dcaaf1c6a52bc5594e345877eab431824ad05651ab0217e2b27c66b0ed5593603e834aac9710d42015649857e3982b23c17b04450da61b488acaab721acaad561bac361e6a108c02b031d083e107805d04214d5e1569356ac8b0f2485d55e38cf6578a351c2a10d45590e30493792681590630085e0ac7f0d0c8e4563daa22065ab1dc5bb0c6a37fab1cc6690646499c8bbd1772361572639a95c8ac6f0254a5d563586420e141f9563387b61e6a8bec23d24ce45f41b5563187be432a403c34f053e08f41d4880706d558be1de83c115e558b61a78719258958ae0cd8f04a58b0f6c35082a125890e9e0c283dd074e432ab14c5c706b61d02b13c66f0cda2c32b12c0db0d6e588e88296218cca0c6ab0fd06910cd226612a8898ac3b0ac418f561b9172206c9ac46a38d4611b443d5619840e0fcab0bc0db040558568a38144ac27196c17c561186660bdab07c68105f158362ff9266ac171a6c2f25609a07e4f04137560785420ea2654c609195121961a78865267555c615283332af9175612595710ba954ae1ec952aac0b03fc06f5603820e5806144834aabff57fc5cc52c786a64b1aaffcbbf09862e7aafec53908be46daaabc3532ad505b60b69556abf702f4ab395f9856a435aafbc58918cd57d635486c6a22b1a848654ead9d5a162488a4ead9d5a2b0aaf9c6950cd642eaaf8cac91916162c62555ef840607fc04d80e0abdb3a840ed8f72815f023407480aeaa9b1aacaa655eb8dc614e2af4cf831e0e06bc73055e79d4207b479255e5875a199aaf1c6150d8d578633f9590abbf11bc24d55ddaa22569aaedc1bb1c4d495e345926f24ad576634185daabaf010c02085daabab08a417b55d382a2139409455d18e6a0dea930c5b724c1203640688b2ab9f1ba41a890d7031a45440c590d8ab9b1eec42355cba8fe02f2ae4c6af0be5571e0c28a628a2b1454449535784d24d5aae2c6850935570e386956aab8311643cc55bf88da21faadec05300aa17e2addc66505ed1fc612c87f10f9156263499588ab73021c13755b7845209baadac6930c021c6c2f155b3a29608329fec08f01e206749fe55b18c021c6c3a0559f8b6e567a119c353046556be0678108a22708040ff80cf222556b60548e4e882700bc209956aaacb4bc4ab29030ab57211ca46488f911e1b02ad4c0f922c5569e9718196ab4b20943e555a389861af2ad0d341268f4d1c35e559f8e46224a921c7ff10f20c2c35f82552485567612a838506f5566e3599092ab331e6498d5597808200f41795595830a2982ac7c0292b1d564e23185aaab2311bc24e558f805a0662ac6c0a90cf20b32779cef31c9e06bc7b8558b837606f47b855898c021afa663c609198d4d163349344ab0f51fc05d558587a64382ac1c46f2209437608280be9ed7192c771c659092d3afe81f8b729ca73b8c75f81b31ca53d0634c86be9e5f00a486e4ecd80d2212c2694e539d7e069c797494b9ca6252c0d981b71c2d3afe75f81a11d993b8e7b58ee303363d02ac0c055087200c28efc317062a1adc8ef557f82e60552abec26d265149e639a92789977180465d557b80a2013c1015129862e44a418f557986ae551c1db45d58c7a1752abbc2670629416e9de863d20b555c6ab5808708ca55c2abad0e904dd55ce1378378aae3092c2ea48998e361a4c30085e311321d0281ec5d5207a176aab7c68705be17542ed846522ad55b606d8200aad7176c9de824aa20b1adc882556988de19fc887946b0939559e04a80bcaacb0a64230863eaac70d0c34086c8aac33e7c1628e54aabf05c40aa555d84da1cd4978837b0bf6556e1c28740a6af1ac418b93570be9556606884b6aaaf045c0aa4233855a099c11955558ce21c142e3555384d608caaa8c6690c1225dc43c934109021af2aa7c68105520bd295dd2bb0f35505e3b09416a67b1a54334879b0c124cf2aa0c29d236144ae35892f104da17ec8954645914e1914aa05189a31244e2aa6c2a50d02199aaa5d03125e25526230843caa8f009c0158190a70b192c36e878ea6e74dcc35f4e3f81520f1c71f4097817a025c9c252a3a5461e6aaa2c3c9053a0c8c82691b12a631ff445950bba176432aa95d33b225a4992a93c21d07e14d661a783bb26b1532e1c283eca9270a5ca65547d82c251f2976c5bb25d947be38a91eea79b07649e6544782c2511aa24c15b2891521607a9492a8971124a42535f809a512a274c4e926bd) (ReplayFast.packedGroup 6 0x18d46e39041249e332aba6c5b9197a16ec662865f0c9a0e5c31a8c9d27f22f542ff8d851ad208f41f283e92e970bd459a57439a0237441838da2ae7b16e4ba65639853a58e2ae7c3e30d914ea6329865b0d8946be0788161035e082a886c6ab21810a2e87b8351221a0a2cb9e5151a2a23cec0d58e3ca2a306840db8e3085175cfc8d7828b04d61cdc1a89151237e054c0c595810a7147e677d8ee5060e39aa880d1011db206dc70e510183665d2a145d1af221a0a2cb0483d12e864ea4880910d2e7e573c1c29381272a5d345dd8b2b193647e4649574d89ba1c5494c5743a7524404ba1939519494ea6b9f95cf0dfa4ea2880d10d070a1cdc0a9974d0e3e5d3cba89100ae9f5d0cbaa8c9d2e9a46bc886828b2c120ee4651825502a61cdcb87974f115d5d568d7910d05165824ba1973f2b9e1cdc0a984dd253214cc38a854729060f8c365575389ba14d2ba8d74d235e095439b815311425d3e43b960b083e51a2ba6cc992e9a46bc886828b2c120ee4ba1838527020f8cba888ad10d6325c38c974eaea31db433b8b22ae9f1d042fd86caae9b325488691af051658241dc9743070a1cdc0a98c9719321c64b8788ad10d644063a1853b22015d2e0de8e3cae933e0c2ce9026ae8f3e0c81585a5204d5d167eb8fa5057e3972a96c64b2a595d0e1cb910cae431374b90573f8a5a40fc88683e32e7d5d066748d21035e35b2b9fc15306a214b493c801d00f6430c21f97098e6e51a247ac03f007a01047708e41035e3d9a296c9312702246488691af0516439c03b807500f614b4af7970911ea0f1c4aa55ef87920f349ed452da21a0e5c00d91af051609bc0a987372e7e1b8c38a95ef0a5a14e2af7c075002e49ac07095ef07ca0fa47f98ea1060e3f12b9fd1af221a0a2c87393a8ac9300f40208fa92c923f6ab9ec15307620f940ff436986d21dcab9dc5490ea1415e9639056a3ab19d437f8601271e4752b9cc6310c660222b9bceab095e407a9ccc6ff27315cd639b84dd2e4d5cce3548055009e11bc25c57319cba3d740d18f02ae5f117c25a572d87965c3ab95c57b180520361e59241101a0daaa4cc04129315ca6636857b19095c9e02880550a715c963469122ae471cdc1a986faae431c3c94c571f817602fc340947ea9b70154a6d571d95a2160c652571ba15214c2b8cc3c3053e0f6cb8bc6a111695c5614a834aac8b19dcb22571381ba4814922488f8cda1a64191888f2b1943962da867121ca467a405c80b0751411e2dd85b90c7522d645a97130da2411ab89d0cb0d9e22d2b88c6ad04dd5c3e335876caa9317e42fa83ff2a915c36149824cae170d5c15983b6838b071492357098e264ea2b83c3d126ed5c162b5867524195c0e04a8030ab470c5c8ec814b072a0de21c1c151070519161ea96528c831904b2b86450ed94a860ff809b04051f8e11387e3254122162da86a3110a568ab80c635200d45b638e916cab471a5cad156ff88c210fa351c7610d455bf60c283a8a7271c6c9c956fb9f9e170c7c754fb83ea53eab7cc58118ad47fe8ff9464a5471c6495156f78bfe2142b7ac3db15354a8e9519388a6eb17fc9ba56318d4258c2ad1c6092b455bce35484b4ade30f6c99e56ef859e03cc16456ed81f603d4166545ba8b61f2ab75c6fd0dca5572b74c0a91cc15b9e21a84b4adcb1a3424b405b81f6016a529c72114a55b8e08292ceadc310ecb39922125220544877559d8cca12c418f52198c761b2a36ac3c5030a42ec36a9218a43f52cc90f948c95c717f457150db8606436a2f1c8ad10d622bc43b871b0dfa1b9436e85e32b3a1d02b6fc4350a715b7643b85e0a7331c6c335860127315b6e33595b510921daa5adc6970d322d6a65fc6010bfa32fab6cc5552091153e2a79262adaf12d4b6ac45f0881583e1a1960eada74a5471856d18c961e3ab67c11f0333026c0cc56cd88361262b65c3970e561d52b64c149072a0df2b63c5fb24cd588e1ea877aa16f1524931453782a61cdc35b80db20c6080cb1190b704ce0984b6292a90a6e14cc050842f0df20c6c440837cad8b05f4044845f096d42de85b90f12a8610d415892c6ac47036c35b81072c4513962728196ad874bf427784a0832b13740ca56c1804e00ac0cb47e584e61f92009c7c70fde004ab5fc08d01895af61729522ad771c2c3bc54d188c6010c0278101226538360e980eb29a2452c70656b982ea421a917c165021e48ba729c0bd017e559c86e9295004a01f409d8e52ad6f009403e813aa4570abc91556b5aaaa41cc91356b38cfe1b22b58c10d28655836339960cac7716e4b1d558b835e562a209c685082555e61599578aa3703bca8d552f81de54ba2c7c1e70b1d4cce0cf9332ac171c7cb0556af8cfe577a92bc76324ad573e32f95ceaaa70d4caa952678ce6499a97bc46725ed498e3959262ad5b4204044804f096d5aae03f863ea2ff19cc933823d22fd4cfe30a91d2a3f319cc2ff9267267e47e2b54d5ef0202080ab53c3bd07822beab52c67f0d8653cc36455d78d06575a3c9c79320895a8e34986bca593043496456738e6659cab50d0730ed55a7e1fd841ca7af1c549eb43358d021aac19a569d81a20422b4dc4cd0cda1b02b4cc6950d795a5e078911e961f19b458753838bf64e0a928c6a924a1501e0af9406ad2b08a42e755bf8cea56fab49c3430d02)) (q (ReplayFast.packedGroup 6 0x197437a85bb0976358c85480ef095a358426a84ef1aca29ec29785130b62310a693c5b90b7a02542489235297913562dd90a91ac2342c6b18d67037a06fc2ca8cd51abe5af4bc3978d1a4e147cac985bb215242446b08d0b0dea1b84282855509a95e36028978caf0f1ba437a9787130a14e4bc6c11f2e055e2e0be8222a9c3040c11144d58b7204340ac85bd083a11e4a708d630b7216ec41e935f09aa09c431d89d8a74b1bd42dc85bd0dc211949d257839baa13ec6fd86550cba5e0c4308055096a5e044c1578983e6088abc3c6e90caa4554bc2c78f04995e0e32e85631baa16e432685bd093a10740429086af0312b42578dd8a5974b2c055577f8faa061abbec51b22c55dee37486f500a2015429a577981b20c6aa01d45928055dde183832ea7eb16e42dd93f4aee31934bb84a378b7216ec51b57758b4606dc51a577394c215945194c278ace15a461357718dc21de2bb7cc672edb29442b48c70aed71bd43708500ab9f013cae7576981fe088ab81c5bf0b7a00f4b81576785120c3487357658fba2044a67c163299d5d8e3dc930caec303e41065759895a0574a81574b85d651aab86c6e90dc25c343a956a18bfe17f464e561f83a633c2679ccf3253b072c0e68ceea19f1afc867970e8e8b1ba42dc85bb0dc21d143a95137a53a014c32a865f226e4a7637b929c99e7349c0ef8cf2ab9f00fc2df85bd0136046401855c7ab8e2b52a1ecc1117b22e4c1e28a20982350f41e583bd182150f654283bf145d4fce9e89116a163193485852bd8bbe37626adcd5b1ac14aae25190a8a1330a5432e86f50c9a1b8424e8505020a426222dd2ab08b611646f252aba55637ca2efcde90bbe36426adcd5b0bbe35a26cccdff1b32177c6f0529da2ce49f28c7cdff1baa170c6c351678316063486c515da3ea15bc9f946c585321ba42dc85bb0dc247ec8b39756849b1b8412686c50ef64574bac515f8ffa0b3a859d2672c3e4d626e3c4671b19370e8c78dbd835e06746844d8d852e411a6bdc65d0b7219342de8bd11977127420e46c5aeb21b1414c824d0d72195432f85b90c9a16ec1cb863b2ebe4fe423084671af64574859904b1b8e457c6bb8dc11b8636f402685d30d9232ec1f48d8d1abe09cc25492bca2bb195432695ce9b8f5d645ec93f9049a197c2dc90b320965a82362d7592e9609348ae943d0d8a4a746e3543daeb25d2c126865f287a1b146e3904b22bd50f6bac824d0cbe19341a186c528454576bac824d22ba1b1632a864d07c61b128aed7592e96093432f86f70b72371c9fc8d8522ba50041da90b322be50f45ec515faec2457a859c65f0c9a42cabb0c3c907862e4a8aed74b2eb24fe46c28dc70cbe193467282fb058a2ce457d904b22b94a769fc929d17b15d7e2dc85bb05325d7a9d2d3a508395d7e232863aa3ff47fc3a0575d9a4a33c40e98d3caeb70a34137518fa31e342abacc24d2eaa5d62b50d6a118215d66bab824caeab1ba437b9754aeaf195432686c8a21b0cec8865755868e0cec873837aaea337742d18dd8ae9f16ec2de852708815d3633a85650ee15d2e2fd824d2e87195432686c2adff15bc20e56a1a87a2ce41dd8d76a87b330c11e8b38a8270d84990424da87a0934a0986f728875c344b0543d849a277e370906e849b277c1265413849a0e5c4efc9df2c7547aeb5085c4a3431a4c34b8c60a2e71ba437b837c999703f40444367869e0efc1b34cc9a82637e2662cd871b4e0afc6744cbd9b0e36e41b08d2099770a348734bd58b7216ec59ac08100fe18e253fc5bb0b7a5bfa4efc5bb13be18242fe8cc893bf16e42dd8cbb1981277635d8da693b71ba437b830d06f527666b4943d1ab9254e37a86e106d3118c28242f5801a4c42126c5b9197a16ec662865f0c9a16fc17a83692096303c12683f50726276c127974a849b254c32f83692096303c2dc8cbd0b7e0cdc199824d166a2f541dd917292a7197c1b4904b181e16e465e85bb198a1ba437b85bf13b22cd44ed895306f5276e1c28397193a2f5438085ff07760d3c8bf49d993b2197c1b4904b181e16e465e85bb198a1ba437b926f067a332c873837b072e2f5464e83bf0bfe371a4ecc5bb0b7218d417a8369072e16ec2dc86350dd21b841fa87458eaa119c8d043698b7616e41b48635072e1ba437b970d06f50da61dc82f50b7232f44ec89dd13b616ec66286f713be0e141cb974d07c632749fc8bd50e361c042ff8d850476368c11e80f7166a48dc9378c0f14fe332c1a793cf0ce2158c3b98369115e22b4097897710d6466c2e284530e89461e08f944293bf16e465e85bb198a1ba43708753193a17fc6ff42f58b7232f44ef89db0b763314374865f0dee1b84103974d05ea0f9c1be837b02de5c343a98c9d0bfe4f9c6db8dd123d6461c03f826117065d0c0fb920515ca0edc1ec8c0ea30f195432f918721cd47ae1f385bb198a16e465e85ff1b460a044ec89dd0caa197c043844721ce37a417f831b01f647ac0fb81631a3e05b42a690fcae1b1ba42dc85bb0dc218d41468755249f119c31c42f5840e5d3432f904b249e303c64e974f2e1a1ba432f85b90c9a16ec9ee82f524024682b86c5fb0b7232f42df8b352e1a19cc5ea87091b5a0d3c1dd812b22f95d3e103974d249e327437486e10ea5493e32f904b181e16e465e85bb198a193437087390bfe) (q (ReplayFast.packedGroup 6 0x35a410682ff0fb21f7c3d592b3094642a46bd911d007235fca3b8d7c9af709c48738d709ad30734ad995149acf03e4a204ccb99da345c68c8c3d8956204a5f2c037007234325e7cd551bd234dcad488739be621cc6ef4bcd8b7216ec61d8c3d0c1230ca5e4cd511aaa1cf46a248438b762f245e796a10c122f323a8c111280d1b16248949e89ab013c021865d0b7219342de846309de05fc20e8ccb09390ebe26a8d6d1baa1ba432a85b90c9a16ec3708751075e1b1423290910eaa47ec1f486c88d8b1d445f243af9baa1b1442187510caa3754374865d0dea16e42de856f083a117429784b51bc237b46fa84a9075d32ee2dc85bd08ca5bfa421c7510b522f9423285b90b7a107465d86e90dc24244421875493bb27746ff4cbb8cba19349db46c59baa1b143a8c4ef09ee0da402186550cba19342dd85bf0b7a127465d854520f612d4681804f01261e143a880309977040c0be85bf0b7a340c02780930062088c3a8c6f50dee07dc0fa81288d8b37543a886c51975210e2dc85bd08ca107414c88428d8b16e42de8465083a010c37485bb0dc242443aa91fb0d8a5ccc46d4bcf8b762f3c5e44be58c9a195436191b51bfe2f946b2d3f5190d358e22e96fe9ac307dc0b647518946010c32e86f50dee19342df85bd0ea213dc2778369093a340c0278785012607dc0fa92a48ea31ba42dc85bb0dc21d4465d90910eaa47ec1f49756997719543268cba8ea316ec25190a908ca1d446f484a91bbd291e361941489ab291c26a4cd18cd256823a8c6e90dc25d0c3a88a78948f16ec6ea84a321525e02522d74314f1282e6f484ab1bbd0cbe046832e8fcf128c2bf95f08a1736644cf44d589aa375428587e71aba35824ecc6550cba12ea3f3c0c11baa195432e85bb2162030432a865d0b7212e4522865d0caa030425c85b91baa1f9c23280430dd216ec46d8a0b0c761b144dd8dd508ca16e42dd863911b616f420e85fb0cba4484a3393b91af6158c4ec4a0b8182195432f8297051a36746c78319060a282a3f3c0c10caa197466884b91bbe19542dc864d0b76291c3f38a4499771b0c8da9414949b0564b5847d38a3e1f4a4eccc491499254e6f8851b1a69142e26a850a86d31bd42dc85bd0dc20da420e47e78bfa1b0c524450b8cba107c32a80c10972290226acdd509aa142c69e89531ac627646b381a71a1613dc65d84791aba1f9c6b04d5d8182334265dcd630182195432e85b90b7a1074040845d017e12e46b0926f246927666b180ef008e16e42de84ef09f612446b293a51a1610747be81651ad200dc0d280811abe02fc15c82eb05ca35747b289d92335254e69e8cd51b8606ac27d8d668a1713546ea850b12a613ec65d51eba7ce32748ddcdff13ba37b265dcdd50182254c6688cbb23d6197432a84b923763754277940d03463384a058cdea81b37542778d191a36502e25583aea3d7334427786e90dea14ba8ddccdd0346345a668c6550cba16ec8584cbb9baa254c6a780c11a9a12ac65d43af8a2616641d74cbb9a9a19746ea86550972353c2778d510dd21bd42cc852f0a260eba4a9c0c1008616ec8f590a9197601cc223846312a646ec0858117281a1644326865d093a1b843bc940b1bf606ac6688cdd19c2077ca55c51b280d503637a86e90a6a193432e849d0dc21de4a058dfb0356334466e8ce10a365dbaa05cd4d1a9e354c91ac4ab0ee532ee32e85b90c9a16f465d51eb8cba195406084bf0cba16e432685bd08ba32ea285c0c11baa195432e85bb0a1642c625d90a88a1713542854d49989615a462a48438dea1b8420b850502ea524409d4773982615ac62a450b9baa42c4081850b09ee05d427d8773108611e49f548438dea1ba4297865d0caa030425c88431bb2376c8f5903b2a35210e3f3940b1bc91f9e0f380ef28ee1ed4425951b291a16546f847738dea1ba4297865d0caa030425c8d511a9a353c6a985130b2a16a4621450b9baa197432a80c1097242c408180470b7216f43b9923508c6107423c940d1a9a353c6848d5301de165422581bf09a6351c423884310961f9c3d5850b28e207c46a4450b806e022c007907901720ae41758d431a7e09ec285812f00d150366fd81e7034e346468b80ef0b2a112ca8f9476a46b1b8437a85048ee71ba437a8dd50206158c27784910a5e02fc9378de11bea355c6908513034a1dca8f5c0ef256651d40e4816d281942c68588deca2ab1d5484850b18b76128c85484ab1bc1424632a85b90c9a16ec31a8d8d0d9113560608dd50caa19742dd978309aa12ec85497810dd24244bc686f50b76375432a865d0182025425d90a90a72349c08180bb29ee49bc8aa97850e421e0c2dd8dd52152311c0be853b0dd21bd429c865d0caa16e489a90b1189a260c2aa87052d4a314cb218c50a2ab195432e80c109763102848cdd50cba16e432685bd2122254c65d50b1849a1ba437a85bb215214e4851d0a322a942460608dd50caa19742dd84bb21525e046ea84ef0b7642a437a86e90a5e31146238be5075d3126382867123d52f966f685991be90ebe6ea84ef0ac6310c858865f0dee31243b983c507720ebc5f24c47988e144c28b8d2e988f376c28f8d32988b05bca5547738caa16e432685bb188a311c62486710e0a1dcc45789770b8a17ec2fe85ff0d8646d464e44d5af0603046ea86e90caa) (ReplayFast.packedGroup 6 0x1ba437087571bc23754059845b1182231c27d8d1a918f0ebc07880351baa16e42de873d190e358c27d9141009a345a460c8c3075e03c401a86e90dc21d5c6f08dd50166116c0d788c511821cf4479915a918323046ed48c58b7216f422e841d0ade299a461d41f075d230614283af035e03c401a85b90b7e013497a87970f4a1ee4988947b001a3604a7580aa90c3375427d80b2867f2744b5089c48273076c10640b381660ebc103865d0c9a127409c833f1be2338424285b32ee90cfe1d7813901f237542dc85bd0c9a02cc32e849d083a1174223808506d24f7c0b4833f0a7e214c8a687dd10c2230446181b70342421c66948c399c6377401a819d009a354c88e9083050a36d2460c0f9042921861d780f91baa16e42de864d0cba127420e846500e6010c4a48214867f0ebc0b481391baa16e42de864d0166197424e841d08ba1194223808700e60da49ef80430b76143419f89491bf2377c4398df502da28e40e4842510250cfe326865d093a1ba4370833f050a09fc41a88610eae36d40db8485146e28f2430d3f91ae235f428d83711a5120d666b93f919b10cfe41a85b90b7e0cfc1278d98906b4f449f6433f82d203e4326865d093a4f7c88e88530a860cfc28d93d11a710cfe6ee8cdd036e121451b41399baa16e42de864d0166197424e841d08ba119422383af27be379466f8de91bb205a401a80f1009a04e4289852a82730a1413f8db127f235fa059c3af1baa010c37a86e10166039c07c80f71ace379c6cf804f0126436405c8dc1037220d42828de9009e010c04990d9293e1ba43708139082e0cfc84c875714f120d69d2829702724482059c6f50dc202cc282460d839a30f217ec2fd1aa6066c68e42fd834206cc68441579bce06cc68c40b381660ebc32a865d02ae573cbc6886100aa5deca1484b908f20bf43068d0110e6282c4bd460d80aa5e347be845b27be20d446086071096215426c8de51bb234c428d853e8c0f01142dc860d0bfe181c46180688c1b01142dc85bb138223143068068918316e42dd86090c02270241ac0552f1a3df422d93df106a212c42a85431bca33fc6ed84ab09a520d632e865500aa12e402980452f1a3df422d93df0c9a16ec41a86c71b1601a446088c7118a33dc95e4835af1a3df42dc85bf253e5af46b8895300d206e401c8d7685fb5dec02a80530b7216ec47688eb11ba364c95e88730bfe17f4452415782ae3754059845b075e4f7c41a93f927fe4f4409d810b067e0bf45e48739130a2f3c6aa498588b60ebc4c28d3f229a150c6998d81009200e413f87989a7f1f7410681cb253a34c4a4f847926350bf61d793ff08b64f7c1038dd500864f3c5e781a11be2360c69a945903960bf25e7c5bb1aa234fc692803904fe0124295850d0a3641ec6a649859baa116c1d780430b7e16f46f9898502d2014408b8d690062024c6804835875e378437480b30dc21d5c0ab8dd508b64f7c2dc85bf27a204ec19f8bc9106a2f3c12882eb1aa606e46a34bc99792509a19fc0250086195432f85b90c9a16fc363833f01724a7c9e2841726992f3e1d78de10166116c9ef85b90b7e20d40d0819f04a20bac6e24bc994f2261219fc0250042195432686c7278a041419f8088930b0ebc6ea85bb1a6e2f3c8b1850d20f5055e6ea80b308b60ebc9ef80430dea16e42df85bd0dc20214041806f02ae1074282813908f24f448fa9401049e00c40498835130a35546b48d00930b1ba4370875708b60ebc53c86b9130a35a467e8cff19f21cf445249859aa2353c5e488a4906b0ebc1038dd500864f3c41a89530342354469f94031a49254e6f88d83280634d241acbc903424fda059cdd50dd211949d280b3010605dc4dd90468b571c248be40b38b7216f46ea8465083a11e49d283af27be081c2dd898502d202cc02a90a920f6218425185ab0a1a1f846f38d4f0342295a3f0c45709a644ec29f40b3875e26140b485b90b7a3754232841d08f24e949ef80b31bb2377422b863b00e209c4146829310c2363c6be8d4d009600e40d0915a816726142dc85bd1baa119420e8479274a0ebc9ef82070dd21bd405987e10c76353cbc688610a6a34c428d85b313351f86226804d02d201c41388293052e21846a18d3f00724cc429581c90a1a146c0b68d2481672614226804d075e05a42dc85bd1baa119420e8479274a4f7c05981a11bce4f746c180390c7609c488e852b0fbe14344a98213039205b231dc5b90b76411c31c87390d722292059c183089a01341d781690b7216f46ea8465083a11e402185bb0b7e18ec3f090470c721ce435c909100a2045c05991208fc309c4149919b1afd18ee226804d075e05a42dc85bd1baa119420e84790b76439c35c84d9114a211c4258739229a1f8431d88350a7e0834138850d0a3607243cc816d007234a2873c44d009a05a42dc85bb0c7218d413882930e72150c4268853229a1eac88e931b216200e467a49858b7216f46ea8465083a4e941d793df040e261443090e71aa1466e01c915aa1cf0ebc6f881a1040e16ac52b50b1839a51da4c2cde5009e01549ea973319fe376c25585b3130942464528d4f1bb25df46984f7d82d2056c6994d9d8a3614aa67bc6bb19ee12ac6ce4f65809a012c6c74df59bd212146724de182d2059c6d94d99807200d466b4d69808e0ebc6ea85bb039a))))) (q (q (q (ReplayFast.packedGroup 6 0x35fa02fcdd5000a0bf405983af02c216fc2dc929f09ee36b409b87bf102a116c02f80f9071636c222dcdd5000a0bf405983af02c216fc2dc929f09ee36b409b833f8f72528217ecdd5000a13dc2df85b9253e2f9408280b309de118c1d780431a3a34642d180f905fa01440b9974f2266022468b8d1104e20134225816722b50bf66ea800509ee341c8b983af02b6375400284f71a3213bc68e85a3020a02cc1b4847908c6010ca68913319da01540e98d170896332a059cdd5000a13bc27b83af279601a4b5e80b31a3a06e468940b39baa001427783af036606c46e240699baa001427784f705fa0eba002c3af1baa16e42de80b3000a119420e84fb08f21244034829708b60cfc31d8d1b035e338222dcdd50166001423285b9075e081c53d85bd17a232ec2fd856308b501a66ea800508ca16e42dd80692eae47ea22dca65189229b2034cdd5000a1194034433f99be06bc68c40698dd21b848aa4005867e001422d93f900d1116e4308005067e3754059845b075e16e42de851904fe150c248841d08ba181c1b893f91a1a35fc6bc8d291afa169408681d52955181e2dc85bf1b164a7c6b84543800a0cfc2a18861000a146413f833f04e20a0c362805f06e2181a362d3f91ae5181e2dd85bf04de0bfc1d7976727f2343466b8d791a5233d40ea96bf0bbf4164a1c4543a7f235c228cc861000a0cfc05983af284a347c9fc805f075e37546b88d7b1b0a0bfc13d83711ba2368c69b81d52ece50e468087c91c1a1ec46aa96bf1a4e3392215c19d22c501a66f9827f1b0100166ea80b309f6001468d83af286a0cfc034842d1baa02cc6f280f908b621546a8842b1a4e3382215c005075e375422d94351a36379407c833f00d210b442a8d51006e37cc6ed92f50fba230c02181af262e08346998051230e33fc0ec8dce80d3230c1d78dd5016600146f280f9067e0e1422d85b90b7616f4854845d0946107427d856f08f21244a1a8d1b09a6338430381af108e239c3cc40059baa02cc1d785df075e00142d2833f1baa116c362842d02d216e42de8519006e1e5c0348b8d0f7220fc2a1841d010221cc42a943f08564b3c66f442b9bb24c4498b80151a6210ac1b892bc8a87375405983af0b4a11e42488cdf035e0bd617a80ac8a330ebc0028dd5016613eca0e41718f2e2e3441a4005867e3754059845b0d8a10b40b883af02d20e14002847909f620dc28c86070a56150c2898d168a8710b40b483850c0e45042958543035e144c66e45438e72291228cc0b31baa116c19f86c50b7a16e4002847909f620dc460841d010a02042168171075e05a41c286550cba349ca4f80bb097200940458519006e21543cc852b1a9a33c43d7850d0a3651c469281c902a914660b485b91a2e342467684ab21621ebc3da914d0f32212c29f85430072261c26b85190e764d12460c42d075e05a44398d19006e14aa41bc3af1ace527c53540059baa02cc1d785df0166375422d81710d8a001441b88c109f6345a460c4fb0952346241bc0b31baa116c19f81710d8a10b41d78169006e01a43cc884b0fba20dc67484910a564504439873909b21ae43008bcc906f0ebc0d78214906b0674a5b4607807200d441a442d9eca0dc49f64005875e05a46ea80430b7210b441b887309a6211c42587bb229a150c303800509f6345c01b930d00d2353402393ed230e33ea002c82925ea001421485ff136e15bc4ba48738a26376242ac19b11d920de6ea83af0bbf039c6b38a6b012652f2216c1690a7e213441b885501f203dc6b38dd91b3e10b4bb385de90ab14fc42987e126be3762362cdd501660ebc2dc85bb0b7a42a422e907b0946107428684fb08f212442b788c314d605a429f87e110aa337c68c8035035e239c0344171875e05a46ea85b90b7616f46f4942501f205c4854845d20f6128c20e850d08f21f820b8c3af02d2375405994250d8a33944628de901f2116c6ef804d006a1e643ee820d03921e5c3dc833f09f614ac68f850d10e64c440b8810b02a91b166ef804d075e37540598de901f250940b4845b09f6347c01b86c4867f3754059845b075e16e42de8de1118e230419f8df31bd23394a1280f909f6124468f841d006e11746ef804d0d8b14ac3cb88730f725e349868d54867f375405988c711820ebc6f0845b0b7216f427d833f1b6636c466c8d110b4a03e42488037083a11746d7804d0a561e5c28d87b91a564c34bc68d44867f375405984fb067e231c46086e90dc21d5c1d78de108b61b140598dd509f60ebc4758de51a36338407c8d2711ba1e5cbb1943e91d702cc6ea84fb075e081c39e88eb0b4a507466f84911a4e527ca0c943f1ace23b6087943291d702cc6ea84fb075e237464380f91ace15bca4f8cde867f1ba437087570caa16e432685bb006e2f9468d92c30e7a1b1c19f46c59baa02cc46388c10dd21b843ab86550b7219342dd80470d8a1cf44e489d50d865a82362cce10d8a33fa46ec0b3075e37543cb80690f722154a6c8d1b19c24c346938d50918f231c141828504fe366c9618d74918f36dc140827d1b464b0c6c248c191860ebc0788dd50166116c46088c509f651f468f48c5875e37540d784fb1a3d230605983af1baa230446281af09f63442462cdd50166230446183af01e200d437486e10eae378422d88c529ae36ba460c8c3075e) (ReplayFast.packedGroup 6 0x1be428448c78dba1bac28448c58df2141a461cf33250a3c62460c70d245921ce34682f690c313347eb484b9c2a3b440ce8ec0906f036ca8e95428fe30b1448747bf92c61b144b54711811a03a496596be8c771c049ba46078d6e40c4136959d2209007631d87110c0e02243df80db003a1fc41368441096d20862da887b0fea46c23f8d5430cca44123dfc63b0e22036c3038089291e52443df90628e2318ec3038089007e1fc438881532cee1f92388c7f10c0e1c4404447f18c0e022435a89b08fcb26942bf897e8f7f5cfc0cb47b5a5e209b43a783788e77499c1dd91768e2326442c2897e8c77181c044948f292218ea362c7112bad18ee35a89b1120616242c5899112fe1b143da890307ba18ec4a1891921f626a441093588c770f5431d46c58d6a26c487d89a90d361c7c48189af0f7e26b437f873b12be1b144a147bf807e010ca2747b592be1cee0c891268d8b0f741a783bf2cad18ee152868b285d181e35a89b500a6013c02886072e6a18ec18a837907d2080a31dc63b11fe161447e463b8b12162c4bd460d920e162c4c1460780aa014c02786b72a3a0c7a2a1c1012c01150614684610bda18e228cc45d2d3d027e0708029004e027404f90972b7210fa275c18b06b249f226cc035008e501226ac07f01064fa483c445b85120de2216c1cb02b64fea212d14704150ebe27584f90df50e2e16b922286d30d8477a4157800a10143708156867f0014202976a85fb145c08881e3280d0bd60ba822284b750ec002404580ba018402241578dea1422022c045028104de1fc842682531fc409f40458f9220ec2134005808a375400284ef1bf501161d78597008901a688e87c92871017e5c687b905e901160228dd5000a13bc27b83690cba193424e825b067e0e2c02f8de91b4604a41408db680bf0e2c022806900be0a141418d9a80d337542dd8459089e0bf46ec87dd00aa04dc854405f80d2096c02f947d075d01a619f825b0c9a375400284ef09ee0da432e849d075e017c0b08037008a11e4034815703665e3422c8da1199234d414184d9009215021c5c6550c9a011419f86c704b6375400284ef09ee0da432e849d075e017c0b0803708f216ec1c5842509aa04a422c8d6508b615140d9907b199210b489f412980be375400284ef075e37e409481b3009a112c28c44d5808a00146ea86550cbe16ec2df82711b16135418d826e8a330ebc02f816110aa29346aa978d1a6d116e1c586550c9a011419f86c714f104a602f8dd5000a13bc23183af1bf2377cba78128884b0e2c00286550c9a011419f86c71baa13bc27b83af02ae29e46f4438b9bda16ec6ea80050a9241ec32685550caa011419f86c713ba31dc65789bd14d20ebc02f8161006e01146ea800509de010c0d989491b42377414184251c6d0cfe0028dd5067e1d3cbaf433f84b619346ea800509de13dc1b4865d093a0ebc02f8161006e118c2dc85bb071618d45ea86390a925c34138829320f63d9422d833f00d206cca7a8db51b0636546ee82b906c2112c3f2433f875e017c0b0821528fa1f6c22587b9067d116e02f8db11afe5d9417e438b808a5d5a19fc05f1baa001427783af1bba35f46d781b328f50bf612d83af00be05846ea800509de13dc0ab821484b701141d780f901ee367a09bc7bb0c9a375400284ef09ee0da432e849d075e017c0b08463008619542dd907b2e9e143425d809321b2042c0999411075e017c0b092e4808b375400284ef09ee0da432e864d008a1272094d4b51a6d02ce078930d24fe20d202fcdd5000a13dc6904045808a0ebc2ce8dec808b0114b5e81050b7e16e494f8dd5000a13dc23183af00861bd437b805f01f2359c68c8d7f1a9e013c049976729a24c3486c8d911b621efc094836102e6022414b825b1bd1017e02296bd1baa02cc00284ef09ee0da423c83af00be3464684813719da073417e87b50f56212c3ec820d00ca134c6ae84ab1a2d0bf61d781cd1baa001427b85bb21624acc9558d16826f16fc2dc929f1baa001427b805f1a1a346402296bd17ca02cc277836908f2118c1d780430dea1bdc02780932ece534486c8d0f1a2204a4025827302ce5d3c68b844b2b31017e0828dd5016600141d7804300be013c04994d121b2042ca2381c913b6037202fc0452d7a04142df85b9253e3754059800508c60ebc021805f226604dc17e833f1a4a16fc2dc929f1baa001427b81050086118c89980452d7a4fc46a786550cba16ec0b9974f011212e414b82891a8235346aa84ab17410cfe08781cd288d0bf61d781611baa00142318cf919e233f467a8cef04fa5d3c67d804d0896215209bc3af027a0bf202fc3af02c2014402a813700be0bf60869447253a587a02fcdd5000a13bc27b836908f20ebc6978cef1a4a112c3064045820a16fc2dc929f1baa02cc0028463075e010c32a865d05fa017ca6891331ace014402a84b9008a04dc19f8d2f19de34a469684ab06c624fa19fc3af02c20cfc9704137875e359c6ea800509de379c67e8d3103a65122022c65d0caa015425c8053008a01441d78d6702c2375400284ef0b765d4409b8d7f1b8233f4698836303a64b244a68425127d04de6ea800509de0ebc2d1844b1b0634d46ca82731499017e1d7805f0b3a0ebc17e81610b7e16e494f8dd5000a13dc6d680b3026e1efc40a8db128aa)) (q (ReplayFast.packedGroup 6 0xd743f8436986d21efe01989aa86d301ac190881914720c8c48c407780f200cc03d806b0d8a1ce431f8719147201dc01f80410f7e0da4190832310322704488890f0e0218241ed87f925760d741af8ede8f7f1c640198a3912ce253c3fc83bd11dd0da603586c50e3228e403b88c907aa0da43df89470ff20ef4474436980f200cc03d806b0d8a1ce431f871914721a8401f87010cd2182499e86bf26e60f6c444893b10c60da42e348c9806628e403b801d00ea01e41a588c913825bc448848c980f200cc03d806b0d8a1ce431f8a3900ee23243df894707b6586a464c0410c124cf47c683db047a24ea410c39710410b0e0d18f42806700cc035c077135d00ce019806b147201dc01e888305860afc72883d1119e08f446487be919f28e401e893b11930f6c72a42c380d600cc4418a39053a00f40208e411f3a0b0c1e8888b12760f6c7cf488b80823e741e886c514721a8400c88e911b2222c1ed834f0dae1fe43858717208500661e8803d0082390401f8ee10032005c0d181971e79222e51c88d92c5a23c2441c03d00820b02019c06b0066250c1dd83c711b201ac0198943078e0ee451c801d00ea00f400b80411106208481c956107be222c1b18f8f1c820fa47b3816121421f643e194391e3e0dc47c383091d1607e406e488b807e00f40208ee1058a3872441c03f00820d741af8ee0904300fc0208f9706c63bb2019c077104200cc48389ca8ff30d3c962403380ee20844aa88c9147201ac14e803f007a00cc020823d23621fe443185c924ce11544418f8f1dc239041f183e71f2e3e7c47a8f6702c60a141ef9696910701047ce4821a73e28e4350806b053a1b1403b83d11042251c3df83db26b20d3c40e92c50ffe1c6438f830b138e26444df48218ebe28e4350806b053a0f4401e8041008619cc44588830fea08f44108e4108fa3e823faca39053a1a84469893b0fea5632445c06b0ebe28e4350829d0cfa250c339803d00862084235849a910728e414e86a1127a25648d887f587b61b5c3fa406b80ee01ac9cf803d0082222c492487b8cfa1c2c820406b80ee21ec4928681110601ac4f0488380ee00f402088cf110625aa467c719077228e403b92c5069e255243dc3d50cfa0ee451c86a1121e0f4448883db05420d3c44892c5103a1c6438f87ff1246462448f481987aa565a1b4c35d06d11f9638592708c930efc23f452daa62596a23fc3db13b901de23f801d007e010c324881910f6229c81a8077125625cc2bd896f289e25e438c879b2c620f6c47d973f12b101de32489a5119e1c1423f866b1472238403b895f078a243203bc649130a11fc02080790d7201ec8278043007e513c31f88cf0c92463c26e87e510f622bc43c866b003a01dc03a8019002e14b494c8223032213c447a897f0b8640b4b4c85a51f09233e020904f134d21ee021803f103211fc3f28563244e593c37f887b008225e482789c69033206449488cf115e276c8eb48cf88fe00f440c84cd12523974021901708fa01047d28deb0d2a1f942b188cf0cd61d7c00e887910fe1af436085fb0b8654ec4e3893306021e6a494c81908fe1a543f285630af61334335801d007e010ca27892d12821c1cb2788af114e21e483486c113a20c8c4ae9381122d233e266866b003a010402188bd117221e43c886bd0d82261c3b885fb06420ee4a9d959712660c8c48e48198c9226923f2c64908fe1ae403b807500f201ec3f288cf127e1c5431f89750aca206464345658aca133481348cf807e010c43dc649289e261240cc6091371192632488190ade25c240cc6490fcb00f4021849912e11926324847f0cd61f94b27856b11c11f9637f8705135a269c40c88c111c2158c48c83cd0ee119264a188a720d222bc3fd847f003a24c44e8895f27022384b2d891888ff1f944d5447b879219d42da823d08fe172423d9247115e1fec494887e88f711ec243915f0c9111fe1e4867510ce21bc431887b0ffa22b4167847f248d1f96483801d1262233c48c89a700ee01d403c807b2bde0a7435087e50ebe01dc03a807900f6467c87288af12ee2624054847d0b924f6a4c4d19f115e1fec3f2829d0cea0b3c11e8942925311f416748cf8d021f9433a8a37119e24a44d0839f13124ab24d0c03d008226841dc888a934324a446786a1146e1a043f286750ed242ec38c872113aa01ac4d049d5807e00f402080431106513c4b449298e0a1c1c4ea48cf946e1f9400e89270e0e1a0433a803d0082220c1a1898912520bdc1a7829b119e15ac8964a3794720f6c51b895e947300744984a37807a01044414a0b855250ba4eec2a12e2d22d61e188b48fcb26ac3f289dd12e11f963f2897093bb15bc8c849db8dfe1c1c4a849d5920e251a4e8c3db24c927261cb8758938b054c1bc49c1924a1b1448e49bd8d2a1afa460c041008623024dbd24720e617224d4c0a91c81264612a9138930f1c148eb4985932215ec4d2497f807e00f40218efd1cb6068c7aa497b8c7e25d601e80431cc6406c241902892c708f4b5a4789855e449c1a890fb04da1cd4aa1878892a708f4720494d8c0226fa3f2c03d00865abc3f249498dfe0d8c1b091fe927f01dc01f804300f6140c9a18508803b01dc03a807900f60072483c04100861c5433d85da920716d48a748ff847a38fa479c66b0ee123ae0f18e6e91bb) (q (ReplayFast.packedGroup 6 0x5f4467405f81e2017a216c111085900ce14f803288f71d7423d493d8eba43922d5c6730b5524ee3b3922a8e770a7c39d493987c65d5249bc16f2f111f9e3c187e6926b1964aa449338b7e5c8a3f1c7072e5909ce13987e2926311bc9f0492d8dfe5b6a403c3bb100d04de2248136814b11dc0524543861a150a495c27329bd138e271964a92531a545ad492781d25afa492c3552ba5248e0fa93b492430cdc1308314923f0d0c1e7954e923b1d74adf491b8e1245fa403c709100d246638c92ba922f00eca2544e98dc613a248ac01708ce0a5c598401ba85616748a58138800f120ca9287a5015a001c008801a922707b40ac810d0a3e109ca0d40418b32010240dc81b1eee07c4743481b83ba076c7524643879a0f2451043a58f22206c1a7933b0c860e92488c0170836138487a90df016a127a487d09b075d243679581df1d5d241e26e8549103123ee3258651097123d60b481670e8523c68ee84b72a724bf2477c09103a21edc3e7818691db005c96390f091d3005c855910691c3188485748d9812652ea469c7e715a9233e87e856082e300d40b848cd83960502464c163035e5d94850483b9c96398c39e8e5e884f1ec441d80c70022109a3cbc451007603e40b38796918300d40748794912304fcad283e0911713743948d88910b020403f863c91070de492e837c906b036c35b920690431c6438f8c96903b16142c58ac090331c3c282480981e220d2401c45108b2404a3fac0fb0a551a261c7944d02890dae394870f2e750b26337829d06460b221b3c3bb053e0d3c11e87090ce622bc45688a712ee1fec40490690b920b24b7782cf06ce0dac1d484550502068c0b188ec8c3f3bdc0d78e508bb300a401681968baf1a3415580b505ed0da601c92828537057c0a040a585620364052407b899a130c5f44079855e0c5a03bc68b05e60be4115824e80eb005c0449133052e1d4a021c67b0c4e54ca020c1650a2e07b429f916510f900fe00b805122dd00f60d18130803b1a9430f86c2803700ec2418451241500663fd88af0ee1005e14d8689007a007401f80410fea1ab403b801b0032005c49c89350cd6207449b871b1e1225247d5401b8082010c2ec93850bad005e03b801b00f2007414d86ad04de01d400b407785361ab41b4801b008601e403d86390c7a200c40c4075a0220c247de401985361ab43fa836900ee20744e985fd138d005e00b8075003a00640708ea3003601e400e829b0d5a09bc00b807500320384344803f00823a3c7448e6906060d8c1b08e951d3e0f8c74d481da4960a6a40cc7252da2570a401c041008601e403d88c10d0e18f42eb47f586d226aa3f8c66509351efe19195408d8b1c1cb27401980324e444d846b38cd654aa344c68900321e2c4ab468980321cc44ab454faa6241121b4d36d053500f603a854f06d221ec00e80790e164104345834b007a249c48787f10f7d0da601e829b113e24ec4a886c5128e1a242a78713238e1dec938893d06d2280a344c54f00863fdc0208f9d007a0a6c362807900f6251c2e1936d0c7e401a01ec54f05361b1400e8075002e006c020804300f201ec344803d1f3a3fdc398936d0c7e1ab47f9878f200e09bc35985c31f6e038449983091d4100f63fa86890a9e0a6c362801d00ea00f400b801b008201e403d83631c821cc49b681bb0c7e1ab43c78f9f1f5609bc325865b0d663e1ca1780e104f20d2c7458f8f060e023444188028feb1a242a7829b0d8a00fc01e8041008601e403d8efd1dc2387477b82c50e624db431f878f1e12192c32d85c3285e24723dfc54f007a01043c9cfc51c920b147c746d38cd2221203bc07712991a2614d870b0d8a01e403d91990d5a18e4837454f87aa250c8e388e10d8a269c01e8041123225c411e89a886d31b1403c807b0d7218244bd429b803226c203bc6090bfe273a035c67d0d9100ce1e0823d0f264d6200cc06b00321f9403b895107aa1a2ca1782a912d200cc1de88f0806728e403580190fca01dc1ea868b285e0aa44b483db0d8a271c0198c9d0cd2196c14d95970642254435087f911221c5c38f881d2486274a00cc07700d600cc51c86a106d21efc3f887f51242248c33480190d120f4448883db05421fe436987210e3e11ac48b891f0a9e246c2bf922112291a26385803d008641047288ff70d12244c2418ffe8033006403b87f5124628e401987bf0fe20d7441040198fea00fc01e80411dc2390400c8f9d0376233200cc06b0fea006446647f5947200cc3df87f100d60da414e8673047a220c44547f1929e0c8c48747bf806601ac03a801d00f20d2c01f803d00821efc4878f8f1dca39241628fc507a2234c3fa81bd127a15d4b2447bf80ea00cc00e8079069601dc01f80410f7e248c7c78ee506c20e5c7e047bf947200cc035836900ea007403c834b008241d21b4c075003a01e41a586c5007e00f402089c3123a251c1918f8f1dca392440c83611f8a3f041f288e9035e3db203bc06b00ee0f441b4868b14150da61b4806b00ee0f4403c803300f61b1439c863f0e3228e4350801d00ea01041a587bf0fe224744a388c91f160f1c47448c980ee01ac51c86a10e3201e4019807b0d8a1ce431f83d106d201d400e834b0f7e1fc44a3891d1f8a206601f803d058a0d8c70947f1807a010438086690c123e349b98e471f86) (ReplayFast.packedGroup 6 0xdd61aa86f7051a0dd431c85e92c7a2f8233cc3970e5619e2167c3970e56498c30e870b0ec6341c27382cf0cf32584b8686fa859f0e3c395870b20de33bc3f28397045a17ec85b83d10c3a0d34925886717762f0c6398c930cf25cac1678ca09a0f1cac385906f09d21f941cb822d24c615642ad8be3216e18743b185418ef2192c32686510f1a521c28486f912c21504146808919be12e44b64cef872e1cac85b87e5045a33bc680c78319eb2f0c58f4cef8e1641bc2fd872b216e187433c8cf513865ca467792b918d133d685b838f07a2184a678c085027632ba447c29d099a223a5e1cb2b0af62c5a433c8671785205e38585710aaa4d8a274d1c70c3a1c2c67a935d09d200b41cb8cf10ae21554b6c85050e4e205c09d4cf1a496471c67a846507fa146485b896d096a192c67896ba99ff55644c84181842e060267ec10101112f9676c8ec91c3a2f9475d4cf9a542065a4adc57d12b6322a2fcc64b0bf133d6678920899df0d3c1674cdf81fe04041f94be380a2014c1bc4be1a76608140ff80ff01112f6e029828d01112d0e27993608fcf16443f34a3582020fc2511c1f507e1270e5d7857b1749256eafb8ac8923727c42c58a4090f72de42618b5690df13342608a488b8729a451a84c314850e3e385838f20dd0b1616285c316410e3e4e1870b2082192c838861d052e0e3c31c87272b7a33e21c7c9c30fca18741c7880f8102021c1a541958e52065203dc07b17be13145ed47fd9e863d7435d8f628afb1ff42c1857d18e51ff656a857b15811ed60f4873b83de3c42388c2c50e2116ae2ce859b20490e3e838861d0e16498c395839720de480c43d80510f690ca64ad8cef0c3a1f94385872b072e41bc2fd822d065219cc3378c348653308c60f82cf853e0eec39c823d0e76410c93385ab12360ca4834886f02c60ea43fe838f059e203c3dc92d292b733bc30e87e50e16288c4ad83b907a22f8c395839720de17ecb1c8cf492b7337c4ad872b19f1288e5118cdf1685288e5f08a2299f30e5c43d4be187a22f72511ccef0fca1c2c82090710c96194c67b8cdf17c208f47ce83c7144533de9e38253066e0c5a67acbe1045b16e490486830e161d8c3aa91a909ce13bc3a395c3045a176a678c4ef24c533be3f28b0a95673ab42c1857f0af62aca306c60d2a0d1f9e3f3858315693396a479491032d25b685191531915187633e861d0e161d8c931872b072e41bc4b684670ba6220c028918319ca257c035865519dd2cee59d83df153933be855854902a933b61de87f88f6b0de43da828d0c713396395839724061c2c83792630c3a25b44d6918122d2220c1a4814900e926b610b8219135933767cc8fdf06c23bba656d42103f52cbe110821f165e26b42ae86cc965f088410f89ad2761219e65685fb113e1f946058b2f053e0d3c1dd8673047a499c2d5886710de41a43fe83a9059e068c53745fd8bfa499a288c71d10ea21ac93085e10a221cfa583c3c7160d227e44f8cdd1775338e0d88e3c99c30d640c583b099bb473c1e88cdd19c121ee43d83ec99c34e0444f83d119c6324c6528a63078e33849cf8ca099c7227c5954ce18c1258e475f4cdf87a23376385926d20810c7e35882af04da449c3c4912901360c7a47dc8fb0d91336633684cd2d45335e882866512ba099caa14ccb869e240a446c5fb04aa2232505ca0b22d133262bd8c8896b709b45ad4cbb869e2eba657d6890a092dfe34d869516fd30f639b873520f52f960ce842c97ab043ca094bcf8426451c09f49b1983a11e452b856b13612f3607a94c4874b07943884129877e0e92062d5511179004e08881df030d003e13a80130f5e0314006800f02512f260ea8144974312b40654b5b8d5e4abc21b80db063e0ac415689850062053493c48bf8e4e188c45f487b8e1646a43aa891507dd187643d867d0e4e187488583e323512cc60b5945c94d7443ca1895e094cf034410c820294cb0a1cadb4a4d87aa4dda522d6c920ce035c4c24a3da542261251cc145146f4164a544a0bad92257a4f0c95f0d91269639a86af2b7a43ac13589a512de11dc91049a58e6a1abcade89a481ab054c818826d0d6249e421c898501aa587200cc675079a15ac00c904493bb086410b808893b70c8c7a049d7827600ac125440392ae100a4ead38b12e6412a165c66f0595274e12389110a011c9638785550e4a1d52313c62721f1273e10e85b093971d3c1fa49c78aaa49524e1c39707d92036383834f10192706435916c859700d401c82ca937f003400180ef247a031a4dcc1e102ba04fca2690849363309c6444017802e44da4d7c01722cd26b600b97389357005ca6d49a9802e415a4d3c0172b45269600b96e08d9b005c36649a1802e5b124c8c0172d59262600b9250930f005cb284985802e4b1a4bfc0172b0125ee00b911292f3005c8994975802e524a4b9c017244925c600b92a892df005c8df496b802e47624b4c01713ad259e00b919c9103005c440495f802e44c24aec01721dd256600b90de92af005c87a4955802e42224a8c017210100c600b80308113005c044439b802e0e6a4a7c767032525360af8d9c92930be415582a9031d251e72882bf1f3914de00b853692871ad4b884941a38a07ac0ec8f1c827f057409f493f895a16540f684d3207652a20e2c3cb0389010622b8040919f)))) (q (q (ReplayFast.packedGroup 6 0x50ca663cd9b06be0d7476e4b0f8cd619bc5874cbf8cd64e3c6da4cb9997e331c65c4db58e0e5c3a6d9c1672235366e7c98ee906c63f826ccc04d0096011c7464211804e0842570c46722312b7ea5f92dd1b31182e5708ade8c07180c305901d089240525eac28117a935fe6bf8eb302ba3b3a6bacaad15612e5635c95ff098a2e5265bc95d09692b8e6c98d9a8f4b1e947214ae181ee35d256fcd7501f603cc71c4aa5806e00e401a8e1091d7017c3ed4803954a2b843008ade8c17112c40146038c16183c3018cb68397072c4754aa58c122b8a46ec6e511b92a7e55e8aa5077e2a7a268c4d109962ac2022c51f022201126d8d3c727ae429a6d7c231006136b631e8635052657626d3c4b708ea11026d1c0f908b2456a6aac0f71aa9368633586091a8d35166a28d549ad305846b44d9f82b658541054d9d821e511a6a2c0fb1a89364e141827b050236547ca47a59cb21aec72b40ab808e02aa064ced509e63dea055c08d006a1e6406487a5064602aa0e6cd930399366e6ca8d909b3316fc37d4d9584e24f646934d9388a211647e64d9184fa0a147c640c991821eac0644d8f8a320fec9464d8b80a60a240444d899d2e3d0c0ef8f209b0b25047528f7703a63c9a6c1c16302ca3faa60ac6b9182a32a66548c869b03151c0444d7f82c605840ac8f149afb36ac6d386fa9af7114420647a78f7a1e9ca624cfd81f23f5a657c04f19f907367ea84551f91072e0e581cd03b2075473640238a1232bc01180889af335e4814844f203d35e622c844b20451f4e0f187d29aef03a407a8e929aeb35d407880f91c8935d671980f51ed135ce4ae906a955b13342628aac9ae33aac0e98f289ad3059c0ad8eb49acf147c41c4d63809e03f40444d5da01e168c8054d55a3a239fc7494ca98c0232a260acc170c1230526a9c4670ac135462d18fd69a9f19ac37f90ce9a9b11941fd85190c2e10fa6a3d19f0e0a4ada1c8c28107212d3635895bc8d1f172c347439182c64c7c1c843198562470c18c487b8d722d3443d8b509a8b03b47414d4380aa11740444d4182c2082a69fc5c10a31050e0868142929b01244a64d399e5a074c7584d2d9e1234d479647978f721e5a42ac67f224501a60348d2c906315ec531400b82c24c3442a87bd001620c42044d3783ae34d24e1c9c3177534d62b0850d1a6721f4698d28f25c134be22f852712ab05cc2b0431b8de61b9c1be40699bde255418d87650dce198432b86df0b2216644ad896d1bee072425a84bb2e5e05f427984ef00aa03fc0fb92f91a46375c68a808900ea34ec22882711b5601240ac80fb00d1345e3e19438863737bc3b18591063625542bb84790a1a16646fb852709de378c6eb84a910710c6e69886f10dce5c9c6f785910a7214cc22f89550cc626ac18d888108b50c6e2c88def12aa1bc437385330cc60c6c1dc83ed1a621bc437385331a0b14e41c989aa96b3012407d91e686371bc437385331bde16444aa86630636374a4aac5951bf9198e330864f0ec615dc2778c0c863737bc2ca86f10dce14cc29c89551a62143433186570c9e26ac1388d331bfa34ec6e694fb09e601241f38d050636348c3648dab01de12b41838b59006e05640868d1692ab198432b84b5085e12ec6988d2f0de62552699cdfd1a7635646e6804902220f9c6d583e509de13cc07d8dbb1bae34540ae845123cd34c637886e702de05f42994d2f8cc2195c69784ba92ab03fc85e895521e134be2c897689a5b37bc2ce8d6e9a57193432e849a9a5312aca3b932b026d130607a87950f321eac3d294a9098202b2693cd271a520a0c13a8fb29a53349c7d682791f7d349e13b828505023eba692cfb504ea3f0268fc35f06c63e4268ec2852b81346e0ac945b2871346692280309a2f13448f34895909606d444a4c17993a13342628c168a6b1ccc29a4d138c1242ca4f1d0312a96486c017956a918706940d48e0e9097278c42541cd9e1e3ccc0e98e788397072c0f281cf03c239ba0e5c8c3039a072c738400f860a003a688c19d03363872475cd1103ce23aa688ce7503da3c2a489c44b0952244a687cd0f1a2239842408e5a9a23120c24290189a1f405c72e8487204d343674b84ab1fa5342625684a91d51251e13e82811f1d001e22880068f271e4c160c2c1128d0b0e1618e489a0f104401843298aba0ca2677cf83038238f261fcf83034e3b6261cc6012725005e00b893a97370a9445a4b538c02144245ac5b90d0e199a433d5fd12e1219614f88b486cf22bc4bb836724cd216633b971890af13742a3850688530464945440b87f220a4417840b085104d60ae810d06be04d240bc48108a203d42698847108a20bc5c6908b29151f962b6885910ae20bc3e784090022061a3d4c2db0ea308ac125470b88ae1d4233cc025029a037231cc09b01420c6a30ec169229117a641f87a88a83047caaf44e9a65e4e6a1c7c75d10c90dd6041964c8653157c4b591a2845b0e3c11685710aaa205c274875907ca16ca116c22d216e0b3e979895a845b42dc30e87e50e161d8c931872b072e41bc5f1855b0ab213a41168541059e1f941c791c70e560e5c385906f045a17ec93185590ab62f8c1e8861d0ec61ddc2738679069a492c1ba8379065225ac8b481f706290ca685b838f077218743f285e90652270a2f4cc3f16a62c445cd96391871) (ReplayFast.packedGroup 6 0x3ece2548fd293733c1c7f68fdb1e56403c7b08fa9021e0d844dc4aa39cae1ff47348aa325a612143d3c0f50f4d38ce71990789f5f11bca764fada13641bc5ed92c09f470de45ed906e9f433e4c7224f9b9e0650dc7944f998d6e58848354f939cae06f473445c7a68e171a188c71526710ade18882b69f2318fc31a807f051a4ca40704f8d94c629042c28a50986f31a495c8c9294e329c461b4f8b8f0a50c4a4f946b08de595230dc5190c3641ea7c3c5bd0b76197432a96d69efb527cb92946a9ef7192c32983169ee32614ae84f6982c204ca124c2491b9d283e536866b141d36be52b88319062294224bcdf91bba193c330849694df418491183b68463014c1188d06944f0154a4084371b5d283e5378a0f14da289c3248a169ecf426c1be48ab804e08bc4554f5ba0c2488c1d94ed7a2a23e0c730819d1ec130de8b88c369acf409c7959021203212a46b34e959dae3a527acc46720b618d27a6ce451cd206ac3fe4f4588ce455a55ccd0915713b567118f6c9a133424b9b437f8dca0dfa768ced11daa3b62768c1b31da13d0612385da9e7b13c4ad34f3998120ef45e04f3781de03ec74b4f1581ee366a787ce571c8a069c3fe4d558caa4bac2788d549e0315bc2d74abda20257a255dce9703e23f1a55ccabd15764e6455c4eff81e603d47eb4d7781e635da30fc61f1ee53b7e76f8e1a9d3346146888e991d913bd680d84831cc53bce71281af1d753b760da81b11c3935c60b081671dd934e67b08f070346398260acedd1a72200c60a8d709a7334e455690289ddf14641fe84b89dd3398c7c281af1e113b866bc947d1cad3b7e73481af1cad3b767c28c151efd3b5e4a38fee9dab06e477b4ed1837e3dca767c0eb01e2382a763cf21286e3b92762c6871bcd3b0e0d78e4886af0d5c0184ec19b0a2ab275fc0950756063a6b8cd711efd3af67bf8eb99cba06bc7814ae39f0639848138ae31e0d3a6e35d9016987f3a6c61f8f0703423b2275ad7651f513ab60cd81b11e9d38ce34682dd0ccd1e8e3d18808954705640b18f22950f2a8c54383c3153938a670d87fd1c52066c7194ea989ee1262679ccf32eb927963c989e49d3730fc0cd81b31ec130fe61f8f3a97cb2f9474d917a9d471a346ed84ef09353a7e0d181a51ca1383e70782ec9d372f940cd8e99835e38c2059ce631e123e140598f629d2b3fbc7ee90292046406c796815d01f6245a749cf2d1e421aec7944e8f8d7640426aac64b2d2135166aa8d44981b1964325810318193a365ed83789d130d8468d4df581da37d26e1d0271e06069c7ae4c0d9b863032741ceab1eba077c7944e7f955e15ac5694e2f93ee24364868f609aeb35d47174e759c361ff40d08e449ce326c46f5cc271bd63dc203ac10500e927de4fb89ed0aca27ca737d56f2a760a3c4eb4e679cce3cec78e81e11eed39b627c8ddc9cd3392473186bb1cb9399e7338f5303aa3c42733c1cf24293966039806f0ac1395e7728f090d763c0a723c2d9243939168138fdb0d7640ba716c64d2d76378c6fd4d759c5a35d476a4e4392ce0f5a71fc2e521b921c635a88709c775bec7ee4e2d9c5a38ba71cc5c3204d218608780b310c2511a71bc10100e922568808894885b10b47bf4e339dca1aec784442d9e5210b47ae4e2f9eb23bfc0cd8f7a9c5b06cc0d08ec2912b22547c14e2b93623c1c7c1819b1ec138a63fe8e1b03363c0a713c5c3155a21ec03d818507b23d4a711cee503363d0a70dd07f1ed9378e4d88dbc9a57378c27884e709de34ac37d4de382ae378a70cc49b0aed385623791e09beb057400747f18ca61fc249ad04f126a4782613cc271bea393c0ce8f4c9c2306b40e08e26984f067c0dc8c269c1f32a42b48cb89c1b064c4254935a78e24d2704cec7035e38ba064c0c91c1238640ce8ec29c13066c0d78e2a81933cdc71c81a3019137666ec8e669bf3193432e84969b8713bc97e4d0792b2341c2014d19a782338468c4dbdaee6295a6c9d3c7243a0dea6bac1a71e6d2ab65568d7509862ada571c1af0b851e9601d80350f49230e22584591fa10b9e173918a912f2b8c6c98f8904fe3efa44ac8971d8a067470d484b912a212c46195db1d79334e0439302999f370c66a8dbd199e066c6694df7a7322b5a6f2cde5100537d60db81a11c5137ce343905a9be30a5c6574c27836a38b24d8cc27136137ae71d81a91e712a0671181af1d7128ae50b8a6d077e289a50eca8114560efc50e4de993da13344f94de7804e093a17dc64d0cbe0bea16bc2d705d2199a6bfd4ed017535a6328923a9867192cb094a759ad229d46198e0f03823b5a6b4cd69036a06c40dc8e1a9ad33bcc0d981b71c2930ce0df958b1c7529d671a958b1da129c6304860118650bb635c82ec946335a46bf45c38d72170c43784c514610bb65388a7485b30b641764de5841232a26f1d2eb09313786231841c9bbf066c6cd4ddd82f247b26edc68d093937660d781b31c1123a61a988e8845708ac12843198cd2376206fc5bb00fe0a3406f80e30d620c626ecc70126fa4e226eac695234137461be8985082223726e7c7152639371617794e29b831944add4a8f9d323f9c7a281e710052a2654483bf151d305e60b8c868807100c0184bd59f463c047f38fd517aa3d6a6ddd4c1297d366e6a090a52619331e6638d9b1de20d847cd4db782c6)) (q (ReplayFast.packedGroup 6 0x1e2c07f84b71a1227bc527858314853b862a489ed1a5e003c7228e1b0c16165c64389f303ba4f447708611202127b681d800f2f1603fc1f2854b0a8e15244f68f4d210e3e827a6c00f20765e2c07f8e9313e22a8e0f681ef1d4927b67498f4d0ffa2a8c27b84991a1e27b40ef81e11d49410e7188e2503c2395281dce451cd2386c0db901d9c3639142cb800f203a27ca810d26b0d5a234a80ec1d71d2538ae02886b9293e12dc715811f0326559c04a8f2f259e0eb417580312aa62212715cde3204e4f4471585c28bf31d8c90487130ef24cbc96b85f90c6935066f18d4113ed404e70a8e2e9d07391470d85971d063f4608f928a9d0739d476389f29217242ca694aa39c8a40745518e829f23072c7c18f2b204e3d847578aad09464afa0a1c7c3028538be9348e2f0c693da695f8eb09d7f3b5c73389f09c5f0a3487540af815e34e471740af88f2243475f8e611fb602bc7574ec79c3607443fe4ebf9e0e21f47954eb5930a0df22c0ca570b02290274aca570b06298a55fc4f71bba1ccc7ac48d391a657c43f38abe827303ac09c400781ea001a00dc0f9003518ee38d863a8cc7169c3314d478ce2351a215c0f108553a3e35493e0974303bc5d04bc982b62f224edc66f13b523360ad88cc9183011c460445b8726116a15bc09d056d38e60ac9324828705640a14d9185023642719c17529c1138e35491dc88eb11d42714df3854a584236ac3dd0da936f601b922e82e303c40b84d678d2647524c3c733130d27e64fc89ef0afe27ca6a5cc5f098630c26a4cfc703d23d0a571cae31add35067c181d11ec12b8e0e881dd1a95283e747900a91d71bec9718ebe86573f9c0c942ddabe21f9cb7c403fa8fe38ca007c00f007e0f949e8908303fd017e6f18ed71c7100fe00783e50d72003c2a384dd007e013c0bf805f071a0a6490483111ac6022455e80d11b7a2b8a02fc03f272a391472b8e1b0366017ca358eb5079e165c7ea80db141d017e72b8e1b036607243058e691b3635043fe87db03f2017c2428fd082af2af41768e631f0a3c2447591ae807f003c1f28d45007e0804809815709ba003c35c92e905ba0e3438a9209062207f437d42dd812a072470d8e451cae06cc6a087db0f723da4085828b032d07f66f18dfc807f35140078547021245ac101803f04e20a6476f8e1b1c8a165c7704023840655ec08f8030801f1ae401185470a92003c27b84f903fa040c7cd9021012607dca35949f20fa0b7491684791a923ebc39985251f223a546b341fd801e13e427b80230a92151c19586b91a921ccc292852903fa024c07e8eb528d6527c83e82f11be611e46b38f591d2b383c74a4d49801e13e427b84971a5b26e46f18dfd1bf637724dcc7632ee237720fec52903f9003e2a3854b00460cac1f981031a5a3c1c7f68e4502c62f6c007809303ee41f44dc400f9f763f6c81380fb03923abc00781531e5534b62a4802307e6040c7cd93950a8e152c26e832b03921ae46f183111a92024c0fb946b05ba34b47878ec71f21352619583f3004640540818f9b272a40ec6a482050a4e342281dd0151fa93e6e8e38eeb87aa02fa763d6730c693ad68e3949e9d1b013488f4bd59dd63c1c75a8fec8047008c74684f909ee2f546878de31bfa37ec6ee85250a52359a5eac32b004613dc27c85490a8e1ae43b187792ee2192c328878d1bba1ccc2928dad096a2f52746cea900470cac0e4854b0a8e15241f98e8d0046378c80c8f071a72405469a81f71e55008e74686b906560fcc10c93950a92151c26e871324120f543bc85090ca61074014802f04a2008c1fe8f9117ab3d347ea402389ba1c4c90481530a96008c2a48547202a0de45ed82651e9a0bb42e18bd49d1b0cac1f98219272a15242a3854b09ba0724188902103ee34b47468f0e9a5b1ae47cd8fd51d8e1aecb3986351a5940860a9832b0409407672b8aa31a6a3ca21fec71324121de428483fd0c96146425a501b85da34b280cd0271a72170a404d1451011405625b852704090cae19581f507e53e4e36e95ea9d132f6c18b432b86564ba485e4d95a01e0c1c0654a379e063e947f48e891e510cae19587630e26471c90487790c9619343288d95097e0cac3b18713238e48243bc864d1b2a28dc0f997089b2b137429285191bba142251bc32b0e261de432692090ec6152435c8a371bba1cbc39986351c8a386c73481b71fa928de2a3832b2412471c38984dd0a1210741e885d88657152c84385490656128c2a3854b09ba072435c850d1fbe07ccb398a371bc60c4431a8e0f1e12398c0de8d2c86574e5419547b38bb210fa195c54b210e1ecc10c87b303e60724286832b0f6607cc2a38fd50a963a347c947b3957a3f52195ca371d5e12b481340cb81da032c3d9832a946f39847838eaf1e5628dc43e48979b2a225a809c52904053fae37290bc9fcf1d9c9294eb39c4206f47594e658ece3992775cd410416059c7754e65875626bc37d4e059c0a06f47324dc180064fba24fc68d1b82127a7f0c87d0f861f646a040af8f8a1f245c687b1015e0c8c4934fdf82a6080a7eaca57148215fc5314fd19e0652d47944e9ba0363a6c7e740138122004a6d9c0f7050236ca7e6c70f0ea53f2607c94469f871ff49868e569e2b3dfc7818f151eb93ef62d19760918711bc7b584b49027230c4094fb59fae) (q (ReplayFast.packedGroup 6 0x14a439984b7039636b455c44258d720184233800f019a037c27784dd09e215242bb8f9b112e5aaa06fc00f0d720184066857507e60e34827973d05d60f5a066c00f09de152c26e84f121e6018423384f30d721e5406f838d25ee1ccc44b89252e7a10ac212843b21d64a440298bdb12ba100c0668108884b003c2b1850d1cce2ab40648424885713bc2509305209e0f5cade849b048e256206fc795001e13bc2a584dd09e243cc03084670a9213cc2b186b90a1a17dc216873311de225c3b187770c7e38bc06f81cb085510b630584670d72143431e827117ca10b47338a310c16119c409886109a21352477c5f70aee003a215c813155a10ac0648f1491d718d43428f588bef003c23c879509e628c4305850d17ca399c2fb48cd8e66225a454c97f28d11e5600784f109ba13cc3ca8ceb1ab235bc5718d2301e2068c6cd48978ec61ddc1ea95570df5218621284cd0bed204e79d8ed91e3a463469a442b9e423d0c7248ee508563f5a404c17f07e51e96048801a8f473b0c77246038b3a08322fbc60b084a17dc10587d90fb61f0c5c686031d76233470e460390fa3c445e68e24884b182c7948f7f084a3d72205c095081517e623791b28bef3b6471e8f3b0bf23c72205c94f25c606420e6c81b11a501860e68153039a003c03085491d26102c2fb929507aa15da2fbd49f0405102e00784f31cae05640e4850d10fa1f0c3e4854b0a8e34d4024803709de13c47348edf03461ff40fa8d771c561e8c74d41cd801e13cc26e84f100c20734294840b293e3a0c2fb894f11d517de72b8e1b0ffa3b1c7148fc3021e23bc6f48eaa8817003c2798e570a920734697852909de152c26e84f100c239a4205978b2472039c07f866307ca12dc99786fb25ae0d444998d270bee0c546cc94bf2a76180c19587fd1c4e043c0d18db7151d102e734800f09e6395c0e684dd09e201842a4860b1dbe102c4a78795a5b20fca205ce1b02c200dc69787fd1d8e37a42058860839b003c27984ef09ba13c40308549039a527c7418e1b1012559c4a793d711d6149439984b718290736007854900c23a4c27984ef0a96151c278850d1cd21e940248e5702b234dcbc580e701fe0f94551887d0f921f0c3d888970f2a07342688eab124e0c1c805440b921240a2030c06102a6003c409854900c234bc27985290a4614347418e1b09e20cac763840a9027003c03084f31cae15242778d2f08f2143473484a1115228dc0e4881303e607dc3fe9015196128de0308529001e13bc25088a91cd213cc72b852309e20cac3fe81a31ce9204e4098e1a86d3407c81186bb1fa501a60d187fc80c33a4c02484790a92003c2868d79092201a40e484f10a8e152c2798e57006e056443e8d351d361f143e487c3105a0da41f28103112e11543d182eb00c228dc20780fb1c750da600784911d3613cc72b803709ba143470d840b1c520da4292809501ee35043d182831c011156a3594f5040901a600784910a92158c29d850d1d06386c0eb8069190e15d456d90211bed01a670d81d702b60124034859d265a3f5c81490171a8a0a0c22a803b223a1f2443e84f31cad35e674980490a92003c2868e69006a35e40e484f10a8e152c27784f31a6e395c0ac887d1dfe3a6c3e487c30f4638ae1f288968f471e8c3ca4d79801e3a4c2a3854b09de13cc25088a91a6e5e2c07f8aa32126234a69bce571c363b7c69b4d4189e23f9c79e4cb183463f524f6c27f050a349c8538f889217396c0d78efc921335e4484440b9af2395c0b0803708f2204c2488e9b12163f5c7da8fdd1fa603e42ce840b2b55242e23c80f7121640a4811859d0952487a485c47905061aeca25901e902735e472b8161006e39a43058edf121624247eb8fb50b3a204a485d02920461674a42490985061aec746901e86d33f5c7ee80f908b21e541b482791f1e3ec417593c6919b1f643ed87c3171a52240a048099c52395c40480f719f92026749850d1d8e3f823d1d4dd08aa40a2212c15b022210940a0442b885621f426688088bf321f48a294c48b97044446644d59212242a24bc4a1097507f68b584b6815f1e8c85040a1996a30245e093d31961003e35c800f0b7616e48dd85490c69003e35c800f0a9227b426a84670bf2137474180af129e5e2c91c888524d21ccc38a8e6d1fce142497192db0b96063c05082f707ad02be35c800f0a9227b426a84670bf25e2c4428733015e125c0fe40af8d7227b42a4800f09aa5e2c91c926901fe119c2fc84dd1d060c440578de31a5e12dc80c41fd83fa39b2057c50d1bc602ba2fcd209247218fa26ac9ed001e1ae480e800f0a9227b42a584dd1a821ae426a85291a5e17e47159013092e1e1461f8abf9a12290226ac50d001e15244f68d4108ce1ae481d84d5092e527c6f18f90892f13e427b84970dce1ccc55f86850c691356904864509aa18fa81dce67187e27c26a0c9ed0a92003c35c84dd0a9640ec2948d2f149e17e482b901d1a81415e24c84f709ba0c441c683f2a077003c4f686b91d7e407626e901d07e61ccc97b501d86560fcc38a838c9ceb3a544f849ed801e27b473a8e8382065e2a73ace7513da003c7414e759c8a386c80e81b31cea395c7a6d08307e53b866fe8e0f1c01290e6ac81e91ba527b64f68a4327a23e82527d3d11579290e2a489ed1a5e14a40078ee12f16) (ReplayFast.packedGroup 6 0x2bae1e68aea95db0f0c1e48a1295b72b6c55583df16952b6e1ee96f4957310448418502955b1c043a04a1194222d045a54aa9a88a025498c4aa38ec2332a540ca812e8d0a9e1538030952f33d44b680992b5a36ba547d56912d92a062c985971f01293e3098c0a947b194432c86c894773594b1d4a378cbe1bdc4d783b6813351ac05e80990975037e06f84a12bb928c62bb84ef2d5d27e65408f1a93ef02d468349b99bb23a1219bc569193d0cd61a18337066921be4378a3a92ff19f43bc45298ace308a059c52907ba02ca484c6a900d523ae35288ea91df0d8415f8aec91d7232490c4335854a0cd43558e88919b19dc46648e988ce1b1a466c29f1015232e76583031da5232623386ca912f054c44ac26106f121ee1c983f2803f008400f804f00a206446678cf3119521862c18ace9027013c02a84b68cc709ac01845db97c6257a294caa907b62a5a262cf770b3a402a23aca3d06f90ff62b49240866f1aac0679258865f19fcafa432b9d1e19448bc4209860e0cba050c0a116f507f694a8e6081670f7c5a4407b846a54ca02fcc0f15ca0f645c1400f801e017c35c83e307ce1d142dc85bb0d7235b4b1d8ded0b3a32a202fc00f00be471c71f83d107ce152c2a3807b0d72082427984ef102602cc8f28337195e07f2104d1c70e2613742a3877907fa192c32889b90a4a12d2059c05f001e471c71f807b07a20f9c2a486b909e613bc40991e524d607f40808209240a02cc8c28d111bca3822104c05f07aa1ae4007807b07ce0f448e38e3f09e6204c27791e503fa150c027847501ae23b2059c54905da02cc77a85da83fb49ac2a585490a8e12dc0fe85270326072c26240c99de63c7203dc07b00be1c4c26e8547001e0f9c1e891c724124e5471f80c90e6e26e2064c5091faa10742ec889480f74e54007805f0aea38fc27784f307ce152c2a386b907c60f541e8881323ca46e47ea807b0a52032419b896b195e55ec33140c989e60f9c2b196a90326444476080c880f7017c2ba84f3001e1ae47ea83d11c7e0f9c2b187130a9613742a4854707725c9c4b5832b0192305c104807b172a58b443d432b8656054cb54481389de1c4c26e85490a8e3d14466953c8cc7206c5568e5d1efe3c0c7f488c91f49176e8148e5d1efe3c0c0d782ec89a3013c71b44c59026406cb98859d1a2232a47b1442d8cc25772104c42d1a96131460c41578b3a3ae205cc66b08fd017e00783e307ce017c2a3854b0172055c71f8209009e337c4b592051bc615dc7c19027201e3d8476b81cf1bd10826251850d0aee378c7c1900f1cc23abc0ec94a913ee1ebc52787c717923caa0abc0b9001e017c2a4854b0a8e0f9c1f1847902ae013c66f8df112ce25ac93591d328d6481410484f309a23afa104c0b31952200c17682092309055e02f815708de02e400783e7096e12ec40d85250cae5b0c4f88e6d2d7a30fa0abc0b9001e017c2a484dd0a8e0f9c27784f108de128c35c850d096e12ec40d924d0a4e14943258f4520b60cac40186628173003c02f85490a96151c1f383e30d7207f406b8df1195e02e4935828f02ae15dc3ca8de3205e176c65484f909ee39ba0abc05f001e151c2a583e703fa37c493580d70172152426e846f2d8612d4293852503fe055c27780df1a81073627b8d0e80bf003c1f383e3039a38fc4308cdf009e151c2a5896b01c2026c2bb805e90c3003c0e68e3f07ce21849ca881b155a3dfc72e889713ee06dc813489789e63ae44fc4861801e0f9c7ef45f78a8e152ca4741cd8a8e003c0e6804f0bee44442a5896a8bef003c1f183e7039a4e5466f804f08f20c841dc85490a9625ac6c58df11252508407096a923a65b0c04d85290bea17dc27984d08bef02cc7078cb919520bb42fb859d23091e56ba485950b2e3dfa0e6c547001e0f9c0e68203272a361446941cd801e4e541f381cd001e05cc02889670a520f9c10096bd07ae1d9c1d58e6d1a55198e7968f851ed23d8a2fbc66b2a1623ca0abd1d308f2072484381568bb72af4730900f1f0603c40ee8bd489ab1b941bd44d18a5213e46ee854923a63b82030c1e71d01003e03091bb0d72003c03084ef0dc219342dd85491eb103361b08f8e80c3003c27784dd0a9213c406680610d720f94268978b247222149348733112e15dc278978b0cc61bec0368e8309de30343f8868511d113460308467019a05f410c8bdb07ca2712216c4cd1a9510ae8d38303060e3a42212c1ef03e239ca205cfc11e42346c772438d9df639540d18f5285870b0c77240f781ee0e340f081e51ce50e3673e81eb1e2103de7528f2703be3d4a066c0cd0a92018400786b9071a13c4277842501ee1ccc47540f7801e1ae40308549019a0e3427884ef084a1374279850d0816072407b4425a59e559c03f82f105d6176c93440f789e23f9c277809508f24ba40cb95a71afa042c08f8d151a7637bc6b78dd701ee4fbc024815b08a21f143e4882d223a103c13885c124d10e3606680610d724074212806108ce003c2a484ef09e21ae41c68dad0aed0e36212800f09ba152403086b90e66054c2bb84ef09e2119c44b863f071a09941bc4425801e13bc26e84f1019a01842a486b90aea23ac3998fe70942037caee868d07ad037e32786610935033635c806108ce003c06690f30a92158c29d84f109de037ca4f84250a4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c48c94b799d522af24d7c9af017211d4051906103fe080469793d128d630fc2bb896d2d8647724d7c0a3031a11d472c89af0172321c18e8cb112da322437f970f115a21ac4618d27157a13dc7d78b789a4f14ec2bb84f109ce13cc30f8fe70e2e1cfc9c485fb23a630da461d38129e9028e5158475063a334c05c8d2b12da028c76b8c3f09ee05e410089ab1186527a051ca4f19625b042ec896d191202e46938b67220a036c05180229a4f19ac6934d2b8aee25b42378cb1191219ac527910516ce349e23f8c8a9a470dc418a4d1bacde338e0dd8ce29a2b409c2798ebc99ff365c6af4cb39dee3dcc0cd8f4e99571c8438f8c74985b46947b64c078d2a49ea5dfc26326512e665cc8d1518592e666da88f30ad62e62536ce5114da401223ad24b08e92de62bb8c1d039a2af256fc7a31ed928a67688a29200928067a78f731d5a068477b84f3200911d62ad915901721d3c1f78475052e119cabd822d12ce25ac4b68cff140220041eb4a018bda5184b6a44978ab615644b54475872e02e41f94455aaf611d21b4cc77196632546038b79177e1c8c3fc40b9a5e605f468d8d53092e0fa41f292f908c6117c1b480b912da1b2c22a86dd15be10649eb8a0095bf1cd4655436987d20da481c40b99a36125c1f48369092e346c1f292f908be25b405c8455a4224e1a05ccd1b1cb2334c18e817d1aa64be424b83e507d225b44d081f72c4a1b2c22a8cb10d9639a43fe8daf035202e222ac46308be1154a4f93d708de230cb9784e709e2195c56f951286d305f46a986cb063a396466981f5188a26841b44d1b872e125a68ad705177d317e6f18fda8f7f32c45b38cf5138630dc3df87fb115e317a688ccb116ce0c8c67a474b84ca520224bc17d0432125c9b6896d0e12354c233863313211c2635488130cb25cbc36646598ca219643614497843205f497984971aa6119c5ed880125e6125c233897302fa204c48a83ed077258946a9821913221894317822d17b61d2c2fd8cb1186e344425b8da720f612ec9608fad11ba1a444e185630e122d9c050842b21a1344610c817d03ee3e8a4b9d2f312d9125e4b688131a3608646d78cb1092e321c97c8cd308c626840fa80db20c25c2c67a89c304960f1ca9d8c370c1258e45b3449792da204c68d8cb11b5e1d9c7c3821902fa34541f383cf1a2233d44b981f5075653d425b8e6908be02a49768c1d1b4e41ec24b4d159a36345481c4d1b92da204c10c915919a626840fb80db25f2117c5278cb11a360f9c7498c8b16ce319c1ed851f2011346e97c846308be0fb440793d720a2572465540b9949e32c46458b67017232222f7c4b708be3e1c2ec94e92daa17bc216c4bb0ca210b268bc6570cc212ea68acc4518192d5e2c28be908fe2d5a1b4d2f908be34246218c5b1d26147c1b44d118dc61bac3a9440392ba100a500ca010aee378c8024cab995228ac80349ed9b2227b47ca827b1f7d32a66438ca91955283e5078fc680d3395c0348e68876f0edc1eb4cf3a4022f6c7e64cef9e62078c78b4ceb97c63ad266fc0e92a05333e13b82811f61332e1a1952899732b4c55383bf154125ce387938b06a225ca168c46105a22f6a4f6c28313d925ce4b983b685230a441bc4c158a3209246a14beb8522092a579c5b90e2a4b8a2d5c5ab15e52f063b18d69186649bc92b8af4900f2e6c15291c08b5716ac4034af38b563e02315c62b0c52022255cc08f0122382a54bd575214d2a1e32886590d8d0eee1dd8a8686ff1cac1bf875488cb11945ed4a8981e603b47034a1782be059475b4855860609d48fb48078b323dfa3eacf3b1d0e07947bb478180261f54a3a43bb95120eec1e48aaa8eff2a0442a878112da30dc9bb96530efe307467a864b1b5e026440393c104a223fc4e148079b5e4ddc3bf864b2ca625b404c8a750256307467a80a90f0230dc52783c1152e38d40d088071385215642a8a81207236bc6448a17270233d41e69004942f21544ad8de3031a2fac55c83ee919b2f045798a1690ab2a04466895b12da293c6448daf078a080406d8b6710aa322c1ed8ff090ab293c6d78c89078a215460a48cd93862a045278daf19120f140c1834f0e0e32e44668cf499732a045278daf19120f140c98855200932c6b948cb290ab25b4b428a4f1b5e32241e28c8b10aa2d9c05c972898bf41346444c19872e53fa596c10d280d2bfe5598c7b15ba161c62f4af397820f2c1e68af29403280459683cd078a2bfa596cb2d07823022515ca2b1e7228ac1e283cb17153056a358c271829305e1e280b890ab378c1a195e110aa02dc20b839507d5305671a81ab1e6130463438f4094db06dc7b94a0194da53f45004c0f8e3a31ea50bca17079228025e0cb2d14da0f1c5e04c0d8e5653c2605d3772ca602fa16bc2d728d51fb63f6904a97d74f04670803097cb4f1c3a89542945b4bbc114895c940f1bac280486f945a287c1dd8a068b87170c43741b999de06d40dc8e6094533b447c181b11e0d280e5018a28971f1b74a7c4b0194062c041e38b8e97ab19ac3378a0694132a143218a0897a70ef45f54b9398222e4c1e28bd894fb2f4c50d8a7d077e28a25e6c0812d552f2658083c9171d2e563958882816709b41bc405f8166017a5c1c6532ad52dee98087d89697345c3ec4b4987be28325a0cc1114410e561ca83930111) (ReplayFast.packedGroup 6 0x36ba296c681055241841a183cf0a5a0be204bc09719150f4e8698841115e23ca051c67f0ece1aa4b99846f2ce247244368a370cce26b41a483ad07360fba050c3d32095025e04b80a121c6319c04b80a3163e18c43418563151d129e20d84a68d0719fc664896d1386443c237946b0936101420d89b7190118c604b80a319ea15dc6f1896d183a1aa405480991cc114b62bb94292c6e1dfa253c7152ad51286077951f2565025e25384a101420f448e793c126ee025c128852d163d18be30492668a5b2ebc60e88ff1901129e25095850141128663380a30942028487b84a72b0625b2253cde30aee2c7c05e96e918391286b9480a30942233429684a7190d14b65b38c071992270c6888d012a8a353c9aa92b8894f028c25080a106a223344b093c7209e1efa250c8cd163e32246428baf16ce30742968b9886d3400c28b8f2481474e04050ca4f1916128464380a301421c4cb11962f1272230c33e85d316cd028e64584a1190e02841b486452c5e028c32291c7127258bc46184a7163e0a7c5d7834f0e0625b464287612c4e1a546338c830b6e1804288879f08d64412253d62f094e2cfa051c0a10e26028c318873520624bc45a68b5b08c21cb421e43698942028438985750eae58bc1b4962f190e02843b18b1f0c5e25b406d86b712422f9434187f5175d1a0e341877710a332a4b8047f5a07a32a431a963b1f56572c11e8e63015230aa1b4c7350c622d341b44757a0ba0282318c4a1190e18be49c84a71385128611680a081731cac1cb87550eb22f8c3728631135a282a050ca4f1912322c05c80a10676128205cc0b919560f145d784a78ff22d9a05cc0a101463064643893901720f6c5b340b9990e1bfc1e28cbb0c81016e39f827502d60d3c211805a8143322c64280b90142321c49c84a717de30245fd8a2b0c2f1bfcb8788af115a21dc4358474894f322405c80a1190e24e437f866b078a1db445788ad10ee21e443584a7132e266463a86012b6256d4ac488512d321cfc13b816b089a1fd2253c3c50dfe19ac3b688ad10d622bc43b8c8308eb180442885130e7d10561a78b52817302e4658436996b625b205cca4f1912028464383c50dfe5c3c457866b08fe1a5405c899b16be2e9c9788b5b2ae217ec62183d7163232fc6e484a72d1d02e633585850e6a11fc1b480b9082a1abcade8b5b16cd105633586950e6a1bfcb8788ad10d622bc43c893916ae552cb7593572ae244ac20a8b8286d32cfc4a28b5b173d02e639a86ff2e1e22b4435866b08fe24e405c86af2b7a2d6c5ba93890a1e2a8a05cc66b0b0a1bfcb8788af12ee2d5c62c95710c12499c58a40a1872e28ac05080b919622f8c051836918f2272465a858518ba5a1406d83d720ce248423a862d0ead11d659a8951096d0da664583690bf62f8c23a862d0c5e185c3838ba70b0a2e7cb4280db07ae419c3abc96b011208641f846178cd6185a23ac5fb0cd611d430bd70f115e21e44de8321094358944b6438f880a351a1b4c0a31391028605c80a30142322c1b48c0713922f8c39585fb094218b43178883029202241c78bef17162fec6da8585115e2fa443b967b2ab10e3e655866b08fe2d7c5bb8b3f167a16dc383838f115e1474b6e44a1995619ac23a970f217622bc456887710f226f42508c05168e436c5fd44a1995611fc5af8b7516ee2cfc428851d154511d63838705177902e61cb8be3017211d405992f120620524311862512a208644bd447588ea31dc63c8c7b17de305c5af447594562d9c5278c8b0e42230a05cc72701460e5c38787570c46185c3128be312da17643578a45011224c42bb841d2a09028e9798daf014611d49cf84750942028c05c8859109625b427b84f32d5e39c242cc0b90942216453a4475814602e423a84a1161a2d444b686a90cfa26bc0b981fe96a32d444b68a311dad2d461728a74961b028c23a80b9101129d6a35820092731c6460744a1814624e49cf84a09273028c23a8cd3017212843b1871312fe19f487184e7101225b435483e3067624e4b1e811f26a60de2250c475063a2164a7a80a301724eec55e8809067613bc2bb8a310cfe5aa42508173135f354c3614859814611d405c8a7507aa0f3c051834310b211d405c89af119215840bc8c3e935f11d40518343190e14ec2bb85630772322c64487190dfe4a04456886b0e7e17ec197896c90b311d418e89af29ea302c05c8b7908ea0c744d794f51816028c05c8abd09ee05e4687856118622f7c6178b0d1192216419d8b50981711d418e89af29ea13bc05185772d5e25b253ac343119247f41fa49af88ea028c05c834310132324404856091871fe44e140a394ae230c82f80a2918711d4051831d0172230c1dc9377135e29d46058deb184e384253ac0a308ea230c1dc89af26ee1c4c18e80b909e6212c93980be935f11d405188c307724ddc18e80b9259e26bc9dd8a74935f11d418e80a311860ee49bb92cf017213cc68d48c388ea028c389831d0172230c8e389af140213cc74c831d1f35302e7758c0a935f3b5c3bc868b017d230eb6080a308ea0c7466980b9238e4b3c3899271238e307467a80a91ca24eec12589c3157a39042778777047a55ac61b40a39b5e028c4d788c320c22332461c9af017211d472c831d014606340c583b911864f041f783f1037200c44ab89790aee)) (q (ReplayFast.packedGroup 6 0x210694d9281164d20de1dc904a90271c3c2aa856f209e106c4e9480b8bf62102119c23304ce0b7c83283148fe717ec4ed47bf97b20f1c59c46bd8d7a1c8c59483c717711c8e1e683cb15e11af63518ba518e231046398b1718da36d4481866b0d2e22bc63588790d7a1fcc5ae46bd9b6a22bc43c89db2a8a17ec8e98c688d471a8c3df8ca718ae32945dd8b2b0e4619ac34b8db50d7a22bc43c885913b61fcc5b947bf8b0a1efa3f9c2af22551efe3908c5518a62e7437f8db5115a21ac2b7965f0bf618248e98c4c8eaf31541e68b128e972c3c3b98c1316261dc4a9896588e4f2eb41e38b1a87a731c458b83cd07a51a8e3518ca087a731c46208b17183631b42b583d28e13304c0548b128d7b313c2c28c9a88432af49dd8ed6859b19bc191829d05990c66304831880b7025c02d8571269d03463518c6c80b70344600805b272210820cecf731ca206747a746259f960bf2311d66f19c6187a2f9ce61200a06ec7834421812e016c06884208b8b4bf424c907b23b910b684991dd126210b21e0c3bd07822be2271c4310c465722263c7270c4a1d2a210c421043a59fcb0b957b2d82047c4ae910488eb0874780442d88620e542e2442196e2329c6388bb90e4233b2068c05b2722034216bc4e308de443ca8791c920f60b5c3f840d180b6034404b832b843a16c440985530aae257c384832b10f62642068c4c700b6025c4e38c0317fa03445fd8bed10161c7c45788ad10ee21ac5ff86ff08e9034610e86bd17ea2e1c37f8719079636d4456886b0fe61cd421086af0b760874abd85fb0c1252042f98bf104ca51842188715148a0224068842d04011af610e872117fe1efc37f86bd115e22b43fd886b0eae1fce2f7873e8eaf2e2439a8421168a18243ab8bf915fa440cb2d8bdc8eaf1cd421086af043a55ec2fd8609290217cc5fc826528c210c46e78a450112259c0688a672d3a12ec0a682eb14591af6479919f0ad62fe48818bdc8bdf14ec2d845db8d261804ada85e104aa107c41b44c780b6131c48886bc898f025c02d87350842244410e84c70bb617ec6398ca116e60f1434c8ca50dfe1c746a7970f064222b4aad83f28bb7087439a86af2b7a52042f98265086e10c452280890b5e16c406884f10bdd131e04b87350842131c2ed873508421fca263c73508421c842638721043a1cd421083c50cd61a5423f8b3d16de22b437f886b0eae353cb1a87408eaf087439a84210d5e56f42fd8609290217cc5b48265086e10c438a8a45011216c406885ef8bde080235ec0970d7a1d5c6398ca116e61a641e2875d194a1bfcb8788ad082b326c20a8bba8eaf1d5c63687f3878a19ac23f8b5c8eaf0f1439084c70cd611fc34e46bd843a55ecb3f9617023e335a34ec72116d6185c5b745db96c232745d4871919d9171606880d70e6a10dc2188a451ee2099404444c792722db2252c72b0d5e56f42aa96d9117e4d9c1cd4421969a2d6a02dc05b26da016c04b84a52a4e1aac2104335866a0f5a252d143012e016c25284c71806230c5f644c7898e329437f89b518ae31cc10e85db0ac615ac61491e91dc6155c4af86cd2d6628f42fd86a51ed6478464d840519261a7433888690b89176e65283c52502229c834821d16e60a845dd834f0752060c0ff820127a2508474c44c7898e16145ae8c6f0e3233b45d244c798a631045aa871d19da2e72252c09700b6122610e80b9072e45a42af855d0bb51086ab183d685471c6488a405ba5e6016c2448c7284b316dc3ae866b0dfe180438d970f1a9e22bc456887710f221acada85e10d7a56c439f82750842131c252816b0f3a21fc3f982a105460962244d13500b6122404b875717da31ac63683c51882240e34d8c6f0cd61bfc300970f115e21e443b871f0bc212a4b4c475797da31b41e2866b08fe240c5ae405b9242329c4908489012e328460183c5138e016c64d87238cd61d5c652405b8cd637543ae8c61131a262c63287230dfe18046a7876d115e22b443b887910d61444ada85e10d7a016cad84921a26a122448886a311860f142c2872118a6185c6274911938e025a481c21d20da45a419983d68913025c2448c73226a31b45f689030cd60f1423f8b5d0d2a4bc413685fb18de1c6437f8d4f0eda0c84456821d2ae23dec43589212dd6278a481c66b078a11fc4818b5c8913122404b49038aaa1c3c393954b20625b64016840124364e8a42cc5fb0c1221068e98c9290171f8c5c444898912450a396c68d12211b4e43587030cd21824b1489028d4716146284489938e216460189c710b2271c10e86d30e2a1cb41e28bbb1942315c5b98707069e19ac3f182a1115e229c40588410306122461f8ed727a232b2244c5630ade30a423684c30d4612240ce8d6a8da724841e28bbb1942315c6498ca516e624a43048d47054255143698405127a2cac614846b0ade5b9242cc859118716145f34859843a1c84461871512722164396d54b2ae200a401685d908260f5c05e872d109524e61e28ced08fe19ac5da48c391862486aa592f12ae2559405980290bb22f341eb93d120f2212a461c3c50e422164676847f0ce22ec242cc58516a921261f78e4307e51fd61e583c517091efe1e5879f878a2e223abd6751092519204bd2f3012d1cb69e891f501651a0eb57907b09c518c61918d4e894f1a142534097812e) (q (ReplayFast.packedGroup 6 0xf3c48f93c1049d0b9e1e9872685af0b541e08b9085ab0f1c1de83cb16090a761168043003216442bb8de3053a08c4b9482d52d0a0f5c63883d3183613347fe42d5974a16446f18c710d8a229c8348b5d13a22fb214ec0190b22010c9c082312e5200642c88de318e2270c34a8329115e21e414e90c306425a6c60d429d8652306c45787fb162e596c5ae4231803215ec021c24d05aa08b411886a9073a010c33f93a705ad010e19e801905120b1c14e8c03194e2cac614829f0846010c2a742c78b22270a14ecca70512108c45787fb165630a40c58043208a0b1c14e832121862dca021c235047a010c649423185aa00641738431045a08c412ec2891806329c5958bbb1366328492388af10f210645b980db0d6e0d9c64984a7209e09745f24231845a4f046708289194e2cac5dd8ca1248e22bc4bb8879094e10646498b7324ce17f4884883523e617ec64d818d0dda289c1184431845a0f5c2378019051209346538b2b177626d46509247115e25dc43c841916e6430c49d83e3092e1a143ac96c719251066aa2880b13b50b9e16a822d00320b9c144833d0b2215dc802418b83162caa173c2d5045a0b9c1eb433d8f7e190c1e58afa85cf00642c8822d0aee0b5417390c321ba0f9c2108a8085cf0ee400c82d516e62cac650888f18510b7e386862d08310b5611682d482931cac0a442d580324e04b42824d0e560e5c16a9201072e1cac0a4833d072e2f8c39581490106212403f870f1f9a33cc7d18fad052607dc2c88b73085647e44e180cd819a3f020a4cbe3110627740a4884885ab0e5c5f1872b0d5e138c26389dd22d20fbc42482df05aa5b24aa986f306aa0b9a216c08317c60de47b382870bae37421adc6690b8d0d362ec8be3032e053475a432b855220da144c569194d09ae86e8e9884d302f4b5b80be838f009c2534019812e00643be805a8033008c9c8801881331aa4a35910f0131062e0548c288047006402d8097085a025c00c805b0656008c9c091ad194e071c0c58b8104d1062e19581c7031509a66388c9f19462ee45b88c9916521c0c30083c713b609a444486d90a21062e9c08c71193e328c5dc8b7116521c84381818a84d30c8c34c866f0e061c749b986bf1112221cacf87f706b60b220c5c351043a55ec39a826b2d9222840c588790fe5071e9c0821d2af6071c4e79169094a20042ae82890a8609bc25b802f0881008e04b805b00320cac1a69381138e008c64e8b330dfe1c6421888ad10d609ac2168bb508f61782011c09700b600644e3938106560d34011826907a65c3c456886b27020f4c1348c6f174a1c64135842d08f62d72011c09700b60064195834d138e4e0439080230e4610b424e8489176d10b610e957b0859127623d869c869b244402d809700320874abd835127020d3430387352d92062c2fd849d16ca31f463f83d3163a1a64318449d80b64e0404b80190046327459986ff0e3a1274218434d80b6025c10e957b069a10b62758cd68047006402d8097004610b2173c95d05cd122630b8bb288f72dfc410847b114e40d486588ad115e21e443b87fb12ee1c1c3ae84890c0a188c5928c6d2c1a323c28e91031845147614e886b2b1a4114181960b0a3a144c930835b0e85188e300861713b62c5a302c47b115e1fec64e8b272a8a596c64891031849122664a8c9716460c8caa28489220632322f0cb6d0d3a2d721a6c05b0eba31cc6508ca519362eec5b986ff0d2618041e587e31a9e22b4191851116560d3491b44318dfe1db433b8b2484d31bfc3838baa80470874abd84eb01b620d4ab68269031a008c21b8d72885b025c00c805b270210c4216449d915a21ac13544318e4619ac37f876d115a21ac38e826b843a55ec35783510e6a5b240c585fb0e820e141bd837d04d617b40a68cb683171cd487b95c9290212742188265031605345f0449d8e6a5724a4084370cc510b610e957b0d5e2dbc5db87e3115e1fec9c08b272cb610b46124019a5e60062244c6ff2e1e353c45786010ff63084591965916d511b637f964e8847491cb828b1087a70f2c1e68aee86535c149238b08803300648a1412d8cfe127200cc05b012e087400c8bbb136a315c9c0812d2702087421189c70d7904b6595904d11621f5c457867721ee0f2c3ae8c29017a15ac23680a919ce42b40968b728033016c04b801906521a7c10e93810b0a2e9458b8b5d209a0abc27588af07a659ac19d86ab2cfa443460d831723ea51ac05493c715be339c72082bb12390f4e10e8329270216145ae899507a6071c35e447ba09a36d45924423891208742b791e90aae3b8c4af96b310f628f48f088ea865311d410e869f025e0ca44578585162e306c14e80a9123a43dc05e8ce6865308dc2b58b97209a2c2a11bc72324824a6c578412f879e41841f883ef031a420c1a080bb0c45006604b805b043a4e045ce87571306310400c8b55025e59ac35181c7872e0ca44e7412f8eae1dcc04b805b162619dc90688b10fae1c245aa821d025b0e7c0e490f7224e02f40c18e3d1caa071c1f0812f025a208c44887d91c4a084c0fc8ece8033025c02d8c4108ea1a84390821d270207245ce8757130225f4589870918261c1c3a5904d053a006462888af115a11ec11b87fb10ee21ac62690f70912563405e8c53064238f4af188f52662313c21186050bc1) (ReplayFast.packedGroup 6 0x127ca4f83670bb61a0411785d3217a0acc37292b52ae9127e1f683670cfe47240278219042e174ca10849f045e42f437285288bc30fcc2e381f706f1127e33f82f7093e11949d445dba9ce04ea2e4c65322e9171e831801688171aa4a9686c880f7005c14583f3043a005c10c85770cfe47240a9873707820c6c1bc820528d2232403d809e819b102c0668ee48acb3cac7dd8fed1fb637d4757455da38e09a229ec1050a790ca626e832885af0a2c16b454f8a9e06d40cf8e1e8a9f38840d48f0a8a7b0a24ac3442d885a3052117c22f2ba9115600b828b0e6e054c0ff85d908a914b62f6975a8a532a5c143966113b9142626e85088a3b10649184515836e06cc70141818a96060223ec73d0d110ece9e88194856b0ec437683b3056a44249d9820508fa0382287c73d2961138e24187e0898f131c20c8506898f13bcb8d44a58e6e220a24ed4e7277d07ee0a981fa892f1d9caf24001806e00d40008e171c065ddc70942c98fea2f4c164448988ae0bf223ed3c119c211ee018896f2dbd10c6298805512e10ace85e86f90e6e054c1598538884712647b58f7d2125106636e86e30a65105602487d90fba1f0c6e08798860711645ac42d78bb2054c39b8454829f55ec0a98737029d0b5616a88cb060621f478c42d59e2621f476542d185a217b4442414fa542053a097c2d705aa04ba1e9c73311510f0639b838a856f027c15b9462873b0a2c00b414fad8225c40a781968717054c95390bc86cf0a2c1eb43359a3e3b6c1ae8ee6865f08a4455432ba6a623b2194d3d109e614ca173c4570a550b263fa8ba2858f14a464242b38a322372154c4fb09350a26082838b264509767768f470346392a118c2311e9d08de0ba91ec84633a7c77b40a38a1e1452050d11d0f9204fa021c1a31ebd005e9798019002e010a03dc33b07e60fb410b8334808716444b64017a72201ec02180a1002e028c1638018814708c48718c730cfa174c0514231803216444e18c7304625c1c11b423198e600641188c6f0e3231b40518c1b0c0e31ac300935b111221d42ed42319786473c1e895fb278209442c88c3711fe306a00bc0190b22270c00b8019014201ec12e82892eda1644638823120e64902144c329003109765e18018802f0064050976d0b22270c00c804300f602846398329002e08de23791050145005e00c804300f602846398bc306520b9c637846f0b225ca43378c710ee222bc4bb88790c5e31a4342801716ba4d544ed423181321a0cb57933f080a172461b41498e2625fa050c0190af60282097c3c515d5028605091c7003216444e18019008601ec14480a1025e08c42fd825d065e0c8419e8b2b194e300c11b829f115e1fec8e991b1192504be00c804300f60a24050812f0ece0cf4126950f2ce20acc2fd81490e0645b4450889b12ee1e443b78b3924ce129c6614149999a2cdc82688af12ee499c2538cc0825f0064021807b05120cf40508ca50e3a14f43818ca1194e210442c93968143010c03d80190b2204bc4e1889f0142062c0a487130ef6328461484cd1ffd05262c881490e260c7405f8cd3113e0aa4354897f09e638741648e992d82092c72083611c960f8c40442c987ce01aa154c591063a02fc72e8c29099a32820a4cca50a7a062c72f9567252a09a47af962b1f0104be021807b003216446f1833d0aee329429e812f07ae400418e80bf0316393a097c01900f6062cafd85910aee378c73040a1ad4e2c1a03dc07b0d5202841a1806a8143052403d86a900860064b4280a12e6604bc51b908c81435a1400c8591025e41841e78aa90141052603d81490e26588a0a4c07b00860522118c289172608c45ec8bd725021c7429e86ff272d08c61448b93194a1c7429e87030e7e226c3c8876f194d05266398343177600641448ca70d52490438388ad10d632948b685fb2a51028635487670552423429683cf2c1e0c74b8f407b80f6293405040a382922fb2050c0a3008600649c096850af60d9c05040a380f6293403d8043003231cc650859113860a246528ca70e0649044568859138101ee021801900f6028cb42812f8af604ba050cc9d17521c64050412f8b2204bc4e1814998de1c646768b5c825f164430940a3ab0a16442bb8de3079e418409782172c6e421c2f940a197e633b45b0407b8086006403d80a12d0a31cc5dd8c2907aa1a2c3b186451942300c65287030a7a0d3c1de824d0b2213343368b7305421a6405186af1ff60c7427784f31b7e561c7fa8ef11c9a11f40d1941681471d8464d84150c02222466c40a18032329c2c8857719421594614407b8552028400c8591051215dc1e7832b2009010e00c8043029201ec118867f2e661aa42378591014615ec11683d705ce0e748e496711b960d244d68667237a488c518842081471d9c33f97330d5211bc51b91c92ce2028c3338349135a0ad483c96af2bc213ec74c4231829258fc03dc04300321644b94822d0462010c0a4801907820b9c34a846f0b22441458b8ba52ede31c45ae86c50e0e551419188af18d243443fd86850bf601ec16443c180321644b94822d2d0a0d9e5d28c7116ba19ac324938117d90a769a48a108293006414e8231045a0524194c5911bc615dc58b8c1b01523984ab3929504d230fa0a4c22d0d521a04b428343199621b4a53910b0c660ca41cb81488653)))) (q (q (ReplayFast.packedGroup 6 0x11c67d41d383a6084a309c0010c0a19548ed824d0c0e15247c38ab28c17257c3a246078aaa181637486e1179517de67f8d971a7a069468545f3a31e331459045e180e601c482341af9ada34840cd81af1aae5af467440439cbe010c78245db9caa3e7c15f8fc68bb302fc74c4565a5ce1b2a294cbcd1c510aa62bb868d055107666678d24839f1f540ec81cf1cf913f627e91ec8697041c1a5452198660bcc6b490bf049d123e247868e8a3b19ecab5451599b633546af81bb1a1513961bc93c304dd06e60dc8a6c841326e428a8e04813f32cc104809f1db1131e5c983df053910b65c9842d0539127636593070d9106d60da8fee892f23bc7d4447b87960f1454e4455804e092a216c3db15b60f2c59d44218f7204d21fbc07f01064faa1e9c10705e9067e6e3825a833b067c0ce43c7921a15921cec3c7077a2c0a1c5c08513ad0db60c98e98868b255c04543378d1a564427d95de8663096c991432d8206591a195d31905e6201c06e8ec515e90c0e3a890c904a50b560008ace831b0554015812126fd018e564856915a5000603182190001055e68c818d0061005e0318103000300040bd801702a61cdc1c9814f89ba51a44d5853281bf1c649b4874280c7037c0a7842100c6053c0008157002d065e937868b2a2651fa06fc14f09e6005c000806301be05fc0ab82d507a21dd41c98153254207fcabd876309ba151c67285d9032e56bc19542d5802e00040a780630366055e06f83f107aa51ac7ef40638606005c000814f01be151403140df82fe0a540a98737051607fc10192a1020226ac272853880c7005c0a9814f00c61084101804f0002053c0bf801728d603f404981ff14464ba491b96c112de1cdc68240638406053c000801709e607fc511838b05160e4c1eb896907261cdc15c8a23001e026c2778563009e13742a384f1072a055c64e80df024a0db41a983d300c64bdc77440df8df615dc32780de80c71cdca34850d039223b41fb843900c617fc64a4157819e1cdca3484f109ba0ae42b1850d03920d1436586810cae23ac2f388a312661704aba83f700c7182c56f83371a2a35ec419882b105a20143e187db06620cb416a806302ae084a1c5c017029e080c000804f01fa0e2a1b3d44f1a9a222a0a7c01706ce053c04d81fa86cf0d9c74c93d103fd0d9e00b8367012a07ee0a98737051607ea0a7c14f002d07eeb60843081af035c812414f8516053c0fd438b8a8e0e521a6d37725290c0e1cb800085070a0c1814077a0e201da19bc90b1ef10b5e01b803b1df906d61b08faa833f067cb338f3a833f067c0da8e30858f1cdc75a42b781f253720e0cfed1dda06f472541bf8be60adc0e081bf1c39094612882d7035a06fc76442b79ca206f477b42519e9e3bdc0d39004846358ec65e884284133ab40d28f3a8367187c76e8e3d03763b62000c001002e115410b821902a61cdc1bc838b0a8e362a04fc19f1d91022e20d87150a0d01ee1b08f1e8003005c0a9807b013e471c1f9821d002e0fb4294800f058e08b464e82190a8e14ec7cd871307aa0f443b18231042e07240d981f519ca5b042ec8271041200043bb84ef277a0944066827100e214340e48737217a0de4132898528d21bdc5ed8c950116544420f84972eee1a4431d8e6b1d3a3a2c1b08bc68367471c1638f9b07aa0f443b193b3040a34e43bb847b0e6e42f41bc94690dee0ada04fc0171eea0d341f9809f03e6087403d801707da08c428e800f073a07d41f6821d039206341e792d103660cdc642439d802e0fb41f9834d046201ec10c8217085a0f5a1a6c39d0699125e7938efb2022402c0ac810d06050d361f683d707e6027c0f98219043a005c2bb8737069a0de41c585d7050e17da04fc01705160fcc03d801707da08c410c821707ae027c216c1530e6e42f41c583790e6e51a446e89ab05a210b204fd3b307e6086410b8017013e11ee39b838b112e360204fc01702a6027a06bc6bb2059027e00b83f3043a0fb41eb93b30462086410285770d1a1cdc85e831b06f224941a99469013e035c23d42d79e0e3d840d290048463005c24e83f2836708247ed82811fd90606593832316dd03867728f6d03663f6a03dc01702a6005c0708181068e0d2403d821707ce1dec20c89ab1f2501ee03d82d7002d0606070801707e6085c10c807b07da0f440fa96b90462131c365828d1389038603d80170a524eec2ed805508be03840c0895e81c301ec1f985290bb6005c292852107da468c02a845f13ba0384b1b827103ea1ae40e48577136208267ed8eaf1cc2082480740e180aa117c4ee81f50cfe443c470843f236e038401485bd092e1d9c1d583cf1cca4b446aa45dbae12005a2e3c42b1f8e3ec41848e968a530f0400b42318a62015420c84dd0a0e14cc22e873312be102c11844c78302151c67242b58ae616ba159c549232d08c626e84c70a3903868e487b280f7005c03d834706760d0c1a482b3009e51ac1b383e7042e07dc4ee82b501c24e7c11840e18276151c0128531085e03821b3d0f3002d0ace03d834906760d1c00b8367042e0acc0a98d8b2cc21292118c12f04610d9e0fd801680f7005c03d8367002e0fcc03d83ed0432085c3ba82b3093a1b2c5ed846510ad127e7e98e971f9e34a47a143679fd625fa159c9c5002d01ee1f98217002e01ec1f685c70bc2) (ReplayFast.packedGroup 6 0x1bd600295868ddf001472346e9800a363a370c0051b890b6600282d88db300146ee44e9800a13a2368c00513a91b3e00294c88d8f001449d42d3800a0b4a362c00525b10ebe00283ae8d870014a4a46bd800a26a235dc00513111a8e002908c8d3b0014a884693800a5432348c0052a990c3e002830e8d1f0014a874689800a51fa341c00528e519be00292e28cdb001482a4669800a4cb2333c00525190c4e00283128cc7001497d465f800a4cda32ec0050e8d195600292ea8c9b001494c4643800a2bd231dc005213d18c600286668c5b001437d4623800a5c82309c1510861126e24d89f085ab194c32d86c2839f2b540e782d515a219ac5608aa70c2e11fc56695711525182e000872315a5181e9c081928c0b5a0465345f7878a1b5436786d1074d17ceaca8c008b7f559c2df4445888a27c22f0caed13fa0efc4fd4157a782055a2dfd49f017a02fc0e5802500fa05522ded12716e516ee6208589156916e61ee8032899f2b3418f8a92897f4e64289857284eb1bfcb2788ad10d622bc43c866b273224b46b395892b62012c13a84cf097d15ce38d83d28a9b48dc54545158e6e4e4a285ca9507b62fea260c6e50dda0ca43ad44bf82d60b9a24dca63088b162452843d38d265902117c22f04dd0e4667781d103ae3c320edc71914a5073e38c8721158d01860e781db00c23cca0edc1d103b639e219fc6af14c90cde002938a86631a5434f8a4885d30ba486e41d382b6074a163cbe3058d0bde346881285cb26ec679419f82b6067a098c48502610b162b796cc84b702dc19b424d808e1302118ce15126908aeb938866835f08ac67b4009801226fa0cfc1d5179d04c607a893e80e711344a6402197c63dc200fc67710c9005e0de8816800b007c00b8005080a37e200fc073000a1954326801f00421b0c09881ae804300840cf41af804258ec01085bb0b7229c461a96a11875067e32a85b90c9a16ec6e3839080e7005c6fd401f867e005e01086e90dea005c039801f033e169cb9392f8803f005c00f81ae833f005cbbd80210bc2015402980510b76067a0d7c0210bc2015402980510dd21bd42dc85bb2e4e396462389a3133626744cf85ff284a356a00fc571003d067e623850a803f195400b804f0cba015425f86f50dd25c9c2c8878f0b6213cc2b78d0328525e0400f802311b5005e17b819f035e1934370825b046209341e990410aee19340108005080a195432e86c3093658ec00b8a78849b096c0d7824c84630bdc1f382f707c6096c11881af00424f9c53d8c8684b708c417b81af00421ba432a865d0dea36343c784610a5e12d44b6423189e6067e0cf864d0dc2410417b83e704b5067e0cf823104b60bdc96183e70589067e0cf82f68463096c17b85b90b7e4a7c1f382e50caa1934361823085cb0bdc17280210caa197c3778dc706610ede3bd863485ef008432a85b90c9a16ec22286c72376327464a8dff0bfe323a12dc1af04b6067c126c6550c9a1b0c126419f8042067a172c1af0aed096e0d786550c9a1b24126c021147637b42ce8d6c846337fc0108005080a16e42dd918f0be62f120d7c25b09e608c432a825b0b4e0084326824d1b8e1b0c0d78515282906be0108dc70b4e195432686c3004206bca0a424d8462195412d85a70c9a1b24ba082f68463096c279825b0c9a195401085b90b7e0b9494f8dc70d8608c412d86e90caa1e3c12682e5020a169c32e829512f21534b9786e90b760edcb819523066622da1dbc5f71f190b9612686550c9a1b2401085bb0b7218d48dd86e12082197c6e5904b14f9093632f86f7049a38fcb5e82e50ae60eda126c25b088a46ec32a864d0d921ba43c7824d0a8a3e1c0684445804219542dc864d0b760e46364863484b715c412d42f7804216e42dd86352829096e17b93d104b50bee825819285ef0e442d886e90dee181498c82f707d20df217bc655004216e432685bb0d920bec31a82f6872311149e8865f0c0e1bdc222978d076a1bd42d8816f0dd216f4968946b004a276410e81550a5e29fc6e5812f072116f632a80210b7216fc305956307d24a7c11844458b621bd437485330c0e096c2de821d02ea11122dec56f252911160108005080a19542dc85bb0b7a558c31a860b12ce0ccc234943113b21112305c65f0c9a508c17d46078b6218161f283e705f50e4601086550c9a291a17dc0210caa16e432685bb0d9218d48f5402185f600844e64131890237b2010c2fb00de0084098861307ca4fe446b813b0be50bee30281310dd21b8417d8391122a1d4a1c8c60505f61ba432a86f70c9a1b843a986c928850bee09883e9072104c61cb89cd0c0a156c09886e90dc20e5c3a9860508ce182a162c2fb000a16e46e58dff19d20b146c345f39b9634841b18d868723184c3a7975723764fe400284050b72463c53942f78c5a0bda098c9df0262272c3024131826200142028df90c0e38b2098c60509e60e5c37486e10ea618142f981310722181c1168005080a197432696bd1c310e463028397072217ce32a85b90c9a16ec96182930d92493a098c613072e18142f985bb0b7a1524b6a8623000a35b46f68d871a42355c6dc827d0f2e04c22f9c3970723184c39c86e90dea1bdc3708d7d1a4236e465e839085ef197c32682f7000a10142dc85f28c47188cbb38f648c5b16fc5f54623809a)) (q (ReplayFast.packedGroup 6 0xb9c2b2848f0ba23f7413f8f8e82e33bfc7eb8fdb0b525a1c0de817d135604cc138861b0f7a447422c8fdc802f39242b78fdb2d0e06f420b849a80231d4c77281591fae1d2c2c88dab0ed200443678e491dfe005c7ed85a702e23f62008cfd70ea63b940ac87690e96114401d80490b223cdc2698ecd108e211413887bb105e4c2c71c840f0812170411d801100023e3c987824f1c9200ac9454769894653ec3b0c4ad1d2d1d6e0de92d529c91d4e7eb874b08a216442918e971e6e07b425694968e9711e424185a1ac6e3922291c11903ea4a2201cc0391fb9082e77f81ab011e12143d080ac834358640708fdb08aa081c8418ee502c206847ec85a1041e1f6c3ee87b9229a4b8479085230a1a14fc22b8fd6834336ac10580f101d6392474b866903f20682105c74b0a1a58648418ee502c2038422a820b0fb21f0c43e8f212c320dc47ed859701c211541b790f10a8a27ca3a5d61901c218940d0cf2103425862312c371293a3f1c7d88e97062a0c2450645238a8216b404b41a1a1063b9422a94391dca34c4070cfdb040e03840d08f4d1e8514867e283630a422fac7c744879b5600d43348e4888ab07747e342979b564f4433487a28487043c8b042419b5605a40b3815b02c23f647e08f211dca05b41b9836f09f2148c316423f8cd23a5a09ac1351f8a41f41758454844f0d8459841899fb63a5c7a18d89035a3f141f28f211f8e3d0c0888fc1027e1f243d887c50fa202447ed81891fae163c1ed8ba0842b029c0bd810300024f441118f212d720f942c88f431f8a06b47ed85a709f63f5c3128fd8814f3b9410a80a71e85085604a94f707ca00040dbc1910326049491441718a2e1f82053c1a507ca3f12039c29912a100e623c829700723f3c243807280730a5c23c80a702e2085427b80391fb1029e0db8073a93e392201cc5a1052e0a647e0816705263e3c01c828d1f62012c138949f1c9206dc0788073014e34fc7e9421588f20a5c14c8fc102ce0a4c7c7828d1f62089c103856301c23b940b8947b047e1ee415c87db250e39240788597042905c614b82991f820a4c7c787e90fd61ef40b884f728f63b920b8c29705323f040b382931f1e00e41468fb1009609c47ec8fd708ae03e43ce40a7852e0a647e0816705263e3c1468fb1044e012c13880830482090c15c8361250e3b9472490871e8609c405384f71fb25d1422b848502e101ce226807329a614ac79081c90a1a05b216ec2dd11a51d163c783668e8307342b885a886ff088410f808880a72cbc2aa839700a2014c1bf4047811a011c0788035049a534a2efc1eb0bbe51e22f0c12f0bc114f62ab855312bd0a2629e828905d11c6e4dd920112bd18ee31d8b4289ff112c24184ff026d1ba602891aa8beb1ac413685f5255e02cc14c8461110205ec4a880ff06291ab637f87192be50f661ec83df145d16e672a81a91ea514a62158fc6863319dc3b642698e8e1c9c57241cd863215c438987790d16192c8e391cd26e215542a285910efa016c3c685b9039a2abc5ee8b0b183e30945cb8c2907ba344a0e6c5450aaa15c48e691c70e26414c3bc868b06321df42c8805b26e2192c3c685b9032609a4294818b039914a629d85450aaa15c48e691c70e26414c3bc868b06321df42c8805b26e2192c3c685b9032609a429480a9039b398471881a7039a3872294ca8b15fa2c9c59083dd254509a671f8269017e4a5429445b999422b3c5fe8c23164a2ed42dc8c8e863315c438987790c961e342b887130ef21a2c8e693710aaa151429d85c514be29744ff8a1514b208f418c45c583b6295438e8a8288eb115c22584511fb23f4c7e78c3d0ca9105e35685c4825b15bcb4384750ade105c98a812d1e021b5449190d716891b56881856f08de23c425d952d211e195c32d86e91ed519c636f86f10a09105e23a86710c96195c32d856f1ed6105c208856f11e216a4366c5450ccd19c623a8740825b11d409646178e36185a096c671238e2dc2082c56f08de04b42b7846f0cfe1aa4b999179273a0414a798557043e47a2338c56f08de19c4acd86cd28620f0c6ed8ae68ce32dcc549910316d21c1433886d516da1aa4237856f025a1d06a1890928dab1a5436a8a0c8d9b440c5b4856f08de44f4acd8b6f2862126409684051b422db2153c2ab054d17862f0886e884f03bc25584268cdb16c42a280c88b7f571c601451da9463fe2064d2f30191073ea7a8a6e819303242d8853b0cf6158c27884ef09e6139c28e81cf0cda1cd456a874115a24e6456641cf89361da40c9809f0772073c1eb451d8aa6155c4af86cd0a3a155c2a9895f0ed20d9c354956307ae0fc2064c5b10aae15bc27884f309ce154c3a2927703264e042df80c909351d160308e6702aa00943a2810107e62b8c3624745872a1d1406e451da70219b4abc83f30a3a1cd4a41436b86d6399a393c72719411d1e39387418e822b123a2c96b07e51d062c48ace8e4f162463647239eee075c793470d8cd243121b3c3672a0d19ee2aa85b08c532574b7380308c2b19ec87c861522f218a44ba45bb82c2534a28ac86b0a290dae9028d8486cf20742dd40c9819207bc862430386d64f441b34005800a0c0a27ec00509f90a2600282888a7b001429e4237800a08da384c00523d91bee002890e8df30014736403f800a00fa37bc0052949) (q (ReplayFast.packedGroup 6 0x61e7a181ab011e061a1fcc1c91f661632022cfd3009a0b0c13881c9008a392401a83f91eda082c790815d1fae3bfc225911d08121f247a18111027d1026161820b1e42057413881c903ea3a5c07488c1095e4c021fcc0451c9211e4161827102ce3f5c07880351fa601342258fb30b3a3b32022c4791fa60b0c2488fd71f9e011420b8f6c808b3f4c1fc82c30392082c790815d1f66102479b81f5008a3d0a20bc16701f21026138891687473f6c0708fbc85870e4c7e0424d89e63b92105c20b1fad086e1498fdc830f3d0c6a481868417029c77283a307ca3f040b1820b1e8600dc0b780510022093411181c903ee015c74b8f37095a4acc3d788111a3a3f7410d808922422544233849f1fa6144c7ec424d814e3b941d183e51f82058c7e3820b1e8600dc008808101fe040c10c87611d2e2ae472482c303ca4b344f989ef08f2120c26684c91f9e27d412691790d52251c2e88eee8747082c7a18fc51f8e0e8c0538ee5034a40e40538ee504163d0c0878d49081227aa105c0a71dca05bc00881f329c2392449b80ff1d2e082c7e0837107ca41dc7d883151f8a0c240dd8a0c841705bc0f9801129c2392449b80ff1d2e02343b080f504161ebc55d80c6844f115c113420b814e3b940b1838502de07cc00894e11c9224dc07f8e97011a015c3b0923901ea484c01b88111a3a533c7ee8f8f04163f1455d80c70f5a2e346c982b9079e503c98985cf1f9d082e1dc94ca83370bcc6198d69100d029e08b93be8023029c0088fd902ca082c7724011814e066c7b681671f82004479081611dca36ac361419b843a151420b8d4903363f6c7a180111e4205b49798ee515aa069c2224417814e004479093d11dca05947ec854500223c840cd8c4506ef06847b640a7833616bc0538fd90a8a3f5c0088f2103363f6c6228f4306ee3b940d3810f081208ea207cba50b122eea204c1c903ee3a5c79b8091095a0ffebbf80c686ef029c7ec80111e4231147a18fd702e636ac6b0816d00ae3a5c79b8abb0002024425680c70df6426c3d7837306ee11d40ec88df0f310e1e23c84850b41086e14994cf1f1d066e0538fd90a8a029c7ec85a71fae004479084f31dca066c74b949d1daa16447b680f908aa36747a1419b9eda0044790817303363d0c93b800100220856790862507e5066e0b0819b0f49029e0088f210a7616c410a850d0a263f4c9e880111e4231147a18fd708ae16446d58ee502ca043c10d8e4902061a0c02b8e971e6e12b40f392b309421ebc23c87bb017e029c099421b806e00447908c451e863f5c0b78eff034608ec0e4821b03ee015c74b84ad256652b43d78fcf0f3209c46a1423ba5e6126a10ac0111e42014429d85b11fae08549e8811f188a07cc1ff8e49047603fc04d95352a6e248c0c78629055e4c9c8ef423b8b223a5c256823a842b08540088f2127a23d0c7eb84570b22090c772427f8c220e1c9b9421580223c8429d85b11fae115c2c88dab04fe1a0c74b8f37095a0ffc7a1809103ce031c3d7914d042a14fc0b58fc0814f3b94053803702ca3f040d28fc505d6251c3cc43ff823e02540f9819084ff0044790853b0b6209fc0fb93d105860eb608f928884ff39247eb85911d2e12b4105823b84762aeca54423b9dca059422b805d80ba1eba105c01127a23c82008c0111fad062627985ae802726ac7e940118022004a09ec4fb1f9d004600885af09e616c2009c0111eda03e40ad84550b223b9400987a300b72d2c10640139dca00447b680f90b22004c7ec9457002216bc02d856f293d016e0088f431eda03e40ad84550b223a5c256805b16f6083202dc0110b5e062428f8fd308be14347b6813d0b2236ac0d88fc500b6080c1d6820b079e559a105c4951e5e199a02dc05b032506260088f6d01f2056c22a8591298e21f2032c91304765232009c5ef002316447eb80111e86044400985a71fb2078c28b8457280d004e00985a880bb453429f401780520ffc6bf401380263b940ba8fdb00223d0c0888fd70b22078c1058e490206005c7e9845f1356019402e850d031209fca4f41899e8604f474b8f3703121e0213fc45f212a024c27b8d7e80cb040c7eb84a3095a3a5c049949f28d650841528bbf215246dca76405d83c604442c6885d10be1f1c41e87b10282019402e947509a608ee74b8479293d005e0f18111089612a428f858d10ba217c3e3883d084e050474b805d29aa527a009cfdb0b5205640088f430222069c09987c110b61edc3e78fd70b2205f40f192df0ada082c009850d0a3e11e42408e491d2e3f4c9438fcf0206350c30d8c1480233f5c0088fcf002e3a5c79b823b04fe102477285a912263f4c2a2921a881308ec00884091f9d09fe11d80111f9e09fc772840989ee16a213fc23b1fb63f5c00b8e9700223f3c6d58159021a1d6c72496370916124c25d84b70b52196c22e83fb0d9908ee00b8e9700223f3c7eb85910b4e13ec7ec8ee503da145c22b8b2c802f3f5c2c88dab0d9e53ec72484a32d723bfc7728159021a005c7e9844b04fe08ec7ed427f890a06f426995cd026508ee7eb80171fa6112cb5c8ee5021a16442d38fd90a3e501c0b8c1ef1f8d005e0fa892301fe5ae4772810d02b236ac3678e491dfe53ec35b848700223f3c7eb80490b220fec25880170a3247345cd81710b4e064c7ec86c70a2e) (ReplayFast.packedGroup 6 0x166c22a801113e5002e2cd853b001211540088ac300263f4c298844d001633f430e40138b36004422a8009083e27cc00884550b360024561853b048236a46d280e100163c840098195190e13b427d85331f9e1c5c397873308a62b7456b853f280e213c00a8113022a20b420696f70e021b6a009c0091b563b943d18669007d002e00482971d2e3f5c0388fc680133f5c0048fd900163db402380451e410026004800b1eda16747eb40099fae002c7b680471e42056c01e8e970012072407c80ad1dca04347e3819f1f8205fc050887d0f921f0c41e87d9041a1e8c07e80650025028600880a0815b002c7b680ad1e8613cc0d040ad82f2002c7b680471e42056c0e480ad1c924ff424184f71f9d02b60238f21007a3a5c0058f6d001203f46b189ab08c63f4c7e7851f293612f42e5403d818214340058f6d007a3d0c05681a109e63b9400080eb039203347f08f20819b054c060c0ad000200f47a1800b042a00f47a1800b1eda068405684f31dca0004057c1c9286d02b60058f6d1fb205a400080110b3604e43ee914d1fae115c29f80a18a1a025a038c59b02d2115c29f914d2799011e0058f6d00223f5c2ce8153012d0116008815b0392169422b80970a1a01069f18144807b002c0c180c10401002e1058f21001207240058fd902fa00f47a1811100823a5c02780ff135602247eb8fd308c6147c7e7949b107e1f340a34041807a082c0608204807b002c7ec817d04163c84004801103ea3a5c7eb84ad007a3b942798fdb09ee0e1c2ca8fcf012e11442868547026220e47248fd300aa519a01ec1f51d2e3f5c2568f3700163f641058f21001207240ac810d12263f4c02a845f299a392495894a88017082c79081c900163d0c7eb85170b321c2a005d6b903ea3a5c1058f21007a3b92004c1c904e20b0c1c280091fb205ac005841704163c8428b80cd08fa086a01fce97007b01047eb400b80163d0c041908680735ae47a14009801200446d580391dca13cc37c8fdb0a4a3f5c2ca80968073020c008841704163c841618271010e072408680390e72000469a400b839200440058f6d04163c8401f80970a1a00f47ec870b1fad00f60058f6d0416004401f8097007a060c0238008807f002c7b6820b007a060c004803f008a3f64023c52505860e1413881c91b5608141f6974b0df2033201fc03f1fb201162cc8fd6807f002c7b6820b1e42044400882c304e2021c0e492f90e7200e6790815d295d002e01f8e9701d6015c1618167007a00e40c1827100223f5c0228fd708f209c46a885a51fb63f642488fcf08a213cc0058ee4808b025c28687a501c2388c248804509e6214c7ec8fcb0a7d00fe1618167040e00f401c8009070a09c403f81c91b5651ac3468fd700e2011ca1084b3007e0fd2038c0f9002212342458fdb01c23f3c2d1803b08a2239ca69404781b600241618385010e36ac33183130d622714221404589223f5c15b8fce807b00e423c818305860724724803d1eda30b40b380ae807b3924047803908f20b0c0e4820b1e42044409f87c5171a000477f80ac8073002416181c90072015c74b80451eda03ac0b3818304e201fc0438fd7007a011c03884a325661ebc3d587990fb200dc01d83a3027a3b92023cf6d1c9230b402340719fae3db40b38091017e02ec014843d0a1a01c479085271fb216ac02e942a80e303ac0b3811127de10543e4933307023f141758f8e808b00e474b805700120b0c138808300fe021c0e4820b1e42057408880451c924a5405d80291fae3cdc01e8071087a14340a087c929ba0e047e78f8f05263052038cfd71e6e0b0c1058f2102ba3a5c2519502808b3f5c07480350586082c790815d001209c40e480a1007b004422884571f9e3f6428c84ef2412317a01cc183058609c40e4949f1c923f5c01a8eff00723db41058f2100920574088813f0f8a1f243e894dd223a061c7e784571fb613bc7ec403980123f5c1618271010601fc03881c90b3a527c0c191a502ce00447248eff006a3f5c9fe820d11ce120c3ee94d31a3a3f3c2658fdd0a3218ac534400983923f4c02283771e8600247b682c304163c8408880390f921ec401e8e4911b20fe474b403d85863f4c0048f6d06ee3d0c1058f2102ba093401e8fda849b023c0d587d2807b0ddc7a1803505863f4c0048f6d04163c8408880390f92057477f804d04e2112488e403984163c840e4813e8013072413882c31fa60ddc7a180091c92469401c80f1006a01342048fdd05263e3c22480f1006a059ca69911d0b361ef47ec803d049910261618167009a09c40e4844f223d00e61bb82c302ce3d0c7e981c91fb600e474b84091fad00e60048e4901e200d41bb91a50586059c7a18fd3009a09c40e48597223e4ff4227803888130e8c8a5947680130b0c0b38207008a3f4c13881c9293e3f5c74b8409089634340044409808a3f4c02682c304e2527c7eb8d4500020fdc2258db71dc90dde0228fd30586109c790815d08120ddc79081c92c6e07d47248e97095e147c51c4409884e01147e9807f259e39242228f6d0812112622684491fb213bc7e744459c9203c4790851f1e4207240008d9e882f0b0c1c296191ed901161618385082e0112213c2c3070a105e10583f287f351dc7eb404585863c840ae80451fb63f4c0e4851f028a1f3441383f91fad))))) (q (q (q (ReplayFast.packedGroup 6 0x117c3a7874906e21b1420094e886e70dcc37d44139fc609f42098f9c88ab03e47ff444d826a5712209cfe304ee0a147db9695200d071e1b88fb68163071c05883e91fc5071e1069003020e517c1478dcd02ea045c08c811d29323c947a793531ff23ffc186851b1d4203dc69440b1841a400c0b5828f278e0b847ff8e510452093c2e093c705723bdca2f8dcd090602c40e380011e9e049c0c9903f26a5071e3d392d281fb0004706407d883601f404c96ae80fb474c03e87150836071c378850708ce195c34293bd08de18f42ad80892bbe03f425d41c780fa1a1438a841b277a474c82795df28d61ea420984a70d1e009c83c8885289e530c25b407d8836413c3428715277a577c4eb807d038e41e2092c4dd0249112e07c86028893169cbc544458dda1c22181c303222d110e22284490b624bcc2214449a5e615147c64445a5e63f52221c21d00210456abe82b102290d6e304823d06b510de3c18dae82af33840ab442b8f0620c2213c3dd003d108626e80c127a2049220bc6d506cd020e1a89127063e551c2ea808321d2514420ac379081b484c1bd440988de1b1a201c40f15410fe64308c8484af095c4ad420983e208221fac34f074d0d1639b9232864f26944ad42ab8d163e2c5e04291855611dc3184287850e0a4212bc0011b5d03ae38f83db222a22f443c88770cd6192437f86010ae656d4ac480eb1232095c193844d1661007600e86a506890f861e6831887a71c0c38c9644819b19bc06642e5981a1cac3b383d302de0b9410c92550a921c3c37b42e590020e5c39582e487a70e5c3958fcd07a630341a8876724aa152432e865f02aa15542738795012d0f4e1cb872b13750e8e19d85d30d9622347bd4115a062557421b81ca809f013c08a403d809e00f21cdc04f0e350e56027853c86ff013c1bf4387809e17d206ac04f01a900fe027803e8703013c33642a7809e0a9a1bbc04f0c510d5e0278614868b013c4f040c9809e03220abc04f02ad0c4e027834485ef013c4ee42c3809e0bda15bc04f08050aa6027862a852f013c4fb426d809e1dfa12cc04f072901d60278074849b013c6834241809e1b4211fc04f19ad086e027872c842b013ca66420d809e2452105c04f0d79081602789a683eb013c29b41d9809e26820e5c04f130906c602789788343013ca33419f809e25ba0c3c04f12d505c6027896682bf013c4af4135809e2562018c04f00610226027808880ab013c1cd4051a41e0f4a027c04f00aa12dc028813511fa0004472413580aa013c684406f9aba3dda036c69704b101460e4806f00da01540278051044612dc97981350c19051e04b8ac8828b1a9c31841418e32190209ed00b0956402209cc00b062a10ac50641358a8a1ba2028c1c911f2013c02881ca826319dc23f8a0c824b4bfc91885030a5e1c5428c4115824a0d5c0c741138b16329a075c71911761e6a070cf7703a23d4a06dcacf15a2182456540cd99f207fa060c53108321374b3c9216815b03fc08386a900fe020424e843b11f5029635b90c081434f4436c853280e30a0414286be80cb1a24052404781fe0bd2022c09725e639d201fc7630cfa1aea01ec737225609b481886b126ae0ac421c8987130a054493c40398dba281a00ac3e506f9004e04b8e328023246c531400b8012002c7b6820b02e23c82004c00b1eda082c79080151fb2057c0048011007a3b940ba8e3305ea392407f8fd71d2e115c0098fc507ca3f04b5c813b1e8600b40858cdf027e143c2518d0d0f923f749b781d909b1004e008800900163db401e8ee51c6639241dc8013035200e2009c0110012002c7b6803d1dca38cc00a8fd91fae27cc009859f1fb6002c7b68011001205d4719923913ae35a403b82a8807b002c7b68011001248e41058f21007a3f1401f8e490376004c4f4835f1f82591c83b80e701fe3a5c04685df1f6208a49e38521186654043c689e6807f00f47e2800900163db4008820b1e420cb47e0810d027e10843e2403d80163db41058f21021a00dc0048011247200547ec83e51f82143c09f8be31fba1f2c3e287c9102a1ee4a678f8f007a01f409a8e491fae00240058f6d07ca082c7e08f21021a3f1c09f87cb102a533c7c787c90f621f143dc8825002a3f642878fdd006e057c024845701ea44740ec8229007e3a5c9698f4312460bfc1f0839f032500fe0469471124e3f4c17f852c807b1ec4004800b1eda004487e923904163c8400a8fd902be012411194671fae039c07f8e4908ae3a5c88e808d28e2249c0ec8fd305fe08a4296401580163db41058f21001200440be80151fb600f47e082231fae03fc0818e971c9213cc772810d027e1f243d884ad295100f6008800900163db400a8fdb09e63b940be820b1e4243f419683e51c923f140dd83971a69005600a85951fad00567eb856300163db40be80090022088c4f981031c9212140de8ab11d523b92005cfd70016115400480110b3a27ca005c0151e86002c7ec8009048211540088dab01c213cc77287a3036219a47e28fd71d2e12b42ce8ab708162b64007946d1e423f1c9e687c7287100560048dab007a03c40758014807b002422a8011007a03844f9803d0b2e3f6a01ec00b1fb213cc77284551bbd005611f8e4880270bcc4f2400b840e0024005850d0a2e3c840b680131daa15041f940138012) (ReplayFast.packedGroup 6 0xc77b80131e4a02bc020cfff00263c940208f7303ae16745644041874a3ffc0098ea12bce03bc2568ac90b3a16547b9900502fa53842248e512472041c04694a90f5a13bc5c68ff7281e1144241930f0f2500ee0018dcd0cd2187a006c0b11ee5000e7ff803b09e6010475080ef00063d3c0098f2503be003480285950b1e12b43c18781028e000420b93511cfd010601d84f3200a16540018f4f00263c940f181111b9a13dc7fb845109021f940d580010cd2394201dd0030b32400c22b80131e4a000c17e8f4e80075ae4001400d80065ae40068ff70076400c22980131e4a3d3c17e803b011e400a01dc03b27763d3a01dc4f3200a004c79281e31ffe15142ca801b80322b22006c4f709f6003400985310832400c001900520a6164c00d8195018210ec6f1841b2bc2214200dce330033000452b400d89f616a2001cf7300ba000c00693bb1401003652b8189000716c4009836920063c947b981d702b62b2404b85310832000c27d8ff708a60102001cf732006295c0098f2503ae056c02481b9242e11747ff80f908ae14fc42688530f561f0c14d8003001a4474a15827108263a840bb8d628027004c07881230032006c048816c8037006409180f10026373400d809f0b6204ccaf681468037006400985b1024603c40224019822e048c00c80f100263dcc00d803b12aa1154107804d03123bda026c7db0f721f643d581170246006407880a700263dcca23930d001a3d3c063949d1d4100ee08b8123003205cc0098f731b9a111c231845f08ce3fdc7fc8fff200e00ec02680f90242534c0b381611fc60dcc77b401b8ab21cac08b8123003203c40098f731b9a006c1b8836f0e9e01543a68fb7200e039c20083af009609e47fc8ef7089e00dc2dd401b8e561ce408b81230032004c7b98fe302ce36cc7e2870f024600640b980131ee6134403a8fff1d423944046801a82430a1413c8120822f03c40098f7303920744a368f4e803303c40098a01003251b2078c14d2006004c7b981690a1a166c08b8ff708a614fc8a687dd014e03c47ff80f90fc211e4a4f95ed042503c60098f73029a400c2cd81690a1a045c7fb80a71ca203c42718ffe822f004c7b9814d2006166c28680a7022e11e47ff816901f21f8208bc0131ee6053480181690b3614340538fff01f2115c3f0853f229a045c3ee949f00263dcc0b48e51090a401427d81b30162112a08bc11700263dcc0a690030b3604da0a6c0131ee63ffc2ce81171b9a295c5008133026f57b40a98ac8826707e49e886690365045e00993ac814f045c05380131ffe16c425485271ff1045e05384a30026045c2d8957f005a3ffca5184a91ff1045e08b81f91d4212b47ff4117a7a23bdc7a7810f0026027c0e480a70b223dcc7e48ffe814f029c08b80970247004c0918f72822f029c25180131ee6045c091c59d1ffd045e0098ac915fe21c4af640a780263dcc0a980a72006166c56480b183ba3fca053c5271ff212a47ff40918b62025a02ec5970b36401427990028027029c05880011ffe024475080132006166402e814d159101767ff80911d4212b4009805d0b5102460588ef71b9a1a0c08b8e9f1e9d017600990031dee059401b8fff0b3202442868dcd00ae3a8407781231ca201741f482891fc6192c17387e1050a09dc23c90071f6e0c3ca5d405d9fe607c48018ef702ca115c2cc800b060e01745d041239ffe3a8400990031dee115c2cc8091029a0594286805d295104860e38fe28163004c048850d20063ffc22b85991dee02c41218f4e816307cc4f880b1022f07cc491903f2d9d02c60a68ea08123045c2c88013200604840b68ef702ca00dc9cd8123004a31147a78dcd1ffe115c09980571d4202440f380ef095a031c25087af08f21e64a5d80b11ca23a7c36283711fe607947db4133824205b477b8c451e9e3734979849b0d063a7a08bc121188a3d3c00990031ffe166408b8ac88243311400981f7014e3d3c77b810f2006059475081c91ffe03bc25692b30f5e1eec0008132811f16647ff40138026087400985a7200a023c6228f4f1ffe16446e6939b02da042c0908251026e3fdc32a8731093504de22884810fca045e0f48ff2811f1514009c01302a63a0c7ff93d11dee05547a78e9f1ca2023c00985271ff2143425481171fee04dc2f494b8822f045c277900482ab045c8028e510026149c7fc850d126e03fc7ff8d091d420534a5487af105252cc2778ff6829b07c47f941179ca24f4477b801302a6149c0de89f12f16160407f84b6802705bc6228f4f022e05540e481f725e63a840a68ef709ee13cc7fb9005002639440d59519094625b2009c117188a05bc0aa81f7029a3bdc2799005002616547ff414da5e604ac0a6810312e60764669872b0732270c7e68293232905367a7810f1d4202440e48e511d3e09f208bcc451e9e045c77b814d061208941d2c0ff2f150896728802d1d42079c11294a9094612bc28e42259ca23a840748e9f00561ebc3d68225171a3f8ca1683e905722fac3c94309988a3d3c0a68e51011e045c77b8e9f021607240fb8ea104fb03a452b8a510af20ffa0a6c14d1d0508963dd810b02c604ca058cfe304ee0a04142827d08263edc7e290071f3a02c47fb41e5861207941d2892705721ebc3f7892b1f3a4eac5f585cd044a401c13c93348803)) (q (ReplayFast.packedGroup 6 0x3cd2019c0330e261de4325935107a20ee40a4822d00120004904804d15162a8456580db015208f473193651c81013638c804d164a2bf4578869507e90136054804d018a323c5d8961b17f1031605480010326031402a8e30818b1c6434a80c5219901361ee80eb17f22e240d7895280674d441e8822d000248245db8bff164e324401983dd15a1002602680c1015200047b0905f00110306000935100a70f440c9404d88f207f47c1402fa4aa038c026802f26da0e5c39580c10d02014c8858a0d000204fc2a481370abe06345ca413780022b245be858916bd038e1728397045a59941eb80f8809b08b4172804d00a60f5c09b404d81821644017868122160132060c2e5045a02e61eb80c0809b45a4340802f072e04fc5068001009902be07186a90c85014e1cb802f05fe1a04885813f0286014c02680b911920bda026cb9502de1cac0c68223009a040c11780ae828700bc8b4413f872e1cac3198fcc826f0e5c07c41338f06100a097c32705b903d607a84fe82470cf450441218dca1112032c69d00c9047639a8386822f189c1ab4111800211ea083c471269503e61f6801307dd03c66b4832a81d30d4c11940cb90c61b4a025c04b10a902ae07680aa818f067c11540b38de61bba053c70f0481027e2ac855b011101d611680c0805f0e5c395839a80274bcc1f3800d0026041c1f4832101d200bc03a845b171e0c6c1bc80e72f1627c4b6580b301ee0c34071945301ba027c50686af08ee02742f083d905a622d41a180a7018d02ce1f483e7005e03a422d80e70325029e7f2835d1f3d01d6017810700260bd4bc5923921fa03a41f3800d07d22e3c1bc80e72d9601d4838904123961dec939809f01960ba40478543011a02cc41d80a7037639ac7848ebb03d6200a03ac013020e00bc1f480e907ce0bd491c80e7001a04bc1998193003d00be00081c901d20f9c00683e908b62e3c1bc80e7005e41c4116904123961dec939809f214e0ba42a18a0305fe02cc03a82ed1f563ac43888e6281cf4f0481f84e4805f03a422d82f707d20de40098a5707ce00340788b41005e09bc2bd80e714a100be0178027058e10aa078c3e7001a0ccc2f040e9802603a407881531b5d03c60b7801324bd03ae1ee83df168903a60b78013020e000411140e789ba151c219853481970f9c838822d2a7902c610685a8813f0f9c938877b069501d683883b680e303dc6848a9e803b1b9446240138026039c1f3946f25e6007403a821d0326003400fc42d0161004e07383e728de4bcc4e3801d00ea08741f489f1141a0f6400f828f013e0dfc6c9844706860b8417180711ba6248c9498693067e004a00fd2f3003a01d4506821d13e20f6407383e707d2032c00f40e780ea087c1f493d10276116c5c7831b06f204749a9401fa5e6007403a8a0d043a27c41ec83e728de271c19088d1176e287c46a8a1314420a8c15086a1117a00347cf801f0ffe1784185834304e603ac50d40cb866a3372063ca1b176e288499e8a188183178400640b19ea6069477d40af8dba135200ec075043e08741f383e921c20d441d8801d0696580c206845a803b0f9c825865306a20ec49e08075043e08741f48347003a02bcb04837a815f484c39a9572814f39540dd8efa80e327c450683d9001a3f9472a8efb1d4a015c50e8a7d168200d41af816301d21e6c34c8a1f28ba22f4335887900e1027e03a821f043a0f9c08383e90dba1cdc39a873114ca0de4909939b207200ac33c953f24e60b8404f401393e228341ec800d1fca3ee47a98e551df609dc1af8012813f027c4f88a0d07b23d4c0f38ea4813f027c1c684c703e207a473b409f801a0e345c9847b15b5025e8068f27201612247a9409195a206145ff407587ce51bc03a408f9602280a046c39d176d01d619983e700ea40fc2f0407587ce0032033c7fd035a3912001c001000637f4334401787f6005a02ec5f315a5016e2a280c08007000c7b04055ad1a2ff2027c6e70de214ca001c003201d002657e81851515000e69c8ed71cc206a4001803502ea03fc00093d102760bd4795802502160f9c1f2804903c203740048fed050203cc0ae813f0f924474223889506fd01363948ef8808b119c5ed404181fe05d409d802506b249f406e403ba1364dea009c10f03464c82006c00d2006023c00940238136248c0c98f2f009e47ca009c00d00260da4011800d2006004c79280031dee056429f81431099008e006900308ae3ffa006c0131e4a000c77b8159008216440228f7308aa003402d803b00ce003402080451ee611542c880131e4a000c77b81590c3e027c7ff82130fb21f7c3d587c3107a21f42868023293e5b8c750800b095a54bc19284d68047164423c90d509a6128c979802306cd00ee02080451ee611542c880131e4a000c77b8159006e012401d8ea11ffe01343cc87dd03a500ee01d8fff009b003402080451ee611542c880131e4a000c77b815908a23fdc02d8045000613bc514403b801a01040228f7308aa16440098f2500063bdc0ac80370092534c000803a801b0034022c0131e4a01140f78ff2808b010410e89f100823ffc2d3817d0b22004c79280031dee056401b80491b9a09440df81030d9e58dca7b8ea108f20ae40778913095a3fe422f89ab02e209c40058ecd019611641829007051a3eda020c0410002) (q (ReplayFast.packedGroup 6 0x14a414e406782ba007c088801307ca040c000832d1eb6019a0afc3152a720c5a0aec39307ca41c40ae4067801a29f40af915d00cd057e53e8e57034a1ff2088c0130d96000400f801302060f947ad8299055201cc51e936d2de60574006943d0592162c088966d15550576000801f065a040c1f290d502ba379c05d415d87ca004c3b1801f21aa4a540cb80ba803f0f9400f800c82b70f946199562803f0f9481c801f02b60e4c000801302ba30cc03b878d085a16e20aec01f07ca40e400085e128de4e1c979952d05b9056e009814500b24e1c2f0401f87ca40e4000801301fe088c0a3801f028a51bc2f0401f800203fc1118149028e0f9406e8025027640e4000946f003d052635a8731224a4a4a0a3c3e50019051615282f90c9e066a079c0f31851050e73481bb1cad04fe1768a771939027684191f502360ec204cc20100c22b22029c0130f2900fe000805306760d240a180992a4203748888003004e009404e8a6b007e378a04cc14326da000409f8347069202640bc89ab096e0b7204cc09900a6004c55e4143872a04fa04cc3430026548ca35820106920d0c91190dd20f211cc33f814300a6004c04c85af05b9050e3b28144827f014c009936d06760d2454085ad00022b241b593d112b60b74535812480a7051c029936d027e16440a18a3102aa25b20a1c14d027f050c09f814882ab152c2a3815e828f051c1a1946b2a46004c10041478686004c04c805326da050c16e838115a5014e9b683430002014c0aa800102b60f440a3801306d9014e0ad8001028e004c1a182b500a609aa0adc14700260d0c0ad905f21aa437407e415b828e004c1a1815b2a4606ca0adc001028e004c9b683431096055604c82dc829b004c2d54147802613cc2d88143028e05260008ac8828f004c27985aa828707240a1833b2a4204fc0c9905f15d215dc88782dc8287004c030813f0392004c19d834901ba44440138025013a00fc2bb8ae30d1d04fe009813d872a16c209bcc510af231b2099c60515a504c63308657096900ce080903f2409005601981310a06000487e9239042a12646f18015037e34e41e78192806704f4281855302fa0004009813111ba04cc08181a104e204fc53783d70572231c3c585030a8a002c019878b026e0d9ca4f8e7f09463654757413f83260f3ca7b4133827a140c2a280010262231c0998193079e005209ec0010a06231c2a28251026e58dc0df4133893204f469c40158266005428185450262231c09b9295027b343c60d8e7f01e6161c6149125182500562818545118e237400a813788463dac3a24015a52a06fc69c8c45002904ce28181310266004c005923921fa233c10a85090932343c0df871507ca094c0e089b11e0e125c7304133920e1554925895a8263140c38981cd0002142411688ce81e7306c2c48aae81d704f475240a3804a00ac39b861281071cdc85c405181f603cc72e403380a2181424d808301d600cc2c4836712b604c400980a30e4e041405486cb1852324c2fd856b12c6103a051c95b00a218140988013010603ac019858906ce028c099840f05ca3294826800b115e0c8c4bb8b730c5e10243428c9282670144302808312b604c400980a3040e126c07580330b1230a40c5856b0266060c0e2840e826700cc2c4840f2e0a22bc3fd965b0b79028e4ad813101d6126c019858906ce16fc0c987fd0146062cb6940a38bf60f34881856f19260e3c211408380a2181424d80330b120d9c4ad8083020a04c413480132702300c2df8193078a1ff42fd91030ade324c1c7972481070144302849b01060f3c00683cb081d020e4ad808300a2181406485a70066162461491ad0936300c2df8193081e0f14383834f2e0a22b445390692dfa191c0518f5e81070144302849b00661624614856b270216fc0c980031cf607c47a84051a38e00cc2c4849b12b630a4004c571001100ce4ad8ac100a21c9c019937118e10146560805100661812028cac118e6256c82f822d28de2fb463783d507ba03acb0d81328067126c5608c73006609a434a866b0bee2fb402883cd270203aa028c49b18e600cc1348695158219ac2fb8bed00a21c641728c6e80a331cc0198269001a126c34a8ac10cd617dc5f6836701065c3caf988af07be25dc5ae83cf0f1204cc075805118d617f4634408398e61c1c0994051806609a4639869509362b041b380eb084e2fb409987e3115e229c43b903505ca31bc38c963116ba1adc3c48c6b0c0201442f18651010500ce4c7899306ce128c4ad86a90262558c0828013015203ac04c8c1b147a31a4b798519006504c606485ae81d72a2c5958589162d038e979925b138e36ba060c0c1018b4bcc53140c1818215bc52b8783144a160c4f8828b1b5d03062ba8a61018215bc52b878313fe29041e181310b0627c40fa8dae818315bc2bf8a56817f227403e40a9843e088400982a90d9500ce36585fb0e0a19cc2c886b90016343c2b183812d6a492462485a7043e088411a8239057e0af415d88af080e01ccba28e5f1c961fecb76816b0aa1002632284790012081c01980a8817b2a042d98ac88153002410380c11dad00ceab3855d187d0026004856700661d04026d2f3191500ce9a883d1029208b40048479000248240c98033017e157405e81031ca635d40408bcd005241fc240841d00aa) (ReplayFast.packedGroup 6 0x38fc00a816508c6378427a82151b9e5144874861b1a1212dc000819f2afe0f1a0b2c071293e16a40d181652056370c0008599159104960df8545024906fe2d485af0aa60fdc10a407180e234e20decb8f06f2119428341bb804601aa066c46702fe0222004c009019904ce00481328173002405c405d801201720dcc0090bc1048e0048122836f0024a1e40638012018a0dac009197106ce00483ba835f002453e41ad80122f520d3c0091cfd06960048de2834700244d8419f80121dca0cdc00916e1065e0048a60832b002447b418d80122b4a0c5c009180106260048a84830b002464f417b80120f5a0bbc0091771038607081dd03d23cea0b4c009275a15da077cea501de402a0b3c0090aed05967b081e71d5d058604d815f823206420aec17d0089056e0ad857b16b9056e0ad866b0d2a05745a285f7152505760ad815f138e4e040ae415f96be1624564415d801205745488a990c16185c267415d8b122d720adc00916c6162454d414f8aae154c0b8414786a20df20a2c1ab208501c60388ec9037a38c20a1d3d1103100263a08008827f551c0c8811f086104460b98110827340342cd8f7682631c0c9bc9266822741243ac93830071044639586f6816316bc51e80b10cb10336569811318a9032e51f8589183502860f781dd1e3902360f789f8810700dc0ac91f6809b002406085768013417c02680010012020c3f3808d001202463c18256811b01340008193045a023402689a50122003c39b86b900020f543b1871309ba24cc31680a10a5e007487f8435085e1ddc2ba8bd10baa01fc91c85d8812301340008009010621843f3803f1211023602680010012020c0468583154d02360048083009a02341de800c811b00042c18aa0810f04bc56640838106002402680011592321401f858b1212312a041c00901061c6434a804d17ee021c1de8bae810f00045648cbb074d013602691c714650136389905f009a00243c18e75001201343c1876304ae00ec39b8153019a021a026d1cd0886417c004874114ae160c0268a150e8227c452b808300121c6452e8a25273e0ee43fc8a0d03ea10aa026c083142a00243a08a570e321d7c34a84cd14b21824668935b080a2224431886b01964e2455684db0a7610ac1c2968b0b06130485e89f0801303140468009009a0244000859125e600fc48482dc81230234979889f0122133400085bf03263d72048d2f31941023697991c71851020e8e38082810f00ec8794083845a297c82f822d0e82321c389927101062edc000808d01225c7435a8bff045a0d3c31b83a9103e1f5c043903315a1021e1168b26810708b4612407b8b86295a01dc03b01f2085c03d808701be086439b814e80f7086412c403b8432085c009821d01be0f9400082b300f60f5403993950782271401d8083008a4f1c4d58265218e3f540888909027e06d203dc3e501be0acc000850d0026085c10c81c905160f044e2803b010601cc1eb804513560a1c1328249022234cc03d8f2282233c24365813e81e33e5c7d3873d1f55037e10e815301874bcc12b40ab8cae597204ac013001501de3628202804f025400983e500160e4c0138077069a0b044ff40778ec61a2c03b8a4d2a26040c37a402787ca41c41298ea700ee293401394ba812b298404a9381142a0f94006809d877e289204ac1470026002c1c983b9142a1784088904b2072027481f8751124628348fc830706c63a2a035c06b142a08744f8822107ca004c0068dd3022204c409c943d012a4f448fa96b901ee0094334819b01b902561f28a15022200341cb8013044208741c98131027228746e9800b04b2111c4f883851df60d9404a819b02b639546198a0d14fa03c42e386a1064a3a941b880df0186285c0554095843a27c400986690326025209cc39313e243541558077259e0252098d46f0171044600683932702412c04e875101d73bec1b18f9e80d708744f883e5002600340359381207e417c5a4812280d7003450a839713e20e141ec8a0d00d651bc2f08a7d287a28740a29571054a0f74381815f11322fea035d6650d5601ac05c409581ee0dc409c408f8f2a16bc56440758ad227c2011c17b004501ce0008a1480cb1adc032837680e306ac0d38e1c80cf1cdc953837c804700041f2801f004653dc04a81b68047008c00080130b92007c1f282fa8047007c0008607003e00040c9806700460f9482f904b2a3a0034684875680cf0e4c0118001003e253c1f2801300ce020403882f3186635a49c084bb0422563c21e843f049e1ccc3438af3129101c6033801f2d720f940098071011e01d400680730bc1023e03883e5011e0032038c3e500e2412c329800d270e2cca038c3e5216a019c110801f2d72004c1cb800d00e201ce8388bcd028501c630588cd0b060cf2033c393003e0004009822312a25ae41f28147028651bc599938114f9008e00f800107ca008a00fc001003e040c033807300e219a4098878480e34bcc000801300e20c5400f810302ba0f947ad8111028d01c6038801f0206019c039839302ba0f947ad8013065e250c0a380010bc2544c9779259097210b407582c880e3007c081806700e60e4c0ae81a107ca3d6c000801302c24f1c853822928be0dc417786192aea3e64038800c82c3007c081815d07ca3d6c00992f3001a0c540008111885a)))) (q (q (ReplayFast.packedGroup 6 0xa6009802900660d0c81c800d01c206ca014c033002607fc0a98028806700cc00983ef006a00fc014936b0676283450a81550686420c00680b902464f04a9f80db07be27c40ab804d07f6140a01ac02902aa004c2d84033805205541a24029807e004c04e8ae9005200cc2d8826c80670d0c01f80130b620132014c03f013a004c1f783470692033416a904a804300ec04e401f803e0104010817a804b1cec7a940218082011c2c88175024203fc22480230ac64f449df84fd09f60094085960501ba599415286b7062e09549d080970f6a2b4401080291eaa3d7c7888453281100a602a805d125a2b32010c2630be217ac234837e803f003433483b9003e067400f83b90042420c1f54021813604641dc8033031d007e0108669003e011c00a85230b22397c71884891cb9007e02380150a4616440098021009200d40d4801f1e8e3d7477f800b1ebe05ac140851705cd007e0ba801e80434f4433480210a4638940d48f10804319a49e881610a9d006e07f81f72bf2037200cc1f90759005e97982570026006400b801b01c22b2200dc3e30782004c00c8017013204041f185470a96362c07089c51591006600c801b029a003c010401b802600fc1a18155009a2a0200cc0530032152c2a381710002013200cc3e30781005e009801700322b241d6881a802f004c050801a8007000c0be803b002a088c00b8549015a4e5416e4017802a000c01d817d044603fc9ca800f002e149c25b8d09156a316c2c18c62802f00540138013000600ec91c817d044603fc9ca8549012a003c08183790052016405581030e6e051c08e8267002e51a40bd888500ca42a46d88df280530de428684a50e6651a42f693c31ece017c8058f271caa3bec8088159021a00d4141402187f23282001c021013a1d9c00180290e1e0112014c021013a000c06f8c0c8007009c0018021013a0054009817d063a4be466988cf1aa6118c01483cf119201ec060849911ba53dc537407b8026059c0d28e4514b900a622f8463142a055c67093c10052137c8c98dbb049a0adc543807b198d00860008020808b04446064021859e005600980270b4e088410e80450aaa15142a98003013a0dfc00a80b10126064c78780bb02ba0a4c82784110c6a02e42eb80208163087402285a70162151404e80130d96154c1bf862125e6053a049c545043a024a05ec1f11cf901162a292f3043a126c9c0822106a2073c013800300264bcc10e82210b4e05f40388c4506f201143658fa104d102a697981ba804f008c013402d95a204140c6819f03422ad4560871d2d262a2c05480c9005a02f42fd8aa10a76155c0988117159502a60548013159627c4365856b0bf6258c55041a1833e2b04979858515a9067e082818d0cea2b4423c819f271a4dac37f968709ba2b545668563034e1a6c3b58acb115e22b42ff88770a29067e082847903421c540cf81a7815205a20d0cab526d6041456a869f15a21c640c686750dfe2b2c2da8aa1034e158c3b589f1115e0f2c4bb891d007e068485d41a7820a11e42a284208343002c36583010bf62a4caaa966505762a2a082c18d155e04140d083810b5d06860d080132d6615bc7b541a18342004cb5941a1956a1aac352929321523422075c0f903760fc206dc0eb001901b656792f30342036c9798ad5094601b4394830280db4bcc0d084dd155e2b443358697120a240432681b5154e2a8481b864900da22bc5498acd10f200f206dc6e50dfa1c3c38a8aa1155e2b4434b84c301b62b2c65f835b0a9a06d20d0c4a30011067e2a2923127a2016a0b1cad51582161455a414f8b4e000c00a907b2de60d9a050c0a10e45027604e8a508253053c2d8409d818a02742bd858914ae27c410e867a813b1c845128129141a285404e87f880d703e403583f08253065c05c81292d0a067a094c16301721c8451296650662432c45c81291429058e05c8a252cca0f744f896852ae2065c52e81630b0a292a0cfc58913e1060615388b482db02dc044409d813a065a0b2c7150836304410d850080f321dc43c95b52b120954190807882c7296c0b188ad29de28520b1c1630d5a0efc50a41638dfe21acad8838510ea56d412a86010d2a1d7c1ee837913e2054c52885110742185a0a2d381030104de52f800115a22dbc191800b00260384092d5211035032e15083db0d421b5a040cbfd069e2ed2016c6cb072a16ca00bc02d004a05446754003800602040ba80170442158200bc55509e6000c08184f7093213e43958d2c800704942d3800309ee08744f880170932343c97980ca802f000c092821d09ee169c00b81370f0a2afa00bc45f002e110421e84231efa345ca9686af0de904de7be84b6824b000c087d2f31b5d03b609b8c8481274bcc134400380021124b5c816d0026008c0498f6100063fb48138f2b1d5e3cdcbac4093af1611240b6809301ee069c27b8f6b0f1a105a049c44909ee024ca4f81a701da051439d40938bf2126404994ec81db3d4c0d58e548177094461f80711c7e4a54081949f00160ae417582f10176015c0148015024a3d847838eaf1f52043c076827b033e05940be8de109ea118c0d085c128a209147f687e902c6545a0b2cf07205636f422b9026824b01c40d1812502c9067e1b080231fd905960388c3f020602ec012802904a24a5417882eb293e) (q (ReplayFast.packedGroup 6 0x241a02dc18d000a00d44f880310ade058c02d854515a201d43048aa127a20f2c1c7850280eb00d40b1803123c62b2a01ac9f1031a00c401a910315961c1403c83e1233e0f1403a4079915e25dc0c68705006200d42b780050cd6022403c8ad0811322bc4bb9341080a108a03cc5550cf6008c08940358062023c01880890ac600140c686ff0e3211b445788ad114e21dc4359035006a0324009800b00f212fc5668115012101e656080358e3200140448563031a11b44539035219a22b443588af10ee00c42a2816909ba4e34009800b031a1bfc34a873700f230e4285802d270200d2048ca93064658cc03a408f938e2b42044c031011e021e00a85a8800b00c4017800480eb2a9c9c08a8a80634bcc0188ad4806b0c8c54640318f0600c42ee808680632b240c6807515922b340c68aa10e0e022401a81b30ede15fc55a88af10ee1c7c34d85b70f061d745538a8b0afa0d3c9628677053e2a4c43f86b708d6024415682b1096a1cdc20f84350bca072c01882550705024635b84b50d6e107c21785e504aa081201acacd0e3e1a6c2db8089031a2a843838ac90f061d740da8aa7069e4b145498333054a00d43b788af115a21dc44984db05ba15f435b96830e6e0c5c06c825504ce179420f853902a20dda044c78305ba06345508ac913e20ff4457897727021e0c5458091134a2b34311971d2c1a5cf456540798d6e028c39b852f0a6610bc21a814b030e01e401882b12ef101e60c3957704be034c044404d8d6e01e2016c6b900990016016800480db1ae403640af815e0012017c02f000902ce1d18004805300a400240b1ade60012056d665000902ae2058004814f1ae4168409f950e001204cd10d0009025e474800481271ae41ba408b8d72203a042c6b90a8502063488004808b0114002407d8d724bda03dd179000901de3c3800480df1aac00240658d020012031c6b90c7d017635c863480b31b2400240558d960012029c6ff0e0e2eda026c05300aa01345b34055800a015402985911526162c5aa812d271a2d3c5b58a0d033624bc286856b04ea188c5b7405580a600140ad8a0c80a74bcc5b9404d8b062a4a01dc03b1fbd011601491a280830a64066403fa72a0272002c03f09ba06149798ca1000a2ff4311973d051619349c08c9d191e2b3c5da86fd164a0f2418c88af12ee499cb06858b0bf6598a002c39f194206145da80810e0e0efc0028acf0b060f7464289c702823272002d3af190a001445380cb16da07d42bf8c50807f4bcc65080650e8d00160c2919f2e9a323c0028c22807308749d6809c800b00fc01c800500820114827824704360c42020c039007e413c8e9841b008215bc46385030aaa08c45704041809a0016237904f23a60a4c020807d0d5e0012020c03f00a6440c2378039209e474c14986850e2a091c02c80850c7a1abc35181af013a018c020800100aa0174370829105b20c4c97c80fc80bb1bc4379805c80b3413c123910323a6106c3428d53062602d4aef40538072413c8e9829308361a1416f80bf048e014c2ad808b0626138405a844c80a7022405b95de807300fc82791d30526106c342871508f200e402c80530e7202fc12d809f011205940ba84ed2bbe0bac0378337035e027400080551e623d2c4528f4880df10a4032c00114b9018e04e80010325017e373875480a700e48e9904f0526016431e86af007e11bc00286a3035e027400080410326017a020c6e705b20032002c185000a1d9c029804080bf4f4401c91d3209e0a4c02c863d0d5e00fc237871504b61a8c04481af013a05e40ba800102ca0154276805d01660e44567405d9ab218b202cc0390836474c8278685010a1864aef807d05d60b6c09d90870236017a01cc12b007e474c20d904f00720174042846708c205942b18059210e046c03187f1046a01941e783b480cb2ed40c2809d101a2ff2031c2eb05b6017e1da81af001901768278039048e474c149841b0e2a01342b7821b0a0205e40b682c4807300fc076904f23a60a4c02e803f071615bc82791d30526106c31e805f007205e44eb405f8ade08c202ec03f209e474c14980d101da0b0c125802b23ea1c946504059a09e091c20d82970899014e5e483bf07862bda026c03f01d901162b780ec807f5cf40d7803f008305ec006403f807e19848278041001a0bac75140418e6e137420d8715242e0ca4283403f8e6e106c38a803f008218eca274041a09e474c14987150e6e1374316921d06aa24cc09a841b0082141c8f793d1010a5d4c31e84390bce0602020c737209e474c149871509ba18b490e83551266106c2a3854b011202dc226403f89ba106c38a83110db2485a01ac06313e100ce979801d80664384014801d01f200fc0bf8033006a203c053828b0ac1007600e934e807f0074009803f0b62295a01fc013150100ce00e8035002602749d68a57001a00cc037401d806a03e4009801d013a4eb40068033007e05fc2a38171009900fe00993ad0272295a019ca250066283200ec0130ece055c26f801d02020d0402685b109e201da00ec15709be0a540149715246e4a5c841803f02ce041c208801d02fe26aa01fc013025100d607c801306720ccc01a803f009a16c42a981b0807f055c67091f309be47d437290ff19e206c201ac1b9001900ce1ed81b68053004c014813d002d) (ReplayFast.packedGroup 6 0x86002881b000a00d4a908e1b03aa3a4a00ec00d00220024014801d07e616c402a801b000a010498480211b0a3f44084401d801a006c0028009043e248c00e927700490076979801d0376087c014800d00360eacabc8011001200ac08f909d06f65d6c02a402ba5e606ec00a8066803b00a400bd2f301d5004600680170022002400e9713044228d200ec0a91036001200bc01107ca001c00080050036206c00283e500320282008c0070002006c00280090016248c01280f9000e000400d80090016005410f83ab188a484c1bd826506fe1374b34400f864600b2005c005024a0fca004c00f001a002400583810021002e004800f05ca40fc1dc912700161cdc00682af002a04fc04d80990cd600f445887d700ae0254009822123be09841bf844727e64e04a7b93c7154a4bcc0dd82070a1a16440c18007063e16a402885630386360cb9e805d13da14ac06b400b801e0034893800525e6005c009821f002a08840dd96b9188a051c37581bd0015005e0078009001a0324008c007224e4e0400680050022005c01593d10039005e0038005003200ba007c00d224e3cbc81f938125e61d9c00b800f00de026431c80190322049c4ad80070e6e0b1c1058533004613c4019400fa24e40fc006801725e6030c39b800f027e026c05282dc8067001c0028d8528d600be0178161011900be0028d850136001c0af81dd03de3aca006c001000d002e017805480134bcc89380070002002c009800d00320294004400d800e008c000835125e60df439b81328017449c81f800700020014005800d006600646914033800e0004018c0a1000900760008941000900460038001000a51ac7e88d84801b449c81f8007000200141f9800b87c600c400c881a800f065c005800d018a10dc003800d013a4e044ff4007800e00340228385018a1e0c01983b901c6087402981db0cee00f4456886b14be17bc3a1400d8072002e0058a57001a002c52b8007138e4e044ff80c514be1c640028a15209a22bc4538877206a58c4506831f0166296a005c0c50b060012003c0070022043a003c03f0022027497993810096002c049808b000e03e400e8295000a32bc40d4007807e283434c8011013a4bcc02385c5270206b4021800b0642285402c804d009616c478095fb07c6013c7b78e3d0712016c003934f09de3de202dc04b1efe013e008809d008e4e0401f800b009601342d889ff141a1a6497985c5035a010c1908a1500b214ec0e487030772013c3608889110e21ac3c887f70e7e23d401e82cd0596183c0ca9696809f00fc50686990022027497980470b8a4e040d6804300160c8450a8059009601342d883e3077216449a784ef09e60b5c6b8804e80b31c0c13f404f832e238c6d18d4e809b004411d400b807e004404e93810015012e00892f3043a126a01fc01125e600fc24d404780220b9404e400b941a002c19189fe8023007c172801080730a2c00f4011803e0a2c00f92f314c61a549c089ff14be065c3358005142a0f4c8268e9500220f7c457938d141a013452d400d80720032021c137140900fe04e84eb047e110a01ec0530ed900ee0028025884a3a940f68f268037006c012800503d2078c793401b806e009400281e903ce007c00d8ea4804b0014012803b000a02f47a9403b806e007c00dd127003500de0708004806b05cc902927723e2047ca908527006a06640b992770a4e269403f904b0a921514007973d01624f9404f40358cb6199425a80e4806700a4035402f9d2607bc5078054805708244a5402180f647c200fc021001b064c006801f00420014015866900c100ae006802115c6001200fc02f001a3a64010800d27a2399c002400d801a0084002801f0042001473e81e91d49007e0f381f11ea5003600f8013001a193c32b8058801b007c019800d01fe00840bd8065015a02ba00fc021005e008c01580ff089200d401b8669000a004c00f838d03d207bc788816f138e088a01bc6df00bd00d60108005006a290c334403581fe00bc0108005006a088c023816f0f6a0e3201ac095002602e415c802b004203fc224802f004600142c8821f029200d49e8801f09f615bc027896501e500d6028838d04ba5cc4021806903d205ac22b8ec91c6200dc0258f3f014e11947ab8f550952144c07a402b805603fc0178021010e5e2c02386710cd201c2015c0330056000c006402b8b5200f401a802f00420014009923900764f4471981750276243401581a30932106c98a824f10e602e201dc50525fe1c5487e9239002600ec055807705b900f601080050dc61bc43758237246213a407b403b80c63c3a01ac02f004603e40018021000a03dc01780232a12050a019c02f00661e7c0bb403387960ef40c5402f804200145128a15069e00cc017803f032e1c1c1df8a5f14c60f740a04033832e285451283bf1b6a229c81a88af10f2008400286b3141a19ac04e92f314c60f7434a90ed007a296a010c00100e60274512803302f600849ca815303fe4a840fd8545002e003c01a834f0772054c0ff8183141a581c89788b3254207ec2a28a570f2a13142b183db247e062201ac06500761cdc0a981f501aa033c074806f018e025c0408259063500ce000802100660fc2018c379061a3612002d2f315aa00c40028035156a058c03680310ade00d40b1805b0766))) (q (ReplayFast.packedGroup 3 0x3a005c1c906a24e04004800d29ee5ae40b78007004610549e38aa50016006404a8a89001f000c04a8f9f201a015c77d8fe5201609ec113400d83923f449e8800700124312005c1c9023e1fb2004c009001a00c400680050012206c00c800d006e00260138009001a006c0028923004a03e4006801b07560024005923925e605bc08f909d06f604bc93a400b80124bcc008800d000a0074005821f002a006cabc89232702005c1d583e5210e008408f909d05ca0dec532975b012a051400780f103e200b49e483df15f50086005800d0012006c491803a802f004c00b400b8b62003400d801d00220024010807d0015) (q (ReplayFast.packedGroup 2 0x3c9c77d8f9f1fca40341b0851715dd003e00580a0801b002c979800d0376420c00381c900121d9c3868d84801b002c9c08379001a003c6c2808507e5003e01483f2801b5ae49c094f70026002c1bc93c70012003449182ff04c202541bf8f271f3e176c77d900b01f6111c024827b0105003655280f901de) (ReplayFast.packedGroup 1 0x7003e000400281c90036002c0e4835127020024003800d001e004ca7b96b9004648e41be837901ce1cdc9e380030bb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35151 : (runProg 6 (evenMask 217) (s35151,get4 s35151 0) p35151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h45 h47 h64 h78 h90 h91 h95 h96 h104 h106 h109 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35151 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,Z7759,(R u1 Z4 1)⟩,⟨(R (R Z755 u95 95) u111 111),(R Z4761 u78 78),(R (R Z755 u95 95) u111 111),(R (R Z755 u95 95) u111 111)⟩,⟨(R u65 Z1700 65),(R (R Z5564 u45 45) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,(R (R Z6712 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u68 Z170 68),Z3809,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u4 Z987 4),(R Z4901 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1935,(R (R Z5817 u45 45) u109 109),Z1935,Z1935⟩,⟨(R u117 Z2783 117),(R Z6937 u95 95),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4089 u45 45) u109 109),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1131,Z5111,Z1131,Z1131⟩,⟨(R u106 Z2183 106),Z6094,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2948 57),(R Z7161 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z595,(R (R Z4523 u45 45) u109 109),Z595,Z595⟩,⟨(R (R u91 Z1392 91) u95 95),Z5305,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u47 Z2410 47),Z6382,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3209,(R (R Z7482 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3596,(R (R Z7829 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u96 Z804 96),(R (R Z4798 u78 78) u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1771,(R (R Z5682 u45 45) u109 109),Z1771,Z1771⟩,⟨Z2699,Z6749,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z218 65),Z3862,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z4944 u45 45) u90 90) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1976 u104 104),(R (R Z5834 u45 45) u109 109),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u53 Z2821 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4174,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1182,(R (R Z5166 u45 45) u109 109),Z1182,Z1182⟩,⟨Z2217,(R (R Z6166 u64 64) u128 128),Z2217,Z2217⟩,⟨(R u57 Z3011 57),(R (R Z7237 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z656,Z4610,Z656,Z656⟩,⟨Z1448,(R Z5368 u90 90),Z1448,Z1448⟩,⟨Z2467,Z6478,Z2467,Z2467⟩,⟨Z3372,(R (R Z7545 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z887,(R (R (R Z4851 u45 45) u78 78) u109 109),Z887,Z887⟩,⟨Z1815,(R (R Z5717 u45 45) u109 109),Z1815,Z1815⟩,⟨(R u53 Z2721 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z281,Z3930,Z281,Z281⟩,⟨Z1090,(R (R Z5021 u45 45) u109 109),Z1090,Z1090⟩,⟨Z2032,Z5861,Z2032,Z2032⟩,⟨(R Z2883 u64 64),Z7058,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z515,(R Z4278 u90 90),Z515,Z515⟩,⟨(R u96 Z1222 96),(R Z5206 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2267,Z6242,Z2267,Z2267⟩,⟨(R Z3074 u64 64),Z7339,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z672,Z4676,Z672,Z672⟩,⟨Z1508,(R Z5401 u90 90),Z1508,Z1508⟩,⟨Z2560,(R Z6546 u104 104),Z2560,Z2560⟩,⟨Z3420,(R (R Z7642 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3756,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u91 Z948 91),(R (R (R Z4881 u45 45) u78 78) u109 109),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u68 Z1854 68),Z5746,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2749 117),(R (R Z6880 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z330,(R (R (R Z4018 u45 45) u78 78) u109 109),Z330,Z330⟩,⟨Z1114,Z5044,Z1114,Z1114⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6010,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2932 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4394,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1302,Z5281,Z1302,Z1302⟩,⟨Z2293,Z6322,Z2293,Z2293⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7394 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z717,Z4722,Z717,Z717⟩,⟨(R (R Z1574 u27 27) u32 32),Z5526,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2634,(R (R Z6650 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3475,(R Z7691 u104 104),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R (R (R Z7781 u64 64) u95 95) u128 128),(R u1 Z9 1)⟩,⟨Z762,(R Z4767 u78 78),Z762,Z762⟩,⟨(R Z1734 u42 42),Z5570,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2677,Z6727,Z2677,Z2677⟩⟩,⟨⟨(R u68 Z174 68),Z3828,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1002 68),Z4907,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1948,(R (R Z5821 u45 45) u109 109),Z1948,Z1948⟩,⟨(R u117 Z2787 117),Z6957,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z384 u104 104),Z4093,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1146,Z5129,Z1146,Z1146⟩,⟨(R u106 Z2187 106),Z6106,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z2955 57),(R (R Z7172 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z625 u45 45),Z4532,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1410,(R (R (R Z5332 u45 45) u90 90) u109 109),Z1410,Z1410⟩,⟨(R u47 Z2420 47),(R (R Z6400 u64 64) u128 128),(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨(R (R Z3259 u95 95) u128 128),Z7501,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R (R (R Z7842 u64 64) u104 104) u128 128),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z4822 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R (R Z5686 u45 45) u109 109),Z1788,Z1788⟩,⟨Z2704,Z6769,Z2704,Z2704⟩⟩,⟨⟨Z248,Z3874,Z248,Z248⟩,⟨(R u117 Z1058 117),Z4975,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u47 Z1982 47),Z5838,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u117 Z2835 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z436,Z4198,Z436,Z436⟩,⟨Z1195,(R (R Z5170 u45 45) u109 109),Z1195,Z1195⟩,⟨Z2225,Z6178,Z2225,Z2225⟩,⟨(R u121 Z3028 121),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z660,(R (R Z4630 u45 45) u109 109),Z660,Z660⟩,⟨Z1472,(R Z5386 u90 90),Z1472,Z1472⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R Z6491 u64 64) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩,⟨Z3380,(R (R Z7563 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3692,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z903,(R Z4855 u78 78),Z903,Z903⟩,⟨(R u4 Z1822 4),Z5723,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z304,Z3967,Z304,Z304⟩,⟨Z1098,(R (R Z5029 u45 45) u109 109),Z1098,Z1098⟩,⟨Z2041,Z5867,Z2041,Z2041⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z7067 u64 64) u128 128),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4291 u90 90),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u96 Z1228 96),Z5231,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2271 106),(R Z6258 u95 95),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3088,(R Z7356 u104 104),Z3088,Z3088⟩⟩,⟨⟨Z705,Z4683,Z705,Z705⟩,⟨Z1518,(R Z5405 u90 90),Z1518,Z1518⟩,⟨Z2585,(R (R Z6565 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3427,(R Z7661 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3776,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z956,(R Z4885 u78 78),Z956,Z956⟩,⟨(R Z1865 u104 104),(R (R Z5790 u45 45) u109 109),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2754 53),Z6899,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4026 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1118,Z5070,Z1118,Z1118⟩,⟨(R u106 Z2164 106),(R (R Z6026 u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2936 121),(R Z7122 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4410,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1311,(R (R Z5286 u45 45) u109 109),Z1311,Z1311⟩,⟨Z2364,Z6342,Z2364,Z2364⟩,⟨Z3158,(R Z7428 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u47 Z721 47),(R (R Z4735 u78 78) u90 90),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R u96 Z1649 96),Z5535,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2646,(R Z6666 u104 104),Z2646,Z2646⟩,⟨Z3493,(R (R (R Z7722 u64 64) u104 104) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3583,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u1 Z14 1)⟩,⟨(R Z782 u32 32),(R Z4782 u78 78),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u106 Z1743 106),Z5586,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2684,Z6734,Z2684,Z2684⟩⟩,⟨⟨(R u1 Z186 1),Z3833,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1010 68),Z4928,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1968,(R (R Z5825 u45 45) u109 109),Z1968,Z1968⟩,⟨Z2806,(R (R Z6970 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),Z4134,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1167,Z5137,Z1167,Z1167⟩,⟨Z2191,Z6126,Z2191,Z2191⟩,⟨(R u121 Z2977 121),(R (R Z7187 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4590 u45 45) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R Z1420 u32 32),(R Z5338 u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2454,(R Z6426 u104 104),Z2454,Z2454⟩,⟨Z3331,(R Z7513 u95 95),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R Z4838 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,Z5692,Z1797,Z1797⟩,⟨Z2709,(R (R Z6778 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨Z254,Z3878,Z254,Z254⟩,⟨(R u117 Z1065 117),Z4995,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2016,Z5845,Z2016,Z2016⟩,⟨(R u117 Z2845 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z461,(R (R Z4222 u45 45) u109 109),Z461,Z461⟩,⟨(R Z1208 u32 32),Z5181,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2237 u111 111),(R Z6210 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7297,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z664,(R (R Z4646 u45 45) u109 109),Z664,Z664⟩,⟨(R Z1496 u95 95),(R (R (R Z5391 u45 45) u90 90) u109 109),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),(R Z6510 u104 104),(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩,⟨Z3386,(R (R Z7577 u64 64) u128 128),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3727,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z915 u90 90),(R (R (R Z4868 u45 45) u78 78) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u4 Z1831 4),(R (R Z5728 u45 45) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z316,(R (R Z3985 u78 78) u90 90),Z316,Z316⟩,⟨Z1102,(R (R Z5033 u45 45) u109 109),Z1102,Z1102⟩,⟨Z2047,Z5962,Z2047,Z2047⟩,⟨(R u57 Z2918 57),Z7072,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4302 u90 90),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5251,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2278,Z6274,Z2278,Z2278⟩,⟨(R Z3099 u128 128),(R Z7366 u95 95),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u47 Z709 47),Z4697,(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u96 Z1530 96),(R Z5412 u90 90),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2605,(R Z6594 u95 95),Z2605,Z2605⟩,⟨Z3443,Z7671,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3784,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z970,(R Z4889 u78 78),Z970,Z970⟩,⟨(R u117 Z1903 117),(R (R Z5794 u45 45) u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2758 53),(R Z6908 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4038 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1122,(R (R (R Z5080 u45 45) u90 90) u109 109),Z1122,Z1122⟩,⟨(R u106 Z2174 106),Z6038,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2940 121),(R Z7131 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4482 u45 45) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1375 91),(R (R Z5290 u45 45) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2386 106),Z6350,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R Z3182 u64 64),Z7449,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u47 Z725 47),(R (R (R Z4743 u45 45) u78 78) u109 109),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5553,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2659,Z6674,Z2659,Z2659⟩,⟨Z3503,(R Z7737 u95 95),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R (R Z7814 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u96 Z792 96),(R (R Z4793 u78 78) u90 90),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1750,Z5662,Z1750,Z1750⟩,⟨Z2695,(R Z6742 u104 104),Z2695,Z2695⟩⟩,⟨⟨(R u65 Z208 65),Z3858,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u68 Z1016 68),Z4934,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1972 u104 104),(R (R Z5830 u45 45) u109 109),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2810 53),(R Z6986 u104 104),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4158 u45 45) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1178,Z5158,Z1178,Z1178⟩,⟨Z2197,(R Z6146 u104 104),Z2197,Z2197⟩,⟨(R u57 Z3000 57),(R Z7193 u95 95),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4595,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u91 Z1429 91),(R Z5356 u90 90),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u47 Z2459 47),(R (R Z6446 u64 64) u128 128),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3353,(R Z7522 u95 95),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3644,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z877,(R Z4844 u78 78),Z877,Z877⟩,⟨Z1805,Z5697,Z1805,Z1805⟩,⟨Z2715,(R Z6787 u104 104),Z2715,Z2715⟩⟩,⟨⟨(R Z275 u78 78),Z3882,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1076,Z5007,Z1076,Z1076⟩,⟨(R Z2026 u104 104),Z5855,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z2859,Z7049,Z2859,Z2859⟩⟩,⟨⟨(R u106 Z470 106),Z4246,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u96 Z1216 96),Z5192,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2241 u111 111),(R (R Z6230 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3052,Z7303,Z3052,Z3052⟩⟩,⟨⟨Z668,Z4650,Z668,Z668⟩,⟨Z1500,(R (R (R Z5395 u45 45) u90 90) u109 109),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6530 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3413,(R (R (R Z7604 u64 64) u95 95) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3745,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z938 u27 27),(R (R (R Z4877 u45 45) u78 78) u109 109),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1837 4),Z5732,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),Z6861,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z323,(R Z3994 u78 78),Z323,Z323⟩,⟨Z1107,Z5038,Z1107,Z1107⟩,⟨Z2056,Z5986,Z2056,Z2056⟩,⟨(R u57 Z2928 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4374,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u121 Z1280 121),Z5264,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2282 106),(R (R Z6292 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3103 u128 128),(R Z7384 u104 104),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z713,Z4717,Z713,Z713⟩,⟨Z1567,(R Z5417 u90 90),Z1567,Z1567⟩,⟨Z2610,(R Z6630 u104 104),Z2610,Z2610⟩,⟨Z3469,(R (R Z7681 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3800,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z980 4),(R Z4895 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,Z5800,Z1924,Z1924⟩,⟨(R u53 Z2763 53),(R Z6923 u95 95),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4066,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1126,(R Z5086 u90 90),Z1126,Z1126⟩,⟨(R u106 Z2178 106),Z6058,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2944 121),(R Z7141 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4502,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5294,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u47 Z2406 47),(R Z6366 u95 95),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R Z3205 u128 128),(R (R Z7467 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z742,(R Z4750 u78 78),Z742,Z742⟩,⟨(R u1 Z1663 1),(R (R Z5560 u45 45) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z6694,Z2665,Z2665⟩,⟨Z3530,(R (R Z7753 u64 64) u128 128),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R (R Z7762 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R (R Z756 u95 95) u111 111),(R Z4764 u78 78),(R (R Z756 u95 95) u111 111),(R (R Z756 u95 95) u111 111)⟩,⟨Z1706,(R (R Z5565 u45 45) u109 109),Z1706,Z1706⟩,⟨Z2672,Z6713,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z171 68),Z3823,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u4 Z989 4),(R Z4902 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,(R (R Z5818 u45 45) u109 109),Z1937,Z1937⟩,⟨(R u117 Z2784 117),(R Z6940 u104 104),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4090 u45 45) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1134,Z5112,Z1134,Z1134⟩,⟨(R u106 Z2184 106),(R (R Z6098 u64 64) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u57 Z2950 57),(R (R (R Z7162 u64 64) u104 104) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z599,(R (R Z4524 u45 45) u109 109),Z599,Z599⟩,⟨(R (R u91 Z1393 91) u95 95),Z5309,(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u47 Z2411 47),Z6386,(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3211,(R (R Z7485 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3606,(R (R Z7832 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z806 u78 78),(R Z4814 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1773,(R (R Z5683 u45 45) u109 109),Z1773,Z1773⟩,⟨Z2700,Z6760,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z219 65),Z3866,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u53 Z1041 53),(R Z4950 u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1977,(R (R Z5835 u45 45) u109 109),Z1977,Z1977⟩,⟨(R u53 Z2822 53),(R Z7007 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4178,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1186,(R (R Z5167 u45 45) u109 109),Z1186,Z1186⟩,⟨Z2219,(R (R Z6168 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u57 Z3013 57),(R (R Z7247 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z657,Z4612,Z657,Z657⟩,⟨Z1450,(R Z5371 u90 90),Z1450,Z1450⟩,⟨Z2469,Z6486,Z2469,Z2469⟩,⟨Z3373,(R Z7555 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3689,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z888,(R Z4852 u78 78),Z888,Z888⟩,⟨Z1816,Z5718,Z1816,Z1816⟩,⟨(R u53 Z2725 53),Z6821,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z301,Z3950,Z301,Z301⟩,⟨Z1092,Z5022,Z1092,Z1092⟩,⟨Z2033,Z5862,Z2033,Z2033⟩,⟨(R (R Z2906 u104 104) u128 128),(R Z7062 u104 104),(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4282 u45 45) u90 90) u109 109),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 Z1223 96),Z5223,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2268 u42 42),Z6246,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3075 u64 64),(R (R Z7342 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z675,Z4678,Z675,Z675⟩,⟨Z1509,(R Z5402 u90 90),Z1509,Z1509⟩,⟨Z2576,Z6550,Z2576,Z2576⟩,⟨Z3422,Z7650,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3757,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z950,(R (R (R Z4882 u45 45) u78 78) u109 109),Z950,Z950⟩,⟨(R u68 Z1859 68),Z5749,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2750 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z332,(R (R (R Z4019 u45 45) u78 78) u109 109),Z332,Z332⟩,⟨Z1115,Z5048,Z1115,Z1115⟩,⟨(R u121 Z2123 121),Z6014,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2933 121),Z7114,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4398,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1305,Z5283,Z1305,Z1305⟩,⟨Z2348,(R Z6326 u104 104),Z2348,Z2348⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7397 u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u47 Z718 47),Z4730,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u96 Z1643 96),Z5528,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2635,(R (R Z6652 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3488,(R (R Z7696 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3568,(R (R (R (R Z7786 u64 64) u95 95) u104 104) u128 128),(R u1 Z11 1)⟩,⟨(R Z779 u32 32),(R Z4773 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1735,Z5571,Z1735,Z1735⟩,⟨Z2678,(R (R Z6730 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z175,Z3829,Z175,Z175⟩,⟨(R u68 Z1004 68),(R (R Z4913 u45 45) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1957,(R (R Z5822 u45 45) u109 109),Z1957,Z1957⟩,⟨(R u117 Z2788 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z387,Z4095,Z387,Z387⟩,⟨Z1151,(R (R Z5130 u45 45) u109 109),Z1151,Z1151⟩,⟨(R u106 Z2188 106),Z6110,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 Z2973 121),Z7173,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z637,Z4549,Z637,Z637⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5333 u90 90),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u47 Z2421 47),Z6402,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨(R (R (R Z3260 u95 95) u111 111) u128 128),Z7502,(R (R (R Z3260 u95 95) u111 111) u128 128),(R (R (R Z3260 u95 95) u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R (R Z7845 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z4823 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z5687,Z1789,Z1789⟩,⟨Z2705,(R Z6773 u104 104),Z2705,Z2705⟩⟩,⟨⟨Z249,Z3875,Z249,Z249⟩,⟨(R u117 Z1059 117),Z4977,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1984,Z5839,Z1984,Z1984⟩,⟨(R u117 Z2836 117),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z440,Z4206,Z440,Z440⟩,⟨(R Z1203 u32 32),(R (R Z5171 u45 45) u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2230,Z6190,Z2230,Z2230⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7289 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z661,(R (R Z4634 u45 45) u109 109),Z661,Z661⟩,⟨Z1479,(R Z5387 u90 90),Z1479,Z1479⟩,⟨(R (R Z2502 u104 104) u111 111),(R (R Z6492 u64 64) u128 128),(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3382,(R (R Z7566 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3696,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z911 u90 90),(R Z4856 u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1825 4),(R (R Z5725 u45 45) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z306,(R Z3976 u78 78),Z306,Z306⟩,⟨Z1099,(R (R Z5030 u45 45) u109 109),Z1099,Z1099⟩,⟨Z2042,Z5871,Z2042,Z2042⟩,⟨(R (R Z2910 u104 104) u128 128),Z7069,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4292 u90 90),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1231,Z5233,Z1231,Z1231⟩,⟨(R u106 Z2272 106),(R Z6260 u95 95),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3092,Z7357,Z3092,Z3092⟩⟩,⟨⟨Z706,Z4686,Z706,Z706⟩,⟨Z1519,(R Z5406 u90 90),Z1519,Z1519⟩,⟨Z2598,(R (R Z6566 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3428,Z7662,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3778,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u91 Z958 91),(R Z4886 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1871,(R (R Z5791 u45 45) u109 109),Z1871,Z1871⟩,⟨(R u53 Z2755 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4028 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1119,(R Z5074 u90 90),Z1119,Z1119⟩,⟨(R u106 Z2166 106),(R (R Z6028 u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2937 121),Z7124,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4414,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1313,(R (R Z5287 u45 45) u109 109),Z1313,Z1313⟩,⟨Z2368,(R (R Z6345 u64 64) u128 128),Z2368,Z2368⟩,⟨(R Z3179 u64 64),Z7430,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z722,(R Z4737 u78 78),Z722,Z722⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5540,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2648,(R (R (R Z6669 u64 64) u104 104) u128 128),Z2648,Z2648⟩,⟨Z3495,(R (R Z7726 u64 64) u128 128),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3585,Z7801,(R u1 Z15 1)⟩,⟨(R Z783 u32 32),(R (R Z4785 u78 78) u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1744,(R (R Z5655 u45 45) u109 109),Z1744,Z1744⟩,⟨Z2690,Z6736,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z202 65),Z3837,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1012 68),(R (R Z4929 u45 45) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1969,(R (R Z5827 u45 45) u109 109),Z1969,Z1969⟩,⟨(R u53 Z2807 53),(R Z6976 u104 104),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z401 1),Z4142,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1174,(R (R Z5140 u45 45) u109 109),Z1174,Z1174⟩,⟨(R u47 Z2194 47),Z6130,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7189,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4591 u45 45) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R Z5339 u90 90),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u47 Z2455 47),Z6430,(R u47 Z2455 47),(R u47 Z2455 47)⟩,⟨Z3341,(R Z7516 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨Z859,(R (R (R Z4841 u45 45) u78 78) u109 109),Z859,Z859⟩,⟨Z1799,Z5693,Z1799,Z1799⟩,⟨Z2710,Z6781,Z2710,Z2710⟩⟩,⟨⟨Z258,Z3879,Z258,Z258⟩,⟨(R u117 Z1067 117),Z5003,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2022,Z5849,Z2022,Z2022⟩,⟨(R u117 Z2846 117),Z7038,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z462 u42 42),Z4230,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1210 96),Z5188,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2238 u111 111),Z6214,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3039 121),(R Z7298 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z665,(R (R Z4647 u45 45) u109 109),Z665,Z665⟩,⟨(R Z1497 u95 95),(R (R (R Z5392 u45 45) u90 90) u109 109),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6514,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3388,Z7586,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3729,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z916 u90 90),(R Z4873 u78 78),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u4 Z1833 4),(R (R Z5729 u45 45) u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z6852 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z317,(R (R Z3986 u78 78) u90 90),Z317,Z317⟩,⟨Z1103,(R (R Z5034 u45 45) u109 109),Z1103,Z1103⟩,⟨Z2052,Z5966,Z2052,Z2052⟩,⟨(R u57 Z2920 57),(R Z7073 u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4303 u90 90),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5257,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2279 106),Z6278,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R Z3100 u128 128),(R (R (R Z7369 u64 64) u95 95) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z710,Z4698,Z710,Z710⟩,⟨Z1535,(R Z5413 u90 90),Z1535,Z1535⟩,⟨Z2607,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2607,Z2607⟩,⟨Z3445,(R (R Z7672 u64 64) u128 128),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3786,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z973 4),(R Z4890 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1907 117),(R (R Z5795 u45 45) u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2760 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4039 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1123,(R Z5081 u90 90),Z1123,Z1123⟩,⟨(R u106 Z2175 106),Z6042,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2941 121),Z7133,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4486,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1377 91),(R (R Z5291 u45 45) u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2388,Z6354,Z2388,Z2388⟩,⟨Z3183,(R (R Z7452 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z732,(R Z4744 u78 78),Z732,Z732⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5555,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2660,Z6682,Z2660,Z2660⟩,⟨Z3505,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R (R Z7817 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z793,(R (R Z4795 u78 78) u90 90),Z793,Z793⟩,⟨(R u106 Z1755 106),(R (R Z5672 u45 45) u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2696,Z6744,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z212 65),Z3859,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1023,Z4935,Z1023,Z1023⟩,⟨(R Z1973 u104 104),(R (R Z5831 u45 45) u109 109),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2817 53),Z6990,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4162,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1179 u95 95),Z5163,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2198,Z6150,Z2198,Z2198⟩,⟨(R u57 Z3001 57),Z7198,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z653,Z4596,Z653,Z653⟩,⟨(R u96 Z1438 96),(R Z5362 u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u47 Z2461 47),Z6450,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨Z3355,(R Z7525 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3645,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z879,(R Z4845 u78 78),Z879,Z879⟩,⟨Z1808,Z5698,Z1808,Z1808⟩,⟨Z2716,Z6789,Z2716,Z2716⟩⟩,⟨⟨(R Z276 u78 78),Z3883,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1077,Z5009,Z1077,Z1077⟩,⟨(R (R Z2027 u104 104) u111 111),Z5856,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2878,(R (R Z7052 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4258 u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1217 96),(R Z5194 u90 90),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2242,(R (R Z6232 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3066,(R (R Z7306 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨Z669,Z4652,Z669,Z669⟩,⟨Z1505,(R (R (R Z5396 u45 45) u90 90) u109 109),Z1505,Z1505⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6532 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3415,(R (R Z7629 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3749,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R Z941 u27 27),(R (R (R Z4878 u45 45) u78 78) u109 109),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1838 4),Z5734,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z327,(R Z4008 u78 78),Z327,Z327⟩,⟨Z1108,Z5040,Z1108,Z1108⟩,⟨Z2083,Z5990,Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R Z7086 u95 95),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4376,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1290,Z5267,Z1290,Z1290⟩,⟨(R u106 Z2284 106),Z6298,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3104 u128 128),(R Z7386 u104 104),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u47 Z714 47),Z4718,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1568,Z5521,Z1568,Z1568⟩,⟨Z2611,Z6634,Z2611,Z2611⟩,⟨Z3470,(R (R Z7684 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3801,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z982 4),(R Z4898 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1929,Z5801,Z1929,Z1929⟩,⟨(R u117 Z2780 117),Z6928,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4074,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1127,(R Z5087 u90 90),Z1127,Z1127⟩,⟨(R u106 Z2180 106),Z6074,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2945 121),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4520,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5296,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u47 Z2407 47),Z6370,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R Z3206 u128 128),(R Z7475 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z752 u95 95),(R (R Z4752 u78 78) u90 90),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u65 Z1689 65),(R (R Z5561 u45 45) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R (R Z6698 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3531,(R Z7754 u104 104),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R (R Z7765 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R (R Z757 u95 95) u111 111),(R Z4765 u78 78),(R (R Z757 u95 95) u111 111),(R (R Z757 u95 95) u111 111)⟩,⟨Z1712,Z5566,Z1712,Z1712⟩,⟨Z2674,Z6716,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z172 68),Z3826,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u4 Z990 4),(R Z4903 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1939,(R (R Z5819 u45 45) u109 109),Z1939,Z1939⟩,⟨(R u117 Z2785 117),Z6942,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4091 u45 45) u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1135,Z5113,Z1135,Z1135⟩,⟨(R u106 Z2185 106),(R (R Z6100 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z2951 57),(R (R Z7166 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z602,Z4528,Z602,Z602⟩,⟨Z1394,(R Z5329 u90 90),Z1394,Z1394⟩,⟨(R u47 Z2418 47),Z6394,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R Z3233 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3611,(R (R (R Z7836 u64 64) u104 104) u128 128),(R u65 Z28 65)⟩,⟨Z811,(R (R (R Z4818 u45 45) u78 78) u109 109),Z811,Z811⟩,⟨Z1782,(R (R Z5684 u45 45) u109 109),Z1782,Z1782⟩,⟨Z2701,(R (R Z6763 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z225,Z3868,Z225,Z225⟩,⟨(R u117 Z1053 117),Z4968,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1978,(R (R Z5836 u45 45) u109 109),Z1978,Z1978⟩,⟨(R u117 Z2833 117),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4182,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1189,(R (R Z5168 u45 45) u109 109),Z1189,Z1189⟩,⟨Z2223,Z6170,Z2223,Z2223⟩,⟨(R u121 Z3026 121),(R (R Z7256 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z658,(R (R Z4622 u45 45) u109 109),Z658,Z658⟩,⟨Z1469,(R (R (R Z5382 u45 45) u90 90) u109 109),Z1469,Z1469⟩,⟨Z2472,(R (R Z6489 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3375,(R (R (R Z7556 u64 64) u104 104) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z88,Z88⟩,⟨Z890,(R Z4853 u78 78),Z890,Z890⟩,⟨Z1817,Z5719,Z1817,Z1817⟩,⟨(R u53 Z2729 53),(R Z6823 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z302,Z3954,Z302,Z302⟩,⟨Z1093,Z5025,Z1093,Z1093⟩,⟨Z2038,Z5865,Z2038,Z2038⟩,⟨(R Z2907 u128 128),Z7064,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4288 u90 90),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1224,(R (R Z5227 u45 45) u109 109),Z1224,Z1224⟩,⟨(R u106 Z2269 106),Z6250,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3076,(R Z7347 u104 104),Z3076,Z3076⟩⟩,⟨⟨Z676,Z4681,Z676,Z676⟩,⟨Z1510,(R Z5403 u90 90),Z1510,Z1510⟩,⟨Z2581,Z6554,Z2581,Z2581⟩,⟨Z3424,(R (R Z7651 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3763,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u91 Z952 91),(R Z4883 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1860 68),Z5751,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2751 117),Z6886,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z333,(R (R (R Z4020 u45 45) u78 78) u109 109),Z333,Z333⟩,⟨Z1116,Z5053,Z1116,Z1116⟩,⟨(R u121 Z2125 121),Z6022,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2934 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4400,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1307,Z5284,Z1307,Z1307⟩,⟨Z2362,Z6330,Z2362,Z2362⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7399,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z719,(R Z4733 u78 78),Z719,Z719⟩,⟨(R u96 Z1644 96),Z5533,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2639,(R Z6654 u104 104),Z2639,Z2639⟩,⟨Z3489,(R (R (R Z7704 u64 64) u95 95) u128 128),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u1 Z12 1)⟩,⟨Z780,(R (R (R Z4776 u45 45) u78 78) u109 109),Z780,Z780⟩,⟨(R Z1736 u42 42),Z5582,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2681,Z6732,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z176 1),Z3830,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1006 68),Z4916,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1959,(R (R Z5823 u45 45) u109 109),Z1959,Z1959⟩,⟨(R u117 Z2789 117),Z6964,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4122,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1161,Z5131,Z1161,Z1161⟩,⟨Z2189,Z6114,Z2189,Z2189⟩,⟨(R u121 Z2974 121),Z7178,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z639,Z4551,Z639,Z639⟩,⟨(R Z1418 u27 27),(R Z5334 u90 90),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 (R Z2423 u45 45) 47),Z6410,(R u47 (R Z2423 u45 45) 47),(R u47 (R Z2423 u45 45) 47)⟩,⟨(R (R (R Z3261 u95 95) u111 111) u128 128),Z7510,(R (R (R Z3261 u95 95) u111 111) u128 128),(R (R (R Z3261 u95 95) u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R (R Z7848 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z4824 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,Z5689,Z1790,Z1790⟩,⟨Z2706,Z6775,Z2706,Z2706⟩⟩,⟨⟨Z250,Z3876,Z250,Z250⟩,⟨(R u117 Z1062 117),Z4991,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u47 Z1986 47),Z5842,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u117 Z2843 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z446,Z4218,Z446,Z446⟩,⟨(R Z1206 u32 32),Z5176,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2235,Z6194,Z2235,Z2235⟩,⟨(R u121 Z3036 121),(R (R Z7292 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z662,(R (R Z4638 u45 45) u109 109),Z662,Z662⟩,⟨Z1481,(R Z5388 u90 90),Z1481,Z1481⟩,⟨(R (R Z2503 u111 111) u128 128),Z6494,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3384,Z7567,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3725,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z913,(R Z4857 u78 78),Z913,Z913⟩,⟨(R u4 Z1827 4),(R (R Z5726 u45 45) u109 109),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),(R Z6842 u104 104),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z311,(R Z3978 u78 78),Z311,Z311⟩,⟨Z1100,(R (R Z5031 u45 45) u109 109),Z1100,Z1100⟩,⟨Z2044,Z5872,Z2044,Z2044⟩,⟨(R (R Z2911 u104 104) u128 128),Z7070,(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4296 u90 90),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1235,Z5247,Z1235,Z1235⟩,⟨Z2273,Z6266,Z2273,Z2273⟩,⟨Z3094,Z7358,Z3094,Z3094⟩⟩,⟨⟨Z707,Z4688,Z707,Z707⟩,⟨Z1520,(R Z5408 u90 90),Z1520,Z1520⟩,⟨Z2601,(R (R Z6568 u64 64) u128 128),Z2601,Z2601⟩,⟨Z3430,Z7665,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3780,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u91 Z961 91),(R Z4887 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u53 Z1874 53),(R (R Z5792 u45 45) u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),Z6901,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4032 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1120,(R Z5076 u90 90),Z1120,Z1120⟩,⟨(R u106 Z2169 106),Z6030,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2938 121),(R (R Z7127 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4418,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1369 91),(R (R Z5288 u45 45) u109 109),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2370 u42 42) u45 45),(R (R Z6346 u64 64) u128 128),(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨(R Z3180 u64 64),(R (R Z7433 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u47 Z723 47),(R Z4739 u78 78),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z5551 u45 45) u109 109),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2649,(R (R (R Z6670 u64 64) u104 104) u128 128),Z2649,Z2649⟩,⟨Z3498,(R (R Z7729 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3586,(R Z7806 u104 104),(R u1 Z16 1)⟩,⟨(R Z784 u32 32),(R (R (R (R Z4791 u45 45) u78 78) u90 90) u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u106 Z1746 106),Z5657,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2693,Z6738,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z206 65),Z3839,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1013 68),Z4932,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1970,(R (R Z5828 u45 45) u109 109),Z1970,Z1970⟩,⟨(R u53 Z2808 53),Z6980,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z402 1),Z4146,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1176 u95 95),Z5141,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u47 Z2195 47),Z6140,(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7191,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4592 u45 45) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5352 u90 90),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u47 Z2456 47),Z6434,(R u47 Z2456 47),(R u47 Z2456 47)⟩,⟨Z3351,Z7520,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3641,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z864,(R Z4842 u78 78),Z864,Z864⟩,⟨Z1802,Z5694,Z1802,Z1802⟩,⟨Z2713,Z6783,Z2713,Z2713⟩⟩,⟨⟨Z264,Z3880,Z264,Z264⟩,⟨(R u117 Z1069 117),(R (R Z5004 u45 45) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5852,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u117 Z2847 117),Z7042,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z464 u42 42),Z4234,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1212,Z5189,Z1212,Z1212⟩,⟨Z2239,Z6218,Z2239,Z2239⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7299,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z666,(R (R Z4648 u45 45) u109 109),Z666,Z666⟩,⟨Z1498,(R (R (R Z5393 u45 45) u90 90) u109 109),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6518,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3390,(R (R Z7587 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3732,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z917,(R Z4875 u78 78),Z917,Z917⟩,⟨(R u4 Z1834 4),(R (R Z5730 u45 45) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z321,(R (R Z3987 u78 78) u90 90),Z321,Z321⟩,⟨Z1104,(R (R Z5035 u45 45) u109 109),Z1104,Z1104⟩,⟨Z2053,Z5970,Z2053,Z2053⟩,⟨(R u57 Z2922 57),(R Z7076 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z541,(R Z4306 u90 90),Z541,Z541⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5260 u45 45) u109 109),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2280 106),Z6286,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3101 u128 128),(R (R Z7376 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z711,Z4699,Z711,Z711⟩,⟨(R u96 Z1541 96),(R Z5414 u90 90),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2608,(R (R Z6626 u64 64) u128 128),Z2608,Z2608⟩,⟨Z3446,(R Z7676 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3787,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z976 4),(R Z4891 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1909 117),Z5797,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2761 53),Z6917,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4042 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1124,(R Z5082 u90 90),Z1124,Z1124⟩,⟨(R u106 Z2176 106),Z6046,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z2942 121),Z7135,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4489,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1381 91),Z5292,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2391 106),Z6358,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3203,(R Z7457 u95 95),Z3203,Z3203⟩⟩,⟨⟨Z733,(R Z4747 u78 78),Z733,Z733⟩,⟨(R (R u96 Z1658 96) u128 128),Z5556,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2661,(R (R Z6686 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3527,(R Z7742 u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R Z7821 u104 104),(R u65 Z23 65)⟩,⟨(R u96 Z794 96),(R (R Z4796 u78 78) u90 90),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1761,(R (R Z5680 u45 45) u109 109),Z1761,Z1761⟩,⟨Z2697,(R (R Z6747 u64 64) u128 128),Z2697,Z2697⟩⟩,⟨⟨(R u65 Z213 65),Z3860,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u53 Z1027 53),(R Z4938 u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1974 u104 104),(R (R Z5832 u45 45) u109 109),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u53 Z2818 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4166,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1180 u95 95),Z5164,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u47 Z2200 47),Z6154,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨(R u57 Z3002 57),(R (R Z7201 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z654,Z4600,Z654,Z654⟩,⟨(R u96 Z1439 96),(R (R (R Z5365 u45 45) u90 90) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u47 Z2463 47),Z6466,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3357,(R (R Z7530 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3647,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z882,(R Z4846 u78 78),Z882,Z882⟩,⟨Z1813,Z5699,Z1813,Z1813⟩,⟨Z2717,(R (R Z6792 u64 64) u128 128),Z2717,Z2717⟩⟩,⟨⟨(R Z279 u78 78),Z3884,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1087,Z5010,Z1087,Z1087⟩,⟨(R (R Z2028 u104 104) u111 111),Z5859,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R Z2880 u64 64),Z7053,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z493,(R Z4266 u90 90),Z493,Z493⟩,⟨(R u96 Z1219 96),(R (R (R Z5200 u45 45) u90 90) u109 109),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2248,Z6234,Z2248,Z2248⟩,⟨Z3072,(R (R Z7319 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z670,Z4660,Z670,Z670⟩,⟨Z1506,(R Z5397 u90 90),Z1506,Z1506⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6542,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3417,(R (R Z7632 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3753,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z944,(R (R (R Z4879 u45 45) u78 78) u109 109),Z944,Z944⟩,⟨(R u68 Z1848 68),Z5736,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R (R (R Z6873 u64 64) u104 104) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z328,(R Z4016 u78 78),Z328,Z328⟩,⟨Z1110,Z5041,Z1110,Z1110⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6002,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2930 121),(R Z7089 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4386,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1299,(R (R Z5277 u45 45) u109 109),Z1299,Z1299⟩,⟨Z2285,Z6302,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7387 u64 64) u104 104) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u47 Z715 47),Z4719,(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1569,(R (R Z5524 u45 45) u109 109),Z1569,Z1569⟩,⟨Z2613,Z6638,Z2613,Z2613⟩,⟨Z3471,(R (R Z7687 u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3805,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z984 4),(R Z4899 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1931,Z5813,Z1931,Z1931⟩,⟨(R u117 Z2781 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4080,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1128,(R (R Z5107 u45 45) u109 109),Z1128,Z1128⟩,⟨(R u106 Z2181 106),(R Z6078 u104 104),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2946,(R (R Z7151 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4521 u45 45) u109 109),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u91 Z1390 91) u95 95),Z5297,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u47 Z2408 47),Z6374,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R Z3207 u128 128),(R Z7477 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z753 u111 111),(R Z4754 u78 78),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u65 Z1692 65),(R (R Z5562 u45 45) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2667,(R (R Z6700 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3534,(R Z7755 u104 104),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R (R Z7768 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z758,(R Z4766 u78 78),Z758,Z758⟩,⟨Z1724,Z5568,Z1724,Z1724⟩,⟨Z2675,(R Z6722 u95 95),Z2675,Z2675⟩⟩,⟨⟨(R u68 Z173 68),Z3827,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z999 68),(R Z4905 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1942,(R (R Z5820 u45 45) u109 109),Z1942,Z1942⟩,⟨(R u117 Z2786 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4092 u45 45) u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1137,Z5114,Z1137,Z1137⟩,⟨(R u106 Z2186 106),Z6102,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z2953 57),(R (R Z7169 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z621 u45 45),Z4529,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1409,(R Z5331 u90 90),Z1409,Z1409⟩,⟨(R u47 Z2419 47),(R (R Z6398 u64 64) u128 128),(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7500 u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R (R (R Z7839 u64 64) u104 104) u128 128),(R u65 Z29 65)⟩,⟨(R u1 Z814 1),(R Z4819 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R (R Z5685 u45 45) u109 109),Z1787,Z1787⟩,⟨Z2703,Z6764,Z2703,Z2703⟩⟩,⟨⟨Z228,Z3873,Z228,Z228⟩,⟨(R u117 Z1056 117),(R (R Z4971 u45 45) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u47 Z1979 47),(R (R Z5837 u45 45) u109 109),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u117 Z2834 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4190 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1192,(R (R Z5169 u45 45) u109 109),Z1192,Z1192⟩,⟨Z2224,Z6174,Z2224,Z2224⟩,⟨(R u121 Z3027 121),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z659,(R (R Z4626 u45 45) u109 109),Z659,Z659⟩,⟨Z1470,(R Z5383 u90 90),Z1470,Z1470⟩,⟨Z2493,(R (R Z6490 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3376,(R (R Z7560 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3691,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z897,(R Z4854 u78 78),Z897,Z897⟩,⟨Z1818,Z5720,Z1818,Z1818⟩,⟨(R u53 Z2732 53),Z6827,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z303,Z3958,Z303,Z303⟩,⟨Z1097,Z5026,Z1097,Z1097⟩,⟨Z2040,Z5866,Z2040,Z2040⟩,⟨(R Z2908 u104 104),Z7066,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4290 u90 90),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u96 Z1226 96),Z5228,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2270 106),Z6254,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3086,(R (R Z7352 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z677,Z4682,Z677,Z677⟩,⟨Z1517,(R Z5404 u90 90),Z1517,Z1517⟩,⟨Z2582,Z6562,Z2582,Z2582⟩,⟨Z3425,(R (R (R Z7659 u64 64) u95 95) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3775,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u91 Z954 91),(R Z4884 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u68 Z1864 68),(R (R Z5789 u45 45) u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),Z6897,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z334,(R Z4023 u78 78),Z334,Z334⟩,⟨Z1117,(R (R Z5065 u45 45) u109 109),Z1117,Z1117⟩,⟨(R u106 Z2163 106),(R (R Z6025 u64 64) u128 128),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2935 121),(R Z7119 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4406,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1310,(R (R Z5285 u45 45) u109 109),Z1310,Z1310⟩,⟨Z2363,Z6334,Z2363,Z2363⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7410 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u47 Z720 47),(R Z4734 u78 78),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u96 Z1646 96),(R (R Z5534 u45 45) u109 109),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2645,(R Z6658 u104 104),Z2645,Z2645⟩,⟨Z3491,(R Z7721 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3582,(R (R (R Z7793 u64 64) u95 95) u128 128),(R u1 Z13 1)⟩,⟨(R Z781 u32 32),(R Z4777 u78 78),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1738 u42 42),Z5583,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2683,Z6733,Z2683,Z2683⟩⟩,⟨⟨(R u1 Z180 1),Z3832,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1008 68),Z4919,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1967,(R (R Z5824 u45 45) u109 109),Z1967,Z1967⟩,⟨Z2805,Z6969,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z392 1),(R Z4126 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1162,Z5136,Z1162,Z1162⟩,⟨(R u47 Z2190 47),Z6118,(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7179 u95 95),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4589 u45 45) u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5336 u90 90),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u47 (R Z2425 u45 45) 47),Z6422,(R u47 (R Z2425 u45 45) 47),(R u47 (R Z2425 u45 45) 47)⟩,⟨(R (R Z3263 u95 95) u111 111),(R (R Z7511 u64 64) u128 128),(R (R Z3263 u95 95) u111 111),(R (R Z3263 u95 95) u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R (R Z7851 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R Z4825 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1796,Z5691,Z1796,Z1796⟩,⟨Z2707,Z6777,Z2707,Z2707⟩⟩,⟨⟨Z251,Z3877,Z251,Z251⟩,⟨(R u117 Z1064 117),(R (R Z4994 u45 45) u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u47 Z1995 47),Z5843,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u117 Z2844 117),(R (R Z7033 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z452,(R (R Z4221 u45 45) u109 109),Z452,Z452⟩,⟨(R Z1207 u32 32),Z5177,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2236 u111 111),Z6206,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3037 121),Z7295,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z663,(R (R Z4642 u45 45) u109 109),Z663,Z663⟩,⟨(R Z1495 u95 95),(R (R (R Z5390 u45 45) u90 90) u109 109),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6506,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩,⟨Z3385,Z7576,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z914 u90 90),(R Z4858 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u4 Z1828 4),(R (R Z5727 u45 45) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z6844,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z315,(R Z3982 u78 78),Z315,Z315⟩,⟨Z1101,(R (R Z5032 u45 45) u109 109),Z1101,Z1101⟩,⟨Z2046,Z5958,Z2046,Z2046⟩,⟨(R u57 Z2914 57),Z7071,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z532,(R Z4298 u90 90),Z532,Z532⟩,⟨(R u57 Z1242 57),(R (R Z5250 u45 45) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2274,(R Z6270 u104 104),Z2274,Z2274⟩,⟨Z3098,(R (R Z7361 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z708,Z4694,Z708,Z708⟩,⟨(R u96 Z1528 96),(R Z5409 u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2602,(R Z6582 u95 95),Z2602,Z2602⟩,⟨Z3441,(R (R Z7666 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3783,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z966,(R Z4888 u78 78),Z966,Z966⟩,⟨(R u117 Z1900 117),(R (R Z5793 u45 45) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2757 53),Z6902,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4034 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1121,(R Z5079 u90 90),Z1121,Z1121⟩,⟨(R u106 Z2173 106),Z6034,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2939 121),(R Z7128 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4478,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1370 91),(R (R Z5289 u45 45) u109 109),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2385 106),(R (R Z6348 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R Z3181 u64 64),(R (R Z7443 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u47 Z724 47),(R Z4740 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5552,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2658,(R (R (R Z6672 u64 64) u104 104) u128 128),Z2658,Z2658⟩,⟨Z3501,(R (R Z7732 u64 64) u128 128),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3587,(R (R (R Z7807 u64 64) u104 104) u128 128),(R u65 Z20 65)⟩,⟨(R u96 Z790 96),(R (R Z4792 u78 78) u90 90),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u106 Z1749 106),Z5660,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2694,(R Z6739 u95 95),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z207 65),Z3854,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1015 68),Z4933,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1971 u104 104),(R (R Z5829 u45 45) u109 109),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2809 53),(R (R Z6981 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4154,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1177 u95 95),(R (R Z5157 u45 45) u109 109),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u47 Z2196 47),Z6142,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z2999,Z7192,Z2999,Z2999⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4593,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R (R Z5355 u45 45) u90 90) u109 109),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u47 Z2458 47),Z6442,(R u47 Z2458 47),(R u47 Z2458 47)⟩,⟨Z3352,(R (R Z7521 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3642,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z875,(R Z4843 u78 78),Z875,Z875⟩,⟨Z1803,Z5695,Z1803,Z1803⟩,⟨Z2714,(R Z6784 u95 95),Z2714,Z2714⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨Z1070,Z5005,Z1070,Z1070⟩,⟨(R (R Z2025 u104 104) u111 111),Z5854,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u117 Z2848 117),(R Z7044 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z466 u42 42),Z4242,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u96 Z1213 96),Z5191,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2240 u111 111),Z6226,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7301 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z667,Z4649,Z667,Z667⟩,⟨(R Z1499 u95 95),(R (R (R Z5394 u45 45) u90 90) u109 109),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6526,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3412,(R (R Z7596 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3742,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z924,(R (R (R Z4876 u45 45) u78 78) u109 109),Z924,Z924⟩,⟨(R u4 Z1836 4),(R (R Z5731 u45 45) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),(R Z6857 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z322,(R (R Z3988 u78 78) u90 90),Z322,Z322⟩,⟨Z1105,Z5037,Z1105,Z1105⟩,⟨Z2055,Z5974,Z2055,Z2055⟩,⟨(R u57 Z2927 57),Z7078,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z546,(R Z4310 u90 90),Z546,Z546⟩,⟨(R u121 Z1279 121),Z5261,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2281 106),(R (R Z6290 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3102,(R (R Z7382 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u47 Z712 47),Z4702,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5416 u90 90),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨Z2609,(R (R Z6628 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3456,(R (R (R Z7677 u64 64) u104 104) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3789,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z978 4),(R Z4894 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1913 117),Z5798,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2762 53),Z6922,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4043 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1125,(R Z5084 u90 90),Z1125,Z1125⟩,⟨(R u106 Z2177 106),Z6054,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2943 121),(R (R Z7136 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4490,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1387 91),Z5293,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2398 u78 78) u109 109),Z6362,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3204,(R (R (R Z7460 u64 64) u95 95) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z736,(R Z4749 u78 78),Z736,Z736⟩,⟨Z1659,(R (R Z5559 u45 45) u109 109),Z1659,Z1659⟩,⟨Z2663,(R (R Z6688 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3528,(R (R Z7747 u64 64) u128 128),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R (R (R Z7822 u64 64) u104 104) u128 128),(R u65 Z24 65)⟩,⟨(R u96 Z803 96),(R (R Z4797 u78 78) u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1765,(R (R Z5681 u45 45) u109 109),Z1765,Z1765⟩,⟨Z2698,Z6748,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z214 65),Z3861,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1032 53),(R Z4941 u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1975,(R (R Z5833 u45 45) u109 109),Z1975,Z1975⟩,⟨(R u53 Z2820 53),Z6999,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4170,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1181 u95 95),(R (R Z5165 u45 45) u109 109),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u47 Z2207 47),Z6162,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3010 57),(R (R Z7214 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z655,Z4604,Z655,Z655⟩,⟨Z1447,(R Z5366 u90 90),Z1447,Z1447⟩,⟨Z2465,(R Z6470 u104 104),Z2465,Z2465⟩,⟨Z3359,(R (R (R Z7538 u64 64) u95 95) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3651,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z885,(R Z4848 u78 78),Z885,Z885⟩,⟨Z1814,Z5704,Z1814,Z1814⟩,⟨Z2718,Z6796,Z2718,Z2718⟩⟩,⟨⟨(R Z280 u78 78),Z3886,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1088,Z5011,Z1088,Z1088⟩,⟨(R Z2029 u111 111),Z5860,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2881 u64 64),Z7056,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4272 u90 90),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1221,(R Z5201 u90 90),Z1221,Z1221⟩,⟨(R Z2264 u42 42),Z6238,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3073 u64 64),(R (R Z7331 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z671,Z4674,Z671,Z671⟩,⟨Z1507,(R Z5399 u90 90),Z1507,Z1507⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6545 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3418,Z7641,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3754,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u91 Z945 91),(R (R (R Z4880 u45 45) u78 78) u109 109),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u68 Z1853 68),Z5737,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2748 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z329,(R (R (R Z4017 u45 45) u78 78) u109 109),Z329,Z329⟩,⟨Z1113,Z5042,Z1113,Z1113⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6006 u104 104),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2931 121),Z7093,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4390 u45 45) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1300,Z5278,Z1300,Z1300⟩,⟨Z2287,Z6310,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7391 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z716,Z4720,Z716,Z716⟩,⟨Z1573,Z5525,Z1573,Z1573⟩,⟨Z2623,Z6646,Z2623,Z2623⟩,⟨Z3472,(R Z7688 u95 95),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3806,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u4 Z986 4),(R Z4900 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1933,Z5815,Z1933,Z1933⟩,⟨(R u117 Z2782 117),Z6934,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4088,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1129,Z5108,Z1129,Z1129⟩,⟨(R u106 Z2182 106),Z6082,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2947 57),(R Z7159 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4522 u45 45) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1391 91),Z5303,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2409 47),(R Z6378 u104 104),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R Z3208 u128 128),(R (R (R Z7478 u64 64) u104 104) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z754 u95 95) u111 111),(R (R (R Z4760 u45 45) u78 78) u109 109),(R (R Z754 u95 95) u111 111),(R (R Z754 u95 95) u111 111)⟩,⟨(R u65 Z1698 65),(R (R Z5563 u45 45) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2668,(R (R Z6710 u64 64) u128 128),Z2668,Z2668⟩,⟨Z3540,(R (R (R Z7758 u64 64) u104 104) u128 128),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35151 ok35151)
