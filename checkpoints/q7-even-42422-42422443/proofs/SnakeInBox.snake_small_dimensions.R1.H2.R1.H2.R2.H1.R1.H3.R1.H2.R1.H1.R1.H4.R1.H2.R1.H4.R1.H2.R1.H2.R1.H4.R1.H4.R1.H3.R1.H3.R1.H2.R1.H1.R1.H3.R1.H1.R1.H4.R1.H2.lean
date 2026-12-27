import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s27541 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 95666571755566) (lf 90117) (lf 90117)) (node (lf 87650737709102135901454371) (lf 15301640268) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15503777987) (lf 140754334384208) (lf 15503777987) (lf 15503777987)) (node (lf 2056371) (lf 1153040265150922822) (lf 2056371) (lf 2056371))) (node (node (lf 1646727) (lf 17046683655) (lf 1646727) (lf 1646727)) (node (lf 12550791339) (lf 1022431474018287628) (lf 12550791339) (lf 12550791339)) (node (lf 12396644407632368042000) (lf 7231952417295469838350) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 9445881521099733975230)) (node (node (lf 11879456911) (lf 17046945918) (lf 11879456911) (lf 11879456911)) (node (lf 11879686289) (lf 1022418280818081818) (lf 11879686289) (lf 11879686289)) (node (lf 53332690018337) (lf 1153035863883120662) (lf 53332690018337) (lf 53332690018337)) (lf 3326247)) (node (node (lf 10671579275) (lf 12080218164) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124558541550665770) (lf 1022420481317765168) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1958059) (lf 6936768496512700645414) (lf 1958059) (lf 1958059)) (lf 3391845))) (node (node (node (lf 1204357) (lf 98964972994612) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 17046683738) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 6051198665889813790732) (lf 14564270279) (lf 14564270279)) (lf 8523817079)) (node (node (lf 2885804043) (lf 126452897726554) (lf 2885804043) (lf 2885804043)) (node (lf 97318390292621) (lf 1022420479036063758) (lf 97318390292621) (lf 97318390292621)) (node (lf 134154915709076) (lf 1153003977911222292) (lf 134154915709076) (lf 134154915709076)) (lf 3211529)) (node (node (lf 10403111059) (lf 11543167020) (lf 10403111059) (lf 10403111059)) (node (lf 33538661720085) (lf 1022418281220735008) (lf 33538661720085) (lf 33538661720085)) (node (lf 107598678076773038304280644) (lf 1153043560733065242) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3309881)) (node (node (lf 12684894357) (lf 622646) (lf 12684894357) (lf 12684894357)) (node (lf 68723570860077) (lf 1022435875017654328) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676909) (lf 828759095439196208) (lf 15906676909) (lf 15906676909)) (lf 3391859))) (node (node (node (lf 303109) (lf 9060712502) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 1144039658134208588) (lf 127005338427555) (lf 127005338427555)) (node (lf 59928820162573) (lf 1153012773467504652) (lf 59928820162573) (lf 59928820162573)) (lf 13872496543863466033208)) (node (node (lf 11611021453) (lf 1144039658604183652) (lf 11611021453) (lf 11611021453)) (node (lf 26941189316623) (lf 1130506870495608852) (lf 26941189316623) (lf 26941189316623)) (node (lf 66526963769417) (lf 1153022669609173012) (lf 66526963769417) (lf 66526963769417)) (lf 3326223)) (node (node (lf 10671546515) (lf 927836089560449068) (lf 10671546515) (lf 10671546515)) (node (lf 9002839869819446395028) (lf 124805308022816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108016365720846534) (lf 8191183119025716002848) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3211591)) (node (node (lf 122606352326807) (lf 1144027563506122806) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200551768223) (lf 138001326604348) (lf 140200551768223) (lf 140200551768223)) (node (lf 17114718383) (lf 1153029269094957112) (lf 17114718383) (lf 17114718383)) (lf 3506557))) (node (node (node (lf 139271) (lf 786439) (lf 139271) (lf 139271)) (node (lf 7046897705) (lf 124805710831654) (lf 7046897705) (lf 7046897705)) (node (lf 122609573945543) (lf 6936651389728249266190) (lf 122609573945543) (lf 122609573945543)) (lf 1711436586065756268)) (node (node (lf 7600770206283894702214) (lf 11678236718) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8781505959783715651750) (lf 1022420479572934678) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12765696389844703002698) (lf 1153009475603660822) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3277083)) (node (node (lf 14563877015) (lf 11677679662) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136281) (lf 140754334023716) (lf 66524279136281) (lf 66524279136281)) (node (lf 893003) (lf 999887085186564128) (lf 893003) (lf 893003)) (lf 3211609)) (node (node (lf 8191210140627843104918) (lf 125356808634426) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940561512800755716) (lf 140752723673156) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 958563) (lf 1153040264479834172) (lf 958563) (lf 958563)) (lf 113260301951054)))) (node (node (node (node (lf 90119) (lf 1144009971924451374) (lf 90119) (lf 90119)) (node (lf 11476983971) (lf 17046683724) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 140752723837016) (lf 4899528773) (lf 4899528773)) (node (lf 8121131109) (lf 1153040265822011472) (lf 8121131109) (lf 8121131109))) (node (node (lf 1646725) (lf 8926494796) (lf 1646725) (lf 1646725)) (node (lf 1417261) (lf 1130525561656688652) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 1153022669206519822) (lf 6107586627) (lf 6107586627)) (lf 17249059064)) (node (node (lf 14026940557) (lf 10603987034) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1022424877887946778) (lf 3959857203) (lf 3959857203)) (node (lf 1585320401457315872) (lf 7969714100451206758426) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178801)) (node (node (lf 102815008776339) (lf 125356405981236) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559979) (lf 1130517867491098672) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056363) (lf 7231952430489609371686) (lf 2056363) (lf 2056363)) (lf 3408231))) (node (node (node (lf 1204359) (lf 102263507337270) (lf 1204359) (lf 1204359)) (node (lf 6641602578041397330052) (lf 1015904) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663051) (lf 8191020978444014092300) (lf 1663051) (lf 1663051)) (lf 8523800631)) (node (node (lf 11476770955) (lf 125351037239301) (lf 11476770955) (lf 11476770955)) (node (lf 103915728511117) (lf 1130517865209397262) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564253847) (lf 7231844334202947633172) (lf 14564253847) (lf 14564253847)) (lf 3326217)) (node (node (lf 1243006692703223812) (lf 11543347244) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 93091568025196665124454420) (lf 1022421579755667488) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 130307497435301) (lf 6789149504627947126816) (lf 130307497435301) (lf 130307497435301)) (lf 3473723)) (node (node (lf 1548449) (lf 15301640246) (lf 1548449) (lf 1548449)) (node (lf 12685107381) (lf 140752723574840) (lf 12685107381) (lf 12685107381)) (node (lf 7449927727) (lf 1153029268558086192) (lf 7449927727) (lf 7449927727)) (lf 3408249))) (node (node (node (lf 1351813) (lf 927843786745823290) (lf 1351813) (lf 1351813)) (node (lf 1035923583082487942) (lf 8486529207877977800782) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1695823) (lf 7969822179145682452492) (lf 1695823) (lf 1695823)) (lf 1153058410315284664)) (node (node (lf 9961448974183116652550) (lf 1117019159478976519) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 1130517865612050452) (lf 61026049777679) (lf 61026049777679)) (node (lf 12691900407449987383320) (lf 1153024868632461332) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3277077)) (node (node (lf 2214797335) (lf 1144008871808598060) (lf 2214797335) (lf 2214797335)) (node (lf 34638441930775) (lf 1022408385884373028) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076870067985174806694) (lf 8191201133424225517600) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342663)) (node (node (lf 87421577519247) (lf 139646433230902) (lf 87421577519247) (lf 87421577519247)) (node (lf 139650795946142) (lf 1022431477373730878) (lf 139650795946142) (lf 139650795946142)) (node (lf 16040730801) (lf 8191291218610912624696) (lf 16040730801) (lf 16040730801)) (lf 3408255))) (node (node (node (lf 335877) (lf 15435874309) (lf 335877) (lf 335877)) (node (lf 11879653541) (lf 1022399588180606988) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092566125297862) (lf 6789122473134578204686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 14020088513050675347516)) (node (node (lf 1140973581) (lf 98966650716212) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959233624260750) (lf 1022431474689376278) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1826911) (lf 7010510428015306260502) (lf 1826911) (lf 1826911)) (lf 3277089)) (node (node (lf 12416458905) (lf 136351119769646) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289750265880) (lf 1130506871703568422) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 909355) (lf 1153012775078117412) (lf 909355) (lf 909355)) (lf 3359067)) (node (node (lf 1318945) (lf 139650460008506) (lf 1318945) (lf 1318945)) (node (lf 1026930679425286276) (lf 1022435875957178438) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 974899) (lf 1153030369009254462) (lf 974899) (lf 974899)) (lf 11543814188)))) (node (node (node (node (lf 155659) (lf 98964972601396) (lf 155659) (lf 155659)) (node (lf 29140078338083) (lf 126457662455886) (lf 29140078338083) (lf 29140078338083)) (node (lf 5436416069) (lf 140754334498910) (lf 5436416069) (lf 5436416069)) (node (lf 7852564533) (lf 140752387375198) (lf 7852564533) (lf 7852564533))) (node (node (lf 1384601) (lf 113258623926350) (lf 1384601) (lf 1384601)) (node (lf 33538393350157) (lf 1022398488803180558) (lf 33538393350157) (lf 33538393350157)) (node (lf 1777813) (lf 1153030365788028942) (lf 1777813) (lf 1777813)) (lf 3260675)) (node (node (lf 1204243) (lf 139648580960352) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 1022439171539320858) (lf 12148170899) (lf 12148170899)) (node (lf 843875) (lf 1153012774407028762) (lf 843875) (lf 843875)) (lf 3424565)) (node (node (lf 1319067) (lf 139650057355316) (lf 1319067) (lf 1319067)) (node (lf 9224227824150620029098) (lf 140749300326448) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389501029) (lf 1153022670817132582) (lf 8389501029) (lf 8389501029)) (lf 3260777))) (node (node (node (lf 1335435) (lf 113258623778870) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 15301836900) (lf 1368103) (lf 1368103)) (node (lf 6107521091) (lf 1153006176397639692) (lf 6107521091) (lf 6107521091)) (lf 2040055)) (node (node (lf 13624369291) (lf 8322285573) (lf 13624369291) (lf 13624369291)) (node (lf 6936768500368374268044) (lf 1022401787740766228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16577716375) (lf 6936714443421567451156) (lf 16577716375) (lf 16577716375)) (lf 3260685)) (node (node (lf 12147925139) (lf 125355869110316) (lf 12147925139) (lf 12147925139)) (node (lf 103916265447589) (lf 1022425977802244128) (lf 103916265447589) (lf 103916265447589)) (node (lf 1062975421309026468) (lf 6789194540624220913696) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3350935)) (node (node (lf 1548429) (lf 17046683702) (lf 1548429) (lf 1548429)) (node (lf 1564735) (lf 1130512370738184252) (lf 1564735) (lf 1564735)) (node (lf 1958119) (lf 999895881279586352) (lf 1958119) (lf 1958119)) (lf 3539321))) (node (node (node (lf 188423) (lf 1116994970222804999) (lf 188423) (lf 188423)) (node (lf 3288670247) (lf 9372062995410194464846) (lf 3288670247) (lf 3288670247)) (node (lf 52232238784527) (lf 1153025967607234572) (lf 52232238784527) (lf 52232238784527)) (lf 1153058410180837560)) (node (node (lf 9961593105863866925062) (lf 136348368339064) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 105015240155307) (lf 124804502716436) (lf 105015240155307) (lf 105015240155307)) (node (lf 1777817) (lf 1153035863748902932) (lf 1777817) (lf 1777817)) (lf 3211543)) (node (node (lf 3825410069) (lf 95663551856686) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 1022421580024102948) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66527500755017) (lf 7969876233336327274528) (lf 66527500755017) (lf 66527500755017)) (lf 3408207)) (node (node (lf 122606218076303) (lf 1117019159478976566) (lf 122606218076303) (lf 122606218076303)) (node (lf 13356277955) (lf 1022425980218163268) (lf 13356277955) (lf 13356277955)) (node (lf 17248690353) (lf 999900279326097464) (lf 17248690353) (lf 17248690353)) (lf 3539327))) (node (node (node (lf 335897) (lf 16643981319) (lf 335897) (lf 335897)) (node (lf 3959791659) (lf 1022407284762116108) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092566125265038) (lf 1153009475066789902) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 14093884496544902398014)) (node (node (lf 2214731789) (lf 1294412) (lf 2214731789) (lf 2214731789)) (node (lf 1369121227842846736) (lf 1130525562327777302) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 69825364451407) (lf 7674674279463350894614) (lf 69825364451407) (lf 69825364451407)) (lf 3227941)) (node (node (lf 1269787) (lf 1144009971320225838) (lf 1269787) (lf 1269787)) (node (lf 101716906541208) (lf 1022425978204897318) (lf 101716906541208) (lf 101716906541208)) (node (lf 1958125) (lf 7674674287159932289060) (lf 1958125) (lf 1958125)) (lf 3539291)) (node (node (lf 158336117121040) (lf 102262903619642) (lf 158336117121040) (lf 158336117121040)) (node (lf 98531217785703672605851654) (lf 140752723689542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023669) (lf 140750239891518) (lf 2023669) (lf 2023669)) (lf 94566926204972)))) (node (node (node (node (lf 548883) (lf 1026919680013271092) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 786522) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047094345) (lf 6936615359831718608908) (lf 7047094345) (lf 7047094345)) (lf 2007269)) (node (node (lf 1138699) (lf 1117005965339246599) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 1022407284896333838) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 2007237) (lf 140747018665998) (lf 2007237) (lf 2007237)) (lf 3482023)) (node (node (lf 5570256915) (lf 98967589650476) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 1130493677161185312) (lf 1482805) (lf 1482805)) (node (lf 1859779) (lf 1153024869035114522) (lf 1859779) (lf 1859779)) (lf 3522871)) (node (node (lf 12684845197) (lf 9371972909123995729972) (lf 12684845197) (lf 12684845197)) (node (lf 9224227823600260169882) (lf 1022424879901212728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389500973) (lf 1153030367398641702) (lf 8389500973) (lf 8389500973)) (lf 3457387))) (node (node (node (lf 1597603) (lf 126452763508790) (lf 1597603) (lf 1597603)) (node (lf 88858040197222780681601030) (lf 139653412798566) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113263322349706) (lf 7969714092754625363980) (lf 113263322349706) (lf 113263322349706)) (lf 2039929)) (node (node (lf 9887797105876965343236) (lf 1035953267681312868) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709974640019669132) (lf 1022408384810631188) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 135254830153878) (lf 6936768486617095995412) (lf 135254830153878) (lf 135254830153878)) (lf 3211535)) (node (node (lf 10256632912558071889926) (lf 139649520484396) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 103915996881045) (lf 1022435873407041568) (lf 103915996881045) (lf 103915996881045)) (node (lf 108203214782563847118798918) (lf 1153018272367902752) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227973)) (node (node (lf 105014166282395) (lf 136347495530550) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216672815) (lf 1130522266342981692) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114718439) (lf 1153025970560024632) (lf 17114718439) (lf 17114718439)) (lf 3391869))) (node (node (node (lf 1237127) (lf 13825515598) (lf 1237127) (lf 1237127)) (node (lf 3825541157) (lf 1144050653250650202) (lf 3825541157) (lf 3825541157)) (node (lf 100948774286038799349235726) (lf 1153040261258608652) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1007707)) (node (node (lf 96217938911371) (lf 139647037456508) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015240155279) (lf 1130491477466808342) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711884953) (lf 7674539171474529533974) (lf 16711884953) (lf 16711884953)) (lf 3326231)) (node (node (lf 5973155865) (lf 837765194242801710) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 1022435873675477028) (lf 31339772813353) (lf 31339772813353)) (node (lf 108807751456828358694338600) (lf 891800694129475616) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3211601)) (node (node (lf 122608365592727) (lf 12482871354) (lf 122608365592727) (lf 122608365592727)) (node (lf 1613893) (lf 999906876060319812) (lf 1613893) (lf 1613893)) (node (lf 1153052362329948336) (lf 1153030368875036732) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 1294341))) (node (node (node (lf 1106053) (lf 1015815) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 1022420478901846028) (lf 11745468587) (lf 11745468587)) (node (lf 53331750412365) (lf 7010510423617259749390) (lf 53331750412365) (lf 53331750412365)) (lf 141304358756543)) (node (node (lf 5436088337) (lf 15302115428) (lf 5436088337) (lf 5436088337)) (node (lf 11879702701) (lf 1130491477735243802) (lf 11879702701) (lf 11879702701)) (node (lf 17114587295) (lf 1153024868766679062) (lf 17114587295) (lf 17114587295)) (lf 3211559)) (node (node (lf 1270064574753816586) (lf 98964368441396) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 136351858360472) (lf 124805710676006) (lf 136351858360472) (lf 136351858360472)) (node (lf 1941675) (lf 1153030367264423972) (lf 1941675) (lf 1941675)) (lf 3408225)) (node (node (lf 10805829777) (lf 1144016568390221882) (lf 10805829777) (lf 10805829777)) (node (lf 13893181639) (lf 1022439175163199568) (lf 13893181639) (lf 13893181639)) (node (lf 2056439) (lf 972885278631592004) (lf 2056439) (lf 2056439)) (lf 1116987273641295879))))) (node (node (node (node (node (lf 155653) (lf 837765197128482862) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 15435874380) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 1022439175700070488) (lf 15503843527) (lf 15503843527)) (node (lf 1859763) (lf 1153043563685855302) (lf 1859763) (lf 1859763))) (node (node (lf 1187973) (lf 17046757502) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 1130517865075179532) (lf 12550758563) (lf 12550758563)) (node (lf 14027448521) (lf 7674674275065304383502) (lf 14027448521) (lf 14027448521)) (lf 9445881521099197104318)) (node (node (lf 14026940559) (lf 113260301598798) (lf 14026940559) (lf 14026940559)) (node (lf 797232803100295312) (lf 1022420479841370138) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 53332689952801) (lf 1153040261929697302) (lf 53332689952801) (lf 53332689952801)) (lf 3457325)) (node (node (lf 12550660251) (lf 113261777895476) (lf 12550660251) (lf 12550660251)) (node (lf 94905178124558541550665754) (lf 1022424879364341808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1859787) (lf 792724800862027814) (lf 1859787) (lf 1859787)) (lf 3424613))) (node (node (node (lf 1335429) (lf 1144013269854748677) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 15301640288) (lf 125905692598437) (lf 125905692598437)) (node (lf 14027399365) (lf 6936642381429482881036) (lf 14027399365) (lf 14027399365)) (lf 8121147495)) (node (node (lf 2885902347) (lf 136348368306266) (lf 2885902347) (lf 2885902347)) (node (lf 95119232770189) (lf 1022424877082640398) (lf 95119232770189) (lf 95119232770189)) (node (lf 14967054535) (lf 1153006176934510612) (lf 14967054535) (lf 14967054535)) (lf 3227913)) (node (node (lf 12013723795) (lf 1116987273641377836) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337380) (lf 1130504672277626912) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 107598678076773038304280612) (lf 6125057710773940551712) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359035)) (node (node (lf 1319061) (lf 13825065014) (lf 1319061) (lf 1319061)) (node (lf 68723570810925) (lf 1130525564609478712) (lf 68723570810925) (lf 68723570810925)) (node (lf 1957999) (lf 1153022671488221232) (lf 1957999) (lf 1957999)) (lf 3424627))) (node (node (node (lf 565253) (lf 12483338298) (lf 565253) (lf 565253)) (node (lf 783718705347707014) (lf 1117005965339344974) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124497688531386436) (lf 6936768482219049484300) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 136905775325369)) (node (node (lf 774698310208405636) (lf 1144039658134208519) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994319) (lf 1022424877485293588) (lf 34637904994319) (lf 34637904994319)) (node (lf 66526963769369) (lf 7231970434992514236436) (lf 66526963769369) (lf 66526963769369)) (lf 3178773)) (node (node (lf 711652314142883974) (lf 9371873825534146887724) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857884217955877012) (lf 137999447556128) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108016365720846502) (lf 828750299346173984) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227975)) (node (node (lf 105014166282383) (lf 6443188278) (lf 105014166282383) (lf 105014166282383)) (node (lf 105015844126878) (lf 140752723607612) (lf 105015844126878) (lf 105015844126878)) (node (lf 16040714415) (lf 7674737348549831868472) (lf 16040714415) (lf 16040714415)) (lf 3539325))) (node (node (node (lf 204807) (lf 1106016) (lf 204807) (lf 204807)) (node (lf 11342766245) (lf 1022395190134030348) (lf 11342766245) (lf 11342766245)) (node (lf 114912858267791) (lf 1153003977508569102) (lf 114912858267791) (lf 114912858267791)) (lf 14020088513050675347516)) (node (node (lf 7600842263877932630150) (lf 837768497341087796) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781442908838841073806) (lf 1130506870629826582) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12765696389844703002650) (lf 6936714444521079078934) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3178785)) (node (node (lf 10805780629) (lf 11677728814) (lf 10805780629) (lf 10805780629)) (node (lf 66524279119913) (lf 1022413883576811558) (lf 66524279119913) (lf 66524279119913)) (node (lf 892971) (lf 1153043561135718432) (lf 892971) (lf 892971)) (lf 3227993)) (node (node (lf 8191210140627843104910) (lf 126456320278586) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13490495683) (lf 140754334285892) (lf 13490495683) (lf 13490495683)) (node (lf 958547) (lf 1153043563014766652) (lf 958547) (lf 958547)) (lf 10604306556)))) (node (node (node (node (lf 155655) (lf 12080685108) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 13825163342) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 124809468772446) (lf 5436416071) (lf 5436416071)) (node (lf 8121131061) (lf 1153043564356943952) (lf 8121131061) (lf 8121131061))) (node (node (lf 1253521) (lf 139647037456460) (lf 1253521) (lf 1253521)) (node (lf 33538124898341) (lf 124803965845516) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107586579) (lf 1153024868229808142) (lf 6107586579) (lf 6107586579)) (lf 3162371)) (node (node (lf 11879587985) (lf 125354929586266) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 1022425977399590938) (lf 3959873587) (lf 3959873587)) (node (lf 1585320401457250336) (lf 8191075029336124031002) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211569)) (node (node (lf 102815008776331) (lf 126455917625396) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399648939) (lf 1022435874480783408) (lf 103916399648939) (lf 103916399648939)) (node (lf 1663147) (lf 7674674288259443916838) (lf 1663147) (lf 1663147)) (lf 3424615))) (node (node (node (lf 1335431) (lf 1089590) (lf 1335431) (lf 1335431)) (node (lf 8412490009117514285188) (lf 17046683744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302231115) (lf 1153002877862707212) (lf 5302231115) (lf 5302231115)) (lf 7986798647)) (node (node (lf 13624254603) (lf 126450683084805) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577741) (lf 124804100063246) (lf 130304007577741) (lf 130304007577741)) (node (lf 16577667223) (lf 7969714097152671875092) (lf 16577667223) (lf 16577667223)) (lf 3178765)) (node (node (lf 10182836929063844724740) (lf 113261241024556) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 1130507970812559392) (lf 103916265447603) (lf 103916265447603)) (node (lf 134705543946405) (lf 7969741125347505913888) (lf 134705543946405) (lf 134705543946405)) (lf 3506491)) (node (node (lf 12684796045) (lf 15435874358) (lf 12684796045) (lf 12684796045)) (node (lf 12685107373) (lf 1022421581634715708) (lf 12685107373) (lf 12685107373)) (node (lf 8523735119) (lf 1153030368069730352) (lf 8523735119) (lf 8523735119)) (lf 3424633))) (node (node (node (lf 1613957) (lf 102263507599418) (lf 1613957) (lf 1613957)) (node (lf 1035923583015338118) (lf 1026933973060452430) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523139599) (lf 8191183108030599725068) (lf 44535523139599) (lf 44535523139599)) (lf 9445854497302812229816)) (node (node (lf 9961593089371192508422) (lf 1117019160485757030) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 91277957943850287122169894) (lf 1022435872601735188) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12691900407449987383320) (lf 1153025968144105492) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293461)) (node (node (lf 3825410071) (lf 98967723868206) (lf 3825410071) (lf 3825410071)) (node (lf 31339772698647) (lf 1022413883442593828) (lf 31339772698647) (lf 31339772698647)) (node (lf 66527500755045) (lf 1153024869437767712) (lf 66527500755045) (lf 66527500755045)) (lf 3375437)) (node (node (lf 105014032031895) (lf 1035953265466703926) (lf 105014032031895) (lf 105014032031895)) (node (lf 1144019321196232862) (lf 124807321288766) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 17248919761) (lf 936849884542795832) (lf 17248919761) (lf 17248919761)) (lf 3441023))) (node (node (node (lf 204817) (lf 15436128358) (lf 204817) (lf 204817)) (node (lf 12416524453) (lf 1022401787203895308) (lf 12416524453) (lf 12416524453)) (node (lf 8191291231262545068174) (lf 7674566188674247294990) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2089087)) (node (node (lf 2214731791) (lf 1144013272002838580) (lf 2214731791) (lf 2214731791)) (node (lf 1450033) (lf 1130517865746268182) (lf 1450033) (lf 1450033)) (node (lf 53332690034767) (lf 1153012774138593302) (lf 53332690034767) (lf 53332690034767)) (lf 3522851)) (node (node (lf 14563942553) (lf 11677958190) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 1022421580158320678) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 811083) (lf 6789194542823244169252) (lf 811083) (lf 811083)) (lf 3391835)) (node (node (lf 158331889188880) (lf 927843783860142138) (lf 158331889188880) (lf 158331889188880)) (node (lf 1630279) (lf 1022439174492110918) (lf 1630279) (lf 1630279)) (node (lf 811091) (lf 1153035866567475262) (lf 811091) (lf 811091)) (lf 11543830572)))) (node (node (node (node (lf 286731) (lf 927840488210939956) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 136353267253326) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286981) (lf 17181728872) (lf 5973286981) (lf 5973286981)) (lf 16712114405)) (node (node (lf 1646745) (lf 113258758144078) (lf 1646745) (lf 1646745)) (node (lf 33538124849165) (lf 1022399588314824718) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443449541) (lf 1153035863346249742) (lf 16443449541) (lf 16443449541)) (lf 3293443)) (node (node (lf 1543675923) (lf 1035953269224816740) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 1130525562596212762) (lf 12550824099) (lf 12550824099)) (node (lf 811043) (lf 1153018271965249562) (lf 811043) (lf 811043)) (lf 3359031)) (node (node (lf 10403094669) (lf 8486430114392524308532) (lf 10403094669) (lf 10403094669)) (node (lf 9224227824150620029082) (lf 140749300523056) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693645) (lf 1153024869840420902) (lf 7315693645) (lf 7315693645)) (lf 3309929))) (node (node (node (lf 1597579) (lf 8926216246) (lf 1597579) (lf 1597579)) (node (lf 30239724199971) (lf 139653278580836) (lf 30239724199971) (lf 30239724199971)) (node (lf 6107521035) (lf 6789122472035066576908) (lf 6107521035) (lf 6107521035)) (lf 17114783975)) (node (node (lf 7453250302387237781643) (lf 8926494816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 1022405086275698708) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16577519767) (lf 1153011674492731412) (lf 16577519767) (lf 16577519767)) (lf 3293453)) (node (node (lf 1220755) (lf 126455380754476) (lf 1220755) (lf 1220755)) (node (lf 103916265447573) (lf 1130512368859136032) (lf 103916265447573) (lf 103916265447573)) (node (lf 9003074083391570215076) (lf 7969786161343779700768) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3547567)) (node (node (lf 846764701211852940) (lf 113254932774966) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576148527) (lf 1022431477239513148) (lf 34638576148527) (lf 34638576148527)) (node (lf 2089199) (lf 1153043562209460272) (lf 2089199) (lf 2089199)) (lf 3187075))) (node (node (node (lf 319495) (lf 1144016568994218042) (lf 319495) (lf 319495)) (node (lf 3825541159) (lf 8322285658) (lf 3825541159) (lf 3825541159)) (node (lf 43435743043599) (lf 1153029266142167052) (lf 43435743043599) (lf 43435743043599)) (lf 2056315)) (node (node (lf 96217938927759) (lf 136348502556792) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318524510351) (lf 140752723279892) (lf 97318524510351) (lf 97318524510351)) (node (lf 16711885001) (lf 1153040261795479572) (lf 16711885001) (lf 16711885001)) (lf 3227927)) (node (node (lf 5972893717) (lf 95663954509870) (lf 5972893717) (lf 5972893717)) (node (lf 93696104703966975552176150) (lf 1022424878559035428) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66527500754985) (lf 882793494874718240) (lf 66527500754985) (lf 66527500754985)) (lf 3457359)) (node (node (lf 122608365592731) (lf 126452159529014) (lf 122608365592731) (lf 122608365592731)) (node (lf 13624713411) (lf 1022431477776384068) (lf 13624713411) (lf 13624713411)) (node (lf 140753462198480) (lf 1153043562746331192) (lf 140753462198480) (lf 140753462198480)) (lf 1105925))) (node (node (node (lf 598041) (lf 16644104312) (lf 598041) (lf 598041)) (node (lf 3020251147) (lf 1022408384273760268) (lf 3020251147) (lf 3020251147)) (node (lf 8781650092016033906830) (lf 1153011674090078222) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 14093884496544365527102)) (node (node (lf 3288473613) (lf 13825720398) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227708629008) (lf 124804636934166) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1576329145255452750) (lf 1153022669743390742) (lf 1576329145255452750) (lf 1576329145255452750)) (lf 3260709)) (node (node (lf 50031738707987) (lf 12080037940) (lf 50031738707987) (lf 50031738707987)) (node (lf 136351858458792) (lf 1022431475763118118) (lf 136351858458792) (lf 136351858458792)) (node (lf 1941731) (lf 828752498369429540) (lf 1941731) (lf 1941731)) (lf 3162463)) (node (node (lf 1297089471455625232) (lf 1144016568389943354) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12027736542807803314182) (lf 140754334302278) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056437) (lf 1153030369411907652) (lf 2056437) (lf 2056437)) (lf 1026915281966759980)))) (node (node (node (node (lf 548899) (lf 1026919677798285319) (lf 548899) (lf 548899)) (node (lf 88255274414891845003001860) (lf 15301640282) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047159881) (lf 7674485122781442850828) (lf 7047159881) (lf 7047159881)) (lf 16443547829)) (node (node (lf 1006739467) (lf 113258624155726) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 1022408384407977998) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1613973) (lf 5903633724897170210836) (lf 1613973) (lf 1613973)) (lf 3514795)) (node (node (lf 10134659219) (lf 7600869300864496861228) (lf 10134659219) (lf 10134659219)) (node (lf 33538930286629) (lf 1022408385615937568) (lf 33538930286629) (lf 33538930286629)) (node (lf 1859747) (lf 1153025968546758682) (lf 1859747) (lf 1859747)) (lf 3178809)) (node (node (lf 1269901) (lf 12482723894) (lf 1269901) (lf 1269901)) (node (lf 1548349) (lf 1022425979412856888) (lf 1548349) (lf 1548349)) (node (lf 7315497005) (lf 1153035864956862502) (lf 7315497005) (lf 7315497005)) (lf 3506539))) (node (node (node (lf 7158066364012550996100) (lf 126452897726518) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 16644014200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 8191075021639542636556) (lf 44535388921869) (lf 44535388921869)) (lf 66527500640313)) (node (node (lf 81000834017446539126980612) (lf 1117018059967332359) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 1022413882368851988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 135254427353238) (lf 1153018271562596372) (lf 135254427353238) (lf 135254427353238)) (lf 3244303)) (node (node (lf 1252013892092182534) (lf 1116987273641558060) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 6936804533563976614036) (lf 1130522264463933472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 108203214782563847118798886) (lf 7231952427191074488352) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260741)) (node (node (lf 122606352326811) (lf 113255738097718) (lf 122606352326811) (lf 122606352326811)) (node (lf 105015911243935) (lf 1022439173821022268) (lf 105015911243935) (lf 105015911243935)) (node (lf 16040911055) (lf 7674728341350577111096) (lf 16040911055) (lf 16040911055)) (lf 3416479))) (node (node (node (lf 1368199) (lf 13825531982) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 139646433460314) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929465358) (lf 1153043559793541132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1007675)) (node (node (lf 113810124955787) (lf 810742501530304556) (lf 113810124955787) (lf 113810124955787)) (node (lf 131404458762415) (lf 1022408384944848918) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232909905995) (lf 1153006177068728342) (lf 52232909905995) (lf 52232909905995)) (lf 3162395)) (node (node (lf 10268893333) (lf 837765194645454894) (lf 10268893333) (lf 10268893333)) (node (lf 31339772813337) (lf 1022439172210409508) (lf 31339772813337) (lf 31339772813337)) (node (lf 13282196222757233557544) (lf 1153035864554209312) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3244369)) (node (node (lf 122608365592719) (lf 113262180548666) (lf 122608365592719) (lf 122608365592719)) (node (lf 55530505183301) (lf 1022439174357893188) (lf 55530505183301) (lf 55530505183301)) (node (lf 140753461969072) (lf 7969930291925018607676) (lf 140753461969072) (lf 140753461969072)) (lf 1294469))) (node (node (node (lf 1187975) (lf 1106044) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 1022421578413490188) (lf 11611234467) (lf 11611234467)) (node (lf 53331750412361) (lf 1153012773601722382) (lf 53331750412361) (lf 53331750412361)) (lf 140204310257855)) (node (node (lf 5436219409) (lf 15436333158) (lf 5436219409) (lf 5436219409)) (node (lf 11879702697) (lf 1022407285701640218) (lf 11879702697) (lf 11879702697)) (node (lf 140202699514015) (lf 1153025968278323222) (lf 140202699514015) (lf 140202699514015)) (lf 3227943)) (node (node (lf 1270064576834265106) (lf 1144013269854765108) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1116994424494424216) (lf 140752723427366) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1958115) (lf 1153035864822644772) (lf 1958115) (lf 1958115)) (lf 3490145)) (node (node (lf 88521290481808) (lf 13825065036) (lf 88521290481808) (lf 88521290481808)) (node (lf 15503794375) (lf 1130525566220091472) (lf 15503794375) (lf 15503794375)) (node (lf 2023651) (lf 1153040265016705092) (lf 2023651) (lf 2023651)) (lf 94566926483500))))) (node (node (node (node (node (lf 286725) (lf 11678031918) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 16643981388) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1130525566756962392) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1126035163149254834) (lf 140750776762438) (lf 1126035163149254834) (lf 1126035163149254834))) (node (node (lf 1253509) (lf 136348368306252) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 1022435872064864268) (lf 12550758539) (lf 12550758539)) (node (lf 14027448465) (lf 7969822180245194080270) (lf 14027448465) (lf 14027448465)) (lf 9408965512754617893054)) (node (node (lf 10805715085) (lf 113260301647950) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 1130506870898262042) (lf 1466419) (lf 1466419)) (node (lf 53332287299617) (lf 1153043560464629782) (lf 53332287299617) (lf 53332287299617)) (lf 3408175)) (node (node (lf 12550627475) (lf 12080332852) (lf 12550627475) (lf 12550627475)) (node (lf 94905178115550791936065562) (lf 1022425978875985968) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1859755) (lf 1153018272770555942) (lf 1859755) (lf 1859755)) (lf 3457381))) (node (node (node (lf 1597573) (lf 1144013270325116980) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 15435874400) (lf 125906229469349) (lf 125906229469349)) (node (lf 14564270277) (lf 7231790286609372577804) (lf 14564270277) (lf 14564270277)) (lf 8121147447)) (node (node (lf 9597722763) (lf 136348502523994) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 1022425976594284558) (lf 103915728511141) (lf 103915728511141)) (node (lf 16577716441) (lf 6051252713483388846100) (lf 16577716441) (lf 16577716441)) (lf 3260681)) (node (node (lf 801725406134829203) (lf 102266124582956) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 93091568025198314593337364) (lf 1022420480244023328) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 107598678058756990325784612) (lf 8191093047033168429088) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3391803)) (node (node (lf 12684894349) (lf 737334) (lf 12684894349) (lf 12684894349)) (node (lf 1423171021246464044) (lf 124806918635576) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8523735143) (lf 1153024870511509552) (lf 8523735143) (lf 8523735143)) (lf 3252619))) (node (node (node (lf 1155205) (lf 12483354682) (lf 1155205) (lf 1155205)) (node (lf 8486285992611741450374) (lf 113258019897422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12249124497688531386380) (lf 1153018271025725452) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 141303956054201)) (node (node (lf 1171471) (lf 1144039658738401380) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 1022425976996937748) (lf 25841409253391) (lf 25841409253391)) (node (lf 1549291054346862616) (lf 7674692292762348781588) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3195157)) (node (node (lf 1253401) (lf 94564443177004) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 140752723378208) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1071983720075411622) (lf 1153022670414479392) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3260743)) (node (node (lf 122606352326799) (lf 8322236470) (lf 122606352326799) (lf 122606352326799)) (node (lf 139650796044462) (lf 140754334220348) (lf 139650796044462) (lf 139650796044462)) (node (lf 17248936145) (lf 1153030368606601272) (lf 17248936145) (lf 17248936145)) (lf 3359103))) (node (node (node (lf 335879) (lf 15301910628) (lf 335879) (lf 335879)) (node (lf 11879653543) (lf 1022398488668962828) (lf 11879653543) (lf 11879653543)) (node (lf 122609573945487) (lf 1153006176531857422) (lf 122609573945487) (lf 122609573945487)) (lf 1711436586065756220)) (node (node (lf 7600842271574581174406) (lf 12080889908) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8781505959783715651726) (lf 1022424877619511318) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12765696389844702937114) (lf 1153011674626949142) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3211553)) (node (node (lf 12416393365) (lf 125356003328046) (lf 12416393365) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 1022418281623388198) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 909411) (lf 6789149506826970382372) (lf 909411) (lf 909411)) (lf 3277145)) (node (node (lf 8191210140627843072142) (lf 136351925076026) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15369543875) (lf 1022431477910601798) (lf 15369543875) (lf 15369543875)) (node (lf 958515) (lf 140750105673788) (lf 958515) (lf 958515)) (lf 139648581017726)))) (node (node (node (node (lf 286727) (lf 12080021511) (lf 286727) (lf 286727)) (node (lf 8338730055520019054755) (lf 13825212494) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973286983) (lf 138003608305758) (lf 5973286983) (lf 5973286983)) (node (lf 8389566565) (lf 140751447851088) (lf 8389566565) (lf 8389566565))) (node (node (lf 1384593) (lf 113255738097669) (lf 1384593) (lf 1384593)) (node (lf 33538393350181) (lf 140752723214348) (lf 33538393350181) (lf 33538393350181)) (node (lf 1777861) (lf 1153025967741452302) (lf 1777861) (lf 1777861)) (lf 3195139)) (node (node (lf 14027071633) (lf 139648580960346) (lf 14027071633) (lf 14027071633)) (node (lf 12550840499) (lf 1022431474957811738) (lf 12550840499) (lf 12550840499)) (node (lf 1585320401054597152) (lf 1153009475872096282) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260721)) (node (node (lf 837756402512576650) (lf 136351522422836) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276699) (lf 1022439173015715888) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224444023323630321834) (lf 8191183122324250886182) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457383))) (node (node (node (lf 1597575) (lf 1105974) (lf 1597575) (lf 1597575)) (node (lf 8412526037914533249156) (lf 126459138850916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107537483) (lf 6936651388628737638412) (lf 6107537483) (lf 6107537483)) (lf 17114800375)) (node (node (lf 10403045515) (lf 126452763508832) (lf 10403045515) (lf 10403045515)) (node (lf 103915460010125) (lf 140752723230734) (lf 103915460010125) (lf 103915460010125)) (node (lf 16577716423) (lf 8191075026037589147668) (lf 16577716423) (lf 16577716423)) (lf 3195149)) (node (node (lf 1243022085866012676) (lf 11543461932) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 101716973740197) (lf 1022424878290599968) (lf 101716973740197) (lf 101716973740197)) (node (lf 1099008066820260036) (lf 8191102054232423186464) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3522875)) (node (node (lf 1220749) (lf 16643981366) (lf 1220749) (lf 1220749)) (node (lf 12685058221) (lf 1022424880169648188) (lf 12685058221) (lf 12685058221)) (node (lf 8523735087) (lf 1153035865627951152) (lf 8523735087) (lf 8523735087)) (lf 3449251))) (node (node (node (lf 1105927) (lf 102261024309253) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 9371972923417646891086) (lf 1384489) (lf 1384489)) (node (lf 52232238784583) (lf 1153022669072302092) (lf 52232238784583) (lf 52232238784583)) (lf 1121531563521802424)) (node (node (lf 81605370723237347941498886) (lf 126452897906790) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 91277957943849737030778894) (lf 1022439171136667668) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1777865) (lf 1153029266679037972) (lf 1777865) (lf 1777865)) (lf 3326229)) (node (node (lf 5972893719) (lf 8412526041208705155118) (lf 5972893719) (lf 5972893719)) (node (lf 34638307581975) (lf 1022418281489170468) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731273498697) (lf 1153025968949411872) (lf 57731273498697) (lf 57731273498697)) (lf 3457357)) (node (node (lf 122606218076311) (lf 1117018059967332406) (lf 122606218076311) (lf 122606218076311)) (node (lf 4765294659) (lf 140750239850558) (lf 4765294659) (lf 4765294659)) (node (lf 17248919729) (lf 1153035866164822072) (lf 17248919729) (lf 17248919729)) (lf 3473791))) (node (node (node (lf 335889) (lf 15436144742) (lf 335889) (lf 335889)) (node (lf 12416589993) (lf 1022405085738827788) (lf 12416589993) (lf 12416589993)) (node (lf 8781587041621250719886) (lf 7969714093854136991758) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 14093884496544902529118)) (node (node (lf 3288473615) (lf 1294390) (lf 3288473615) (lf 3288473615)) (node (lf 11215841098488869093392) (lf 1022435872735952918) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 69825498701915) (lf 6936768487716607623190) (lf 69825498701915) (lf 69825498701915)) (lf 3178789)) (node (node (lf 14564139161) (lf 139649654702126) (lf 14564139161) (lf 14564139161)) (node (lf 136901614280873) (lf 1130507971215212582) (lf 136901614280873) (lf 136901614280873)) (node (lf 614443) (lf 792723701350400036) (lf 614443) (lf 614443)) (lf 3473755)) (node (node (lf 1297089471455625232) (lf 8412643141396086767674) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 56630151028807) (lf 1130525565549002822) (lf 56630151028807) (lf 56630151028807)) (node (lf 679987) (lf 1153040264614051902) (lf 679987) (lf 679987)) (lf 94566926090284)))) (node (node (node (node (lf 548875) (lf 98964972716084) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 13825441870) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028805) (lf 17181925480) (lf 7047028805) (lf 7047028805)) (lf 2040053)) (node (node (lf 1646761) (lf 1035941173053407310) (lf 1646761) (lf 1646761)) (node (lf 90671650296583557193433100) (lf 1022405085873045518) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14564237461) (lf 1153040261392826382) (lf 14564237461) (lf 14564237461)) (lf 3326211)) (node (node (lf 1812111379) (lf 1144050655398183032) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 140752723329050) (lf 12550824083) (lf 12550824083)) (node (lf 1876195) (lf 8191183115727181119514) (lf 1876195) (lf 1876195)) (lf 3424567)) (node (node (lf 12684845205) (lf 927840487606960180) (lf 12684845205) (lf 12684845205)) (node (lf 9224227824150619963546) (lf 140754334122032) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693613) (lf 7231979452087373643814) (lf 7315693613) (lf 7315693613)) (lf 3359083))) (node (node (node (lf 1335443) (lf 8926265398) (lf 1335443) (lf 1335443)) (node (lf 56628540137507) (lf 136354877866086) (lf 56628540137507) (lf 56628540137507)) (node (lf 13893198019) (lf 7231844329804901122060) (lf 13893198019) (lf 13893198019)) (lf 2089207)) (node (node (lf 1155085) (lf 139646433230853) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 1130491477332590612) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 135254830153926) (lf 7010510426915794632724) (lf 135254830153926) (lf 135254830153926)) (lf 3326221)) (node (node (lf 1482901) (lf 136350985551916) (lf 1482901) (lf 1482901)) (node (lf 101716973625493) (lf 1022431475360464928) (lf 101716973625493) (lf 101716973625493)) (node (lf 1892455) (lf 8191147090228696973344) (lf 1892455) (lf 1892455)) (lf 3178821)) (node (node (lf 88521357615255) (lf 6443073590) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705591) (lf 1130517868296405052) (lf 69823216705591) (lf 69823216705591)) (node (lf 1958095) (lf 140749300367408) (lf 1958095) (lf 1958095)) (lf 3219847))) (node (node (node (lf 581639) (lf 1089612) (lf 581639) (lf 581639)) (node (lf 7046766631) (lf 1035953265466703962) (lf 7046766631) (lf 7046766631)) (node (lf 52232104501263) (lf 1153030365653811212) (lf 52232104501263) (lf 52232104501263)) (lf 1024123)) (node (node (lf 113810124972175) (lf 1144050653250650119) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015240155303) (lf 1022401787874983958) (lf 105015240155303) (lf 105015240155303)) (node (lf 16711884953) (lf 1153043560330412052) (lf 16711884953) (lf 16711884953)) (lf 3277079)) (node (node (lf 3825475609) (lf 1035923578652377134) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730988573316399126) (lf 1022425978070679588) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66527500738601) (lf 1153029267484344352) (lf 66527500738601) (lf 66527500738601)) (lf 3490127)) (node (node (lf 105014031999119) (lf 136347764326454) (lf 105014031999119) (lf 105014031999119)) (node (lf 13624729795) (lf 1130517868833275972) (lf 13624729795) (lf 13624729795)) (node (lf 140753462198448) (lf 1153025970828460092) (lf 140753462198448) (lf 140753462198448)) (lf 125353386082309))) (node (node (node (lf 598057) (lf 1015813) (lf 598057) (lf 598057)) (node (lf 3154468899) (lf 1022413881831981068) (lf 3154468899) (lf 3154468899)) (node (lf 1712209) (lf 6789149494732342476814) (lf 1712209) (lf 1712209)) (lf 115457101795695841518534718)) (node (node (lf 5435957261) (lf 1294426) (lf 5435957261) (lf 5435957261)) (node (lf 97318524526761) (lf 140752723296278) (lf 97318524526761) (lf 97318524526761)) (node (lf 17114587343) (lf 7231970436092025864214) (lf 17114587343) (lf 17114587343)) (lf 3309861)) (node (node (lf 50031738707979) (lf 1035926877187260468) (lf 50031738707979) (lf 50031738707979)) (node (lf 136351858458776) (lf 1022435873809694758) (lf 136351858458776) (lf 136351858458776)) (node (lf 2056429) (lf 1153024869706203172) (lf 2056429) (lf 2056429)) (lf 3318163)) (node (node (lf 1297089471455625232) (lf 1144016568389992506) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12027736546106405347334) (lf 1022435876628267088) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2007267) (lf 7969930296323065118788) (lf 2007267) (lf 2007267)) (lf 1035922481221517356)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991672560844852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 16643981402) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 1152999579327774732) (lf 13490512069) (lf 13490512069)) (lf 2007221)) (node (node (lf 1812045835) (lf 1144027563506122757) (lf 1812045835) (lf 1812045835)) (node (lf 90673421238059478307602444) (lf 1022413881966198798) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 2007189) (lf 6789077440436839301140) (lf 2007189) (lf 2007189)) (lf 3383707)) (node (node (lf 10403094675) (lf 8412526040109193527340) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286613) (lf 1022413883174158368) (lf 33538930286613) (lf 33538930286613)) (node (lf 1876069) (lf 1153035864151556122) (lf 1876069) (lf 1876069)) (lf 3211577)) (node (node (lf 1548443) (lf 102260621656118) (lf 1548443) (lf 1548443)) (node (lf 33539064504365) (lf 1022431476971077688) (lf 33539064504365) (lf 33539064504365)) (node (lf 1941733) (lf 1153043561538371622) (lf 1941733) (lf 1941733)) (lf 3285391))) (node (node (node (lf 106501) (lf 136347495350279) (lf 106501) (lf 106501)) (node (lf 88859811120682653817520134) (lf 139654620758136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 1153009474932572172) (lf 42336231399437) (lf 42336231399437)) (lf 13872496543863466164312)) (node (node (lf 9887797121270329483268) (lf 125353386279012) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1433647) (lf 1022418280415428628) (lf 1433647) (lf 1433647)) (node (lf 135254830006422) (lf 7674674278363839266836) (lf 135254830006422) (lf 135254830006422)) (lf 3260687)) (node (node (lf 1252030384833748998) (lf 927836087681400876) (lf 1252030384833748998) (lf 1252030384833748998)) (node (lf 9002857885867424759972) (lf 1022439171941974048) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 108203214782563297027211302) (lf 7674674284960909033504) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342661)) (node (node (lf 88521357582479) (lf 113256140750902) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866543) (lf 1130525564877914172) (lf 140200551866543) (lf 140200551866543)) (node (lf 16040911023) (lf 7969876246530466807864) (lf 16040911023) (lf 16040911023)) (lf 3441021))) (node (node (node (lf 1630343) (lf 1106010) (lf 1630343) (lf 1630343)) (node (lf 3825606697) (lf 1144039658134208608) (lf 3825606697) (lf 3825606697)) (node (lf 122609573945547) (lf 140746884448268) (lf 122609573945547) (lf 122609573945547)) (lf 2089211)) (node (node (lf 113811198828687) (lf 11544018988) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015105872015) (lf 1022413882503069718) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232909905947) (lf 6789122477532624715798) (lf 52232909905947) (lf 52232909905947)) (lf 3195163)) (node (node (lf 10805780631) (lf 11677564974) (lf 10805780631) (lf 10805780631)) (node (lf 66524279136309) (lf 124805576458276) (lf 66524279136309) (lf 66524279136309)) (node (lf 909421) (lf 8191327234213792120864) (lf 909421) (lf 909421)) (lf 3260753)) (node (node (lf 7010483411371519295630) (lf 12482986042) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11953832472922519257092) (lf 1130525565414785092) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 140753327751344) (lf 1153035866433257532) (lf 140753327751344) (lf 140753327751344)) (lf 1294343))) (node (node (node (lf 1253511) (lf 17046683653) (lf 1253511) (lf 1253511)) (node (lf 12550774955) (lf 1022424876948422668) (lf 12550774955) (lf 12550774955)) (node (lf 12396576851988690042896) (lf 6936768483318561112078) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 9445881521099734106334)) (node (node (lf 9731956877) (lf 16644292728) (lf 9731956877) (lf 9731956877)) (node (lf 11879702673) (lf 1022408385213284378) (lf 11879702673) (lf 11879702673)) (node (lf 139652943691934) (lf 1153029266813255702) (lf 139652943691934) (lf 139652943691934)) (lf 3260711)) (node (node (lf 1270064576834265098) (lf 102266661453876) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1531963) (lf 140754334040102) (lf 1531963) (lf 1531963)) (node (lf 2056431) (lf 140748495061028) (lf 2056431) (lf 2056431)) (lf 3514795)) (node (node (lf 1335331) (lf 737356) (lf 1335331) (lf 1335331)) (node (lf 13893165251) (lf 124808529248336) (lf 13893165251) (lf 13893165251)) (node (lf 2023603) (lf 1153043563551637572) (lf 2023603) (lf 2023603)) (lf 1144008872278605868))))) (node (node (node (node (node (lf 548869) (lf 11678048302) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 1015884) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 124809066119256) (lf 1646665) (lf 1646665)) (node (lf 8389599349) (lf 972891875701358672) (lf 8389599349) (lf 8389599349))) (node (node (lf 1384581) (lf 136348502523980) (lf 1384581) (lf 1384581)) (node (lf 6862972516324592599178) (lf 1022439170599796748) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912791167120) (lf 828740403741523982) (lf 114912791167120) (lf 114912791167120)) (lf 17249067257)) (node (node (lf 11879456909) (lf 1144027565653999694) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 1022421579353014298) (lf 3691421747) (lf 3691421747)) (node (lf 1585320401457315920) (lf 140747555536918) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457327)) (node (node (lf 12550627467) (lf 12080382004) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124557991190806554) (lf 1022431476434206768) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056395) (lf 7010591501604692099110) (lf 2056395) (lf 2056395)) (lf 3359079))) (node (node (node (lf 1138823) (lf 1144013270459334708) (lf 1138823) (lf 1138823)) (node (lf 125906229502117) (lf 16643981408) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335817) (lf 7969660049559096819724) (lf 14564335817) (lf 14564335817)) (lf 8523800679)) (node (node (lf 10403029131) (lf 8926494810) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 1022431474152505358) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967054487) (lf 6789122476433113088020) (lf 14967054487) (lf 14967054487)) (lf 3293449)) (node (node (lf 1220629) (lf 7600896322462261133356) (lf 1220629) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 1130506871300915232) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 107598678076771388835266596) (lf 738678306798600224) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440955)) (node (node (lf 1319053) (lf 786486) (lf 1319053) (lf 1319053)) (node (lf 103916399665325) (lf 140749837197368) (lf 103916399665325) (lf 103916399665325)) (node (lf 7449927759) (lf 1153025970023153712) (lf 7449927759) (lf 7449927759)) (lf 3375481))) (node (node (node (lf 1220741) (lf 102263507484730) (lf 1220741) (lf 1220741)) (node (lf 1035920284480454790) (lf 113258019946574) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124496039062568972) (lf 7674674273965792755724) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1153058410315284696)) (node (node (lf 43433863553039) (lf 1117019160351539302) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637770711055) (lf 1022431474555158548) (lf 34637770711055) (lf 34637770711055)) (node (lf 1549304248486395928) (lf 846758100785922068) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 3227925)) (node (node (lf 1677910037) (lf 1144008871808548908) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930791) (lf 140754333990944) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108012517094375590) (lf 7969840204539308245024) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3293511)) (node (node (lf 122608365609119) (lf 139646433181750) (lf 122608365609119) (lf 122608365609119)) (node (lf 139650796044446) (lf 1022424880303865918) (lf 139650796044446) (lf 139650796044446)) (node (lf 17248936113) (lf 7969930289725995352120) (lf 17248936113) (lf 17248936113)) (lf 3383707))) (node (node (node (lf 598023) (lf 15301927012) (lf 598023) (lf 598023)) (node (lf 12416524455) (lf 1130484879725854732) (lf 12416524455) (lf 12416524455)) (node (lf 131405666967695) (lf 6493974567954688507918) (lf 131405666967695) (lf 131405666967695)) (lf 1711436586065690684)) (node (node (lf 1187857) (lf 1035926880945750068) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 1022425977131155478) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12765696388194831515674) (lf 6936723451720333836310) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244321)) (node (node (lf 14563877013) (lf 126455514972206) (lf 14563877013) (lf 14563877013)) (node (lf 94300641405253634983526424) (lf 1022420480646676518) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 909387) (lf 7010510435711887654948) (lf 909387) (lf 909387)) (lf 3342681)) (node (node (lf 8191210140077751713934) (lf 12483264570) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369576645) (lf 1130517868967493702) (lf 15369576645) (lf 15369576645)) (node (lf 974931) (lf 1153029269497610302) (lf 974931) (lf 974931)) (lf 139648581034110)))) (node (node (node (node (lf 548871) (lf 12080701492) (lf 548871) (lf 548871)) (node (lf 1351717) (lf 125358150811726) (lf 1351717) (lf 1351717)) (node (lf 7047028807) (lf 140752723886174) (lf 7047028807) (lf 7047028807)) (node (lf 8389566517) (lf 1153043564893814872) (lf 8389566517) (lf 8389566517))) (node (node (lf 1646737) (lf 113258758094926) (lf 1646737) (lf 1646737)) (node (lf 26941055082509) (lf 140754333827084) (lf 26941055082509) (lf 26941055082509)) (node (lf 2007257) (lf 1153029266276384782) (lf 2007257) (lf 2007257)) (lf 3227907)) (node (node (lf 14027202705) (lf 125354929586272) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 1022435873004388378) (lf 12148170915) (lf 12148170915)) (node (lf 827491) (lf 1153011674895384602) (lf 827491) (lf 827491)) (lf 3309873)) (node (node (lf 10805797013) (lf 12080611380) (lf 10805797013) (lf 10805797013)) (node (lf 105015911211163) (lf 124806381764656) (lf 105015911211163) (lf 105015911211163)) (node (lf 1941613) (lf 828753597881057318) (lf 1941613) (lf 1941613)) (lf 3211625))) (node (node (node (lf 1204363) (lf 8926101558) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 136354743648356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107553867) (lf 1153003977374351372) (lf 6107553867) (lf 6107553867)) (lf 16712130791)) (node (node (lf 13624270987) (lf 136347495694343) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 140754333843470) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907031) (lf 1153009475469443092) (lf 14966907031) (lf 14966907031)) (lf 3244301)) (node (node (lf 1243022086067363844) (lf 11543511084) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 101716973740181) (lf 1130511269347491872) (lf 101716973740181) (lf 101716973740181)) (node (lf 1099008066820260004) (lf 747685506053357600) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3309885)) (node (node (lf 1548437) (lf 1015862) (lf 1548437) (lf 1548437)) (node (lf 103916332548268) (lf 1022425979681292348) (lf 103916332548268) (lf 103916332548268)) (node (lf 7449731119) (lf 1153040263674527792) (lf 7449731119) (lf 7449731119)) (lf 3473785))) (node (node (node (lf 122887) (lf 1026922978548154426) (lf 122887) (lf 122887)) (node (lf 2751782949) (lf 1035941172315209806) (lf 2751782949) (lf 2751782949)) (node (lf 44535523106831) (lf 1153024868095590412) (lf 44535523106831) (lf 44535523106831)) (lf 1153058410315055288)) (node (node (lf 9961593105863934074886) (lf 1144040758250029158) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 97318524510375) (lf 1130525562193559572) (lf 97318524510375) (lf 97318524510375)) (node (lf 2040025) (lf 1153030366190682132) (lf 2040025) (lf 2040025)) (lf 3162391)) (node (node (lf 2214797333) (lf 11677384750) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855654) (lf 1022420480512458788) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 57731273498665) (lf 7305793446681575456800) (lf 57731273498665) (lf 57731273498665)) (lf 3490125)) (node (node (lf 105014032031887) (lf 1144039658134208566) (lf 105014032031887) (lf 105014032031887)) (node (lf 5570650179) (lf 140754334236734) (lf 5570650179) (lf 5570650179)) (node (lf 15906513073) (lf 1153040264211398712) (lf 15906513073) (lf 15906513073)) (lf 3506559))) (node (node (node (lf 598033) (lf 16644087928) (lf 598033) (lf 598033)) (node (lf 3154485291) (lf 1130491476795719692) (lf 3154485291) (lf 3154485291)) (node (lf 8781650092566125297806) (lf 8191075022739054264334) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 14093884496544902529086)) (node (node (lf 5435957263) (lf 12483543098) (lf 5435957263) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 1022439171270885398) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 69825498701903) (lf 1153018271696814102) (lf 69825498701903) (lf 69825498701903)) (lf 3195173)) (node (node (lf 7969822190145161576596) (lf 8486430111093989425198) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614280857) (lf 1022424878693253158) (lf 136901614280857) (lf 136901614280857)) (node (lf 109412288176133264657432618) (lf 1153018272636338212) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490139)) (node (node (lf 158336117121048) (lf 9371873833230728282170) (lf 158336117121048) (lf 158336117121048)) (node (lf 12027628456416746422278) (lf 124807858159686) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 111830139851395718072385586) (lf 1153043563148984382) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 927836090164428844)))) (node (node (node (node (lf 286739) (lf 98965106933812) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 139651802185806) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973352521) (lf 5903597691702104670220) (lf 5973352521) (lf 5973352521)) (lf 16712114357)) (node (node (lf 7379454317793767374980) (lf 1117005966212005966) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 1130491476929937422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16443449493) (lf 1153043559927758862) (lf 16443449493) (lf 16443449493)) (lf 3416479)) (node (node (lf 1812127763) (lf 95669054717996) (lf 1812127763) (lf 1812127763)) (node (lf 837768498751226002) (lf 1022407286104293408) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1892579) (lf 1153022670011826202) (lf 1892579) (lf 1892579)) (lf 3473719)) (node (node (lf 1269909) (lf 8486529193584326639668) (lf 1269909) (lf 1269909)) (node (lf 9224218816401005428890) (lf 1022420481854636088) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389501005) (lf 1153025969352065062) (lf 8389501005) (lf 8389501005)) (lf 3391851))) (node (node (node (lf 1597587) (lf 125353251864630) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 15436054630) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893197963) (lf 7674566187574735667212) (lf 13893197963) (lf 13893197963)) (lf 2023655)) (node (node (lf 9887652990688889487364) (lf 1035953267547095140) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 1022407285298987028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122060287819926) (lf 1153012774004375572) (lf 122060287819926) (lf 122060287819926)) (lf 3162383)) (node (node (lf 1237015) (lf 11543740460) (lf 1237015) (lf 1237015)) (node (lf 134702591025317) (lf 1130517866417356832) (lf 134702591025317) (lf 134702591025317)) (node (lf 57731273252903) (lf 792721502327144480) (lf 57731273252903) (lf 57731273252903)) (lf 3195205)) (node (node (lf 88521357615247) (lf 126450682921014) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216705583) (lf 1022435875286089788) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958063) (lf 1153024871048380472) (lf 1958063) (lf 1958063)) (lf 3375485))) (node (node (node (lf 1171591) (lf 1105996) (lf 1171591) (lf 1171591)) (node (lf 3288670245) (lf 136347764326490) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644900102929465414) (lf 1153035863212032012) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1040507)) (node (node (lf 113811198713999) (lf 1144050653854679160) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524477583) (lf 1022405086409916438) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711885001) (lf 140747421319188) (lf 16711885001) (lf 16711885001)) (lf 3293463)) (node (node (lf 5972959257) (lf 102266258800686) (lf 5972959257) (lf 5972959257)) (node (lf 1515577) (lf 1022431475628900388) (lf 1515577) (lf 1515577)) (node (lf 13282128667113555558440) (lf 8191246169420499304480) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3178833)) (node (node (lf 122606218043535) (lf 139646433460278) (lf 122606218043535) (lf 122606218043535)) (node (lf 1017924579749298371) (lf 1022435875822960708) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 130857723101360) (lf 1153029269363392572) (lf 130857723101360) (lf 130857723101360)) (lf 102265185689658))) (node (node (node (lf 79791760605869320014184452) (lf 1089660) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959808043) (lf 1022418279878557708) (lf 3959808043) (lf 3959808043)) (node (lf 44535523156041) (lf 6936723447322287325198) (lf 44535523156041) (lf 44535523156041)) (lf 141304358953151)) (node (node (lf 3288604689) (lf 1294432) (lf 3288604689) (lf 3288604689)) (node (lf 97318524526737) (lf 1022405086678351898) (lf 97318524526737) (lf 97318524526737)) (node (lf 14966972575) (lf 846759200297549846) (lf 14966972575) (lf 14966972575)) (lf 3162407)) (node (node (lf 1270046982567772170) (lf 1116991671687888948) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1116994424494424216) (lf 1022439172344627238) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1941707) (lf 1153025969217847332) (lf 1941707) (lf 1941707)) (lf 3375457)) (node (node (lf 10805829785) (lf 8486529196882861523002) (lf 10805829785) (lf 10805829785)) (node (lf 13490512067) (lf 1130522267685158992) (lf 13490512067) (lf 13490512067)) (node (lf 2007219) (lf 936856481612562500) (lf 2007219) (lf 2007219)) (lf 1116987274514333740)))) (node (node (node (node (lf 1138821) (lf 1116991671687872519) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 1015898) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027399367) (lf 5903624713299868942348) (lf 14027399367) (lf 14027399367)) (lf 2023543)) (node (node (lf 1812062219) (lf 1144027564110495822) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292645) (lf 1022418280012775438) (lf 97318390292645) (lf 97318390292645)) (node (lf 16443285653) (lf 7969669061156398088212) (lf 16443285653) (lf 16443285653)) (lf 3178761)) (node (node (lf 12013707411) (lf 8486313016404165951532) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 1130500274231050272) (lf 31339638464533) (lf 31339638464533)) (node (lf 57731139018789) (lf 1153040262198132762) (lf 57731139018789) (lf 57731139018789)) (lf 3277113)) (node (node (lf 10805747853) (lf 102261024309302) (lf 10805747853) (lf 10805747853)) (node (lf 68723570860085) (lf 1130517868027969592) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941677) (lf 8191183127821809025072) (lf 1941677) (lf 1941677)) (lf 3482023))) (node (node (node (lf 172037) (lf 8926494774) (lf 172037) (lf 172037)) (node (lf 88859811120685952419553286) (lf 17046683772) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 1153011673955860492) (lf 44535388872717) (lf 44535388872717)) (lf 13872496543863466164280)) (node (node (lf 11610988683) (lf 1144039658134208517) (lf 11610988683) (lf 11610988683)) (node (lf 34637904994343) (lf 1022420479438716948) (lf 34637904994343) (lf 34637904994343)) (node (lf 1777753) (lf 7969822183543728963604) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 10671562903) (lf 8412643133699505373228) (lf 10671562903) (lf 10671562903)) (node (lf 9002857885867424759956) (lf 1130525562998865952) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135805189808295) (lf 7969822190140798730272) (lf 135805189808295) (lf 135805189808295)) (lf 3162439)) (node (node (lf 105014166282391) (lf 113258019799094) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866527) (lf 124807187071036) (lf 140200551866527) (lf 140200551866527)) (node (lf 17114718415) (lf 882806689014251576) (lf 17114718415) (lf 17114718415)) (lf 3473789))) (node (node (node (lf 57349) (lf 1089632) (lf 57349) (lf 57349)) (node (lf 7046832169) (lf 1144050653250683000) (lf 7046832169) (lf 7046832169)) (node (lf 114912858300559) (lf 1153002877996924942) (lf 114912858300559) (lf 114912858300559)) (lf 2056379)) (node (node (lf 6420178585566483398790) (lf 810743601041932334) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7010555477762724118670) (lf 1022418280549646358) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 50033349713947) (lf 7969714098252183502870) (lf 50033349713947) (lf 50033349713947)) (lf 3244315)) (node (node (lf 12416393367) (lf 113261375242286) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136297) (lf 140752723410980) (lf 66524279136297) (lf 66524279136297)) (node (lf 893027) (lf 1153040262600785952) (lf 893027) (lf 893027)) (lf 3178841)) (node (node (lf 8191075032088930599054) (lf 12483035194) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953940559313576148996) (lf 124807723941956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 974965) (lf 8191327249606954909756) (lf 974965) (lf 974965)) (lf 1294471))) (node (node (node (lf 1384583) (lf 17046741118) (lf 1384583) (lf 1384583)) (node (lf 11611234443) (lf 1022425976460066828) (lf 11611234443) (lf 11611234443)) (node (lf 12396644407632502259728) (lf 1153018271159943182) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 9445881521099734106302)) (node (node (lf 10805715087) (lf 1294460) (lf 10805715087) (lf 10805715087)) (node (lf 11879686313) (lf 1022413882771505178) (lf 11879686313) (lf 11879686313)) (node (lf 53332690018385) (lf 1153030366324899862) (lf 53332690018385) (lf 53332690018385)) (lf 3309863)) (node (node (lf 10671579283) (lf 7600896326860307644468) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399003) (lf 1022418282294476848) (lf 34638710399003) (lf 34638710399003)) (node (lf 1958091) (lf 6789194543922755797030) (lf 1958091) (lf 1958091)) (lf 3375461)) (node (node (lf 2617548835) (lf 786508) (lf 2617548835) (lf 2617548835)) (node (lf 127007486173379) (lf 138002668781648) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056419) (lf 1153035867104346182) (lf 2056419) (lf 2056419)) (lf 1144008872412823596))))))
set_option maxRecDepth 524288 in
private def p27541 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a82770c6e703e93b7e089813a8d5b05840a1417d82fa1ab2736c6ef147d25e6184830b12f130563e587158f5a1c525f9c6110f471eb43d185ee8ec71e943b14be38dc62f063d986b6976307b45bec76316db1e9437346ef8dde279a5b4c75916c31ed435649e182d61e6608580968ddf0ed44d744db8dde3b942ff85f90afa17cc2ea85d30c9239b4136810f09b61e6404b8e5f00ba150c32988cc89b7136c3ccc049009630545b0851f17c5136e3068591021e17cc2fc86491cda143c26d4653982a2df429b8bf289b715f42ff85f91cbe150c13680970cba194c32f8883108a217443685a50c4e278417c8edf0fd60ec413883a1105a0c2c3e287290e4e1cb43cf87ad0e661e643d187d10ade17bc26d867493c31974441865f108a201c1db83c5105a08dc5b646ef9dca17fc2fc857d0cbe17cc3778e6d13c217542e9852d0c9214bc136810f0096025c72f805d0a8621ec422886d16d20e841cf87eb044e203a5b4cbc116d214dc5d849e19dca15f477089e104da1752772c5f90afa17cc2e984270c8d278673686ef1dce28c432f8bc51dca0c044f04ee79cda1bbc2c4857d0cbe17645188bc51dca042415b89e193c20e844984ee590ca219c04b4ee3821a025a770c5f90be61922769c0c1056d39b62fc85f30c8e05b432446ef8be617e43778648951f393c35046a58d4a04a43ce86c8918b01dc73687648f1f1e3c3514481882e055c28284cb09021d8c3c7c7a50eb51bbe76985f90afa17cc31c85d50ba6191c136810f084e05b460a88c505120aa41528a8f16c200f412d8ee10ab61e3c3da86ef043207fc5be88651cbd3b86207841517e62f8c02e804b012d2316136865f075e0c0c18c833116c2096c46288651dbf16242be8e5f012e3b7602b82e8918b0af416c82d5155e2df40ff88c503622a3a462c04f007a026c07480c904361aec378c7a50de1230646088c5012d3b4e2ff857d0cbe17cc76985d50a5e0a941d74edb8206025a76cc1b105693b5e0b680969dab16644984ed38bfe17e430b8649066214ba768c2f90b6e0b92767c1831c370eac70d4ecd8cba18cc2dc867e9d97196c1da876a9d93042c0fd47558efa1d52763c16d04da043c04b4ec58e661cb2761c7171d031e7c3c64e7f8ade3a0439447c58cb60ed473f466f880615022f4c7c50e46195c33785e907013b063bc85089d7f38ec3db4ebd8c4e16943364ebb82020382271c69d09c53ae6136837a8db71ecc36d4eb78dd21e5e73680768ea31e5c3dd87508e431dd43904d8d846e363275ac7990add3ace2d9867c9d6316dc17047b98c6a19f234bc6970f713a3632c842d0b2e3a32757c2810b193a4606e846e8ed31f1c3b444e38cb2139427185671d2119ce32b86729d5b1de4285477b8b5619ca341c5b30d051dae31486708d3b19543e287c90d3a1a5c3db876b1d591a6e34d877a9cdf01dc737836a9d5b139427185610bc61982755c65f077e1a1206ac0d506053aa62d686570c520ee43374ea7886e10d401d4ea58cae198434c8ea38cae189c2d2866e8a7b144429e4ea184c614ba74fc5170a36091273cc4451cf21d2c2f587958d3a1e542b74e9d8ade0b2c3cb87bb0e093a6e2b787b70f8e1e523b7c69b0edd3a662cb8e9789e2195c74a86610f6e1a743b487c51c593a56278842f0b56195c2ef85e30cda38dc2704e938f761daa71bce370ed51e2e3c587ca9d23179c3364e8f8a32146c01d474d8f3e1d32746c7c90d2e1dac3e2869d0f6e19842f184e09d17195c3374e898cbe39da743c20b04953a1606e828107760b9234cce730f89114e28887250e521a5c34c87050f121e64166853d08a615ba3c5c7ad0f153a0e13b82ca86eb0dd42b74e818f3e1e6273fc30b070139f613b830b070d19b632b866c9cf313842228e790ed139ee3e28e798f8e1d2a73bc183073139d63b48e738f8e1eda383c79f0e0d39c612185bd048d39be38f8e6d8f3a1a92735c3d108090d160248263040608b219dc33b0bee0d12734c05b04ca0b541214e678d8a05f63da86e482f705f4008817a9ccb03c40f5411f823e1812034c06d00d2027405b4e63861a0e4269bc5fd0969129625286049a63398c69882611a6d398e12e825f1a8539860238165012d3566101822a831b349c0c64d5384ca098c1594d4f9a9e35642048d529a9f103c20a8d4e9a4f197c13e858c9a47348c697824f1a4d348e12a825b1a45397e02d8267012d39761e185c1078d396e12e8364895b12b43024e59995e19e46564e5786f20dc430b83429cab0cc41b84e53833e06941a14e518e16393e3da86ee9c97098c7254e4d82d207ea725c05b0406091a724c2d51c8f016c132824880030054004800100ee0fbc34f873f8f661cfa722c69d0f6e19a2721c27d0572066c1cb4e418e9e15bc34d879a9c7f170c2394e3d8c62134c25a4e3b8f8e1c8a71cc657061618a41c38e250cdd38a671485069c6f1a5c3e44e3588f210ac2224e3387fa00ea70fc50f0c22165470f4e31861a0d0a717c5150a5938b632b85ab085e19b42f384e09c5710943234e299c261dda713c60f0b320e8c3314e258f92388e3dd87249c430c241c04e1f842a149a70ec6570ed21dac34e86970f6e1f24330855d0cd9386e13e83949c33195c2d6826f0cde385e2b787c906eb1eec3cb437386ea02441b94e1586160e12709c7c70f89) (q (ReplayFast.packedGroup 6 0x1b4e3d286d28d8f1e9436347338f4a1d0a100c73304011c6639987188e9f1df43a747678f3e3ad239ec7ad0f551c463d687108e631cc439e47498e621d9a39bc7310e911cbe3ba87928e1f1dd439746ff8eea1c3a37bc7750dfd1bd63ba86f48d1b1ed434646eb8f6a1cda36ec7b50db91a2e3d9868a8d531ecc3b946a78f661bda2b7c79b0add0806375820080ef1aa403b46a18d4e01da34fc6a100ed1a5634f8076803b1a5400e46918d220072349c69300391a3e347801c8d1b1a3400e477b8cae1dea1c0c65b07010e1e32d83868707196c1c143858cb60e12330c6550cc1199e32a86668ceb195c33a44e58cb21392270c65909c1139e32c84e68a47143c29145258a1e1492293c50f0a4d1ab602c86ac8f1319743c44f018cba3c0275dc0571d753bfe28b8efe9c37197c70d4ecf8cbe3b3a768c2791da11a0e32e86829d67197475947b98cba1ee2743c05b1d0d39c602d8e709d4314547504e6b80ba39aa742c5c31d09398e32f8e629ab3098c6ac424380b6090a122c05b0489091e02d82468497016c125440580ba1012340c65d0d0119fe32e867e8cfb197433e46858cba1a12124c05b049108ae024822a8733197c1cc420d8a3608321ebc51907ad038e02b80e28a93145c2a440e580ae039206fc05701bd038602b80e081870114061414380b2050a297c5150a5d151e28b85468a8b145c2a245438a2e150a2a0c5170a8108a60248228845b0124116422f809208ba1f4c04b07d10e4632f83908727197c1c943958cbe0e521cbc65f072d389e32a8e268a63145429845338a2a14ca788c0571e213c2e32a8f0a996b012465a4ef98b3a3be2784c59f1e113a7e02d8e9e8ea31d442b74f2385220a3461f468b8d160072778c40b1de13c8630281251e353c7e2c286049e3b352c6ee85051bc13c6e2c2858301663a3a29dc5a50a753c46081845f1e213c6613c810302120b8c72582b49e2f17d42fd86469e2302bc0704f0d80ae016c1714f0b8cb2196c4f84e778c26191a722c6310b6a19be28b866e9c57017425b4e218a36161411682b4991b10ac23c845a948f32341608d968a5b184c715852c8ca3291c3284a538c621854267864a948f13bc2768a448ca3291c2788a528c9f193c2f886509b2b10dc06d80b29b0f191c3248d6782da0dc265ac07f005608b2396c271076a1f1439687331e211c8e32a87228f1b14442d4862b0f19216630682770e4b0edc392478d846e14ea392c5ad0bd319542f447038c1a1644331c6550cc5136e28b8f16804b21dc32a804b1df2136c0128f090e06219440587e90b2218344158e21108609c41d087250f1221fc39187c48f1318b4780472586163c243f483a104e2012c77c88650c1a164432a83b11c891c0e0128f0910ee012c77c8049063221943f483a3042a3c2c012828109b61c0c39285fd1cee1f6a392c703010a0c6404384db004a0dc414087db1cee17dc3244703804a0eec3ed46698f3e1c0a03ccd7519920c7c6db402590ee19540258ef9008e012401285f50a2e180c03c872510ca2014421886b101616443068343068220ac1cd835707660c2c11b862b0cd20d3c38a87bc80f301e404380251d3e145c04180450092201443587251016361c1d3882b06061fa411b8b6314e60a3c5a44725804a145c435880500f2021c74f8085008e012418c882b06e208dc5b28ab9063e2d22012c04b1df2011c03c80230092021c26d8025196a19ac42c8865100a210c405850f0b5a09dc1db824310560f1478b8629061621ac11b8d951ace147c29d87890f1a1eec3cf87250e2e1f141a7839b06ae0cea710c3a91b0f011c02486171c6132d642c887f0c5a3c0477e83c290b3011c024880b0c2e3c32012c04b1df201e4011808704863c5c01288590cd6021418c808706e201e40118243008e01241e28805108620ac43583b7046e32d242cc85910c932d66c38cb5063e359a42cc82b100a21ac11b8079010e008c12180491dee1fa410a8d6888a71b6c0bb4025810a020c26d802510fe18b47598f01038e07ea012c079010e008c1218f1710ee012c77c84db004a21fc32a862d1d663c041d883c309f621944028843105621ac42c8591073e09dc1c485a90c5608dc22946658caa19921c4c2771c410096043808309b63bdc181887f0c5a3acc2d98f010bb2007c0128f1b07123c6278dc047008a007c01281b3071e3c662c6845d08713c5e3178efe9ce716c42ea45e98cc639cc2f447538f3e1d4a722c3810e4739143914f15862e1812789c65b04ee0ecc1c04f118fa23a8a77bc04500923bda787c04700923c3618683a906853c2e1d78d749e13011402482f904f20ad2783c5810bb13c161278b789dcb3b9403b42d385a60b641cc4f0380ee3b9405e4ef784fa3bda780c5b30cfd3596024804b1aca363c28f8d889dff16c42a14efd89f23aca77dc0470096128425f85069df31454309852c9def0eac15c4ef5899e12d23c2c79f0f093bce2d285388d471e9435180769de311fc3c7c78f00ed2a3e03b8a8f042d1e0e3c187ad0f791ade35b87b31ddf1b8c7324eed82be025a5bec2d5048913260f98b7d09911e863af86cf8f661b3a3ccc1690f3117be3dd87a10bdd24667768925073e2462776c3a1074625f2775c9170742255a352c6a500ed3ba60f68b6d96da1b4a773c7610d8b1ed43624ee596c2) (ReplayFast.packedGroup 6 0x47e188811f0685418e7458569070141862d885d2a0bf16cc3dc505d9cfa1dbc3e08666a0b709c41c05059844e168415947758eea1ea282bc16b20ab04340fd50539c263a2a828c31102620cfa827c2bb056e087413f803aa09b384c336504b8c1e0e7c3314f838b423e0a7cbc65f1f2d41261638238a08f03ac0f55045863e085a821c1230c0941061f786c18e6e1b0281fd02b0d2940f6089812aa0770c4c1418396a07304ac1b287210d9540de29b823aa06b00c401c83e9018640ce30c9031843e40be2d0852ea05b057c13383768e0314dc11d83f50e6e1c02815c6cf02712ec6078803d00a2044c35242139762131203ac6eb0d8a01d40388129025e006410983dea0531cdc36c4471879a0f72235c46b08e11bfe35086ff05dd409e2828e0e8e631cc435a501fa03e35127a2c427012a024c7a28378a04b04e400b8238a0471cc43665021834632ea80fc5011b9d407620786a29e77056c79d4493892618126efc0fd1bbd406e36386baa033044c09450178226402280ac2070459404e13182428d6701cc0378075042e1bd436586b3202304ac00880b6a01b01cc0378013002e4032807c6af016d403605b8fbd0251402e08a8128a0131e7c803c6d1200b1b1409450038dea1b2a7fbc09b1fed40065b086b89f8f04ac7e3813a9fff022c2434ffd862200ea7fdc09b01993fde0658ff70d713fe608b817902761b4c36f4ff796c202e27fac0a501fa03827f9ce8b1c4b38941c04e33897212d40a08e329fe309f479883ab061a0c4c15b82b91fdf09a41164fc59d4e3f127f6c61d026a0cfc1a18feb84d608aa7f4c10b1c992a5e07c80ef152d299e01f803d14cd3f9e32f8fe59232263c49b839d13cd377e05280c29bb70f1406e83c69a8f377c6ed85031a8d3f8e2ae8e8a8a431e0c2904bbd977a13fc5da4fe1813e032a633c0f901de319a7efc41717f91cbe5f48b750a6e301a2adc6a10e5e156a7eec15f06f13f6e3138ea30f161e727ecc12500753f5e04583789fab07fc10b4fd3854e08aa7e8cad106422d727e7c2d902020c0a752c60d1d493d561cb8f5507253f362cc86669f9709f41ca4fc982563f1e36286d09f8b16ec2c64fc38e220c927ccc2811f313f0612d87969f7f181c3324fbd8d621b227dbc7971f6d3eee3d084c69f7318843384fb78eca131a5b4cf1f072102ee5b480ba9f6b165c33345678bce159c2704fb3860e0d427d8c27d07560e427d7c7cf0f8219cc338855d1f5b177c3304fab8c3a1812337c5bb0c6e19ba7d4c2150c22148a7d3c39f07113e962d686729f47188c3d14f7f9efe0e127d0c279056d3e7e10a8322877b17041de86849f3b089c1a14f9b87523d5e1868f571f013e661d48e629f030ea47c04f97861a3c7c7314f95826a3daa7c9c5e31df93e46753858c9f1f198434c86709f1b3c7c1cb4f8b8c3638ba2b5c56b09c13e26052803a9f0f16643304f858c5e152270ece1d09c53e0e113852e859708dc1654ec39d860d3a7c0c30d07253dfe2b684e49c4316bc7104f7d8c3a04d42504f7b850a0e527bcc60f0cc93dde07c8eb79d6e07aa7bac6a30d753dce11b8d969ee3181c77e4f6f84ce09220b1c16309413db673a84e49ed7187419f4f6982d20de27b3c76f0f823bf27b2c30d067d3cc61d58f309ec705740a14f618d8a1a7a7afc2271ebb16842994f5b84fa0e427acc30d0c093d5e1cb8f5585020f223c7c78f08f93d2e31086071e953d4e2c8860d0cc13d4613e8e629e9f08741594f4d8c6616e433e4f4b9c3a13842b085670cc21a643364f498d32198a76fcedf0f810e0e3318ebf07053d1e0a184ba9e8b191c30b83709e870f7439880769e831dcc3d34f3f85020ba279ec0ad01bd3cee08d81429e731a5c3d44f3782423cd60af81429e6718242a5863e9e6309f41cb4f2f87520e5a796c26d06e13ca679484e49e571a8437f82f09e5339d43314f278b32198a792c26104a614ea78cc6191c5d3c0e2e087b89dfb165c3304ef39cea1982072c10301c93bc62df87b89dbf1a6c2834eb5885a138273ec42f09c139e609081429cab10b42724e438d421bfc1794e398b2e3a92716c30d07953886137876688d715fc2354e15858a1d9a5bec54b0c791f1e32c8e788f77015477847b5807a3c0a3d9c65f1c850bde17b8f188f5b1454710452d8a2a14b2240c0f909011eae2788e2c8f4b0ed471c453b8a2214ea169c65f05a50e2632d83888f3f014476f479d8a223bca3cdc65d1df91e6602d8b7c8f2709b43cc479182be0dc23c3c3b31cf91dae32b876a8f0309ac72a45218a1e148229cc5110a71086602082188437010410d42178082085a1eec04307b90f7e02183de817700f405d40b7807a02da05cc03d017102f601e80bc8277014409d413d80a204f209cc051027104ae01f812a8193013c06440cd809e0332065c04f0195034602780d0819f013c067423b80a608ea11ec053047908e60298238825f00fc09743e180860f8211fc053047d04b601f812c825300fc094477d8cb638521f8c05507e10fce02a83f287df01541f743f580aa0fd2338c6570ce11dd63dd87808ee71f1c3c347138f8e1c4a348c79d0d211cee3ce873a8dfb1e7437e46f38f3a1bca358c79d0d611d763ce87908e1b1e7438646bd8f3a1af23a2c79d0eb91d0e3ce87448d1f1e9434747398f4a1ce237dc7a50df5))) (q (q (ReplayFast.packedGroup 6 0x3a405c512f879a443a896c1ff047144ae02184110f2d44a62108096a24f027c87450fd807a03e40a490fc9e073c0c05c5125838207ea41ec1d710790aee37481ec85630ac42bc82baa24740a41f95121863204aa88fc50503e5438e0b590e2a23b131c8028760a23707d480886e4a2331674717511782da0de2428c22910a208b288ad1010255444e04e80b8a22318d427a90e0a21f102c1f74ee982923ba409d510d82d607ea1b4c14b04c204e41b4910b8e421b5a859c147200e42ca884c26706e13fde074843f08a23fda883c09b01d2032a882c59d0ba9440e09491018d8a43fe37281ea8f131a1c3c44ff58226435a3f3cff50776422a3f2c7e70fca025a80ec055203900a60108029012d0cde00f8027012d0cb619b832d0c0940465b09010a1fb014475b50fb884e43e60868486a1ef0f4c1f450f5865a08b2879c5bb0a851eee12c804102aa03e43dd50f1829e402a054c0a901561632877c03f03ea1b9437386c50d46002c09450ed88a2032a875c2c7019141ce1319072a1d3113c06546a5807e1a92873c03f02a6105c35243f1879a14dc1f850e5839e3cf2871c045020a025a05dc41101de10fc04d80bb08f9117e22f84670b1943862df8684a1bf181c33143bd89ea0ef2778c4f51de1427608a831f02550a76129909c852b0a542b1829c9f8301040a6805108363f0286ec149022e3ba409c4ee782523b9c26250db82421ab210dc24f03fe086a86cc4cf0c2a128280bc147202d001e3a18797000e0fba86bc1ed1cce04a286ac09f0191434e55c85371589434654085051509433e6038501181543360568e8ea1972c3c2828b0ca17b161485e50c9920223bc1da88eca18f277c862c3b5134d430e1368790a18342845a68b9706422af285fc0eb154d42f615c8fef056d42ee21f80f5017942e60cd81a715ed42de18e8151025542d60a390b3822604e284ec34706c9426684c8bdf08222ff2782d09d1e0a2d72858c3211fa942be0ab814f159542b621385d6a157354c12350a981fa029406f50a781e2429604e80b69fdf145428d8feea147071417450a1a1422afc18d8ab6a1430c7418f8b4ea13f2ecc2828bb6a13b096c12a8b48a137010c0208b52a133106420a8bd2951f07fc5475093a1261a7a84bc0f101f22a0284ac6a30d3e1abc808c6c52021424e362812ea12300fc0218ac2a11f0cd4580508d97fa1414603508b814a038a844d089171e09445bc508984be09545b1508798062ce459e84ff1669300e6018bf50a022fe2601c5050a06300a842cacb0a0a2b1a841c6d502754206046808b06f541fe049809506f541e609d87a1098941d65e080c89f0703c404e80b71e0705f40f64c1588161a7a580c5150a361322557cb0115f60c7c5584a5388c6101246ac51f165923260a4813a917703dc72148af8bf6145c28c84bb0972118420248999826302431d8ba8907b11947fa47ad81060234084810f0f591bfe16086fe903f108c1f447f985fe1752249c0470925193e5a6851f1731156608484868a7f1a9c34a44c984d608b224fc6110a3e0c8a249c11d014e3a3a18bc61b1f050196028806518c5019e46284c480cb01540298c9118f6193c29f849300ca12a4323406580aa324441e83170a3a13240298c7b205a32243278c990a6a019c032863b0ab21d743b29082862f13240298c7b205a32245568aaf00aa3244327853f0926410c64c834518e6127c64a863b103e22ec18d821519161fe41d5860504160c5a24fc05509523242249c0551922014c63d864f193214fc2648aaf155a17dc30a8619205a0d146448c73093e32542498497191e41fc62f4871868a41cc428c5a11c5d193e0298c7b00aa32445578aad0c9e091c105907700aa32440298c7b095232547258c73099218548168c891932127e30c8615210218ec647881f093e0c7c62f464f80a631ec7258c7300aa3244327883d89523252327c05318f6099c6448c99099212fc31d864f103e0c7c18d8c5f1916068483a8c708993014c63d8055192204dc5578aad0c3a294c25784a920ee3254182820b061a1324123824b04ce3c0c64c8c890c7620f442888d5119218a41da8355182a3a8a264c0551922014c63d84a9192a12bc64b8a5308063d3464c84c904ce322431d889911aa13bc45744c980aa324464c861d0952325452984c918e241e44384a5386320154648800b00c62abc556863914a6317c09586cd0e92420e02a8c9100c6019c25484c71929294e30e9077065e294a840c63b0a3e22ea83fc31f0a3e206a83cc05318f6057402a8c91155e2ab483b820b048e41e41bc507789661812438cc890c7621c2264c05519222ab455784b30c0a325483b805318f6002c030806320f23264264863b191240b418c832f18be41f60f986e50d8a04aa264c06100c6019c264507b84ce091a83cc53f0c8d41de02a8c910a0212bc64b507580aa3244030806300ce12bc25481eb192e325437385010ec61312839c203045136061638d808a8f09942a3439186260a0c1c8507180b2015c0f3504da09a1e9a837c1d309f917767a4866c8bb717742b885da9ceb198473a8e7c9e73198479c863ca0db00d412147738ee61eda835c4030c6e12d2770c6a31dc141a621584569ffb09ec13f8ffca0cf3b143e88e8aa0cb09a41814f4181e60bb405b8b610e1514e631e8f410a71) (ReplayFast.packedGroup 6 0xd743059193064a0c8c1a8834f04aa489c3659018a44f07fc9135239873648b4514523788361a8a91ac2790b6e0be41705233875a24da918c5b705c548be73584a0a45b18949164f619ec204aa916c6070f8948ae2768eb4a453037417152278dee1bd411d8513043148862d584f10ce91f1618583b522fe198c3e292208a8718dc2de8542a347468c1c345458b621512912c63707f716c41fd85408f4b16b43d24fb386ba3eca911c27d060548868bf8f488f8b1edc2b48e3b0f8938de13b85648e4716c431b85408bdf1a647a945658e460e022afc5ef0abe159471b8660a43f1c44191521d84da398290dc3fd07ad3f0e7e187bca4330ee4829506784e2419a2b5c2370e4e1c541a741f18f7a1edc3d187690ad507be0f7806b03e1485613b9214a377196c138842b2375485e1ae8db88bdf19542f787a30f921ef47f14ff3876e16b413b8ff2a42b16bc2158794a3ab10bc8ea521396da04f27f1cfe30cc148462a5853aa41f167c15b51c58a224712392c3a104e216643924389873e0e228b2c0ed22c948366f08de50c7636da905c6350c0948262d98684a40f16b47a44f8d8c6e3e3274ec5110b5208dc74e520581ba0b7a8c3c2370a79414e2d68e8a9c6f414c3db49119c6e39f2484c7270f96418a1c4d18707112416488890909e22412757c5b71d5d46562db9194a40706a45e2468189f21a02900c63509f23aaa7e4c113028e3f228ffc4fb21c147f620085409c8339048a451c7a38e04ea8fdc63523df17048f751f989f21a128f7c4f923dd47de1df91e6a3eb07a40d951f38c6a12d28f8c3bf1d9d47be1e08684a3db083c19d4fa38a223e8a8f5c5b7079147a60c183c8a3cf060c7c046178c62185c1868f1f1e5d479637587589e5f0c3479751e388321a8a8f0c28123bf0eec1ca51dd861a46b28edc62f0a8147662fb85fd0c99475e2158766a3ab16bc3b351d380b601742a446fd84721bf436a51d18b2e11162168444a39f080c12251cd97c607b2781c09d01e23c0a7e4cfc90271472e08a812aa0fb04540a7907ca3930ec48884f15806e00e478a51c78d221b522d3c5110b4e1d9a8e2c5a70f29470e13382de8d271bd4349519f861e467a2dcc5b90c66150a8cfc27b233d3e7630d8f9c9f330eec7cc51c18aee175a8dfc6371dfd46f608380c2a377166c3b351b984da0c0a1e9c3d308713d461d38f509faf02347eb51b784da0de28d4c3bb235146d6107852e88030174200803a83cb016402b81e49d433a8412351b39a6e1ab425e51b182be0dea8d7c37906813a462e18e90a35b0a041dd8398a357167c2ec4f4f84f63d3a8d4c2811cc5469e2db82f9234b167c2ea51a38ad23a2a8d0c5910c1a148a7b6c42d1eda3d4a8cfc21d041946761e483c52337060c1868f30a333167c13e82b29d8708dc76191978a961e328cac2790b3e1632794c42d1e513d267a48e8a9f4f412c75f8fa6a0b70c241ce905aa3270d74312863ea1df053c8774fc58a2e3f12719c4f71c653e3632f8f8c96d3197c5b447c7885a1f1a70bc6571c2d44760a9911c800f015400350d7829e435a82ec4eb20b940e60a890388e03103c3804f1f8cbe3c7a833c62920cd1cc62088730a2db106c8b64ee9822e3ba289ec621227946460a481ec976305245d8518f82aa411a8c5c30b231546262dc9188a2cf05448b34ee380b23b8a84ec1512139449e0779126a1d303bc87450ed81de43b21f8c41507e146360a6813aa163093c85847f98b3e1fe287ac14f025111c62068470a08b053481e503784aa40da799c2592089144e3118f328403144c10040e588ca03923f3c0fd0fcd42f613590f4877b18d41de4fd5849e3f523d6c5730f5941d62b990bca0c316748304ffb81d23fea7e9c2691fa5319e07d8c669e4b189c792453b8c4e14ea3cfc1470f3d1e76313879c8f3718d43cd479984ca1e623c3c65b0f0d1c2607682f120ea1c22032c04f00c9422e07e908a9ebf186c7af4e6b883a39aa6acc0491ab1419e1da90670f89462e13883b50701462631985409c2f144470b8ea2a2b70c448ad4ee782a63b9a7d0c2f91f41461e76287c30cc945463169150a30b07e40fb8096a30713c4272518189ca38dc33a517f8aba158c7f94ed784da3b5a8bec3e90066030a8bdc26904511cc607a843f07c21cc405e5179812a023c1538fd30062030a072c1d701c93e2e1148f8b045545de12a851f22eb07fc10c51738c2614ba066c44f01de1abc355873317820fbc00a80cca2e316d42eb916f8aee11ba8b6c26102b21a8a8b5c59f0bad45a602187390d46003c1ee4f3d82023cf2806c5810b1611ca359d00d0d65459e18f812ea2cb0b0486a51638ae2160415951618206038a8afc1090185457630c9136a2b70c3c01d50138406404a8acc46522af040c24351558b2e10b42214ee382ba3b8a8a9c6351e0145463438eb29eb3197c7ac467f8b820f0433f514f861e0c44753514d9e62349c8a5c187030a3a3a8a4c42b0885451e28c85170bf612d48a2c41f08090b9e5e086cf0196004409c42df85ce160416f51438fa219ca8a0ce8f0c2a0f443028313007544fe3df87850a4d44f630385dc8f4b09dc3d2513b8b621502859c113216544e620883cd089a0fba80cc147203144de2ce852e8a6316742985135851208ba899c091011a07ea898c09b2261310e0748c42a263)) (q (ReplayFast.packedGroup 6 0x179c338452d8b3a441473b852d0ba63b1c3244ed38b3e3b4a7cec6210cd93d9e30c852e9ec3133c25c4f298bc619825d3c6890bb50b3e1328209059e090a547c24f151d139e36986fb2049100604d80c8864f050c318904284eb1094025805702023b5a139c3ab0c3507c60a981151ec1046611b8a38814328fc5108327023225b42d784e713220c1c8c5863906e628243038655110221f411389e90c4a24040c1827314561a247b88ba71a2e1efc0f887532376122c2448275191a02847c6427384e60c9a08cc4e713220c1c8c58a090b2e0c9c303822713d218947b3839b0756198c49c87bd0e220c8c1088901030646b41898315023209ce2758a2a8233165c33187b70856195443f888110fa3ca40f8811909123e3404c8273238a28e420087229f1b1a4437081769ecf089c4f489010c370a040c191de89cf2824193822713d20ea47ce84e723522402273c30d075210ac2cb86070caa25b43d189391c42143c28885eb146628e430d8f6709ce05c47c64f9d9412181c3df8efc9ecb389c1d18215243e1ef23d1cfb123d23cc2193c60714123bf43de873d0e221efc3a68a170caa089c4f486250f463d948c589910c820c1c3378a390a26154c7d18a330b3a28842cb8881085a122c30c8e2f0a5e0f641079155088e0c9c07a90e69ecb285c3038efd0f7a1cf43df878306ae18742da874d0c7219bc51c8a210a2628cc2ce8e2f07b2455423a86890ba51e8e3038a091dfa1ef439e822713d218948c0863f13220d5c3c1c3a9026a18747b2477da3421e0c7a944df8826105c8aa44439dca429a113c1730886465c303896d09be089c49c859907423c4c33144df876605cc30383891321089e221817312da0ecc441887f232e181c1be83c5026a0eb41138a330b221df41ab833b041e137c3d191a089bf21fc44182271466152c26f477d82e621fc44182271466110c4b683b306fa0f1418586251d86137e51c85b1075a04d430e83190c72137c3be91b7028a057c3448ccb0f4a33ea3bec33b067e404c2fe8efe89bf167c26f4227875a04d47af82271f3a0f947fe44dd82261a92221c17306fa18e48cb844306e6462c8d184dd075e1a246db44df8d12175226ec6390d12469a221c173110221f48cb86070616196c31c8a2b0d1248648d389390b3209c433187bf0f7a1edc3e089010e9a1cf471d869b0efa288491084df09ba475c25f8f7d07b228242218ff30a0a285c27b8de30352358a910c6070cc61ef47d1905d147219bc50b52198742469c49c5217885a1d9a8d1c39f13213abe32f8eae819b102c06650bd8b3a4882340c6350d013ea62ca8fa8840f081c85e503f80a640fa8a0c05d2281465e0b98a3e844f16841d681351ebe089c15c8f9d07ca02fc8ad45698a9615a42895193829e1a922b5c30b0ad6242273fc2771cfe2422057c0af07a5462e1ae8990a293109c243505b810e0124023808506f20cea71fc0dd1c7d39062158e409fe711e48a44fc78ef2141a789cebf12111d4621587508ee73d4c3b991969c330d744a5490986163c4a3d2c1131f8d17be13b83808abf282c2768a0c82e7157c0b98ecb0bde462c49784ed125917be7f98a288ad31dd4291455f876a05cc2f786251d16157490c8ecb0cd618e418586890abe15a23d1c7830cc1157e2768a290abe27fa2f7c6070c12182c5188317131d15a68d3896082e70ed4312830b02e6462c2b48607125a468c494456982e6181c1da8625061615a43d191a30bde28023d1c1730ad217bc50d4569a45a0e7c30387c90d2e0c5c77e8980870f0f441f442358a860f120b9ca290f4604d450f84ed0f923a4c3e68909076a189432d887502e60d5c19d82351462089c49b8271140e10b475a859b0ad217ac50a87670b4a0d7e3378a36846b13b41858625076a1f2c38a91c70f9e1a6c39e87cd0f0a2424304835e82e71f2450f87a3026a21d431c866b0d1213b41858625076a1f2c38a91c71d261cf41be8351046a05cc1e2896b140e332c3d28eb5022605d42f184891c3108d63e48e930f961cf432085e31d6a281a0b9c7cb0e2a0ed41858625069e08c41a887c9143e21d427691c71c463a4c2618a07070e3ad40ba8173091204ec368868d0a8608d451b47a38c7219ac3448a1f09da0ed41b99217131e19ac1be83c70f92388c3e5873d0e2a1c441da86250616196c1ae860b20b6374c5d387a303a612242458d1702ea464a851c1c72145485e31c8373242e263a8f6c5b508d941a60788eb68a4b11e4834435f826a0d5c8f691d706be12fc29283d91ef9464e31291c706ba464c1a8834f0c82053409d82550dae1b443628129064e010470c9226a44316c42eb51d78c4a18f4320835f8c76142428380f908320d7a7f1c7a90f4e1a5c7098fe29f2316d47c84f8f89da3e3a83cc14d20f11a4e02086930435471e029805106a946ee2cb91d6a347165c2afcf8f1dfa157c26e87b71c2638ec8d1518b874248b2835c4f720d5460630591929c3318941a783510c8208cc0a691c686bf0d841af8eb6922310b470c456d89de1dea2b4c5ab244215a48c587cc8ad348842788910870f0e1c2b4856d2301462e2f591ba8a4718242c9852292130e6c916918b121248ca914c5c3245148ce919898ea3170e6c91c922d23163b143e88ecb1fe713b450f490987360ed4185862512121cf438a87111fe6) (ReplayFast.packedGroup 6 0x146c1a58ae1122a2b9c048815b045a428248ac1330bf617d45df8537175e12a40a0864d12292b9e0a181cb037e07545818b25154203ac86a88d99782214e37181ea904f016402d90d28ffb04cc28a8ae7227e32d441390c111b20e8c1cf87fd10a544fe5738b6ba29a28fa573c1330c0617d409a833e94c32b6c579853715cd046628b851b057a092c53083c502322daa530c2bd0a2e046428b851b057a092c5b583c9227e0e6c30187a30a2e28e42d4851514660af428d824b14c224e41378a3f248e28842168a08a27f1614301851b0a320e5c0c58189110621fc01d50d395c20d2c5b34761812602541bc472f812602541b844cb8e5e132c3b086c50256434c5684fdfa58a2f9245ad29f166104ce099848d026622d478b92a125520de245ac1330a2a146445a8b55883a0fa2462c8c5083610645fa48c59fbe301a45ad27325821cbc5aa840d00aa1a2431c92c1227e3c14099857b0c0615cc96485d7258a09b496580930936395c0d4929f02ae141407c84cb116a2312965c5150a320fa2964c5150a32207a962cbfd0a6e2dca94fcb1b0a6e2d025aac1330a2a146494f81330a2a14641f4913f16aa01049608b7100a62fbc20d8f050266180c049842306e22f9418c849b1cae2b140d8819d14fe2c2c07a81f0a4e34b14609513f841e04cc1ec9271147e233e2c8860d227e3d4a099c8cf02664b1e1988b00826714540998a329183105420d8bd68267233c09988c106670594199526982da19141bc4133a4d24b049458517026649bc29b8a38826715ec2b9826d0bae021c03f8095119e145c28c88c1080a118c09952c18a2e146c83d48c1918217d496184a0a52f10145e8526f97a2147c5aa48c1919e15cc2bd85d524da174c087826d0bf63d1428a92bd02da4adc46048cfa4d2161430185150ae64b040b2908f119e0dc4136819705660e5c94b8bad24de2d3a467c8cf1ef94b0695e88cf8af615cc96088cf084e174a467c16d24d215ec2b985170a36146496085d30baa09b408791b7048e00a419b8025007644a446792c596f614dc5f852c182da180c2fa864506e60de413592c0a4d3304c93492c38c8a1a22960c49106854afe95991aca4d34afc2c2857304d609b45ae8b8f24d22efc159828d127149a62fa9268a57f17d425081651efa0dc295ec5f509414aee3228372a573147c5ac52b798262f8428f8b5ea56b23545a052b38312062c74752b1814228f208cc11912d91ff62c286030ae60e5c0c987fca50f16143019286823304644d852af82be00a479a52ad83863932955c9e9076626c2954c5150a3217d4049816507d21282953c5150a3649aa952cb1d051a2c92951ca3f234627a2950c5150a324a7e04a83e8a53b29e45d6843f17651ffe5368b1d051e2c5a3fec2b90ffe1ff48a5529b84560cc415b5299817e0ae28a6c99110fe15ec2c186030ae6468c1d189e9229a24e294bc919147d4a561cc83aea527096412e8b4aa52317ec2fa864ca51f2d2c28f8b82a51b042c93d528b9692147c5b75289a2960e62943d14b072d235646a8b16833f067c0c78f1aa13f427c59252858b0a15cc15a82f905fe3a7a941c1571dc14a06184839f064549fe04480810bf6180c2ff85f503460644790527d842a24e293dc1bf03f549e65af8ba9063e2b4a93bc1af067949d62fd86030bfe17d40df81b91e4149ce28b8a38a4e314545194133832a04cc0d58f1aa4df147c519526d8a2a146c152926b84d208aa221cb2d14fa2c24078814f088549a60d784a0a4cf2d545f7851f17a1433609090cca4cb0c1c1a752638af216042ea4f978c3a3e5a930c0f124bf053c0f5525d821646e276dc4271db545be2b8916ea4b73f0c3315259899e191a199c33306e1495e64984551bfd49567058e03089e325a929c6352495494627584791f8f3f1c927ce930d2e3e4c75a4b7d8c462df27cec5ab1f3911762da857708ba174a06ace9101a949364d783b312d5492e02c805d097946ce2fe91b2a2530174894505d8cb241742f591d49c2f0e8413883b70b5a17923c5c5a504e2166c70b453b9d461e2c29d52498c4e19d22b5c62b0ad5491e28785911d361c0a922c7b70ccd48b691687b69c4b1efc2f4c7851f5117962f492450bca3892922ce8b0bbe17a2831c62920c5490e2878593085615ba920c61d2026090c133833ca47f0c4c1418398a30718741a1833f04d63da270ac42f23050b261648e14a35f029c01d51978c3a012402383409e5f060c797468f8c3a021c0248047010a46ba031c6c70d1e018c0954a8f80a62a3a75fc767232d323675f87028ea3143c2c98751191948f61d089389f43167c7d052158cb6485291dc5d30baa043c24340a1814226c2919cda90a3e35ba3cec54b0f3948461db923293e31efc3de8e810e7a48441a38512937726ec0b989ea938b27c40b989c48a73152c29c523989de27aa919c3b9133548b67098ea89e930ee47a4522782e6278a910c29b01e60a5a8d0c2592341487e1fe84688a7f14fc11f5219876e19ca8efc27723a9475e278877aa3531bcc38f51978f7e3d4a8c5c115222b053c88a502587fe15023e2c6290f893ff61fe84bc88a7114c36146138b5613c4336452d8c2616cc316852c9f5f18c43264fa383461282779c5970bce177c7798eb49d8f3a347d786710ede179c91547778ef21ddc7498e132456)))) (q (q (ReplayFast.packedGroup 6 0xfc2fd8bdf11820e0c34287090d3e039c07b80ed165a2a8c38dc1bd03f51c260a992c317ad0e0e37c86b9095e03945e88aa3206e03b400983828d4f2f84136815f16de014c01f8bab17be0dc4934825517ae054c34f83670ba22f4a1b3c6030a2a146c2fa80f901ea2cb453e8fd31ca504ce02982550d3d0016085800506960d1c5728af3178d0016002813317be18ec5eb816b0e123b240a28ae51f92068c5614145837e06f45e3835b154504ce0998bdf16a607fc12983570bf617d441381450c9a1c241b3871b0d9e1a9c11e853717a212a409e8ae4828b2d4c1ab86030a2a17d44e6814505fe248c10a897703420cf2413c13316a607fc0858005057a094c18182890e120d9c8d48216828b2d4c1ab86030bea2b0c1a0831f12ed04ce12980530a2a146c7e98fef14fa0c641b3871f17c200f42e88bd3213203d43cb400597c22a84002814502aa052c5968ae500b2046c09981bd1d9100165ef88270a2a145c4d489ab0a961744002482796ce2a84023825300a6160c2c285150a360d2c1a38ae5178e016408d8f3b1d1e209c0ea81cb01662cb45518b091fa605545d790d521363dd2002cbd306ae180c28a851b0bea235418c800501f203d45968a7d1fa6069419e4b6797c2174484c4aa186ae2b9c550834b15ca2eac5b34baf81d603c45518a7d03aa0b6405280e701bd2d9e5b38b2d06ae2b9c5508347178e2b0c5a9831f0c0617d41a081512122094c02985150a2e252c4c4898b05b22a8c07587970e3e0dac2a58bde97572f7c460c8c1081e2dae2548bd096cf0d5c5738aa1068e2f1c1a58ae502162bce0ae927a95cf180c2fa926d067e3fba550cac302a2094c5a981ff063e08e4353871b06c923561298fef16a607fc11c86a70e362354596870915422b0c0a8836495433fbc46a8a6183462cb246acbd301f205545a981ff2136094c02982390d4e426434a470986323fbc5a9831f0e110016129805306ce1c6c38f86a70472001443ed0990f2d209e1a5834715ca2f1c412c15d037e050a384c31b158606845d6464f834a2eb2324c1a714f9153e0a7812a8a9b4a9c14480b689270604747435b8a2e146c15e82c706b50e0e28b851b019243ac15e835b84962dba17bc9310a9a390a14ac0eb01ee2a720cfc5850ae64a62099c047033d046656e811b157503664808295023203641d8857b0b0a25b417b813306b3015c02d82e885ef15ec2c285171c963fbc170413382322dac4d880d90b0a14542b985170a3604cc1a382f7169e2d9c855849285ef046417b829512da16142b983af05f23b62099c515146604645b582f7052a03641d8896d02662e5c1d782f90af6161428a85170a3614641708247012a2e941f4864e85ef03641d885850c063a2214ac9b101b20ec42c28603076624044f4888310fe0a5208cc9b101b20ec409985850c06465c08c83b3120227a44418295a5660e6208cc96d01b20ec42bd85850a2e046472582e105f24a9a08cc1330c0617d493b834081b326c4958811912da03641ac854f070621fc17b8517147214545198a3f1102220c19c926d05d60e6c09985fb0c0617d438187bf0cd2174417c82fb05fa193478289390c92153438483411322124c8a58aaf169a2d5c55b829506b6045407a86a48e13059c24a8f3b22524a2c327834b14c1192609986030a2a17d45d28b5d16f2124c1a583411e762bca2a7c515146628fc06c8359073627a418587030f6e38ec1c0827105f224e21c1c5fb0bea04cc32443398a2e146c132824685ef235402d857b0b0a0eec76e88d481b3209c19c854f147e0d641cd81190af6161428a85170a3628cc4f485910c1a0c2c06c82e3048e09345c78aab0e120e0a06cc359104e153c301813305ee20944c8887d06722f2c1e385850af63c3428d851901b204c401d48d58c064afa19cc3390a9f0bdc1ac83a913210ce6301813305ee20944138359023217ec28a85f513220ce443e8a3325622a84326854f11a92a8609985fb0a2a17d451992b1251e125432648d5892a068446a4825a32e209243ec1330c0617d419c83408a9f03dc12f81330bf6180c28a85170bea264451c8a33256221f4440887f0672153432683411e5612540aa864e867316142bd8f0d0c06145c28d85191c960ce417182e1078e03640ea81cf1fb10bde51f854f06b20e6c28a82f707562b9a2a7c82715420c6495885fb026617d432685850af63c341ac81190c06145428b851b147228cc43e888110fe27a42a7854d0756452c1178493235a2d345a5835b1e56039c07b84d903f62c5a573ca33127238943814ae1808e146c28c80ad023a00ea550c37d05ef0c641ac83af104e04cc2fd857b0b0a15cc28b85f5256219342eb82f7084e2a8472582e305c2376c2434aa18b0a15cc76c4915861615961388564904f04644b647fd83aa04921acc11924e61ff41ac8baa8927264493e8a3286b304cc5cb88270c0617d42498ae106b2465c19f8f3b023606fc0ea8e8f164a2a8404c8155104703ac46c80c886b30d644c8449386b204cc5cb86030a2a145c28d85f500a20d2c0a58b67048e092c16e8e491c9609345508b81067a2efc076882313321534795435982662e5c41385170a360d6448a8b6704960b747248e4b15422e045a790c10e122c0c2498a79051e026c7a04709813e1c2248ac133172e0d741ad83190a2a) (q (ReplayFast.packedGroup 6 0x42740958b0902220d6c866400581ae2e640a880e701f603bc07a80f917062a8c53e8b2d000a02940de8b6f05ae037a17bc1a505c20bda2a6c26506cf0b5c74f42f7807e06945e982ed01ae2e640a8879700a62dbc06b8b990a2a0bdc1a28b53063e203217bc1270c06145c2fa8e4b06810bb620b840b16d62f5a0d2c0d71732054409386030a2e17d41768b09022a069418c834102562b9c3618b8317820bdc5518e4b22ca2dba17bc10305da2c2408a80d7173205440d2831902561b2c39081270c0617d41a082f70a2e40e47258b6f053a0d2c5e38ae506ce2bcc596436785da2c2408a80d71732069418c81270c0617d41a0815102561b143728ae70a9d06961768b09022a035c5cc815106ce04ac36286e5034a2cb42a6854f970603dc0f541a581ae2e640a881a5000a0ce45b741a58a9e2d4c1768b09022a035c5cc815106ce04ac36486b11706069453e828f088506965c1854f16a60bb4584811501ae2e640a8836702561b2c39082f7034a1ff4146864e8ffb145428b891d123e1ff45ef41a58a9e16142b981a505651ff606b8b9902a2152c1b5454f821a0bb4584811501ae2e640a8836702561b2c39081270a2a146c573822d068a2e0c0488b6f1cb60d2c1a38ae524f62f1a221c09d01e602da1b3c2ed1612035c5cc82f702a2049c01f85fb0c0617fc28a85170a3614642fa831f063a2d4c5d6804915ce08b465a822f068a0ab45c1809517be0a245b78a7d01e6014c85286af0d4640744608bd114a63c82176c2ed03222cb2176c0d71732054409382ed01ee03c40758b8314fa2a8c57380450332015c86690c10f4a2b92176c0d71732054417681ea85ef09845ef42ed81ae2e6437386e90e1a05145a982ed06320bda176c0d71732049c5738b8304ba054401f85150a2e146c28c822f068a08b45ef828916de025480e82ed17a20b04202846315450bde06b8b990dca1b140a8812e828b1b94362916681af05142a78b2d029e035c01f8bdf1706097c07b84430b0a14542b985170336067453e82b706ce0bdc49946f9833a2eb2324c09b016d153e0c880d6828b15340a2435b810a07240a1412d85b2439206bc35b01ae2c2408a86c502590d6e1ad8b2d06322c045a9832103522eb22a6c5d117c1110e02992c116dd0d6e58480d70d8a43c20a2c127007e180c28d851921324b045b7805305c20d6c5c18251028a2cb40a7854d178e153c15e82c11546015c3248443008a03f4052803b0ffa037a221c649028a4b045b7835b170609440299099007e29f41b384428c930d6c5c192c116de00fc02980d705c209440a28b2d029e42642a68bc70a9e0b045518057057a1b1428d851921ca02b4041803b022243d22a7d0991e5515361288053057e3caa0a2c35b1706035c1708b610c920d9c852814486cf145428d8289051e3fac5a9435b81ae393c9608b6f05c22d841b38aa30a9e29f404d854d165a02dc14492a706b62d4a2a6c3671546153c53e809b01ae4b045b782e100a642645e98b61007e053c2a68b532262093c35186e70d76032c23c81ec8a9f0d9c551826d25822dbc1708053213200fc28a851b1fa6041c5a9824f0a9e0aa40cc830316120af404f81a5165a053c35186bb0191153e28d85151fa62d4c06b86c5175a0c840cd81a716122cb41c1c1150a9d0d9e06b82e10d8a015c1c18b5306ce2cb40a786f9008a0294747811103622eb4384c32102551be601f92c116de0b841c18b53049e42640298367165a053c35186e71cca29f21c1c05704da035c5b085150a360124580822b1fa60c641448a7d202242940a38b09219a2b921b3c0d71c9e4b045b78b53034e29f41adc1a9175a0a4c85842e197a603d407c8a7d034e2cb206bd2c101ad05160c88b0881af035c57286d10f3d035e35c815f05c22f1c0a280d717060d6c1b38a7d0e122a8c0ea82d901be00bc0a143678d720b845e3814501ae2e0c1c1840704da057c1b88b6f00a61be401f85150a363f4c5a981ff049e08ec5ef853717a2108420f8bd717a6054c1b3869e8e131ae40a286a781d210021c1c35b04da057c02c92af012e06fc0ea8045165a2a8c53e8baf08010d6e28b8519011e0404087810715462f4c53e8ffb0892113c94b40d785c22f1c0af8b6f00a600fc2bd85850a2e1464175825106b60b8c0ea86a70706023c06b80ff020610145968bd317a2053c60a438382be0b845e385850af60bac1ad82e303aa1a9c5b7825100a600fc3848b2d029e0e0a384c15f05c22f1c2c2857b05d60d6c17181d503f51a9e07380f703f62cb21adc2e1178e0d6c07380f301ee03b453e8b2d154602940df80de86b72dbc12882e1178e057c029803f06b62eac34f814f24f62cb21c1cbab0d3d0d6e0af808d06f22dbc1708bc7007e15ec5ef88c10266053c0a98b2d17ae06fc32283c9094e1ee20a2c2e1178e057c5b78053007e0af40a28b8304a20b0455181d5028600bc06f80e701fe040c596814f21321a7a0a2c2e1178e1ae41368791063205141ad867917c10d6e13691511fb9051615e80d9079205140ea81d903962cb45518bdb16122ebc7f084ef20f90b860af8b6f07620b841ad82bf15462e0c080838301b209b415e83b123720dc47a8921087071e248db42e196de1c2c3538b8304a20b845e980fb05e10b865f08b6f0d4e2e0c128857b0b0a0ec4170815f00a6) (ReplayFast.packedGroup 6 0x4b244918919015a03c401e8217118a23545cd80551dc1248e48c85fb0bea19340028923124e126c5654923923202b42fd85f50c9a085c00292c9118a235449189278c76289a491c92717d124660568217000a4b244628c03211a24648428923174209844938be9095e2ec4576492784c202b4078803d0a2a146c02a901d0d3e1abc36290f5025e459c008831916b244d405b4923815a0014964908d1232421460180f1007a085c4628505173a18ec130892317ca01547db4923815a12bc5d88ae89233126c002436784be095c12e8b5d211e2e92198ca71211e29da17bc05905ed0b4e07b80f114e90aa602a805316e109d648c8a28842f055c0f8c155174106661268e9f1e0905fe07c90be815b02b4002848d02fe4b2c049841d01fe17ec0fd81bd097505fe05680050096160c2c28191034e4b2c0598081011e024c93f8e8f028207ea06bc11720f102b600280d7152a4b2424d8b41166a1064559817f14da03d446780ad02a2054c5908275167102b60f88b170a9a2c6c0298b4104b60104025869f0d8a02b48058af6815b153458d810100ae146c28c80ad219a00ec56b8111207e0d340968b2882ff2acc0bf8153091a2ce20bfc0570a32146c02580a5007604445598b35168207c458b825b0c060cc407d8b1d0a9a2c6c0ff817f05b2066486682d3055204ac36486f3042e0a246ef42a995662c5c18c8321164a0aa41d7419996522c5c2a68b1b02222acc3018ad7024a0d340cc902b164a1b0c384417f80ae146428d804b014a00ec07e860301be05040bf812486630cc402b85190a36012c052803b02222acc5a08b35083207c458b825b0d490cc628a851900aa2d5459841f183e24b24467849b15cd07c65a092c9166a106428a851b0a3209ac580908f04560c641988ab3007e123459c815306ce3f4c1f48b1d083a42e407d825f166201540f84367807e0a2420c85850ae629b415b80f5202204cc1b38b1a904f1ac43b244938ae615ec2e9435b8bf607ec0e281bd0979035e0028493104e00144918517089239ac06b835b018a145428c81a707d249fc04780932249248e9648004923f0ed406c491d875a08aa48dc1470f4923060bf81fa90fb11242778904904f145c2248e6b1662113c4604493800a21f424988d51661124e00292c9104d05fe0bf8492904f00140d181a7104d2256525893f074227b2413c0c511aa2b142c1857b08da2254077804f0096145428c8a7f01360fa40408095084a2fa40a9819103523c6c58592870222402c41386c905121ac405b48d58a2a14645aa48958a2a14645aa8be490fb001443e88c103464b242c183eb0af6031423685850a2e22545e488cf06723f7c5b982e9058e25ba44acac70b0615ec062846d0c06145c28d85f5119e1e647ef8895173a2b9c5ab8341063e264a44ac517112a042c02581a724ea3932467c57b0ae6175a26ec14709b91afe37b86be91834b2459a487d90fa001423a858307d615ec062846d0a2a145c28d851907d2025446088cf1491230628a8519000a11d42c183eb0af60314236887d07d2025424d8ab3091a2d0459c80ef009e145c28d88c1149e233e12388b49183054c01f840b119e096c873807700321cdc887487d800a160c1f5857b018a11d423680ef009e012c2c286030a2a15cc28d8519034e12340c881a9034602cc1cb83e90102024c04a927f0076044441382b702823b22413c6030a2a145c28d822b1fda209c43e8b5921ce091c782487d90a62edc5df825b21cd209e5328abf156e0a4c4138941073e249a429c321104f25fc4ca83a112351ff6369918c86b72fe42278bea834b0164090835a81af114422a8be4802f400405b4005800a2b0c02380d7034a1c8400b815b0236065c0d68f1b03ae050a390c5fb00b2017425d46ff822e04ea37cc4f50d11005e57280051586065c0d180171611193e1a68800802f005c596454f80ae3e2219fc6cf10a5005e0a48005158606bc0d68bad14fa03c400b90a716c243fa17bc11b1d1d0bb61bf89de85c3075c25d40d7800a2b0c24880d717b600145618bd70a02298206bc005158606945eb8197035e068c0d68b09175a2cb453e815701ad0b5e02b8ae0834b00142488ac281af3e0c00bc28905260a445a992a71705001600280d71732049c12e825917062b9c5a94005834a035c5cc8151000a2b9408982d714fa0bb409582e1002d0bb606b8b990a2a146c18c831f063a2d4c5d682ad045d0b5e0028ae5022606945e980d717320544093857b0ae603d400b812b063e2d4c57385d6802f014406b8b9902a200fc43e86c8800b06945e980d71732054401f805905da0bdc364800505ae2a8c027869f1c9e0cfc5a9831f213a04ac5848111002e085c1ad8a7d05261be21adc51b0a3201148d7433f834a2f4c00282ed01ae2e640a882d715460bdc36481270c0617d41ad8319067e04ac08a819d16110d6e06b812715ce2e0c0278b9902a200fc28a851b068a08bc5b782890dfd0b5e0d28bd3000a0bdc36482ed00b2035c5cc8151007e145428d82d717060d6c5a98049219a2c2408a812b06320c741a2822f175a2dbc5ef8289055a04cc53e8b6108850d6e17b86c905ae2e0c0d28bd3000a0bb402c80d71732054401f831f213a04ac584800b002e433434f80451c9e29f4147821685af016406b8b9902a2049c5738b53063e))) (q (q (ReplayFast.packedGroup 6 0x3ac531854d14e6425c545811914fe14dc02b80030bf6161430185150a2e29ac00e804702b6026453c839713c60dfc53d82d903aa039425a8edb04d2244c06fc51f14e1026603680f1005203ac531854d14e6425c545811914fe14dc00185150a2e49b4538851f14590076078806d14d600a40758a630a9a29cc84b8a8b023229fc29b80e7000617ec2bd85850c06145428b91f524da29c428f801d099629ec1cc89e31226075c342891f1395007603680f1005203ac531854d14e629c40ff8003212e2a2c5328115023229fc29b83cd00c201bc0218099003a1cdc1f9406d805203e400185150a363f4c06f8b5700da147c5fe406d81f2146c01485151fa6037c5ab817f0a9a2dcc02b8045014a3a3c08881b1176601ac14e8bc900da1bb437986c904322ba417b8709158d0866035834d205501b60ff806d01ce086414480c2853b00a414e826d01f2146c28a8fd301be2d5c0bf854d16e607fc02b8045014a3a3c088806b00da039c2658fcf15d20a2410c86ed0d9e04ea14ec0df01f200a40bf854d16e606c45d9851b0a2a3f4c5ab806b00da180c28b85f5173a0cf418d89970436393c38e8365053a08dc5e482d91299037e01480eb01be1744556411988c605d206fc19b00ae01140528e8f01be046211fc9e3076a26aa0bac5170a32451206fc0a501be00a475d8057008a050474740df8052037c2e88c1281bf146c01485151fa60294169844908ca118c07380df0a9a000c2fd857b0b0a180c28b8afd15f62b5458583f103fe132c29b87470d0a0e6458389e30dee03641db903681bf146c01485151fa6029402b80451d1e0444169844908ca118c19886030bf6153403680e700060f642bd85850a2e04642658685073205d406c80df057a1a34945851f24de0fc45a885370e8e278c37b83b5047d1a3628a890b09da243a265c1d505b2037a08cc603023105d606e80290892119423186030bf615ec2c28685073203640ba85d117e105d602b8045014a3a3c08880290a9a146c28a8fd300c205d42e88b7a82eb000c1e685170a6e0fc44f1874102ea2d441db83b512a905d600180430a2a145c0ff851f0d1a05d452a43318c0600a42a680610006010c2c285150a2e2ddc5ad8b1115de2fac60581ff079a147c29b83f1122629543a081d50d1a0e640ba89f685a7029402b80451d1e180c09b8118852b0f341f741a58dfa04e2014c0f701f2039c301829505a62e1c02b80a5008a3a3c0148137033604660d681248053015c02280a51d1e046456e81a515fe00a487886c50dca07ba014cadd107a2e340d28aff00ae01140528e8f0232000c2c285730a022e2c2138161095200a45c284871bbe2e3c22481b11aa62d8c87883f1042f1d0c3644005849a097c130825b09962dfa001c005091a000a0fac0f121e23ef488940ad822a435a03bc40b0f2d006620787968007085c0018019180e09549608b748033000c10b81f50006006412a8077042e001496480ad109a2dcc2828330909b4b0410b44cb8b0a14542b9851b16964a6c580433180e201b412685150a364b0455c8a731e0a2c0411583190512446a00cc077000601c4036824d042e001496480ad0a2a146c8468ad100322c04115831905120cc488d8a8a825b04040964331842e000c0fac0190a2a146c7e992c1211101de0018217211e00669608f048007001424d800311aa2fa400c80ad000a4b245fa80f9180e42bc565803f203a07d200cc003000a4b2446280ad1806132c5428019095e126c5768bb12109006610b835709960cc40018a85000a4b24462892317d202b400292c917ea03e424d90af210a1a7c03b8b610e6e1a940088019017211e488744cb815a0014964800317ea03e410b88c50a2a146424d90af210a0fa420e8923127e066c8654003842e001496480ad0c06145428d85190bea000c28284cb01ee425c5c3849b1fa606c41f483430e5d132e05680030a0a085c00292c9118a23544918157099600fc34f80770d8a1cdc3a4893f098e432c31c884d03362a02426cbe521ea2ec4097801915d20c641f9902d1fbd132e0568003000a4b2424d90848007085c00292c9118a235449180ad02ae0d5c493800306623b82001c0052592231446a89270a2a14641f480810936085c48c80ad02ae012c28b81b1250e43bc55f8977000622c442688a911560e7c2a592c1099525de4919282924f001496480ad0a2e03e407b817f170e15347ef8a2483eb1b9c0fa80ac866300fc020803d06622992491d2c10551235646a80049233001428a851916aa2fbc02a80ad000a4b245fe80f9211a055c462849b15a200fc0334217800a4b2446280ad0a2a146410b89231232301c5fe908d01f2126c56883e9007e10744938bee9233001449180ad042e4b2446285150a32126c48c8ba1173a2af428280f9007e0fa420e8b9b124f01540334919800a126c49189190bf617d432680ad042e4b24462892712ee2fd45658a8501f2066c3528115161d25de31d8a270a0a4214540819b219625be08a911c924f001428a85190bea0fa420e92c90bf61934056805517d2249c5f2493f822a1a92493c63b0a0a289a491c5850a2a15cc28b851b049a248c12f826104b609545bf8b4d16ca08ac93690aa9247093428b851b174a094c1238b789233246405680f1000a4b244628923093643bc5684923800a) (ReplayFast.packedGroup 6 0xdec43782d910ca0e9c0108023010e0c6c1bb886a863700844028023010e14d4122831a874f00844028023010e18cc122886b063720ac1ae831a86ef090c77f43318c2a009443f80870d0e18b46c3431b846e359214dcda5188a0a4c6b7404b8c223e7a012c87705b20c6c01287e900960a6c1bb8e270f6e384c754883685370a6c1d1880a853709bc2d688550cae1c0c92387bf085a1e1414d843d1c3e205214dc7030f7e19a442a826f0b2e0a6c10a880a80970084402802510aa0b6416b85970b5a012c3f9884f04de0e84200404b804a215416b87e90c1a143c2cb8725105218a41dc89111095009602380490662187401283a71c610096198859f004a210c0258f5f10aa165c010886510b22012012c61d008e0124025839b0676416c012864509410cc642a8597093e0c6c1988fa710150cc61988842893f008424f83b71009127e2cf8021093e3bdc401449f877220aa230c5b123b510061db85e4870f0e842f2437785b22062198c59f1ded0c6e010880485af187478742d3860e0b5a10cc05109b902263068efc80430084041c04b008e4362010c021070e0d6c169882f02e6211c198881111120c1c1ae86091eca3c243f6402186b60e1c200854b0106008433782d30662489c41c40218042020c0448f09102a0e1c1ad84011ee21ef4388854b0c1219bc3fa8839042a0e8c0bfc35d060e0c8a044c021114d020e1ad83870802217c0418089090e0864784817e84330e1c42f802105a6229c7b887b71c260c6c418833102e621220bfc2d3010a012404384cb04321fec44d821508f20ddc0bf8d7084330b4c7b887bf0f7a1edc3c287111c260c6c23083a31c3e20c410c8307093d132e409882106361a647b844019e1200841c3835b05a61fc4419817310960cc440a8fa90eea4602198c30d0d1d0086169833100421004448402186b60e1c1988021097e18241698621099618f43d486971dfa22ca265c54b0cde22b2010c60905a6011c0258401112222cc77e87b71c2612842f88021115a3a8c4f8883480430214010840320d63d1a200ce9911650cc643b82d309da3a647468ebd06621004230cf090fdd0cc61ad82d309da3db40b88593070e18843048f8f07623d2c2f68e9908c21f84198884902e620c2198c3871ee21ef438887bf0f0a0d6c1698281235a0e542fb830d07360cc44098219093e387a230c2d309da3a3475e84018cde21aa1c3c35b05a6289c44288d11ea61edc709838708f2225c45184ed1d7a19bc463438785a619ac34482d306b6289c46888851ea61edc3b487bf0f0a18342c9804700920e1c2938cb307b6228c27684e312de3f1a1c3c2d306b6289c78487f711a23d4c3e0869b042a207430e88a309da3bea1adc2d910c90cc631080470096181c7b887bd0e7a18f425f84a0863713bc7ce42f78b56177216cc049009614c216bc50f17e50b4e43f91fb0fb50a760aa8cbe843320c444b835d102505fe41f882106ba23420bac5990ac9058e04d80e9002e1002031c6090a71018602d80570b1615fc174405f86fe05da007c41d070d002e02f800f001a002c00480610642018c80740df83120c548d640d99e66400c84e40299d1a19b200fc01d003e00a40d38ad6808b11840ba4029803e06b400f819b003e0074035800307b2180c28a851b024a00a40228ab3152a044c0768b1d1fa60ce458b92b5163606c459283210256400c10d4045834e007a014c0450a3614642a7401f8052007c04c40d5834601ba04cc5fb013212ea037c00307b24af2014c01f005203a407a801d01ce000c1ec85f5166a2a9c0b185fb03f6071425c401f805203cc07480f5003a039c2c1860300de2cd45538b8702d6015c00f80df0946108406c826d1dae39840fd80491cae03541d6837081b3037c01480f500de128c5fc801f01e62e1c0748aa70a9a2dcc5748b9d069603d400e8b3502d603a4553806b01ce17ec0fd81c3036e04f45e491ff161a1b4406c8117013a3fe436e84ed218a05da06fc01f005203a407a806f154e007459a816b01e62e1c2bd858308d20714764401f80de00a407a80f3170e03a4553801d166a05ac07385fb003e10840fd81c50979007e2a68b7300ae05ac57480030a2a145c28c8405003e3b5c04b8b9d04d20d2c5ab8bfd1fbe147c4e5401f8bf615ec2c2801f01c6038485184bc80df037c87d800302fe00a407980e9153a04645c283cd15ba01bc22483ef0e821b1480c8491157505fe01480e901ce037c0bf81191556109c02e8a93053a2a7c19c8a9b069608640b585fb0c0617fc2fa88c103463c8210cc0030a2a012410c8836853b05ac03580e704da398454887a506320dc20bfc17f06720b4c5558aa50a6e2a6a0bfc427067205fc14e82d382d60d6a14ec0030a2a145c5498aab15362a7c1a5883b139620e428f89e104d22a620bfc4270ba205fc55642198a3e2a620bfc26d0ae6015c76b80251ed1037e01480f3003a2c742e88b448133107c457406d85120af41814029803a29b40d18a6514d2044c0359008803b01bc00180f101d600a4036909714c615345458a73023229fc1e68537003a29a404c8a6b022e0fcc81488c88133000c08c8a7f079a0b5c53291230f3d0076078806d0052425c54580eb14c61534539811914fe14dc04c8057219a007204cc0030a2a145c02480df116d007603680f10052)) (q (ReplayFast.packedGroup 6 0x145c09185f10bf214c46984123806a39c412384af0a8103360918121006a18440df815d251a07ec08289a9019a098412e8db10cf236d2066c24d048e145c4cf824305ba0af40d480cd1b3e097c6e840cd8cf212bc6d18dc51a2e32246268db7019a110a4d4c3c703523d524cfc1bf10b2197c32e83c68c23057494681bf0246093402c899f06f21fb43c886310c3a184472e83c70786202c2c282e2933f0574946899685ab209416a4997932e267c12f82511b1d267e4cb8d7f04aa36824cbc25304c209746c142d589fe14144c981d9095e3cd44cb8d3105aa39248c483c8932f076479a8995932a09541308d28932b34bc1298d429327264c69682551ac1264e6b0825b04be349469a82031cd125fe81184028e1f09848f146cb84ca090a1d2d1cb06fe1b2c38783a486cb051c1a4804722160d924bbcf7b0075190618a91b286c30d841a8814d0c81004e160801292e3102c22686ec923f311c6418dc91b8636ec48f8cbc8d4b0544352491f8812115448f496f98fe113c6d5495ba4aa11442268c90902b096412e8d6e8bc7104400a429b85363c8c40a45e18b3209bc32a842f0b5e17843b3876d0f7e39f42f18f868bc317ac2f08e748a5b1a1c29649558c1e38e24a9ce4512cd0e1e1388386929b38ec709830b076a418a49ec5991c2d249e26684a08043015c010491f81d21bb206bc41701ad24660a9815702b2329a033c41b02ae14040334913807e4252488c1090846121a109c15704251ad639b86b4921f044c464490d8416091a485c5051a3924162828cd08203040404b474f9a8a373c2828dcc888b1d3c2224903a1b2003c1c248d5a04e382a468c2930a3e24c2465c6311ec1231e31886468ae3140c2808e0886b315e42b88358918b23144fa89c9076625c2462c8c512b60ee44cf48c5876e0ed44a948c18c520d3a3f7c4ed09e224f22b0c7ef09da240a270c5610bc61382177ce5105dd22de2ef876f24551f16307839f0f8922ce045837091630c540c48392915f16a48c348ad86ba189432045d987c6135c250446d88da1762455d1d3119522a60ec8f3a914f02740bb48a384da09ac158489b81d2429244bc34903e62db44014891872e40ec301831510950e061cf83808ce748444a783b512ad159e27685df0ce219cc3b7856689cf09848d041a58b4245ca009c25109ce1aec064801100260692444c0e9239a1a9a43fc2690679118e20f846322ad177e27687cf1f7221fc3e086710ce61dac2ef855d0cc2275243fc4ed0f9e1f0443f88890ef619c433985df0aba1984442488989da1f3c3b5487f89da1f3c3b584ed0f9e19cc3e787c109da157443f8fad0ce121fe27687cf10fe274a442ce45137d21fe2d2924890fb4544513426384c6473a00bd1070136005a35fc0a90185060613f80bf0302365211cc7a50d7e08e243bc659242d21be6be8d790a6e35a2408c26b06e118461d488108a4f010402186110a4d21ae4ec839f1301219608b817690bf09ac42cc15f037e0b5a379d0b106421bcc36487e88043008476d485580424a1a427c0212309213601091288a5b0084296484b80423e42424c02123f9211e0108ee2908700848a7483f8042456a41cc0211dad20de0109140906b0084827483380423f12418c0211c6520be0108f209057008478d4829804227823c9c0210f2520860108ea6903b008474748198042397a01dc0210075025e0108096902b313c1478d74902716cc8f540b1816210e2408c021250e1e82405c65d241520160108601062a0c4c13e8f909007052c09c407780aa01da041c41701051fee0208a8e8eef13b43bb47f789da3b1a3fac65923bd1fce3078f648d27014c349424189ee09023f8c60f25011fbe335887c8fdb03fc956456b876615aa3f4c14720791f8608a90b6852b102414a400b8526002a3edc24f22591e9607590d48f4318747ac47758c3a414219ec61d06790d0e30e83428d2707fc34947478c563b0a392c61d1ca51c7632a91ba8713183c1c447098cb2475208fc61d023d1c0612a8700804743b428191cc802b10fc8b486af0172002400a802280ef03e403b46fd887e0d6a376c147022610f4841408389fe020a2b1c8ff11de0e8446e43818d2e388c184904b0ac60e02347c6311f551a369168efc8c6700842c2928888db15c42bb846c8bcb17c425d45b180ba016426785658c6212ea2a7c15702aa19022a4c07d00f607ea29cc1ff01b10d0630e83408a63057c0a184e38962410a221c29108851376224887d120a13ac48644cb82a20514732449f989a317431d8c58887b1af43a180cb002a0fba201c3cd08120f7a200c26702ca0cbc1b843a7807a03a434a43858c623bd21bbc0dd0b860eec79f42418042170c31b84030a9238fc1208ea7028212f21adc0f122250cc601f803d183d0ca6318861524b10a5e1ce82710612085430885950f7e1ef43db87850cd21c4471d8e1f052e48849408329070a105412e8151127d0c9e183835d00950c6e01085fd2496486c01d42d78f223f7430e8326810f072c79b40858b3a45ca041c153098a1e843cf4049804201647764047869242d2011c043087e10447a1402185ae008c01088051086011c0418085010e0de2023c82b10ee0d6c023804906760e6c646890885af0b5c01142d999760c846d2402587663e9a011c80b004a21fc04380850662) (ReplayFast.packedGroup 6 0x241a4e6c38d0c091ffe95a87ff1261272e00182b114ea2e045c788d116951a4e28f83cd0d2526ee8de82d51eb926a604f8560824b049440e45198a323c524ced0f12032336215dc0f900a2052489582ba8417082c01d4997867e2322308c14f0c210f860a4921303d502f620a851f07c202f24cac25f04ae09744388d72932740644bac6c50dca497a483c871120d256628d860490e30934438899692a31f7475b490784b209846b648d9863a0bd246ac53712e922a602d8265012d0f861f086ae8d6f1adc88345718ae223521f0c73907c1227607a80e91925223601f909290a7406c3d2429d92320a7241dc09b21d920960a8814f028e3372360c6c11b09192662b864919251e0685d80b70136323a080c05702011bf66898c450dfa36a219bc33701851c6e02d80968d83106409946ab8d5638342078dfe8d5710642058e04867709a4136833a8d1f1a3c35580f501de305a355cc3701d231aa347c0f101f203ac60d461182aa052464e45f980ae03f404b45c3826a170c7ca45298846042429445218e06183429045f38b7a474a2bec14f0af9107602e841d012d170e1358342817b0a3c05e4587881e0862045c2c3011515f60a9814719bd158646c80ca8a5705240ab8c9e8a530cdc8af44dd8a3e0a3c498401980aa0062004cb61001202da17ac14f220204ba16bc6e524c103360ae80ff0e3500de339896c802b00dc00a80cd0a02140c2e18bf6819b005401b8bfb159e14142488c0481671b1c0944015806e00540598bfb0a0a30142548af10226053c80440b3829e14042818bf709522bac4878113200d00de00a80b3166e03342488ab50952405c56c40158b0e15f423485290bf2197425e81612496137405982d7002a2cdc5f380370a5617cc17a85610c224b0c5cf461184c22ffa17ac65d0c02039c07b80f101d6025c5c48a83155209a496181b121160cf45da82f51fcd17ce0a785c389222b222b0c0551d6d14ae01f803d159206b45414037881212345ea40158a5217e42c3857d08d2197400a84bd02c2492c26e80b305ae197c2818b33089a14ac2e185f30ac218445918151156a00dc0d7819716562c9c57c837f13de13b44f546118cba4b0a2f9c65d0d1219145a182611645158622685030ac1170e300865f01ce2a5c07a80fb012e29bc58f826d04d206b40d8908b16320cf455a8b2705ea214a2b0c40b00aa1a5439f912f091a2cba295c65d111a13b444e40158a5202cc16b865d167e2fec5f6805508164b0c5d18155181a098407c8491091a2b3c5ee893f002a2c4c0cd8a8889bb02cc16b84dd0a5317e425a44dd8cba135c34443fb869620ea059c0b32406197434480b303522ef42678bb8816706442948561034602cc29543f789da13bc4dd8a4281670e6c26e85f92496197430085890b0e15f42f9810b251a1a2476485c3037a050404a84d31c7a0fec32683f71e5a395c72582e90606467c15380b30075170e085839b0c021e4c04b82ff04d20cf47f345618afa15d42e945298a520e6c2fc84bd0972108492586010b1215d432f81a3034e158415b85c31fce0d0c135884f0ac5170e1cd85890aea0adc3008f6b1fcd15860d381a30a520e6c2fc84bd0972108492586010b1215d43c9882904d23dac15c8fe68a5715f42ba85d68a53068c0d4819115822b8c5828147022604ec36886c52015138e18e891a89bb17e40ae816b09710f2e1e5899d077225621e5c3b5076e2542198c4eb09de288216ec56109ba241a16bcc01168e140c60842af8cf21a2201bc491006d033659f84ff167500de0d68036811f113c89386c1052900de0d1811b02b600dc27f8c39028607546368ff70936354201bc1af034630ec23a9087032e342c04e80f5167e023c24e811b02b6352401b8e690286080c10581d51a4a41dc63782931aae02dc8009126806f00dc0d18d5d08ea421c0cb8d0b013a033420b8b3f02b634b40298f3b03aa31bc15181591a8246dc796832f0d1d0a8e07a86950d462f04357910708f202e2047c08f03aa3cea047c4750346065c0d7808f09fe31b46998c391a12351c22884432002441a047c0370346319c23a9087032e023c0d7849d1aba30ec59f8d351a1631bc6a48417019a013c22186af0d561a8c5e08159224e355c6a0840120ed023e0d181af08ea0a8c27f8c3b1a5a34d46a4808f18dd0a8e6368d331a8e30e4695808f8582022e1488162806f00fc01e8037011606fc0478f3b008600f401f82d7091a3092047c1a305ae309a045c037007a010c045808f092a06b461c408f835a30d2045c037007e32ac021803f091a32a201bc0430006010401f84ff006e209404783311cb22ad46548cad194a076479a82dd0126024404584e307d243dc8be8039055a0a8c157822d0b1a3dac18684fd0b860f2a271c03f03b23cd416e809301160cc40218ca90082329455a800300b214a41f29035007602a404881d9036202fc27e82290b8638b47b542dd83b2050a047c03d035a22a461d40378086000c01e8041007e046c047815d037e0b5c5338c211852309401b81fa85af0414579408f8236010c001803f156a32a465684b10932410a01bc037011e0fa429584e285ab0a9c8de40cd8a0a13fc16a80cd1326048416e899503b209340af879105ae19e41e38d230f023d5a16bc15f168a2d1c16b42dd83b200d41268e69048e))))) (q (q (q (ReplayFast.packedGroup 6 0xd744d74b8d95062ca461e4a4389de13b45214b8b8bee48bc69b4b87970e36b2523ca471b4e36141638c7e96132c2462c4b89813643aa5c3cdab18fe36a40478d1294b315e47834a5194b213ac5284b8588aa3f825bbce7304952dd620684131be52d2e31884cf16950da61a4863b06d12da65138b75130d246631086291231243652f897c8afb00fc35142bf857e2dda295c52b0af906260c48b6885cb46b414082df05ca2432595d07112ee0e541fe900c93e33ff401d49d18be212e24e4c94f1c3225a248cc62713a10b8617084b48afb15f4595814d1935104620889c91c0e10546fa4411882e104214ec29d123227c25c1c24b049200c404680e29703276c5098227134527c669f815102aa32aa208c411083237e24e4c413083637da26ac4d509a6025a198c33113e126f64de89c896ef0b0c63b4b6396c624e25bac35d134d297e4f2835d1335295e502835d1341207e029804f18e910d652f8a12843f43647358384841b295c235820d086a208410f881e96e70efc3c44b719b0231f2459c08d11652dbe1e28dee96db09c432d91c495930edc56485ee968f2d1c51f48ad8c1622b25b5c38912c11e3e205878e80c716a40314b678b3a174a5aacb5512b92d8e49083b9122d2d5650483b913412d4e28885a910ed2d464c289a506ba28725a5c6150c992d1e4b583b9135d24ee2cb89288b7b3f347df8fb512750b962de82e496870ed44d1463d8c0e18f259fc3b513491a6634c8fbe967b18848294aa98a1e2aa259dc3d501612cde30c91188c9717f432547038e063b543314b3383ba11940f04b318502488a597c5b705f246aa3c8c79103bd15fe2bb857f0ba5117622e91ec965b23146ea4b2b8a5615f4655425d84a609746c24b29950603a46384223801e088c20e4b2784d608a2591c8dd163f23fc1d188e496370cd41bd45718ae22c6a485c90b1a192c2661e850518ad15c62b88b08963715c46af4205840a49aa58cc09d013e3072589c10d1c992c462da9105103d2c266b184ff1ab504ae0a9812a960f0b54153803122f52c160838a2d0d7d200e1a488029603239447f839f11dd2bc687b8af08b432f8c7f045338b4214ca57fc31d23152bee24184851cc12be60a481ea95e3003c52b417d9cca05f4853456181d61582577c423083e0f5a2f4c5990bd10dbe310904d0c7d0db61b7836c95db476419e409381263ffa13dc27b007526a607589a88bbb16ac30685dc95d726141d1892c95d328a44ef839f130d2b96081914895c7000c1ec8b5f16f649e495b821a91bf18d430e85bf11bd2b864d3822713bd270e95889dd134a05cc50e49bd937a13c44e14add82da3ae256cccff1a0e14dc6754ad5801e42f47354a5b9bbe295e2da8472938b295c4e28a5a959f109c8ac4acb91ba2b2c472821511f12b36001841508122fba565c8ff11fa23e447d854b0ef907d60018a87167a2b345888bf9087e07d252fc9a306ba260a4ebca5f13f2089c4eb4ac99d8a450a561c05700ba11aa1c5c3150716212a17ec5b324010bee17d82fd012d2b0617f8301012d2ad66f78d4d0a0637aa270c66709c21992555c5b5238211a2554c7030b221fd43df436d86da025a53bce950cca1edc3b48e130f5529ce284869b0bbd17a62c88930852f1efc14b85e88a7329dc5358a6514e214e45394aa7a4e222e2551d0c71455132e62b8d5b19a237342658d7a85b705ac76442d185a20b6c2c64aa180b205040ea882a953f046453a4a47948e0afc1618c7a86cb368c6778cbb06ca369a01bc673255600da54ec50303d92a6e0788996953335641d68344932f052408b8996952f2d841ad48c9822e2322402c603100929f607581ec8bc703d42f1402381f2008a031c62300c50ffe7b783fe8313062453e429d829e0a72290c5910a412a560859064874f013c1d3452b829e14aa549c24f22e918ce3018632952310d490d4a898c1e496a424c637109120de32f883691bf11ac46f846f00ba210a16ec2dd11ed27c65158a0d09e228623dcc4f90f71251631a91f8920f13dc31a91ff03aa12f2475c1dd094e078a474cda719de0d246d148e386920f8246fc6050b0615ec237487190e2241a2afc4f708d50cc6198855e8fdf1fbc4a2455f8abe285a106c58b041a2082111c22313e10ffe809824b061e0cf20d2c2230349082e02e90f307fe082a46dc8eb11b623a4471893d11bd256e4ad925724a914ce10f853281f703bc07d8c7e80272a240094a8195023662547c14f02923282544cd011b360d2c6e6467b8cf62732541c0eb01e23072540c34b19fd29fe8598cba94fb062c189803a94f7051c0a88cf294df29bc6da4a758bea180c4174a6f9b0a14dc6d540139b5a366c6e68d01192603b40a5801294d30d341a58db894cf33ec675834719e5298e49783a3130d298612e8eb694ab48cc6da40c3927e32ea053c0a7018525de1c888b112ed04963018124932b20fc7b5491f923e33c2483c907132a35ac12d8da08d4b353c59086a51565294e0aa8e6e949709944864a498ae6161415c4a2d85420aac2c648258ae6161415b46118c2220924fbc60f131927d649a8921044e24924f8c619205d17061d1892885c7170417149ed87ae00ea4f5d25f13c3399c878493f829e24fa4eac26b06f5274e01f8043007a30924acc851202a2562412c8251936052c6534907932a) (q (ReplayFast.packedGroup 6 0x16142b982b32182215428a89891fca2de2060c1190af615cc0cd82b511a209ac05f80c1024a01bc8568048856b04643018b5a82330b8c15a811903622c740ce85730af6175c28a851b153224741179089012a023418c806f090e11242a68acd05521a4c58b83668a9b17ec2ff854c8d27000c0218acd05521a54446873f052a2b12171cbb301321a2415a8119008a15ec2fd860306820ebc75582e28ab7000c0218acd05521a7c362900b155e04ba171c0990a2a145c56542b5823206c458e819d0ae615ec2eb800307b217ec2c285ff0a2a17d414483ad056a25641a287ad10e20254037848708920b8c2a6c4a9153d0b8e56682a9104a0b8c1b3caf70d4a2aca171c00300862c5c35186950d5e1cfc8538295161504660d8819d0ae615ec0228bb30bae02642fd92c70d1248245a4831907520d9c55092c1211216142b982b500060f6428a87ff163a3cd41e1811105c604645668923104a464c5588ab915a22adc562809d0d250d9e0ce81b10ae615ec02285d70bf617fc53a811909790cf617e8bae8673000c59a8ab3164205442f1404586ce20e402281a3035206440d38bbf0ba23fa40f8cae716bd011646783671072180c2e881f1092206b40d781971132215402292a7067a2ef2022c045159a2a9483a83190eea20ac2a68ad70006010c5a28ba9003a294a0f8c8cf06ce2b9c4178b5f119e0d9c4178839008a2b34552819b0672129c573889903e2000c02183d9168a2ea460992b7003a2e7c2ad482f833a06c430188390bf617fc2fa882f00dd233e1b38839149217445e18367119e20e2524c83906ce06bc467c44300dd20e641c81a9034e068c1b38191177e3fa45738855101920e6467883910aa0d9c00183d92132180c3be81ad14ca203600183d90c06145419e8a491fca2de494e8a008efb026400183d90c06145428b8ae71ed64304406898d131e262c4c492b50a961df400e8b17174a2f245684a659f2a3fba467c36715fa124c136926900dd20e61b388390c2306bc93681b1033a180c1a0800307b242642498b0d05124a1456b8b59094e00340018043003e184406ccee501b120e61b3826d092649a45ac482594da29ac532801d127d110e087842710710d9e41281a3104a124441281ad163a2d942c28573056e065c28a851b119e01145d5836703e2110c117822b026202548ac882a888716142b982b70006010c1ec851513962ce426e8b571262390c02a926686cf20945b281ad032e233c0228bab163a16142b982b70006010c28a908f124629e44e5836709ba2d5c1798e430e16055c5b08b0f08862a1253cc5850ae60acc00183d90a2a29e25b2c1af104b01bc5b284a7176e234441280bf1795234630185150a3623441174bb780de15cc2bd85d7215a2ecc5b288550b0a180c28a834305662edc2ac80990df12d960ce81b100de17ec2bd86030bfe15cc2fa85d7105f129c567882e96b70d0c5a4c09906e52c3604c85850c060abc94a4afd813205948db40d9961a14e2006c053001a2d945a48ab901b22bf2543c26d013217ec30185ff0bea3f747e7882e91a32ee47b54175874205d206ac8d11775026626780d501312346001851518162a1c4688b5a977f17ec2ff81c5038229d25bcc003169e147c5df4ad795ae098412a8b6495af2e941298b788673215457390c10c060d040018043003e2b5c0928339017e3c147f28797164a2afc58186c907052f2e0cd8124979309644464bc790aa3f92553c00307b2145428b92b7154d2f0e84781ad16bf292400185151786304c54688d116bd2ef67f28bc29577000c021801d162e464c7218aba976f272c7f284dc976715cc2bd85d496af0a341488a70923b000c1ec85fb0bfe145428d85f5123a2562352c00307b2045449f86a4962f053c0aa8abc962b2d14569893f16290266267809925212a96552854d055102660378197013129e658b92b5254a24c204cc09900de29e40d6908f035e292478b85150ba2272c26e85850c060e5c7f2409980de29e40d68131013217ec02c8f3b105604641704b4193be24bc1d08a2894f301bc0cb8a7900de423c001851517662ef40d7909f14922d0484688d116ad2ece037908f14f206bc5d98b419492000c28a8b40976729e403781af211e292431c81350b0a180c1cb800307b209d45db929d09022eca5acc1af00dd2d5e5ac850516ad29e60d6806e89bb000c28a8a79169e13745df4b1d803a2c740798a6c961b000c85290bb16192ef68688a6c9773000c1ec85730a3609ac7c54bab9756000a5dac00307b22c9494e8a791e062c0a5bfcb2502ae2eda5a6cb5f0ff62dea59ccb7f2526095c5a641f1976a07c459c4aa580aa013c5524b41962e2c9453688d116812ed60ac815716412dfe9498b7e95b7014c0288ada97630a9c8324adf90ce21cc2a5886c95af2b7c590814b15ad2b7e0a4815515bd2e66367918c88e3411481184708f1f113c3c74b779bd614146f64a6794ce0d245cc42098af208245bb4baf91ca23f41ae88ec9217242c68f40318062009c017827f10952eb620f855894d3365c5348cfa975710242098be8974741b40a14ba1a23208ba27ec5b30b6a13f25b8c5f10941062e4bb818b00750afe15f8b708033095400c4b9f84b209846be4b9d807e010c6664b9b96a22da4275843497330d346c84a5794ae26025c7ca3b131e) (ReplayFast.packedGroup 6 0xf241d5903b1cd23cc42fe827d003a0ae41f180ab21ee06cc29682db008a3bfc1578b8a82df0eac2cf827d003a3cc415c865f0f6a0f8c560848d02dd0f8e1d5903b030a0f8c1f3803b017e3fc20b7c5fd03ee06cc05584dd0b8e1a4c1b9813f02dd1ed679885f705721284268892715811eb66268ff719110ae60cb82ff0b3e3cc42fb83ab207609f424d81ad10a20ae23d0c90519a51e6628185011b8d1df68a883728eeb22743da472198b630f42808c58830b0c540c28f308e1723944c384eb0b2e3a644c8870b131a181c7b88e750f6e17ac8fd82fd129648544be470b8b661a1c3dc46f98c523e3a35fc1691e59041e0838bb08d67133c7d746a5a0f61932349c5f70c8d080e72582031ce2476a342c37f10c9026608b834d0271013e04d804f01e200f404c8ee085870b0c411467d98f60d2c631455186721ab21f6c3ed0aa23f6a33dc0591c55089611280848c97196c73f46339dfe41cc89b445b81d603e422d4611877218a49034605a2fe253492246038c62185415a45ff8c1e389c1d18fc28bf73b340ec8f4c8beb211443d83a10fd509ee13f827a8bb3181c79c458d93ba0e8449645858b3224ea2c1d23d13d10aa615488f48af716d4237457784fa0eac798819b241d15ce2cf82ce8adf208490f803a83e307c47b5455b967e27722a6c15f221108be3d1822f0b3e09f41d587a31f9607c4103854983360ae229cc0d50f4514ce3128fb28a6318a44d0451b8c620d9a28bc5110b5215ba018c8fb11da08dc4704003800600c228ac003160913760018a2c8717000c1c542d180060b42256c003133d129600188588927000c42f446980061afa22fc0030a611176001880a87e7000c42543e580063aba1c3c00323290d9e00187a08153000c05443618006117a196c00306590d060018faa8673000c821411f8006047a179c00309590b8e00184a4859f000c693418d8006063215bc0030b190ad60018604855323c474c88f2854b0f648aa42a3879a0fca14fc5790b02174a13ac0030cba19dc4e6425992c20ee44d2425787ca08aa117c5fd1ced082e001865d0cf508265008e99141d081651d89af044e279a0c5c391031507d62ce85d6823b000c2cf85b51a4e09f430c8f5d0a660a94410801d023a12820f8c5f70c95067e2d68ac88333117423541339622176a092c149112d0466167820881b302d4594401781d2005a004c4d3001103562cf8804815702ac1e940c18c2a176205ec29f0409026602782a280df18941b040458aee48ea00fc0f30179007632f8890801b17f4105400b8b320e1a004c9d1118d00168f283dc8007000c00285fb0132492c004854909f21a22004c0030bf60014040924b034601ec02e805b0af615cc249848709ee17547f48ae7154d00160018005013201ec04080090922002c00686f9090d0036001800501320024248807d00ba2b342bd85730bae46dc308877c801701745668059003e01ec02b80810926121c2248af5155a2fc43768ad280131c8400140058bf6492a001c045000a068c001800b0922174404c800904da2bec8a3400b800a068c0d781ad001604d483a4009913203045134003800a068c00280090b0a15cc0d782b70922180c02285150a36000c7f6822e800716142b982b70a2a29e44e580d509ba2d5c4988003125d002e0228005032e06bc42a8491026a421c13a8b7f1769000e00190cf0a024ae2004c1ad000b0024002800b035221540068ae700de07c2006c0990ec21e4a004c0090b0a180c28a857300160adc46889cb06862f1c26e400b834e0012004c1a9000b0024005800510aa003400e8ae700df1744406401d800a0264136911700dd00360f8800300862d145698c13151a00740a7841516be3fbc95383190512404409992c116f5002e0ce8045000a49b4301800d0682002c004800307b2145c28d83af0c661e6456b80d90ba242640378119067229b208cc1f515ae180c1a080990af6160c00e8b17023212a4234855b17362af208cc01d0006010c56d88250f2e178c364899d158d03660018043168a304c5bd8ae3003a2c5c20a8e4f02650036005800524da0114004819d150e4b0478285fb0af61a1404c80030d122d146098b7b003a10540298b1480170014936800900060a24005800d0ba24a145a28c1324f2007458b841516990036002800924da002c0ce82890006010c1ec909905f24a140cc8539001a0ce400e8b1701b1002e0028099075a002a060cc0f168a14046044009800a01142fd857b0b06180c28a851b1fa6041c0d8834310aa066c00480c1218204642e8867d1bbe01bc213914914b612a426881df05f6236a08cc0050a2a146c7e981b10336002400183d92132030442a860306863f948608603068614545928b4f157e2c0c5bc8b97003a096440d893e818300140d885150a363f4c30183430132002e75c816d00dd0026301819b000a145428d8fd303620d0c04c819f024a01bc2548acd15ba1df2002c0030086161428a85730232030415b8b1d11a229e44e584dd16ae24c40058415000a147c5388ab705e6053c38580091175002e5ab8b5d15a22a2c7e882570016053c35989128183046400183d90c06145428b85f501823dac43882b511a20d14144819b017e2074092806f022212a456682a902822aec5928ab3164222d418e88e6856b030430181191ed6))) (q (q (ReplayFast.packedGroup 6 0x34e40618195881a102411d8dae82673114677806706ae04cc6d981d311d2065c53f413381e233bc09981cf18fe115488386bb0da6243c09ec197197504ce0338cef06ae23a41f041119b56019c02f81c9039a34e463f8db302aa11540cd86b71889030e033805f19de052c1ab824d036e06e40dd8c7f11d236cc07483a708aa0b9a053cdab12de11340e28db280cf368c0888d3900ce029c0618dab1b5a04cc1358d6f011a025404888191b0a09340cd8d13027a053c08e413d81f20104029869f0d2a393c5e0912718fe377c0d681b1051232ec8588da48187368c0888d39014e36b407c8067026609ac6b78041011a025404888191b0a014c126813d0d3e393c0cd8d13032a126c06141959ade295410d81b1035a0b6209ec14902ae04f2053c067012a15646d18067017604440538d38831b064c68940a7889209ac6d481331ade01040468095012220646c280531b6a09342da87f9014e0bfc6ef8d1318fe3f8435d87330d460fc40a481571b5604f667784a91b5d02ee48885b5017504ce6da8419082a103c6d68da91b5624441e8813280cf368c0888d3904d635bc020808d012a024440c8d8500a636d4622813d032a019c6d981d903b633bc63f81ff0836103c0c641ff81e2093404680950d2a43f45e08dad220e112424340679b46044469c8c4501e209ac6b78041011a025404888191b0a014c6da824d00ce36bc0ff8415047712346d441ff849a368c0468095012220646c2805304d635bc02081111a723114078813d1d6e065669c80730292055c0a78cef1b5e32ec0ec808703aa36cc68984a918fe36ac537839108aa1ad41fa413d822234e462280f104d635bc020808d012a024440c8d8503fe014c6da824d1b4e08ec63f813d19de075c0e48db31a26019c6d783e3032a053c65d84951b520e4435786f1068a45da1f1c40f095236aa0cac0f11b0a014c75b413d811a0254048881904d635bc6c281111a7231146d380f11b6a05241a681951b5e3f0436a813c832b05246d38c4501e236d40468095012220646c2826b049a06541e9ccbb045e07aa0cacd6f0082014c24a8da9082a1e5c34f86d51c9e02648bb8d13032a0a6a1c8cc45214e0d160d7829a847703c46c280531b6a026c16390eb0d761bec824823b069a29bc67784a91b5e055c91b41118352017c677826b1ade023404a8091103236146d281a319761bcc0d3829a81cf017c6778117022609d468940d19976101c2138423083e36bc6d48dab02a60f3422a83ef200a1d02035d11d0a960a8a02fc05f0322344a02fc15d019a017c0df8af320aa36b403581a319762e5489984a51b46054463f8105188a039c01f811501a23fec15e81a91b4a42dc3628db517461b02068c1a319762e5402f81bf226612946d181510d761b1c1a2829c80d731fc228896f095e36ca02fc0cd18fe068c65d815d1b4e017c0da81c11a2636cc08a809f03f206a46d2837f02ee1b7c37086c70d7a1f846d1806b08a211546d68dab083e2064341926305be0e5401b406b813e3f84068806b058e472c6c283192211017e0668c7f1b4e01940d18cbb007e05745ca8e79028644cc0fd90551a2600d408880e7020a36b404f8c4500be36cc25384af096236bc6d5896f0672054c20b90e9002e187435d828906e208a435188151b45017e04f84511fc21ae40d486dd00be369212cc25914410e3607585a114f90d165ca91cb0fc20c846d184931add0bfe07880eb188a377c63f42dd832e344a16dd1310d4e441c04d843b0882388405b42cf81f2435a15cc1a718890a760d48da484eb063c65d422f8dca1b1480c420d81f203ac6d6802118fd082e20b840b031b36bc2518daa82df066c62240e181ce03e407084651b5904260a4814f19de3cec65d40bb972a042421191a5017504760d68cba8183066c68940bb88d216748be40b1a1523c441c38dde8007167c00140ab913a192444e8780809f120c2bf4045808a060c17c8f3d030e167c15c81850756013c7d883910bee17f406a86cb007602ac058878901822b0426c84a1045e0f4c2e3818c81630dcc90482dd0d1237bc64b8dd31b3a0b1c4e440ab8bee0e4417f859f04fa13f416783d310a21522027c3ab030a0ae40228183030e02ac02782f909ea0f22027c59f008a060c1d581850572061c055865f04fa0fcc22482f907920e3479e82ff06021df4058804f017611ac268884c8177454417c8f3d051217440cd8baf189a005c64440b185f202c410691891c8d02c6819800e809f0be4022818307920eac3be81850572061c05584490b3e0e3479e8289023a066c0c887b3068a128414e89d322a217c475985d10d1e10445d7881f02de082c0278c330162312a027c0bb1b1234ec6df8c8104aa013a105cdcb1b92362c69e825500cd02ee05d843f0bc61cc46348c870aaa12020b7cdbd1b8e312405d8c8481631e6410940ab8b3e204c16782f907920e3417f80b107a600e410580ab02de1282055c2f9079245443be859f10260b3c59d80b100720f4c1c68f3d05fe0c048a486ad015618644dd8275175e247c6e987ad1b8102ae2cf80aa84170e3417f859f041605be30c80ab845a1eca022c30105f2167c15c818504fa0eac70d8f31207600742fb816f10260f24167804509420b6c8a481b3017e00ec1ea86410cf2174a022c59f1c3605bc40982cf05f2) (ReplayFast.packedGroup 6 0x32ec07881ad188902e60388c7f03ae36cc0338d390172030c0688daf0a0207ba068c0671a72008c0b0820c818702e4033925f1a7102e60338d3900e231fc0e489e11a2501c60338d3900e2344c05c81cb19de03ac0cb8993197502e60388d13032e01c468980b919de07346d98da700ce34e40758cbb01861b8c3728bc116c206740cd8c4501361a9c88380b721d60af4224829b1b0a0cc42fd82628173019c69c814901d607ac37186cf026e02e40388d130046065c65d8113222a42d418c8d6711d102e60388d1300ce34e40758daf02ae02e46d981cd19de065c1e940b980ce34e46d7815700e2344c2808a7d0dc62f0405c883b02dd02e60338d391b5e055c2808a7d0dce1d8c3728b610dc62f040388d1301d62e4c5c8819b188a026c05c80b71112441c2cd826f0b5e390420984c480e3019c0388cef1a72052407581eb00e233bc0338d390dc61b3c464407180e203440338d3901d607646d980671a72124424d8daf1b52140406bc413042501c60338171018a078c0388da7058e361415e802309f2090c91f803681a3019c69c80eb197625d465d806721e234e2061c0671a72029e075925e80e70a2415690a7188901c60338d390f4a01c4677814917821b8c823407180e2019c69c87a517821b8c5ca80a700e607646d980d11b46100406b8daf02ae030a06bc49709560ad2068cbc10dc6019c8c78d388187140453e4073814e01c40338d390f4a2f04371817101d603140f1807309622e54200849d0569029e0338d390f4a2f0437180eb0185020e206821280e3019c69c87a517821b8c05380671a7203ac3d280711b0a020c6b786bb01a21bc406b80fb06323f540d6829a81f70594011837081af008c19940d197821b8c03380c31a71020e0338d390f4a2f0437180eb0106030e92f8cba8107019c69c87a517821b8c0758083066a029e8c78da28107020c677834b1b460594408408380ce34e40ad881100e7368c0aa81ea80e336140338d390f4a2f0437180eb03d6019c69c87a50d761bec3ed8d6f0e72008c038807302ae053c0aa82391b5e32ec6d181fd0036125419a822d1b5214741ef406780ce36cc0dd8d1300be33bc08b80831b5e463436880a71b5a035c0e28c7f0daa1af404f80fb019611e409940a780be33bc0338db30376344c08b80831b5e463436a87430d7a071463f809f00a2008c05384070846107c6d48dab00860f3415186910a6a29bc0fe8245057a1a9c15c40a780ce36cc27b90f88107017c67780671b6606ec0e38da7038a31fc011816b02d2029c0868082814f019c6d981bb038a05a401180a700ba213a053c0671b6607146d680fb00be33bc0dd8c7f1b562e1c053840b0dda125465d406780be33bc01180671b5e05ac0618c7f00ae03fc010884d012e36b46d584251b5244e439b86d90221030e06280c300ce36bc0688169884e10942108b8681a3008c42780c300be33bc689805d1b56115406886d502231e7c81040d18d7a1d0c8839127052a31146d680bb1b51030e13a81b718fe030c6d6845101f606e46d380671b5e05ac02f8cef0046051c08989711b560174210884d21c6311488386bb0d8e1b4c4018da3224222ca061c1b91b4e06dc63f80671b5e05ac02f8cef0046043421380838e36025c6c282df058e193a033c08300be33bc0338d13018636b40868117231a1b5435e86d10dba069c62281950fda31fc88381a30892034424340838346020a061c4ff01ad020e6d1805f19de019c6898117231a1b443628cbb0fc20a72033c0671b4605a40c781b718fe017c67784bf09d2008c65d8113010636b408680d10cf6025a033c1b91b4e017c6778349031e29fa011c1110446369c10d8cbb018636bc0118d1300ce07cc6d981cd19de044c1b48db483e7008c68980c31a72019c10d8cbb007e36bc0ac850110c208bc0e48c7f01d607cc373916d1b6908be0618daf1a721404111806706ae23a44d34223843632ec03380c31b5e05640118d130372072c0e981cf1a7233bc6d98c7f0a0203ac7fa421b80460b72061c0231a2605bc0118d13018633bc0c881971a7232ec09dc22f24c1030e25480c282672d8436e81a7188a44c463f81c30329008e0618067011a02540888d3902aa04cc62280f1027636cc01184631b5a140c78181ed087e1b946d486c5093607fe8788cba804734e404e8c7f004636b424384490ac104ee09d8133188a044469c80c3049a118c0eb8dad19de082c87e413b822234e40998c4501e200f40338155049a019475b8c7f1a72023404a8e6513521b942248b61090e04ec1ad4133822234e40338357049a07fc0d68133036232ec6d2831d23160d9407581db18fd07fe03381111a7207fc0998cee83ff36cc0888d3902e2030c1268091011a04dc0ef84631bbe36b428182bb044636a20cacda700be33bc04e81fe82230444033413b88ee36b2088c05f19de068c65d84e30539030e0888d390572030c689809d007a019c6d581111a72017c677811702761b5436886dd029606540748c7f0386369c0ffc6850539065602a824d032a1e5a09dc05f19de052c09d4111849a019c6d58111188a01540ca80f1007a055475b4111822233bc03380c31a2604ce0aa81b1035a369465d831d231603ac17f8c7f051207541d28da68223019c0d881ad1b4a138c65d40c3822236ac0cd8c450266)) (q (ReplayFast.packedGroup 6 0x2e64f380b18b7e4802055c9850133026405589828133026458040ab931e1c2c4c0409995d225f44c784f7013247ec4a5827710d6165c4a59151131a3dc43df8b530cde262a04cc98f234625cc1da87f7130101de5bb8d4c80d31db43e687aa80cf12ac2a8405f82423d8a011c023191606a40338c1d0046322c02f8c8900b2318c03e807f18e203640a481eb0dca0dc419986c506321fa462f4067804606c46454023804631c40d3802318e2068c60e805f1912016c63d805918c601f462f806918e6019c408802d01020fa462f805918c60c643f486c90eba016c63d805d1922147464c82550a6e103c2ab406780b2318c02d8c7b183a01a4639802318e200ac03f80670632187403b8289223208aa033c05918c6016c63d806918e6019c65a407780ba3244647840900b2318c0a38c1d00be1fa436186c90d9a1cfc358873b0e9202ac03b8c9508e2131c1518569080501de02e8c9100b631ec87d844907e23262034c2930de5019e647805918c6051c089805d19221474020c97f0251008e04c802318e601dc60e8a8300ce317c02d8c7b193209540204067996a147403f802b04520a2402c8c630292019c24d8c8e80cf01746488067007a019420186eb0e721a7c3578069017501de04c802318e601fc015822900b631ec153802104a203dc05c804180ba324402c8c630b0e3262011c05918c6052402e8c9100b631ec03e807f0082093c0588c8f018206b462f86f300460a24364852900ee324a060c0b1191e016c63d805918c6307414986f30936317a058c05b18f6093c020805918c6052402e8c9100ca10240588c1d15060a4c34f86f316c2317c85380bb832e3192058c0b1017306b462f40b180b631ec02c8c6300fa01ec03f80810171026602d8c7b00b2318c03e807b00fe020409a8c5f01322a0c07b8021016231cc05cc6f305120cda058c02705a9026618c805918c604d462f87e90d9200fc0a4805d1922016c63d80191931019e204840d191e125464a405f80b6016433e882c80470c843f44021804632ec0108d3901ce017c677879f12361b440c88b610d8a1b740d481a71a263694622809d0fc21a144538da31b4e0e743f6889b18fd008e01081a31a71008601080671a26008c6d7809921b633ba04cc0671a26065c65d80990276311204cc0670181020e0108b950105019e0108b9500ce020e07c80f101d636b462280b118fd019e0118daf0922019a038c6cf1ddd019e4f58cba8047026465d80b91a260454011806721ae02e404c807103d214146d68083017606ca041c0b91a26026465d8115010636a4209911c817302e404c8cbb010601c46d284bf0042368c18e88fd03e2239205cc099197602e480b8cee8173008479b409985ba04d40d68c450046019c0388da5004204240f586e516c22c7c8534083804600845ca8083197602e40618d13013233bc068c49d08bd030e041813c8173020c65d802300ce00840848da303d61f743ec88f70dce04d426086a306c6239204cc117010632ec0108109231a06b43678eef1889020e0118067010600fc31c8021021223dc26082f512a2405c18c824d236233ba033c0f100ce3112041c0711b4a23646d14071835e32ec0ce8d1321e206c462280f1004204248804067804203ac63f80a501c1011e8208fe0804736cc28088f7004301c463f80471b5a118c0108daf00e231fc04c8d1303a236cc0338d390a02008c62280f1010636aa04cc0671a72008c62280f1004236bc05c8cef0292045c19f918c808f00846d7841700ce34e42828023188a03c41094023804236bc0338d39017233bc0a480470d9e1b8c011807118fe377c02386d50e8602ec2318da91b560a542248073a34e422a023c0b919de019c69c879f1192063465d40239b5a03e488f402180ce34e405c8cef0292011c37280211cca3112010c07118fe030c0338d39004236b42818db303b602e467781d11a26045c0a480470da204e4474816d1b4e02646c2820b01f2014401180fd0bf221342128db51b52010c34f825b1ade080c88b4047808e06b40238b6100e231fc06180671a7200846d685031b66074424a86fc808f1b140388c7f0186019c69c80211b5a140c6d981d103fe344a010c0671a7202e4677807118fe008c010816702da32ec6d1811300e6369c02386d10d9e1b1437190b724c203ec6d24073997601c463f81cf1a26118c05c8cef00ce34e4011879f12361b5c3688319063a0c7c37b8b611b4a35bc03990730452361412e81fd069629bc11e40c3817233bc0388c7f0046030c6d6802102ce05b465d879f017233bc65d81131b46019c69c86d10d9e1b1437190b71b4a034407880fb83623112068c0b919de019c8c88d38818702e467780c31976044c03382cf1a71030e0338d3901f202e4677814900e231fc0618db303a2076c6898da7022e04946d1849503da4374372834d16c2361437e840103560e4c1768da481870b740b380671a7202e4677814901863114781843f092a36a2061c0b919de01c463f80671a72008c07e85f9109a10946d58da9227240a446440b9817232ec24880b9197601c463f81d71b66072468980671a7236bc0ab8501018636b40688c451e0610fc24d8da881a302e408e40c3818601c463f81d71b66019c69c8501017232ec0ad80570046040c04b84070425030e0338d390172) (ReplayFast.packedGroup 6 0x142e882f9105a016c1e28f73100d009e4168019018e19ac0138279078a19cc144858100b6013402b80590c521f4c40388450b5a3aa4185802d0f9a1f2c03087071d021c54436878d046e22bc2078e8318f233a446080ed04be052c721406180ba016c7c2402d80fa016c02c807f0d120de45344027804e20b400c80c7005717d43f588450e5a21b2013c0270056006414380c7022220b4422817310e500660098f810762031c431887b10ba1fdc42b4013802613a40b880c70fbe060c422885d005a1dbc3e78018805b385427b885a80333b2c416401383221f7c0c1884503ca05c4063885d0762004c42081730b62234a009c8630ace13b434e40058226004c08e800522a6017402b885b0b6a47b4236806100321f7c03d807f1d9e0c0a00cc05700ba216c00c855f0fad006602b805d10b647b4030807d00f601fc04080190abe1f9200cc3b7100d0016089801322a621ec32a811d0026044c02e805b00ae001444f91ed111610a40308597101216c446b86071dfa008c5e68d9705921efa002c0130226001400c81351995006600283190026044c6f5805d1bd2015c01180ef00b6365c02c8cfb007e051c3f486c9003237c2002c013022637ac02e8de90816015c01180ef00b6365c02c8cfb10f60474026802b00fe0014830802d199600fc0a3813908fa1e3c3ac8251049e2d840108d77226208a41538c50827301746f4840b00ae008c07781390eb611fc3fb88a112aa205a09cc05919f61b1c80c402d8026044c6f5805d1bd2102c02b8023023a00b409e849b1bcd00b6077847d0eae1d645e08b611fc244c468d819318a100160168081196a35dc00283e91bcd001602d8d97049e01746f4840b00ae008c077805919f60f3409c8ccb027a001423e413d887e06b46284139881603bc10c411d90f6004c0899153023a015c011805d02720b1c4038b2f00c20d641f2888310ba17d453b413b8b323a5a09ccdeb089e37a2092c07b00fe2cc40998302824309bc5a940138226004c02e805709d2256c235889320be227c276888e823b015c011805d00b636642278d9a8027004c063c88302261e6c3ef40138b62004c56180c709ee1f8a063c3b10b6a031c1d88fb910ae3a3442e40c7914a221c7468ebd0ce2187c45540138b62044c02b80230762016c02c885b0ef61f343e48013023a031c0908125089e34046cd834b1081049602e805b00b22a0442041218d2e1e1408983b1024216ac32b805d00b60164355854510d222e4287859109ce049468083fb1b35049602b802300ba016c026805901de113c2258cff1b322a041ba814b058a14fa090c6071d02195c08980570046017402d804d00b20fb47928ad9029604943ea8121027237fc077844b0e1e1a8435786bb0dea04f409d8702827b044c02b802300ba37fc077805b1b32176c288802b05122a4c4378fd305b6315209dc05d00b600ac03f85e9045624c42d3828b10dd04e622785371b3504860908fda824b152c3ce8121889e383208ec3b10ef61f2c39e85ab10e6017402d811d0c0e0dbc2a28ade823b017402d88bd0a261514466401390f6044c830886d0b62004c43940c78b6221ca009c59d0226004c03d805d00b601fc2ed86530afe0b44181401387621dec3e5873d0f9a16c40898057004601f402e807f00260c5c1bd80c71b9a113c6e240c787621dec3e5873d0c760492009c113165e0fb430386270a223a042d580570046016431f8fdb0c7a14ec1ab8f2502b2113c680834b10020484144811300ae008c02d804d00b2031c16280130ff61c746bd8775054e315a089c113023a13e43ef413380b6015c2db82e8824b20b4456880e82434604416411da4a6044e2d88688822318bc2f941099dbe199a022c59f04fa06141d580d507e61ecc2bb821d0089039e2758e7c81c318ac45740b9854a3df2000c0e10172196c0708001126e281c50f82710b3610b48e480d923f625ac74e835e81c3036427d858501ce0c2c084860723f618d487083b102ea245c494892d04ee0382084c0e709f6454406c8935074216f43db8e3b121247ec4b440e78162249427d915113ca276400080d91ee21efc383911123f60ec44ab826f0cde278c2d482ca800344441e080b109f616fc32e800107363f942fa80e712d624dc4f38a07052209bc2cd81350cb6287c21681030c6a0d043378843146e11bc28b84750889040e6ef81c3039e06ca073c3c109f602c400091510b0a3bac07389d913ca24941378f710f7e16345a980fb8cde278a073c4fb01623bac2c2915104ee0e8449489350b1a03867b887bf16a619bc499400187820ec405884fb22a20364000896b12d2255c48b85850c0e2452000c0b109f603640008a2910fa03843db8e3b1212277a070c58521bd00061d880b109f6454406c866f1e1600044f389d913ca278c49289dd0b0a10b47b885110b5209bc74d400185d61124185890904ee1ca4393872b1d8a1c1c74087150d361f0c070862b0b521e3411b856b06aa098429e82cd02960fac20780ed000e2aac00080e70e3e11d42b0831906d618ec28640e792123b143e18b8f0b0a199a070ca371f7e28d206cc9af01b247ec4a740d9816226944cd84fb22a2195413b89ad0c0e19bc4d589a10a2216a42cb842d1d363bf2061cf130cc9030630e883f0569005e00b82cc81770eb48cf866f07fd)))) (q (q (q (ReplayFast.packedGroup 6 0x11240218de3095237642268455008e377201fc03f0892006c6a580431bc6140c2808ddd1bc20324023cae5191500fe00d8d4b007e378403380471bb9019e00d8d4b00be038c109403f807e332400d8d4b0086378c25480c91bb2322c22681c91bba346402f80ac807f124400d8d4b1bc200fc0238ddd00be084c209820c80bf03c40758c4f014a322a023c0f9082e084a01fc01b1a96010c6f185010922378200dc1a3003600fc02181f31bc233246ee84171bc613fc068403f8346011c68c801b1bc233240a981150252017c36381a7189e03040218de3037a00fc645405f81c63b9a023c1b5018100fe04f86bb0dbe441c27581788037019c00d814120ad006e0338427108e017c68c84ab095205740218de3028606f40df8c8b1baa03240fe8c8b021a109c6ec8127007e0084076801b081e379201fcdd904da0cec45481ef0a8e36dc6f28d9300f20d1c46a401b807e322c04f824d00aa032c02386bb00361a8c0a88db704da099c6f282bf0e02364a033c05f1a3212a46ec8ddd00ce06f4645808f01eb12346eb4067978a123c03340c98086378c22a84a91bb1010e2538043038203240918c4f01ea03046ee40c98192313c091c1a70085032606484af1bb103260648db71bc20564206803d00aa048c3cb86c9036e3464021900b03f9048e10180c9808607045e281231b26062c0648dd48317070489984ac8247117c2f8826702463cd2064c18b191606dc68c809f008607041058065058e07fc06486bb094e3cec6f08cc91bca054c20d857c841703b47f48da483ff09546f241b78322010a0c5c0cd008501262488cc88087352c10584a7095e376402180491bc2103402a8d4b02ae36dc664803f1bc2379490682611f6d034608a8ee680932f14068845f0c3a01240218cc9094e37842578dd9081a01546a5820b0336379468c81150316008412f9192831737946648b07031635d2068c049094e37842578dd9081a352c258820b09ee084c78e8f450ab101260218cc9094e37842578dd9081a01546a58157041603440e681d903ae34646ea8c8b1632084c08a82c31e3a36940248dd71bca010449f8555223903460db80439a96082c5e2804303fe03440d684b1178a352c10584a71bc212bc6ec840d008607fc0ab81cd03b2075c1098d191baa322c78e8b19058612746d282b5021e0494197864720fd010e021820d8936375a105c0f901e203ac6ee8c4f107a322a0ffcdb7094e37842578dd9081a01546a5815703fe3ada07ec0f714c1038e20d8de4814b082c6ef80fd014a08340718467234908368d38dde8417377c5e282a105560d8417c908a840736dc0ffc2611bc907f60d18cc883e7064468c41f189560d020f7c26900b1079601c8256839f03ac5c241b98a0223da024c26d009106de0af8e7903650126211810f009106ae07c8a9c80bf06d402f404788aa011a0cec0f9089a001a0a5c8b10295065621884330d15064e1d5919881ff079c0f080ff01c5061e14281870729063e27688f6817312fc28280b882d3121408e4061a3f623ba02ec9b509de26ca019c03302d20172019c5bb204900be019802f017e01820c6c27f086e0ada0c5c25b127d06267f48b13174d05ce04489e2803b060c13e801c82df11e42d580128183057482a40318c3a0c3478f8f2e805b16b490c402b8ed2039a013c50f0b223afa012c027057a0d7401587b71c263aa44788597004a23bc0508031005a46fa013c02711e1001600280c082d3001413d4167800a15ba0b1c0050a71052e002818a828f0014221413d800a062209cc00509a904ce00289f0824b001490e411d800a0db2089c0050715044600282fa81df001456040d5800a2652063c00512ed025e00289ec803b001400e4091800a0352044c00504810206002884e80ff0014296407d800a0fca03dc00510850186002883480bb0014419405b800a20c202cc0051051015e0028792809b00144104045800a398201dc005007500d60028096804f00d47b887bd0e7a0d7447088f90a2623ec31b85430cde08c40134035800a23dc7b887bd0e221efc3a6859706320c1c1ae860b0c322cdc89b83d9041e3fcc3f8832311e623bc591865f008900c618386350c4a3dc43de87150062009c8e4834e8057182c015402d860e18d43128231004e13d41de91110cde0ec41258249069e00d4048871902861ec425c84bf1159009e3058027097e22b43d4869700573bf44784027860e23dc01583a311e2009c479402b8c160c1c31286650f7a1c4438a8325202e0d4a013c6250b2e3dc421584790f7e1ef43a687530e2a38d41a98137097212ec27483eb08ae11642d7816280470ea47cb40198292055c68140139c5219b2002c87b000a031c009880f0f8a20b2009c01900460014407886d108a183c42b882d0026031c02b807f1c721a341d888071c361f7c09282e48047017423040198026031c335868900ae008c03f807d000a0dec02d805910e6203c3108607105a1f141ae8d1719e6364404f834d022e3f8c0bb88ad0ffa1b7a002c019004e001406383b1026619ca002c02b0b46009c00c80c7000a21ec422882d001618a43f58e8b0f921a5c2e483ad009900ae0138019018e21ec422882d02e621cc030886d00563a8c1d687c90d2e00b4026d05910ce022442b402d818e20b4422817310e60184015886d0cd6) (ReplayFast.packedGroup 6 0x298c51441fd83fa26ba004c3a90011083e2158a06841b16747b39013237d01ee27c86350cba0d04002807b07fa241c239420b8d12001a101c86b140d025e04b8394840315d42c482b283ff458c8d241fd929e268c4d285e1124107ce2e385cd0a2905a6241816880770c5401d41ef838e39320f2c4830af5072e37789d68393160c51f408f8b2a023c5b687a6837347ec01241b7822a114c09441218b3604820b3c4f702cd06d62ad8a208357000401241958b5a09bc10a85950a1e195c1838629077219d43e687cb0fa21e1443b87670e2a0b4c2938fa91c3e0f3c8e3848b082a0f7439a819504660802006c00d0a81029638891b501490186030895683330c348c1418f829e0b0c00891148317045c4014131826206ca099c0db026505660c581591291062e1fb87ee82ff0e544588581050a21220b6c9f309d627ba0acc94709d6250a09eca2714862942096c9bd07ee271c27589c0817b25b405e896309da258205ecea312ce3ee43bd89691c8a257a043c055006900261868161001229641cb81830049002609a80090b660c3404381591ed6062c598838f0f123f5a043c30d06860584043839680130c341a18009072e0a0408381b280130c341a181610012398c2c0808796ce02f2004c30d02c2187432f812d00120bcc0cc906e8013058409e830d1ed6021c0ac861d0cbe05b41719117001204448f4413d830604f20b0c0251e5e05840bf926282c3063c0b0417982f200ea0cec13519a9063e8fb80248317398c1df802482ff0c340878159166105e60f28f8a82c3146c344415d92ca245c4b6896b12ce165475240978b160a14141809682b309b443f4151923633ea089c37b1d72470a05cc4f7070900ce0128a2700662b840c18025144e00cc3448ae1145202e44b18a19145647748f091ad130e0dcc5b489ff07360c1468b8e990b2e06a40d88a0d1512351406e8a8313d502e64d38a2b1d521f2434b86071dfa27fa019ca271452181c32e82fd23f618d44ef89a70616258c1d98277143228a44ff81750186165c77e892f15d21efc3db859f06820c5c5a98311061e288c51280330a1e4854506402591fe009447a818f11e20aa47468ebd02a1009648088ff0172239430788f5004a23cc21787dd11ee13ac47892510b2e11e49278efd1cea1de43df87b709161224285874d0ed2055c71a8ff309be13940788e65013a1b8c37286db16c21bac0bb90a5052e0f7a05cc02511e623d4089814311fa23c447b84e924a211e492787790a163dc43df874d0171050e34383288227009431a8367241223bc1d8915111fa181c30e865d028618d422e91f309720f0c79d8305094205d41e888dd075a044c7d040258cba050c31a91111de213d425a83b10d0e0ff447e8607004a0d9c1a0800511de0c14001817511b90096778868711fa239401288ec8287050c47b41518cde23ea0a1c14311f218642ce848d1c5d050e47f84cf11fa181c25f88f50fba1f642c88f530f7a1f0439e869b011e23ec33788f309d639d428485070bce153c23d85d90aaa3dda091c1a7024505063178e4a827b15c447b412384fa483a089c387017e10e2080c5d30b3e497207ac0ef234903b601b8b6e81c70ed418586290c09035e1d78fe5000d0346004811c819f2dd46fd84091c01032e06580ed1885032e63e80f3183100761d5801c81930df473640758cba01d2060c6010225015630c8054814b182c0bf408f8c122df2017c3ad005d020e07b808280f313dc595407589ea237a033c5ab1109017e026831a80ab0f9c88c404994ce29a2023cce5052630ba021c4ed2471006e54982c105dd001e0038cf90036405c664403f90a643c200dc1a3035a313c0cb8d191a9603c4003899719f1001e01f8dd7000e37740218de30036352c0238de10a0203e406b4007808e378400d8d4b02ae010c6f18501007e375c20984c50ec61b9c0038dd908c629f4645403f8036352c0238de102ae010c6f18501007e377420b84c50ec61b9c00d8d4b02ae010c0d58de2807f001c6ec83d1001e186400d8d4b008e37840ab80431bc614042318c8b007e1b8c53e403f8086378c00d8d4b008e378428088f7191603ac0038dd9096600fc5e086a91fc2033c2798d19057a19ac0e5813d1659001e00d8d4b008e37840218de30a020fac0038385144d001e0248ddd008e3784206803f0036352c0ab80431bc61404262875f0e7e0fd43b2805500be001a02ac5531bc9012601f80471bc2103400d8d4b02ae010c6f18501098a1d943a280f908fd011e00d8d4b008e053c02440478036352c0218de300aa377428180f9008e12a46ec84ab178a019c03a861906721ab401f801b1a96010c6f181c90356346437186e50e7e1b1489790f11bae1254664406782c212a426680551bba3764023801b1a9603e40218de30a0601d40338021007e06ac37186e90e7e06745118a29225e097c2904075807e006c6a58c8b087a1ba453e40678036352c0218de30a06376401f810104da09a46db87bb1ae9015600d8d4b00ce017c02a4067899e12ac00d8d4b178a05540a78db71992125c15a832f06e5015602384a91bb20154255803f178a1244246848f1992375c5ce82b5052a1d0439f86c50dd61a540978403049a01d418c851d202a35d2023c4a91bb2102407a403f8036352c0218de3007e011c0dc8de0808f)) (q (ReplayFast.packedGroup 6 0x4c1d8801f0352070c0d381bf034606641b9801b1a2e330458c8a7b036d007e00983b10096002400f801b80362da200fc04b001a004c00483731a8a012495883731a8a060c68b837d009a007c6e984ed09e200f2026c3731a8a060c68b837d02f61b74372804d1ba6076457c8cf2809b1b7437286e10d7a01340ea8c89039e3f846e284ef095207b40ab8dce809b1b7c36988c919e5012607880eb189a322484581631bbd00f66a28d17015a00f466081d5092232246e781570719007e0ed81d9191233cc04f811702ee1b7c36988c880374ac45c78b510fee295a009c04b001a060c8f3801b0bfa0e641c98285035206c408c803306e618dc00f829f08ea118c8b084651666004c6e984ab203d007e0f184b103b9006e0c1923f003606a40fc8395018e0e4c458858b050a0a7c577801f07a217dc7d184870946017a00fcaef07ae123402d8486803700348f38ecf06e6060c91f801f003601240ee84af2276092c02689c9148e0234181809509ee121a026cd451912345c6dc923f2276092c6c882c7007e33040d7811b0936025a024c0e508c62b3c25d401b803e11d4006804b23ce3b3c0198373030648fc0f18ddf08c644ec12580131b72374c12c84ed2561004e1b992b113922d4427689190b5a380c009840d0035007e006804b23ce3b3c0198373030648fc32f804903c6078455a85711bbe09645b1848d091e12445d083390996007c02689c9171e2e6c2f08434809b374c2818d44809313a48f3837303063b3c025800d09ee013425184a711d61c8c5c18048809b0dcc3a7807713922e3c5a884350bc22d8a024c04903f9012e31a83bf1e0100f668b8d451dd233ca00fc5b501b6059a006c183235a09cc7cc861b077648fc00f8281001a17f42fb85b7035e133c86c800f05c2118435282e8801b00340c191ad0bfa3e6430d837d007a47bc344403d971e0dcc68b81a9035e06c46a28cc1189a02740a781b6801b186c0c191ad0bfa16dc14080df007a3a141bb8a4b001a06c46ca403d809600f430d82731f32060c8d683bb247e007c18285f70736013450d860d0bd22694505862905ed01362f48209073601340298a771305014e1cd805312561fcc1ab86b30869014e31485dc809b0e6c53b89a2809700f40c183bb247e13a4025866b0661012e14080df0cbe01f4742804d0b9e3a4201ec2730c363e640c191ad077648fc00f85fd0b6e00f42748eab1272012c0318998809709cc01e85b7030646b42fe84e91d5628841dd923f1f320c1430d801f00a624e403a87bd0e2217dc02b839b009629342758a5c807b00f43db807584e6186c7cc8183235a0eec91f801f0bd20e6c33340538502037c32f807d1d0a037427b85cf22dd00f630d82731f32060c8d683bb247e007c2fb828106fa00f402b8075124225ec02989ce80eb17a449c8a210e261da4182839b00c6266446188bf1482183c72a86631d6a2a243df87bd0bce122c24490170cd21c441a98323046208447588f8d05d60274051829880c726442fb805300af0d5c35992b080a70c143f9403d830646b42fe91ee803f17f42fb83bb0b6e0a0488c86330b3a3a841f280c1015e0ba200dcd9d00a6374c6b18d9d18b60554129803d20d1001e00386450651001e00f801b000e015c34485c51289015e00f801b084e04340b58819028e001c9318eb100ae06841b986810632479c1958037179e332c0f8815080af0084340803504d6082c0ff837302c200dc6bb828d13e9007e82b801b8036007c26980570bb5007e00d816b236e176a00dc00702d61914344821b0b6625140fd4007800e023c03a80630fda05ac7eb83731ed21d848db81ef15e6206418c824d04d604d400d84bd0bfa18d48c187250d120eb41d480210196405c6828ce5003e30ba065ccd5196630ac00fc28f02b1006e73591490352069c065801b19da246c65c401b803e405c6308ce719c633dc67a8c2d0a3e0a3c00d401f998633146588cc7184610fc00f408f82d618dc7eb83730ec207ec40c80310b7208d203ac075000f191403181a9000d01d604780d10fda3bc403a92ba81a316d43448189174e15fc0e38e910201023e031808f0352082a047c16b20aa16d432e8ef100024aec2e5818d00f5018e3f6816b097e07a41cd823b0c3a0344322821b221a1a241578af30b660de432e83c1077e19dc04a826d04d6099c2e19137023e16e425e830f00c645240008af10006017a031c3eb22e2175c8b5858f0066023c2c68105142222544af80631425041611184eb1d81023e49b8a3b142a28dc10789e7011e28c2068c241047604140f78af301a2042c0b581fb047a1fb41e291b71ed2099c9184241820a05ac3cd81fa821705ac08281fb0b021ee411d810b04f24672085c23b097e04140b581fb047a07a41d88241147e28a40858a1e848316340e4810b168108f67cc919b1e5e4974931410b89da29ca082c1f90476042c0828fd70c8608f41b3865d07360cb41588562847b0f1c0c88f9a8477133c1b9423982be099c1bc423384d62c6a117c93313160e8c51b422d8836104c290422b8ee21f0c27042298b5614920b6c3011da5010e021816c84473a4c34b8f2901cd03e607c81eb0dca2d8404d856108f244c210ecc950a0a324a10dc6451fad05f6149817c843316b483342159d261a5c270408d811a043c1228a468427) (ReplayFast.packedGroup 6 0x283c7b887bd0e2200bc00e8367125604044c18327134500be01a81430096284c7b887b71c76181c0528095141e165c31a85b30cba276c012894523f60ec44af89a31f4e1dcc185878701860264508817502e20e6c09a8341061e0c44912892b231221242cf800f015200bc7be81b306760162025c035014a1d342cb814309d611e47f98e3507b202d407386071ee2494402f8e750f6e12fc26180f10bda1da47be8e55009605c401281eb13d613e4372837301222d842ff80dc81cf050c07389e502130bf401240e78286029404a8a2f0a1e00d42cb87f5037225a2052c03502861db43df8f7114263e4c07340958c32167401a859702861d3404a8a131fe60f647174095806a165c04a847924a2042402f4095806a3dc43de86070c3211741828635028616cc4d180a5062e0d9c49589db02ea025401240a58c3216744c180a5073e032c4ed41098b3a14148aa83d91e31001632e8003000903be06c89be804f195401340bf8d0e3bc202bca1f16d62612022caeb143d00ee6fe8c5b087e382a00ec05701960eac2cf8025001a060c76787a3021603bc00e81d90212159401d8ff10366126c77c403b8bfa17dc06581850756197c05f803b106e0f5477c85730c9a07cc1039162803b009400687a301de3b3c00e919b030609f41d5816d021a1cbc02287e703be1e44861826b03250436065810923b103be1d5919b019607dc09186bf01de135c8ec410b804a00343d185fd019617dc3238109899e032a082c06d12ad037e51992b1254627a42c889910612183c06f896d006e38da06fc5b705f2037c8d240e381c61a1c316867f0049038e4f48881132224e451982971c4d037e343807f004a02c44f4899106124a8c06087c10d361edc71d87690f7e1d3406f8a330c2a09e417c80250c7216dc8b5847501c613a419888cb2452133c2a68fae81c716441448f7f0212142c1168157006a47442638827214d037e17c85b71df207d41ec847522aa00d2060cf531466030418b92a31ef22642060c1c91f9a24e2058c4ed012e13b42b38ebd047e159c34380c101620ed40448055168604ec49040c18ace02c40558a771c8a2d0a058c99b0c52184c72289da812f3a3401a407f8d0e009450f800d00fe025c4c2407f943e277451080550b1a038c4d24063885610b4522405d8786444201ac035140d01561d680de806b01544c0860f006a009402e89fb016203648fd89d90406030c4ae405d806a27f402a802500ba18b45b9807f0d0e19fc4ec820314022aa44ae405d806a27f44ff84eb0b6601544c0802501962764101830904563b144a283b123f617bc4ae4055804a00d48fd84f923ee27644fe895d04ee16cc8a88945140a26841d88607061605d449483171402143c2c887731ea6280c3df866f0e1227ea01aca09004a042c01a919b00c500d6085800d00ba1f2434b80c1020a0eac13e816d0196281c7a98a0100aa083477c81a51cd604e401a813f0ac90416082810c818319ac02e87c90d2e042c0068a0702c6030408c811c818319ac085800d02c6018e03181830c2d018e02e87c90d2e042c335868902360304031411b940e01f408e405d8216046c1d8800d00da047c59e8ea91d4626e44db8e4500b9046e08d81290a62042c006905300d904a6503810b03063e043e486970232042c70d8f810239047e085800d1f4a01b208eca07020a3c9c494411b821600343358b548233183c4c0410d940e27f453b89fa821726844ec8a0702161f144c0410b93422764503810b0742038a085c3b5140e27fc4948317140218342c886f913f9037e13c859f05f20acc1108f4f02da18c409c80df048e48d491883c703b6075425c40df8c3a489426d811d01bd04164c085c1140d04060658fe481ef30ac80b8c2e81cb108c25040ad95aa003c2e380ac81a3045c06840df8c9a050457640ab873e02aa06ecd15214a312a022c1b31146011206dc07d0cc103460a6918d081a3eea065c0130049031e006802481830ea40b040bd84ca007a057c14901ee07ac16186e300222e62056c0550b3a00d47b382690bad028e09a8fe4812f28844ee87c5134902460468b8f00fa2ebc5a8809113920bf403a890d018616cc4b98389012b0ec44a24091811a47ec5d7408da5622e3c03e8b5114ae3a6477e84350f6e19bc7098b6909da3af4046408f8b66251203ec60713ed01de03e807716d101f6337808d0a222e3c03e8a570b2e10b40478baf23f603644e485a90c962432047c0b1175d01f652b866f2562167403e8b68811b262c4d5835d146901f65c78fb509da3a343de8ebd0c32262c4d580a5146901de5c78a570b2e0e6c03a807725621fdc2768e971d1a0ec421a8ebd0cde08bc0488f5a80ef0cf403acb8f01320e7c52f406d80262dcc0c1806d061a466c79783a923ce15e42c08283050a058492083b109b60574112808503ea041c54a813102f101b64b5801316e6252c307806d076202f43e486971dfa2572036c01316e6258c4b6896b1d9e245c1d18e270f6e384c05e825909da29dc035cebd12a6257a031c29f1e5d00ee189803a80bf13ac1118eac80af47c4012405381ee063a00ec59f0039013e02781e4809b0594119404b8e16263a024c15302521b0c39f8041082601aa01ec21d18e1007e04d86a700da02da00dc14f2205004e00982fd0d11004e0c1837d0096))) (q (q (ReplayFast.packedGroup 6 0x640058689003e00440129017195e1e840498cd3026e14ac078801b1946074c0e88ccb18be02bc4718021236e330200dc071119100660008011003e1a2400c9017195d006600084a300221a2424684d1202e2e746668ccf0812006466091b71fae45242ed40198002405c26884cd026e2a3c0288357012203f43c1802102220f1401b8cca802300040128689002200640e681971941006600080110d12006c65081ad00020044344801b1942336c00f8ce1185e03c40d7820b0922340c00c849b19fa104c0f5817d0dce33943b1804d098e33cc31d8d068037000401e801b0d12009400f81d703b223ac02081af18be332c6518cd3013e055c02e404180021a2401281d7003e0764475800b041600040d981d7171a076400980411a3631446f6820502ae00040f589c325621b943fb8a968083000401b8ed1014500f6000801b0d12009400f81d703b2353461e8c71195e056c0d7820b0116008400991b7036a351409a807480370004344801f003606b4657401b80021a24012801f03ae07644758065001606b40d88c5f1996328c66987a1041603ac0ab8911175a0dfc5ce80cf00b23adc66b826119810046000801f004a1a240058011008e006c0eb81d918e23194475814f022a00f402989110ab22eb46478c911932010428f89eb0a3a31cc8bc808280a70004344802503ae007c6388c65183a017c16b401b80021a24012801118c6076c67d804719b6045400f8ce109d2014c84581b1001a082c1bf89e913ba276c03485ab085e1d4c22d801a80a7000434480250022007c670804719b6014c617405f813a04545b086c50dba429c1c1817705120c641be80d680a703c44f54047839a074463140118002049c00f80250d12002c00881d3039a338467d8a8f01d6066c617809b0586008473280f910461b8c3728d01058e2f045b0810f017a33aa008c0010022082c02381b1018a007c01288eb0002007c344802500a634346a68c3d1abe04540a98013006e0af435380b30d75014e00080250d12053c0298d1b1862026c02ec013006e0af4411405380021a24062801f171a27aa023c001003e009434481d919c2336c07589ea8023000400f80250d1200440ec8ce119b603ac000868913d63382008c001024e007c1cd81b3018a009434481dd00ba343468d80eb029e497c37286e90d8a1c340238d17063a42dc0a280530022343c0108823057a041a023c001004a007c0ee86890472011c6888021148e0944178405d8002031400f8689013e01746a680eb029e2bfc6dc8239008e291c411405d8002045404f80c5003e1a241bf81770dbe1b7436386e50fc201640538d4480b3000401286890472011c16f8a470209011e0af91b6803f0004012868903f2071c0e281bb038206a40d181a70416016467d8c631942336c617809f06fe0454074808b114e008436f86e10d8e1af435887e1016e007c679826b008d016600081a90416069c0d18025037607140e381f90d12405c62f8ccb194630ac1bf811701d2022c45380210dbe1b8436986bd0d62062c5c4801f1982099c65b404b987e275462640338d0a053436f86d30dfd00be00083c8805715c4246803a804f000450b4017800225b2005c0330002002c4978017004a00344ef8a2b1452269c3e28055130d002e0008017004a00344ef8027145628a400585ab0b4a00aa013c0011546031c00bc0330002005c1be88c51432258c0008a2b145224f449780270f92475c751802b941a3914512402794521a5c1c08987062e3d4c5114017804a04140008631004a28a451589df0b5a0074018892f0426261c4d385990c1e18a47a44003810a2c9c7d740018002000c0a18a26800718e40014005826a18742118926800700cc000c1b9004e0014000865d000602fc06591110b6601ec1e14001800200d42cb8027017e032c06d87bd0e2a024401280d9011e0ec4337802b13ca01844f1801712f900ae06d87bd0e2a01f4055830b018625a44a58533202e2a2200bc625005d00160d58026800300d40dc8027002e0f64548866f146e44441d88635017e28ec224896b0096279c01580ef00020c2c00280910e8e2cdc518404b943e0074025893702421c5a015c05d004d005e01a81b912d6009c3378a370c6a02fc50f84490cba005c2cd8593126e28c40018619062e11741b9802501de01dc74382371b121234818805a802f287c21680270cde28dc0dc896b0b52144488883b10c6a196405f844900561c5c02589e704ee1e541ba80250e961c140778001088e08dc1448016809702fc51d862306ce263c04889af005f08dc932402b96a609dc06589e6804f04240dc802713ce00d450a8a1f09d6050c4b585af04ee00bc1ec802b0b36164c49b8a31062e186422e802509f226bc1068373012228dc7438d8c805711e432c8ff31c821d2c2f5802a805f009c4f3896b04ee28542d7803508f2287c27586590096009427c802f17b23902025c58f0b263c64518402f804e279c4b58277142a16bc01a8479143e13ac32c8063028628ec43a88790f8e26bc926830b166e28c4287860907b61d4492187f5242a192c074876f0d361c5c3d7877f1caa142c0378eb702fa15542914027828600d42cb802f143a282c7b8842b0f7e1d347f983d9021227740dc89610b5e09dc0138b37143500be01a86350286029404a804b1426) (ReplayFast.packedGroup 6 0x9427b8b4b026a05a44818015065a021200bc013000a012402a80bb004a18c40c084cf00b5003e0008651000a012431c800b143e279c50a842f005626bc2ef856d0c520c2c3b787550f961c545a58357006a0d44272822901a2003a009c0250026002400c8013004a005c50f89af000a012400d83571695006e005800109da00143b587cb0e2a18a427b804912f20d4409b88ca802f004c50f80010016005c2f388b70069005e002804916960d5c267800b0002177c3aa80130ca200644bc86310ce21f2c38a801f09760fac00d84db046223044df8067002d006e0028049099e18c425d83eb001600042ef87550026194400d80350452293a00fc0050002004c32886710f961c540248b4b06ae00644bc813706a226ba00dc0010b4a00140248b4b11661cbc26786150016177c3aa80130ca2006431884bb07d639ac20280351df2436401c8519085a1e2c29284c9035e049410089408033004c4f340178a4a00d2009c01701560014024801100320c2400d801300ad006e00080050092002c276821514ee067c3e4806a803300040058985129613b410a87c90059005e000800b13ba13b400b89e3012e3af200bc00113ba00140248e4513b63a6401a401380fe01ca008c001000a0124005807f01620092007c16f0015001e86c83d91fe600d2000c03500420014024800700e21ef438a87bf1d0200ec0128b4b06ae000427b866f0172232c02383eb07f2010c09b813f0c560384185835306a2005c11883b100e90006002804900de002c010800700e21edc3b484cf0f7e1d342cb803b007a009c75a8ff30bd60f6490a8ef91efa005c00080e2800f01bc0128183000a012430b8025001a01b400e801904de00842cc800b00360e8c71387bf20ba009c01a81210cde011a002c329001e001c0058005143a010427680351d1a3bcc75e866d146a16b44b480890049003e02886390016032c00784ed00a5003e31c800f004a032c00380050016004400980350fee3a34339837f1d7a05ca009c6390196014a008c6390196001c31086070c723874029400f8c72003c005802509da004c029400f8c42001c007855d0d3219b2007c025000e18e40098005227a169407d80070c72001489e85a5009a19bc4d54007804a003c00380210016287c2768329003d003e27b832900090026015800d00b9001e1948005004a001c004800b09ee01a4004802100c213b42ef8def1ac600cc3b7804b057a325c01a8e55007e0672003c02500b200440d181f903ee001c30a84cf21b20e14481915d1f5e09ac20e4007834606440d481a703f207dc02480050b6a003c548800716e23df425a80d707f203d2003c5b503ee001c266808101ea035c19d80d524c63652007c0050b6a01242468499001e1674043852f04d21752007c00f096e03340278af0802307040d181f903ee13dc0028329099e4364008856480b3068c0c881a9002601dc0a5805903820e4c2fe84cf09760f4486c40598352016403bc1c7037e232c0094011802202b202cc1912076004c0d1805902fe033403c821e80b306440d483930bfa22c40c3903b001a079c09980fe80571bbc02c802a80eb04449024073879601ba01bc03701621bba000c00101bd01c600080c080ab000402a406f80022882034c0010395019600081b480c7000486440618002271202fc00104b101760008b4680b3000406440538002270a01bc001006d014600080a0809b0004113404b8002376a024c0010d11011e0008a38808700044d84041800228f201dc00113d100ae00089f88043000451f401b8002264200cc00112710046243861501c90016000801b003202d400880250d12002c00f8319026a335480b8d05002600d401982bd0042383c0a9812f0d862f043538c97019a034c0158005090d008600086890022006c0128019002600cc01a801f026a335480b8d05027e0c6405a84cd091a044401d802121f603cc17a8d6280670004076401f80020dcc00f401b80024ac400584ef000200940098b808033000400c8011004a1a2400d81a7007a358a00dc0010d1230f40fb81a90322068c1058c311856006c617891b06320c74190804a803704540fb81bf037a314460e8b1906fe05dc36f86c7216e3134003823918b2310409582c70632044c08240198002004401286890016006c00c803318b6004c021813d044e04b2019c033007b000419840338002066c00886891a0a33546908115006615645d68911084e380c6fe8e110092383a019c001006a1a240cd8d2103d2002c2b88e0b095211e42468e031bfa0a5410b90f0803f02346e9401b80021a24008801b03360cc462d401b800204dc0f48011004a1a240f081df0036082c0d781b101ed006e00081e900220094344800b073600640d98073020500660f481ad09221c82008c001003206bc1058689035a12440cb8011003e13a40058135093600d400d8d5f1a1a30f46aa814d022e027437f843f00663fe4368850b0dba1ddc453837d2545006e0008019026a1a2424881970022007c005801b1536024468b908120fe121c485401b800200440a48019093604d434481ad0922065c00f800b18b2314c5848c310826232436c8749098e006c24380912102313200dd07f093d00660008011026e007c344800b0032405c65787a1003630ac2ac8bad12221794493401b8002)) (q (ReplayFast.packedGroup 3 0x1c318800900fe00040118031005d00060008009000a012403f89610006001c00e892d0b322614022860f0c222692004c00300120004009800a80070094003800500920004005800d00da18c4018801d0cbe287c4c78937135e13b40ca8a310c2a133c30183130005002600780090049003e01a80070002002c012800d00da017c2d684ed1de600a2003c007002a018a003c00b001e001c00080170022004e3fb80348023003c2c68001002227744d28961043224b2003c00f0026000400280490016009400a8135006a165c3fb8a0b0ada39ec0034015800a0124000800b006e0192007c00f0026001402486310016) (ReplayFast.packedGroup 0 0x50092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27541 : (runProg 6 (evenMask 217) (s27541,get4 s27541 0) p27541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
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
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5960 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [48] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h91 h96 h106 h107 h110 h112 h116 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u110 (R u106 (R u78 Z2381 78) 106) 110)
  have u102 := (R u110 (R u106 (R u78 Z2392 78) 106) 110)
  have u126 := (R u110 (R u106 (R u78 Z2393 78) 106) 110)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u107 (R u106 Z2112 106) 107) 121)
  have good : Claims4 f s27541 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4196 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z833,(R (R (R Z5592 u32 32) u96 96) u102 102),Z833,Z833⟩,⟨(R u107 Z1805 107),(R Z6672 u64 64),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2941 121),(R Z7826 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z163 68),(R (R Z4467 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1064 117),Z6006,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2056 u56 56),Z6984,(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3260⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4990 u15 15) u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u120 Z1224 120),Z6250,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2461,(R Z7282 u64 64),Z2461,Z2461⟩,Z3506⟩,⟨⟨(R u78 Z627 78),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1469,Z6454,Z1469,Z1469⟩,⟨(R u117 Z2745 117),Z7568,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4306 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,(R (R (R Z5631 u32 32) u96 96) u109 109),Z901,Z901⟩,⟨(R u68 Z1853 68),Z6734,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u1 Z187 1),(R Z4632 u109 109),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1105,Z6062,Z1105,Z1105⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z7052 u64 64),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,Z3352⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1305,Z6306,Z1305,Z1305⟩,⟨Z2581,(R Z7396 u64 64),Z2581,Z2581⟩,Z3586⟩,⟨⟨(R u78 Z690 78),(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1509,Z6514,Z1509,Z1509⟩,⟨(R u117 Z2786 117),(R Z7641 u116 116),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4364 u91 91) u126 126),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z956,(R Z5697 u102 102),Z956,Z956⟩,⟨Z1940,(R Z6817 u64 64),Z1940,Z1940⟩,(R Z3075 u64 64)⟩,⟨⟨(R u78 Z268 78),Z4690,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1135,Z6132,Z1135,Z1135⟩,⟨Z2259,(R Z7127 u64 64),Z2259,Z2259⟩,Z3390⟩,⟨⟨(R u107 Z532 107),(R Z5146 u126 126),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1338,(R Z6342 u116 116),Z1338,Z1338⟩,⟨(R Z2660 u116 116),Z7441,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3644⟩,⟨⟨Z738,(R Z5463 u91 91),Z738,Z738⟩,⟨Z1599,(R Z6564 u116 116),Z1599,Z1599⟩,⟨(R u117 Z2847 117),(R Z7711 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z990 4),Z5903,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2008,Z6907,Z2008,Z2008⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨Z329,(R (R (R Z4924 u15 15) u32 32) u96 96),Z329,Z329⟩,⟨Z1177,Z6194,Z1177,Z1177⟩,⟨(R Z2316 u46 46),(R Z7201 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3446⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1404,(R Z6400 u64 64),Z1404,Z1404⟩,⟨(R u53 Z2724 53),(R Z7486 u116 116),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3726⟩,⟨⟨Z754,(R (R Z5515 u32 32) u96 96),Z754,Z754⟩,⟨(R Z1738 u42 42),(R Z6626 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u57 Z2916 57),(R Z7762 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4078 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4252,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5597 u32 32) u96 96) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),(R Z6686 u64 64),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z2948 57),(R Z7836 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z167 68),(R (R Z4506 u102 102) u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1076,Z6020,Z1076,Z1076⟩,⟨(R u57 Z2100 57),(R Z6991 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z5029 u15 15) u109 109) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),Z6262,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7302,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3545⟩,⟨⟨Z637,(R (R Z5346 u32 32) u96 96),Z637,Z637⟩,⟨Z1475,Z6472,Z1475,Z1475⟩,⟨(R u117 Z2750 117),Z7580,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4314 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126),Z911,Z911⟩,⟨Z1871,Z6745,Z1871,Z1871⟩,(R u57 Z3012 57)⟩,⟨⟨(R u65 Z207 65),(R Z4649 u112 112),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1116,Z6080,Z1116,Z1116⟩,⟨(R u107 Z2224 107),Z7074,(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3359⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z5115 u32 32) u96 96) u102 102),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1313,Z6314,Z1313,Z1313⟩,⟨Z2605,Z7412,Z2605,Z2605⟩,Z3594⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u78 Z1532 78),(R Z6530 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u53 Z2819 53),(R Z7666 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4378,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u91 91),Z5738,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1977,Z6834,Z1977,Z1977⟩,(R Z3100 u116 116)⟩,⟨⟨(R Z302 u15 15),Z4699,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1148,Z6148,Z1148,Z1148⟩,⟨(R Z2267 u43 43),(R Z7136 u64 64),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3417⟩,⟨⟨(R u4 Z551 4),(R Z5177 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1347,Z6350,Z1347,Z1347⟩,⟨Z2665,Z7450,Z2665,Z2665⟩,Z3651⟩,⟨⟨Z742,(R (R Z5493 u91 91) u112 112),Z742,Z742⟩,⟨(R (R Z1604 u91 91) u96 96),Z6578,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u120 Z2895 120),Z7720,(R u120 Z2895 120),(R u120 Z2895 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4449 u32 32) u96 96),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1008 68),Z5962,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2024,Z6935,Z2024,Z2024⟩,(R Z3183 u46 46)⟩,⟨⟨(R u4 Z335 4),(R (R Z4950 u15 15) u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1181,Z6210,Z1181,Z1181⟩,⟨Z2401,Z7218,Z2401,Z2401⟩,Z3472⟩,⟨⟨(R u68 Z589 68),(R (R Z5244 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1419 u32 32),Z6412,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u53 Z2729 53),(R Z7500 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3733⟩,⟨⟨Z758,(R (R Z5520 u32 32) u96 96),Z758,Z758⟩,⟨(R Z1761 u102 102),Z6634,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2922 57),(R Z7781 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4138 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4266 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z869,(R (R Z5603 u32 32) u96 96),Z869,Z869⟩,⟨(R u4 Z1831 4),(R Z6708 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2955 57),(R (R Z7852 u64 64) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4526 u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1090,Z6030,Z1090,Z1090⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z7021 u64 64),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,Z3323⟩,⟨⟨Z387,(R (R Z5041 u15 15) u112 112),Z387,Z387⟩,⟨(R u121 Z1271 121),Z6282,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7331 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3566⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R (R Z5351 u32 32) u96 96),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1495,(R Z6489 u64 64),Z1495,Z1495⟩,⟨(R u53 Z2758 53),(R Z7587 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4326 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R (R Z5641 u32 32) u96 96) u126 126),Z917,Z917⟩,⟨(R u53 Z1888 53),(R Z6778 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨(R u65 Z219 65),(R (R Z4665 u112 112) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1123,Z6106,Z1123,Z1123⟩,⟨(R u107 Z2234 107),Z7085,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3376⟩,⟨⟨(R u78 Z472 78),(R (R Z5121 u32 32) u96 96),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1325,Z6322,Z1325,Z1325⟩,⟨(R Z2609 u116 116),Z7423,(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3613⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1553,Z6544,Z1553,Z1553⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7685 u116 116),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3864⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4411,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z976 4),Z5751,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1986,(R Z6855 u64 64),Z1986,Z1986⟩,(R Z3104 u116 116)⟩,⟨⟨(R Z307 u15 15),(R Z4722 u126 126),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1157,(R Z6162 u116 116),Z1157,Z1157⟩,⟨(R u107 (R u106 Z2272 106) 107),(R Z7162 u64 64),(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,Z3424⟩,⟨⟨(R u4 Z560 4),(R (R Z5214 u91 91) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1364,Z6366,Z1364,Z1364⟩,⟨Z2674,Z7463,Z2674,Z2674⟩,Z3682⟩,⟨⟨Z746,(R Z5500 u91 91),Z746,Z746⟩,⟨(R u65 Z1689 65),Z6602,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2905 120),(R Z7730 u116 116),(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4459 u32 32) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1032 53),Z5974,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2028,(R Z6945 u64 64),Z2028,Z2028⟩,(R Z3234 u64 64)⟩,⟨⟨(R u4 Z345 4),(R (R (R (R Z4979 u15 15) u32 32) u96 96) u102 102),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6224,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2415,Z7242,Z2415,Z2415⟩,Z3491⟩,⟨⟨Z599,(R Z5297 u112 112),Z599,Z599⟩,⟨(R (R Z1441 u91 91) u96 96),Z6422,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u117 Z2737 117),Z7516,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3741⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5564 u109 109) u126 126),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1788,(R Z6650 u64 64),Z1788,Z1788⟩,⟨(R u121 Z2930 121),(R (R Z7796 u64 64) u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R Z4158 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4290,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),Z887,Z887⟩,⟨(R u4 Z1837 4),Z6721,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨Z175,Z4543,Z175,Z175⟩,⟨Z1100,Z6046,Z1100,Z1100⟩,⟨(R u110 (R u106 Z2179 106) 110),(R (R Z7036 u64 64) u116 116),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,Z3335⟩,⟨⟨(R u1 Z405 1),(R (R Z5075 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,Z6296,Z1288,Z1288⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7361 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3579⟩,⟨⟨(R u78 Z686 78),Z5407,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1499,Z6502,Z1499,Z1499⟩,⟨(R u53 Z2762 53),(R Z7617 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4350 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z938,(R (R Z5646 u32 32) u96 96),Z938,Z938⟩,⟨(R (R Z1919 u102 102) u109 109),Z6788,(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,Z3052⟩,⟨⟨(R Z250 u14 14),Z4676,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1127,Z6118,Z1127,Z1127⟩,⟨(R u107 (R Z2238 u105 105) 107),Z7108,(R u107 (R Z2238 u105 105) 107),(R u107 (R Z2238 u105 105) 107)⟩,Z3384⟩,⟨⟨(R Z514 u15 15),(R (R Z5126 u32 32) u96 96),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1331,Z6330,Z1331,Z1331⟩,⟨Z2634,(R Z7433 u64 64),Z2634,Z2634⟩,Z3635⟩,⟨⟨Z734,(R (R Z5451 u91 91) u102 102),Z734,Z734⟩,⟨Z1571,Z6552,Z1571,Z1571⟩,⟨(R u117 Z2843 117),(R Z7704 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4426 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R Z5836 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1999,(R Z6877 u64 64),Z1999,Z1999⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z321,(R Z4732 u126 126),Z321,Z321⟩,⟨Z1163,Z6176,Z1163,Z1163⟩,⟨(R u106 Z2284 106),Z7182,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3430⟩,⟨⟨(R u4 Z566 4),(R Z5227 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,Z6382,Z1396,Z1396⟩,⟨Z2690,(R Z7472 u116 116),Z2690,Z2690⟩,Z3690⟩,⟨⟨Z750,(R (R (R Z5509 u32 32) u96 96) u102 102),Z750,Z750⟩,⟨Z1712,Z6617,Z1712,Z1712⟩,⟨(R u120 Z2909 120),(R Z7753 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩,(R (R (R Z4069 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z4463 u32 32) u96 96) u126 126),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u117 Z1053 117),Z5990,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2032,Z6962,Z2032,Z2032⟩,Z3247⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4985 u15 15) u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u120 Z1212 120),Z6236,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2446 107),(R Z7256 u64 64),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3500⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5325 u91 91) u126 126),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z6442 u116 116),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u117 Z2741 117),(R Z7551 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3759⟩,⟨⟨(R u78 Z786 78),(R Z5586 u126 126),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u107 Z1796 107),Z6662,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2935 121),(R Z7810 u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4179⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4198,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5593 u32 32) u96 96) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1808 107),Z6678,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2943 121),(R Z7831 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z164 68),(R (R Z4468 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),Z6008,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 Z2062 120),Z6986,(R u120 Z2062 120),(R u120 Z2062 120)⟩,Z3261⟩,⟨⟨(R u68 Z367 68),(R (R Z5004 u15 15) u109 109),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1229 u96 96),Z6254,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2463,(R Z7286 u64 64),Z2463,Z2463⟩,Z3531⟩,⟨⟨(R u78 Z628 78),(R (R Z5341 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1470,Z6462,Z1470,Z1470⟩,⟨(R u117 Z2747 117),(R Z7576 u116 116),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4309,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,(R (R (R Z5632 u32 32) u96 96) u112 112),Z903,Z903⟩,⟨(R u68 Z1857 68),Z6738,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z192 1),(R Z4638 u109 109),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1108,Z6070,Z1108,Z1108⟩,⟨(R u107 Z2220 107),(R Z7067 u64 64),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3353⟩,⟨⟨(R u65 Z427 65),(R Z5099 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1310,Z6308,Z1310,Z1310⟩,⟨Z2582,Z7398,Z2582,Z2582⟩,Z3589⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1518,Z6524,Z1518,Z1518⟩,⟨Z2806,(R Z7642 u64 64),Z2806,Z2806⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4370 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z964 u91 91),(R Z5729 u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1945 u46 46),Z6819,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z3088⟩,⟨⟨(R Z277 u102 102),Z4691,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1137,Z6138,Z1137,Z1137⟩,⟨Z2261,Z7129,Z2261,Z2261⟩,Z3412⟩,⟨⟨(R Z540 u91 91),Z5147,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1339,(R Z6344 u116 116),Z1339,Z1339⟩,⟨(R Z2661 u116 116),(R Z7442 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3645⟩,⟨⟨Z739,(R (R (R Z5481 u91 91) u109 109) u112 112),Z739,Z739⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z6566 u64 64),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u117 Z2848 117),Z7712,(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z999 68),Z5954,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2010,(R Z6916 u64 64),Z2010,Z2010⟩,(R Z3180 u64 64)⟩,⟨⟨Z330,(R Z4938 u15 15),Z330,Z330⟩,⟨Z1178,Z6196,Z1178,Z1178⟩,⟨(R Z2318 u46 46),Z7205,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3469⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1409,Z6402,Z1409,Z1409⟩,⟨(R u53 Z2725 53),(R Z7487 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3727⟩,⟨⟨Z755,(R (R Z5516 u32 32) u96 96),Z755,Z755⟩,⟨(R u106 Z1740 106),(R Z6628 u64 64),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u57 Z2917 57),(R Z7767 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4116 u15 15) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4262 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),(R Z6702 u116 116),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2950 57),(R Z7841 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4512 u102 102),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1081,(R Z6022 u116 116),Z1081,Z1081⟩,⟨(R u57 Z2102 57),(R Z7000 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3317⟩,⟨⟨(R u68 Z377 68),(R (R Z5030 u15 15) u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1248 57),Z6266,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7304,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3546⟩,⟨⟨Z639,(R (R Z5347 u32 32) u96 96),Z639,Z639⟩,⟨Z1478,Z6474,Z1478,Z1478⟩,⟨(R u117 Z2751 117),Z7582,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,(R (R (R Z5637 u32 32) u96 96) u112 112),Z913,Z913⟩,⟨(R u53 Z1874 53),(R Z6747 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u65 Z208 65),(R Z4653 u112 112),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1118,(R Z6094 u116 116),Z1118,Z1118⟩,⟨(R u107 Z2225 107),Z7077,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3372⟩,⟨⟨(R Z464 u42 42),(R (R Z5116 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1315,Z6316,Z1315,Z1315⟩,⟨Z2606,Z7418,Z2606,Z2606⟩,Z3595⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1534 78),Z6534,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u53 Z2820 53),(R Z7672 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4390 u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u91 91),(R Z5741 u126 126),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1981,Z6836,Z1981,Z1981⟩,Z3101⟩,⟨⟨(R Z303 u15 15),Z4700,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1151,Z6150,Z1151,Z1151⟩,⟨(R Z2268 u42 42),(R Z7144 u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3418⟩,⟨⟨(R u4 Z554 4),(R (R Z5195 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1349,Z6354,Z1349,Z1349⟩,⟨Z2668,(R Z7452 u64 64),Z2668,Z2668⟩,Z3671⟩,⟨⟨Z743,(R Z5494 u91 91),Z743,Z743⟩,⟨(R Z1605 u91 91),(R Z6594 u116 116),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u120 Z2899 120),(R Z7721 u116 116),(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4450 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),Z5966,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2025,Z6940,Z2025,Z2025⟩,Z3211⟩,⟨⟨(R u4 Z339 4),(R Z4951 u15 15),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1182,Z6212,Z1182,Z1182⟩,⟨Z2403,(R Z7226 u64 64),Z2403,Z2403⟩,Z3486⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5245 u32 32) u96 96) u126 126),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1420 u32 32),Z6414,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u53 Z2731 53),Z7501,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3735⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z5534 u109 109),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1765,Z6642,Z1765,Z1765⟩,⟨(R u57 Z2926 57),(R Z7786 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4140 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4270,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z879,(R (R Z5605 u32 32) u96 96),Z879,Z879⟩,⟨(R u4 Z1833 4),(R (R Z6710 u64 64) u116 116),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z172 68),(R Z4528 u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1093,Z6034,Z1093,Z1093⟩,⟨(R u106 Z2176 106),(R Z7026 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z3325⟩,⟨⟨(R u1 Z389 1),(R Z5042 u15 15),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),Z6284,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7342 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3572⟩,⟨⟨(R u78 Z683 78),Z5368,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1496,(R Z6491 u64 64),Z1496,Z1496⟩,⟨(R u53 Z2759 53),(R Z7596 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4338 u91 91) u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z928,(R (R Z5642 u32 32) u96 96),Z928,Z928⟩,⟨(R u53 Z1891 53),Z6782,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u121 Z3036 121)⟩,⟨⟨Z225,(R (R Z4666 u112 112) u126 126),Z225,Z225⟩,⟨Z1124,Z6110,Z1124,Z1124⟩,⟨(R u107 Z2235 107),(R Z7094 u64 64),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3378⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R (R Z5122 u32 32) u96 96),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1326,Z6324,Z1326,Z1326⟩,⟨Z2611,Z7429,Z2611,Z2611⟩,Z3620⟩,⟨⟨(R u78 Z699 78),(R (R Z5443 u91 91) u102 102),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1564,Z6546,Z1564,Z1564⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7686 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4420,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z5821 u109 109) u112 112) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1990,(R Z6862 u64 64),Z1990,Z1990⟩,Z3105⟩,⟨⟨Z315,(R Z4724 u126 126),Z315,Z315⟩,⟨Z1158,(R Z6166 u64 64),Z1158,Z1158⟩,⟨(R u107 Z2276 107),(R Z7166 u64 64),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3425⟩,⟨⟨(R u4 Z561 4),(R (R Z5215 u91 91) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1365,Z6370,Z1365,Z1365⟩,⟨Z2675,(R Z7466 u116 116),Z2675,Z2675⟩,Z3684⟩,⟨⟨Z747,(R (R Z5501 u91 91) u126 126),Z747,Z747⟩,⟨(R u65 Z1692 65),Z6606,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R Z2906 u116 116) 120),(R Z7731 u64 64),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩,(R (R Z3922 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4460 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1033 53),Z5978,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z2029,(R Z6958 u64 64),Z2029,Z2029⟩,(R Z3235 u64 64)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4980 u15 15) u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z6226 u116 116),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R (R Z2426 u15 15) u43 43),(R Z7247 u64 64),(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,Z3493⟩,⟨⟨Z618,(R (R (R Z5314 u32 32) u91 91) u96 96),Z618,Z618⟩,⟨(R (R Z1442 u91 91) u96 96),Z6426,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u117 Z2738 117),(R Z7520 u116 116),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3750⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z5565 u109 109),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1789 u43 43),(R Z6652 u64 64),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2931 121),(R Z7802 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4291,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z888,(R (R (R Z5626 u32 32) u96 96) u109 109),Z888,Z888⟩,⟨(R u4 Z1838 4),Z6725,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z176 1),(R Z4546 u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1101,Z6050,Z1101,Z1101⟩,⟨(R u110 (R u106 Z2180 106) 110),Z7038,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,Z3337⟩,⟨⟨(R u65 Z415 65),Z5077,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1299,Z6298,Z1299,Z1299⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7369 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3581⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1500,Z6506,Z1500,Z1500⟩,⟨(R u53 Z2763 53),(R Z7622 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4352 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,(R (R (R Z5650 u32 32) u96 96) u126 126),Z940,Z940⟩,⟨Z1928,Z6790,Z1928,Z1928⟩,Z3072⟩,⟨⟨Z251,Z4683,Z251,Z251⟩,⟨Z1128,Z6122,Z1128,Z1128⟩,⟨(R u107 (R Z2239 u105 105) 107),(R Z7117 u64 64),(R u107 (R Z2239 u105 105) 107),(R u107 (R Z2239 u105 105) 107)⟩,Z3385⟩,⟨⟨(R (R Z515 u15 15) u43 43),(R Z5135 u102 102),(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨Z1335,Z6332,Z1335,Z1335⟩,⟨Z2635,Z7436,Z2635,Z2635⟩,Z3637⟩,⟨⟨Z735,(R (R Z5456 u91 91) u109 109),Z735,Z735⟩,⟨Z1593,Z6558,Z1593,Z1593⟩,⟨(R u117 Z2844 117),Z7706,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4428 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z986 4),(R (R Z5837 u109 109) u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2001,(R Z6882 u64 64),Z2001,Z2001⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z322,(R Z4905 u15 15),Z322,Z322⟩,⟨Z1164,Z6182,Z1164,Z1164⟩,⟨Z2306,(R Z7187 u64 64),Z2306,Z2306⟩,Z3441⟩,⟨⟨(R u68 Z574 68),(R Z5228 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1397,Z6390,Z1397,Z1397⟩,⟨(R Z2692 u56 56),(R Z7478 u64 64),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3691⟩,⟨⟨Z751,(R (R Z5510 u32 32) u96 96),Z751,Z751⟩,⟨Z1724,Z6618,Z1724,Z1724⟩,⟨(R u120 (R Z2910 u116 116) 120),Z7754,(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩,(R (R (R Z4070 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4464 u32 32) u96 96) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1056 117),Z5994,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2035,(R Z6970 u64 64),Z2035,Z2035⟩,Z3256⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4986 u15 15) u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u120 Z1215 120),Z6238,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2447,(R Z7264 u64 64),Z2447,Z2447⟩,Z3501⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5326 u91 91),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1446 u96 96),(R Z6446 u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u117 Z2742 117),(R Z7556 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3762⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z5587 u32 32) u96 96) u102 102),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u107 Z1799 107),Z6664,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2936 121),(R Z7811 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z4182 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4202 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5595 u32 32) u96 96) u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,Z6680,Z1814,Z1814⟩,⟨(R u121 (R Z2945 u105 105) 121),(R (R Z7832 u64 64) u116 116),(R u121 (R Z2945 u105 105) 121),(R u121 (R Z2945 u105 105) 121)⟩⟩,⟨⟨(R u68 Z165 68),(R Z4502 u102 102),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),Z6010,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u120 Z2066 120),Z6987,(R u120 Z2066 120),(R u120 Z2066 120)⟩,Z3263⟩,⟨⟨(R u68 Z371 68),(R (R Z5005 u15 15) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1235,Z6256,Z1235,Z1235⟩,⟨Z2472,(R Z7291 u64 64),Z2472,Z2472⟩,Z3538⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1472,Z6466,Z1472,Z1472⟩,⟨(R u117 Z2748 117),(R Z7577 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4310,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R (R (R Z5633 u32 32) u96 96) u112 112),Z905,Z905⟩,⟨(R u68 Z1859 68),Z6740,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z202 65),(R Z4640 u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1113,Z6074,Z1113,Z1113⟩,⟨(R u107 Z2221 107),Z7068,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3355⟩,⟨⟨(R Z436 u105 105),(R (R Z5102 u32 32) u96 96),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1311,Z6310,Z1311,Z1311⟩,⟨Z2584,Z7408,Z2584,Z2584⟩,Z3591⟩,⟨⟨(R u78 Z692 78),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6526 u116 116),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u53 Z2817 53),(R Z7651 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4372 u32 32) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z966,(R (R Z5730 u109 109) u126 126),Z966,Z966⟩,⟨(R Z1948 u46 46),(R Z6828 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3097⟩,⟨⟨Z281,Z4692,Z281,Z281⟩,⟨Z1141,Z6142,Z1141,Z1141⟩,⟨(R (R Z2264 u42 42) u43 43),Z7131,(R (R Z2264 u42 42) u43 43),(R (R Z2264 u42 42) u43 43)⟩,Z3413⟩,⟨⟨Z546,(R (R Z5165 u109 109) u112 112),Z546,Z546⟩,⟨Z1340,(R Z6346 u64 64),Z1340,Z1340⟩,⟨(R Z2662 u116 116),(R Z7443 u64 64),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3647⟩,⟨⟨Z740,(R (R (R Z5486 u91 91) u109 109) u126 126),Z740,Z740⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z6568 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u120 Z2893 120),(R Z7717 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4446 u32 32) u96 96),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1002 68),Z5958,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2012,(R Z6931 u64 64),Z2012,Z2012⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z332,(R (R (R Z4939 u15 15) u32 32) u96 96),Z332,Z332⟩,⟨Z1179,Z6202,Z1179,Z1179⟩,⟨(R Z2319 u46 46),(R Z7214 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3470⟩,⟨⟨(R u68 Z586 68),(R (R Z5241 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1415 u32 32),Z6406,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u53 Z2726 53),Z7490,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3729⟩,⟨⟨Z756,(R (R Z5518 u32 32) u96 96),Z756,Z756⟩,⟨(R u106 Z1746 106),Z6630,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 Z2918 57),(R (R Z7768 u64 64) u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4118 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4263 u32 32) u96 96),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z859,(R (R (R Z5601 u32 32) u96 96) u112 112),Z859,Z859⟩,⟨(R u4 Z1827 4),(R Z6704 u116 116),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2951 57),(R (R Z7842 u64 64) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4521 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1087,(R Z6026 u64 64),Z1087,Z1087⟩,⟨(R u110 (R u106 Z2173 106) 110),(R Z7008 u64 64),(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,Z3319⟩,⟨⟨(R u68 Z378 68),(R (R Z5035 u15 15) u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1268 121),Z6270,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7306 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3548⟩,⟨⟨(R Z651 u109 109),(R (R Z5349 u32 32) u96 96),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1485,Z6482,Z1485,Z1485⟩,⟨(R u117 Z2752 117),Z7585,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z914,(R (R Z5638 u32 32) u96 96),Z914,Z914⟩,⟨(R u53 Z1879 53),Z6754,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u65 Z212 65),(R Z4654 u112 112),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1119,(R Z6098 u64 64),Z1119,Z1119⟩,⟨(R u107 Z2232 107),Z7079,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3373⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R (R Z5119 u32 32) u96 96) u109 109),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1316,Z6318,Z1316,Z1316⟩,⟨(R Z2607 u116 116),Z7420,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3596⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R (R (R Z5440 u32 32) u91 91) u96 96),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u78 Z1543 78),Z6538,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u53 Z2821 53),(R Z7677 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3861⟩⟩,⟨⟨⟨Z88,(R Z4393 u112 112),Z88,Z88⟩,⟨Z970,Z5742,Z970,Z970⟩,⟨Z1982,(R Z6838 u64 64),Z1982,Z1982⟩,(R Z3102 u116 116)⟩,⟨⟨Z304,(R Z4704 u126 126),Z304,Z304⟩,⟨Z1155,Z6158,Z1155,Z1155⟩,⟨(R u107 (R u106 Z2270 106) 107),(R Z7151 u64 64),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,Z3420⟩,⟨⟨(R u4 Z555 4),Z5202,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1358,Z6358,Z1358,Z1358⟩,⟨Z2669,(R Z7460 u64 64),Z2669,Z2669⟩,Z3675⟩,⟨⟨Z744,(R Z5496 u91 91),Z744,Z744⟩,⟨(R u1 Z1663 1),(R Z6597 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2900 120),(R Z7722 u64 64),(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4452 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),Z5970,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2026,Z6941,Z2026,Z2026⟩,(R Z3232 u64 64)⟩,⟨⟨(R u4 Z340 4),(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1203 u32 32),Z6214,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2404,Z7228,Z2404,Z2404⟩,Z3488⟩,⟨⟨(R u68 Z592 68),(R (R Z5246 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1435,Z6416,Z1435,Z1435⟩,⟨(R u53 Z2735 53),(R Z7510 u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3738⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z5536,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1771,Z6644,Z1771,Z1771⟩,⟨(R u57 Z2928 57),(R Z7790 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4142 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4282 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R (R (R Z5606 u32 32) u96 96) u126 126),Z882,Z882⟩,⟨(R u4 Z1834 4),(R (R Z6712 u64 64) u116 116),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u68 Z173 68),Z4536,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1097,Z6042,Z1097,Z1097⟩,⟨(R u106 Z2177 106),(R Z7030 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3327⟩,⟨⟨(R u1 Z392 1),(R Z5055 u15 15),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z6290 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7350,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3575⟩,⟨⟨(R u78 Z684 78),(R Z5371 u126 126),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1497,(R Z6492 u64 64),Z1497,Z1497⟩,⟨(R u53 Z2760 53),Z7597,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4342 u91 91) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,(R (R Z5644 u32 32) u96 96),Z932,Z932⟩,⟨(R u117 Z1909 117),Z6785,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u121 (R u107 Z3037 107) 121)⟩,⟨⟨Z228,(R Z4669 u112 112),Z228,Z228⟩,⟨Z1125,Z6112,Z1125,Z1125⟩,⟨(R u107 (R Z2236 u105 105) 107),Z7098,(R u107 (R Z2236 u105 105) 107),(R u107 (R Z2236 u105 105) 107)⟩,Z3380⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R (R Z5124 u32 32) u96 96),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨Z1328,Z6326,Z1328,Z1328⟩,⟨Z2613,Z7431,Z2613,Z2613⟩,Z3632⟩,⟨⟨Z732,(R (R (R Z5447 u91 91) u102 102) u112 112),Z732,Z732⟩,⟨Z1566,Z6548,Z1566,Z1566⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7687 u64 64) u116 116),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z4422 u32 32) u96 96) u102 102),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z980 4),(R Z5823 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1995,(R Z6868 u64 64),Z1995,Z1995⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z316,Z4727,Z316,Z316⟩,⟨Z1160,Z6170,Z1160,Z1160⟩,⟨(R u107 Z2278 107),(R Z7171 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3427⟩,⟨⟨(R u4 Z563 4),(R Z5217 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1367,Z6374,Z1367,Z1367⟩,⟨Z2681,(R Z7467 u64 64),Z2681,Z2681⟩,Z3686⟩,⟨⟨Z748,(R (R Z5506 u91 91) u126 126),Z748,Z748⟩,⟨(R u65 Z1698 65),Z6608,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R Z2907 u116 116) 120),(R Z7740 u64 64),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩,Z3950⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4461 u32 32) u96 96) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1036 53),Z5982,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2030,Z6960,Z2030,Z2030⟩,Z3237⟩,⟨⟨(R u4 Z347 4),(R (R (R (R Z4983 u15 15) u32 32) u96 96) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1209,(R Z6230 u64 64),Z1209,Z1209⟩,⟨(R u107 Z2444 107),Z7249,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3495⟩,⟨⟨Z619,(R Z5322 u91 91),Z619,Z619⟩,⟨(R (R Z1443 u91 91) u96 96),Z6430,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u117 Z2739 117),(R Z7530 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3756⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5571 u112 112),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1790 u43 43),Z6654,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2932 121),Z7803,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4302,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,(R (R (R Z5629 u32 32) u96 96) u109 109),Z895,Z895⟩,⟨(R u68 Z1848 68),(R Z6730 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u1 Z180 1),Z4549,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1102,Z6054,Z1102,Z1102⟩,⟨(R u110 (R u106 Z2181 106) 110),Z7042,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,Z3341⟩,⟨⟨(R u65 Z418 65),Z5082,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1300,Z6302,Z1300,Z1300⟩,⟨Z2560,(R Z7387 u64 64),Z2560,Z2560⟩,Z3582⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z5423 u91 91) u109 109),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1505,Z6510,Z1505,Z1505⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7631 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4359 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z941,(R (R Z5651 u32 32) u96 96),Z941,Z941⟩,⟨Z1931,(R Z6792 u64 64),Z1931,Z1931⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z254 u14 14),(R Z4688 u126 126),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1129,Z6126,Z1129,Z1129⟩,⟨(R u107 (R Z2241 u105 105) 107),Z7122,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3386⟩,⟨⟨(R (R Z518 u15 15) u43 43),(R Z5141 u112 112),(R (R Z518 u15 15) u43 43),(R (R Z518 u15 15) u43 43)⟩,⟨Z1336,Z6338,Z1336,Z1336⟩,⟨Z2639,Z7438,Z2639,Z2639⟩,Z3641⟩,⟨⟨Z736,(R (R Z5457 u91 91) u112 112),Z736,Z736⟩,⟨Z1594,Z6560,Z1594,Z1594⟩,⟨(R u117 Z2845 117),Z7707,(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z987 4),(R Z5842 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2005,(R (R Z6883 u64 64) u116 116),Z2005,Z2005⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z327,(R (R (R Z4908 u15 15) u32 32) u96 96),Z327,Z327⟩,⟨Z1172,Z6186,Z1172,Z1172⟩,⟨Z2308,Z7191,Z2308,Z2308⟩,Z3443⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5235 u32 32) u96 96) u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1398,(R Z6394 u116 116),Z1398,Z1398⟩,⟨(R u53 Z2721 53),Z7480,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3692⟩,⟨⟨Z752,(R (R (R Z5513 u32 32) u96 96) u109 109),Z752,Z752⟩,⟨(R Z1734 u42 42),Z6620,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R Z7758 u64 64),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩,(R (R (R Z4071 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4465 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1058 117),Z5998,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2053 u56 56),Z6972,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3258⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4988 u15 15) u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u120 Z1218 120),Z6242,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z7271 u64 64),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,Z3503⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5327 u32 32) u96 96),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1447,(R Z6448 u64 64),Z1447,Z1447⟩,⟨(R u117 Z2743 117),(R (R Z7566 u64 64) u116 116),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3763⟩,⟨⟨Z811,(R (R (R (R Z5590 u32 32) u96 96) u102 102) u109 109),Z811,Z811⟩,⟨(R u107 Z1802 107),(R Z6666 u116 116),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 Z2938 121),(R Z7816 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z4186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4204 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R (R (R Z5596 u32 32) u96 96) u102 102) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z6682 u116 116),Z1818,Z1818⟩,⟨(R u57 Z2947 57),(R Z7835 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z166 68),(R Z4504 u102 102),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1070,Z6018,Z1070,Z1070⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6990 u116 116),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R u120 Z3295 120)⟩,⟨⟨(R u68 Z372 68),(R Z5011 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),Z6258,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7292 u64 64) u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3540⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1473,Z6470,Z1473,Z1473⟩,⟨(R u117 Z2749 117),Z7579,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4312,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,(R (R (R Z5635 u32 32) u96 96) u112 112),Z908,Z908⟩,⟨(R u68 Z1862 68),Z6743,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z206 65),(R (R Z4642 u109 109) u126 126),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1114,Z6078,Z1114,Z1114⟩,⟨(R u107 Z2222 107),Z7071,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3357⟩,⟨⟨Z440,Z5104,Z440,Z440⟩,⟨Z1312,Z6312,Z1312,Z1312⟩,⟨Z2585,(R Z7409 u116 116),Z2585,Z2585⟩,Z3593⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1531,(R Z6529 u64 64),Z1531,Z1531⟩,⟨(R u53 Z2818 53),(R Z7659 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4374 u102 102),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z967 u91 91),(R (R Z5736 u112 112) u126 126),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1949 u46 46),Z6833,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R Z3099 u116 116)⟩,⟨⟨Z291,Z4698,Z291,Z291⟩,⟨Z1146,Z6146,Z1146,Z1146⟩,⟨(R (R Z2266 u42 42) u43 43),(R Z7135 u116 116),(R (R Z2266 u42 42) u43 43),(R (R Z2266 u42 42) u43 43)⟩,Z3415⟩,⟨⟨(R u4 Z548 4),(R Z5171 u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1346,(R Z6348 u64 64),Z1346,Z1346⟩,⟨(R Z2663 u116 116),Z7448,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3649⟩,⟨⟨Z741,(R (R Z5487 u91 91) u109 109),Z741,Z741⟩,⟨(R (R Z1602 u91 91) u96 96),Z6570,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u120 Z2894 120),Z7718,(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4448 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1004 68),Z5960,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2013,Z6934,Z2013,Z2013⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z334,(R Z4947 u15 15),Z334,Z334⟩,⟨Z1180,Z6206,Z1180,Z1180⟩,⟨(R Z2320 u46 46),Z7217,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3471⟩,⟨⟨(R u68 Z587 68),(R (R Z5242 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1418,Z6410,Z1418,Z1418⟩,⟨(R u53 Z2728 53),Z7492,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3732⟩,⟨⟨Z757,(R (R (R Z5519 u32 32) u96 96) u126 126),Z757,Z757⟩,⟨(R u106 Z1752 106),Z6632,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u57 Z2921 57),(R Z7775 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4120 u15 15)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4264 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z864,(R (R Z5602 u32 32) u96 96),Z864,Z864⟩,⟨(R u4 Z1828 4),(R Z6706 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2953 57),(R Z7847 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4524 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1088,(R Z6028 u64 64),Z1088,Z1088⟩,⟨(R u110 (R u106 Z2174 106) 110),(R Z7015 u64 64),(R u110 (R u106 Z2174 106) 110),(R u110 (R u106 Z2174 106) 110)⟩,Z3321⟩,⟨⟨(R u68 Z379 68),(R (R Z5036 u15 15) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1270 121),Z6274,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7319 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3550⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5350 u32 32) u96 96) u126 126),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1487,(R Z6486 u116 116),Z1487,Z1487⟩,⟨Z2753,(R Z7586 u116 116),Z2753,Z2753⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4322 u91 91) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,(R (R Z5640 u32 32) u96 96),Z915,Z915⟩,⟨(R u53 Z1885 53),(R Z6763 u64 64),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z214 65),(R Z4663 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1121,(R Z6100 u64 64),Z1121,Z1121⟩,⟨(R u107 Z2233 107),(R Z7081 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3375⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z5120 u32 32) u96 96) u112 112),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1317,Z6320,Z1317,Z1317⟩,⟨(R Z2608 u116 116),(R Z7421 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3603⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R (R Z1548 u96 96) u126 126),Z6542,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨(R u53 Z2822 53),(R Z7681 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4398,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z973 4),(R Z5745 u126 126),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1984,(R Z6847 u64 64),Z1984,Z1984⟩,(R Z3103 u116 116)⟩,⟨⟨(R Z306 u15 15),Z4708,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1156,Z6160,Z1156,Z1156⟩,⟨(R u107 (R u106 Z2271 106) 107),(R Z7157 u64 64),(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,Z3422⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1363,Z6362,Z1363,Z1363⟩,⟨Z2670,Z7461,Z2670,Z2670⟩,Z3677⟩,⟨⟨Z745,(R Z5498 u91 91),Z745,Z745⟩,⟨(R u1 Z1677 1),(R Z6600 u64 64),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u120 Z2901 120),(R Z7726 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4458 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1027 53),Z5972,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2027,Z6943,Z2027,Z2027⟩,(R Z3233 u64 64)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4966 u15 15) u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1205 u56 56),Z6222,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2409,(R Z7237 u64 64),Z2409,Z2409⟩,Z3489⟩,⟨⟨Z595,Z5263,Z595,Z595⟩,⟨Z1436,Z6418,Z1436,Z1436⟩,⟨(R u53 Z2736 53),(R Z7511 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3739⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z5541,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R Z1787 u43 43),(R Z6646 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2929 57),(R Z7795 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4284 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z885,(R (R Z5607 u32 32) u96 96),Z885,Z885⟩,⟨(R u4 Z1836 4),Z6716,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z174 68),Z4542,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1098,Z6044,Z1098,Z1098⟩,⟨(R u106 Z2178 106),(R Z7035 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3331⟩,⟨⟨(R u1 Z398 1),(R (R Z5060 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u91 91),Z6294,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7352 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3577⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z5403,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1498,Z6494,Z1498,Z1498⟩,⟨(R u53 Z2761 53),(R Z7604 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4346 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R (R (R Z5645 u32 32) u96 96) u126 126),Z935,Z935⟩,⟨(R u117 Z1913 117),Z6787,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 (R u107 Z3039 107) 121)⟩,⟨⟨(R Z249 u14 14),Z4674,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1126,Z6114,Z1126,Z1126⟩,⟨(R u107 (R Z2237 u105 105) 107),(R Z7106 u64 64),(R u107 (R Z2237 u105 105) 107),(R u107 (R Z2237 u105 105) 107)⟩,Z3382⟩,⟨⟨Z493,(R (R (R Z5125 u32 32) u96 96) u126 126),Z493,Z493⟩,⟨Z1329,Z6328,Z1329,Z1329⟩,⟨Z2623,(R Z7432 u116 116),Z2623,Z2623⟩,Z3633⟩,⟨⟨Z733,(R (R Z5449 u91 91) u102 102),Z733,Z733⟩,⟨Z1568,Z6550,Z1568,Z1568⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7696 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4424 u32 32) u96 96) u102 102),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5835 u109 109) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1998,(R Z6873 u64 64),Z1998,Z1998⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z317,Z4728,Z317,Z317⟩,⟨Z1161,Z6174,Z1161,Z1161⟩,⟨(R u106 Z2282 106),(R (R Z7172 u64 64) u116 116),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3428⟩,⟨⟨(R u4 Z564 4),(R (R Z5222 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1394,Z6378,Z1394,Z1394⟩,⟨(R Z2689 u56 56),Z7471,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3689⟩,⟨⟨Z749,(R (R Z5508 u91 91) u126 126),Z749,Z749⟩,⟨(R Z1706 u105 105),Z6610,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u120 (R Z2908 u116 116) 120),(R Z7747 u64 64),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩,(R Z4068 u15 15)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4462 u32 32) u96 96) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1038 53),Z5986,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2031,Z6961,Z2031,Z2031⟩,Z3244⟩,⟨⟨(R u4 Z351 4),(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1211,Z6234,Z1211,Z1211⟩,⟨(R u107 Z2445 107),(R Z7255 u116 116),(R u107 Z2445 107),(R u107 Z2445 107)⟩,Z3498⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5324 u91 91),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1444 u91 91),Z6438,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R u117 Z2740 117),(R Z7538 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3758⟩,⟨⟨(R u78 Z785 78),Z5572,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u107 Z1793 107),Z6656,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2934 121),(R Z7806 u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4303,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R (R (R (R Z5630 u32 32) u96 96) u109 109) u126 126),Z897,Z897⟩,⟨(R u68 Z1851 68),Z6733,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2999⟩,⟨⟨(R u1 Z186 1),Z4552,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1103,Z6058,Z1103,Z1103⟩,⟨(R u106 Z2182 106),Z7048,(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3351⟩,⟨⟨(R u65 Z421 65),Z5083,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,Z6304,Z1302,Z1302⟩,⟨Z2576,(R Z7391 u64 64),Z2576,Z2576⟩,Z3585⟩,⟨⟨(R u78 Z689 78),(R (R Z5424 u91 91) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1507,Z6512,Z1507,Z1507⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7640,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4362 u91 91) u126 126),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z942,(R (R (R Z5652 u32 32) u96 96) u126 126),Z942,Z942⟩,⟨Z1937,(R Z6805 u64 64),Z1937,Z1937⟩,(R Z3074 u64 64)⟩,⟨⟨(R u78 Z262 78),Z4689,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1134,Z6130,Z1134,Z1134⟩,⟨Z2242,Z7123,Z2242,Z2242⟩,Z3388⟩,⟨⟨(R u107 Z526 107),Z5142,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1337,Z6340,Z1337,Z1337⟩,⟨Z2659,Z7439,Z2659,Z2659⟩,Z3642⟩,⟨⟨Z737,(R (R Z5462 u91 91) u126 126),Z737,Z737⟩,⟨Z1595,(R Z6562 u116 116),Z1595,Z1595⟩,⟨(R u117 Z2846 117),(R Z7710 u116 116),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u4 Z989 4),(R Z5872 u126 126),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2007,(R Z6900 u64 64),Z2007,Z2007⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z328,(R Z4921 u15 15),Z328,Z328⟩,⟨Z1176,Z6190,Z1176,Z1176⟩,⟨Z2313,Z7197,Z2313,Z2313⟩,Z3445⟩,⟨⟨(R u68 Z580 68),(R (R Z5236 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1403,(R Z6398 u64 64),Z1403,Z1403⟩,⟨(R u53 Z2722 53),(R Z7482 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3725⟩,⟨⟨Z753,(R (R (R Z5514 u32 32) u96 96) u112 112),Z753,Z753⟩,⟨(R Z1736 u42 42),(R Z6622 u116 116),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u57 Z2914 57),Z7760,(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R (R Z4072 u15 15) u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4466 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1059 117),Z6002,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2055 u56 56),(R Z6981 u64 64),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3259⟩,⟨⟨(R u68 Z365 68),(R (R (R (R Z4989 u15 15) u32 32) u96 96) u126 126),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 Z1221 120),Z6246,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2459,(R Z7277 u64 64),Z2459,Z2459⟩,Z3505⟩,⟨⟨(R u78 Z626 78),Z5329,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1450,Z6450,Z1450,Z1450⟩,⟨(R u117 Z2744 117),Z7567,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3775⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1803,(R Z6668 u116 116),Z1803,Z1803⟩,⟨(R u121 Z2939 121),(R Z7822 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z4188⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27541 ok27541)
