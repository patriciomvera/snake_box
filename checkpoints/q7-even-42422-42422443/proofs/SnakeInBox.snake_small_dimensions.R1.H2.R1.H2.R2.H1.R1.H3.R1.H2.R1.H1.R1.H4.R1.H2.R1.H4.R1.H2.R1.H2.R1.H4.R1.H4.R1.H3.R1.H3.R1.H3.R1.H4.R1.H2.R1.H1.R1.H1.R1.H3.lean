import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s11290 : Store4 := (node (node (node (node (node (lf 1138823) (lf 114912724033677) (lf 981879282806915100) (lf 747675607630135310)) (node (lf 10268893333) (lf 107598678076773038304280644) (lf 119854821228572) (lf 990893079265787960)) (node (lf 92370185240710) (lf 2072701) (lf 918833288083767348) (lf 92370185240710)) (node (lf 101716906541208) (lf 3539325) (lf 123153356161110) (lf 101716906541208))) (node (node (lf 1630343) (lf 14765719700) (lf 1135002771930857500) (lf 6125039689778361270292)) (node (lf 102264984453258) (lf 614443) (lf 981879282806997036) (lf 102264984453258)) (node (lf 12550791339) (lf 3522863) (lf 5772001334) (lf 12550791339)) (node (lf 68723570860085) (lf 94567060324396) (lf 639588117061419020) (lf 68723570860085))) (node (node (lf 11476770955) (lf 14832853147) (lf 123151745204252) (lf 720658407912374294)) (node (lf 33537319477261) (lf 16980484325) (lf 9298167914032467279916) (lf 33537319477261)) (node (lf 34637904994319) (lf 3408215) (lf 1135032458745249846) (lf 34637904994319)) (node (lf 4228341815) (lf 98965107179572) (lf 6789095450437302304780) (lf 4228341815))) (node (node (lf 95667109314694) (lf 16980386013) (lf 1008918473160097820) (lf 7969714100451206758426)) (node (lf 1318945) (lf 811091) (lf 9297996778346138517550) (lf 1318945)) (node (lf 103366442524820) (lf 3457383) (lf 1026932871938097228) (lf 103366442524820)) (node (lf 14027399365) (lf 119855827861582) (lf 5903624714399380570126) (lf 14027399365)))) (node (node (node (lf 1597579) (lf 12322920481182758551622) (lf 1135001672419213340) (lf 7305739393590442262542)) (node (lf 10805780629) (lf 129757943210180) (lf 123153356161052) (lf 10805780629)) (node (lf 11342766245) (lf 16980476124) (lf 1135006070466068532) (lf 11342766245)) (node (lf 94905178124558541550600218) (lf 9060335644) (lf 1135026961187274842) (lf 94905178124558541550600218))) (node (node (lf 1384583) (lf 1540279456911474710) (lf 98961281417244) (lf 7969714097152671875092)) (node (lf 18143888236565) (lf 1663147) (lf 1135001672419295276) (lf 18143888236565)) (node (lf 6862972516324592599178) (lf 3473719) (lf 138546787237942) (lf 6862972516324592599178)) (node (lf 33538661785629) (lf 94567060668460) (lf 6124985642184786214924) (lf 33538661785629))) (node (node (lf 13624270987) (lf 68725987057755) (lf 138546787041308) (lf 82467533226006)) (node (lf 2214813719) (lf 16980484269) (lf 95663283421230) (lf 2214813719)) (node (lf 11745444006) (lf 3359067) (lf 918836584336949306) (lf 11745444006)) (node (lf 1540280) (lf 119855827861558) (lf 8117261023746805940236) (lf 1540280))) (node (node (lf 10805715085) (lf 1835226) (lf 5772001308) (lf 828746997992718362)) (node (lf 123156108083344) (lf 8389599349) (lf 1135002771931119662) (lf 123156108083344)) (node (lf 34638441930791) (lf 3506539) (lf 981896877006602316) (lf 34638441930791)) (node (lf 15638077641) (lf 138547525812310) (lf 5682272792713718054926) (lf 15638077641)))) (node (node (node (lf 7158066364012550996100) (lf 15101206733) (lf 918829986595848220) (lf 5903633724897170210836)) (node (lf 14564139161) (lf 13208364209366475784230) (lf 138546787581980) (lf 14564139161)) (node (lf 15637881001) (lf 25770786912) (lf 1026919679140855860) (lf 15637881001)) (node (lf 12617998506) (lf 9060532252) (lf 138546787582054) (lf 12617998506))) (node (node (lf 1384593) (lf 123159866572952) (lf 98962892029980) (lf 990873288056487956)) (node (lf 15944730714125) (lf 7315693613) (lf 8043699245025388494892) (lf 15944730714125)) (node (lf 130304812884133) (lf 3440955) (lf 8053768246) (lf 130304812884133)) (node (lf 12685107381) (lf 95666571952174) (lf 7969660049559096819724) (lf 12685107381))) (node (node (lf 774698310208405636) (lf 68725987057741) (lf 981886979388424220) (lf 846759197478977558)) (node (lf 4228128791) (lf 7449731119) (lf 95665565122606) (lf 4228128791)) (node (lf 26941189365777) (lf 3490139) (lf 1008908577958264890) (lf 26941189365777)) (node (lf 13624729795) (lf 102263507697722) (lf 720652910354235404) (lf 13624729795))) (node (node (lf 10403094675) (lf 15101305041) (lf 8053702684) (lf 990879885126254624)) (node (lf 99517413531813) (lf 8389566517) (lf 1008901982096457774) (lf 99517413531813)) (node (lf 11437260579666835947558) (lf 3506547) (lf 8053768270) (lf 11437260579666835947558)) (node (lf 6107537483) (lf 123153356161029) (lf 8117243010447808053262) (lf 6107537483)))) (node (node (node (lf 1613957) (lf 6107619411) (lf 1008901980485435420) (lf 6936669407425293664276)) (node (lf 50031738724379) (lf 893003) (lf 810742498980167724) (lf 50031738724379)) (node (lf 11745468587) (lf 3383707) (lf 1135009369000722486) (lf 11745468587)) (node (lf 12550750362) (lf 810742499986800684) (lf 972862188551864346) (lf 12550750362))) (node (node (lf 1646761) (lf 12765696388745191309338) (lf 112155286749212) (lf 7969687076654419230742)) (node (lf 51129237069837) (lf 1941733) (lf 94564845797420) (lf 51129237069837)) (node (lf 1062952877763674252) (lf 3547567) (lf 1026943867054456886) (lf 1062952877763674252)) (node (lf 16980091061) (lf 95666572296238) (lf 675616914080448524) (lf 16980091061))) (node (node (lf 1171471) (lf 14832853197) (lf 1135009369000722460) (lf 6125039693076896153626)) (node (lf 4228079631) (lf 1900752) (lf 8043618181331607306286) (lf 4228079631)) (node (lf 93091568025198314593337380) (lf 3391845) (lf 1135009369001082938) (lf 93091568025198314593337380)) (node (lf 8412634141899923931268) (lf 112159246368844) (lf 8117315066942334484492) (lf 8412634141899923931268))) (node (node (lf 5838921751) (lf 15101206689) (lf 6845808668) (lf 846767993571999782)) (node (lf 8412526040113556504708) (lf 8120901689) (lf 98964100005940) (lf 8412526040113556504708)) (node (lf 31339772813337) (lf 3416479) (lf 8053899342) (lf 31339772813337)) (node (lf 1679437) (lf 783720896249823260) (lf 7969687072256372719630) (lf 1679437))))) (node (node (node (node (lf 1204359) (lf 121510062301325) (lf 1008900880973791260) (lf 8117315068041846112270)) (node (lf 10805780631) (lf 107598678076773038304280612) (lf 1135026961187029020) (lf 10805780631)) (node (lf 95668787273862) (lf 8389566557) (lf 98964100202548) (lf 95668787273862)) (node (lf 1531963) (lf 3383707) (lf 1135030259721961558) (lf 1531963))) (node (node (lf 79791760605869320014184452) (lf 14497120404) (lf 98959670804508) (lf 6789122476433113088020)) (node (lf 119857170497674) (lf 109412288176133264657432618) (lf 1008900880973873196) (lf 119857170497674)) (node (lf 11745452171) (lf 3424565) (lf 119852807864374) (lf 11745452171)) (node (lf 33539064438813) (lf 94567060389932) (lf 8117206980551277395980) (lf 33539064438813))) (node (node (lf 13624254603) (lf 120960977551514) (lf 125351036895260) (lf 8117288050842128351254)) (node (lf 51129505521677) (lf 15906676941) (lf 810743598491795502) (lf 51129505521677)) (node (lf 34637770711055) (lf 3424599) (lf 8053899318) (lf 34637770711055)) (node (lf 4228341807) (lf 102263641554998) (lf 6936669403027247153164) (lf 4228341807))) (node (node (lf 9731956877) (lf 16980353229) (lf 112157031759900) (lf 8117288053041151606810)) (node (lf 6509830173) (lf 811059) (lf 918829987267182638) (lf 6509830173)) (node (lf 101167217803412) (lf 3506535) (lf 112157031841868) (lf 101167217803412)) (node (lf 14564270277) (lf 9060532302) (lf 6124985643284297842702) (lf 14564270277)))) (node (node (node (lf 1335443) (lf 12322920480632667160590) (lf 810743593928343580) (lf 972855590743687182)) (node (lf 12416393365) (lf 129757741613220) (lf 1135030259721961500) (lf 12416393365)) (node (lf 12416524455) (lf 16980476092) (lf 981883682867068980) (lf 12416524455)) (node (lf 94905178115550791936065562) (lf 9060401180) (lf 1026943868396666976) (lf 94905178115550791936065562))) (node (node (lf 1253509) (lf 1540279456911376406) (lf 98961818288156) (lf 8117288049742616723476)) (node (lf 18143888236557) (lf 15839346858) (lf 8264979109117012951084) (lf 18143888236557)) (node (lf 1417261) (lf 3522871) (lf 119852807929910) (lf 1417261)) (node (lf 68723570810925) (lf 95666571755566) (lf 6789068428839538032652) (lf 68723570810925))) (node (node (lf 11476885643) (lf 68725718605901) (lf 918836583665713180) (lf 828744798969462806)) (node (lf 2214813711) (lf 15906480301) (lf 981880382318624814) (lf 2214813711)) (node (lf 96218677297294) (lf 3391835) (lf 918836585410691130) (lf 96218677297294)) (node (lf 1540256) (lf 9060532278) (lf 6125039685380314759180) (lf 1540256))) (node (node (lf 14026940557) (lf 1843297) (lf 119852807864348) (lf 972862187813453850)) (node (lf 11208532131) (lf 8121131109) (lf 981880382318886958) (lf 11208532131)) (node (lf 34638441930775) (lf 3539307) (lf 1008918474770874444) (lf 34638441930775)) (node (lf 15638143177) (lf 119855827959898) (lf 5903633721598635327502) (lf 15638143177)))) (node (node (node (lf 1155205) (lf 15101206729) (lf 95662746484764) (lf 5903651739295679725588)) (node (lf 1269787) (lf 1908841) (lf 783720898934194220) (lf 1269787)) (node (lf 3154485291) (lf 3416479) (lf 98964100399156) (lf 3154485291)) (node (lf 12617998490) (lf 9060679708) (lf 675618016075104270) (lf 12617998490))) (node (node (lf 1646737) (lf 1794139) (lf 98964099989532) (lf 5903651740395191353366)) (node (lf 33537051025429) (lf 8389501005) (lf 94563771990060) (lf 33537051025429)) (node (lf 130304812884109) (lf 3473723) (lf 138546787303478) (lf 130304812884109)) (node (lf 12685107373) (lf 95666572017710) (lf 8117234002149041668108) (lf 12685107373))) (node (node (lf 918813498284261508) (lf 68725987057693) (lf 1008908577555300380) (lf 972859988790198294)) (node (lf 4228128783) (lf 15839592656) (lf 1135002771930923054) (lf 4228128783)) (node (lf 3691421747) (lf 3539291) (lf 1008908579166224442) (lf 3691421747)) (node (lf 1613893) (lf 102263641915450) (lf 7969714092754625363980) (lf 1613893))) (node (node (lf 10403111059) (lf 15101304993) (lf 138546787237916) (lf 846766894060372004)) (node (lf 125906229502117) (lf 7852564533) (lf 1135002771931316270) (lf 125906229502117)) (node (lf 11437260579666835947542) (lf 3449251) (lf 138546787303502) (lf 11437260579666835947542)) (node (lf 6107553867) (lf 123153356161031) (lf 5903651735997144842254) (lf 6107553867)))) (node (node (node (lf 1171591) (lf 14832672917) (lf 1026916379263352860) (lf 693635710636474388)) (node (lf 6107389979) (lf 892971) (lf 918828887084285996) (lf 6107389979)) (node (lf 12550774955) (lf 3293449) (lf 112155958018102) (lf 12550774955)) (node (lf 1548349) (lf 94567060127788) (lf 5460875833932270125068) (lf 1548349))) (node (node (lf 7379454317793767374980) (lf 104576584816600607743361050) (lf 5234933788) (lf 8117261029244364079126)) (node (lf 18143888187405) (lf 2072813) (lf 94566053756972) (lf 18143888187405)) (node (lf 1062952877763625100) (lf 3440975) (lf 123153356161078) (lf 1062952877763625100)) (node (lf 16980091053) (lf 1135002772669693998) (lf 8117243009348296425484) (lf 16980091053))) (node (node (lf 5301985295) (lf 16980353243) (lf 112155421147164) (lf 6789122479731647971354)) (node (lf 4228046863) (lf 958563) (lf 8264979110216524578862) (lf 4228046863)) (node (lf 103916265447589) (lf 3506533) (lf 112155958034508) (lf 103916265447589)) (node (lf 56630687948871) (lf 981896878013235276) (lf 76969975087116) (lf 56630687948871))) (node (node (lf 83573018345606) (lf 1013430876934635680) (lf 8053768220) (lf 891803990382592038)) (node (lf 1368103) (lf 1024123) (lf 837768493582991412) (lf 1368103)) (node (lf 66524279136309) (lf 3441021) (lf 138546787582030) (lf 66524279136309)) (node (lf 121510062301387) (lf 94561624227868) (lf 8117261024846317568014) (lf 121510062301387))))) (node (node (node (node (lf 1204363) (lf 130306155323533) (lf 94564845453340) (lf 990869989521489934)) (node (lf 12416393367) (lf 130307766132933) (lf 1026943867054456860) (lf 12416393367)) (node (lf 95668720124038) (lf 8389369917) (lf 1135006070466002996) (lf 95668720124038)) (node (lf 94905178124558541550665770) (lf 3309953) (lf 138546787434582) (lf 94905178124558541550665770))) (node (node (lf 1187975) (lf 14765555860) (lf 837768490630152220) (lf 6936696429023057936404)) (node (lf 119859250946194) (lf 1941707) (lf 94564845535276) (lf 119859250946194)) (node (lf 12550758563) (lf 3408183) (lf 125351037091894) (lf 12550758563)) (node (lf 68723570860077) (lf 981879285827190828) (lf 5682263784414951669772) (lf 68723570860077))) (node (node (lf 10403045515) (lf 1810525) (lf 6845546524) (lf 747680005676646422)) (node (lf 33537050976269) (lf 15906676909) (lf 9297969756748374245422) (lf 33537050976269)) (node (lf 91277957943850287122169894) (lf 3473751) (lf 138546787434550) (lf 91277957943850287122169894)) (node (lf 4228309039) (lf 112159246352438) (lf 693631312589963276) (lf 4228309039))) (node (node (lf 10805715087) (lf 1135030266232520908) (lf 112158239719452) (lf 747682204699901978)) (node (lf 15100813465) (lf 679987) (lf 8043699246124900122670) (lf 15100813465)) (node (lf 103366241058964) (lf 3539303) (lf 112158239801420) (lf 103366241058964)) (node (lf 15638012101) (lf 138547525812302) (lf 666610814337318926) (lf 15638012101)))) (node (node (node (lf 1597587) (lf 1712209) (lf 95661135872028) (lf 990869989521604622)) (node (lf 12416458905) (lf 13208364209916567371846) (lf 8053899292) (lf 12416458905)) (node (lf 15637749927) (lf 16980345020) (lf 1008905280631341108) (lf 15637749927)) (node (lf 94905178124557991190806554) (lf 119855827861532) (lf 123153356210272) (lf 94905178124557991190806554))) (node (node (lf 1646725) (lf 1540278906820018198) (lf 981883680853491740) (lf 747678906165018644)) (node (lf 33537319477275) (lf 1941613) (lf 837764095536480300) (lf 33537319477275)) (node (lf 103915460059301) (lf 3359035) (lf 123151745466422) (lf 103915460059301)) (node (lf 68723570810909) (lf 837765197262700590) (lf 6936642381429482881036) (lf 68723570810909))) (node (node (lf 13624369291) (lf 51133398229021) (lf 102259816349724) (lf 7305739397988488773654)) (node (lf 4228128795) (lf 7449927759) (lf 1008901980485500974) (lf 4228128795)) (node (lf 11745443982) (lf 3440987) (lf 102261427191866) (lf 11745443982)) (node (lf 1507488) (lf 138547525812278) (lf 6789122472035066576908) (lf 1507488))) (node (node (lf 14027071633) (lf 6510288929) (lf 123151745400860) (lf 990876586591371290)) (node (lf 1351717) (lf 8121131061) (lf 1008901980485763118) (lf 1351717)) (node (lf 31339772698647) (lf 3482023) (lf 1135019264605880396) (lf 31339772698647)) (node (lf 1663051) (lf 119855828107354) (lf 675618013592076302) (lf 1663051)))) (node (node (node (lf 1220741) (lf 15101206673) (lf 95663283355676) (lf 6125012668180596998164)) (node (lf 3959660571) (lf 66527500755045) (lf 810742496698466348) (lf 3959660571)) (node (lf 3959791659) (lf 3514795) (lf 1135006070466347060) (lf 3959791659)) (node (lf 103366643761306) (lf 138547525812252) (lf 828744801452490774) (lf 103366643761306))) (node (node (lf 1384601) (lf 12765696388745191374922) (lf 1135006070465789980) (lf 6125012669280108625942)) (node (lf 51129237069845) (lf 8389500973) (lf 981879282807259180) (lf 51129237069845)) (node (lf 1062952877763674276) (lf 3506491) (lf 1026940568519524406) (lf 1062952877763674276)) (node (lf 16980091067) (lf 981880385338818606) (lf 5903633720499123699724) (lf 16980091067))) (node (node (lf 918828891447050372) (lf 68725718491165) (lf 102261426962460) (lf 990874387568115734)) (node (lf 1812127759) (lf 1933544) (lf 837765193437495342) (lf 1812127759)) (node (lf 3959857203) (lf 3318163) (lf 9298167921729048674362) (lf 3959857203)) (node (lf 15369543875) (lf 102263642062906) (lf 8117288045344570212364) (lf 15369543875))) (node (node (lf 84672462880915) (lf 15101272273) (lf 119852807929884) (lf 990883183661023270)) (node (lf 6641602578041397330052) (lf 8121032793) (lf 1135002771931463726) (lf 6641602578041397330052)) (node (lf 11437233557518980268054) (lf 3375485) (lf 119853613269070) (lf 11437233557518980268054)) (node (lf 14698520779) (lf 138547525812326) (lf 6125012664882062114830) (lf 14698520779)))) (node (node (node (lf 1237127) (lf 14765719748) (lf 95664357097500) (lf 7969687075554907602964)) (node (lf 120409073868947) (lf 811083) (lf 94563234922540) (lf 120409073868947)) (node (lf 11611234443) (lf 3408159) (lf 981896874993221686) (lf 11611234443)) (node (lf 33539064504365) (lf 837764097751072812) (lf 5903597691702104670220) (lf 33539064504365))) (node (node (lf 9597722763) (lf 12765696388194831515674) (lf 5771804700) (lf 6125039690877872898070)) (node (lf 33537319477269) (lf 1941709) (lf 1135001672419557420) (lf 33537319477269)) (node (lf 34637904994343) (lf 3457359) (lf 125351171489846) (lf 34637904994343)) (node (lf 1135011022429913260) (lf 837768495797583924) (lf 5903651734897633214476) (lf 1135011022429913260))) (node (node (lf 79174434898054) (lf 139103053766861) (lf 112155958018076) (lf 6936696432321592819738)) (node (lf 1288063580436119566) (lf 958547) (lf 8412553062806469427246) (lf 1288063580436119566)) (node (lf 103916265447573) (lf 3408231) (lf 981896874993303628) (lf 103916265447573)) (node (lf 13356253318) (lf 112159246565452) (lf 990868890009862156) (lf 13356253318))) (node (node (lf 10201784454) (lf 827491) (lf 138546787303452) (lf 990883183661137958)) (node (lf 56628540203047) (lf 1007707) (lf 837768494790950964) (lf 56628540203047)) (node (lf 12416622761) (lf 3473789) (lf 1135026961187029078) (lf 12416622761)) (node (lf 114912724082829) (lf 918828887084204060) (lf 720654009865863182) (lf 114912724082829))))) (node (node (node (node (lf 1335435) (lf 8707854109071898132620) (lf 94566053412892) (lf 828740400922951694)) (node (lf 14563877015) (lf 128108474179749) (lf 123152148201500) (lf 14563877015)) (node (lf 7046832169) (lf 114852565098911132447113276) (lf 98964100268084) (lf 7046832169)) (node (lf 94905178124558541550665754) (lf 9060139036) (lf 1008926171352268890) (lf 94905178124558541550665754))) (node (node (lf 1253511) (lf 1540279456911474758) (lf 918833285130780700) (lf 720657308400746516)) (node (lf 119859250946186) (lf 1941675) (lf 94566053494828) (lf 119859250946186)) (node (lf 12550758539) (lf 3424567) (lf 8053702710) (lf 12550758539)) (node (lf 68723570860061) (lf 94567060521004) (lf 5903624713299868942348) (lf 68723570860061))) (node (node (lf 11476787339) (lf 53332555817037) (lf 8053506076) (lf 8117315072439892623382)) (node (lf 51129237020685) (lf 16980484301) (lf 95662746550318) (lf 51129237020685)) (node (lf 91277957943849737030778894) (lf 3490135) (lf 138546787582006) (lf 91277957943849737030778894)) (node (lf 12685090977) (lf 9060401206) (lf 7969687071156861091852) (lf 12685090977))) (node (node (lf 14026940559) (lf 1843419) (lf 1135019264605519900) (lf 84666556481562)) (node (lf 15100813457) (lf 13651140117477859147826) (lf 95665565319214) (lf 15100813457)) (node (lf 31339772796967) (lf 3457387) (lf 1135019264605601868) (lf 31339772796967)) (node (lf 14564335817) (lf 9060532310) (lf 8117234003248553295886) (lf 14564335817)))) (node (node (node (lf 1597603) (lf 53331750412365) (lf 837765192095219740) (lf 1044913185855356942)) (node (lf 14563942553) (lf 13208364209916567371814) (lf 138546787434524) (lf 14563942553)) (node (lf 15637749925) (lf 8389599329) (lf 9298167918430513791028) (lf 15637749925)) (node (lf 103916399583387) (lf 123154362794012) (lf 1135030259722158176) (lf 103916399583387))) (node (node (lf 1253521) (lf 66526963769431) (lf 1008905279020367900) (lf 81368021598228)) (node (lf 51129505521691) (lf 8389501029) (lf 918828887755554860) (lf 51129505521691)) (node (lf 103915460059277) (lf 3391803) (lf 125351037157430) (lf 103915460059277)) (node (lf 68723570745373) (lf 918829990555516974) (lf 666609714825691148) (lf 68723570745373))) (node (node (lf 42334217805837) (lf 68725718605853) (lf 102260353220636) (lf 8117396137233185439766)) (node (lf 2214780943) (lf 7449927727) (lf 95664357163054) (lf 2214780943)) (node (lf 11745411214) (lf 3473755) (lf 981886980193992762) (lf 11745411214)) (node (lf 12617973920) (lf 981886982408585274) (lf 6936696424625011425292) (lf 12617973920))) (node (node (lf 10134659219) (lf 15101305049) (lf 6845743132) (lf 747685503234785312)) (node (lf 55528894341157) (lf 8389566565) (lf 1135002771931185198) (lf 55528894341157)) (node (lf 34638307581975) (lf 3424627) (lf 123151745466446) (lf 34638307581975)) (node (lf 5302231115) (lf 1135026961925505114) (lf 7969669057857863204878) (lf 5302231115)))) (node (node (node (lf 1351813) (lf 1008921229187940496) (lf 981880382318559260) (lf 6789095454835348815892)) (node (lf 6107144219) (lf 128108407095464) (lf 8264952087519248678956) (lf 6107144219)) (node (lf 3959808043) (lf 3547567) (lf 102261426962486) (lf 3959808043)) (node (lf 103366643761306) (lf 783720902222528556) (lf 82470016368662) (lf 103366643761306))) (node (node (lf 1646745) (lf 12765696388745191374874) (lf 102258474139676) (lf 693636810148102166)) (node (lf 33537051025421) (lf 7315497005) (lf 1008900880974135340) (lf 33537051025421)) (node (lf 1062944631225090188) (lf 3522875) (lf 1135026961187029046) (lf 1062944631225090188)) (node (lf 12685058221) (lf 95666572148782) (lf 6124994649384040972300) (lf 12685058221))) (node (node (lf 918828891648401540) (lf 15101305051) (lf 102262634922012) (lf 8117459187627968741398)) (node (lf 4228079639) (lf 1933520) (lf 837765193974366254) (lf 4228079639)) (node (lf 3959873587) (lf 3514795) (lf 102262635282490) (lf 3959873587)) (node (lf 15369609413) (lf 1135009369739460666) (lf 747674508118507532) (lf 15369609413))) (node (node (lf 810731505810817156) (lf 15101272225) (lf 123151745466396) (lf 8117396146029278461990)) (node (lf 8412490009117514285188) (lf 8121032761) (lf 98961818304564) (lf 8412490009117514285188)) (node (lf 11437260579116744491030) (lf 3391869) (lf 123153356161102) (lf 11437260579116744491030)) (node (lf 981896882577490058) (lf 138547525812344) (lf 693632412101591054) (lf 981896882577490058)))) (node (node (node (lf 1368199) (lf 120960776175764) (lf 95665565057052) (lf 8117261028144852451348)) (node (lf 120409073868939) (lf 811051) (lf 94563771793452) (lf 120409073868939)) (node (lf 11745452195) (lf 3457327) (lf 1026932871938015286) (lf 11745452195)) (node (lf 33539064504349) (lf 918828891043889196) (lf 6124958620587021942796) (lf 33539064504349))) (node (node (lf 10403029131) (lf 14832853195) (lf 119852807667740) (lf 720658406972850198)) (node (lf 51129505521685) (lf 1941677) (lf 1008900882584829996) (lf 51129505521685)) (node (lf 26941189316623) (lf 3490127) (lf 125352379449398) (lf 26941189316623)) (node (lf 34638576148527) (lf 98964972961844) (lf 6125012663782550487052) (lf 34638576148527))) (node (node (lf 95667176464518) (lf 15101305037) (lf 981896874993221660) (lf 720660606935629850)) (node (lf 1288063580033433614) (lf 958515) (lf 837765196256067630) (lf 1288063580033433614)) (node (lf 103366442524836) (lf 3424615) (lf 1008918473160179788) (lf 103366442524836)) (node (lf 7047028807) (lf 9060401230) (lf 990868890009976844) (lf 7047028807))) (node (node (lf 10134634630) (lf 843875) (lf 119853613269020) (lf 120952453578800)) (node (lf 783718705347707014) (lf 1007675) (lf 918833285802065972) (lf 783718705347707014)) (node (lf 12416622745) (lf 3506557) (lf 123152148201558) (lf 12416622745)) (node (lf 121510062301381) (lf 94563771711516) (lf 8117288046444081840142) (lf 121510062301381))))))
set_option maxRecDepth 524288 in
private def p11290 : Prog := (q (q (ReplayFast.packedGroup 6 0x29c0c246ef834a114a376c0690dd700fc028420380d6080a374c06700b9024604881808dcf01a4029410b82160522372c1110075080610080528087044414b40418082010c15541d9850e0762371c2bf05ad02f60178037057a085a056c0bd0b4a02b42d642038406014a370c1eb052d1b7e150823a8d7307840ec441d820205221a5c06b042d0d06153814c8217042c08042278432089a169c12503210a26145810f0511083610c823c84130a9416b4085810a1052040c38504960202042c08508260b3420e4085810a1b7c20b86b908361084209840d083a01e40ed81f3043208b41a28341067a0d2c1048385041a0b4c208408585261b7c20b808508391b7e13386b8851b09fc14646b988320d44210830f083d021613f841303b61ae203ec08500f9106e15d869685830b0421082e9083d0b0636f82c108360bac20f46df883e0bb40dc840a87f304540c240ff822a0fe2075c0eb01fd0b1607982c502690cae14780fd06ca0cac0bb46dd854e0aa4103428583ca0af414246db85720a5a01ac03504611b660478230840b07f410282aa850b0a140ec46d7807e014a031c091039900f601e806300b91186125824f08c11ab600c86ac844f08bc113408380d2015a032c08300f9017e032805e8bfb03542fe46d582420662369c2c903760c2a179c0ef05e60a0a368c15306dd1b160d986c4837306e418546cf82320aaa359c1f10d650a8e02d81ef028e0c5c1514187834e02640c34235853a08d21b8c2f1056a0dc235dc2f10d750206159868680f7020403d437183560c1a128c2d106e108a603c8219045e0d6412882288d7b048435e46ab822a069435b429980f21aaa0c3c299030d021e043807c8d9b042c02a46cb806200d4074467981fa19e234ac69504711b2604a8186826304c415546c781e60b1414546c582360642361c11503151b0602380608d7f010402846bd83620642173c34705cd1aee0d683068d730cfc146435d862a0b9a19fc1f304320d741b1834b067e0d1c11e820b01aa08b208fc14d029e047c08046b5844e0946128834c8d5f022c03b469982420642348c6870471011602280608d0f1a54183436b808a01721acc24703e20d62107c20f06d51a0e16086968b93019c02f4499867a0d3a163c2c704c60c221c2c219049607c411a437983e608d21b9c2af060d0dc6089836681bf0bfc06f433783820cda1b6c2ff0d0d0dae166868286d302fc2e440bd817a126209dc2bf02750d6617e86b486af06fc34c418985fe0622140c27d05010ce61bc835886570ce4195434786ae0d1a1b3c36d06cd0c8e1b9832286ab0d541c242e786e20b9a151c36b05450c6e1b482a280470c6c011418585fe06120c6c2ff0319061e17f818683170bfc0c5430785f60c1a11cc2fd047108f617e823c846b0bf411a423785fa08da11dc2fd04750a0e13e8282865f04640a64073803a01ca0eec015065d074600a869081ff007c07f4101803e0402082c01f0209040e01081dc81ef00840e84055803e040a00bc01701ed004e009805480a7004c0294077802a01da030c01b00c101f600e807c80bf006c02f405d8036017202bc01300ad01ee00e807a81eb005c07a40f9802e03e20ecc01903b118c600d86308d0b0124155465d84ce029232cc241014918c6033804900b9188600d801f0295173e2ef8631017619c22e4c0a9017617222e5c5d10c4e031c33845c38be6167405885e0851f09fc16780fd051d144632c85cb0162188219ec36d0679140624c85cf0162197224cc0a90176170a1afc2ff022e06fc0c2433b86be0dcc19d43c1842a00ea193c373064d0dbe1b9836f05cd0efe1968332870701b40e540a78d0a0c92052c0a7000a029219bc2fd02ae026c3438237066e0ce41a9409f8706027c28583438a0e086428181f305fa10cc127851309f208d4156c1db00f20d34116825186e60d0a04fc2ad09fa0a9c1e083bf0a0e144428a82bd057e140424c8251033213e40398241013e01e421980550b77013c2dd4511855a13f415381b5032a0904186433f86ae0cfa156c2ad07070aec28a436186720cda156c2ad0d5d0cb61b68360855b0bfc0d2832d07060dd415682bd0572140428882ef060e094612582510a16099c286432d834a0cb408a84f90d6f0bfc0ab81c103091a3634683748d6b086411a46b385fe026c11c469f84fe1a7a358c07902ed0a360ed828c8d5f0afc24c46ad83ca00ea12cc1f504b2090a355c21904510dde10882bd05ad0b4e15e82d286cf0d9c151431386260dda354c12105550d261c1834880ff00cc01b80e880e701cc03f46a785760c2a352c0790d43071407e8644852309fc148435185761a8218ac31506a10d2e1bc834a8d47003405146a1836a0c2a190c12102990c5e18b83208d3f076c148469d86c20db41a2469b85460d3c1b683668d33045c0ab818c84b7096c184469784c20c2234ac34907060dd218fc36d063d1a4e13c82d68d2301c403b432f80e2022c03b42cb82320b2c18ec1f505550146009805081bf063406f8319865e0de418e42dd85f60a6411c818706920b7c18c8375060d0a6617d832d066a0c6418a837506a208dc11c82dd05320c1a06ec1c300b60372347c2c106151a361c1832c8d17046c0d981948d130b240dd81388d0f026c0c6468586f20cba0e8c1d103b91a0e0f781db0411) (q (ReplayFast.packedGroup 6 0x26611d81cc8047008c2c782bb0132096c2c340238a76008c2a98489012a037c08384f081bf12240118553034e0bac1b0838101be12fc04c8587059612240118553034e15ac1598255095a0c1c28682ef05e6162a06fc0230aa6122404a80ef022a069c2c0813709e204d429d815700f2037c02c814e826f008c2a98489012a041c29d41358046154c07d853b0382046603c80a6820f008c2a9811701de0d5c199831f0aee016c168814701fa163204cc1070b1e0aec0118553020e163c04c83150136098c18441078046154c29d815701de061c24440ed822e062204cc33506fe008c2a981450232161c076858b026a163c04c84bf05e614340aa81a105e2041c14d8454820f0cd40118553020e062a04cc3350232161c076858b026a163c01185530912069415a8115066a0dfc1278099060e0b7c0c541358046154c0dc868f0a1a066c0dd8155091212fc04c86c281db0d6c0bc82a505520b5c16a81e901da163c0c784bf061a1a240fd834a81db05140bc82a505aa0a4c16b82a90232161c1bf835b055e0bbc14180ed02a212fc09a8137033607f4230830682a305e40f680230aa605c40a88576831f1c2c0dc8293056214320bcc1190b0e05141bf80230aa615dc0f9815102e212fc164858f09120abc177824f068905c613e82ff022a1b9a08cc1190ad60af416a82930aee0d8c2c6828d0b0104662bb81510046154c08c84bf022a0bfc15b81ef063609fc2c64151859a163208cc1450dc61a340f48119057e0dfc165856b069604e434481b70b1e14342568488828b0d8c19a80230aa613c429d8157037e0f4c25f82bf05aa0a4c147858c824b01b4074410781321222077c02307a2154a011c0ef0046064a07cc1110301008e07786d501f20dec193837d065a0c7c0d8850d09d21b1425f83f307e213c4089853b0b1a054c07e82cf051e05140b88291020e077c188815102f20d5401140f9836214340da858f091203bc36284bf095a0dc42b5824f04b2161a07ac125033103be0778587091213a436284bf0b0214ec039807906a2163c12081af0caa194412a818f063a15aa077c6c5097e0d442c780f90ad6122412780ef036214341b8837506920d4411c858e81df0d442c786c5097e12240d784e905a603bc35e853b09e21634082867881df0b4c36280ef0586075c07a40f986a2163c119824b03f213a436284bf09121be4132866681df162c16984e90d8a12fc28680f9035603bc33944f3859a1a7a274c3510b1e1b1425f84e90a7612240cc858104d201cc1208079063a15ac37c82550b7513a609084f1038a14ea22ac455060d07560ea80f4895b095415986ba8473093c04b823903e615da22ac24f0911098e122823903e2098c2b543d3822a06140cd81a50d4e163a186c1bb06190f460e0853a852b0a541464345834e0c1a0c4c1c3031105f615f81b702f908b61a2822c86df01e406f422986de15441e882290e1a153a0e9c1d3043908a62ab83d30a960dbc2a8854d0452145a1e9c36f0aa20b1c1e8c559061e155a1b7c45506de106c2ac82670a9a153c2ab82e901020ddc2a5436f883615641e883d3033606b40d784fb095a0afc349817c86cf07a4372433d867a082a0e8c08903a100be002802f00ed0d7617e835904320d721afc21906f10c8e0f883668633049437e42f3836e1b7a158c2b105e506e615d81b8858b13bc27981db09d1084e13382c4839f055c1b7819c82fb073c16b817d04250b1616a80ff85ae081c0f486f081c7045c07f40dd81c602541ab831901b9084615a8322823b084437140f3836e1b1c07982c50276047410086e2862f00bc10b42eb82ae070436442a3862e051a0c6c1c1031906760ab835e82b30bac0ab817b01de0a8c0ce81590661078e0f18224842705fc109470d8576096a385c2bb05a91c260e7823b806200bc0c0418d82ae0bf404d829f04760632346c2bf05a90c8e0d286ab0d1a0c1a0acc32302b11c160e2827f0e091bee04680e886df03f4198832702e1002e00580a0846b0dec1ba836f069208d21a2c6fb06891c1e07e828f05ee05c21dfc357077e0a3a103c14f021a047a01ec03d0de6081a382c0fd00f51b7e08c82c4831b1b7c0c64055821a015214fc1c102ae026c14f46e785620c6a01fc03f0dcd1c0e02580a0826b046409a470185760c22367c18f055519c63068655019e19c2062c0c50b790b2616486ce8dff09fc16681f306cd199e02785de8bab02c42ea429d86d60532144c27f03e6076c144831a84770cc411d829d06dd0a7e17f834d06a60dbc1b0829f03190cfe0ed833f051918be04a809b09050036004800d01410c7615e831c8bb718bc33380b10bb51a8e02080528b9f002435145cb8b9e172c05f80c30b5d1bf61fc8198868f0b340ed833f05210a261a3822c81eb0a2c14480f48df70cb414846f9807e004a37bc31f0651065e0228061008e065a09ac2bf05aa04d414980ed05070abc17782828d23046415f82aa87f3001c00580a2878307c412586908427084c1e042a382aa06741fc407b85a20a8a037c06f00f5061e127818688c30924230440f8366072a0ecc1e503b10a36166828c86af0bfc1ab4109810a103a075c10901d51bd603580568d0b048c34246f380ce0daa025c04d00960aaa100c06b0401005e00780168de3019c10b4177857a0aaa053c15702ee) (ReplayFast.packedGroup 6 0x18d4055863c806f02dc0b685d70cde02ac332402b80920aaa008c02b000a0d440c986c501ea0664153803700fe1b2c03281ed016a0b540928297004e004201bc005005606641538037039a07f416a4037800a00ac36a8199054e049c03080f5020a1b140c98351025e079c01b807d010e02c4054816905f202ec011814304da170a01bc1cd05aa00dc0d680430023075400840bb89a2132411784cc816f19042dc80ab0c6d02d604481250115024636080c88117030c0cc406b82421b02015c02b00a70904134402b805601fc0e8809080830b64088803703d900ae01581dd039900ae01582688027004c2e580d301b6031c067402b8482018c1104013816a02fc0754005811600ac0c3804103ba09a412c86af000a014c03586e300250106045802b04d2010411d80b704b2015a05bc1cb0056022c11d80ba806f00dc01c81808083022c015823b006a1b5c37582bd00821b8a045c269005608ec05e81dd011607f412c80b6817b00ac11d86fb04d200d405e80ad028a032e12c822303c2085a05ec241044102de0658180805709a40e6807f0db21b2c0c78205047e07240a28125017a02dc16a825d03fe0a5c0de812d0055081611080890486049410441458dc605140de41ed85b21b6c16b418f84d207340e88241026701fc048c6d90441004e12c8012806b00d404840bb826602ec0c786a2815302a40f640cb85b200e410b40c3854e0b5a05cc0cb0172193a05fc0c3017e166a0fec08b01f104be0fe8510817704bc09982aa815302a42d880ab0c3902a605d80a90b8d07f60fe85a9015618520fec0bb015216fa0d6c029004e0602008c0110379010602081fc83530864112402f835a06a2009c013005e015a0bec27f059e05f20d7c2e905e2141a0d6c1ad035e12520fac2b504a107be07e867a835314240d484bc8273093c08dc21903b60de411b834f065a0bd4146403f857e046c34581b3007e04e20f5c1f30d360d7a01fc03f039505c6279828d01f60a4c10f82d482df0bbc19c8313050205c418340b182de02c2031c1df00c5079e131825b0ba202a42d740b18c461734058865a80eb01d42ed40d781ae183432a80d50cd9035e0f385fb01ae17c206cc1eb01b2194c06a860a81b3035c06c85ee83d717e433580db0c7105fe0bf81eb02fe06b40d7849682ab07bc0aa81af034e12aa0aac4c103461552067c0cf02aa19c20f7c48b0dde100a0f5c42f0356100a0bfc4c1091606a4287414180d61bd435f8204819b05fc01d40b7806e0c5a05ac0cd0bfd01d603a80b5027a05042cf40b5816a168203ac075016202dc09e81410be902de2fb813f0cc901d605b862d027e1792008c07501ea00440cc417780ce05da0f3c0d901b618ea068c20705a9033e0f380d1019e18320f3c65501a617c20efc1eb03ce0b62005c17b039d001e003800a82a30bf40a840b38d9a02ca0ddc2fd0dfd043e0e08238802f043c00b415f84761baa063c5b5018e1842075c59d018e178205cc16b02d2191a05ac13f0bad02ce075815e815f02cc05780b50b7a031c30940b5817202d42d341958d161afc0ca41b584aa093429b416f82de02ac05485aa826b071409a418f83ea09a2057c369016602bc06185a480c7018c118413185e20202059c0b30369031609881df018a19fa0aac64301b617fa023c04700b903360aa85e68023049c00840c5828619d2059c3690c3e02ac2d940ad815a033405980c50c2505be2e080bb0c2d00d601c8034826307bc0ef412d825a04c20aac0bb017e168a024c04900c1011e00380470839032e0b5816f0ced032606581bb019217cc06d86328197032406580d301a217a2060c155019e192205bc13d0282178a056c0cd018202b2059c0b3016e169a066c501031d032e31b865f019e17da064c0c901b2033406b85ea819306ec06580c90bd9091e12386b2826b03f40ed8134850701e4322427d81fa1802132c1c30382103211bc2190d6a0d7a0c6c21904960632105c08d00da082a0ecc219046d04d602d82d10d6204d419482a10679005e143801703b1098e30d865f017617120f1c03700ee078a12dc0b10156189a11cc157022a0db211ac2a70c4108ce325866901aa181a0fbc3b50792073c1f541d7812e075a0b1c10f0222058a0f1c1e3044105f617e8322802b00540be4011802a004201dc0150075013602681f684070bbc1b941078382041a0a8c2cd02a1023e0478202844f0b3419f41cf837e073a112c2fd046903b617686d0812b0254076421f854e05220bbc63100ba085c0238176841700541b3420380fe08c20e9c1d309221624126856c83a7074c12a824b090108061f68393049e0fda0fec2010406087a0fdc1db044d07be0a0813f0cf9077e3028603027a18320e9c465049e15a20aac0d301b618fa016c15506b900ae15c828a803308641738298802b074c0158015003200b40ef41ed8c52174c058866083a7005400c81d304de088a0efc2310445075e15983c083a7005400c82248377197c2fe8640836b18ac2ea8662831f16b431280ab0c31052e00f801b0552052a0a7c01f0036053a0c5c1110d59062622e8567049e15720c3c0690df505e6086810082e309140e9415184320a220a3c2a705a9051615d82d6826f014c02b82bf008104d635886f7028d041e0ab836e81df0d24170837881bf07cc1af84990415))) (q (q (ReplayFast.packedGroup 6 0xad405640cb8566092c06680d101960ec41ef817d069e0e12065c27f04960acc17e82cd03d6032c38283c681a30bf400d801d07c60f9c1e583b700f20b4402d859303d5033606880cd074e044c1db40d18762044c1d040cd8496032c08983a302360ea2065c24b0766046c1dc407b87de0fac1d283e107b601ec1e483b505f6044c38240c780c601e41e240c187760fd407e83cc817f052c11a86a88043053c1dd8021003e0fd41f483cd03b607ba024c24b009100ae015800b072900ae1c88387029e00d407e838b0056099c1c48347071902f612481a8813f177c2ee813d0bb100460088515013e02f434b8022817b10cc05bc26b0009004600883430179004604f84f90022130c16b82d503d205dc10340118a0e004427e81570a0604d42894011886600141a885150866027c28185070a26076c05b80bf09861b54354801101ee13e403980790cad02de12780b70a1502fe281805b0a0e144c0ed82cd01be02f6133850a817709cc02640b784ce001205ac1c90706033201dc0e701ca00ea057c2150dc502b6089815081570bdc30440a9861e136a043c2fb03e90046139826f002101a60e2828280c7018c01f841b0acd00fe01f854900d2069c22e4069810e00fc2a480630a3607040ab8069030a0ccc2ad82670ac606ec2ae4069807e152408a811700d212ba043c087055e0ad42b080f3095d021e27f8087095e156c01f8549022a0ad40d085650a36158c0bd81c10d5605640e783330ac2138c0dd82b904261572043c4ff0aca00fc2a481a10a36158c0bd81cf00d30204271403f80c60c0401f82670ab615740f9808708ba062404b869500d1021e2b1855b0a3606c435e80b3032e138c02d81c504f9021619082d70c621aa2031c0630ace157c187856480c7159422e83510a92146c36984af034606e427f8563010e05ec0e784e280170d44005822900161c3423f841b058e021c23c8219088a1c0412286d301c60cda016c11701fa0462005c02d03720aec1a882c70616106c043819b08a61104011842f001600d2016c27f03720aec1a8826b0e1a0b1c18586d3010e066c01a80a900c600b421e800b0855018e2408465080e0adc031402d84fe0214211843f08720bb40164085839e06740bd8335085a021421340a988ae10dc21284510896113c0a982ed06b9026e149868c810f0aec07f870a810b0c541ac4063848e07c408b82fd062a018c2464035881a02a420c841500f2107c0428087006a0c3c2104035883e103420a810902ae02a420c82c1058e06e43868411081600d420b835d02f61652042c41f0152106420a822f081a02ac084815705fe02141608417014a026c2cc8018815702a420c841f061e1c3421040a98152099c20b40a9882a042404d82190582103414f823d03e6104a04cc13702750136137804c8117077c0f6406f80de01f40b04089894e129424e811b093d020637186910c620cba03dc2b5056612c2034c4af06e213fa031c27f059e0c6a026c2610021012e293857901fa139a008c2710021012604d82dc8023097c008404186e2101a00bc225060d0046026801704ae0914008848308fa116431781d906a60d843718409021e1122008c257048a1b8c020847508ba004423d404180820ba404c821900220124225829f087101060318470802f010410d8257009a091400b848308fa11cc224848f04320ab41af401785f6022400b845d056611e413f843d0dc60ffc0258085038a01ea031c48100c6123422382190559005e044801708be119408d8462802f0224371804b010a005c0348081087e10b402b847e81030ba408d8081080a06ac218408985f611ac238845b08d210ec237838504321b8c13f834d01da005c21440698902119423d843300d204c2026c04d01120102026c04104ae022c0e5804d05b1022632c821b0dc6022405681bd05b207940b181ec812302440cc404d8b9e013414286ce802f06c40b2801705b102662288401042210fa008c2e901320ba4008843d089e08441ff401185d2020408d8010813311a421d818d0899023e16781db026a01e407e82e50459010602081cc811304dc019803103d9010602081cb02ba088a03dc0fd022601ea036c2b505660ff2034c407035610ca031c46509020e1423d4061889e0684215405782a604d2025c12105b2052418c81788093116c1af845c808714a4282817b0af500f607080c080570e4c187838e802308a420281a5091d003e00381ca801b0d040684007800e01fc365800d001e022409281ec801f09a4365808f00fe07b403680ca801b001c047800503621964006813300e21c0c021821c800f00140248011000e02a4008800700ae00c401986f503d9001e00281b1000e196401e81cd00fa018c064802b0216003c134823f0556010c111402b8056088c03080098012010a003c0af000a06c4003803d039a01f4009810b0089010e15c82bd050a1ae416c403d80220a9c04c8005009200140d88011007a196415380c3028e07340f4815b00fa010c14581ff0de2032201ec2a9054e02bc0258007014a04a4109803d01a101260ae81cc802306dc002c0ab009200440028069032902ae055800480d301a438440ab8366004404180a9857a02660a082d68107020c04c80568093001400880490d8a1bb2024c011000a103c0af81cc806f00dc0b581690b6e) (ReplayFast.packedGroup 6 0x30c060822703b602aa00bc113056a005c21f8377018a095428e4017843207cc00b823d049e0d3c0dd84448063149c291843b012e0ba415a806e803307240d8802f008a009c03c81c50bda192c02d8043002200bc022802700f207142f6805b0b2e099c05d83190caa0414181806901fa059c025857505f20062017c01102421b54133832106d605240188319020100ae04886a501110046027802700360014015801100f200bc03b80b3014e076c047822f006a08ac34e8170805f006c013830f08e21234047803502421b5419080630076027437981e303d9004600d8005009e004402480110036001405840118056006c002804f002202cc027801b000a00ac00882fd004e031c05382ed02a601ec03b4011804e1b1418782490022054c17880bd008100ae00d8005009e00dc00d80050159009e013802b005e1b1425b402f80561b14259849f097612e4017849300b6071407e80450c021b3402a860705ee183a022c06b008a0662017c02b0d8a127c02981210daa01cc031826701760ffc25a83f9049e042c0808022805700bc09086d50056099c1fc841d00c700c414e402b805e1a64013802a805f009c017804f8036001400f402f805e0ddc031402f856e009c01780950a5a15fc27682fb02261c142b7402f856e07e4095801b0106099c05d8319020a02140178087016e026c05a811305fa1c12017c12b035e013c01a84eb005e075a027c2fb056e044c02784790e0a11a2027c04f04aa027a042c0bf087a132427b85210a56034c042402b800e007a013c01b04d60014013830f08f5009e135801b000a009a012c02509e5002e005802a8087002c021402f801600ba069c00b0369034600581d2819b002c16240cb801618ba063c00b0869030e00585448183002c29b40bf801614ca05cc00b098902de00584ee816b002c2b940b380161242058c00b090502be0058408815b002c22440a980161162053c00b091d028600584668137002c2be40998016134a04bc00b0a51025600585828123002c2c8408b8016151a044c00b09e9021e005858480a7002c25e403b8176014a00bc21905a200ec16d82e3002d02160f9837106fa0dd40778086803706c400d406d8b92017c13d403f801601b401f84a309520fec12a8377093501b6036803f04ce128a036c089094100fe00584a9061e129a016c03f061e0214129802d012a0ccc1b0832d0702080c03682b905aa150c1498531051a149a016c03f010a0c3c06e8571005a15e2042c03f04d6060c001403f861e069c0d2844700a206fc3468293007e123203dc21904fe0b9c0fd40618b9201843744077801611ca03ac111011501be12780970d0e0762005c00b083606e4002406d8a5e01bc2a0806d061e14fa037c443037202dc036c53900da106c2a0406d8a7e0ddc28f82670a6a092c292811b0a79006e0e481cb00360642030c1230d0a053202bc0f905b10146187840680930c3c240403f82ae045c16780fd051e0efc195836501aa0a8a016c1c50059006617e801880770bf40f54037861e111a015c5190386134a010c1c503820082011c0b9004500a601a8265038a10da011c67d017219540b68680803f007c0148034803f008c229800b003e02040aa80028053121c01184530882002c23b8157038201e4016832b01360552011c441090e11dc03c802303621af403780b30d4200d2011c477090e11042178023006a015c23640238882008c217817b02a6002c362817f08ee01e400f8403056a1b5409083210292021437980fb05720b640ba848505260434370816f0649007e005848a80070004001801f0dc600a41878441000207040bb832f006a00b424340298002000c223848d010200d4132802c8007000c187844108060704355807902ae0ccc198832d064e05cc17b846d051a121a001c407088e04540e086b700f20ccc053832d091a111c07e803502e211c2000c00108ee00a423d4001801611f42278001005611ea000c00b08fa113c0cd8061034a0ffc057801f023a000c04c80f1000100ae21e81c1005600d41bb826708d20204031847503e601b4024402b887a07040ab819d06660cc419683270e0e11e2014c30f004f002c23e40258676083a010c021004a06e427040218042001401a402589be02a4010c26709aa136426b84df03e600d404b820d069e0cb41148139052a138434184dc803f1a340f486e28037030c00d81468003000401d401d800202d200dc00104150056000818a80070054000c0010056009c01280e9001d00060a780010006099c051801b003a032413b827300420004015800304ce028c00f83010036007406b80d90402093c18282f903ee0f3a010c0010006099c051801f0602009400e80bf0d8a02440cc8051007e09cc13c86dc803f00841a8801b00420c841dd801f003a03041e6806907d10086014814f07760f5c1e683e5037e0082014c6d30372053c0158029072e0e741cd83a90732067c0bd81cf074d00a60dc80270056000c00080a100ee009400f801b0256014403d80290756070c03a402983720094000812b00a200a401381810006028403b82bb006e1a5c07440378056007c00e8037016101ee01480270302000c00080a1003600741d683c307aa0ef40e2817b046500fe03d803f07ea0f941f480c1068d00fe06583dd007e0e7c1ec80c7075e)) (q (ReplayFast.packedGroup 4 0x45402c81070126032c12c80770016028407d80248007005401a8009003e004c0018081034a014200ac015005a004e00980158012007a009c457061e02a2005c00d043e018416b4009802a002c05d821d002e0034009806700ba00240304017801600cc01c8047023d00560ef82750027002c16b81ed05b2043410f400b801602ec0e6807d0026032403685c900ea0b62009c0110cb9002e008826701760ddc02f806504ee09e416c80e701ca029406b80d901a20be410e801504660084014800b04aa093c28e40118022004c00b8199054e1a4a00bc013005e0114064807d0399004e00c8011002609e4046801b00ad004e00880bb002e01cc01780450032009c362801b047607743758013004700d405680a7011e01da00bc0110032005c0e38191024e099c05d8277014601c411040178d8a01cc008802f008a00643668093004e013400d823b03ba1bac13380cf00260c1401a8023007e005c21d402380f2071403486410bda04fc01e4019804e00440e481b1003200bc01a803100f201cc13380bb0632173c0828103004600dc01580b9019a05ec3264037849e09541bb84e4806300bc0088027099e131c26880990272099c2654019802207240cd86c500e600bc0228093004e006401f826701760c642e78105020600c402d80170116) (ReplayFast.packedGroup 1 0xc0088009000e003c00086cb00fe00740f640018012001400040038022000600080130006008c0568081001202bc00f80a7001a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11290 : (runProg 5 (evenMask 217) (s11290,get4 s11290 0) p11290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h88 h91 h95 h96 h103 h106 h120 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u127 (R u120 (R u117 Z2834 117) 120) 127)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u121 (R u117 Z3142 117) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u123 := (R (R u127 (R (R (R Z3259 u95 95) u119 119) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3261 u95 95) u119 119) u125 125) 127) u128 128)
  have u47 := (R u111 Z2401 111)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have good : Claims4 f s11290 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1963,(R Z4760 u78 78),(R Z6962 u95 95)⟩,⟨(R u68 Z574 68),Z2581,(R (R Z4880 u78 78) u124 124),(R Z7701 u95 95)⟩,⟨(R (R Z967 u91 91) u115 115),Z3158,(R Z5360 u124 124),(R (R Z967 u91 91) u115 115)⟩,⟨(R (R Z1444 u91 91) u124 124),Z3879,(R (R Z5799 u107 107) u124 124),(R (R Z1444 u91 91) u124 124)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R (R u106 (R Z2185 u105 105) 106) u122 122),(R Z4782 u78 78),Z7069⟩,⟨(R (R Z646 u78 78) u79 79),(R u53 Z2735 53),(R Z5094 u91 91),(R (R Z646 u78 78) u79 79)⟩,⟨(R u117 Z1064 117),Z3543,(R (R (R Z5455 u91 91) u103 103) u107 107),(R u117 Z1064 117)⟩,⟨Z1507,(R Z4148 u103 103),(R Z6722 u95 95),Z1507⟩⟩,⟨⟨(R u65 Z207 65),(R u111 Z2325 111),(R (R Z4806 u78 78) u91 91),(R Z7193 u95 95)⟩,⟨Z666,(R u117 Z2784 117),Z5176,Z666⟩,⟨Z1137,Z3718,(R Z5497 u91 91),Z1137⟩,⟨(R u15 Z1565 15),(R Z4304 u124 124),Z6768,(R u15 Z1565 15)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R u106 Z2386 106),(R Z4842 u78 78),Z7302⟩,⟨Z758,(R u57 Z2926 57),Z5233,Z758⟩,⟨(R (R Z1337 u89 89) u122 122),Z3789,(R Z5674 u107 107),(R (R Z1337 u89 89) u122 122)⟩,⟨(R u68 Z1857 68),(R Z4524 u103 103),Z6886,(R u68 Z1857 68)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1998 u47 47),(R Z4766 u78 78),Z6985⟩,⟨(R u68 Z583 68),(R (R Z2607 u113 113) u122 122),(R (R Z4886 u78 78) u124 124),(R u68 Z583 68)⟩,⟨(R u68 Z999 68),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z5388 u107 107),(R u68 Z999 68)⟩,⟨Z1471,(R (R Z4008 u78 78) u103 103),(R Z5835 u124 124),Z1471⟩⟩,⟨⟨(R u68 Z162 68),(R (R Z2212 u47 47) u59 59),(R (R Z4788 u78 78) u103 103),Z7077⟩,⟨Z653,(R u117 Z2751 117),(R Z5100 u91 91),Z653⟩,⟨Z1070,Z3577,(R (R Z5462 u91 91) u103 103),Z1070⟩,⟨Z1517,(R Z4180 u124 124),Z6735,Z1517⟩⟩,⟨⟨(R u65 Z214 65),Z2351,(R (R Z4811 u78 78) u91 91),(R (R Z7229 u88 88) u95 95)⟩,⟨(R u15 Z706 15),(R u117 Z2788 117),(R (R Z5213 u91 91) u107 107),(R u15 Z706 15)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z3733,(R Z5523 u107 107),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z4340 u91 91),Z6775,(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R u111 (R (R (R Z2449 u79 79) u103 103) u107 107) 111),(R (R (R Z4850 u78 78) u103 103) u107 107),(R Z7344 u95 95)⟩,⟨(R (R Z806 u78 78) u79 79),(R u57 Z2947 57),(R Z5266 u103 103),(R (R Z806 u78 78) u79 79)⟩,⟨Z1346,Z3808,(R Z5684 u124 124),Z1346⟩,⟨(R u68 Z1863 68),(R Z4616 u107 107),Z6901,(R u68 Z1863 68)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u120 Z2070 120),(R Z4772 u78 78),Z7038⟩,⟨(R u68 Z592 68),(R Z2639 u59 59),(R (R Z4901 u78 78) u124 124),(R u68 Z592 68)⟩,⟨(R u68 Z1016 68),(R u64 (R (R (R Z3289 u32 32) u56 56) u63 63) 64),(R Z5405 u124 124),(R u68 Z1016 68)⟩,⟨(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R Z4032 u78 78) u115 115),(R (R Z5866 u115 115) u124 124),(R (R (R Z1495 u89 89) u95 95) u125 125)⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z2293 u107 107) u124 124),(R (R Z4794 u78 78) u115 115),(R Z7141 u95 95)⟩,⟨Z657,(R u53 Z2760 53),Z5130,Z657⟩,⟨Z1120,Z3593,(R (R (R Z5478 u91 91) u107 107) u124 124),Z1120⟩,⟨(R u96 Z1527 96),(R Z4212 u103 103),Z6743,(R u96 Z1527 96)⟩⟩,⟨⟨(R Z275 u78 78),Z2362,(R Z4818 u78 78),(R Z7248 u95 95)⟩,⟨(R u15 Z711 15),(R u53 Z2822 53),(R (R Z5219 u91 91) u124 124),(R u15 Z711 15)⟩,⟨Z1185,Z3739,(R Z5567 u115 115),Z1185⟩,⟨(R u65 Z1698 65),(R Z4402 u115 115),(R Z6784 u95 95),(R u65 Z1698 65)⟩⟩,⟨⟨(R u65 Z418 65),(R u111 Z2482 111),(R (R (R Z4856 u78 78) u103 103) u124 124),(R Z7457 u95 95)⟩,⟨Z901,(R u57 Z2953 57),(R Z5295 u124 124),Z901⟩,⟨(R Z1363 u59 59),Z3840,(R (R (R Z5722 u103 103) u107 107) u124 124),(R Z1363 u59 59)⟩,⟨(R u53 Z1879 53),(R Z4661 u124 124),Z6913,(R u53 Z1879 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 Z2095 57),(R Z4777 u78 78),Z7058⟩,⟨Z609,(R u53 Z2724 53),(R Z5085 u124 124),Z609⟩,⟨(R u117 Z1053 117),Z3341,(R Z5429 u91 91),(R u117 Z1053 117)⟩,⟨(R (R (R Z1499 u89 89) u95 95) u125 125),Z4128,Z6273,(R (R (R Z1499 u89 89) u95 95) u125 125)⟩⟩,⟨⟨(R u68 Z173 68),(R Z2319 u47 47),(R (R Z4801 u78 78) u91 91),Z7183⟩,⟨Z661,(R u120 (R u117 Z2780 117) 120),(R (R Z5160 u107 107) u115 115),Z661⟩,⟨(R Z1126 u88 88),Z3620,(R Z5488 u91 91),(R Z1126 u88 88)⟩,⟨(R u96 Z1539 96),(R Z4244 u124 124),(R Z6755 u95 95),(R u96 Z1539 96)⟩⟩,⟨⟨Z281,(R u106 Z2379 106),(R Z4824 u78 78),Z7294⟩,⟨(R u15 Z719 15),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),Z5227,(R u15 Z719 15)⟩,⟨Z1310,Z3776,(R Z5579 u115 115),Z1310⟩,⟨Z1761,(R Z4472 u103 103),Z6814,Z1761⟩⟩,⟨⟨(R u15 Z512 15),(R u111 Z2489 111),(R (R (R Z4871 u78 78) u107 107) u115 115),(R Z7588 u95 95)⟩,⟨Z915,(R u64 Z3071 64),(R (R Z5324 u91 91) u124 124),Z915⟩,⟨Z1397,Z3875,(R (R (R Z5744 u103 103) u115 115) u124 124),Z1397⟩,⟨Z1924,(R Z4751 u78 78),Z6927,Z1924⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1965,(R Z4761 u78 78),Z6967⟩,⟨(R u68 Z577 68),Z2582,(R Z4881 u78 78),(R u68 Z577 68)⟩,⟨(R (R Z968 u91 91) u115 115),(R u64 Z3170 64),(R (R Z5370 u103 103) u124 124),(R (R Z968 u91 91) u115 115)⟩,⟨Z1447,Z3881,(R Z5800 u107 107),Z1447⟩⟩,⟨⟨(R u4 Z158 4),(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R Z4784 u78 78) u91 91),Z7071⟩,⟨(R (R Z647 u78 78) u79 79),(R u53 Z2736 53),(R Z5095 u91 91),(R (R Z647 u78 78) u79 79)⟩,⟨(R u117 Z1065 117),Z3566,(R (R Z5456 u91 91) u103 103),(R u117 Z1065 117)⟩,⟨Z1508,(R Z4156 u107 107),Z6727,Z1508⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z2346 u105 105) u125 125),(R (R Z4807 u78 78) u91 91),Z7198⟩,⟨Z667,(R u117 Z2785 117),(R Z5205 u124 124),Z667⟩,⟨Z1146,Z3719,(R (R (R Z5500 u91 91) u115 115) u124 124),Z1146⟩,⟨(R u15 Z1567 15),(R Z4316 u91 91),Z6769,(R u15 Z1567 15)⟩⟩,⟨⟨(R u68 Z361 68),(R u106 Z2391 106),(R (R Z4844 u78 78) u115 115),Z7303⟩,⟨(R u15 Z762 15),(R u57 Z2927 57),(R Z5249 u107 107),(R u15 Z762 15)⟩,⟨(R (R Z1338 u89 89) u122 122),Z3791,(R (R Z5675 u107 107) u115 115),(R (R Z1338 u89 89) u122 122)⟩,⟨(R u68 Z1859 68),(R (R Z4536 u103 103) u115 115),Z6888,(R u68 Z1859 68)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2003 u47 47),(R Z4768 u78 78),(R Z7004 u95 95)⟩,⟨(R u68 Z586 68),(R (R Z2611 u113 113) u122 122),(R Z4887 u78 78),(R u68 Z586 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z5394 u124 124),(R u68 Z1004 68)⟩,⟨Z1472,(R (R Z4016 u78 78) u107 107),(R Z5840 u124 124),Z1472⟩⟩,⟨⟨(R u68 Z165 68),(R (R Z2214 u47 47) u59 59),(R (R Z4790 u78 78) u107 107),Z7078⟩,⟨Z654,(R (R (R u117 (R Z2752 u113 113) 117) u119 119) u125 125),Z5108,Z654⟩,⟨Z1076,Z3579,(R (R Z5473 u91 91) u107 107),Z1076⟩,⟨Z1518,(R Z4196 u91 91),Z6737,Z1518⟩⟩,⟨⟨(R u65 Z218 65),Z2356,(R Z4814 u78 78),(R Z7239 u95 95)⟩,⟨(R u15 Z707 15),(R u117 Z2789 117),(R Z5214 u91 91),(R u15 Z707 15)⟩,⟨(R (R Z1178 u88 88) u119 119),Z3735,(R Z5527 u115 115),(R (R Z1178 u88 88) u119 119)⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R Z4352 u91 91) u115 115),Z6780,(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u68 Z373 68),Z2454,(R (R Z4851 u78 78) u103 103),(R Z7365 u95 95)⟩,⟨(R u65 Z840 65),(R u57 Z2948 57),(R Z5277 u107 107),(R u65 Z840 65)⟩,⟨Z1347,Z3809,(R Z5690 u124 124),Z1347⟩,⟨(R u68 Z1864 68),(R Z4632 u115 115),Z6902,(R u68 Z1864 68)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u120 Z2073 120),(R (R Z4773 u78 78) u103 103),Z7053⟩,⟨Z599,Z2666,(R Z5064 u107 107),Z599⟩,⟨(R u53 Z1027 53),Z3331,(R (R Z5409 u115 115) u124 124),(R u53 Z1027 53)⟩,⟨(R (R (R Z1496 u89 89) u95 95) u125 125),(R (R Z4040 u78 78) u124 124),Z6033,(R (R (R Z1496 u89 89) u95 95) u125 125)⟩⟩,⟨⟨(R u68 Z170 68),Z2295,(R (R Z4796 u78 78) u124 124),Z7173⟩,⟨Z658,(R u53 Z2761 53),(R (R Z5139 u103 103) u107 107),Z658⟩,⟨Z1122,Z3594,(R (R Z5479 u91 91) u107 107),Z1122⟩,⟨(R u96 Z1528 96),(R Z4220 u107 107),Z6744,(R u96 Z1528 96)⟩⟩,⟨⟨(R Z276 u78 78),Z2364,(R Z4819 u78 78),(R Z7260 u95 95)⟩,⟨(R u15 Z713 15),(R (R u120 (R Z2906 u119 119) 120) u128 128),(R Z5220 u91 91),(R u15 Z713 15)⟩,⟨(R u57 Z1239 57),Z3741,(R Z5569 u124 124),(R u57 Z1239 57)⟩,⟨Z1712,(R Z4404 u115 115),Z6788,Z1712⟩⟩,⟨⟨(R u65 Z424 65),(R u111 Z2484 111),(R (R Z4857 u78 78) u103 103),(R Z7522 u95 95)⟩,⟨Z908,(R u57 Z2955 57),(R Z5305 u115 115),Z908⟩,⟨(R Z1364 u59 59),Z3861,(R (R Z5723 u103 103) u107 107),(R Z1364 u59 59)⟩,⟨(R u53 Z1885 53),(R Z4663 u124 124),Z6917,(R u53 Z1885 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u106 Z2180 106),(R Z4778 u78 78),(R Z7059 u95 95)⟩,⟨(R u15 Z615 15),(R u53 Z2725 53),(R Z5090 u91 91),(R u15 Z615 15)⟩,⟨(R u117 Z1058 117),Z3357,(R (R Z5445 u91 91) u107 107),(R u117 Z1058 117)⟩,⟨Z1500,(R Z4132 u91 91),Z6713,Z1500⟩⟩,⟨⟨(R u68 Z174 68),Z2320,(R (R (R Z4802 u78 78) u91 91) u103 103),Z7184⟩,⟨Z663,(R u120 (R u117 Z2781 117) 120),(R (R Z5162 u107 107) u124 124),Z663⟩,⟨(R Z1128 u88 88),Z3683,(R (R Z5491 u91 91) u124 124),(R Z1128 u88 88)⟩,⟨(R u96 Z1541 96),Z4248,Z6760,(R u96 Z1541 96)⟩⟩,⟨⟨(R u15 Z301 15),(R u106 Z2380 106),(R (R Z4838 u78 78) u103 103),Z7296⟩,⟨(R u15 Z722 15),(R u57 Z2916 57),Z5228,(R u15 Z722 15)⟩,⟨Z1325,Z3782,(R (R Z5654 u103 103) u107 107),Z1325⟩,⟨Z1782,Z4484,(R (R Z6820 u88 88) u95 95),Z1782⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z2506 u128 128),(R (R (R Z4873 u78 78) u107 107) u124 124),(R Z7598 u95 95)⟩,⟨Z917,(R u57 (R u53 Z3110 53) 57),(R Z5335 u115 115),Z917⟩,⟨Z1398,Z3876,(R (R Z5750 u103 103) u124 124),Z1398⟩,⟨Z1952,(R (R Z4753 u78 78) u91 91),Z6928,Z1952⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1966,(R (R Z4763 u78 78) u115 115),(R Z6978 u88 88)⟩,⟨(R u68 Z580 68),Z2598,(R Z4883 u78 78),(R u68 Z580 68)⟩,⟨(R (R Z969 u91 91) u115 115),(R u64 Z3174 64),(R Z5371 u103 103),(R (R Z969 u91 91) u115 115)⟩,⟨Z1469,Z3891,(R (R Z5809 u107 107) u115 115),Z1469⟩⟩,⟨⟨(R u68 Z160 68),(R (R u106 (R Z2187 u105 105) 106) u122 122),(R Z4785 u78 78),Z7072⟩,⟨(R (R Z648 u78 78) u79 79),(R u117 Z2740 117),(R (R Z5097 u91 91) u115 115),(R (R Z648 u78 78) u79 79)⟩,⟨(R u117 Z1067 117),Z3574,(R (R Z5458 u91 91) u103 103),(R u117 Z1067 117)⟩,⟨Z1509,Z4160,Z6732,Z1509⟩⟩,⟨⟨(R u65 Z212 65),Z2348,(R (R (R Z4808 u78 78) u91 91) u115 115),(R Z7218 u95 95)⟩,⟨Z669,(R u117 Z2786 117),Z5206,Z669⟩,⟨Z1151,Z3721,(R (R Z5501 u91 91) u115 115),Z1151⟩,⟨(R u15 Z1570 15),(R Z4324 u91 91),(R Z6770 u95 95),(R u15 Z1570 15)⟩⟩,⟨⟨(R u68 Z365 68),(R Z2398 u78 78),(R (R Z4846 u78 78) u124 124),(R Z7323 u95 95)⟩,⟨(R u96 Z803 96),(R u57 Z2928 57),Z5250,(R u96 Z803 96)⟩,⟨(R (R Z1339 u89 89) u122 122),Z3792,(R (R Z5677 u107 107) u124 124),(R (R Z1339 u89 89) u122 122)⟩,⟨(R u68 Z1860 68),(R Z4548 u103 103),(R Z6892 u95 95),(R u68 Z1860 68)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2030,(R (R Z4769 u78 78) u91 91),(R Z7005 u95 95)⟩,⟨(R u68 Z589 68),(R Z2634 u59 59),(R (R (R Z4895 u78 78) u115 115) u124 124),(R u68 Z589 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z5400 u124 124),(R u68 Z1006 68)⟩,⟨Z1473,(R Z4020 u78 78),(R (R Z5844 u115 115) u124 124),Z1473⟩⟩,⟨⟨(R u68 Z167 68),(R (R Z2215 u47 47) u59 59),(R Z4791 u78 78),(R Z7098 u95 95)⟩,⟨Z655,Z2753,(R Z5110 u115 115),Z655⟩,⟨Z1107,Z3589,(R (R Z5474 u91 91) u107 107),Z1107⟩,⟨Z1519,Z4200,Z6738,Z1519⟩⟩,⟨⟨(R u65 Z219 65),Z2357,(R (R Z4815 u78 78) u103 103),Z7241⟩,⟨(R u15 Z708 15),(R u53 Z2818 53),(R Z5215 u91 91),(R u15 Z708 15)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z3737,(R (R Z5554 u107 107) u115 115),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z4364 u91 91),Z6782,(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R u64 Z2473 64),(R (R Z4852 u78 78) u103 103),(R Z7366 u95 95)⟩,⟨Z864,(R u57 Z2950 57),(R Z5278 u107 107),Z864⟩,⟨Z1349,Z3830,(R Z5705 u124 124),Z1349⟩,⟨Z1871,(R Z4640 u124 124),(R Z6908 u95 95),Z1871⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u120 Z2076 120),(R (R Z4775 u78 78) u107 107),Z7055⟩,⟨(R u15 Z602 15),Z2668,(R Z5079 u107 107),(R u15 Z602 15)⟩,⟨(R u53 Z1032 53),Z3337,(R Z5415 u124 124),(R u53 Z1032 53)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4044 u78 78),Z6189,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u68 Z171 68),(R Z2316 u47 47),(R Z4797 u78 78),Z7175⟩,⟨Z659,(R u53 Z2762 53),(R Z5157 u107 107),Z659⟩,⟨(R Z1124 u88 88),Z3595,(R Z5482 u91 91),(R Z1124 u88 88)⟩,⟨(R u96 Z1530 96),Z4224,Z6749,(R u96 Z1530 96)⟩⟩,⟨⟨(R Z279 u78 78),Z2368,(R (R Z4821 u78 78) u115 115),(R Z7261 u95 95)⟩,⟨(R u15 Z716 15),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R Z5224 u103 103),(R u15 Z716 15)⟩,⟨(R u57 Z1242 57),Z3756,Z5570,(R u57 Z1242 57)⟩,⟨(R u106 Z1746 106),(R Z4412 u124 124),Z6789,(R u106 Z1746 106)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R u111 Z2485 111),(R (R Z4868 u78 78) u107 107),(R Z7574 u88 88)⟩,⟨Z911,(R u64 Z3069 64),(R Z5310 u124 124),Z911⟩,⟨(R Z1365 u59 59),Z3873,(R (R Z5727 u103 103) u115 115),(R Z1365 u59 59)⟩,⟨(R u117 Z1905 117),(R Z4704 u115 115),Z6919,(R u117 Z1905 117)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R Z4779 u78 78) u115 115),Z7063⟩,⟨Z644,(R u53 Z2731 53),(R (R Z5091 u91 91) u103 103),Z644⟩,⟨(R u117 Z1059 117),Z3462,(R Z5446 u91 91),(R u117 Z1059 117)⟩,⟨Z1505,Z4136,Z6716,Z1505⟩⟩,⟨⟨(R u65 Z202 65),(R Z2321 u47 47),(R (R (R Z4804 u78 78) u91 91) u107 107),Z7189⟩,⟨Z664,(R u120 (R u117 Z2782 117) 120),(R Z5163 u107 107),Z664⟩,⟨Z1134,Z3684,(R (R Z5494 u91 91) u115 115),Z1134⟩,⟨(R Z1551 u78 78),Z4260,Z6764,(R Z1551 u78 78)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z2382,(R (R Z4840 u78 78) u107 107),Z7297⟩,⟨(R (R u15 Z729 15) u47 47),(R u57 Z2917 57),Z5229,(R (R u15 Z729 15) u47 47)⟩,⟨Z1326,Z3786,(R Z5672 u107 107),Z1326⟩,⟨(R (R (R Z1817 u103 103) u107 107) u115 115),(R Z4496 u115 115),(R Z6825 u88 88),(R (R (R Z1817 u103 103) u107 107) u115 115)⟩⟩,⟨⟨(R (R (R Z544 u79 79) u91 91) u107 107),(R u57 (R u53 Z2512 53) 57),(R (R Z4874 u78 78) u107 107),(R Z7601 u95 95)⟩,⟨Z935,(R u57 (R u53 Z3122 53) 57),(R Z5337 u124 124),Z935⟩,⟨(R u96 Z1431 96),Z3877,(R Z5794 u107 107),(R u96 Z1431 96)⟩,⟨Z1954,(R Z4756 u78 78),(R Z6937 u95 95),Z1954⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z1974,(R (R Z4765 u78 78) u124 124),(R Z6983 u95 95)⟩,⟨(R u68 Z581 68),Z2602,(R (R Z4884 u78 78) u115 115),(R u68 Z581 68)⟩,⟨(R u4 Z989 4),Z3183,(R (R Z5387 u107 107) u124 124),(R u4 Z989 4)⟩,⟨Z1470,(R (R Z3992 u78 78) u91 91),(R Z5820 u124 124),Z1470⟩⟩,⟨⟨(R u68 Z161 68),(R (R Z2210 u47 47) u59 59),(R Z4787 u78 78),(R Z7073 u95 95)⟩,⟨(R (R Z649 u78 78) u79 79),(R u117 Z2741 117),(R (R Z5099 u91 91) u124 124),(R (R Z649 u78 78) u79 79)⟩,⟨(R u117 Z1069 117),Z3575,(R (R (R Z5461 u91 91) u103 103) u124 124),(R u117 Z1069 117)⟩,⟨Z1510,(R Z4172 u115 115),Z6733,Z1510⟩⟩,⟨⟨(R u65 Z213 65),Z2350,(R (R (R Z4810 u78 78) u91 91) u124 124),Z7223⟩,⟨Z670,(R u117 Z2787 117),(R (R Z5211 u91 91) u103 103),Z670⟩,⟨Z1155,Z3722,(R (R Z5506 u91 91) u124 124),Z1155⟩,⟨(R u96 Z1644 96),(R (R Z4336 u91 91) u107 107),Z6774,(R u96 Z1644 96)⟩⟩,⟨⟨(R u68 Z367 68),(R u127 (R u111 Z2430 111) 127),(R Z4847 u78 78),(R (R Z7334 u88 88) u95 95)⟩,⟨(R u96 Z804 96),(R (R u57 Z2929 57) u59 59),(R (R Z5265 u103 103) u124 124),(R u96 Z804 96)⟩,⟨Z1343,Z3806,(R Z5678 u107 107),Z1343⟩,⟨(R u68 Z1862 68),(R (R Z4604 u107 107) u115 115),Z6897,(R u68 Z1862 68)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2032,(R Z4770 u78 78),(R Z7007 u95 95)⟩,⟨(R u68 Z590 68),(R Z2635 u59 59),(R (R Z4896 u78 78) u115 115),(R u68 Z590 68)⟩,⟨(R u68 Z1012 68),(R u64 Z3276 64),Z5401,(R u68 Z1012 68)⟩,⟨Z1481,(R Z4024 u78 78),(R Z5850 u124 124),Z1481⟩⟩,⟨⟨(R u68 Z168 68),Z2248,(R Z4792 u78 78),(R (R Z7109 u88 88) u95 95)⟩,⟨Z656,(R u53 Z2758 53),(R Z5129 u107 107),Z656⟩,⟨Z1110,Z3591,(R (R Z5475 u91 91) u107 107),Z1110⟩,⟨Z1520,Z4208,(R Z6739 u95 95),Z1520⟩⟩,⟨⟨Z248,Z2358,(R (R Z4817 u78 78) u107 107),Z7244⟩,⟨(R u15 Z710 15),(R u53 Z2819 53),(R (R Z5217 u91 91) u115 115),(R u15 Z710 15)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z3738,(R Z5561 u115 115),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z4392,Z6783,(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R u111 Z2481 111),(R (R (R Z4854 u78 78) u103 103) u115 115),(R Z7414 u95 95)⟩,⟨Z882,(R u57 Z2951 57),(R Z5283 u107 107),Z882⟩,⟨Z1358,Z3837,(R (R Z5718 u103 103) u107 107),Z1358⟩,⟨(R u53 Z1874 53),Z4644,Z6912,(R u53 Z1874 53)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z2078 u103 103),(R Z4776 u78 78),Z7057⟩,⟨(R u15 Z603 15),(R (R Z2716 u115 115) u124 124),Z5081,(R u15 Z603 15)⟩,⟨(R u53 Z1038 53),Z3339,(R (R Z5426 u91 91) u115 115),(R u53 Z1038 53)⟩,⟨(R (R Z1498 u89 89) u125 125),Z4124,(R Z6197 u95 95),(R (R Z1498 u89 89) u125 125)⟩⟩,⟨⟨(R u68 Z172 68),(R Z2318 u47 47),(R (R Z4799 u78 78) u91 91),(R Z7179 u95 95)⟩,⟨Z660,(R u53 Z2763 53),(R Z5158 u107 107),Z660⟩,⟨(R Z1125 u88 88),Z3596,(R Z5486 u91 91),(R Z1125 u88 88)⟩,⟨(R u96 Z1537 96),(R Z4236 u115 115),Z6751,(R u96 Z1537 96)⟩⟩,⟨⟨(R Z280 u78 78),(R u106 Z2375 106),(R (R Z4823 u78 78) u124 124),Z7274⟩,⟨(R u15 Z717 15),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),(R Z5226 u107 107),(R u15 Z717 15)⟩,⟨(R u57 Z1248 57),Z3763,(R (R Z5578 u115 115) u124 124),(R u57 Z1248 57)⟩,⟨(R u106 Z1755 106),Z4416,(R Z6809 u95 95),(R u106 Z1755 106)⟩⟩,⟨⟨(R Z487 u78 78),(R u111 Z2487 111),(R (R Z4869 u78 78) u107 107),Z7584⟩,⟨Z913,(R u64 Z3070 64),(R (R Z5318 u91 91) u107 107),Z913⟩,⟨(R Z1367 u59 59),Z3874,(R (R Z5735 u103 103) u124 124),(R Z1367 u59 59)⟩,⟨(R Z1919 u103 103),(R Z4724 u124 124),(R Z6923 u95 95),(R Z1919 u103 103)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R u106 (R Z2184 u105 105) 106),(R (R Z4781 u78 78) u124 124),Z7064⟩,⟨Z645,(R u53 Z2732 53),(R (R Z5093 u91 91) u107 107),Z645⟩,⟨(R u117 Z1062 117),Z3540,(R Z5448 u91 91),(R u117 Z1062 117)⟩,⟨Z1506,Z4144,Z6718,Z1506⟩⟩,⟨⟨(R u65 Z206 65),(R u111 Z2323 111),(R (R Z4805 u78 78) u91 91),(R Z7190 u88 88)⟩,⟨Z665,(R u120 (R u117 Z2783 117) 120),(R Z5175 u124 124),Z665⟩,⟨Z1135,Z3686,(R (R Z5496 u91 91) u124 124),Z1135⟩,⟨Z1564,(R Z4302 u124 124),Z6766,Z1564⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R u106 Z2385 106),(R Z4841 u78 78),(R Z7298 u95 95)⟩,⟨(R (R u15 Z731 15) u47 47),(R u57 Z2918 57),(R Z5232 u124 124),(R (R u15 Z731 15) u47 47)⟩,⟨(R (R Z1336 u89 89) u122 122),Z3787,(R Z5673 u107 107),(R (R Z1336 u89 89) u122 122)⟩,⟨(R u4 Z1828 4),(R (R Z4520 u103 103) u107 107),(R Z6852 u95 95),(R u4 Z1828 4)⟩⟩,⟨⟨(R (R (R Z545 u79 79) u91 91) u107 107),(R u57 (R u53 Z2518 53) 57),(R (R Z4878 u78 78) u115 115),(R (R Z7656 u88 88) u95 95)⟩,⟨(R Z966 u115 115),(R u57 (R u53 Z3123 53) 57),(R Z5354 u107 107),(R Z966 u115 115)⟩,⟨(R u96 Z1432 96),Z3878,(R (R Z5797 u107 107) u115 115),(R u96 Z1432 96)⟩,⟨Z1961,(R (R Z4759 u78 78) u107 107),Z6942,Z1961⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11290 ok11290)
