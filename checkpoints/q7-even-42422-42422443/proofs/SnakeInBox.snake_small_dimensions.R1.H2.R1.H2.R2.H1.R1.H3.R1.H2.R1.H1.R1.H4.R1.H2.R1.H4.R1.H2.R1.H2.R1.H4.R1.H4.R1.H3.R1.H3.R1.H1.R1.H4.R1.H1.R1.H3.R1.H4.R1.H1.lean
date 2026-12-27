import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
private def s35765 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1121531563521933528) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 1134993975837704197) (lf 11208532131) (lf 11208532131)) (node (lf 16980091061) (lf 9298167921729048674362) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 91269397528596) (lf 1794139) (lf 1794139))) (node (node (lf 1138699) (lf 3195163) (lf 1138699) (lf 1138699)) (node (lf 11745452171) (lf 1035953267547095140) (lf 11745452171) (lf 11745452171)) (node (lf 1026930679425286276) (lf 1022399588180606988) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678058756990325784612) (lf 8560145018799807512602) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1543675923) (lf 3375445) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688749) (lf 139650057355316) (lf 62125695688749) (lf 62125695688749)) (node (lf 114912724082829) (lf 11811971120) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133264657432618) (lf 7969840217733447778360) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 102815008776331) (lf 3359103) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819161239) (lf 138555109113976) (lf 12819161239) (lf 12819161239)) (node (lf 14430134467) (lf 5682263785514463297550) (lf 14430134467) (lf 14430134467)) (lf 679987))) (node (node (node (lf 1597575) (lf 139104664527037) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 963865986829303854) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 2089151) (lf 1026932872743518284) (lf 2089151) (lf 2089151)) (node (lf 15101288655) (lf 127553281785876) (lf 15101288655) (lf 15101288655))) (node (node (lf 1155085) (lf 3309863) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 113260301500446) (lf 95119232770189) (lf 95119232770189)) (node (lf 7896134315035445444742) (lf 15234875406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108203214782563297027211302) (lf 101165807632416) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 810731505810817156) (lf 3539291) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959840787) (lf 125358016593996) (lf 3959840787) (lf 3959840787)) (node (lf 12322920481182758551566) (lf 972881979761164350) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389533805) (lf 114361960628286) (lf 8389533805) (lf 8389533805))) (node (node (lf 34636831121431) (lf 11678048302) (lf 34636831121431) (lf 34636831121431)) (node (lf 1405189058262794264) (lf 9298140884738121613342) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 48934106587159) (lf 7674539167076483022862) (lf 48934106587159) (lf 48934106587159)) (lf 9224480056518695862450))) (node (node (node (lf 1613957) (lf 3260675) (lf 1613957) (lf 1613957)) (node (lf 2751782949) (lf 981886982274367546) (lf 2751782949) (lf 2751782949)) (node (lf 12819308705) (lf 9371954909019137376334) (lf 12819308705) (lf 12819308705)) (node (lf 14430101663) (lf 87970996813846) (lf 14430101663) (lf 14430101663))) (node (node (lf 81605370651179753903570950) (lf 3522869) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1433647) (lf 119858310889516) (lf 1433647) (lf 1433647)) (node (lf 13490512069) (lf 15234940950) (lf 13490512069) (lf 13490512069)) (node (lf 62129454243913) (lf 8560081973902582349860) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14429642899) (lf 3506535) (lf 14429642899) (lf 14429642899)) (node (lf 33538930286629) (lf 123159664394326) (lf 33538930286629) (lf 33538930286629)) (node (lf 8781587041621250719886) (lf 15235481688) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7584211047)) (node (node (lf 10805829783) (lf 14362001415) (lf 10805829783) (lf 10805829783)) (node (lf 34638710399027) (lf 9298194935630231552044) (lf 34638710399027) (lf 34638710399027)) (node (lf 16577650887) (lf 101164599672846) (lf 16577650887) (lf 16577650887)) (lf 16980549813))) (node (node (node (lf 79791760605869320014184452) (lf 3211535) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637749925) (lf 113258758275150) (lf 15637749925) (lf 15637749925)) (node (lf 13356277955) (lf 8486529217773582450784) (lf 13356277955) (lf 13356277955)) (node (lf 15101272225) (lf 114359276273686) (lf 15101272225) (lf 15101272225))) (node (node (lf 3288473613) (lf 3195205) (lf 3288473613) (lf 3288473613)) (node (lf 131403519221927) (lf 126455514972206) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698520779) (lf 1022425978070679588) (lf 14698520779) (lf 14698520779)) (node (lf 1117020816129425576) (lf 104464745218086) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12416393367) (lf 3473779) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424759972) (lf 15033303136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085573321) (lf 87970325725196) (lf 123709085573321) (lf 123709085573321)) (lf 62129454063665)) (node (node (lf 53328528793625) (lf 16643981317) (lf 53328528793625) (lf 53328528793625)) (node (lf 9224227824150620029098) (lf 1135002771931398190) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8120901657) (lf 5682272796012252938260) (lf 8120901657) (lf 8120901657)) (lf 2089207)))) (node (node (node (node (lf 286731) (lf 1121531562716496056) (lf 286731) (lf 286731)) (node (lf 8338730055520019054755) (lf 837764097616855084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1564735) (lf 9150512914241415659596) (lf 1564735) (lf 1564735)) (node (lf 1126020317460381850) (lf 7969822183543728963604) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 5033271307) (lf 3490079) (lf 5033271307) (lf 5033271307)) (node (lf 1417261) (lf 1117018060839911524) (lf 1417261) (lf 1417261)) (node (lf 47834058006599) (lf 1022420478901846028) (lf 47834058006599) (lf 47834058006599)) (node (lf 134705812644005) (lf 114359544709146) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10403094675) (lf 3408215) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 119859250413626) (lf 62125695672337) (lf 62125695672337)) (node (lf 1062963875027697860) (lf 936849884207251512) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1941707) (lf 114361557975096) (lf 1941707) (lf 1941707))) (node (node (lf 120409073868939) (lf 3473791) (lf 120409073868939) (lf 120409073868939)) (node (lf 855785096216887446) (lf 8412490003615593103390) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 981902380672499858) (lf 5682272792713718054926) (lf 981902380672499858) (lf 981902380672499858)) (lf 2007267))) (node (node (node (lf 1335443) (lf 139105000063164) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 1035923580733145134) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325103) (lf 9150621000632472748108) (lf 12819325103) (lf 12819325103)) (node (lf 17114603735) (lf 7231817313704694988822) (lf 17114603735) (lf 17114603735))) (node (node (lf 9887797121270329483268) (lf 3522861) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 130304007577765) (lf 125354929586206) (lf 130304007577765) (lf 130304007577765)) (node (lf 8486466157489704943750) (lf 1022431474555158548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 135805726941351) (lf 8560145022098342395936) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 98966248267908) (lf 3490145) (lf 98966248267908) (lf 98966248267908)) (node (lf 12148170899) (lf 138552156323916) (lf 12148170899) (lf 12148170899)) (node (lf 114912858300559) (lf 15235317828) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693645) (lf 118760409858116) (lf 7315693645) (lf 7315693645))) (node (node (lf 34636696870927) (lf 12080701492) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711622837) (lf 1035914783230836766) (lf 16711622837) (lf 16711622837)) (node (lf 12618104419557713690646) (lf 7231844330904412749838) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 991349))) (node (node (node (lf 581639) (lf 3178761) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 927853682484691020) (lf 3288670245) (lf 3288670245)) (node (lf 12685025441) (lf 8486484176279750525014) (lf 12685025441) (lf 12685025441)) (node (lf 1008926177661403294) (lf 91269531746326) (lf 1008926177661403294) (lf 1008926177661403294))) (node (node (lf 113811198828687) (lf 3277113) (lf 113811198828687) (lf 113811198828687)) (node (lf 26941189316623) (lf 11543642156) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027399365) (lf 1022431474957811738) (lf 14027399365) (lf 14027399365)) (node (lf 62129454227497) (lf 7010609514903689986084) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1677910037) (lf 3441003) (lf 1677910037) (lf 1677910037)) (node (lf 64325524299797) (lf 136353804124246) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843434573) (lf 5903597691702104670220) (lf 62127843434573) (lf 62127843434573)) (lf 8523735143)) (node (node (lf 87421577519247) (lf 15033475168) (lf 87421577519247) (lf 87421577519247)) (node (lf 34638576115739) (lf 8265069182209072152622) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076770979996205891734) (lf 7305766415188206534670) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523817079))) (node (node (node (lf 1646727) (lf 3178773) (lf 1646727) (lf 1646727)) (node (lf 1400875) (lf 1035945570965700694) (lf 1400875) (lf 1400875)) (node (lf 14161600707) (lf 9371981940512506298464) (lf 14161600707) (lf 14161600707)) (node (lf 827491) (lf 7010483408616565243930) (lf 827491) (lf 827491))) (node (node (lf 5436219409) (lf 3227975) (lf 5436219409) (lf 5436219409)) (node (lf 96218744414351) (lf 139649654702126) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893197963) (lf 11006664740) (lf 13893197963) (lf 13893197963)) (node (lf 1117020815994978472) (lf 127554489745446) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 14563877013) (lf 3408249) (lf 14563877013) (lf 14563877013)) (node (lf 9002857885867424645268) (lf 126459138850916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008921229322191048) (lf 7674638245168773726220) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 13577312605488510795824)) (node (node (lf 1297089471455674392) (lf 16912449541) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 9224227823600260169882) (lf 9298167918430513791028) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930391) (lf 82473304375316) (lf 136904298930391) (lf 136904298930391)) (lf 2039929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1007707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1026915281966759980) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216607263) (lf 8412697194487219961932) (lf 69823216607263) (lf 69823216607263)) (node (lf 1024091) (lf 8560136008302017871892) (lf 1024091) (lf 1024091))) (node (node (lf 11476770955) (lf 3277089) (lf 11476770955) (lf 11476770955)) (node (lf 33538393350157) (lf 1117019160351539302) (lf 33538393350157) (lf 33538393350157)) (node (lf 98530627489893313900199942) (lf 1022435872064864268) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041039229092) (lf 6936714450018637217824) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 12013723795) (lf 3178841) (lf 12013723795) (lf 12013723795)) (node (lf 11879702697) (lf 12483166266) (lf 11879702697) (lf 11879702697)) (node (lf 1062962225558880396) (lf 16845832248) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958091) (lf 8560145037491505184828) (lf 1958091) (lf 1958091))) (node (node (lf 981886983952621706) (lf 98965106622469) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1107989974287171734) (lf 8486285987109820284958) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 729157) (lf 7231799294908138962958) (lf 729157) (lf 729157)) (lf 2023635))) (node (node (node (lf 1089541) (lf 14093884496544902529086) (lf 1089541) (lf 1089541)) (node (lf 10847144904496058220550) (lf 1135002772535476270) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 140200551866543) (lf 8043744299713359953998) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114603679) (lf 84672461881366) (lf 17114603679) (lf 17114603679))) (node (node (lf 918813498284261508) (lf 3457327) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304812884133) (lf 138549069316126) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973286983) (lf 15234924564) (lf 5973286983) (lf 5973286983)) (node (lf 9076870068535266394278) (lf 108862389141536) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 10256524826167014998022) (lf 3424613) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824099) (lf 123159127523406) (lf 12550824099) (lf 12550824099)) (node (lf 14027448463) (lf 15235334214) (lf 14027448463) (lf 14027448463)) (node (lf 7315497005) (lf 127556637229126) (lf 7315497005) (lf 7315497005))) (node (node (lf 10551816850933027127310) (lf 12483354682) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 16711622825) (lf 8412499018511429255212) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748119) (lf 8560027918612425900046) (lf 119311441748119) (lf 119311441748119)) (lf 8389566517))) (node (node (node (lf 1630343) (lf 3293449) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 1035940073407561804) (lf 7046832169) (lf 7046832169)) (node (lf 104466222612640) (lf 9371954913417183887446) (lf 104466222612640) (lf 104466222612640)) (node (lf 1144034166482518174) (lf 101165136543766) (lf 1144034166482518174) (lf 1144034166482518174))) (node (node (lf 7600842271574581174406) (lf 3440955) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 91277957880799342247591950) (lf 98967723868206) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15638077641) (lf 855771896774901792) (lf 15638077641) (lf 15638077641)) (node (lf 108807751456828358694338600) (lf 7674728330355460833316) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214797333) (lf 3408241) (lf 2214797333) (lf 2214797333)) (node (lf 101716973740181) (lf 125358956118106) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843434513) (lf 6051198665889813790732) (lf 62127843434513) (lf 62127843434513)) (lf 7449731119)) (node (node (lf 10671579279) (lf 15301910628) (lf 10671579279) (lf 10671579279)) (node (lf 94905178124558541550600218) (lf 9298122879135705120814) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901719) (lf 104463134605326) (lf 8120901719) (lf 8120901719)) (lf 8523800663))) (node (node (node (lf 1646725) (lf 3293461) (lf 1646725) (lf 1646725)) (node (lf 3959808043) (lf 1135024762163740677) (lf 3959808043) (lf 3959808043)) (node (lf 6778560579) (lf 1135032458745348196) (lf 6778560579) (lf 6778560579)) (node (lf 1876195) (lf 8560009910810986151962) (lf 1876195) (lf 1876195))) (node (node (lf 14026940559) (lf 3440975) (lf 14026940559) (lf 14026940559)) (node (lf 131404458745999) (lf 117659824472116) (lf 131404458745999) (lf 131404458745999)) (node (lf 1679437) (lf 1022425978204897318) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 104465416306736) (lf 892971) (lf 892971))) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12819308711) (lf 139653278580836) (lf 12819308711) (lf 12819308711)) (node (lf 1008921229322158224) (lf 103363488743436) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 958563)) (node (node (lf 10805829785) (lf 17046683653) (lf 10805829785) (lf 10805829785)) (node (lf 68723570860077) (lf 9372080995515052818484) (lf 68723570860077) (lf 68723570860077)) (node (lf 136904298930377) (lf 6789122476433113088020) (lf 136904298930377) (lf 136904298930377)) (lf 13872496543863466164280)))) (node (node (node (node (lf 1597573) (lf 2056411) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 810743599364210734) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 1008918474234003532) (lf 12819325087) (lf 12819325087)) (node (lf 8389402701) (lf 107762072190996) (lf 8389402701) (lf 8389402701))) (node (node (lf 13624270987) (lf 3260709) (lf 13624270987) (lf 13624270987)) (node (lf 90673421238057828838834188) (lf 95668115193886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 127008023060679) (lf 936826794463068174) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 7674638256163890004000) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 797232803100295312) (lf 113263388508236) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 44535523106831) (lf 15235252284) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 114361826410556) (lf 1663147) (lf 1663147))) (node (node (lf 18144022454295) (lf 11543085061) (lf 18144022454295) (lf 18144022454295)) (node (lf 66524279119897) (lf 9297996769550045495326) (lf 66524279119897) (lf 66524279119897)) (node (lf 958485) (lf 5903651735997144842254) (lf 958485) (lf 958485)) (lf 2056371))) (node (node (node (lf 565253) (lf 17114718399) (lf 565253) (lf 565253)) (node (lf 15503515811) (lf 1026919677798285319) (lf 15503515811) (lf 15503515811)) (node (lf 12819341497) (lf 8412724217184495861838) (lf 12819341497) (lf 12819341497)) (node (lf 17114554575) (lf 7231844335302459260950) (lf 17114554575) (lf 17114554575))) (node (node (lf 1171471) (lf 3309873) (lf 1171471) (lf 1171471)) (node (lf 8707655931444491223180) (lf 102266124582956) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047028805) (lf 1022408384944848918) (lf 7047028805) (lf 7047028805)) (node (lf 1908841) (lf 118757993938976) (lf 1908841) (lf 1908841))) (node (node (lf 10671562903) (lf 3359079) (lf 10671562903) (lf 10671562903)) (node (lf 31339638579237) (lf 136353267253326) (lf 31339638579237) (lf 31339638579237)) (node (lf 16040714439) (lf 15235416144) (lf 16040714439) (lf 16040714439)) (node (lf 16980484301) (lf 127557845188696) (lf 16980484301) (lf 16980484301))) (node (node (lf 88521357615247) (lf 13691314252) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622837) (lf 9371783753541599313964) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 91268994875406) (lf 119311441649815) (lf 119311441649815)) (lf 16980582645))) (node (node (node (lf 139269) (lf 3244301) (lf 139269) (lf 139269)) (node (lf 12416524455) (lf 1117004866834595916) (lf 12416524455) (lf 12416524455)) (node (lf 1597507) (lf 1035947768579670106) (lf 1597507) (lf 1597507)) (node (lf 6510223393) (lf 104463671476246) (lf 6510223393) (lf 6510223393))) (node (node (lf 2214731791) (lf 3309885) (lf 2214731791) (lf 2214731791)) (node (lf 97318524510375) (lf 117659421818926) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107537483) (lf 1022408385884373028) (lf 6107537483) (lf 6107537483)) (node (lf 136904835915945) (lf 127554355527716) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 5972959257) (lf 3506545) (lf 5972959257) (lf 5972959257)) (node (lf 101716973625493) (lf 138553095848026) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553310987325458780586000) (lf 84671790792716) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17114718415)) (node (node (lf 12819095703) (lf 15435874311) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559963) (lf 8486529190285791756334) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526426882073) (lf 7969930266636251168782) (lf 66526426882073) (lf 66526426882073)) (lf 16712130775))) (node (node (node (lf 1384601) (lf 3277079) (lf 1384601) (lf 1384601)) (node (lf 12550774955) (lf 119855693824090) (lf 12550774955) (lf 12550774955)) (node (lf 125907840311491) (lf 1135043453861691504) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 96767358402586) (lf 1876069) (lf 1876069))) (node (node (lf 11879587985) (lf 3211601) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715618958) (lf 126455917625396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436448837) (lf 1044959919260631078) (lf 5436448837) (lf 5436448837)) (node (lf 811083) (lf 8560262124484747264048) (lf 811083) (lf 811083))) (node (node (lf 50031738707979) (lf 3416479) (lf 50031738707979) (lf 50031738707979)) (node (lf 16577405079) (lf 139653412798566) (lf 16577405079) (lf 16577405079)) (node (lf 745555) (lf 114358605185036) (lf 745555) (lf 745555)) (lf 974931)) (node (node (lf 15100813457) (lf 774706006252159006) (lf 15100813457) (lf 15100813457)) (node (lf 12685107373) (lf 8265105217603160948794) (lf 12685107373) (lf 12685107373)) (node (lf 1117015867454570648) (lf 7010501419716539875348) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 136905775325369))))) (node (node (node (node (node (lf 155653) (lf 1121531563521933496) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 1134993975837704199) (lf 11476967587) (lf 11476967587)) (node (lf 16980091053) (lf 1135009369001164858) (lf 16980091053) (lf 16980091053)) (node (lf 12765696388194831515674) (lf 8560081965106489327636) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 1006739467) (lf 3244315) (lf 1006739467) (lf 1006739467)) (node (lf 12550758563) (lf 1035953267681312868) (lf 12550758563) (lf 12550758563)) (node (lf 1026932878448541828) (lf 1022401787203895308) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 107598678076771388835266596) (lf 104463939911706) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812111379) (lf 3424597) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688745) (lf 112162668904506) (lf 62125695688745) (lf 62125695688745)) (node (lf 112713566560397) (lf 15235153968) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 103366441533496) (lf 1958125) (lf 1958125))) (node (node (lf 120407194820747) (lf 3383707) (lf 120407194820747) (lf 120407194820747)) (node (lf 16577454247) (lf 139654620758136) (lf 16577454247) (lf 16577454247)) (node (lf 14430134419) (lf 5903624714399380570126) (lf 14430134419) (lf 14430134419)) (lf 111830139851395718072385586))) (node (node (node (lf 1204363) (lf 139105000128748) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 981880385338818606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 9150611993433217990732) (lf 12819226783) (lf 12819226783)) (node (lf 17114603739) (lf 5903651740395191353366) (lf 17114603739) (lf 17114603739))) (node (node (lf 9887652990688889487364) (lf 3375405) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059277) (lf 117658348077086) (lf 103915460059277) (lf 103915460059277)) (node (lf 8486430125394151096454) (lf 16845488142) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 103364830920736) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 83572884127876) (lf 3195229) (lf 83572884127876) (lf 83572884127876)) (node (lf 1482931) (lf 126457528238156) (lf 1482931) (lf 1482931)) (node (lf 12322920481182758518798) (lf 12751495230) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7584194637) (lf 118760007204926) (lf 7584194637) (lf 7584194637))) (node (node (lf 34636831121423) (lf 12080021509) (lf 34636831121423) (lf 34636831121423)) (node (lf 11511308765289616048152) (lf 9298167906335885885470) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 48934106488855) (lf 84671925010446) (lf 48934106488855) (lf 48934106488855)) (lf 2007157))) (node (node (node (lf 122887) (lf 3416479) (lf 122887) (lf 122887)) (node (lf 3288670247) (lf 1026922978548154426) (lf 3288670247) (lf 3288670247)) (node (lf 12819243169) (lf 9298194954321929224270) (lf 12819243169) (lf 12819243169)) (node (lf 17114521759) (lf 6789140491931134230550) (lf 17114521759) (lf 17114521759))) (node (node (lf 81605370723237347941498886) (lf 3178809) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941189349415) (lf 123156845821996) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027399367) (lf 16845553686) (lf 14027399367) (lf 14027399367)) (node (lf 62129454243881) (lf 96768029491236) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 14429708439) (lf 3309929) (lf 14429708439) (lf 14429708439)) (node (lf 33538930286613) (lf 125358687682646) (lf 33538930286613) (lf 33538930286613)) (node (lf 1712209) (lf 16846094424) (lf 1712209) (lf 1712209)) (lf 8523751535)) (node (node (lf 105014166282383) (lf 14362402902) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638710399003) (lf 9372080991117006307372) (lf 34638710399003) (lf 34638710399003)) (node (lf 14430036119) (lf 8560136005003482988558) (lf 14430036119) (lf 14430036119)) (lf 16443547829))) (node (node (node (lf 1187975) (lf 3244303) (lf 1187975) (lf 1187975)) (node (lf 12416589993) (lf 1117005966212005966) (lf 12416589993) (lf 12416589993)) (node (lf 13624713411) (lf 1026943867859796064) (lf 13624713411) (lf 13624713411)) (node (lf 15101206689) (lf 118757322850326) (lf 15101206689) (lf 15101206689))) (node (node (lf 5435957261) (lf 3227973) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155279) (lf 11677859886) (lf 105015240155279) (lf 105015240155279)) (node (lf 13758980235) (lf 936838889090973732) (lf 13758980235) (lf 13758980235)) (node (lf 1049465172316979368) (lf 107763280150566) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14563877015) (lf 3539315) (lf 14563877015) (lf 14563877015)) (node (lf 9002857885867424759956) (lf 136354475212896) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709085573265) (lf 7674584201973245181964) (lf 123709085573265) (lf 123709085573265)) (lf 13577312605488510992464)) (node (node (lf 53328528793617) (lf 16644087928) (lf 53328528793617) (lf 53328528793617)) (node (lf 9224227824150620029082) (lf 8264979113515059462196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66526963769417) (lf 5903633724897170210836) (lf 66526963769417) (lf 66526963769417)) (lf 16577781975)))) (node (node (node (node (lf 548875) (lf 1121530463204868280) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 918828890909671468) (lf 1351717) (lf 1351717)) (node (lf 34638576082975) (lf 9298086866831360507980) (lf 34638576082975) (lf 34638576082975)) (node (lf 794715) (lf 101165002326036) (lf 794715) (lf 794715))) (node (node (lf 1812062219) (lf 3178785) (lf 1812062219) (lf 1812062219)) (node (lf 24741897609229) (lf 1117018059967332359) (lf 24741897609229) (lf 24741897609229)) (node (lf 56630687899719) (lf 1022421578413490188) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108474179749) (lf 118757591285786) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12013707411) (lf 3424599) (lf 12013707411) (lf 12013707411)) (node (lf 11215841098488869093392) (lf 123157785346106) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 936861435992506508) (lf 1022435875017654328) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1941675) (lf 118759604551736) (lf 1941675) (lf 1941675))) (node (node (lf 837756402512576650) (lf 3506559) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1107989974287270054) (lf 9297933719155262193694) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 729171) (lf 5903633721598635327502) (lf 729171) (lf 729171)) (lf 2007251))) (node (node (node (lf 1597587) (lf 1139548161054703804) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 95666438012974) (lf 1368103) (lf 1368103)) (node (lf 12819325087) (lf 9298194953222417596492) (lf 12819325087) (lf 12819325087)) (node (lf 15101255839) (lf 7674539171474529533974) (lf 15101255839) (lf 15101255839))) (node (node (lf 112711552835723) (lf 3359023) (lf 112711552835723) (lf 112711552835723)) (node (lf 103915728511117) (lf 126454441230366) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646665) (lf 1022435872601735188) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 104464342564896) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1237015) (lf 3514795) (lf 1237015) (lf 1237015)) (node (lf 1532083) (lf 139651667968076) (lf 1532083) (lf 1532083)) (node (lf 14027448519) (lf 1022431477910601798) (lf 14027448519) (lf 14027448519)) (node (lf 7315693613) (lf 127556503011396) (lf 7315693613) (lf 7315693613))) (node (node (lf 34636696838159) (lf 12482723845) (lf 34636696838159) (lf 34636696838159)) (node (lf 1515689) (lf 9150620975343705309214) (lf 1515689) (lf 1515689)) (node (lf 12618104419007622332438) (lf 7674566188674247294990) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 8121131061))) (node (node (node (lf 1171591) (lf 3211529) (lf 1171591) (lf 1171591)) (node (lf 3825541157) (lf 981896877879017548) (lf 3825541157) (lf 3825541157)) (node (lf 12416589985) (lf 981902374027870294) (lf 12416589985) (lf 12416589985)) (node (lf 1144037465285902494) (lf 7010555464011580047382) (lf 1144037465285902494) (lf 1144037465285902494))) (node (node (lf 6420178585566483398790) (lf 3309881) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34637904994319) (lf 136350985551916) (lf 34637904994319) (lf 34637904994319)) (node (lf 14564270277) (lf 1044959918455324698) (lf 14564270277) (lf 14564270277)) (node (lf 66527500738633) (lf 103365099356196) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 2214797335) (lf 3457387) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 138552827412566) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412361) (lf 6493893502061884063756) (lf 53331750412361) (lf 53331750412361)) (lf 7449927759)) (node (node (lf 105014032031895) (lf 15033171975) (lf 105014032031895) (lf 105014032031895)) (node (lf 32439015923739) (lf 8412643134799017001006) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 7674701296663068655630) (lf 1777753) (lf 1777753)) (lf 8121147495))) (node (node (node (lf 1187973) (lf 3195157) (lf 1187973) (lf 1187973)) (node (lf 3154485291) (lf 117656670568534) (lf 3154485291) (lf 3154485291)) (node (lf 14161633475) (lf 1135030259722092640) (lf 14161633475) (lf 14161633475)) (node (lf 843875) (lf 7231844337501482516506) (lf 843875) (lf 843875))) (node (node (lf 9731956877) (lf 3260743) (lf 9731956877) (lf 9731956877)) (node (lf 105015105904783) (lf 102266661453876) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698504387) (lf 15235055652) (lf 14698504387) (lf 14698504387)) (node (lf 909421) (lf 101166881374256) (lf 909421) (lf 909421))) (node (node (lf 12416458905) (lf 3424633) (lf 12416458905) (lf 12416458905)) (node (lf 12819308723) (lf 15301738596) (lf 12819308723) (lf 12819308723)) (node (lf 8265082710607389065360) (lf 8560081960708442816524) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 13577312605488242360368)) (node (node (lf 1297089471455674384) (lf 16912523388) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1548349) (lf 9150611980239078457396) (lf 1548349) (lf 1548349)) (node (lf 123709622509721) (lf 5903651739295679725588) (lf 123709622509721) (lf 123709622509721)) (lf 66528305946681)))) (node (node (node (node (lf 1138821) (lf 1007675) (lf 1138821) (lf 1138821)) (node (lf 88255274414894044227608580) (lf 94566926385196) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1432179320012783646) (lf 981896876469731404) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 8389353549) (lf 103364025614356) (lf 8389353549) (lf 8389353549))) (node (node (lf 13624254603) (lf 3326241) (lf 13624254603) (lf 13624254603)) (node (lf 33538124849165) (lf 1117019160485757030) (lf 33538124849165) (lf 33538124849165)) (node (lf 98531217785703672605851654) (lf 1044959917515800588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8707908163813707907236) (lf 8560027928508030550048) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14161207443) (lf 3227993) (lf 14161207443) (lf 14161207443)) (node (lf 11879702673) (lf 136351925076026) (lf 11879702673) (lf 11879702673)) (node (lf 1062963875027648652) (lf 1022431477239513148) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1958059) (lf 104466221613116) (lf 1958059) (lf 1958059))) (node (node (lf 981886983751221386) (lf 10603446277) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1107989973884518550) (lf 9297942726354516951070) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 729109) (lf 7305586271203111387150) (lf 729109) (lf 729109)) (lf 2023603))) (node (node (node (lf 106501) (lf 1720444884832141374) (lf 106501) (lf 106501)) (node (lf 10847144907794660253702) (lf 837768495663366196) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12819226783) (lf 9298122896727891165262) (lf 12819226783) (lf 12819226783)) (node (lf 14698602703) (lf 6493974572352735019030) (lf 14698602703) (lf 14698602703))) (node (node (lf 7527046280383705464964) (lf 3211569) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739076749) (lf 139648580960286) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047028807) (lf 16845537300) (lf 7047028807) (lf 7047028807)) (node (lf 8781695141208057757862) (lf 8560226086891635212320) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 84023517438318590189256710) (lf 3457381) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 125358150811726) (lf 12550824083) (lf 12550824083)) (node (lf 131405666967695) (lf 1022435876628267088) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484325) (lf 8560262142076933308496) (lf 16980484325) (lf 16980484325))) (node (node (lf 10551816850933027094542) (lf 13690830853) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 16711622809) (lf 8264952087519248678956) (lf 16711622809) (lf 16711622809)) (node (lf 14564384967) (lf 90169483231246) (lf 14564384967) (lf 14564384967)) (lf 958565))) (node (node (node (lf 139271) (lf 3326217) (lf 139271) (lf 139271)) (node (lf 7046897705) (lf 1035940073541779532) (lf 7046897705) (lf 7046897705)) (node (lf 104466222547104) (lf 1135024762163953750) (lf 104466222547104) (lf 104466222547104)) (node (lf 1843297) (lf 103364159832086) (lf 1843297) (lf 1843297))) (node (node (lf 7600842271574514024582) (lf 3473723) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 91277957943850287122169870) (lf 102266258800686) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15638143177) (lf 1044959918857977888) (lf 15638143177) (lf 15638143177)) (node (lf 136904835916005) (lf 7969876235535350530084) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3825410069) (lf 3441009) (lf 3825410069) (lf 3825410069)) (node (lf 103915996995749) (lf 126458467762266) (lf 103915996995749) (lf 103915996995749)) (node (lf 62128917192781) (lf 7674512144379207122956) (lf 62128917192781) (lf 62128917192781)) (lf 17114718439)) (node (node (lf 12819095707) (lf 15301640199) (lf 12819095707) (lf 12819095707)) (node (lf 94905178115550791936065562) (lf 8412697177994545545262) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5973401625) (lf 107761669537806) (lf 5973401625) (lf 5973401625)) (lf 7986798679))) (node (node (node (lf 1253521) (lf 3162391) (lf 1253521) (lf 1253521)) (node (lf 3154468875) (lf 1135024762163740679) (lf 3154468875) (lf 3154468875)) (node (lf 6778593349) (lf 9298276031209849946212) (lf 6778593349) (lf 6778593349)) (node (lf 1892579) (lf 87971265249306) (lf 1892579) (lf 1892579))) (node (node (lf 10805715085) (lf 3457359) (lf 10805715085) (lf 10805715085)) (node (lf 7010555477762724118670) (lf 119858847760436) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448843) (lf 936839988602601510) (lf 5436448843) (lf 5436448843)) (node (lf 909411) (lf 107763951239216) (lf 909411) (lf 909411))) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 12819308695) (lf 15435956326) (lf 12819308695) (lf 12819308695)) (node (lf 1008921229187940496) (lf 104463000387596) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 958547)) (node (node (lf 10805829777) (lf 17046741118) (lf 10805829777) (lf 10805829777)) (node (lf 68723570810925) (lf 9298077849736501100602) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904298930329) (lf 6936696429023057936404) (lf 136904298930329) (lf 136904298930329)) (lf 13872496543863466033208)))) (node (node (node (node (lf 1138823) (lf 2056379) (lf 1138823) (lf 1138823)) (node (lf 99517413531813) (lf 837765197128482862) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 9298167931624653324364) (lf 17114325179) (lf 17114325179)) (node (lf 1024077) (lf 108861583835156) (lf 1024077) (lf 1024077))) (node (node (lf 11476885643) (lf 3162407) (lf 11476885643) (lf 11476885643)) (node (lf 97318390292645) (lf 98966650126366) (lf 97318390292645) (lf 97318390292645)) (node (lf 127007486173379) (lf 1022431474152505358) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 96767761055776) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1220629) (lf 3440987) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 117661435084876) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 16845865020) (lf 43435743043599) (lf 43435743043599)) (node (lf 9224444023323630321834) (lf 118759872987196) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 18144022454287) (lf 11543814188) (lf 18144022454287) (lf 18144022454287)) (node (lf 1405154423310975000) (lf 8043744273325080887326) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12544308436063285182484) (lf 6493947546356924235790) (lf 12544308436063285182484) (lf 12544308436063285182484)) (lf 1859795))) (node (node (node (lf 1155205) (lf 1148555360443678910) (lf 1155205) (lf 1155205)) (node (lf 15503581351) (lf 98964972896308) (lf 15503581351) (lf 15503581351)) (node (lf 12819341489) (lf 8486511193479468286030) (lf 12819341489) (lf 12819341489)) (node (lf 14698537119) (lf 7674566193072293806102) (lf 14698537119) (lf 14698537119))) (node (node (lf 43433863553039) (lf 3375413) (lf 43433863553039) (lf 43433863553039)) (node (lf 8707709976289488486540) (lf 112161729380396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5973352521) (lf 1022425977131155478) (lf 5973352521) (lf 5973352521)) (node (lf 62129454243941) (lf 127554087092256) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14429659287) (lf 3408231) (lf 14429659287) (lf 14429659287)) (node (lf 31339638579221) (lf 138552290541646) (lf 31339638579221) (lf 31339638579221)) (node (lf 13893165199) (lf 16846028880) (lf 13893165199) (lf 13893165199)) (lf 16980484269)) (node (node (lf 105014166282395) (lf 13825515598) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622825) (lf 8412643133699505373228) (lf 16711622825) (lf 16711622825)) (node (lf 135804250415255) (lf 8560081961807954444302) (lf 135804250415255) (lf 135804250415255)) (lf 16712114405))) (node (node (node (lf 204817) (lf 3260685) (lf 204817) (lf 204817)) (node (lf 15637749927) (lf 1026933973664432206) (lf 15637749927) (lf 15637749927)) (node (lf 4765294659) (lf 9298194960918998990938) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 107762206408726) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3288473615) (lf 3309887) (lf 3288473615) (lf 3288473615)) (node (lf 97318524510351) (lf 119858445107246) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107553867) (lf 1022420480512458788) (lf 6107553867) (lf 6107553867)) (node (lf 136904835899593) (lf 96768163708966) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5973155865) (lf 3359091) (lf 5973155865) (lf 5973155865)) (node (lf 134702591025301) (lf 139652607492186) (lf 134702591025301) (lf 134702591025301)) (node (lf 101553901350691461164236816) (lf 6493974566855176880140) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 17114718383)) (node (node (lf 12819095695) (lf 15436144742) (lf 12819095695) (lf 12819095695)) (node (lf 103916399648923) (lf 1026916380069101614) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510288969) (lf 114358739402766) (lf 6510288969) (lf 6510288969)) (lf 2040055))) (node (node (node (lf 1646745) (lf 3293463) (lf 1646745) (lf 1646745)) (node (lf 11611234443) (lf 1135026961187028997) (lf 11611234443) (lf 11611234443)) (node (lf 125907840344261) (lf 1144052852273938544) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139018789) (lf 101165404979226) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14027071633) (lf 3244369) (lf 14027071633) (lf 14027071633)) (node (lf 8781505959233624260750) (lf 12080513076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 16845684774) (lf 44535388872717) (lf 44535388872717)) (node (lf 811051) (lf 118759067680816) (lf 811051) (lf 811051))) (node (node (lf 10404368998033136959498) (lf 3441021) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819259559) (lf 16643981424) (lf 12819259559) (lf 12819259559)) (node (lf 6107619411) (lf 118756651761676) (lf 6107619411) (lf 6107619411)) (lf 974899)) (node (node (lf 1008894837821472912) (lf 783713205506916382) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 16980091067) (lf 9298122885732774887482) (lf 16980091067) (lf 16980091067)) (node (lf 1117012018962432152) (lf 7231862348601457147924) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 136905641238745))))) (node (node (node (node (node (lf 548869) (lf 1121531563521802424) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 783720902088310828) (lf 12013838499) (lf 12013838499)) (node (lf 139100905971885) (lf 9372080998813587701818) (lf 139100905971885) (lf 139100905971885)) (node (lf 14698569883) (lf 96766955749396) (lf 14698569883) (lf 14698569883))) (node (node (lf 1812045835) (lf 3277083) (lf 1812045835) (lf 1812045835)) (node (lf 12550758539) (lf 125353251962980) (lf 12550758539) (lf 12550758539)) (node (lf 1026932878649892996) (lf 1022407284762116108) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 130307766132901) (lf 108861986488346) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1812127763) (lf 3490133) (lf 1812127763) (lf 1812127763)) (node (lf 62125695688721) (lf 113262180548666) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912724033677) (lf 11812167728) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941731) (lf 104465953177656) (lf 1941731) (lf 1941731))) (node (node (lf 120409073901723) (lf 3408255) (lf 120409073901723) (lf 120409073901723)) (node (lf 16577454231) (lf 139654889193596) (lf 16577454231) (lf 16577454231)) (node (lf 14698569923) (lf 8559955861018387841038) (lf 14698569923) (lf 14698569923)) (lf 2023669))) (node (node (node (lf 1335435) (lf 1139548161054703804) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 1008901983103090734) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325167) (lf 9371972922318135263308) (lf 17114325167) (lf 17114325167)) (node (lf 15101288607) (lf 6493947550754970746902) (lf 15101288607) (lf 15101288607))) (node (node (lf 9887797105876965343236) (lf 3440941) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915728511141) (lf 119857371365406) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466154191170060422) (lf 855765299705135124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407277777063) (lf 7674701306558673305632) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 810731505810817156) (lf 3318163) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550840499) (lf 13691125836) (lf 12550840499) (lf 12550840499)) (node (lf 12322920480632667160590) (lf 15235268670) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584194605) (lf 127556100358206) (lf 7584194605) (lf 7584194605))) (node (node (lf 17044242358287) (lf 12080685108) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515701) (lf 8486529181489698734110) (lf 1515701) (lf 1515701)) (node (lf 12618104419557713788998) (lf 6493974567954688507918) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 8389599349))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 3825541159) (lf 102263507779642) (lf 3825541159) (lf 3825541159)) (node (lf 12685090993) (lf 9371981930616901648462) (lf 12685090993) (lf 12685090993)) (node (lf 17114456223) (lf 6936714444521079078934) (lf 17114456223) (lf 17114456223))) (node (node (lf 96217938911371) (lf 3211577) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189349391) (lf 125355869110316) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564270279) (lf 1022407285701640218) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 7010591500505180471332) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7895918115861830975622) (lf 3359083) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638464533) (lf 126458199326806) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535523156041) (lf 15570108515) (lf 44535523156041) (lf 44535523156041)) (lf 7584211023)) (node (node (lf 10805829775) (lf 14630821978) (lf 10805829775) (lf 10805829775)) (node (lf 33539064487979) (lf 7600896323561772761134) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577650839) (lf 103363622961166) (lf 16577650839) (lf 16577650839)) (lf 1135043461982748852))) (node (node (node (lf 1253511) (lf 3260687) (lf 1253511) (lf 1253511)) (node (lf 15637815465) (lf 981902375437156438) (lf 15637815465) (lf 15637815465)) (node (lf 14161584323) (lf 1035951067114553440) (lf 14161584323) (lf 14161584323)) (node (lf 123709622460577) (lf 127553416003606) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 3288604689) (lf 3293509) (lf 3288604689) (lf 3288604689)) (node (lf 131403519221903) (lf 136351119769646) (lf 131403519221903) (lf 131403519221903)) (node (lf 13893198019) (lf 1022431475628900388) (lf 13893198019) (lf 13893198019)) (node (lf 9150634525732254580904) (lf 114360350015526) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10805780629) (lf 3252619) (lf 10805780629) (lf 10805780629)) (node (lf 9002839869819446395028) (lf 138553498501216) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 90169349013516) (lf 123709085556937) (lf 123709085556937)) (lf 13577312605488510992432)) (node (node (lf 1297054836638023696) (lf 16643981319) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 9224227824150619963546) (lf 9371783757939645825076) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 103972048137830297584074776) (lf 6789077440436839301140) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2023655)))) (node (node (node (node (lf 286739) (lf 1024123) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 963864887183458348) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705583) (lf 9371873843126332932172) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389402715) (lf 7010609506107596963860) (lf 8389402715) (lf 8389402715))) (node (node (lf 9597722763) (lf 3211553) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350181) (lf 126452763590758) (lf 33538393350181) (lf 33538393350181)) (node (lf 47834057990211) (lf 1022425976460066828) (lf 47834057990211) (lf 47834057990211)) (node (lf 134705543946405) (lf 127553684439066) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 14161191059) (lf 3473751) (lf 14161191059) (lf 14161191059)) (node (lf 11216124826914795094032) (lf 125356808634426) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8707800064226900869260) (lf 1044959920468590648) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958115) (lf 127555697705016) (lf 1958115) (lf 1958115))) (node (node (lf 981871590588432522) (lf 3539327) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1107989974287270038) (lf 7600842271570151194654) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 5973368901) (lf 6493929531958414721038) (lf 5973368901) (lf 5973368901)) (lf 2007219))) (node (node (node (lf 1597603) (lf 2089087) (lf 1597603) (lf 1597603)) (node (lf 10846892702916925472774) (lf 1116988374025961518) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 17114325179) (lf 1117004865827897420) (lf 17114325179) (lf 17114325179)) (node (lf 17114603727) (lf 7969687076654419230742) (lf 17114603727) (lf 17114603727))) (node (node (lf 112711552868493) (lf 3408175) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 10604118046) (lf 130304007577741) (lf 130304007577741)) (node (lf 4899528773) (lf 1044959918052671508) (lf 4899528773) (lf 4899528773)) (node (lf 135805189808295) (lf 7969876233336327274528) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 47830836387863) (lf 3375461) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466531) (lf 117661569302606) (lf 1466531) (lf 1466531)) (node (lf 114912858267791) (lf 1022435875957178438) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501005) (lf 114362497499206) (lf 8389501005) (lf 8389501005))) (node (node (lf 10551681742394114621454) (lf 12483338298) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 1515673) (lf 9298194927933650157598) (lf 1515673) (lf 1515673)) (node (lf 14564384979) (lf 7969714093854136991758) (lf 14564384979) (lf 14564384979)) (lf 8389566565))) (node (node (node (lf 1237127) (lf 3227913) (lf 1237127) (lf 1237127)) (node (lf 7046766629) (lf 1026932874152804428) (lf 7046766629) (lf 7046766629)) (node (lf 855787295642878112) (lf 9298140915524447191126) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1144037465285836958) (lf 96767089967126) (lf 1144037465285836958) (lf 1144037465285836958))) (node (node (lf 7600770206283894702214) (lf 3359035) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34637770711055) (lf 138550008840236) (lf 34637770711055) (lf 34637770711055)) (node (lf 15638012101) (lf 15234973722) (lf 15638012101) (lf 15638012101)) (node (lf 66528037642313) (lf 8560145024297365651492) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3825410071) (lf 3285391) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025196665124454420) (lf 139652339056726) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 62127843434569) (lf 7674485122781442850828) (lf 62127843434569) (lf 62127843434569)) (lf 8523735119)) (node (node (lf 10671579287) (lf 15033491552) (lf 10671579287) (lf 10671579287)) (node (lf 94905178124558541550665770) (lf 8043744282121173909550) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288983) (lf 7969849201842958352398) (lf 6510288983) (lf 6510288983)) (lf 8121147479))) (node (node (node (lf 1253509) (lf 3227925) (lf 1253509) (lf 1253509)) (node (lf 3959791659) (lf 117656804786262) (lf 3959791659) (lf 3959791659)) (node (lf 8338874188302428700867) (lf 9150621013826612281444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811075) (lf 7674566195271317061658) (lf 811075) (lf 811075))) (node (node (lf 10805715087) (lf 3342663) (lf 10805715087) (lf 10805715087)) (node (lf 105015105872015) (lf 112162266251316) (lf 105015105872015) (lf 105015105872015)) (node (lf 14698504331) (lf 1022420480646676518) (lf 14698504331) (lf 14698504331)) (node (lf 893027) (lf 8560136023695180660784) (lf 893027) (lf 893027))) (node (node (lf 14563942553) (lf 3449251) (lf 14563942553) (lf 14563942553)) (node (lf 12416606375) (lf 136354743648356) (lf 12416606375) (lf 12416606375)) (node (lf 941365585509941392) (lf 96766418878476) (lf 941365585509941392) (lf 941365585509941392)) (lf 13577312604388730732592)) (node (node (lf 10625756950164884619280) (lf 16912449543) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 33539064504365) (lf 9298194940028278063156) (lf 33539064504365) (lf 33539064504365)) (node (lf 136903762043081) (lf 84672327663636) (lf 136903762043081) (lf 136903762043081)) (lf 66527500640313)))) (node (node (node (node (lf 1204357) (lf 2072827) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 1116987274514333740) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564859) (lf 9298140910026889052236) (lf 1564859) (lf 1564859)) (node (lf 794701) (lf 104463537258516) (lf 794701) (lf 794701))) (node (node (lf 10403045515) (lf 3178789) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 1144050653250650119) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821732469624815622) (lf 9396051980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003056068993060733092) (lf 90170691190816) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 12013756563) (lf 3342681) (lf 12013756563) (lf 12013756563)) (node (lf 11879686313) (lf 138550948364346) (lf 11879686313) (lf 11879686313)) (node (lf 1695823) (lf 1044959920737026108) (lf 1695823) (lf 1695823)) (node (lf 1859787) (lf 107764756545596) (lf 1859787) (lf 1859787))) (node (node (lf 8043618172539877081226) (lf 10603446279) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515577) (lf 6862999530218191224862) (lf 1515577) (lf 1515577)) (node (lf 5973254165) (lf 7674521152677973508110) (lf 5973254165) (lf 5973254165)) (lf 2056419))) (node (node (node (lf 172037) (lf 1720444884832075838) (lf 172037) (lf 172037)) (node (lf 11745435815) (lf 981883683739484212) (lf 11745435815) (lf 11745435815)) (node (lf 17114325151) (lf 981897975981359182) (lf 17114325151) (lf 17114325151)) (node (lf 17114554583) (lf 6789122477532624715798) (lf 17114554583) (lf 17114554583))) (node (node (lf 918828891447050372) (lf 3244337) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936768500368374268044) (lf 95669054717996) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416069) (lf 1022401787874983958) (lf 5436416069) (lf 5436416069)) (node (lf 9076843046387410583718) (lf 114359947362336) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 10256777027746147745798) (lf 3506533) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1482805) (lf 126457662455886) (lf 1482805) (lf 1482805)) (node (lf 13893198023) (lf 1044959922079203408) (lf 13893198023) (lf 13893198023)) (node (lf 15906676941) (lf 118761215164496) (lf 15906676941) (lf 15906676941))) (node (node (lf 10551816850382935736334) (lf 13691297868) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12416622761) (lf 9371756731943835041836) (lf 12416622761) (lf 12416622761)) (node (lf 16577667287) (lf 7674593210272011567118) (lf 16577667287) (lf 16577667287)) (lf 7852564533))) (node (node (node (lf 204807) (lf 3178765) (lf 204807) (lf 204807)) (node (lf 11342766245) (lf 112159112429644) (lf 11342766245) (lf 11342766245)) (node (lf 104465954111648) (lf 9298167939321234718810) (lf 104465954111648) (lf 104465954111648)) (node (lf 6510288977) (lf 7969849206241004863510) (lf 6510288977) (lf 6510288977))) (node (node (lf 1187857) (lf 3506491) (lf 1187857) (lf 1187857)) (node (lf 91277957943850287122137102) (lf 112161863598126) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 15235022880) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 114360215797796) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5972893717) (lf 3457393) (lf 5972893717) (lf 5972893717)) (node (lf 99517816152213) (lf 14630649946) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192777) (lf 81373255860236) (lf 62128917192777) (lf 62128917192777)) (lf 16040911055)) (node (node (lf 105014031999119) (lf 15301927012) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124557991190806554) (lf 981880383795314734) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66526963769431) (lf 8560181040999756775438) (lf 66526963769431) (lf 66526963769431)) (lf 17114800375))) (node (node (node (lf 1384593) (lf 3211543) (lf 1384593) (lf 1384593)) (node (lf 11745468587) (lf 1008926172224684122) (lf 11745468587) (lf 11745468587)) (node (lf 6778626117) (lf 1135033558256975974) (lf 6778626117) (lf 6778626117)) (node (lf 1859779) (lf 90170288537626) (lf 1859779) (lf 1859779))) (node (node (lf 11879456909) (lf 3490127) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 123157382692916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921869) (lf 1022431475763118118) (lf 44535388921869) (lf 44535388921869)) (node (lf 909387) (lf 108863462883376) (lf 909387) (lf 909387))) (node (node (lf 32437673615371) (lf 3375485) (lf 32437673615371) (lf 32437673615371)) (node (lf 16577454265) (lf 136354877866086) (lf 16577454265) (lf 16577454265)) (node (lf 1728595) (lf 107761535320076) (lf 1728595) (lf 1728595)) (lf 958515)) (node (node (lf 15100813471) (lf 17046683655) (lf 15100813471) (lf 15100813471)) (node (lf 1423171021246464044) (lf 8265069188806141919290) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1117015867454570696) (lf 8560009907512451268628) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 13872496542763149099064)))) (node (node (node (node (lf 1204359) (lf 2072701) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 918829990421299246) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564847) (lf 9371954907919625748556) (lf 1564847) (lf 1564847)) (node (lf 1567320846489043020) (lf 114359142055956) (lf 1567320846489043020) (lf 1567320846489043020))) (node (node (lf 13624369291) (lf 3211559) (lf 13624369291) (lf 13624369291)) (node (lf 97318390292621) (lf 102265185058846) (lf 97318390292621) (lf 97318390292621)) (node (lf 127008023044291) (lf 1044959917650018318) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563847118798918) (lf 6936804522011184791584) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3556974613) (lf 3473755) (lf 3556974613) (lf 3556974613)) (node (lf 3959857203) (lf 119860458373196) (lf 3959857203) (lf 3959857203)) (node (lf 12322920481182758551622) (lf 936853182742134846) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1941613) (lf 127555966140476) (lf 1941613) (lf 1941613))) (node (node (lf 34636831121435) (lf 11543830572) (lf 34636831121435) (lf 34636831121435)) (node (lf 1405189058262892568) (lf 9298122870339612098590) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 1761367) (lf 7010456380421731205134) (lf 1761367) (lf 1761367)) (lf 1859763))) (node (node (node (lf 1220741) (lf 3162371) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 1116991672560844852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12819341473) (lf 1008919573745631310) (lf 12819341473) (lf 12819341473)) (node (lf 17114554527) (lf 7969714098252183502870) (lf 17114554527) (lf 17114554527))) (node (node (lf 43433863667727) (lf 3424565) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707709974640019669132) (lf 113261241024556) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7047094345) (lf 1022431474689376278) (lf 7047094345) (lf 7047094345)) (node (lf 66527500755045) (lf 7674593222366639472676) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10671546515) (lf 3424615) (lf 10671546515) (lf 10671546515)) (node (lf 33538661834773) (lf 139651802185806) (lf 33538661834773) (lf 33538661834773)) (node (lf 131405532684431) (lf 1044959922616074328) (lf 131405532684431) (lf 131405532684431)) (lf 15906480301)) (node (node (lf 10805829787) (lf 13825531982) (lf 10805829787) (lf 10805829787)) (node (lf 16711622809) (lf 8412679162496524402732) (lf 16711622809) (lf 16711622809)) (node (lf 14430134423) (lf 96766553096206) (lf 14430134423) (lf 14430134423)) (lf 16712114357))) (node (node (node (lf 335889) (lf 3326221) (lf 335889) (lf 335889)) (node (lf 11879653541) (lf 1035941172919189582) (lf 11879653541) (lf 11879653541)) (node (lf 5033730115) (lf 1135026961187209306) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401054597152) (lf 108861718052886) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 5435957263) (lf 3350935) (lf 5435957263) (lf 5435957263)) (node (lf 105015240155303) (lf 123156980039726) (lf 105015240155303) (lf 105015240155303)) (node (lf 13893214411) (lf 1022421580024102948) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 101166210285606) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10268893333) (lf 3391859) (lf 10268893333) (lf 10268893333)) (node (lf 134702322458773) (lf 125359358771296) (lf 134702322458773) (lf 134702322458773)) (node (lf 114912858317001) (lf 7674566187574735667212) (lf 114912858317001) (lf 114912858317001)) (lf 16040714415)) (node (node (lf 7010483411371519295630) (lf 1089648) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916399583387) (lf 9371972905825460846638) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120967257) (lf 118756785979406) (lf 8120967257) (lf 8120967257)) (lf 17114783975))) (node (node (node (lf 1646761) (lf 3326231) (lf 1646761) (lf 1646761)) (node (lf 11745452195) (lf 1135026961187028999) (lf 11745452195) (lf 11745452195)) (node (lf 918844288368394372) (lf 1022395190134030348) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678076773038304280644) (lf 103364428267546) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 14027202705) (lf 3260753) (lf 14027202705) (lf 14027202705)) (node (lf 1450033) (lf 136351522422836) (lf 1450033) (lf 1450033)) (node (lf 5436448781) (lf 1022431476434206768) (lf 5436448781) (lf 5436448781)) (node (lf 1007659) (lf 127555160834096) (lf 1007659) (lf 1007659))) (node (node (lf 102815008776339) (lf 3473789) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819259543) (lf 16912449648) (lf 12819259543) (lf 12819259543)) (node (lf 5839151171) (lf 127552744914956) (lf 5839151171) (lf 5839151171)) (lf 811091)) (node (node (lf 1335331) (lf 927828389891653637) (lf 1335331) (lf 1335331)) (node (lf 139100906021037) (lf 981886980865081402) (lf 139100906021037) (lf 139100906021037)) (node (lf 9150593986187843141784) (lf 8560027921910960783380) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 136905641107641))))) (node (node (node (node (node (lf 155659) (lf 9187586568371679461560) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 810742499852582956) (lf 11476983971) (lf 11476983971)) (node (lf 1135011022429913260) (lf 8412643151291691417676) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14698504347) (lf 7010591491709087449108) (lf 14698504347) (lf 14698504347))) (node (node (lf 2885787659) (lf 3408159) (lf 2885787659) (lf 2885787659)) (node (lf 6862972516324592599178) (lf 125353386180708) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1630279) (lf 1022408384273760268) (lf 1630279) (lf 1630279)) (node (lf 134705812644037) (lf 7969930273233320935450) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 10134659219) (lf 3359063) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 117660227125306) (lf 62125695672361) (lf 62125695672361)) (node (lf 130306155323533) (lf 16845766704) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056429) (lf 108863999754296) (lf 2056429) (lf 2056429))) (node (node (lf 120409073868947) (lf 3441023) (lf 120409073868947) (lf 120409073868947)) (node (lf 16577257623) (lf 6862963501421172195358) (lf 16577257623) (lf 16577257623)) (node (lf 14698569875) (lf 81373390077966) (lf 14698569875) (lf 14698569875)) (lf 2056437))) (node (node (node (lf 1597579) (lf 139105000128700) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1026916381478387758) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 1035940071998275660) (lf 17114325151) (lf 17114325151)) (node (lf 15101255887) (lf 7010456384819777716246) (lf 15101255887) (lf 15101255887))) (node (node (lf 81000834017446539126980612) (lf 3457325) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 123155906297886) (lf 97318390243469) (lf 97318390243469)) (node (lf 8486466157489772093574) (lf 936830092997951508) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108608413863) (lf 7969849211738563002400) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 98966046916740) (lf 3375457) (lf 98966046916740) (lf 98966046916740)) (node (lf 12148170915) (lf 136353133035596) (lf 12148170915) (lf 12148170915)) (node (lf 14027448523) (lf 16845881406) (lf 14027448523) (lf 14027448523)) (node (lf 8389501029) (lf 114362363281476) (lf 8389501029) (lf 8389501029))) (node (node (lf 34636696870935) (lf 12080021511) (lf 34636696870935) (lf 34636696870935)) (node (lf 12416622761) (lf 9150611968144450551838) (lf 12416622761) (lf 12416622761)) (node (lf 12618104419557713788950) (lf 7010483402019495477262) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 8121131109))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 7046766631) (lf 1135009369605242938) (lf 7046766631) (lf 7046766631)) (node (lf 12685090977) (lf 1135020364117442638) (lf 12685090977) (lf 12685090977)) (node (lf 1144037465285902542) (lf 90170020102166) (lf 1144037465285902542) (lf 1144037465285902542))) (node (node (lf 113810124955787) (lf 3227961) (lf 113810124955787) (lf 113810124955787)) (node (lf 34637904994343) (lf 126455380754476) (lf 34637904994343) (lf 34637904994343)) (node (lf 15638012103) (lf 1022408385213284378) (lf 15638012103) (lf 15638012103)) (node (lf 62129454227529) (lf 7231952429390097743908) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1253401) (lf 3391851) (lf 1253401) (lf 1253401)) (node (lf 33538661720085) (lf 14362214486) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750412365) (lf 15571116136) (lf 53331750412365) (lf 53331750412365)) (lf 7584210991)) (node (node (lf 12819112095) (lf 14630838362) (lf 12819112095) (lf 12819112095)) (node (lf 33539064487963) (lf 9297996778346138517550) (lf 33539064487963) (lf 33539064487963)) (node (lf 135804116066455) (lf 7231979438893234110478) (lf 135804116066455) (lf 135804116066455)) (lf 2023543))) (node (node (node (lf 1384583) (lf 3326223) (lf 1384583) (lf 1384583)) (node (lf 15637881001) (lf 1008923970718318599) (lf 15637881001) (lf 15637881001)) (node (lf 13624729795) (lf 9298194964217533874272) (lf 13624729795) (lf 13624729795)) (node (lf 123709555343520) (lf 6493974574551758274586) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 5436088337) (lf 3162439) (lf 5436088337) (lf 5436088337)) (node (lf 105015105904807) (lf 138550143057966) (lf 105015105904807) (lf 105015105904807)) (node (lf 14698537163) (lf 1044959919126413348) (lf 14698537163) (lf 14698537163)) (node (lf 1117020816129196200) (lf 118758396592166) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 12416393365) (lf 3375481) (lf 12416393365) (lf 12416393365)) (node (lf 9002857884217955877012) (lf 139653010145376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556881) (lf 91268860657676) (lf 123709085556881) (lf 123709085556881)) (lf 111225344864161882050265136)) (node (node (lf 10625756950164884619280) (lf 16644104312) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9224218816401005428890) (lf 8265105214304626065460) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123709622509769) (lf 7010438369321756573716) (lf 123709622509769) (lf 123709622509769)) (lf 2023639)))) (node (node (node (node (lf 548883) (lf 1040507) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 981879285692973100) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216705567) (lf 8265123241897275113548) (lf 69823216705567) (lf 69823216705567)) (node (lf 745549) (lf 7969840197942238478356) (lf 745549) (lf 745549))) (node (node (lf 10403029131) (lf 3244321) (lf 10403029131) (lf 10403029131)) (node (lf 26941055082509) (lf 126452897808486) (lf 26941055082509) (lf 26941055082509)) (node (lf 56630687948871) (lf 1022431474018287628) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229124) (lf 6789140497428692369440) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10403111059) (lf 3490135) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 126456320278586) (lf 11879702701) (lf 11879702701)) (node (lf 1062963875027697804) (lf 15235219512) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2056431) (lf 7231979464182001549372) (lf 2056431) (lf 2056431))) (node (node (lf 981886983952621714) (lf 95666437472263) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1107986675349635222) (lf 7895990176750040891422) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 679957) (lf 7010438366023221690382) (lf 679957) (lf 679957)) (lf 2023651))) (node (node (node (lf 7158066364012550996100) (lf 1720444884832141422) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 1116988373152940039) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911243935) (lf 1135019264605814860) (lf 105015911243935) (lf 105015911243935)) (node (lf 15101190303) (lf 8559982887014198624278) (lf 15101190303) (lf 15101190303))) (node (node (lf 774698310208405636) (lf 3440943) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460010125) (lf 136350046027806) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416071) (lf 9932922900) (lf 5436416071) (lf 5436416071)) (node (lf 9076870068535266394310) (lf 107762877497376) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 47830836371475) (lf 3391845) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466515) (lf 119860592590926) (lf 1466515) (lf 1466515)) (node (lf 16040730831) (lf 1044959921408114758) (lf 16040730831) (lf 16040730831)) (node (lf 8389500973) (lf 118760544075846) (lf 8389500973) (lf 8389500973))) (node (node (lf 10551816850933027127318) (lf 12482723847) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 2039993) (lf 1134993975838375966) (lf 2039993) (lf 2039993)) (node (lf 119311441748167) (lf 87970459942926) (lf 119311441748167) (lf 119311441748167)) (lf 1024117))) (node (node (node (lf 1368199) (lf 3260681) (lf 1368199) (lf 1368199)) (node (lf 3825606697) (lf 1026932874287022156) (lf 3825606697) (lf 3825606697)) (node (lf 104466222612656) (lf 9298167937122211463254) (lf 104466222612656) (lf 104466222612656)) (node (lf 1144037465017401502) (lf 6936804516513626652694) (lf 1144037465017401502) (lf 1144037465017401502))) (node (node (lf 7600842263877932630150) (lf 3391803) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 91277957943850287122169894) (lf 139649520484396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14564335817) (lf 16845586458) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642281) (lf 104464611000356) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5972893719) (lf 3375473) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025198314593222676) (lf 123159932829786) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 62128917192783) (lf 78074720927756) (lf 62128917192783) (lf 62128917192783)) (lf 8523735087)) (node (node (lf 105014032031887) (lf 15301640197) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550665754) (lf 8412679163596036030510) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401673) (lf 8560145012202737745934) (lf 5973401673) (lf 5973401673)) (lf 8523800679))) (node (node (node (lf 1384581) (lf 3277077) (lf 1384581) (lf 1384581)) (node (lf 3154468899) (lf 1117010364258517078) (lf 3154468899) (lf 3154468899)) (node (lf 1613893) (lf 9298194966416557129828) (lf 1613893) (lf 1613893)) (node (lf 811043) (lf 7969714100451206758426) (lf 811043) (lf 811043))) (node (node (lf 11879456911) (lf 3408207) (lf 11879456911) (lf 11879456911)) (node (lf 131403384938639) (lf 113261777895476) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043708269824413548682) (lf 1022421580158320678) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007725) (lf 103365904662576) (lf 1007725) (lf 1007725))) (node (node (lf 14564139161) (lf 3473785) (lf 14564139161) (lf 14564139161)) (node (lf 12416606359) (lf 138553766936676) (lf 12416606359) (lf 12416606359)) (node (lf 1008921229322190992) (lf 101164465455116) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 974965)) (node (node (lf 1297089471455625232) (lf 16912539772) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 68723570860085) (lf 9298276004821570879540) (lf 68723570860085) (lf 68723570860085)) (node (lf 136903762043033) (lf 6051252713483388846100) (lf 136903762043033) (lf 136903762043033)) (lf 13872496543863466164312)))) (node (node (node (node (lf 1335429) (lf 2089211) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 1135001673023848492) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325103) (lf 8412724216084984234060) (lf 12819325103) (lf 12819325103)) (node (lf 1024097) (lf 7674728321559367811092) (lf 1024097) (lf 1024097))) (node (node (lf 11476787339) (lf 3195173) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238059478307651596) (lf 94568603549726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127007486189767) (lf 16845471756) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003074083391570215076) (lf 91270202834976) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 14161240211) (lf 3359067) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 139650460008506) (lf 11879686289) (lf 11879686289)) (node (lf 44535523139655) (lf 12617277500) (lf 44535523139655) (lf 44535523139655)) (node (lf 1859755) (lf 108864268189756) (lf 1859755) (lf 1859755))) (node (node (lf 1302559) (lf 10604306462) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 9297969747952281223198) (lf 66524279119913) (lf 66524279119913)) (node (lf 565269) (lf 82472901722126) (lf 565269) (lf 565269)) (lf 2056403))) (node (node (node (lf 303109) (lf 14093884496544902529086) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 1026919680013271092) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551768223) (lf 9298140911126400680014) (lf 140200551768223) (lf 140200551768223)) (node (lf 14698602655) (lf 7010483406417541988374) (lf 14698602655) (lf 14698602655))) (node (node (lf 918828891648401540) (lf 3260721) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486564) (lf 98967589650476) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5973286981) (lf 1022407285433204758) (lf 5973286981) (lf 5973286981)) (node (lf 9076870067985174806694) (lf 8560262115688654241824) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10256777031044749778950) (lf 3539301) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 33538930286643) (lf 13825343566) (lf 33538930286643) (lf 33538930286643)) (node (lf 13893197967) (lf 13959454800) (lf 13893197967) (lf 13893197967)) (node (lf 15906676909) (lf 127557308317776) (lf 15906676909) (lf 15906676909))) (node (node (lf 88521357615255) (lf 13690830855) (lf 88521357615255) (lf 88521357615255)) (node (lf 12416622745) (lf 8264979109117012951084) (lf 12416622745) (lf 12416622745)) (node (lf 14564384919) (lf 8560036925811680657422) (lf 14564384919) (lf 14564384919)) (lf 958517))) (node (node (node (lf 335879) (lf 3195149) (lf 335879) (lf 335879)) (node (lf 11879653543) (lf 1117004866700378188) (lf 11879653543) (lf 11879653543)) (node (lf 103366442483872) (lf 8486529214475047567450) (lf 103366442483872) (lf 103366442483872)) (node (lf 6510288929) (lf 8560145016600784257046) (lf 6510288929) (lf 6510288929))) (node (node (lf 1140973581) (lf 3522875) (lf 1140973581) (lf 1140973581)) (node (lf 91277957943849737030778894) (lf 113261375242286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5302231115) (lf 16845635616) (lf 5302231115) (lf 5302231115)) (node (lf 136904835915977) (lf 118758262374436) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3825475609) (lf 3482023) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447573) (lf 136354072559706) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192721) (lf 82472767504396) (lf 62128917192721) (lf 62128917192721)) (lf 16040911023)) (node (node (lf 10671546511) (lf 15435874309) (lf 10671546511) (lf 10671546511)) (node (lf 105016045559987) (lf 9298167915131978907694) (lf 105016045559987) (lf 105016045559987)) (node (lf 66526426882121) (lf 108861181181966) (lf 66526426882121) (lf 66526426882121)) (lf 16712130791))) (node (node (node (lf 1646737) (lf 3227927) (lf 1646737) (lf 1646737)) (node (lf 11611234467) (lf 1035947769988956250) (lf 11611234467) (lf 11611234467)) (node (lf 97926681079912863791333380) (lf 9298276032309361573990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 7010555466210603302938) (lf 1859747) (lf 1859747))) (node (node (lf 14026940557) (lf 3178833) (lf 14026940557) (lf 14026940557)) (node (lf 8781505959783715651726) (lf 125356405981236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 42336231399437) (lf 1022435873809694758) (lf 42336231399437) (lf 42336231399437)) (node (lf 909355) (lf 114361021104176) (lf 909355) (lf 909355))) (node (node (lf 50031738740763) (lf 3391869) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416508055) (lf 138553901154406) (lf 12416508055) (lf 12416508055)) (node (lf 712787) (lf 108861046964236) (lf 712787) (lf 712787)) (lf 974947)) (node (node (lf 15100813465) (lf 17046757502) (lf 15100813465) (lf 15100813465)) (node (lf 12685107381) (lf 8043744288718243676218) (lf 12685107381) (lf 12685107381)) (node (lf 1008925627905540248) (lf 87970862596116) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 136905775456473)))) (node (node (node (node (lf 1335431) (lf 14020088513050675347516) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 963865986695086126) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564831) (lf 8486529206778466173004) (lf 1564831) (lf 1564831)) (node (lf 15101288663) (lf 118757188632596) (lf 15101288663) (lf 15101288663))) (node (node (lf 7453250302387237781643) (lf 3227943) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915460059301) (lf 112160789856286) (lf 103915460059301) (lf 103915460059301)) (node (lf 127008023109831) (lf 9530269710) (lf 127008023109831) (lf 127008023109831)) (node (lf 108203214782563847118798886) (lf 8560118000500578123808) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10182836929063844724740) (lf 3490139) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3959840803) (lf 123158993305676) (lf 3959840803) (lf 3959840803)) (node (lf 100949364581849158054887438) (lf 1022431477373730878) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584194661) (lf 7969930293024530235454) (lf 7584194661) (lf 7584194661))) (node (node (lf 18144022421519) (lf 11678031918) (lf 18144022421519) (lf 18144022421519)) (node (lf 11511308765289616048152) (lf 981871587702292510) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 48934106587207) (lf 7231817309306648477710) (lf 48934106587207) (lf 48934106587207)) (lf 1728691))) (node (node (node (lf 1351813) (lf 3195139) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 1116991671687872519) (lf 1384489) (lf 1384489)) (node (lf 12819308721) (lf 9298167932724164952142) (lf 12819308721) (lf 12819308721)) (node (lf 17114521807) (lf 8560009908611962896406) (lf 17114521807) (lf 17114521807))) (node (node (lf 81604190059559036492267526) (lf 3473717) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709976289488437388) (lf 117659287601196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7047159881) (lf 1044959918186889238) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642343) (lf 91270471270436) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 118208171532435) (lf 3457383) (lf 118208171532435) (lf 118208171532435)) (node (lf 29140480991253) (lf 119861129461846) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040714383) (lf 14496325720) (lf 16040714383) (lf 16040714383)) (lf 1957999)) (node (node (lf 105014166282391) (lf 14362001413) (lf 105014166282391) (lf 105014166282391)) (node (lf 1531963) (lf 9298167914032467279916) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 8560117990604973473806) (lf 118211661586583) (lf 118211661586583)) (lf 16980549861))) (node (node (node (lf 598033) (lf 3162383) (lf 598033) (lf 598033)) (node (lf 12416524453) (lf 113258624057422) (lf 12416524453) (lf 12416524453)) (node (lf 5570617411) (lf 9372063002007264231514) (lf 5570617411) (lf 5570617411)) (node (lf 15101272273) (lf 7969930271034297679894) (lf 15101272273) (lf 15101272273))) (node (node (lf 2214731789) (lf 3547567) (lf 2214731789) (lf 2214731789)) (node (lf 97318524477583) (lf 125356003328046) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980291) (lf 882795695173042212) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129425608) (lf 103365233573926) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10805780631) (lf 3424627) (lf 10805780631) (lf 10805780631)) (node (lf 6936804533563976614036) (lf 126458870415456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085573325) (lf 7969714092754625363980) (lf 123709085573325) (lf 123709085573325)) (lf 1144045712428351662)) (node (node (lf 1318945) (lf 1106032) (lf 1318945) (lf 1318945)) (node (lf 105015911211163) (lf 1035923579323858990) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 127552879132686) (lf 8120901705) (lf 8120901705)) (lf 17114783959))) (node (node (node (lf 7379454317793767374980) (lf 3162395) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550791339) (lf 1117015860944044039) (lf 12550791339) (lf 12550791339)) (node (lf 8412634141899923931268) (lf 1022398488668962828) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076773038304280612) (lf 7969849208440028119066) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1204243) (lf 3342673) (lf 1204243) (lf 1204243)) (node (lf 26941189365801) (lf 138550545711156) (lf 26941189365801) (lf 26941189365801)) (node (lf 5167947789) (lf 1044959919931719728) (lf 5167947789) (lf 5167947789)) (node (lf 614443) (lf 7010609525898806263864) (lf 614443) (lf 614443))) (node (node (lf 120407194820755) (lf 3539325) (lf 120407194820755) (lf 120407194820755)) (node (lf 12013854871) (lf 17046683760) (lf 12013854871) (lf 12013854871)) (node (lf 14698602707) (lf 5534689832924518449166) (lf 14698602707) (lf 14698602707)) (lf 811059)) (node (node (lf 2617548835) (lf 86870344990750) (lf 2617548835) (lf 2617548835)) (node (lf 12685058221) (lf 8486511182484352008250) (lf 12685058221) (lf 12685058221)) (node (lf 1117015867454455960) (lf 90169885884436) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 136904835801273))))))
set_option maxRecDepth 524288 in
private def p35765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42363a4869c909b25944268060912723fc0f388dd1125419e0309067041d422e498896d12f5422616e823c92232444439c97110e5421e2f9807ea0e305ac838495d92f225743c1507b83ce2ee683d887690d725cc4354bb787de2eda5dacbb507de2ee2842d0751095420e44781ee981f186c6074c1b820204ca60acc150c16183c60d4c1598aa185460a4fcb861a0e8446388b490af3f2c42b5081809a013c1c9507f8f6a257e4b6895f0f05244e4b28912a0fb222c42fc97110bd41ee4b2888ea0f30ebc4024fd98fa616947ec869ca0ef23e483ac97310ad41ce0b6907181f201fa837c04d009e0e3a836c3f107de281a835c3af100530463088c10a0d3215c4b98874a0cf225c42550658c222d42831c0f100fd4186115838e832305bc03f418f8322008c0c7505f829a056c2d3505b87a2416c301505d87260e2c087816102890926124820e84ef411c304871b0b0e161413d8277005d10c640b875b0861416e46b88df124140ee40b87dd0ea620ea800d03b1075242e4b6890a928b1c043b19001128923d649588f4a0b31d0c3e88946a0af03f403f505591be235a829c30f05e924fe4ab893e930326044668831901e20c43bd83cca0a33df44ba504f8eca0bf417a504d87f6209a825c7cf0e9220ba824c0ef0199411e38a879b0c11403613f900ca08b123c34e4f5584fe206c20b83fb1ea9406e26e85089eeb133403f4f3f90363cf41f38f3f06620ccc80d48279036209c414878d1ee921fe4b8887ea0872244427c84f00c13cf640d871905060a1479e5041911e231e4b288c691972494465503f8af6169a81ec6a70dc940ee3c983e092ef1d0c417494b92961c02421c84312ed40e62a48768a06f0cac7f84847908e25d440f43e5903609fc20b83e4a05340a448549179306245a41ac80f106940d640d828503120f9a819c077206301ec0fd4929893e383a415c81b1055211642289289e97206c7a5502f850a0604805c42b20153f8e40d832b1fc517e62e685a68beb17d403d85f8a05b1f9c0a18392a057245c423894f0ed140a64b6898689d313a4272802ea04f203c3e7874910611a8633586a0a04b19cc3aa849f0fc61ada218c4311075408e12d82550d21408633986770479251e4a3882ea03f211c4a28700923f211448f501d92f2246280dc4ed09d600ba80cc2791ebf206c1958f5ea02f138c26f802e8adf15bc48c501580560632809c6bb0d3d40467f68986a01f19d433b802ea01b1054805c81b06560fa2804c7d1105d401e39c8828a00b25dc4bc8950a0073d044a748ab8e4a3fa43b288ab2003260c4a74fff8e863ff640788309ff719c43df87330d213fe646283a29fef09fc17b4ff58ce21cdc7d94ff383ea11527f8c7e702860e327f7cfdd13013fb64b6893c9fd709c41674fe984d60c041674fe7930e20ba7f2c4031f213f6649f8957121920de41b8fd9059d3f8e21583e09fc31bc437f8769058a14827efc5770b4920be407882e9fbb260c4ba48b192ae22c27edc80f04e2103416b88371fb322c44ab89889faf034c068802300e605127eac7db075e201a7e9c3a100c22324427c94d109d3f4619787a102260e327e7c46109453f3602786a505c208f21b4c03f04aa0804112435f86be1e341b440af80760aac0574fcb92e622327e4c0df03c93f1e086810b0f413f1619283e09f871f9c0a24f3b86460e32780c03d0f7a04a2707c7e51e753826704833b067a3c02704ce0f066e38227e0c5ad0b6a1e827dfc1170c0a16227dec6730d561c6a7ddc201044608847dcc7c306c514d6100822287bf014423384dd09410b9e29a84670941081e17383df040e0a1a7dacfb51f6e129c252852b08c214227dbc4c1098614227dac5350dc13ece40d82790e353ec6027825900fd048608481209f5f093c1cd4fad831606341ef8fab8c0e1c6a7d4c10902ce04827d3c2750e7a138438d4fa5898614ac2b84fa380a2131c03f4fa19d761d8475a4f9f887e3a6a7cec2af1f313e6e084835902413e6601d80ae9f2f11042258ef0912f25cc44b48e792e2239a7cac8170faa3e4a467c56500fd221e4678979110d3e4e3ad8425107506c620580bd03613e4640a87330f7e20927c7c3bb077a01fa7c6c4d100fd3e2e37686f10f060f347c4c95f12da23427c3c4191ef53e1608381269f0701cc2fb4f818aee17342d24f7f82fe060c0174f7d930623322b7c843130915a62b480770add3dee40d827907f20f927bcc80f081a1d3c13888351ea60f427a4c6690f6a1cac7a44f778656206c1fd8419104a3dd638583e09ee70c941b34f718ce21a3a415c3e307ca1e34385882a9edf21dc4b288629edb1f9c3d04f6b903213843044f69902a1ce4270882b0f1618227b3c3b906c53d9626588009ec705dc1ea4f6186561e82493cf41124d3d7e20a83e09ebb1ee47adc815104d3d663d8872f07e6207a7abc81b1eab0cac1f04f4f901e3d527a3c80f1e9e211c4ba8f47119e210c4c28f55906620d43b786eb103d3d1e1e787751e8d3d4e4c28f5192f2233a7a7c80f119a26041e7877b10653d3618e83cc9e970cac13f83e09e9308343414f4787a21bc440f4f4590be25c447b49478e0226144bc89469e87118426087bb09013d064c189809e7f18243cf83e69e7b18242c28587005d3cee339875704761ada370c46709511b7e36f807d0dc1) (ReplayFast.packedGroup 6 0x3f62883c09501a5441675d8eb90fda3a82186c84b11720c3282cc72920b1440e10f8360a20320fc43050ff8f7a0d8a87ec13521f721cc42050f9812a412287bc095019943d6087818aa1e31f4c4c490f1130d43ce189831100fd43c649f890b12c6169435c85cb101143be18e83d4a1db1ce441150eb87f63e42871c0f101a1434e479891ca17b1ce441250ad81f607ea850cdaf0342365a84fc25d045142363dc8802a11309943715071862e0c5403f505d8f52416e2ee87eea0b311d433e50458baa1fba800c27107a923c6478890b0b493cbe07780d09dcf3b9c34d8f2e9fd311842524fe1825a04bc41ec83d10813f6e2e887ee9fb31ed48564fad83a63eb213bc81904ed3f5e409905a9f7f203c82c4fbb8ea23f8241bc80f106d3ed602590e29f3f0cbc85e4f9b8cd63f627c5d08120b922ae18088aa9ec700fc7dd46ef8dde3e2a347c6710d1d3c463e990449837205c80049838e9e3f6a4bcc0511f6925ce4098f6292e319ac86943b38fb20eca4b6c81b214125ae4098f1092cb011460d49638cd642324b0c04f2111256e131907092af0cac84f4249806e09224aac7471fd125360268fd6825300ec094494b8b5a3efa49cc1671f3524be2208f9e87a3204c1e8467d8cd219f208fc035023d1a76335869c842300dc108420f806e083a23bc03908ed029e01980a6814700cc05140a580660292054c033015104d60228134826701140994137808a04da098c045026102fe02180be8187010c06140c180860302117c047045d08c60238230845b011c1164213806e084a119c0470465124e0248492892b012424a449180921242419c80f10651a7e335869e925725e4497485193062142483c983127123f64c18906802325340084899929a226242dc94d10b522de4a688b690cb253443248eb929a23f2474c94d11d5238e4b288e2913f259444f487792ca21da436c96510d9237e4b288e89183237c46048a991be22a2487c92b121d24164958904911324ac444494992ae252a4a1c95712a924c64b6896a917b25b445e490392da240a48ac96d1261237646e891491ff237447f48ed91ba23b2492c9251285236e49288da91b3249446c48b9924a22e2450c925114120fe4b9883e924725cc49148e192e62382440c973110120f64b8883c913725c444d478392c61e0a429c9610f0521464ad87828e032524380406190a60182425c85100c1212642580609083212403040119082004241fc83f0021235e46b88df131a3ff2809c7410cd6404a48cc40f02ee0f3c3c0880f07a21bfc3bd86f71ffa26144bc89190c050f3640983cc87ab204c1ea43cf90260f3a1e9c81307a5180e40886028cff19a433f46818cd21a02341c6690d05433602590cca18719d48615049809641227e1c04d1f853f3612b8fcc815f03d405750238ce2408a7e7c0511f9d401e40a9006a1d31d348044fc590363f12173c05105cd14d612a8534840f026c1034fa9807a3ea2090c03d02413e4e40b8f92847b013c11e44a580a21292254c0510951128e02884a28943014425044a780a2129a370c0510dc120ee40b883a844700fc11143e990360fa2304c8190c1102d601d80b4816300ec05842098cee0822236c67508d9049e01e8126824700f409140cf8096033a069c04b01a51ade33986b69f0b00f47c24145809a0512068c04b01a1032e02580ca819b012c06640b3807602ca05bc03b016d049601e8124a1cf00f409446918ce21a4234ac6710d291ad633986b48d6719cc35946b18ce61ac2357c6730d5d088601f8220845300fc1144225807e0892113c03f044d11fe020847e88fb010423e44838082120a240c04109011216020848487c3206c1f043e390360f8a1f3c81b07cd3d664068f588d2719c434946978ce21a5a414c8151051209640a88249047205441150d180964342735c03f1cd5411e40c9046a043013c8104f4380823d0a148c291051a3592872c41b031d20f641e8010a1c7032c04b80990e354386311818ea1bf377c0cd8e8ca1bb3bf477d87ed1dd5436e252867508d21e8286ac7a10232435286cc717050a0a0c3d090d78b02160c01750d58e2e1c5404f900ea1a71d2434f50d181e214a486650cf8f121e3c40050cd81320332865c72b041a0a52864c32b085640b2863c4d70a8e1482405cdd105923b821d9c3b302760e3a347c7bb1eca1a3a404c8090f0a202a862d0870ccd430e26284cb08d9421e2f89086a18342e459450bf82c6058440250bda10200a4087823d072539ae033801f044938e60de86669b5336a471c81a51cd542ee00d801d031942e63078b58a16f1f6c1d981390719211e4068846a16b3d0449650b384e242c284dc7db213542c6206874f130320344c050af82a63f4a856c669125a22ec33f834b0d720e5440150ab8f5a1c9c40fc80d103d229e4ab88a69fbb1e344014f4d9d96384c1a28f029e2309c47a64f0f841a3b0a4c0c81f1fba2602466c8cd1e2123ce4ab88f2919b19ec7874847908e2332854c3af08a9429e1a589339266255c45f50a5926225b4452508f8f7a423a7c4cf890f05423e01e803f0646423a851c24119f142168428060a1430b6c17183e8a13f0ebc20a838aa13b04747e9509b875e426620f838aa12f0ebc20f8454a12b0ebc3ed8802927b24f44b688f0a1270cac1c5509192ae24ca847c3af06c9)) (q (ReplayFast.packedGroup 6 0xf32962c73923394b0e1368ab4a5831ae417e8764a57f1f943d052bd8e861f24362929b1ff94aee15b82bd062e02c280dc55f20354ae62378510a22b26244c39091126219fc3f8820b22294ade3c98360a54f4a9c4c452b5864a3dcc1b0816702454ace1dc8808925724ac4a85211a422261a958c6c50cfe4ab43f852af8d8a19f2956c92b12d14aae49887630caa1fba80ccf5920322ad2954c6bb0cf94a9e4a18764a54b1f6c1d48f3aa5473d0441752a18f620fbc40f529fa00620ba94ec1690bed45e639b9178a537400c3b15299a52e058c0a285b106fa1fda94bc11102261fde3fd87f70f414a567e39282a52703640cd81e4a523044c08887a0a51f02340758f99016248ac065928d89ba1d74934486791da219a945c75705e94a260b185b902894a1e38187110a19144e28987090a15224e07388930ab14a1608f839b119621c2941c16502450bbe1779268845f1a6c117528190e6226c098822d032e0b04065527f8066038c420527d8e161c64287527b86b2049293cc8ed10f949de373927580f217f2939c0fd0ae53b9e7738f38a4e303dc2b8526f82620034116526d898e129a935c7030e22143a934c73d2325499e0b685fca4cb01f403a8570907b1aec23b42d58ffe1b9a139c4b3109909be25e8761059e0b54137827301ba20f2931c323243149863f2875704761ac292fc7090e320ada8d4c73b2351497628085070e350e461258037008a0534427438987221e4c1c4525b8a5a033a92cc115011e0f6c0c95257927e214a92ac1150f41494e3aa87e50d61494619187a0840b0814112524f84c200a47e3835d249b1a24112524b8d161ba2924c11f000e028a923c109024549161bc836f0f41490e1bf87a0a4831a2c240523f8a56170c250523d811e02c291dc09b031948e644d8894a46f11847f486d3090148d604180c1014a48ce83a8860a3cf047c8f38132a463118423e522f865e00ba061c0830185481e9038862910704140bd813310ee220a916c87f10a948ae04680eb019920c67a08f7d106148a63ce878f071d489e4099223244b252446989891061488e3bb877f24433ff490fcf530799487612e8224a437097c11152198fb60e2a90bc19f02964824082886310ee04ca7bac0411ee94856427806110f223b409a800f0921484e3458484a42324c43f84f899f1225aa62fc811101e317a907c85112cd48363bd83cca4170414098520981160302903c877026148163f286b6a40712ec69a4d2d83fe08c267bcd2d19ee1a6c69e52018e5e47fe3d7881ea3fb1f3c813901112c547ee13882d29fd313047f451f99262261a8fbc1ff041d221e15382228363102c13881b1110e0f428fac81b06563db28f9c16921cd47c60b685f723df01dc0fd51ed81e602da8f5c0ed01a147a608f91e790d621d28f2c0eb016d478e3a78ffc9b4f06946d351e186560e328efc24d109d47761fd91db865610541f151c9865610b48e491cca31b1ca48c651d98f9220ca8ebc73b07fa20928eac7db22f9474e11d8392a3a3043c0a24f9f9f3e08f4012818ca39f09ac8b850ff875243fa8e6c7e1239710b441d51c98e260fa28e3c73b104945ee3ed917aa36b248448f9055131646d28e2c73b2387100c41248378e9e20da8e0c70b1ebd46fe3aa87e3093e1aba8dec4d30dd146ee10687b50cfd46e637f83d4a36f104441951b5881e20d441986f70ef60f528d8c41123613ee61d283231f7146ce1f7896aa3631d3c41a50ff864643fa8d7c415074a0fdc22851ad87f2454a8d5c3af08a146a63e088249837106c1fd9163183620928d3c7f3072a0e328d2c7e11f25468e1d787b9100946863e5895ea33f03e40fd519d8f82466e2008824a3330cb411e4973881609c44b9519786460ea41b0519584ea0bda8c9c2750e3546460bb83d2a31f08341a5518d88ea1a0a8c5c4db0ea214928c4c3db0f41440e3e19102a30f3fbc41951838bd2460a5efc74f17bd46163eb917ca2eb105c8ba51838fb245f28c0c7d522f945fe2e885a6a2fb1ef48bdc3b9100945e610f8690a2ef1ae4358517584fe45228b9c9310fe545c605e875105a539560cc819d1ca945be4288974a087410c0f2516d80fa01e42ff50c7817a1d4486345f98aee17e27b3c7bd1ecd45ae38c82baa2d3136c05e87510a41459e26e8648a2cb01d403c81fa98371c0c3858c1aa2c71e143c6883b0e260f828b0c0730ae5457e1928362a2bb0f640c742b185621c6a892c5772249456e4358848a2b31cdc34b51578e6a12028aac75d0e35454e13c83e0a2a30c943d0514f812e034a8a6c2792291452e0488f98a2930fdc7e2514788ca11f28a2c4172219450e35c84870d5d4506208913f817a374289ecfef103d44ee1028220a27311842505137903e41441e751358ea61f74262913389a61aba898c6b70d5e096c374512f8be21b5c400512d83323962895ceb51d6214646d7512991c211da893c10f1f8544962e885a4a2471ccc3df8822a2433c443f7911f920e259a88eceb91d62168c720468f8db61a3a88dc73508f63dc288cc80f081e0c747fe911792ba261288ac39506c1444e04a80caa2231ee484684d3100925064218968921f07e47c748f589b615ec49d8941203a23d448786030a4a06942d548b99172212a887c1670249443613f83e091af103c46b8918a2170c741e75109841a) (q (ReplayFast.packedGroup 6 0x4cf632c86571a654cee69485951a814ce6298922aa66f19c433a8480a66b41d40515333934a26a403f5331899211fa837c78f0f3a41ba8bdc03d22f534366738cad068a3432997c6710ce64cb65b68b7b0d762dd2995c16721cd4ca626480f70a0a15ca254c84d09514c9e45c830aa64b0da417a532381ee15aa921c25f044945ee084808f201d45e6338867321b701ec03c86e2a07b134454ac0fd0ae12a2e3a187c91ff929fe3e191789473131c51c4055808a01546cb4a679096232c7d74a2f8e061c2c17b437f868a0d760928d8680ab011c6dc80491bae01541bb8dc106fe1ef43e18a3f1bba28bc26384c11bbe0d746e94a2f8f861ef40238db90092375c2e38dd31472377c1aeca2f1b6616541ae8d86947f058c2dc8387898a17ea1bfc0471b720ddc6e080550092375c7c28d87070e37740b185b9098a17ec7a187bb0ff6374c1b4837f1bbd0e1e7c28d870092375c2ca8dd309823e146c380550092375c7a184610b8e1a1c1c38dde9473096c81e4a2f8fda19ec54545c788c212021c3c055008e36e41bb8dc10fda28fc2ca83451ba636cc346848086ff36cc1a2867b147101560238db90092375c651805502c616e426285fb009a0e1c1bf837710061a9c86d4055808e36e41c0805506ee370202ac39500aa36bc0af80471b7201246eb8ca319420e1c1bf8fd10b8e051402a81c11b5d171e2df85c70f4101560238db90092375c6518ca100aa16fc2e3924288d3108c22a4057911a21ac08f40559bba4c8c0238db90092375c029805500ae299c23486a70d5a377c1c083770476374481d8dc10fda0e845178a95118e1044254c88f03d911a60238db90092375c6518ca114fe0e041c3837f06ee3f443d0814508d218bc2544a7f80f6129423483872485299e6ee80471b7201246eb8a670ba229fc3568fe91ba616546c3917b1f091ab635386ad10014c8e0238db90092375c6518ca10cb6376c261852b247e170c25384690d5a490a990c20104414c7e19587e507194c76198828307c14c6e34b82611ee14c6639e82bca55f1e9c95751cb8faa472a98bc0fb01fa114a98ac0f501fa1432989c0f30a1d4c460769112a61f15ec3015173a2e6261a951d2a312cd4c3612f822895c32b8457151d78f72475a985c1d30c9922164328884a6131f6c1c652f18c4a4bc2983c72f260344f44174f118cd63c42978c34f25e22b9a97ac15f0289416e3cf86051e7a0fa2570d03515c2416a96fc7b921d9416e82d8adca5af106c81d51218e8a19ac35f912095c32b843118ae8a3eb25f44a1876295c3416c56e8ae123ea188456d51f5a0b62b7480cc34f0c222b9a570d05b15ba0d3c573872115ae2b8480c9035a5be2b6a80cc79f069e2b9c8ce899f134215fc2c2858715b243a44c28843103e0fac81a802f050610541f04f618c0a3cfa570d05b15ba406456b8ae11ec22b9497a92f325ad2b8682590e915c247d456c4f61a0b62b741a78ae70e4240648ce899f13422614421881f0c220fac56d8f3f030e06248078f60a10721348414f618fb63d8297ad0190e8646743e4882f130e24c43f786bf15c219cc3f28f60a3eb19cc8fa5019a0b62b741a78ae70e421d0c8ce92f5105e261c4c289311086207c1f5930115b2406456887bd0f862b9456f85d1260b1b143f7501990860d3c80c8ae6a6070d0433f5301a0b62b74979c34f25e54bd682d8add0f921f4457292f515b14bfe30b8ae6a0b7185c573905b15ca1ee41fd8f5aa0b7185c57383fb18362ba43e48743105e261c498905b0d8a4bf67c88adea0b71f241a78add233a416a97dc18507c54be62a784db0a394bde1fd8f5ea5eb1ee4979cae70c3e4bc63088adaa5df0fac7af52ed884240ea7b0c81b1ec14bae4c389310fdd4ba630b8adca5cf09e41fc8f5ea5cb1f0c10f92e387fe0d82970c23d07154ab6956867ea5bf18443058add23830d3c573506b90b2028a459c0e10616028c83a88b299bf4ab43f746818fde447c34e434f99be0d3c56991c110510d3e1a787c115a20c743df8adf19be401c56a84750f722b948358669233a20a439d8ab515c6083436292df125a1a0266fc34f0f7e2b7c33487b915ca1f04568919d20d6100c1fd8cdf156a2b4c395820d25be24b433f86c515c54b7e409919d10a215e42bb8adb0c3e2b6296ecffd0dee0f3296dc7f125b324c44a952d78ba22b628c8c7e30d5d0f2e37d83cb12b90d3e5718f5b21da2b54391834f15ca41ac8ce83eb10461c2439d8733156a2b7c36283fb15a609b42008ad1063a083496b867f0aea24b449b8f7d115223041e983cd052a0d2c0b9840905fa0e54304845515b607d48c88a98a5af204c334831d25ab083442990910cfd41ae3e687c915b218a45744f659292214a66fc40107f62b4418e8ad2926b47e47fe4905890a13347b2434fa1da208c7ad871d0e761ccc1f5840115aa2b7c23a8669156a4674568820d0d0624b449a8937120a23043ed834f0b9617c42f4848515b215dc2cd860f15b6188c57487d120d61ffc7698cdf1d8e4b4e19d88509da70984114434f90020d3c2668484869f2004402839504ce0d3c11485931da54b463698806a59f123c874898911e61472966c42110754b2e40b87e124a146768ce87b315bd46768ce87b715a146763d78ae70e664672964c7430e46154c3b1519d8f5e467457352c784da) (ReplayFast.packedGroup 6 0x32ae30b833f234e2d641e48633167651545be45998e9a20ba19fc61707922ac45a58e5f170a1f442e6857723e2203c8d38b590c2a2ca4270945b103227bc8b2864f1d0e150c5be89771312261c4c29091121616942438cab067e2dbc39a85090a1e11ec94791a90a8205ac3aa875d16ee2b9c33584111c3e16644ae8e09087a3c8a704ce091f722bfa19fcb7d170a203c33487b312ba387c38f87b30b2e4abc33e868317021ae419f83af0fb6201c3de8afe995719cc3388cab16ee2dbc2cb85990e3e4aa2a32c6750ce201ec2404e8796961f440ef8b7d124f25dc493865c9cbf185c8d38b590c2a2ca427083c9156218d48f88b4b0b9a108431c8b3b16fa40c42a78f1f28c2397c0d581a71bb23a1ca31c0ed21ed51860af945fa7464edc304545d874a3ceaa2dc1650246491c0868608a8b3009c015858503161822a2bc78d07195156818854f1e695116079943f811e3e62818c0fb206215c21e4c1f50792469e305943e879307d41e48b4f03ea5114a2384e1038e18dca20863d03ea27344e4905b10321e6c3c8878b252a070431d91a6a8a71f4c2e89120a8a30ebc1c6544f8e424a82a26c7a526015126055827b013d469e3c8879f03ea2d9c5858b4116621ebc3e8874d28922d8c2e891a6a8931e7c0fa94492602512e3908b60a8930fac1f78f6715e9511e30d8b1ea88b07d45b254438e7a3e6428951a7a1d2261c49891a68793185c30a8b59165213841e48791288306f43044c9f891e1af47cd43c98c2e18dc5a5863d170a1f440de880f0c2a185c59484e1038e20644f789eb03be411c31b8609038a18ec5a5878b0aea416c59d85cd252a2c5487489871316242c42285a50cba14646e88da31b0e327c1e4859912bd50fe3088b64a87b3f0c9d187a0a877170c0a253f7a0ea500292ad3f70261045e08b9254a873020c06b80a48d231cd4348543790f204d2a1ac1ff045950ce01c84b5109d4d469a880a4a863131403f542f81164f1aa0ec03301ce052c0cc8045283950b63fc87fd1f8d50ae0d493c6a85307040fd542783ae4ce2a12c53b038a48aaa11c50501615086262816d0b6619842fb5085810a038c8429404a73f0d149cf541f82da17faa0ec84f057f21e409842b5856a1c2c15f541ba4f21252a0cc02b2481505e3f286e4a82b481c9c9541382da46a295fc029047a0cbc95f405780ae079aa08c4cd0901503e0b787ff09a617eaa06c0f30161502e0798f98a8131184260847ca80f132c2fb540581c613ec052540389fa0292a00c08501494ffe2578490a0f7052c0cc907b02654ff6133807ea7f7053412993f982620e849fbc8cb10f54fd60db91d0a7e7020c06b80c0a7e34a440a253ef83ca41041d053ed86fa0e143d053eb898a12829f4c08d01d602c29dec1c927790dd61ba836b0f413e8e1308fa2a7cf133c33285fca73b04249ce4273809209ca9f2c7bd064a3f029f1c015003a01fa9f0c013003601fa9efcfc702454f760e693d0a49341d492453db89fe02929ecc07300ee17fa9ebc0450332410a9eac46308fd24ee4ae893b0d413c0600380a486b704947808fc686a304941a8835b0f414f4e1ab8fa881230244049871aa7a316dc9de53cf899e058c2db85f6a79b1a2c23f5241899a49029e5c2cd017d4c8612a9320a793223c0f253c78a3203029e2c1a5059202fa9e1c1a524114f065868af707de2dba9dfc1cf2225029e04184fb014d4ef60b191d0a77703ac7cc51a9807603cc03f45298a5214cc38d4c158f4a207a202c4052351303e9dd8c150c2e303a9ddc6111829430686086110c362c729dcc2db05ca1c6a9dbc1cd23a14ed62d18132a767040c1a2811ea76309141cd524b899a492a9d7c68906d14eb60b185b702894eae42593a991960e6a9d3c04709661a6c42588a10461477e01b814f008a12fc8ef53a5829604140cc907b02614e8e2de811302894e8629b90cca73f092c1cd539d82d2048a9cdc53b09413e0e03b8f82800b23a4427800509214e6607284a8a72f130429d91389f1b03f47c65395807212dc4275393811602fa9c8c35b26554e3e5598a9d081a2a629c6c5a3197d4e2e0ab839ca7130254807521781b2485a15ec7170579326e06c8c9aa3871cec3c491c2857b0af490e82baa70f0ea49a653858686054c08f50a3829204040984c2d8ce6428c23a8c2d18531aec61450a38d8a1af423a8c2699b333648518ce6a7070d1c8fb53818e2e4df43cd879d0ce21e240278369201e0d8c1bb8118a6ff03ac04680caa69f4d3c0f2537d807e00ec15e537b8046048a9b5c84f0fda4daa9bcc0df26ef0214051521d8ce219dc90e537582d217fa9b9c12306c54dc62658480a6df0d8c1c6936d82ba041c091536b91920e7a66cc24d048e3362833c1ff20cd4da606f80e7191d4d9e426884910b249264359248a6cb2c8c35e8b20a6c7006c03180b0a6c34cbc665435986b24d329afc08d019d4d760b7935b898a17fa9acc2c919394af638f92bca65f19c4339932ea6af059487353418212049a997d32f26824d5635f86c516d14d4e06b884ea6a3215c0f3534f911621cc098534d8ce219dc9214c65a69a31843628c64a69b1af435f8c6291773df445d534b804602c29a4c14b02654d1e058802302494d163c7879b0ce619d42e4852b09454d0e6a38d410fda343a9a0c6710ce64cfe5b986bd16d5)))) (q (q (ReplayFast.packedGroup 6 0x24c495386c50f9252d43f7815b272a23247d754b58d8a52ce9088a8aa54f1d0c38f8a8b0d8a4a9aa58c26b219552468e68713292152be3ea883aa09f1d5c930823b0d72413aa46d13d12ea1bdca4654ad84f23d5a7ebc177106a20cc37b86f50ef23f5aa55ce0f24c252a626384a0a94f3d647f791b0a94b0094014818ca94720a47ad94a18e061e1441d52dba5b61d92a4cc3ed2931527e8fc8a8aa93b0fcc13583011eb2432ca4dc8a912fd44f689e8ffca3674a8482891b2a58f0c741f692c6a9330c7413683cd11a6234445388bd0f6a0834865834b05fa0e542274fe1808a3f8249dc66b12754f5e0a593d6800b011400253a7848e4e9a1a8c16706a14e063829380a50b054c94251218fa6448286cc81b21b151ce0399246a42b056c90a546d897e51caa26c0d728d940c60d29030a0f7041483d542b81ba50aa95fd021257d50763e4944ca78b0414a0e52cf81164f12949c15725251bf63a692ce87971bf41e5527789a649da918c4c92461488e379922291571d1c4554f6384aa3d8a903c3a5240d4ece0a993b2a85f0374a1753c781ba4f1a9dac14f2769029e06e80a6a8b313aca2c538384824e0a91ac0d7246908be123822e85ab099c16a5237899a48da897c7d7225d51f6298947ca8eb0984a3a524d84c249329f3c16d27cd51262719448a79f197c9e7524b84c2492a9e6c4cd279947de12091f6a55f1c7c95742bd8e0a0af293dc16724f5498e1d492629e231d2c788523f898648fa061c0d70185221e12e888692e31f3c4b84965829225924b1c7cf12c5258612b896092af1f6c4ab412982ca04a24a5c465129524e601e893895a72b84569543781d650da9ddc08d2775525e0b2924680ab010c02a45c78982171a9afc0eb26bd52562659336a273130489c4fcf89823f3a29ac03f0a69524e3ae80c905f552462168f56a8870ca4a21548f84560e2aa46cf7d0799522e3f0883aa5cb1bac37892208dff0c8c1d292e48a4b02f43a884111ffa262445888f305ae1bfc292548989a617fa0c8c2630321521e12e8220a90b1344a41c2650dd14e460b393908d2311f43488480a90303dc05b547f898614ac2535391a7224f7aa1bc08d24561d7406552158fda0e82002d215000a000ca1b547d83ae438aa3dc045029e2132108c2470cf607fc108547981e214c487bc1d121ed51de3ae8540a427133490954758d160892a39c25328e3056c426546f81ea50fa889c0ef22253d167a2855880030004001817aa8db13fc91a546b83364e4a231c46308f951a68d38b4f28cf185c5ac4f8d84ca3e32a2ac09d01361c6aa28c0fd04ca0c62a11c0f72845510e193802ea7cb00b411153d18a624b8e078856aa2a3206c8a844378eb610dc41d52a981de3ed2903c32325c5472e3c587911009458e26184a2a0634f0c082920685f3217c43980c1000e04c2179c2f90e260bca7dcc74705a53a1e3358741203d397e369926099573d6c3dc87c115f928be13a830f145e0aea355c7db28a1142e4c68834867f1eec7ea433b8c1215fc3274217861e113a0d8c32507ee3d9a0d7d4430a1106b61e4833f1cbe32ac81991a722ca2d3c4e68b65288e06b40d78b63036207ec8d4821701da03ec7dc945924d615048e5864e8363511c3d7833b0c1205cca2d8aa7206645940ef816b0a161aac3ea81b128b220141f5841b22c506c64048f950faa18e456e8805166206c43dd8b0b083640ec37146ab82d601cc3d7945b154e40cc2858f950faa18e44028add01a22cc43dd80bd0902374c6c385951bb9142e5a08b670fa22d84390874326020fac87f8af507de0fcc58592e715850cee4e6878b0f22161410b816b1009085e819916503f646a407d850a835f0cfc0d68b410aee2d943d78e5f234e2d3ca2d83c9195617445b081af16821f342e887af0c722cc489092ed16bd06be5b28b6116821f344068aa716ce34fc70f897728c2261c731893112be04b409787ef0fe60cec3679284835b0cfc5b294471cbe469c5a783c9195615fc31a860916ce05cc3198b310e9a3a1c5b187c9105e262c4448217035a1f9c2e441ad954e2734819916503be04ac0af81af035a07ec8d48409082202e407d80f90a1e28bc56e42178c6a2d9c2bf86330c1240cc2e09031103227344e48fb901e6023c7cc873d0a12171c7e784610ce24aa40c38fb304f200bc3558331042e0822954c67102e62a9c585818b081e3d1c08b83ef0f862bd28a0c3f116153a1e31990310fb215fc319860910323a1ca2c91410b92057c0fd807701e6142e28591efa2ae143a8a0d14100ee03cc7dc514183f601ec25186731f72023c7cc818b0e7a045c7a185089f73142c28787350b8d3a1e3ec857f0c1220644e689c9030e062474385c91f721424289873d28153a1e0af91ef1d0d3ee68078f4308c21e84198802e9d0f18cc598863516ce2a9c4e6916502be07ec8d4841501da03e42878a2f22822b8272fd1a7169e2d942709446995705b40fd80770bfe03cc07d91f1234e2d3c5b28819288e1ebc287850b0e0a1c7439a873d08de2d742408ac328b24f9457a8f59041a25f48488682867f469c1e486170c2a2d6459484e1067e15fc3048cab02da4f442da81fb00ee03ec07985ff0a1e142c39a848128b23826195841528a132ae19f8617234e2d6430a8b2909c218cca2d83c9195619542c990311c39) (ReplayFast.packedGroup 6 0x22bc57a87e728d20c8c1d2838b0c660e945eb840f0f522f2461fc1ad15860ffc2284c3b8d7a25c25e4c7c907e21cbc89e8bc90e921d3411d8c3a97af0b445b346a18e921a825d1c3f104da1cbc85848af881e0fbc18e92e5291a4a82168c7e12b9e0cac216957325ce2efc635872528d218e461f87450c6a313c63387530c7a2e8ca6395cd17ae22bc4a9830104d602f41688764aae7573ca3487e1085a18e497386351ec655caae8d4e7263a08f2ab9cb3116822b0c5b08af528a6574c7ac4f63a5ce0cac1fb83a528ba0e2c9b68f62a2ef01e41d5957285a345dc16855cf88422d9458595cf0fc251a431c95d10f522bd45b08b3116820fbc3909453103e574e5af897b0ea65732ae8c63528d1573ea3486352b9e2c2a630c6c518c1299e1278a66ab9f1fa42fa83230fc218e45b08b3116820e94a2e94530ba20e2c5af823b15ba18f4553894d1b9957363e685d10aee242c49885a522863f6a6e6c40b017a3732900c3f1240145be18e916f2541572e13a830f2515572638f8948ab8f040c9424c6798d630fc627945318cd571620591b2ab8703b406655c181f256fe12b8318ab7b09b4205830122e148be196922eab771c6427584ed26fa00baadccb1f08ea2d725e4c7c9179244f2adac8190afe1f9cada55b7807e00f41b355b58f824942a5fc15d297d42d654590b52a6956ce0c293728f07203c3c1559b90263d44acd5547a08e551c30455b19e822a2aad7c25504792f263a78bc8ab5b1d0c390913cab571b14ad4d2af0b221fbaad3c78d063620941f583cca5bb234496e4783a4461e0c4af905525bb261c96e52238df6488a8dac177236a53faad2c74328392f263a68bc8ab473c6c78a85951c25568626585feaa7b19ac26d953cab3f06240c3900eab3b18e4a55506182564182acdd57d12b9551e2c285872a8e1c6aaccc12b2b3112162648484ab330e5479d48fb8202052447d55918ba2564295cc0a1257154aea4484d32a55565e3a986aea41f1f349078fdaa3271cec8e19192ab2b132c2425593808200fc34b5591891e1692ac7c57722fd5636270850eab17186c59555898fde164433e55878cd61d2cac2c4db129104660a085830231468633591a0a0171e3c195842b20160604840817d201d43663f390d8816b024405a550b8a1e542c28855838866413aac0c7350a1d55fe3aa86aeaa3b15dca8e557d8df61dfc1e6557b8d724acaabcc17716b54b0611b92c0aaef1cd428655758cf611daab9c145071955c63dd931aaadf12f4426556d8f161822ab5c1cd071955a63088b5aaacf061480555658d7211bc7b855638ea225222c6c7ef0b1a4abaab0c6b924c1557e02780510d6d5576aa98a26a9fb1d04a7e555b8c3e2d1aaacc61116a941de83b8558aaaf080411e55558e821afc3e5869eaaa71cdc34955518c362c0aaa7d07d03cd4d460b981b4a3d3021406f935091f747a409840578206054402b48e391f6238c23b554d8d7e1f2c3f8554b8e6a1a4aa7fc17729fd22ae11588aaaa931d143b2551d8cd654727e3cfc7024d551e140827d005d465e3de9196aa8b10cc8e955438f961a72380c9310e015506335874b12913d8e7b1835eaa7f15fc3d0553d8e96407aa9dc02d08f24c6a7edc7a91fb540b6990832d205954e6a298b78a9c71ea4a7155238e8a548aa9bc75d09ce1c6aa9ac475255d54ce11d838aaa631f9411d838eaa531b14a9454c9a4c253247074fdb8f9a3f6aa97c0e720f554b603d952b80f21ba2a94c7250cfe24dc48a88a912a60a5437b8764aa4f1894a2c55258e3e1b143b155238a921d8aa90c7450d8a1c7c23a8549255e547e49587628df31be44af551d8fa6257aa8dc8b112860b3c3b29177845645daa8cc9150e01545e3a987dd0d612486409891b1242257c82a86fb07a95456095838eaa27132c23e5511807e00ec15a550f82ee2d6227ac4f50ed15436013802b031545fe3e6917eaa171594240550989ba143a0cac02b0329541e08b8194aa0b03d405955038e622522a80c167248d53fe2bc84db0c0540e63a29038a9fb1afc3b24c7998f253ee63886bd18e953e63628c76a9ef250c3b452b18e3e4ac2a7ac091016153ce38f86c5255e24ac3b254f190a224b2a77c0f5016d53b638187110a1153ae3a38764a9d31f5c35854e788523d2a80ac0272029539603088ff0ab1538e3e685d10fe553860b48124a9bf014424e802ea9bb0cac7f890c92267096411e43878bf60e1c89954db81ee50faa6cc16302894a2e11d928aa3a71f948e954d7822e0632a6ac2bb27d20bcaa69c2bb27d24652235c46b0b1153463cf83db0c11533e17a904905f5529619894a507d1408e811823ca23f1f2c3a086bf0d3e447c3f854cd8e4a0a5a47ac74b091e23d435054cb902215e44ae54538f52514a98dc697263608829b9c27f085e0fa295ac08f0169486e80f894e9ee70c9495a81091ee6486c1b152b5864a4ad4111807904be4dcaa64c267098e1ba295bc785256d0a3684889430cfe0a343b254c7847652ac1c9838b005653160b08144a98708ec3f2926107161ae41ca87f0a5831d5c17a92c10d61530635c87649f8b09fc7e254bf820e0512a5ec7270f5a19faa5dc73d0a21233e2b388cea9731c7c362909112864abc27c8762a96f4a9c5458303060a2624a5b88b1008e010c16b54b79516262484892af130e)) (q (ReplayFast.packedGroup 6 0x587e3a08762ac3b1b145b85619811658628f3c10123cd586e13883cca0731c8c81c55258e8a153ca9251b99ea240748dc5619834a220ab0bc54f0ed158562a987230ed1584e3a18762ac23037c8214bff8e9a2ffab07c8190ce61d5c7d351b9a372180ab06c7110a21582e409874f04e22522982c7a7260958263a48b72980f153c2a98c06ac0f185459255dd902a5772a69c27529a5465656483ed15f53f5e0648423061e1d748ca491992323d4c7eb491f88463fca46ad055131a235448f857b1ffa1bd637a8602ac0b1afc78856038aa64af2b00c29b05521c6a5c8c61b16492e365c691bf172157fe3088b08a39f0c048e744798e6a405c01784790a1157ee05e918a8b1b24c43d486690b1944f6972913cabc71004af0c7c11eb557763ae91928b1b16344af51918eae4642ad5c7a92b5554a600e952898d31ea423a8c68ab6b1cec414428d8d8a0a32ad4d4df0d6d54d6381926b0a2213242b8552980ca0492a81c073063130f63a1874d1879512e0b581faa637013402581dca5ab010401d8510a5831f7c7c952afa8962a2a907d5d51515450e35e902d8e564b527f3c02903153486201845283d7135c3b191430a3907a60f4805b03d5337e13e92c08b1b1ea4362858c98d31b1466f92ae989f204c1368bff89ae540a491c5770ba234844af49078cd253c482c48f9a1ae537c2e494890d5d1be63e489768c3b1efc34b902d263515be2b7900885a31be430e857905a21ea458592e706560fec8a28f7315862b7457a83fb11f23e445ae48f9841a19a460d8b670e9e1f245b095291fcd1be637c88f918d11be647c861d0af21ea457a831d120e102420f841d08422a9c56e8b670f921be2483c8f915ea0c743f3861d0af21ea44838b672bc62d7447c8af5063a18742bc87a910221f243348851125a532c4b487c90f5256ac5b049079f26190c81d8add154e2d7c20587cb0df123e6af088f9084210245b095a916cd23e6168840106461f041d2836326da0d841c495e10cf2101429a461d85a220745b095dd189e241c5a087430d8a1c7c7ed896f12ce42444a18f412a6a4abc3b2876321d211cc074855911f2248c30e4bf989c214225fac31d18a1241e62795dd169e0b444838b6718361f845fc85770ba2108431c903b10762fd45ff873f193d241e4838c4f18d32d84aee86c50cd231a2628c7a918a131a640987a915ea2d0418e8c518aee483a483cc4f16c25774362871f05a21ea419187c1074a10041b1836126da082c33f892d2122241c4b78c6908423f6c6284c69874a51741c487e10fca080412a8c690479313e1688b61169e577433c8c4f2b6a57ec5858af525ee0ce413f863715162b4c2088aa6989f0b445a795dd0cf256d45b095fb15ea0ce4545840f189d57f633986df1a8d57ee5a7863516cd57e62db838cab6b1f9c19187c1074a1004ada836306c2470c9b695f78a6a0e3aafac71f060246ecaf9d0a5219555fe3f2957ea81b023ca0655f1863a0d327b9c4151ee557be17e95ed872a1152af5c7bf21d95786af08b5cabd3103454555e7841a46ec499834cabcb435c2e455e3a2460b42af0c2d123371ccc3df919a91770c74136820d07a622ec1a655df881e4b1a826c41520995776168912316b955962e885770f52240c49895650b35576e18e87c9244310343a7827124415596ab28fdaabb351540c5552986024ac419b952886731b1438f87c90f5226244c395d5212224c433f83390fe156a636287c90f522a2c4c48987212224c4ad44fe7901e257c7f355d7883e3fc2aeac6c50cd21f2440787a91312261c84889310b1a257aae9c71905ed56ce1e995a59efa24b2ab9c323074a0e2a634c22b0476555463448d18456447a37cc177102625cc49088d10df2180aab1c28105f5512e4c28f51258d07b644581eca2ff1d4426b901ea29b077c22a4bd789b6558a5e4c7e1120320ec3ac8648915f2ee409b42d196ca2f2420a8bc905a21ea44808b670f922f5c5b38b0b115e2bd25f3c713057524065e4890117af107c553490185a22f245b387c9081210748a6890112ce2b745858bc908121f243a78ffd131622244c3890b0c360e940cb8323066a51a41688b1f09c22f5c5a094e317ce3f6a5ebc57f0fce18cc3048b3102e602f45eb514d9e823ff43a78adc97af2f5c4c14be784a61f342e885770f52193c8bf85a520be145409784b307364a1446188c50b36239c470845b09261af423b4bd7a0c206d25e4d46917ae2f9c5e48f7306562a9c57a92e72b662b0c570872f07e630fe3a7941c97932f9c5eb9469179230fc585914d15ea512c9504c3f96162f245f38bd728d2453490083a5187d45364ba8f4121d22a9c31d8b3097932f245a04be797ae2f9c8a6841106562b84973914515860fac39795a516c145368a68be717ae4b9c5618af5291b52347ac514d97ce3dce8a6832b1ec60fdc1d2917522921e143f2931d07c63dcc385836320464db41c44be797ae574c5eb87a90f922f24ab98be70ba21fa42fa8f22aae72f5cab995d3881e2c2aae7c6ff158555ce5eb83a5187e2c2c900948d8f92461a858cf4110652f9e5fc88af17cd2f26a348bc9189d0e663d485e107321fca635c73d18cf0c3c15c4c4f8c6e2a9a5e4cbd70f9251a45e48c4f0c662cc457a92e70b322b0c4c288431eb1313e3f38f6317932c2c5eb87c90f52) (q (ReplayFast.packedGroup 6 0x2eba615c3c1081e30ac5d752fb836a2e2497d83c1081e30ac55652fb836a1f245c488332b562ab40da87c9171220ccad59559036a1f245c488332b560e944c3890b05ae0b443c687850c42556c59b958f218e04ac20e838f25f62b8aaccc3f115914d4629192a7296a4af42ef85e114cd431e0da85d10aee5662615d5d50df12e3e39e85088a471f2437c91f926090b5e7b9964f171e261c30b82d7036a2e2449887c920ba1af435c87c10a46498457345238f822dda16bd64f0f0a1f040da8b8f130e2e2430b87c912621774982905d0d721af4601840f0f461fcc1ca898b1112262447988b10ca620b43c6874f04e2597c28a860b017a431c16b822b0a461ac462d8c2b071e13849a845238a2a0e54b278653105a1f043c687850e22148c62d838f26a304ac9a8833a8a470e54b27878d0f0a1ad4243838f0a4604ac32c81b2acbf2e240da964f171e261c49887c920ba1af42ee93050c2e1f04b2f8b730eaa311ab2fc1b51712593c5c7898712621f2482e86bd0c2e1f045bb87850f8206d4b278b8f130e185c3e4893120ba1ae4ae68b4b237e2cea5c7c1b50f92412c41991b1081e2c3c30b87c12b222f1a5c6cb8d171d593e30b95158f822ac2912c7d116913fbe7f78834a41b103441a50b1906a20cc37b920ca0cf09c45eb49219242180a7ddc98923610c860818321200123364668ec89ec7203c3a684d724492f6e3958948979722644644bab8d762eaa2e9c3f717b506d63de87c1036a2e022e7c3a5089d06d60da87bd0c2e2d8a0dad5150f7a06d45ab45258f1a594a0dacbcb2c9e42c40da87bd0c3e2d220dac7bd0c362c9c3e8965f21d226144218525091e173c3c287bd0f161894557898b11122624458878d1ed605cc2e98acb2c1e2b9420880bd036a04ac97383a516263d8c1c745d3a4022c4c8ba8ae10822473a2e7c7bd16e914963de965f21d22e2431289871216262484887a30e3e1f442bb85a50b2219f435d8aaf16ea2e2438f965f21d2262484887a3130e242c3e885770b4a164433e86b90d06173c2e985ab008a23cc45887bd24c20cd457280370e86149420880bd239e419c2a8852284df02f41378fbb05ad597e31087bd1671593e3de8b7aac9b1d0c41a4fb986023ee2a8ac61121612f2e85895150c222f2c3de964d0c462d5ab26c7bd16c5587e35d8f10aa2b185c858c7c10f7a2e02832c61b164d2f4e35d905897971ef45c14bbd81564c625d8c6bb2c3d2e263de8b890f862db25c4d64f2cb22f2c3e18adf171225d47a08bd30f921d3c4174b8997621f0cb27861116a22f2c30f86250c422e247b98b0c9763593c3e190651ee62ec25ddc78517b12ec6b27861b0f862c8439e86250f86593c5e98bcb0c362c8430f878b0c422c347b584e128b2542c047818b021e1f243c6878515522b7c5998b43082202f4858898329c608acb264b8997a61f24b2787c30f1a1e149008bb117122eec5de80bd2362260c4c3822b12160e94a8a958eacaf107ca2e50b1a162259a5e5cbcb2b230e9420e965c97a7595c1688bd32b2159763c687852a65596e8e98a3f1c1d4bee05e8f638456260a5eec049008e1a825edc41925f52f6620a8f6297972f2c20a8bcb0f0a3d8a5e5c7c316d22f2c3e18b0c97971f0c5ec8bcb17b6593c3e1840d204e261c4858bdd2cb3185c1684bd997b22dc25eec7cb0c3e2d0c31085770ba216942478b3297b7593c3e1906497b3595c1688bd3ac9e1f0c3119064979f0fdc1f14bcb8f86595c1688bd32cb22f645ee87c30c5a2f2c5ed862928a62f3ab2cd1a517a656463e18b7097a72f4cb2b82d10f865644b2c917516195966b2787c32cb2596c4c288432402186c3c487872cba2c845a88ac50c3e4a345a18b6b28a62ccab2ec7c316d1596e8138b68acb31844b27559197a6595c168964f0f8618448ba9591161a103c55455918c4a2d425e9d65705a21f0c5ec87c32c9e1f24308904b17a6261c485861f0c422f3c5e585772b21595e30b964eacab16dc2fa5653874a575aaccc7a30f0a242c49885a72b321fcab28c40d1fd5593e3e087c316dd59361ca838eab5726244c39091126256aaa79c71f0d8a53ca908c7c924221be2533c0e914cd53ce3b294f312a616444989304a91f523caaa4c738d7e1aec639564b86721be2ad5c7c92b5559262f491a2a1eb025487a5647898a1292b22c7d9100d4a6e3a1929b12ed0c36186824f04a21fc25e4c4211791590e38192ccaa0f5154a8353fd89a24ff2b20c7d112ed58fe1d787db10093fce17e8ff2ac7b04e41d6838cac771f2441756398f421ff42ff526f8a82032432550678482419a44fc877113e49bab1bc083017d58d6155946eac671ee441156319df638142ca8ef282430594090515584fe4552b17c4d9129124662078918abfb19c4afe553d902254f2abac4b92ae9567631a959c9f4f20647d3553b8e6a54eaa52c283294954de40c9536a42b094c90a542b811650aa967c0db259d572e20e95caa31b1ecc8c646a18f9e1a828c9c8152325402e38b900aa0b31ecc82c51bb8e5646ea16ac4d305a9468e3ed91a284df1d1c13751158f4e4452853c72b23760834853428780520a1a961c2712585565e3ee9596ac5b1854576562b95da183c57946ed8dda4a825e1c3ed178558a635c9620ac4f1cccac956258e3e588e362930525b258863a2854f0ec5) (ReplayFast.packedGroup 6 0x1dbc4c04bbda07608f25ddc421080a1f840968401074a55cc1b08f910a692e76390881e8d631adc358846729512e6e39091b294e309d45384b8984c2088a141c33105060fa253ec32b025a0e941fb8360922f394c0cf8dc48deb3d0448b857b0dea402253dc743260129ce275846c91f30cac0a187e729ba58f447c4a718eb6414a47ec08f005d211640c953e8f87100cada47c1825a00fc01e83648d9704b41b0939106cd1a0619196528a4b05cc1e841b5a0a2586a096c12d0c2206d4096860b0d960b42096c5250d0204b431181b505a21f0430b863916751a0634081b505a21f04a3347bd88425172340c525025a18b45974525836a1ef430b82d1025a188c5c487a3036a14942e8868116a64bb409647bd8f462e240da85250ba21a0409687c10f7a0b4431192ed18b51ef65c481b50a4a17443e687c12c4a2df2365c12d0f0a18b436585250aee06d43e685d117121f045dd84212ae65174976883b045604ac39f903f121a242449f901d0f7a136c64f8b0f0c0605dc5d647bd988e555462146cb8d9606d429287cd025a2e243e087850c62109c168945d025617e447e89670c2e1f342e893050c163172365c63d025919f66e08e51033e3a82292c12d0842149232ec8131089149609681b50a4a0b443168b890f861ef48d2903b0c6218a431186df0cba2e6c6188bcd189202f435e8ddf1e4a441c20591c917ed1976308812d036a149416886230c5218c48d2862d171219a43e08b9d17a231346298c3310221c7c4228bbb17f5149630585250cfa185c09681b517121f0419a87a3189a29cc5388c530c721974619467d8c2e04b431f81b517121f0419a87a30c6a29f453d8c370cba3172292c67d0c2e1494305812d0f8218f4626467d8c1604b43e08617174218d45ce447388e61b2c33e465d8bba1b1432e49598af605dc301484582ee136c83388d3123a1e064b987810c051a063e6848f0e961a023fac7cd208904b63e0812d177a2e1232ec71f2c42153c4a98959122a24c4422867d0cfe1fd432e8473049607860f081e327552ef60969569025a562c7b9812d162e06d430b82d10c3e18848309041025a2cf45a694531fb62ef45bc50c78e321422830c1b517121b14820c12d16fd3fc63e691249f5f06e4a314bbd971204b40da896f12d2259c848884311fa42ac90083eb177a1b145bf4bbd874a2e2439387a30f0a19f4a5e846f04160d7c5de936d2cad2ef61d2835f0b3a04b40da878d0f161e14a5f838f009e08e4ab4803d0f9a13847b58109224a121c236802f159e026c5de49419282305261dc7c91875299e5338764972710345c94c3ba93e4c12617c611167d1a0635e8680975310349534b8d8532038414a412d836a2e34b2c812d0c4a06d43e48b8d175220bc3a686110c5e2cba615c13117b34ea443d4bc58856280a5d4c12d036a2e245c689851086185c16890ab07d6107c1d281f508a1280e3d1878d14052e360da8b890f820b5c5be4a039fe20e543f988b78c5611c22f0c6151651165630a8c2e88e31774168428d883e0e94228412d9ee60a3409687c116290b5ead586f8851b04b43c2828d05ae2f6458742d7836a2e2439387c90f461af48258989130e42444989588851b06d45c4812d05ae0b443e487852b220a345ec862108e220bcad58b1088e31d343a78bc4851b18440968bbb161104b60da87c917121f043c2828d116e04b45c9841d2b2255cc5d6822b0d7a1d2434f8fed130e1be45d7412d916e0a3409681b50f922e2439390ab283a25f44bd89750e921d0c3a690911e8220cc2048931036a2e243e187bd066a1e8c3c2957328ba431c9b68471171a56445d444718e4e1ae451c94bd0fe21fbc33e824b0bbe178423885950736230c47384911c3522de09681b50f922e2420788b7230e42aa500c5cb0a86199a45bc28d081e06d43e48b890f821e14573841d2b2255cc5bb822b0d7a1d2434f90111ff90a3609681b505ae0b443e48b890cd21f043c5874f04e210347fe89851ea2210c1e88173215622dca878f6b16521ca47b1828c916f2e240da812d0f9210343a78ffd130a210c8559514878b055c0f7904107350a363108b3a825b2e240da828d0bc2148c0da828d14021f045c482d705a24bec6158a03130e0f144858c53025a563a146ca010f822e240da82d705a24bec61587c90f861ef419a87a30f1a1e1445b8c3b051a0e945018989130e42444858faf2b220f145f08c532b1e15dc2d2812b090e0e3c1158983017202f4623875522621abc2b086b90a82416426e8c2e9f5f280c4c38931036a1f243e187c10f4653ec3f74c3b94021f045c481b505ae0b4497d8c2b0f1a1e1495383a5140626244c388b1127e242c7d78c75187608acab9838f083a04ac5f0958f04e2314c8b88627188d3ebe97d87c1171206d416b82d1185628049538a03130e242c1d287c90f1a1e14ac883c517c2314c138883720c2563a45bca010f822e240da82d705a24bec61585d1116e4a9c629861f18ba189c8da8c46940706d43e487c11ffa46dc3a48be12b2231d245bd2fb036a17443e087a3066a2e2416b82d118560a346298a010f9220cc1e2c985203a1f043138c4729fe187c62e428d8f921be438f8743241e52d495e8989078a093c7d780e9051a52dc46488b7061528063e08b89036a4bec61587c9066a1e8c5008a0326a2))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc58c84cd09fa324c47ec6bb166d120e6948715090e1c3405c85430a8223f43cd87150c122cbc3398b350ce22ccc33a84832822332c30886bd16764b7c59c48fd8e2a121c38680b90a8234a43c7879b11fa3494b3985c9165a33042d190cf265e34f2692d4951a5123de3cd871502e61824243870d0172150c2a08b2f0c161c54243870d0172150c2a088f70f361c540b986091a4a575459d4d258c262cba47bc79b0e2a05cc30484870e1a02e42a18541095e037438b879d0ab223dc42f942f285634941f583e7160a05dc5974d259a32349466a56839a8e4d6469c56818ce2171ab3fd46503f559f6a8a8d38acf719c433a8482aa2b19c433a84c92a294fd60af93f491fb013408788fcacf3132499b56778cbe06f407d90c982da07ea660d33700d2432447e810f198159d607981faace719c433a9410ace306dc0fd566fa466028a5d0c60f0c362e82b36c78f0f36013402885c8acd7133c2fb439f848a0e7aa9fc4472a7d59a626785fc98cb19c43398c64accf041c80753658ce219cc9b2537ba6f63e62a5bc107296d59960119282abeb012cafa4bfb8ce619d45fd566388e2179247ec6770cea00ec47e566184ae0b7c810565f92d21fba9cfc153273d596604180a2a77f0b8c9df565381ce079ab27c39f1796083ab1ec2af277558e604680ae845b0914116560d8d7a1aec5bd50058eca40145ce4d25887a3492840c78f0ce219cc3c49081100557d601e86770cea0254084802eaaf355e45594c05911607925f8cb0117872e141f78b16976b2ed46028bc317e1579665c8cbf0d3632eaac8d591159d575633886750f1243b42414d2babaa34aa901d203097e12f46995203a40634f2aeacd350d3633d2ae8cb850c2e2d9a995c357265557266a38d290cf633aaad2c1592105564658b83f117094f868dd95a5258d2f9607a93e11f312ed65da83f307e22f9299dd33b196125064a087f0ab17096c11e558989a61b92a9fc78f0f122012a8ac50508fd53fe3f68fd2a4530da41c549618f1e1e743398677071a258491454fb8e0a1e2441154df868a4a12a6ec0370496420aa5bc1d727594e263c49094a1ab03941e24c458e821d1462241bf8f1e1e6c3ce87950f1206fc0dd90d4a6e719c4339807700ea1b8a9acc7611a05447e3388677054a435e12e8222a1931c5433887050cea1324861c50f0905420640284d3211140de0879388a017134c3714fe3a6b233e2346c61f05a2185c30f86370c661efc3dd82d10afe1784270868d1ed534fe20e84548d1b0b4430b847105a204b49a087a30d1a150ca3c8bef1c3e34fc6ee8b850b1e2bfc59d8ab10e861f244939119017a068c58a8ad3082e3c8a5f7d3d91377133c2b8468d825a1e8c2f0873515fe2e1459d85090f921be42a7868d130e387476a8931068a1fca47cc26b2be918765bc8b830d7e2dfa215c0df050b05440f24259a05e43243408259050a0cac0a195450c3a402c21590370fce420440d88f907c61904223862b03ba033c03b89bb21ce04624ddc23921ae1f9cb1c8fe291f309640be861d219208e43f3832b0856420486b81430c5600bc7f182852a8a26ec47c85ff0e22430a142c61d0fce0cac2159081206e43240a1816f050a06040be8fe284b34324215903704b257441fd8bef223e18dc9b986432ad14dce3218bef223e2e125f7c9bb0f5e1ea434087b717dd447e21590c9206e0e54115863726e652dc88f955916f952de4dd8b7b26e610ac864903704b257441f58b810f9e1d24a4fc7212601418e2679062a6e72dcc215903721920964ae883eb13762dd45bb8743178b1c84a0e46a1a09640443504285885640dc0b3816f0c3a432412c87e7065642040a183e9178a04641428fe2a1f70b445b14fe38fce08e4a6f95e49eef3bdc76a828f1af12f169b98283047928e63fe8fc0937710ac1d790368c3b18dc4e2861d0c2227aa380c7032c1918767aa849f933e127c973899a893f1a042159037075e4b9c00b90c904b208f4321806d00d60104038863702861f9c1358a3907d63f8c38590fb13d63ddc30e94b7093e27cc4e289e313762744407874f0f92136c334872b0e022f1287dc3f3266528e6a4f8681085640dc1d792e7002e432412c823d0082050c0cb87e70b3a0fec97b870b0c3a3ddca5b8a39093e01ac01e803b0062004c01f8041019e01546e28e131ca63b2c78a8d711e3a035c0a48965049a12e487d54b78f1601b403885c90c5617faa4fc6370c5651a2a33c6590cae3cd2a31c4710fe53db69178f6ca8631f642ff53a980d201942fb46fd89ae1bf29c8c74d2c754d463a987dd2abd4bee03280690bf53e8e01f8fa2a43f00ac25045d3864a174a8dac3fb228929865308a5f005d461ea5f90fea2634ee47da5067881e46dc7a990009107053c441506180a250c2829c7190e164b525e7c325179d41169d186089f97093c7e5504182c24eda341c987117a262445390910e5609b418e83ed0f6a08348dd829506962e341a6868309720944857503f8ef2180a64fc1150319316e1f8826d081a31263a789809887100c8034c37883e58f246ac57b11aa46e41ea89850dee3ff2619d027186340444b84bfb898612922e7c3ff0b9d2fde3e88ffc8f0715dc3e8878297a30fac1f68caa979b19a4ae44847908e0f4a372c6730ce21b924c0c981179a1dd490f4bcd9ffa) (ReplayFast.packedGroup 6 0x2c1a44ac12f16160f9e3dc833d8c2e2c52097c12d15d604bc58a87b90f7e0f9c589412f825e2c5c3088623161104be0968aeb0f461e2c407812f16261ee43dd8b15161a1c9c3348b110e862254582861b0c222c0c584861f1ed62c1c9a087d10aee43a4980898712be0cdc19e83af1c1522560978b130f722c54137c61104dd21a636287430e4e1f244348976910f107c229486993125074908909126051236308861f161109be3108b08825f1f240968aeb135626bc3c6878510d22c1c2e88887161a1efc58a8611161218943108a9d160a16643a68989130e22c44798943121624c4892958f29c60e647ed848f091a04ac0978395072e2c3c1c6838f2a6210241158ad304de2c42443c523162121a60968aeb0c3e2c243088b150f7e0f9e5868b110d8a1f0c55c91bb125a42447a0896f1fb62c1c31486f9162d0d9e8d38b4e82f30d64237933a827f14ac65f405f8f1e1e6c02f85c8818f1c54382851080bf130c9a2405b82ca07ea029c05f06b2037c06c8d0300a64da463e8cdb2cc2324c6438179191a116c34d805b190251e464181050332031c09f849524f24d2209fc179191a16742d18c910cbe133c94e40c780a6037c02d8c8100be4da406c8c7d1a0659846438cdb192605e4646869b28f2320c0cc80c706b2116c02580d518fe04fc2d18c91099e21a209fd41b12c9016e06f80531a064da466d8c9301b231f4b308c8702f2323434d80c7009640dc02d40c786b219c4339803f150219ec642405b81be014c6418d0301b231f49b480d500b6447c02980df1a06036463e9661190e32141ac936919b6324c33d8179191a1a6c3388673027e322c0ce81d71749016e6419661190e336c64987170f3a32241f3805b018e322c09fc2e328f9031e33983c3033a2c3c54e869b018e32fc646405bacc2321c66d8c93009619cc62b8c8b078606744d68b0f153a403c34d813f17f63232029cd0301ce035438b879d0ce219dc3c4803b110e014c64d963919ca012c04696611a2633d402d889919920f9c44a8cff18ae0d9c6548d1f068e0f0c0ce81d71729226633b8671110e33948bd8ca927060a24a37489580a6340c64d966101aa1e3c3ce8393011a0b8c99b405b81ce014c33b8d030ce2221c6728c9b2cc233d40ff804b0076023480780ff2c72016c02e80d5112a2264437896d250232f24b6cd13007633fc6548347023d227644b88c50735014e06c8053194121a60c8896082f314b465f4053a8f2012c01d808d201e340cb308cdb0cee19c4443805301aa1e7466285312092033c160896d10d232fc09e80ff06b21c543cd8673196a32dc65c8cbb2bca07fc22d822f161e18240bc889c997f19cc33a916290d3340c04680d50a62033c1608cc5009600ec80780ff2cc2336c33b8671110e016c02e8cbf19f2339c67f8cad19ba047c434889b2869337665686770ce2221c67383471a1a111468a4c5783aa0b8c065417986b200e4338867303fe19ec41f817918ad336e2688d24998b33140cb9338998b023406a8cc50a62033a663c45b0921331633b8d030ce2221c046804b0076403cb30805d0582337443d8cdb1142331ca1a8cc499bb03fc02d813099b7340c17182c1011a02bcb3086770ce2221c02e887b11b6228466d8d2919ba50d46774cdb99da50d466d4d298786104a681c0e51a0533f6257884e99c312cc42743599a5252541ac4cd99ede428a47bc0ef277d120e9fb884886b334a4b3c8d290ce219d438283590e2a430a1acc4831a5254541ac80e701ca326c6998cfd2ce623dc2c98ca891ef54549dd91c32cc21c543cd86710ce657d430485c71a56332a1acc8f706b2336469e85931959336647b91e699972ddc3088b5286b34e049238358950719c433986c50d7e2a0a1acd38121ce23dc1ac8fe319950d6667083591a52545447b8483267a33647f1d2b3265d33fe026966699b334a4a8a92030906010433b86751a7a4c4c0ac804d020e3364017808d19393386694951511ee480c241933d00821e3c33886730cee19d43c4880719c24d84997804d020e332c017808d193a4d6466c82c1110e33fcad78fe2a6c34d849979313890634a43398cbf262641ec2ce8fe8a703519469450218f6a579a685c19b285d33c6024804719e133860ac81571a15336602184831a5219cc0cd935903ce0b04445889110be482428a8fcf19b2213c01b8ce5285e338266cc23f204233629acc19b2a9e51aa64dc0e719354cde0ed80caa627332c69a8cbf2a5e34be69e938d1a5d433e1279284985f30bc5a548f7ace634a2241c48319aa34a499b88f7038a328247bc6710cea23dc819967f262611fa47bd49519421e7407688f72ce6023491593bb01961884867818f07f24512867c30f219e1c3438b87052cfa4d645bd93430882111c17a82b706b24e029acd3591a8d4c4e38a870501f64c4a632cc6516c54cdeb3c8d288907120c6949337099219cc28a8fcf0cea19c4a089089292a479e3c7878910024cba844cd350a3234ba47ec14923cd120e2418d292cf234a43388675282202e438687152d02150469786710ce623f2241c0b91a521c3438a86710ce6121c24196732cf2150469a88fd966a23f45994d258ce219cc8444cc1896251c247bc7150e0a143cb3d44839a5223dc38a84870e1a02e42a185411a5219c438286730cea2ccc59a84830a1e)) (q (ReplayFast.packedGroup 6 0x1f1c7ec4a19933e26b4aed89e2940700ec01f829093f70d041a18dfe931f00c44f54951863a488234bc7b910491436201951088bb0d045ca430d8f724712018c99f006214343d789dd0e860c3418087210076010428990530a861da44a8884325de2e72186c9dd0a1a00c43d7830d130a210c5ce83eb08b90c364ee850d006228f4186964114190c362868031147a0a2c24f91b113f100c63d789dd0e4200c418687c10d2e28d45044697861a14344ee87210d2e0d2c4c784e10c2229024c7c50d0e7a4b5234bc7c109ed0d2e1f788e4861b0a2c18687c114310c3614589dd1436513c4be89430a1a00c450287210e8600ec020830d05fa1da42a18512861b1cf401d803f20a60ae2018c50d0f5e27743908743051600c41448a43131e286c1f8826d240226044be897b0812103c84888a7128622f449887c113f6286418e8a4b060e0c2434b8a27061a08348dd86c7069642741a646978516143400b803f00821cd434b95710d2628b435c87c914063f6c50f4a4b851600fc020876521961ae4aa58a26948714343d789dd0e421d0c01f804117460c043e08a331a3e52744be8a4312861cd4a608692947b00ec01f827907f24c62472c40d11c928d683690b2933f0a2c4cf492584f24df2472c27118911b461f889808a1b186c4da445da0a63d7a145c45d051628f428686d10c22283a368ca4b007600fc635450d91ca0a2c2868cc9124a1f1c3e887cf14ae29d453286d114ed249651e828b124a28f43978a3507e61ebc53d8cc8946b0a2c51e86111469292e5258a578c2228f2368c41d075e1b42525c28b1496186c51e49258c2229e2472c61714790a2e51e828b0076010430d86170b2e164c4e489b50a26197c79446d18bd259744024473875e202222ed08f0a190a2e4ee828b147a00ec01f899b04ea319c39e845d172200fc51e803b194209d4633871d07d61ebc2398b9c88bb00fc22e83bf007609d46338709199220b400a80130c3e18cc31b818b0675117622e8a57135911766948a3d05161174106861b0a1a2a1452a87bb0d2d117622e84f780da01ac0378071266511768ba89ac851734a46648a3d0e861cbc3d7850d0fd2203c01e803b006201046aa8e19195e0a4c147828b1c262e74702897d088a112449f89431292382c6fb86f308ba13dc125815701be19ec25c957511ca2384492884917ba1b42537cf7d1e82103c8584a3d947a27aa534c143071129164c489432c2528f628687b9193601b400a801900de01c48d1841d212a1b8c7078cbb0b724a24a55862f0bed285e09683b91005284e50b8c9b14211a5e01f80410e6a1a5a505c03b0082282c50985130a86584a379c7430ec9163601f804119c911ce664897d12ea250c7a0904b08e616343a196412c9a28342048275209d1636ae58a1288e73324534964115190c36239893104da1f24407831d041a432c1cc858d171a0c32286ccc90a1a25d47a0904b0a1a25d47a086f28a1b349451e872f0a1a1e9440f83eb29ce324468f46f3999214343e4880f0df220bc419939114de2a34379840914be1ae43f2823b1a1a24a4ab98a4514d62fd451d4a6fa4c22a3251eca3d14af33bc4cd4a3d9a4a28f41f58ca1141232448364a3d9992349428687a50f9228f452b8743293d295e01d803f142609d41878cdd14a928f630d8d248a1b349401d803f0a1a285413a830f05721cf430d8a568a1b349439787af1992203c01d8041083a28f440f897d12ea250c7a0904b1522498435c8b7b0e8659044bb904f0ec629bc3bb82690e161c642a18929203e143453184d714ad28f61f583f3192228f2635c27518d534a601e803f1bfd34964f589e31936274466482d713b9347e7ac881f07e228ca68ac04521f9344e01d80411afa3cac27d8f369a1b09fc806832b125208ec3f294931f15340e3a6930095031afc5404cf987e650724a0c7a5068e0d144a04cf58cd241fa677c3f9194133b674783471d39339e7348da71c6d33963dd915899bb1cf415c4cc9a34a27ca662c48f1fbd32fe1498a06948f290c64d8a46997b1f2c35f905c914719a480f88a3219532de01f80410e6a32da65dd26104761ffc1c44cb9a3760fb4af94cb7ab261a4c3dd86e6996b1f9c0968323108932a623a8f4899430c3ca884c9b8f7e589a3e0c323074a1f02649c40f063a0fbc89e4c91825a0c8cadb4c8d809e01343cf87910725322ea1c851920ed322607795be990703c46414c8784b6131c35386e2990b01f424b823c9907130c296856c990300cc021935298ff0b241854c7d83524e4a5dcc0dd286525b68f9812d27bd226612b8443071122560cc814b269d1a365dc81e487cf093c86a412f825e2c2c3468b0707ce2c14319896c8d1b04bc58585cd11322c5c58888951626148c3468b0c97f71854581468d825e31f458543e7962204bc5858899162e225458983e7160e17542918c7e87cf04bc58583e717f63204587812f1616226458b87a30f1a1f249c88989130e23cc49887f30fde0e5435c92612bae2b4c54e8b110a9e148c8b48b0d0d1a2c22640c12f1616226458b87a30f9e22545899391130e24c43f786bd18ff2c3463ec7bf06792fee0978b0b17f60f9e1f38b1297f704bc2384b95868a384244cc12f161622644b6c60b1611226631c8b05025e2254589847116222c2c30b8b150f7e2c3431a96250f9a) (q (ReplayFast.packedGroup 6 0x567c82348b9848622e463f49dd9af213fc79349d18c2e27324e4c15902ae1fca4e2c7c925d616624dac37d0f4126b629f85370e3526960ec8144913f0b1c121889e86cb04b41b2416182c24e8c922499b9e5e14fc954496d80264ff24a0d44716c902a606f80a8927b40cc2fe48a38066120a248c0d926b1002e43288e90182002c24847c1896a00e4073815710911a4e0e0943c8cf700cc06b88408b0305a426585ff0bee1ff43fc87ff285a0d4493d85810d21163606f80e71af10ec61d892188a3f520405882ad012114363f385c90286193227bc7cd0e8a123c35f869d127a1472164c38923320e32161c7450a9e1afc65e92d90ed50a2e06f940083d705a44b640718e3e1f342ea962280df1f342ea930480db1d144a188f30a9207aa035c72504d60c0414a404181e2496a01fc73d04f602ac15c403d829e04ca01dc7d7161d00c613f82f480331cec15a82bb0406089200bc01300fe0644132880280271f0400940158a1a377a009c2c3006213dc036828b007a00fc00a803b207601c400b806b002628c450e8a290e42006451687cb1c42250476c4017807e010434a94a10d25004e038801700de0a2c018803b207608f4286801280e300c401d903b002e010403780710dc61b9c16494af0e0655c2286cf25059a3ba2035c031007640ec00a82c3114601ac00c8a910d762a2200cc03b003200c2035ca510d762932009c03b002601ac145899b019e373c00b806f051600c401d903b047a004c035899b019e13dc01e803f1b6e36c46c282c7068e0d146dd8dc3088a36fa162c0bd0816373a01dc421006100560188421002a147c542803125da14345bd82c314aa006601d80410e0252ba00ac03113360b149768a8d00de147c03886e30032128c00b8013002a29841458a2b00d6033c314863114d627fc24780bd1ba90b164cd806b00e215c4162451f85862954018806f00e24bb465b42c5808200ec161851314a90b0e4cd82c314be01ac03884f10ada00c403792ed14ba0b1428f8a630dce1afc689451f80624bb4164801700821f54b219570859300fc020806f00e2163439b86e70d250b164cd82c314ba297c035807109e215b403786e314b61aec68942c380d601c44cd84f10ada0a2c01d803f00de0b0c5158549058a0c647bb8a04858b0a2c1618a2b0a921d140368a310e5a135c0358071133613c42b6803109ee005c01f806f0a3e0b144be88f3128614743b184870d720b24acb823d14521a6c75e451f80823c9a162c72d0f62207c27f82c485930a2c01f80410d7219ecaae42c393ba0b0c03689ea85871524391806b00e2266c278856d09ee00f401f8041101a1ec4161881f058a13fc76883471c2d0b1601e803b007e354c1a38d6285871524391875109ae01ac038899b09e215b401880130516033c27b801700de25f44ba88f312861da43b186b9058a147c64c848722fe565c161823d1b690b162a48723007a00fc16582c5059245fc6798d1d194e338c1b883451a11267e18094b0933722cc018498f8e425712459c6450c5a18e431f8bc8893f1f84216909285274b1c1068f7d1fb101b60368c9109ee01b40188c9b051601ac0098017007e01040378071093e0a4c7658f150fc21084374903b1e2620ec78e823d0eb219ec76f80cf144e0b346e242938526127c036803119360a2c035803b0026005c01f806f00e20d1c6b287e108421ba481d883b1d9e3b6411e87030e261d6475f937d019e091c18c8db31d860b2c0418a0311650a4e24f806d0062326c01e803b007e010403780711c3237fc6aa8e1305261f8421086e91076388438187130cf64df450849258fc24b3224fc49f006123367778d6d05263b0a036c40100d9228e2868a8090630cac1c947c78f6a463a036c03100da127e21080310f72326c037807120761b8c84a406d8806127c64d806d007e01c42ff89d113c627244d2899b0bba083476b4031806227ca37ac12d2595127e01889f3093e183c31189c48a1b1b1435e8a8c893f26d439c80410076144438890ed0f0a4b3222ec72b114500c64c7845d061a00c44f1445d9336267c3e0849f0a1a263c22e826b0e56083450187c68a1b28ec1808a06893f1f044d2806b051601bc18c8031007a00fc24f8a151d8638141a283af1dd5127e4c7845d00d60a2c0378319007e3c3a22ecc9b13a100c64c7845d07f600c439d8924806300c44c7845d07f601bc0388c9b0fd21ba43e487c1133e1d3c145806b063227744e8803b007e1e9c38f86c51d824b6c6b58eed068232fa018c9dd131e0bf4286845d07f601bc0388c9b0fd21ba43e0899f00620a2c1808a13140e19a438f86c525ee477420a826902e620c420889f9093e06145068a0f0dea3efc26c894f141520c636287a70f9200fc02094b5119a0d04766445d80de01c44c78c9b0fd21ba43e487c1133e00c401e803f13ba117417e83010a1a284c5048a070f4e1b14206895129660d041a18dfc88bb263c64d87c11062100c4e8806f00e2263c64d87e90dd21f244cf874f007a1e9c38f86c5254e1d9496d840d12a628cc48a845d0cfd20c64cf8031051601ac03783191062284c5d48a08906301bc038898f19361fa4374899f006220c45238a37081a4aba418c03f0d8a4a9c760840d041a28ca3e3c03f1d960fec64d899f0e9e27444d68a19081a0c7441889510f72) (ReplayFast.packedGroup 6 0x41644968f4117ed3fbe3dc8f5d0802208c39c962c9fbf468c1d787db222217bc2fb81630f72425420e8fde9fc7468c1d787db222217bc2fb816302da1ee484a80791f060c3420f909706323f7e8918cba9edf46ec34e86b91ede2c3a7ecc75d24dd3e6e2f98bb9123d34367ae8d0d1f36448c5b54f9b8f6e3f6418e88130bde3d741f5830d0f7219a45bf8ac9168e1f6c39591090aee3e6a7eccf5d07f62c427dfc7b30f6e2bda7d6c6691f593ec633587d30b9a15dc484c48f12ba24247ef4fad90a244227cdc7d110a13e3e17e928a8d6f14ac29786b69f1b2b4c5888ab911f22c327c5c1f102e13d8e077807e9da72a9c768cb0b02ee2d3a760c68b1da53af638188229d3b03b40778454920b013402783888bdf3d7420092df120a2bb430a85ee97f7183c5a849058bde185448292df1d8124ae7ae8401061a08a476983bb211924162f792df1eba0fec5fd468f8d724b222f7cf5d07f617bcb248b0a8bdf59247ae840115ea24ac5b0872504da4b7c3ec8f5d08020fac18687b9139a2c7c7c589050e661a3c75e8b5f0cd6468c1d790950c6a17bc36e8b671d3a2a9c319840f1ec62cc2482cb1f063a1f643dc8b5d120a083423a8933072a42343198ed30ad23cfc7684f8b963e183c5a74f7f9ea659327bbc04f04b601fa74ec07f03e61f640a1841f212e2ee4164492b861a448c56287b9212a592435c8ac91586182c56090ed0c6a3a74567905912564b227b7c7d721190a4e18e83ed05253db60e984508ac7074c32545618ac6158403f4f618aa6151c59b4f3f96c22c7c2a48b309e7b1ecc33f4f2987724adc1af81eb22f93b0618e8ec092671f1c4998f489dff2b141f68af69ddb153c5774ecd80ee01f418c4ec99cf23a243b08e8c9d833a743dc909522461ee4411871d164a1ae43ed826d07da1fa4590820d14a23f648dd8a5b141e0c1c1848f7d126e054c1e988a907420a649fb88c480771c941068fd90d3a00ea75ec3af1a3930968918c249d3b0c3455d4e8f80fa01e42fb42eb85d6434438d4e379c6e10342078a989c6f2acc2058ae89c2f0c74a654e11878e257a65dc3891976096c3714dd5a6da3752706cec91dfe0d147064dd5a4c614d46ea4327864e088a3b9d1210d7e1dcc7cd4dfd849e420a6eac32307520d9234ec6bb2375167e3e68fed1262468434e859f0fdd373e3d494629b871e9c48a89310cfe1fc4105839506c128eea7b898888531d5c13f84290476403451d94cf012a0bea6dfc07b22c1099e130826706c92a4eaaf8a929b770c7467a427d847609f26dbc52b0c8d2fae3d987b717d52f7e3a4874317bd36d606f88949b63040ca6f489f913e4f226d3c1012709361601980e1109d13d6391894309ea25226b5c14f0bca244401e4d6381c65002486c3ef1219354e3a1900929722622699c105034a05ea695c6710f761e82694c32306c134960b49406893716dc0e094be84fb1d54902849b019210cc17d828104fa315c017813d2a89347e20691e29a3b1f5c36987bb1005344e261852d25c534362008afa9a132b2c57e92c7162533fe0ad93aa843308648114cfd84aa555a679c30114a1031621981431c1e08ec3ab91d3093a315c062956299df07cc0f8807e99cb0c04a754ce3902258ba66ec0fd207a446c2b84c998f623262664c7d51009331e6ab8d7b0b4635da660c08f031532fe264856c99730ccc2744cb79e2240448744ca781ea0c62650c6b92129243e1de83bb121e233c3334c9b8ffe115a64cc037006a0fbcaf84c91883e1132478c343250914763e9848f0e96136c2bd88f10a39004e0098cfe9913004c83141bf802606fa63fc01320c131ae0098f6c98cf004cad44479802611e262bc013245d31260098f7e985b004caa34bff80264362467c013119d2fd600994428323004c0c84bd780263e325dec01320b52eee0098f609773004c879490f8026243a5d4c01320e12e8e00990c4972b004c8434a91802641ca4adc01312b52a360098f3c84ef004c13b4a8980263cfa274c01309d12a1600990169503004c7d8402f802600ba03fc01300fd29e60098f8e84f7206c40c818e84f30aec13d8279031529de6b8828f1d9529d67f78b9c94e31d6c3a9823c94d746945de4a658026133c82b4a63a14206ac0d18e4094c305340984a1b825a286a4f9c04913e524f60b6893c912b041444a4a5f8092330246ac7d111a92976ab48b8494b71cac8104581a92a16023cbc79703d5295e40d915494ab010c5dc4a5184da32e2526c15f2ce1292e0af94288d631c4435845e18c2e178245dc3ed1175047e0a4811e948f040c9c24a43895a331a520c0ef18ad28f616f8c88947710a46864a37848250d23dec7e10f7928d61918bba946710945384a3181ae58da08cc32f023128b6096915e945704b48a84a29825a481a1b0c12d06c10d8e09683628f8b04b43e24a2783724c423c3c12d24990d463c387890f161e141a84a1f825a445250ec27529a9286e191936e943351547d64a158e2254d2509c7e5298d28464078bfe941f1ed485348bb8f6a22ea506c7092b75282e4088bd694131e9c9584a078f9252ca502cc2d06b1280e00984d304ca41ca08fc101023d27fe232941093f304b49d749f381ce33f24f5c3f3160124364218f51063a4a8437883cc8b5715ec2d5918b11e62432089c3930716044ca6249e38026)))) (q (q (ReplayFast.packedGroup 6 0x1b1c36686c118d915562aa854f13fa410a6b4d37f0c8a4d7a673cd6919cd2eae3628baa9c531c2c86346c38dbe393c3618e9e85931f841644e23811630126cfc5310ae136666cf819f1c51362e07384bd2105339e6738d8b1b3206ac711508780ce315a6a5c1511a9522be0a588af03c939c66d88e70a10b020c0cf8fc9017e223418093348187010c0418033109a030c42c830101453a4623384a08cf70d1447d40c38cf6217c0614e4f8496094c7494e45809e095c03f4e439c8a390c1a38e4e99db33b41a183451d2139161a183451c8941666de8e79034a39327b1ce9b1b7a067c7264d819d3606647264a6394c63744755819f1cb135fe6bf8d809e63038c06b8dda9cff094c82c4e2d9c5a068473f4e9981c6039c6b0476d8eda2d8a71acf9310761c0c4cd4c6181ce31826c7c15302a2052471a46c38d9e1b243618c6c9b13012c7b14d83809e01fa6bfcd83033606646bf4d839bc606946c1422d83fe08b26b4cd8b1b1e068c0d08d889ab7356c79b84b31e59356e25e84af1e6135366a680df01ce35a26a6cd5b01c63a623b5c76b1b4a035c6ad4d499a9a421407180dd1a9142166ae80d71b55353606f80e701b2353283fce731b5e0694720507d9c6239846cb8d0b1cb9285e3ed8a169bcb376c0cf8e609a97055c0a58de498c303646ed476d8d7e31823b5c0df01b2352a375c76d0dd61daa83bc6591ded401639087a5200937ae3ab955e9bc33a2475a81991cc136066c08deb033e3782839c6591e6d38ae0cf8e2a9e67196432b8f32913f052c44f4d938086364a838c0db01c23522836d66f27e5418e0808134a0b7039482d50619cca067c6ef489f8342227a602c0c110be301282dc0db1b5d33860248ce0a0b312fc9b5505781ee15ca3e0c86b0f81414e006822c9ee31cdc3dd8f70a06f05b4a03502190e6428a80bc4b52109404640b88190c95219e28c942f10ce290a2a3c0e31082213442f885927e6151c052500f820e4a0a4dacf85025a26d21aac12d06aa1e82804c2a72a093b7676e82431dd53b161a183471d8902fe0f2907d017d3fbe38d86072a0d3f8ea778f990e6a02427efc15729b939a60b18c7e9c4f094cab74d9d82922f648514bff86562ffa604cb7b0aa6153c6044cb9882e451452b931d1971294636293e0941f0c741f68a512bde283a6c7ce271cd2067c6ce4d8b9b1e06a40ce81a71b15363e673819b0332363a4dac5b1136935d60a7903093bb277427e84f91ae93eb60e3883a9f3736f428c8ef494ef092c1278ec2919b2334148c29114ed3e3e21b843503820b227c6c5f11f3529ce0c98a73005d3dbe4d883f113dd0ff61fe90069d8f05ac07d896c9ccf09d471bc6710e6e1c6a368c26d0da1316e3978c5a8bcb053c2d185e49913012c64442e59e5e193c17282e31075002600480a29bf713249394d9b840608826b5c105097611c46b54d0d84a600d40a9827299eb1c543868540827b008c09e80ca99c71464a1588670925026e04a809b05ed32ee01a936697a71a2c9f293cc843b141407b84c902ca508ca40936300fe009c10e933091c712d44718558933f03f4268856c920f08047e6804f099a1a2c29a9601150a4f523dcd29125e917be0b685f6876320348b7434f80f2540a186cd9b1cce067c712403b8076108401d94af0e0658ca149c42108a900ee65d8d0d075e17bc7ae83fb061a1ee401d834f22460ec455f8b430e4a1f6c7f18fdf1c6e0a4a1d8c3b1224632ec1868f5d07f617bc1d78d0d069e0c744098577133e1f6c483499f8fa22b14b208cf5130d241e1d887d10aee448c1868f5d07f617bc1d78d0d197600ec1a787b707d61ee43928fad12a23f7c56f43b1a2460c347ae83fb0bde0ebc6868cbb00760d3c3db87b9159e2d345b887250aee0ec45bc87d7100a423488882930bee1ae4204816d14a20bf422a43b18cd20c7440987d329e21a721a7cb1715722c1cb20898921223dbc495403b997634342f78f5d07f60fac18687b9069e2c5c55c8b07120e2c3c335803b0636468c84a85f10d72448c3718f8d046a10741d8403b8fa215dc40787b90f6e2144496803b1257448c58649079eba0fec1a78b170bde2c1c3e88577101e1ee48768b03061a2ae465d87b71a1a0ebc20088150ce61f5c68e88051f8e24ac58695950cd208347b784751bf63b1c969892c869f1ee48768cbb0f6e34341d785ef061a204c18e834f159e2afc55d85770fa2267c56387d71a3a423456286b9120d267e3e885770cd62144496912317a62b1226cc20d219642948c6434f84da32ec18e88130f7243b43db8d0d0bde3d741f5882322461c2c26c8b2b169a2dc423a85770cd23d2449689371efa214445492c70fa6267c865840916f23e3c1a744d9a24609b468687251976204c3dc90ed0bde1d0c6718b43163619a4106918d125a3df480f92c709ae13642078b2d167e18ec5514ce39a1a1d0c891872519760c743dc90ed0f6e3d741f585770fa2468c3ed90951f5a2c844ea8ce30cd62da436c8b951fde566c4c28ffc9fdf07e41d78409081a1154189834e99c709b440988531422338c599862116a13eb618e88131f5932ee7ae8401160234343a18fef0f720ebc3ed9111234617bc7ae840107f6205441191230e0a1ce484a87db15ea17cc5769009135210747cd8cbb1fa20512804c6b915d62bc45688af7081a) (q (ReplayFast.packedGroup 6 0x188c37a92df17911bd62f985f10cc218c41d784212356115484086f4979348ac5e44d7f81a2088c32f8513099618b431884df1afe423473b80cd1b29137e28987392246143c26f84809b2b17ec0b182230cc218c43118bc89aff034411186310cbe144c2378359099635fc9d68df100561eec2404d7f8446034432f92df0a26132c31686310cc242343118f9501a62f266c68857956210de3088aa48447088c7c189bb0c7219145e44293a9da20ea111c5f5075e10dc8f880d110ae088c2fa8f951f063a3c40b829321020c6439e82ab053a4364228485789c2459a151c73d05461c6a41cc8570515088e2fa8f83275203441118a790996144a111c43723e217d474782231f2a1f547c180d1102e0a4c840831903d61cf44cd90d10c7213848798ce71b2a35fc41c843b2c023ca474f8c731c86067c0cc8da2a1e717d401d8e4ea1a3192426e8d5c852710dc8f882929ad33dac289958d0b0a132c8ab44378bea1f54068843721a235a421385f50faa20ec879903729d941168228efca1e717d43ea883b03ba058c2fb84cb29d9434606884350bea1f54747903b10764a1c26590d10bed41c640b928f1ad20b8c7c7476b8ed6039483850df919a2a5a164d03b0591435639e82baa1a3058c0b782c8a18b052c0ab8e50a14f399472687611cc1411676d869b1de938ee3b08f249c573ddc1c44d9d868a36726d0c2a72aa5365671d8d95033638aa6cacda1033236525d3c3af08420b22111c7d5275a00a408883af0842429a068c22301a23e4441494a31eba1cec3488e77174e109418c40d19b4a43147c185f50faa43441118f5d21aa3aa42108639208a20ec3ad80d0a1b320e438d50d5979243162fa90d104464312868c6610bea47c401d863d21813a266ed8e89034a3982862c427235542861718f2e802f03d400b4ea995622a7c30c8aa685cb3a0476481991bc236043b08e648447172c172822302d242842fa85fb0c4618b43188661226a52fc09180232092431479f4e3fa18e39cc72081a71d5537ce6f98ea91c7e069c7394d799ada35f43b08d788593469416449018f1e2402863d0c71d06068471850c7833a44b2853ca6b071536466c98f368d87429c702422385ca42842fa86911cee188c31686310cc2431c89191bd1cda36448248f2f219a0b8c01280230eb6464c81d94d90446364c22286c29b230b942fa86612142431c89186310c4656547368d9102c617ec8d287c31d9936466bf85971b21431e1728da50be91bd602693a31752472437a8406a18b10ec67350b38a6e44c2850c2e50bea188c86082e522462e9e8598691237a17d43308e810c6218b43118e770b9639b45d393ad147e469409e95971b26437a5d3ce81174e363485080d105da545a850cec921423cfa5d3cba71d01430e3309266a167133c32f8dbf0bf9429e71087611c3942960cd8dd0a14306646c98e649e7f2a8479f8aa5154614745554ba79d922e9c6f9819d0ec23c826d4c7052c6643021abc12d06ae200a6ccc24f20850b9601d82e49b2336a46cc819b0332364283fce050b2e3bca736caa50c1e2a7a6c6d07f1b1a368c0cf8e3085cb0b946d2c62321810b966d28e6d05c93eb626785729f1f19cc338900b2d050b966d286490faa3e3c7d6803b05ca192421d8e4f208b20ec673871102c641127d6cda50c923e3c8238f830faa3e4c01d80d11b3e15a47d687fb1be237847274fad9d023b246ed819b1c9d3e3e3ea85ef09a610f4223880310761e2c38886089b4b1f5421b863d0c623a3c7c18da50632100c6074da59b4a425a719cd791cc242146ed4da58c621f547d687531d1e111c7c74d8d833606646cb430d861a36940cd81991b1936966d281a51c653e8607780169cdb18e45e44e3b9c7636ac0d28e6c9b03360473c46d98db201fa740cfa11d351b0e6f986c29caf0b7c1c4435386a644ea1adc12506b6008c7cc80c69be737cc74081991cad42765558aa31542514c55740b3811e02ca847d4951dd94236289802709c647ba7b0d2611b253cfe5508549153d3bb638287150a110c9e19383629d3f3bb457a4327864e0d7a749c32306c538a6990913b0715352eacb8d4b227238a25facbf506c531b60228c6c9d23132c231469180fa1a4273bc07700e617ea738c4d30dce1a4603c85fa88cb132c232869094e308045384e4f954e392e30b8ab09be3058c6f84e2f80fa49d2712caf516ca0fbc5854df597022c4c1f78afc9be706740d08e2e835f02ac05681ae9873009411246c39bea1b0c7498e711d3d305e14e82ad0e35301e6038c39180e152460b4df1902e05143f092909bdf06bc0584de38e1245aa5f3c70317cd363e3d5895d2cbd307e36286bf183d352e89a8d8e9757352c5d54d9f9e7e3d842a78b189b274d5499642b1898a129a14fc29f0561363e40b95172b2e3a447de4d5d8e7a143a676c203044d311638f87a7255a4c122a0c743188913a62748540971710b48f04b87970e0fbc5c54c0998122d8a639cced1bde37c41a08df298df31cca7c8c6e9aa31ec45ce4d4d82ae4fba5d2d21d04ba0a9489d87a089df2e942774c6d8092364a3b5c0d51b3e1daa5d5cd8f1bc605346f84ba7974e06740cc8e4a974f39dc0d08e24974b03946a644ef9a9a03a40708d5c832b065427749fd806a00dc0198d50832b009c0ca46c797562e9c35f8ba48d83) (ReplayFast.packedGroup 6 0x37846cf8bc98c66303a2f6d1bd0bda1b7a3fdc6df237a49942f6c25b20490f5e01d81ac85470a8c01d81ad21510a8e21e803b007e1f642f6836b210a3cb440c857f03d62f243fd92990fee0f5ca2c908d07b60a8c6a5508d90323dac6c6928f1d212f2621e8439007e1f642f6836b10061b0c3dd908d07b251642408597179142362db82e4a10b00ec1b58e4e9917315c1c64a758e8629d2089c79f0225070e2578c8a837f070c0df4c238646308a6f2c8112b0d179625885e499cb1c946724d2d8e42588244cc3ab113123d63e988f48483090469641cf839e3792717c0f31c5d418e0a4906297a70594b3a4a7184c22f4a3cbc7910f2d095612a8a70a0e71d1ca8d48b9808e22e2451c0df1145322e0718c8a99271ec464948698f5621a2633c24b2c9d30b640c8c2c98831f8c6334c1d9882152460e42a3903235a484682a2807f17b401f90730ad249c488850738c663cb201fc03b007e40a631994689f330f6422a4a39a3e60ffc9bd403f8bda15a49388f2d0afe13847b58a39007d35fe74b8e49033e36e251cc81929a20f6451c8d7e807f2064270803b06d651647cc8fc1075e15fc7b588190fb2045c0c5945900761384401803f0646101a01fc73d007e49042884f99825a1eec203937129753b562078ed4867b0cf45854f7f8c2e2a9a796c03b28d138ee71d8f2087b71e8408b83da9d23182474886f48547045c868818a812302441514ed59efe0f3a6f7caa50c162a9a234c5ad1ed619321b5c469265611a4223846902de065c1b594890bfe4d7425584cf0d863a0401a815121f6138e32c907720e63cb4072825109c50dae234836b009617b453c80eb01e240a21b5c469088e3e64842836b08d205bc2ff84cb27b23b54047923d287e37bc27090fc86d742147cc846906d618dc3ff968328d2496440a8a3886d711a43ff96830c6e3874a34881506d628e2842cf9908d205bc86c94890bfe132c84250d99f3211a4814c63720513b5676a8468a0531ffca3484df21093e66234816f099e17fc88492df0c8215a276ac4391c3907560ea845489c701248214469a21253ec40a8ed500764f64234816d0bfe100c26784cb22963e648f694ed09c61ce438d44699daa40a4234864126bd40a601d90f30c6e065c70e90290c1643ea76aced50c6e303c86c840123e53b5676a90d90c6e144c2659469102a05a42ff87d903d64446a4a80c6a1b34364884c63728d1436676a912309be00eca959085a10a2f2276ac6410c6e43645f74e1d8b6e07726cece1d1daa3c246ce8e60a1fb1f0ca3448579b26215c75d50f3837a074c22a50e58396115286cc56925be51a24ddc0f11375434640d91889e57000c9a44bc99e562f247794d33811634ca861cdaf246a3582857c6592ca50a8e1518f98a13b1e643ce81ea89bf448c26584df2b29421e3ae95d328ed42162cb86c28cff547c33f4c23a10e44ea60fcc1f184541c6915937f27d24eec26e95dca0073ffc80186f2a0c31c0c38582f486972d94390834aa053107c5524f7b9ef6452c1f445a98fa220bc81485a89c6f097471b4f27806a42ba75fd29f0ed139c638f872515890d2e5b38add16ca2c2c1a58af49c6f0c9c1144c29841601aa611cc29184538be9a592829be30ee422b4c61a51e3a7a49ec78d071d245e59d8611165d240606e80e91b79215e6ef8e65210a35f23eac0e101c63bda374c7210e462ca2344c24b048a3afa20dcf8313750a860a8814b1bd106560a881571c150636267851281a3245c75140b381a2205c374893d01660744a3c922b0c7218b4717928f20e22402059c0d10dd2063449e8e77016650fc3ea8e71207617d4311915d0ea61a448de84d30dca205c42b8c610542063c08a841b24bd02ce0c686e91ce21d4c81d8691237a17d431686231cee03443ea893d011e205c0598689053a38dc21681948d130634a0780d10dd21f54738903b0bea188c8ae84d32186115a150c7370fba1d4c40b82a10d1210b47f748578e7a28623eac1d30c6240ec93b43fd83a6114a0c6c0d1127a06343748e77287d06366f887d50cbe19843118f2701a224f404793dd031e06341fe811510ae106eb1a841b22a5215e74f88569f67536c630c73d1f66063a49ec0d1127a07443ea862d18c13cfe8d2823c927b1f5479380d10c46405432f8df10a264dc43ea8f2701a2188c0c786e9127a4f74891841b14c6215a794d0611d753c9e37486310be937c66f880d10faa188c318818e927b06f4330893c9c8739340d08ef09be310b43ea863101a2188c330862d27ba172c81d8c6114c63cfa630d1a5220d1f562fa86e981a21ba431186310faa063a5c5cd5b18c2420a3eac0d11be2023c374865f0c62188c3ea881717161ff4721908f29ad3a7e74090611ec61d841114b8b81a24f743ea8b8a9c87034437486231be24ad48eb90c09be31ba432f8df10e0658cc9358da49be31ba406886310c464394a574de585da441a6cac0d901be353a6bfd67708a930e639b8c389a97544c37ac9dd0bc22c7a198c331005d1ba674792ed01a24f745d343db811e0f6c0c542939d52367c111cde51d69034637a80d10446188c31686310cc2197c6bf8e770d2248ac37484210526339a374c691213a215c89a873922461ba46a54293a75a058c9f187e109960a4a5e4c7611e4d1bd606882231afe4b7c31686310cc2))) (q (ReplayFast.packedGroup 6 0x3a7627084e70ad10a1e50c9455050d3a469a08f8a8abb15742284cdd99ba15a273fc52f0c9d39b6a8694552bb2043c645455d8aba224a72ccafb16fa0fbc588455d83a620642f0873d08ae193c2978a1901fa0c542ae810f021205c49f14a45948a593271ac23b07112fb65f686550cae3a92711c089010e25226f9c12d24a12ed67998eb30caa3ada359c451081203f417e854317ae2ea47228bb910121acc3b68e231be62ed2719c739090214426f9cbdf1be626244a186eb0ed21c846374e2396e62dec77386572209301606c8c049c3b056c73f4df397be20d26f7cecd24e537b620894e715c136ee1d28a1a9b3b074c6c8c3a5089935e6810888a9ad34e3c6a5c40f08222b4a698cb8515ce2c545588aff0f920c748334ce3883e1142647d17d0f263d9a63bc3a517e911b626484c308d90a1e143871a97db3c7c32c8ea6875b0eb41d5807e97830fc41f98aea97272e4c5e08b98978f12bc9d54bc188222f1a5c9c40f17252eb65878bc1175a2fb42da8c7698db1f2495187f098cb1e9c3f84c639a82195c66a456f8e8615bc3014c618cd2204c18e94f11e9130760c28a889833204c6dd4c0da30e0c8c1d491970fb657da604c74d0f5e4c02603c251109d28e679186571d55224ea338eb90caa3ad2365c2150d95202e06c8e228edb3c6c32b8ea28d832dec57d8ac916fe16d458845958c2e1652343c60b16ad13fe1ac84ff09f2323a2dac40f0b6917b60a18433071116d69638f5323b116b607885708a171cbc1368846831b132c0c644e3846a0e2226fcc6308ea3062234d0550a150a8e30b8b7c8527203c3e79117209509360128fe680a700fc02981ed8c2e2d82029c03b16fa00fe01f81ed223e19c4339844508924204afe86c105260d6401c86710ce616746758d0f19aa57f469c824d02ae014c3b685530b5a0a8a149d081099e17fc0b1896083db11a40f68687007e112421d840300760fec14993d90eba18cc89185ed237e16dc320818f09be364c6f98e6c89bf205426e87390122137a234c1ed0b6a11a401f840300763e4c149446983da16cc2db8687007e112421d84030076448c149952b2322138cb1a94ef2776077423444e3a24654ac2e584df1b2230242718523180d1f7e86693b88cf750e49198a308aab012c7d044e3901630742a78c0c85431c8447241eda05207b2149cecd069e17fa0f6c03f087611140f68e9d0542442487c90cd067651a20f6c03f03da112434384e30b6e0a4a271c1ed0c6e303a186c0d9112907b601f843b088a07b474e82a121ee442423442a1902e1f7c3218e3483db13c401f843b0892111434385b70b6a16cc15088170c863e4c41d830d24d603d4155831904ba07ac2ce81ec861b1c4438196350a1d07b66738c6d17560c3407a8319047e099433d8d9d1ab6039c0f6855511250c366a484e306190a862d985b709e200fc21d8449088a1a1c2ce8a63054258d46a4939d14710a866308de10c9907b6895854f0aa20a840f64c618b6e00fc21d8449032e07749ce803f08921a1cb1a8d490b6616dc27884450b3a28e65d58a3909c6430a51ccd4909c644aa343c03f099e2a543438a3907f61904319818e97df1e341c54687807e133c54a843b089249cc26e851509e203f45f78a39102a448c96f8f2d0e721f0c8df85ff069e1d749dc80911c3a339c3434bef807e133c939816314724b7c2ff4a39807e133c8148a949017154c60e42c790160b1c1658db8937712bc671483d907a26ec0d381a91b2d26ee6d181ab1c6120f66e88e59034a3a0a150c2a110be21cc83e813312ca04146f6483988b612b424a44e389c607921a9c261055e0d4a271c88b111a21cc83a88392872138c6cb48399aaa25946ab430d9bee3584739830d1c8119ee6fb8ea11c8219ec74a46c7999e066466146878d8e1a1a3fdc873111610aa37ac965001621e22d6c0491092018447088ed0b591a1e6be92351bbd16b622d883d0929138e445888d10e641d4780813287b7052c0f2436b820a1a34099430d92ca41a4a0041af90723f2201fc1af007e5a0c9b9835908de3bb4a7d8c0f208e48f437a403f835e00fca7d86710ce657f4632861718dd0a8e2d98d30835f0a8c18681af09a6507a0d7c5b50b5a1fec18684d305460dac27189bb04f60f6c9ec952b247a50fc34383f9035e181c0c749bb86d60c3426987fb09c60a8c2db85ad2a56448c4dd8f6b28d1138e2db859d01ee49c482b850709c6145431984dd0a5e3ecc0488ccf19ae330c90b8ca29377352c75447fb8b6e1fec18682a306d64f64a44952b02de448c22a89bb22ba18cc30390f72b020a4a4ddc5ad28d235a474847fb85460c343fd912320522fba42bc6cf1e4913be3578d9289c714c44dd430d85460dac9ec90c90b6e0c3427782a306d616cc7408857028e05a4361803521f6196469d8d5b251e3a7c27148579d024f642ff8a3909561b0c01a815121f619642718d3b18c113be2db84ee8ed71cd4a8444ef861a0a8c9ec836b219216cc6bc80331d0213bc87d865920ee3cdc7308d5b04a2052c9eb84e31c663b240d08095019a3c84319915c861b0a8c1868bef27b2133c2b9850709ba18cc2978091102a51a2186c2a3099e17fc0b6816f08aa058c0a38bef237e18cc1b5915d0a621dac6f7830d28d2448c42b4f2da24654aa6f0c57f1ed5137e26f85129a97) (q (ReplayFast.packedGroup 6 0x347c522cf5303051fe63fc84549473134c2fb49e3812a03bc0e48e57019d24f626285f6910f1e4c401488581662d82423ce3b1de11c2640c87090e221384a7a482b920a322a412c19b2469202e01a915b148d1f16122824f1db51db66ca80d71b5d1bae5de860884bf097c11046cb80f601cc2b843b7876e39bc75381a71c791b0640a8de317ce470c8c98fb48d6b399c13a93248d4b1f6c6f946778fb624f4402464b899a3dda302c14f02aa379a2c2c343219d158e7398daf03523aaa297c19b10151446699888527850ede72a8e2c864b2e1c1f683f3173105fe041906c811f05fc3c48705104a51a40bf87890e0a209433b8675208e278c624832512820d6423787890e0a2094063917b011e3894ad1432598c605fa146c3a506c509ee3628a1e8433103c957417f82fe086413bc03b21f50866a34827b151220640bf82772ba225047b5878b0f3e1e4410c863b16ca2d045618b0b16621cbc3e883f118110866ae890fb075e201c1468fc7043234a2146cf67076d09de13d817f051a193c20f894109c23dac39e878b0f3e1e4413b90fb075e426c403844d0d4a0b843af428d95122064273863b0c125164ae889410f3e1e442c3873d04ee14fca24802f0d9638942c24215874a0854694427b84f60a3460e9468851b09eca738415064a05fc2299113069e4edc5318aa684f751a40bf832504f60a342b1863b2ba230f45b28b4115861ebc1fec7d1260d09ee13d864b0c0a574487d87db1be60ede2b1858486972d948a08ac2864b51a4973834b064a05fc40c860712821cf46ae851109920ff45d48a95076e18ec297950d2bb251540848bf487fb206415a8be7043e120487d802b07722864226432582fe0ff435a946f287e1b0419294731ece43ea360cd9d011d1ad697383fd051a023e0478cc12a1a042463b43fd82fe0d2ca1f8073276e0ff435490fa8d632d9457a83f315851aa63ed8e0887fb0d2ca37817f0ac60ff4354434ba5ce05fc35881d321f60d2c18783af08990d2e5b2834b03d91ac60bf8e250d5357442c2cb0b16ca2a9c5b087af081e29d22b1c5850ac60fcc5db458597d22f8c1f88bb28ac72efc1f68c008a4f0a9c22642878f620c74423417f91261ad40bf86470a6214bc29385150c96065c358803b102a107c2b186c1050e20ac01d8f910cae57843e1876d0d0e161435445638d6220547c8817f0c96191c35a85270a5e158c01d94850a6236dc28a81970d821bac143c5dd1b5a357c143944d09e237ec75646eb80763e4432b95e11eb61f0c3b68f39104e11b43c284ee8d8303f4360427384a609ca2eec5dd0d0d16162c2852308d91b0628f8c172296497235ac45302fe107c32546b182fe51a2143cd5f246a36b20c1c40d200105fe0bf8183050e224a354ceff16190a8e5938aed2c962c82143ce9d0c121e2c7ad41838306224a10ccf6726da04b450d8c0d071e107434286d30431082658a8aff07da2b320c3cb112b322df20c1c17f03060e9474e86090f221e7c40c878b06c64db49ef807b00e615c431d85311b1a393a0c1c17f030e2a241048395075e1db4ac88e591bea3aa43e4818284133a7430487910f162a24104880709a20a1c19d8a9519210a1e74e86090f221e2c5448209100e1ae42a1863b054627acae8833d1c9e103c52242099d3a18243c8878b0a861db422b84512b2239646fa82fd01fa10243a18ea9254e3e944c493c11286337437587690c7614bc35c86bf0e421abc5d6418782fe061c7c8803b1ed2471c39d84050f0a1e2c304871909da139c74e92bb06d21ac436f8bb51b26581a0c3c89302fe3a7430487910412061c31d85690e7a09dc4438569087e03f4187903d1f4a28549af875f03ba0ddc35a420999c6061e74e8e7f04ee1cf42f0417f830e08240bf86a9112505fe449820902fe061c1d294db0a8600ec7c890070ad218ec29586c11d3e0a1c22982fd1d650a1e9868409087e233414344ef8d7213ba104c7c302ff224c0c3817f04121aa620a94e7262e114c76683ac841305fc0c383af072a0e943b695911bea39643e486f90307261c4988dce82ff4b9c0c383af030e32e474e8819262e114c302947920823e941878a6314724e3c0c1817f0c7615a454a903d0e7a13242888a73053a0a9c6d0832d0e3608243e287a10d521d7a65cc8190c0a074c73f864f0a560ebc0e9854302e61db420e8409074a0dd41b88e591bea04bc9028d3107de2be43908b010d7e29122c2cb17159e0fb4580446da32a2c421afc78528ad0a1e55d8ac5159e580c565418791260a1c74e8ea5089a061c1af94db0c7615a454a8739099214421afc1871d4a0a1c8e387850f1a55aa0c3cea5050e113407e8e9d1cda0d7c0c48187263a00bc2c2846d0c9e49cc85e87390f0a1e3465c917706310d7ea6d803b1f22521417e8e9d0a8654346df8e3706be1b047198f611d671bac4a9894f122a3d047548b71159e46ec5804ea98df259045a44e339bde3b347194e6d9d4a0a1c40c91c70e761e143c691ad1cfe39b26dfd24726824b146df4ea5850e107422b90070f8637ba74fc6b92afe364a360c6c115590a1e143889293d71c843928acc8d67316c55f455d970a27ac567428788a23a742ae8819082a107420f86b308ae37bc39a8e7f050d1ace20f841d082a157422b8e7f0c9e03f418c8ecd069e14ac12e8d290d65) (ReplayFast.packedGroup 6 0x19c43398a5914a61af452741bf8096014467a835908de3bb400986e51a6a327427c90891491017ea7d81bf0cbe017a155c0132bfa099e00986730ce2307c610960d184d06fe1ac846f1dda004c0df82672bf906fe02f82ab06b211bc7768013208e187c73b81bf247a351c27f93648557004c33886730dbd099e00986710ce631bc502861b182104fe155835880bf199c09f805f0c52188c0bc936d0571017e09f817926da017c15b82670c4a0ae215bd0c1056e540482342b9802619c433986df265e34bc61742b7802619c433986df268606fa133c35908de1c5433887050cea542c80d917b208e19420dfd06517010646b3680130dca014402686710ce629b45438a8f2c1a34ba063c0fd099e064200bcb0f158e0fc45bb4013802e004c837409f89f234e2009c01700ca0074009844707724d344d48125018d005e00b8013013e199413387050d2e06b204fc01700261e3c3c488011d8e201200bcedd00261e3c3c4801706b63b7415c8267002e0d642378eed002605b43c7879d0f12200c04f937306c20adc0fd844f23e606fa1adca031005005e009844b002d0d5e1278cfe855716446a0426780260aac0b6805304ce1994b3542678f1e1e241ab826710050d5e15593730e0a58cc1ac846f1dda004c0b687150f360ae40fd9441181d0ae63308012855754fc0094267888e004e00983af2101031e68c8cb1068e33aa00bc7ff2d064e1c00b409f8f1e19c433987891dce200a00bc35908de19c4ae48b6a80274e240098c9b1db9004e76e835908de1e3c38a87950e0a099c15c816900263bb4063931519b60aac1ab835a80270f6415c878f0f123c0476e82b902d21e3c3c482670be2155400b939d0e2e1c5404f80130ffe25821ecc7052c66178478f42b986b2165c65840178be217cc3c787890556005c00d950484cf3b741ec84cf04ce014c3c787890572357440143d98e0a0ae41ac846f1dda099cb1996830b2a137a15cc2671dba014c26991790bed099e76e865f06b211bc7768edd04ce4e748238da884cf3b7432f87052c663b74339867500a6591c1ac846f0e2e1e747768ccd2d063e3c3ff937304b609841338cf108aa1f041ec923d057133361ac867116d611d459240538bd2014a26fc3590ce2137a3e0c35919aa34e46758cb1199a343c12587c127653c7e1ac86712b713c0699588029dcf09848054edd8f1e1e2483c42b78e2e1c1415b9373016d3b260878cc09d6f007403281229d673cec69483890fca56ba756c3a51a513aa625f947a8dcb01a403386e49d4f0764a5f4ea5829a055c7204e9fa6da077274ec8191f551f163e28edc8ac7158c0d1819d1b4539fe3c9909c9cdf37a40cf8d869cdb03e418c4e6797ce0ad46f18ff504492f3e29890e2871b2f3c1c64e5781f63e9272acf1b0caa3c62727d56d104538f60af8e0688fb00b423e4e3b8bea023a719c07500f24d1a716c109198138263f3838e89473edc2514c3981e6512a15ec2bd056a1ad40658c391f69381e0a2802902224b826fdd3d9219124d63e489350fe537c66f88f349bf3091c67040199f2200626cac24b04a63b623b6cd950eda358268ac2451a2937c63b08f389a2b053468a4dd59baa3bda169c74f05a537ae1638ef11db60b346de4de78fb2472c2e44dd59dea36f477988671cf136fe353958a9b6f1fb49fd47098e2a1c2236cc0451116223c4398f2b109914b6078852d0ae11b5e36b86d89b433b146fc83411c0d367613082209b1f196c6b54d5f8d461d7a2b8c4c30ae122e606d88b89abb05bc2fb4d31841a1cac14c4d1f909e338e43c8a60998b1f4c6624587a682049c2c38f6a99bb1034234961a9973172c7ea480788463d2a36dc7bb0db63dc426588068cff1c7c33f456f8af615ba648c02d0949323617e86b92a91322e3ab82f6852f1c94180826b052d31163628c44852719ac1494c7984e210349134c778d8a283a637cc6f18f106de0dd81b72611125e24b86d72afd31263d287ee84fb1f9413e4c178aee305a61ec22b24c509f66f5827c983b0b348c54c1790260c743db8f8885730ae42034c09891e43c2600cfb7094d2fd62bb83b095130c746c74a7b85fa53f2336c7db23aa07ac87f45d3aa4e52aa056c0ad1ab915f60969185225e37c42f98ba888370ebc9528a891ba90a3613b828c86cb0c04802425584aa0d921e4c66d0afa257a146c28d0c7a51a21b3c75529d10a3613b8367051a174c20d428d851a2b0c5b28b6716c21cbc1a58b410fa21ebc53d428d88360ffc4e6828d0792023a20dcb6516ce2d043e88af50f623024600841b1f0e2b0c3978bf4981b1e4c4024c09980206141b34c0196ca2d843908b6716822d9457a8e250f621f445faca7b16c12f8e06e8f4524112f3e8998392977f1b148dd4bbd991a2ef2036c7d70eae1c8c03648d5863a23525dbc23b2ae51a8624786a0976b1afc8024bb38e421e9453d4bad8aee495a1d8c7b107612e669b68364963f1034180900295130ffc50d48858fae1eec968428d851a17d2358c16926b5106e7c38419179e1ac2146c88500762a245b287af16ce2d043e889cd16c21d0c390861126022d3c1f5863b0836186c58f908f1ed630743cf8797051a38925c3cc4f15892a265b08a89030a2d3c308803b16c92a265a093dd03a62c2c5b3803b16ca5904390898510864a849528af494e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42dc51c48a58816104458b47678f92476431fd1f920b90b0e97682c30c7e1d9c31a8b528ecf18fc161860b0c522d7a31fc2c30c7e22cc59a463f85862dcc01d8b750c7e2d4c5a2876716be448c5b484db0af61f345688631155605dcaf1860315f2306448d476780e21bbe8918b688c7f14545b980b3168a188c5af854f0baa01c479a8b692bd615a2161cad1183619ac569828904da22943e582c3146a24948d28afb08da1cfc3ac8ab50f560c7459b863f168e1bbc5aa863d155a102c60b46ef891e19ac409857b09b6257449d8f6511de3074377463f8c5218d45b082c58c162d52161c8a515a22b4c39282c525822ad418092c1156a18fc321866b0c5218d43b382c3154e19745a747679662182c59742c5914a1afc3a08ad315a2204c1628a35124a46943ac8ab5165a2bbc3d5831d19ca167c4a942c581662b4c8d28ab5060224943818a350842229435f872515a209b401d82c321f6188c318912310521b7c162866708924d5c70185931df10b1655a87410a862f3c3b382c5129e54f455248a595a22b4c335881300762dec3928a35124a469457e8759156a0c741f68b3915ae2d243e987b70aee2b544af86b91b2622946148ffa95af00ec49287591672469456b8ab495a719ac568881300762b4c5bd8acb146a24948d28403238a2bf43ac8ab51f221e8c18e8b391b262db438f8ad516922b5e3218635155e19745ab4ad58cd61f4c5d68f1095a72b4c3e18ac895a72b443e18813146a249455b87590f560c7455e8ad3157e18a431a8ac30c162b02569c7cb0cd62eb4b024ad1983604bc75e89248ceb1f2c33a49458cd21b144a24ab594ea2b7455a860b15b52ad656b8ae914ea2b745698cdd07d62b8c56a8ab507e20fb45738ad100762b943e48ae11d5a2b6410585d5188a4bf256acae319ba0fac56b8ae914ea2b745698ceb15a20fbc573803b15ca1854b258ad515be33c63df90bc99d704b466e83eb14ea2b748e392fe999b08542b1936d199933765718cdd1e822b5c5748ad32c8229bc56c86371531337656b8ae914ea259c66d8ae700762b943e4847115c64c148918ade99b729d49744ad794ea2b7481a863915ae2b8c2a78cdb19ba2b640598ceb0ad23cd453a8add0baa00ec5724ceb99ba2b6466d8ae3206a18e456b8a7515ba4b7c8918ae500e22b7a66ec6352069336e53a92ff15b929d680c8adb0c464bc454c92f315b22ba4569840f23824674571964114ea26241f883ef21222ad4568812d14521bfc1058adf297a1ae4362909515c93356191910299a705349d882cd118621cc44d905314c10e760a69255073933361d28eb2996b076481d4cb18e5e207a656c745203d3276ac18b6899372d545bf8aad12322c422b7c4db0add31e62ca8b4d0f9a2e0a637cf5921162efa5d9c74319f11b963e58bb284131b94104400b81ba14640054c6baaf22c5a45ccbb91a7d1c6e23a8358836722e40d9432186424a1204cc0990e35318e1878d2098c356c44a742f1a1c60bc41754171871e05c47bb43e1887e11141f04c279f32115a610c3f708a5004e0098e9c8cdb004c336435580260d52352c0130d49307e0098df28123004c0484c1180264342606c01327e1300600990b2816b004c05a429f80260a7a4dac01313692f2e0098fee9783004c7f142eb80260baa3dcc0130f71241e009890682c3004c0b0499b8026266a28fc0130a3d26b600989ac94af004c52b4b8b80265802349c0130d251e5e009879695c3004c65a41eb802607aa549c01318d521160098844951f004ca2a4a8780263e9a541c013255129b6009928c94b3004ca9b4a2b802628aa294c0130a51294e00993b8822f004c08b4a4f80264f7a1bac01306e929260099290945b004c9474a1d80264a52177c01305dd28660099268940b004c94b47f780261fda4f1c013249d25c6009925c92c3004c7da489f80263f42400c0131f811f7e0098a188e37004c38d47a180261e823e0c7212c251ed61918e088f3b123cafd479b84561f9c849479592ea3d044be893f2af6409c4b8840918791e4622d84948f1f1074ab947898e861d2463a472d905e412c3e88b448e2f1c843968b248e2b004c40c86a48e1b2f2c9cf470587ee28b2372cbc115720fbc55b46e1960e0fbc57846d188622b8234bcf2f002603bc3ef46758cd61afc54446739b1a428471f46719626103457245958f9248922b1c3a51d25155600993ec8a8f1d0c3a68b3689ff1e3460644df8812158a143c3ef050d11963a78c7887b31d3c66e439f91ee278a1adc6e118010d663da8c6082ff035c0bf42b9829a0e7a15bc0e5113d044e3c88112842b0ffc10a42ab8f161192133c055171506fe0218546832306846a640bf81b202fa0bcc035202d04fe8308a1c813f1cbc368405f849636c2009c05f002653ec0d6405f80be004c1ac846f1dda199409f405f80260d6402f8665013e0aaa02fd4fb00261c54860945b02f1004e009932f06b211bc1338eed0322133c02f801326ea004c1ac916d037e165c656426780be0adc00990fb0c2a099a15bc19100be004c9ec916d037e334c15b8fad1a690ade009865921f506fe00995888323017c0098c6321f5017e02f81bf0cbe004c3728051009e0d643c7870d03220adc541859119ee2a4a15bc3590b2234f20dfc05f06b211bc77681bf056e4d8c27f42b78026) (ReplayFast.packedGroup 6 0x4a49bd8503080a516c617446389e213f47178d6c879f198c12386611df6045c70285911de63bdc09584c108c23bec25d8e790ca6002ca04939b094213c46de90590a2a2f8a1bacef71cf216742d18ef5079e35b43ea808509fa029442a885f06ea0ed21e7c5a31dea39e409594251b7a41641e784f109f20bb21e7c5a31dea167425d8be30a2a44e41dac5911de50dd69cb91391b7a240428a93c285db50247794247a92e381408bc593019b198477d40819d36020432f82471df63bcc0668116848f197c2c88efa81033a6c0b38e9b1dee039c32993a480173bec2c88ef326da39341768efb0b3a189c31580cd1dee199c25d8247292e3bd473c8105007a21d443c9075001636f4ae1922b010235b43ea940285db0bb41a8d36d1c990bb60438e9b292e065c09590590c4e5994ae142478b263814683816526ae17040968a4e819b18ac313861f0b3a198c74d80cd1ada091c60640cd8cc63a6c0ac80870ca6037c06681e71cf22234a3c90751b7a50e42788ba122461212123c6531a0e02a49158e791b7a036483d8e4d020e05747e193a31851045e26482471ada141405481171dea168c58d861b0c1e451c23184850c12448c6264247819a059e0548e78819b0564043865701be079c2c88ef3111621cc0198593010a47a470284f1019a3934082907b276a167477a81178a5644e2066cd07020e05745ff80cd0b7a171460f8124819b05740838159010e079c445885f111e3a9c0a28ef103ae01546de84a927963b6c1bb8eeb28da29dc9098efc8153059c9ee8e4d022e033483b816727ba194c054816f1a0e04b412381d3064620049529668848f059c06693dd1c9a052c83b94791b7a133c054816f010e265c06c9077076a578c0f2807f1562223407b861920ea50e46b640cd8152059c06680871a0e0f3c54d812d048e0bb4702879706e90bb605480cd02ce0f3c12383731c9a021c5538351023e21ac44690af0cbe3bda123c0871536124c9e98e0505da091c47d8e4c879f059c06680a9010e0f3c9ee865f1c9a3bdc0a590af111a21ac08f939d1c09124e0ef845285db04b4683859d05d90f3e6838af5051a04b42ce95011c0a0bb647e8e4d0b6216ec19187a082cf059c1768e4d1df6195c0ac80cd0152021c0ef81d303a236f406c81e7111a21ac08f8e0527a6114a0b3c2ed1c9a3bec32b8159019a02a404381df132e2a9c33394791b7a03640f3888d112241d4435811f1c0a059c9e989391d86477c77e896d01ee35b4466965885db033405480871a0e0bb409681cd02c10bb60e68a9a819b02a419a8fa91c0a14dc68382ed01be03646b68dbd145a072406642ed85da167405483351f5238140a8808703ca222c439896527ba3932176c0a9048e033672680a9066a0332123c37306ee4ef47788edb1b7a089e17982cd1569045e05480cd9f52381404390a31c0a05440438873111642bc77b808728f236f406c81e48153453420f81df184e077c043914d0152115c1f5840902e62a74126831d079e41544bf80cd1562354455640cd866a448c3e1822715523c3c54b40a9a29a021c0ef8c2708ae102420f841d08422a6c54e8a9915660ffc200874f152e027c558408989723bf2043c19703be03346c08f6305da3934a3c8ef719ba025460b80451c860d446828d01022e41dc841849303de091c6b6888d112213f483a88eb015202942ac855b0e4a022404395490e8a486a5edceef066a0d1c733825f1d85239e27884fb24263bca123c24706e23b6a249c0cd03be2f6c7b14117819a077c7b1819705da045c0ef80cd1b023d8ca3c907685db341c01981cf945a35b208bc197019a39340ef8f631b02025460b835103de222c4738eeb28f23bdc66e80451fbe3b0c447804b1c86341c8418e27047e1f1477e820105da073c4fc823d1b7e14541c186991dea045c2498459005d337625d84af096a3bec77a8ef319b314ec64fc5b32271306e9b68c0c819b033460d85c50b7a341c29b8e051853307c7c24c1d87021f1260dc0cd1df6065ca5f8c0d8b2638125ffc4b709623bcc77a8461247d14de2c98efa819b065c1a88d0702c62ffc6068ef11dd64f749d685b7274639e401580290046044408383850702307c0cd8e051db61f146de8047182e14dc91580cd27d635b40788ef51dee12bc27e88a28a6f00d4683853f0a6214ec29b8ef71dea12bc4f9880b10de3bbc9d98ec3053e08841138d2b0d21305e06a80e7019a14c477b4c0d97fe0dcc7784bff833a4f7473c43519a0e05640ab814b02a23bec7758e4d1c0a041ca5f837906de0d442d887a097b7065c6838a2c975b195c0f74ae984d60c048394a019312261c4a189310ec628043f74ae783f207dc03f4ae5888e3d5a571ca790276379a56fcb0f02ee2aaa41dc75b107506fe27e91e88087020c02180df006606fc25441a383460b2c05f41ab835633649e5478182ee136c3c043e5a17e303204dc3e5228a0c3c20b809b193d0a563978cb129360a5256ec12d17fe0fdc7af4adb8c860a3256cc52111e63eea56bc0b323012b5602991d495a70fb44a842d18c560b42568c66917b528e63a08bb4946b05dc2bc91b884ab1ef43f08421124a55cc19183a5297e09524aec7a50f9256b249dc7c904f62a2a069c40f07de29bc4868975130a3d3a04cd14f0132034a48dd04b16e523be19191d5142e)) (q (ReplayFast.packedGroup 6 0x60008e79037a0104af681f28083000473c81bb015100060208e9b019a39340828089032e033472681f3029a1674099887b114200041ca823f00f201d403e81c5038e16cc6de8ef1008643741308f771d863b6c166822c8113010474d80cd1c9a041403c807503e60e5411f807d032e02240e380431c564372044c0411d3603347268105001607cc11f807d032e499c3f480439c9a05349fc4041800201d40058fa5008236f4000800b00863bdc005865b1df616cc7474043851a167406c907b06f101060f9815703be01040218001072a08fc03a81970016341c9dd873d0a5a3bdc058808926be14f404884568163039c00585031de6196401c84b5139612a2044c0c9000207cc1ca807d1a0e286417787570bda129a020c04309e207cc0cb8d6d00823a6c0ab81ae808307146b6800103e608fc0cb8dbd01623a6c0668e4d029a04140208c8119c501060668e4d029a035c0208ef7096a12ec7798efb2062145464f40418016010477985c7224606b2020c041011102c66de80551ada010c278800103e608fc03a81970016055c41291e9114614542a585711ded010e00081f300ea01f40cb800b019e01546de81d5008614ac2b540439d3603640ab823f00f201d403e8ef70396010c05882ed004614549048863109a00d40918e0480873a6c0218d6c85db3a6c05880270942167417683798b863932176c0d902ae1b6494941d5819e36f402a800103e608fc03a807d032e002c0668e4d029a04140ea8d6d0162009c82b8ef712020de4250859d026621e4a1982ec86f33bdc48081f3019a39340a68dbd0a2a40c20eac1f3019a39340a680750016000411f807d032e00cc06b81d51dee15ac28a940927e63bcc4318041011221320eac0d7006607cc0668e4d029a000411f81971a3e072e25a82ec819f00040f9823f00f2065c00593e91a2635b477b80330faa033c74d80cd1c9a01140a6810514c221ec43c88cb2866213c1d08ef309761fa4ad08efa819f00040058d131dee4fa46b6823f03ae393466e93c4800307cc03e819700163bd406781cb1cf2000474d80cd1c9a04140ea887910ca0de46b681c51b7a50bc82b8ef686f3072c73c803303e63bd40008e9b019a393408281d510f20534067807500fa002c1bc87d501ae15ac2988dbc86f3012411f807500fa002c42784af0ae63bda0eac0cd1c9a065c53040019dea01240f9823f032e055c0008d6d0066037c0ea8ef7095e410a0eac19700fa01d411f81f31dea033c0008d6d03aa36f400593d083ab055c1bc81d51ded0de6257804283ab002c2b940b7912a3932000c0cf00ea00040ea87c3016d07560058c0e800307cc0ab81cb1cf2033c77a8049047e01f40cb800b0c0218ec9918ef720ee12bc07390af0952222c43f80008397072c0678ef500ea48f40ea81bd1d3507566b68e4d0016037c1e18e4d032e22ba0e5c0cd03e60e540e5914d1d35033e77a81f3072a033c06681d521ca39e20eac0cd1d3607cc0ab84f1072a08fc0ea83790cae41dc9e78efa86f3033474d819723d2079c6b6888b10be0de477983511dee50bc1e7c1d71b790de60248039095a12a20eac0cd1d3603640ea8dbc819f3bd41bc81f3072a39340a68e9b015239e41e78dbd00ea076c44a8db501ce35b477b808d0a62138c06743cf9c9a03641e796190c1641ea1e7ce4d00160f0e2ce85a31d1e3bea1bcc379037a39e21bcc1971c9a04140f98a6110f6232c0b9814d047e01e403e800b074206b43f48739104617fc3c590fb1df63dac2ee4375820a29821b7c1c51f350d46005932883e70eac77541b983a239e20d4c5310b59010603c800b215a01e403e80fb1eee3b6c0668e4d032e010408281011cf238140dc81bb024236f4778833519a501060cb80cd1c9a01e403e80fb1eee3b6c1308ec303fe00cc0a6823f008a04c443d88751142232c51b939f07360b047028335068204840928eef1cf2008c21e80851de220fc166845b1b7a010477a40cd819a3bdc07d800b1495055602985ee819b002c5258155087a3bc41a88e7902be002c03b80ed01e607cc0668dbd1ada06a491a8aa70aa62ab20aac3511cf2403c70281df1dde0dbc4978eeb148e21c4465815486df0d4473c8eef1de20f0c22791db06de0de40af8d07025e29243494227844e3b6a1a8d00f1c0a4f7429b415582a60fac1ca8343089e30741cd40cd8a2a3e6ca1d85c3243d020615a8be71bc61ad2005c0cd00163bec0aa80811c09002e06686611d36055c775800b1c9a05447028d07037f0de40f540a981523a6a066c0cd1d36059c1a88efb0cbe033474d808706a23bec0058e4d0ca63bdc07381bf215e16dc6b6888b111a224442f88e111d60dd428a83cf03b2075c7788dbd1f3631f49f5913905820b3401684591de63b6c27c8a55096a11dc6df855b0d923bf21e7c51502c60514915802b27d63e6a1bac0cd1d36021c77b90af1116217c32981bf1ada039c0058e4d1a0e48246de81d71459033606683518016306c726424789a23dda0e7c25319c102061a8800b8016020208bcd7903cd002e3318ef71a0e002c48087d5038a073a005c6530cc6091c3308efb022e38141ba85911de63bdc25d81651cf20f3c77a800b08c62c6c2428d6d006602140e180a51b7a216442e804b01da244ca3d88ff0bca08fc2ad86cf1eea3bf2242c16501e6) (q (ReplayFast.packedGroup 6 0x2e2988bcf084a0cec326400180863a6c0668e4d001601d404490591cf2069c77884411dd6053407680450002341c819843d00b6432451681a91dde381477d8d6d1dee1f541a18da7006a387404284bb10de3bf4405885b14ee4ddca0282891de63a4c760408980863a6ca4b8e050002002c0d6803b1bf614da03ac00b0002010c74d80751c0a022477d8165215a3bdc32a8aa680eb010c74d800b000245940448efb019a39340588eef016e35b4553807501820cd41a18eeb28963e5c22080d501da36f404181ab1db608049908bdb17ce28bc492938e8183046c54d88fd191e175455740b781623bbc00080431d36002c0448efb019a393461c8eeb06860404238839c8163010c74d80cd1c9a040408d803501123bec223843d1dd636dc53089051dfa21ec43c88cb273e3b0c0588073016e3e74b188027248102de01a800100863a6c0058447087a033448280891df639340808eeb1b6e3bf4530887910f6232c9cf8ec3016240cc6b680b71dee03040d48dbc8183010c74d80cd1c9a04047758a6110f2219400593f30a2a1b2a05bc00100863a6c22380cd087a3bac72681011de2298443d88cb273e3b0c43c886510ea41d446d80891df636dc77e8035029e011468384bb01c6213c3e28201016e36f40608e791f5e289c3ae82c105d2104c1df818f09ce296414f86850a6903064738d62816f020c9e38a311dea0b046df40b190ca00040218e9b001640cc8b280cd1c9a022477d814f008a42b40fd91a91dee03540768d6d097636f44278083278e28c43e28ef5058208046df40a9a0760ac2044c0431d3605b4000800b215a07ec77b80ed01e636f46b684fd246a2a7c28a8f9b193e144a043cc7f0d5d010e0b3817300863bec000808700162a9c30586150c2e2a9454f8ab11bc24b7c2fa4075856a437a021c0870002002c32b8aa680231a8c29c926c8003004474d8167008636f403a8ef700223a6c0448d6d01be02dc83a80011df602a4726814b032e002c082828b09e2344c77a868d276901d60008efb00223a6c0548e4d001601d2044c0431b7a02242ce80011df602a472685a31dea4e5c1da4089816221f446e80011df6004474d80a91c9a052c0cb800b011239e46c78ef706a23bcc25b86572cc502de43a80b180223a6c0548e4d008636f40cb8041037100060088e9b008636f40008ef703a239e407380a9016d00060088e9b015239340218dbd0002065c644816902de38147758101214621ec43a8873119621ac445939f270a10ac7618eef2c7a35b2054c043079d02466bc828481130044054404380223a6c021816680eb052c0cb865b09760a342ce81371222598a021c00b00223a6c04480431c9a02440a580d9032e10d4020903110ea145403a40918022010c7268e9b029603640cb859d06d5010e9b680428113010c0b980b900223a7a021ce0500223a6c0a8852f00223a6c70280d9032e0a1428a8e0500863934081808b0172065c445887f02f618040448f9b1dee4f3c29b40898016170c3239139196a0ac4b18404380223a6c0cb8043111621cc02040439c0a004474d80d9032e0a12020c14b241500460e281c71b7a3bc41138089002202c477d401181120104008859d019a39340de8e79020a07140cb814f0b463bd411d8131094e21e44328042811301041608011019a39340de8e79020a07146de819701123bec0a785a31dea130c77b8901282902260e381c500824694008859d037a39e46de808b019a393408281970016133c2628ef71dea421ca17864710c21804440817a8083071c77881c51b7a06f473c800100823bec048823d0d3202c426784cb098a0222058c0110b3a002c2f7409180823bec008859d019a39340de8e79020a07146de8045032e002c01681fd04023b0c01b82392c8e3bd42f7808b099e132c77b8ef3285e116c88040899dea3bdc779845b137501060de8e79019a39340828197029e0afc008859d019a39342d18ef5007a3bf40a781bd1cf204140e381c51b7a00040cb800b10ca010c02084c31dee24048ef8ec304020222020c105038e065c020808994d604c443a80759102191c3008d32808736f428a852b2412240477b4041805a08e4252403d898e36fc3538c90802300040de8e79032e0334726810500863bec01e887910ca07146de80111dee50bc77a80511202071c778808b27963b6c9c982c1008233bc26384991dfa33f48ef8ec2808306f473c8197019a393408280431df600f400580111dee35ac0e28dbd10f2219404589010182153c5a34011838e3bc40e28dbd00ea00440278040802300440008cee802301d40cb80cd1c9a06f473c810500863bec01e887911d207146de808b008a000400584ab09a213242618ef31dea00e422d8a430f22004428a8699208a07f479f86470c02220a03ac043001618dc321864100ea1324261850d0b064a0c83f407581f6071c77881c51b7a00040f88cef1b063b6c17982cd1341010e0de81c71de207146de8001032e002c0b68075008603ec03f8d831db60bcc1668a25144218dc3058a228087065c0de81c500ea0004021805119dd010e0e28ef71202033472681bd1cf204146de81970016341c77a8dd506de12bc02186f510f2381453085811dd501d626784cb098a3752021c86511d24fcca178a431ada3bdc1a88ef280833b6c17982cd1441) (ReplayFast.packedGroup 6 0x11e621b8ab1053e25d47a0828720962aca23bc43715620a7c4ba8f41050e2acc8258aab25ce2a7422c95cb156911663a7920c88734984555443780762ab4557843722462aa221bc2871566578c54d87c3152e2efc49684139e821be214fc413050e2acc556829f1efe10e45519641130e24c448589030e421cd421b862115421ebc2bb881f08b22abc1d78287156634746048aaa88b30fac2bb8621154213841438ab30fa2264c4ca85d12b1e538c7f88fdb029a094c24384b30d72116423b85430aa21424427846f10de369c2cd4477872a0a1c559804d05fa3cd4331845688c74e646c5876888b31884329865f0cc256349158267225510e630f84368827186c54f429f95522ab43d68669050e2acc40790ab07d6104c55786110c2e2a9455388190c3e18845518aa10aee1f44b208989130e24fc4af961f06362aac3eb829f153a0fbc54d83b9009e45f214fc3eb053e28ac54d83f325ce2a5a209c28705ae2aca143c2c31562104c1438aa688270b0c72542878c4610da0dac271050d005600a81b48163005405843d9802a2b8a1e7c01515cd031600a80c48787005456e43b5802a22e2063c015018d0eb600a84e8873b005471d437f802a1b5a1bcc0150af90dbe00a86ea811f0054047436b802a0eb21aec0151f190d4e00a856086a300544874331802a2992177c01528250bb600a8a0285d3005454942c7802a11e215fc01514190ade00a8c2c856b005446742af802a2f5a14fc01517750a2e00a8bb8850b00545d4422d802a2e8a113c015172907ce00a8a9083e300544ad41d5802a2a320e5c015150900be00a802e80ff005403f4193802a29e20c5c6570caa36aa034d57319fa2e62033c72515d101966e1895280c747d460a404f83d60d8a026c7431d7d012eb20891a803f1c7c5d8401d94762a2a00dc6f90f9218fa00ac01b081200544f7806500c6019c03482c3007627dc4f387c9003a265c00f840108060fec999899d13624b1c20e9055156a26348db401f802a27bc01d89e7058627dc00d84091f22401c4ea89b9216a277a00ec41f003700544f7806500c6007400d806700d2007c161803b009e27dc4f3804b0f9224140c581930c760e541d286250c6e26f499989cd13864e443d585d522e5012e025804d19ce4c6c4cb404f80c601a40328067003e00544f782c3120a0e9499989f71362013c025844b088e0bcc7c88ab513aa1034a4c87c31339007e00a904d13dd005600f841513a200740e5801b0316265c025804d1b1a007c204801513ee277c3a189b1106a261448689a9003a072c00d818b132e012c02686630cc2110c2208e8900021d840ea89c30fa2007c204801513ee277c3a1809f133a20d44c2890d13520ffc390804f009a19dc19186ff13ce287c4ea41d5809e01343da401f8396265c00e801b0096013400f818b1079007e0e5899700ca018c025804d03aa07ec00f883d217618844de80bd134209fc572890483ab072c4cb804b009a298a0e5c01513ee277c0e5817303aa26c40c289c70c1a2734315862f138615bc4de41d5802a107c4fb89df0e861c84032806300ce01a448283af074a279c99983ef2839072e027804b083e241498d844b00020bcc1638cda802b277c0e589e726a2276c3a0881d009e012c00a89a1084a28cc3ad82f305f6267417e827f1ede2ed200ac06726a201a40e586e713ce276c35f804f0096108400a41cba6a201340338ba683771cbc4728cda83731d14b0b41b5822a0cc40c541af8f924bac54541ab8c2e43ea0bdc7b72a39059e3a78bf682971d1426b85490a4105063a680bd15b104964698989216103861c289b5297d033e0ab80e51bf9033612782530ec9032675590a51d0503061ec8ab4812f025c4d640b7836a207a058c7e7209e08ec707875719be0a0424e8c4118ae05048e94051851a2a9a010c68b13fe0d5200fc0511b5e019400e801f00ce02c40928d87135200846e283471b6608847358f9113de0fbc97389b0804300846e0804f1b7201346cb8439088a374415b8000816300841d28dc080a300846e0804f0896110400082f3058e2682010c04f1b7201346cb814d048a00840288eb71b0e2f648314089829a4eaa028c065003a007c0338335016236cc1108051055e37141a1835c80a3019c19a801f016236cc1108021009e01346dc82451b2e05340288dd700aa353c01980891b0e418c1a188791b8a0a9400080e11b0a33842568ddf28ea374a058c3350161022619a9528804301346cb80511bae168c6ee859d25f602240608335009a0e5402780210fd21f6c1c795290f1a361c4018345016e36cc9208dd2818302240268d9700a2375c2d18ddd0b3a376c97d80511bae12bc026804f072a0e246cb8db9048a053402a87e90fb60ae41c788c906462644060884e816f376c026804f072a0e246cb80511bae36e4122814d00aa00e405b82b9119250cc060c9f31202110c6d740b7807201446eb8ddb095e01346cb8395009e0e3c1918db9048a053400d802100aa02dc1a08db31fa6308c7988901054e353a05bc0511bae116c01c84af0f3e1e340278db9048a01346cb814d00ce328c02a8dc5016236cc1028ba506a619e44808d4f109213ec89440b180ca00741bf408980a2375c0268d970b46377403480650b3a197c2fb40858976056c42540758a7244e2021c28d17a5)))) (q (q (ReplayFast.packedGroup 6 0x1f3c94d43b18af60a4a1d3ca4508b10ba63058af285cb15dc33587d312110aae3058b5a85471cec83886c0853f0a8c0db42958eba107418794d28503103cb26421b874e086c694425b8fce307a11ac3a52ae60e243f394be83630fc4136829482ab18a4318825482331fd48fc904a81e30fdc20a83c3074a158ca5f931e810f194c40e946880fb03c4140861f023203c404387c90f5201f440d85cb16b22d543138b2f02aa1fcc3f783950d7e2d4c3f181eb0e0a2bcc973825903622b0403594a714e905565aa841312cd0466078861116fa189c04387c90f5203c403e85cb167616644c389310fe61fbc1ca86bf16ee1f8c19584152bf1021e2f480f11702187c04340f1a09a01f62f585e70bd201f431480f1046a29d43e1811917062c5c5bf8acf2bc6448c5808b710d8a33ca08cc5e70bd603c43e185e900fa08d453a87e3102a07ac31386292bc6448c7df862b00d6187c2f485cb032e22940c791b10232261c4c289311ea234243e487ef0d72197c33093ad0ce60b942368c9a81e3096c2f4807d0b96572c53a828102aa2df45c08b150f9209c42068fff187626145b78f510dfe2bfc877861f2a1e03c20aac28104b601f4ae58a750bd20a7c5bd8b130ce21c848d9815515f90a7e03e86270502151c12d95cb0c52172c30f862b0f921ebc0358d690c2224d45848b55072a324c61d895d15e62d441f58cd4850318a4140425b8c52096c140cb850c3e55a212dc07d0c4e17ac2f385e9046a29d412d8b7d17022c545668b3b081a2a2c957898915fe22c434091cf00d5096e2f485e70bd601f411a8a7504b62c4462d8ac884b717a403e85e70bd608d453a86290fc627ac12d83eb04122b84340856300d635a40f5861123621c3c5608ae91311096e472848c846b0a2c707841d2cb64a2c2d7849d0f1a1e6414082e88363498435c89c480fb17a403e8b7b16ea2c4c11a861f16ae15e412d86290bd22e045bd87210cd62c4c5c187cf076206c457e425b90262dd433582c3258a43b45c191230f862bf43d187cf16da364c565831d205908d62f4807d164e183c30f8b56836317a45c0815595c2021e3088b5680fb01f40438b7d0c3e5562043c07d1622204c5b987cb0cd61ea4043861f258a2d5489187c315f615e45b58ac9063a450a043c07d16222dcc3e58b252bc6448c3e18afb16d62b24236831d0d7a296c23a858f06b101f62e5807d010e05545bb82c316f21f240d88b2318d21bba0d8c2c316f21f2440985e90b96187c9628b5322462be42bc8b691b2619a4544415580fa021c3d485cb0cd61f2c35f81b10fde25a40aa861f04b60b0c9628b5b1c2e2c020d8c6bf0f9601f404387a90b961fbc4b78943036206dc3919523046a096e3148b84846b0b0c3138b3c836f2ca41618b2a83631afc3d485cb02ab06bc20780f18c5601aa043c5cb025e2c5458787cb21da2c0c634892a80fb123440e807d0c3e332a03ec7a90b961f2c3a086bf189218444b78969127e210c34f944f04561f9c314861f2ad22bcc0d784092ae501ee389870b01e22582039c6a912ae0ebc3ed841506564b9c40d807300f601f422a8257052220248e59451055e34ac11d90da80fb03ec0af824708e6133c332815480f701cc4ab83af082a4b9ca73844f28a2095c0d8407380e601ec0fc83d680f71aa4039815f12ae0ebc01d92e700f6403411a9445149a4fd411388090c96187c14f407ba5ce255c1d786a900e6057c01d841506565704227807b00fa096c239805327ea17dc1f48f7b03ea1c64a30843680f71aa4039815f12ae0ebc3ed8415065601ec1f482830e2608f41bf808708e501ee0af87db036e29349fa822710120dfc30f8f9e80e701ec20a83af08a211cc02980730d52255c22a825700760aac11380f506564edc1f481d5086f49f486042ab882a0ebc228807b08e6014c4ab845504ae1aa49738f8306324f74806407b80e6255c1d7841508aa095c22886a90656206c03d805309a61fdc502828b177a0aac369823d005a1622155c415075e1154039807b09a6206c19587f7177a255c12b92e717ca00ec4ff829f8a26430203dc3af082a11544ab92e700e6095c01d866700f6192c18c900d287e224c289894080f7206c3ed832b075e472c695841508aa4b9c35c91af08a20fac189866711262ad45ae8af5158623e45b0407392ae0ebc20a84550d521f6c973807b00e6058c85f88090f76095c18c823b0dc50a460b18330836311cc1d784cf03e61142035c287156610dc558829f12ea3d045568485067e11e4555843715620a1c5598439156a1f9423b8a9718b62a7440d81eb00d606c454d406b886e2ac414f828715662ab421c8ab508ee2a5c62d8a9d0656206c23c8aab0fca0a4435c833f12fa229c1f9949d00d62aa410587bb1a560aac34a443985221ae421c429188f22aac5568437156211dc54b829f12fa250c6728ab524c20a1c559843715620a7c4be8943155a11dc54b872f0de60bf46728ab50e8611e455587e5047610a420e82f32ae6337c9dd84071b3a0a4219fc47915560a1c5598aad0e8610dc5588477152e0a7c4be89432122124c3eb833f0d721b4c6728aa9156a46ec54d9175153a027c2048bb6867f124c21b8ab1155a11dc54b8439156a4acc54d949d067e2aa221cc4790871124e21b8ab1050e2acc556829f12ea3d04242c6f9155d) (q (ReplayFast.packedGroup 6 0x14ac26b87450a421c8c278845d07f6100c09785310a6e11940358ab52a422b14136852d00ca1c4c6768943189e02d481c8c95051e33a222ec4e90f7e04b401d852b09ae1d141f583fb08061172274c3eb007614ac26b87450a420b0c1fd84030802058441191230e1611742118ab915d613a4586442389ae1d1439185310a6e11940358423156914de3a2840f257a488c5c381248a63204c5678b0116e209b43349519177d108e21181f50a622b3c5808c7716e114c626b87230a5a09b4a908ac48a5b204c3a2894500ca250caa08c9c80cb24744c4862b00c911765898acb15fa2e0c5b6881304da0c745e6845d117e234c17e83010f8e577c55a8395123e01aa0b0c61504ed014e3ec80532c8a15fc2e4863702c114ae30d8b3b0a5a186c59d85210a6e2cf42a48b050a562af42a58ab5081a4af47f28b328a5714dc2a48b05167a14ac2908723003a2ad429896130827104c4a7401d881a0c0400e454b8a6e15245828b3d0f92148439185312c26254c4a789311e822a2c207806b0f523f6c3f788b71659152630d904d167514f6180804c8a6f186c1618b3a8a57186c59d87430a5514c635c86bf24c22cd2290c61b0a922cec290852d80762ce2295c2c3167914862a48b3b0a42183c59745218a921484af18aee8a4315242788d9f0c462cf4891964b166514365ee926113b1140e4aa8ab488d31cd423444e38c822cc2032d0e90e86019413f900d2ace05cc59f882f09b640fa252c27716c90f669308b2287671ae47b0435d9aae353c0cf8d60844f0ebc18b8315044e13fc3ed847306ba08b41578c3709a220143dd91cb22fa01cc1d995270c4215b4270873d0b0e05c67b5950b1d9205c21d9c3af0fb60c5c18a8227100a1eec239835d045a0abc86d92ed09fe30dc1ec83b30d6e19421ecc3af062e0c5411384ff0fb611cc1ae822d055e30dc40287bb21b64bb4268803b190e0f64328855f21810d7618b8315044e11cc1d787db100a1eec27f917d061e0bf403981f503ee110c1bf835f243238f411586290c3e2ad4097806b114a0d74249cb71086712145ad435d956a09c45ef8837059e1de43bd87cf115a2d4c56f91b884ab200c40282610be60f3c142845682972d1c1ae8ab504aa2d041898b4d0c62052c3168b2c86bb0c4c8d28b4c84ab138c12a831380ca2d1a13ec63b00d508ee13e806a842f1d3c55a406580ca2bc45838217156a103411d8b4b06260fac01d900716923e4458d90b516850c4e4a8803b0b2908ee0328217156a2c1c39086e111c9019610b8ab5160e578c03286b31695085e3a18b07042e2d2418995e300ca2d2c55f84c1077201ac191909b092608ec5a08b4506ba1e54900431389262d04578821716922c1c01d8b4b0e42513c4be897512863d041d7843305fa0c4c18886f3044e1ae42394433960e107448f844f00d6101c20795cb204e2d1210bc7430f92140c58384a50a1a2bc43d5841d086601ac2078c93255e281c5a58abf072a100c10b44338a0610cc2868af109262d042528b0703ea14845a58c63157e283c8918b428a431d0c39086e12839143628184931682129458387432bc601945a58abf09820fc420e83a500d63fcc80245038a064b9c55f4503a2ea2bc48268b4b0e422eca274c7ab0d8a083433f44a98e9a561212ac2c31699052e03580bd160e102c12a8b4b058600ec5a68b4918f2578c5458af113122b4c4798abf029612a212acb0700d61d442748b4d131e095457844e98816027c4c78abf00ca2bc226ec40b09b605dc32e877d0ee21ddc3bf8920894b1ae435f92611689019626e8b49105a31e41ff83230dfe2d0c38f84a50d8a019226ec3ff025a0ee42498323042a158c10d87db16824db46dd838f083a08f489783cf06f11296af18b4b0e420cd43a1882d137e27045a48c790d8a28a43e08765041603a46228a0909760d5a249c4a51312137455a849309c5137626e8b07209a138a26ec4e3081a12944c48943116200ec5a484dd157e1c94180895519ca06e4a7e822b0d722cb49298b4489bb00ec5a48c4308062c6cb018f91168512a66218b1a894b25dc2ca803b09c5124e2528b450926250c49f8743105a194c96489631636121c6218abf0e4a12a42748763165a150c26e8fd8894b250c25292610d1e2c6a274c3df095218ec59644a98e4a5884249c6bf092512964a183df18862afc39284a50c762cb4b149260894b23cc1ef8743167e09f47078b2d090e4be21efc3df0c2a2c6a1efc4e3094a2624035882d09520f7c55a84111162310c3f28abf00ce473c3aa8b2c89c7185c5a544c1881e027a254c7430e5a261c4988b45007632f45a443df969a1d5c25289891286205403587430852498470787e504762c1c35c84c725922c6c1ef8a19157e10e43c78af0894b1be4249c03b16911216249904d0909128693087e5299238d4494827d2a5a597444f8144890b121458b44999022136c6564485893212143008b0116fe297455984a10c162d9a250d2df17061b146218acf14a210240fa8a0e893312140bb849916022b3c5bf831d07da09b424983d311a64b7c8488bbf1705127601d8afc8933121462184938c02297204dc3f9013512163078b2a88f309b418e88bb07a6234c84885971e91062e0c58dd90cb236b223bd127071511a626e8a5688b33dcc57e4439abbe103c23444378a9e) (ReplayFast.packedGroup 6 0x3c0c0ab82ad05ba01546e2846502ba52fc75393b7032e3c4c73e81e70922223c16082cd118e3b7c90a803d1e3900ae7518f0302ae015c78b82ad05ba058c9ee8e7d016e079c445885f019e3714904851527d600ac4d28450819f13140eb939b00564eb205bd3dd1cfa13141568ea3032e066c9d680b71b89015e7518d1b00920b2c0b193dd1cfa05047098035037e3c0c02b8197033606749d693a31b8a3c4c014802302220e143d08a410002033c1f384b31e9a1e1c78e4057837e3c0c16593dd1cfa05047098ea302a200d40b1804905ba015c0f38f4d1116223c42f8d0d279e3c7478c84d304c212bca17807f1b3237140778eee837f0b2c9ee8e7d0282384c7518151006a0ab416e846303ce2244a078f1d1bf20d820a0d3dd1cfa058c1568d1b297e3a9ca5b81971e2637140df80bf81163a8c78181570a5e02fc0d18519059a3bbc78c81411dbd0b2e1568ea305ba3c6c0ac845d02ba52fc75393b7032e075c7898e7d03ce3714445888f0922217c46382cb059a342c7778edf1e320ddc1578f03242a3c72235c5931c25118e0ce846288cb568c23283fb9e06092c1fd44659e36384c01a95a51d450fee1fd8eca88c70dcc78942ad8b6e0ab422ece13084b164c78d42dd81ce037c06c8f191ae2509c6e242ad8b7a346c14ec25b1f0908be0d48dc4842312ec16e923f1e3103ae0a3814d00fe0eac781408da3ca0a2404680eb1a36402414e82ad1d9614a49af899f05820b7c78e8cbf19063b7c78a8f1703fe084491c822e8847346c07380e501b23c647778dc527d24eec39e8501053a14a4529935e8397072cabb43fb9e06346c122824f04a63b7c7778f1d2832241a1e3c6610bdd0d861bb8ede86530ca41b042ed85521a145c442dd896212dc78b84611e29041e1e382ed1e3603e44fc825d1a3605940838109021a3e8c1578e531cfa4afc78b8f1905be0b742d18dc5107a219a1e3c2ed08de568a1acc4f114e107ce12e81f286971f5c3f185fa851b4ed493c828c85df50c42fb428d8b4620e2010c4cd1a520084130868b0fb6505a13bcb8b057e11aa101c25703e5050612b8330805b132c17694751d820984016820305de43549e640c585be444a05bc02b273501461ac8b61009e02cc05b918121f5013e13b9469016e0c8c062804f156a2d9c10c8b0b094a2d843908ae102820a345a0805116ba59043e8840f1e8e0fac2b1841d04f652fc9528b62818b2d9c05b80c515c20d2c3e88b40818b02dc10c8ed1018a3b4a1a5cb6116ce1d0c05b82191616129440c8ae116820144b2084c1130a2b0c421814116ba42ac1f583c707f505065b384a516c21d0c10c8b0b016e2b8402884c12b9d013e5b08b670e8609dc10c8b0b094a1c84472840d07d60d2c0a0835916822fdc3e8804f078e3b4440c83fb930e02dc2528b610e42203437f832316ba19a43d6827b12be2d8c2ba86a4809f2d9c5b0874302820864585840d06b22d045fb898921221f440cb84a50e4209dc472834b07d602dc1d3831b1d5a1bfc1d2820b16ba09eca5e8b630d721f6c9599011009d0d6613b80b715c251a2062c68100a102de10c8b0b094a2d8439082771c4a031455a80b711ca2d9a05bc2191616031455a8af5063a12943d882771c4a2d8439083fb016d031657a84a516c2086413b8e25084635444be8943127e0d6437b80c5158609d439084251f2a28cc5b1822b2aaa413c5af4423818a2b0c2528af5043209dc7128b6116ce35444ba95cb1e82412c5af4359818a2b0c2528af5043209dc7128b0b16c21c841ac8b670e8635444c0897d081e572c553805116be18dc2718de5169d0d6610c8b0b15ea0c7413b8e25094a2d846a889751efa0fec1e640c5818a2d9c21183591569108e211806b04322c2c57a84a5131e2d82211c0c515b62d9a062c219161609b42528af504ee38945b087210e863d6426081bb12ea2a9c0288637018a138c5a7953d16bd0fee10c8b0b06b22ad42058aa70c8601421accf9521f5086603990fa82c31ae445540f1a2ea0fdc20a80f114fa158c67e823482830504553863700a1050613b9468816b1f9419787a080db01b405a861b217101b605a861b02c22e140368b810e46148429584d70c2a54845b78141159a12943e482190a7a189455a84290c3e0fea10cc0b50c3605845c2806d17021c8c290852b09ae1854a908b6f02822b3458a835915c218dc57f821900d50d66391852100da02d430d8b810a561d140b08b8509ae1854a908b6f02822b3458a801d156a12945a594530ba62dda0a0cb8517021f242cc84a5170a2e043e489e913da1d144c48987128624c43b186b90d7e1b3c3668a7f16ee2bfc1cc92e7162a572c55a8141081a582c035846303ea107c668406d816a13c4860861b00da02d427885e10c4a1292036c06d0c3613c405a835880db01b405a861b0c1e187c5ac406d82c202d4036861b170901b6035852b016a148430d8b4b09ae43a437e814113122ddc0368ab487f72ddc27b8b4a82c302d4278861b02c20d662f084a482c302d42788da4816b0b0c032c065007620740b080b51f222db423a860f16ae3e445b6882919561cec30f8acb18f22d242bb8359051f4134589416180ca14ac29081611f22578c7ad88290f861c2c826812f2a423bfc2114065903a019405ac6150949019616184e910421efc09683eb102a))) (q (ReplayFast.packedGroup 6 0x420c01c8ea30056394c0cc8e7d00863c6406884af096a3c5c66c8f1480731984013402d8486093c76f83711e05009e0168ea3004e3c6432c8050805b00b40cb83d71bf500b60058e13005a132c046402d804e3c640158e530016384c0808149007205b42f785ff0b3a1fa4099887b10f2232c0248f03005a0ae476f82030002093c1d140498056394c0058e13029200d402281f10ffe000478e80e9097a301a016c3350056394c0058e13029200d40228f031e9a07cc00080e9049e213ca1984bd1e2a00b478e4039804e3c6475180e70071009e0138e7d00b23a8c0158e530092225202cc4cf004e39f40b680fb00fe17fc0c9805880ff00ac72981a5045d016678184cf01f605b403f802b1ca6002c70981010bfe1fa447d8f4d27f6098478e4027acee009c2ce800b1c263a8c0218059011635c4282808c811700ac729800b1c2604040a487fb02650166013859d0056394c0058e1302020524021813310e6222c7518059099e022c2158d7081172f2499140599eba009c2ce8f91099e002c709802b1ca617fc8b6816d02de010c47e8f4d066a0da41028e08808700aca3c80d0807300ac729800b0122384a013d479099e002c709802b1ca659dc75180d1009201ac0e98f130b2e17d46ae8f150fd23c0c1fd8190801702fc06780bf00863c6407d802b1ca605cc0138197034a069c6e28f130cc64e8400540278056394c08280bf00863c6407d80270072133c0758130807302fc0218f190056394c78d93b51e2e198c72b402790f6232c0138f1b017e010c78c80fb02ca133c03f823f0056394c07580c727ce1fa40c983a11e05009e0138dc5020e010c78c80bf0992198c0d440278056394c08280bf00863c6407d8165011600e402c80d701b635c477782af014e3c542648505284601fc8f68e33004e29fc23f40a780863c6405f8165055e3c7443d88cb10ea00ac72980a71dbe02a478b84c303e2485478140a98d360a32053c0bf00863c6407d81650056394c0228d1b1c8a095c2618f1708b60a3441f869903fa08f417082d912e2147a01cc08b0056394c0a7887910ca21d408280bf00863c6407d8165008a4e4c16080a71dde0abc78e91df1d96097403f84c909863c5478b803908b60a346fc883f0d323b7c0fe823c814f00ac729814f10ca02fc0218f1901f6059402292cf1dbe091c78e84bf04a2477c9ca8c811d963c5410e8d708087031c05f802b1ca6039473e804301aa03e407680f3000237146b881a501523c6c0a784bb01ba145428c8f1722723c5405a887510f241d44328c81014e0bfc9c940b581ca39f402180bf01da37140548f1b0056394c0a780b481bb00ac6ba8e52815302fc0218077018e0f1a021c10d1b8a03740728e7d0116010c06380bf0056394c3308d251e2a04440548d7127b648b469940a98222010c05f8661021a37140728e7d17a61e5c09480a90e125102094c0dd005614447294111818e010c05f86611a4a3c5427c84b5021a37140728e7d0056394c0d286010152182c5f140a9817e010c330810d1b8a031c28a85190c92191c78b81c70151043602180bf02ca071433081fa816b04140d281308087010c78d84bb1ae2038c27e85431caa039473e940110ba23fc2ac85150056394c42c8877020a031c05a8197276a3c5c89c81078b223c5205ace7d017e00ac7299283067e008c0d295c31b89010e2a18e5501ca39f406380bf02ca00ac7298d1b008604a4717937b025a578439e80b5145a37140d2806a816b039405f9283021a3dac0638d1b0c5e071448b8dc50a323c5c05a835a81cb525c05f40cfa92e39f2063c0bf1a364a0c086825b26ad02fe0158e531d46031c73e80bf0ca600f49d240bf817e3a8c0678f1a818f02fc78d8ea3018e033e32b8050818f00ac05f866728f20344a808f6d00d502fe05f8ea3007a194c0158e53273a4e9473e40bf80a2346c0b48ea30cb23c6426782ef03d502362cb8f14807b039c01e8f1880af44e47f48f43246e1ab41b3404981be108c6b8403d81ca037c06c803d1dde35c46e2855f011900f668d80e501be03647778d711b8a4fa49af85010a0e294a015c02b038200f478180571cfa02fc33085b709364eb4709815328423c5c02493cf1e32033c0638d7101e6292a067cf03048a093c129824b07f63b7c7778f1d1d96041c78a40c782f240dc78a40bf9e3600ac0af81c12746346c23580b7853a52fa02bc02b292e384c9ee8424807b00f46e2802b06e63c4c1bb8edf059a2ad422582f2807b00ac0768a4b26da198422e402b9d4600ac01e86571e3500f60158653055a3a8c16e8d1b02c64f7473e803d296e075c0678e13275a4e8c78b80290046012402b8f0300d6067402f8f131d960e042aa8a410f0e1f1478e84b31e4e1fa4b2a4057807a075c9ee8e7d1d46118c035403da7ba39f47518dc5011600f478b81411c26054402b83731e26068c77780c71e32146429740579d4600f478b93dd1cfa37140cd8163017e3c4c0ec806a807b058c0158653055a24f2015c2ad1d46015c78b802b20820dcc73e8f13007a033c6e280b702a2384c7c283a9147d02de24882cd06c100f675182ad0056410473e846306e63c4c16e8f1b02b2079c445885f007a371404593cb06c100f60eb833e8057015c78b82ad005600f40eb9397297e568a01ec0571e2e00ac78d82111d46) (q (ReplayFast.packedGroup 6 0xaec383808082832c745958b190ade2c92099cd93267e2dea085cfa9221e042c1f1412980a203748704123821238b413c410d96260fc45c0407196762e040388b7c81f31ae46728ab48037006c579857900ae2bac0868b0101f22bbc26d874d101e1844b158aff25be2bf43e493910f5226244c2901d0c060f2c6218ab722462b4457b411f80362bcc080c60b00a103e607c8aeb00af015c8268afe81f303e400d82e881f3014407c8aed02020446317806a82030434580801b15e624641f590070c222bfa07cc0510c362bfc57d810d160200ec8918afd15ee354c3138af081771834028405780361844579401b8176014430b805715fe188457d810d1602014402b863315e204042ea852315ee1ccc3df810d1602014437c89871262242c2ea852315ee1f246e785f90036559412980f882032bf4080803b15fd040640e81230177188402bc05715da01b457d405780ae2bfc57d80bb209a2baa05dc05715fe02ec02892df15fa043458083bf2a4e2bbc30f8af109c21ce437c8c431312261455b893f1ea209b4b028af9200e52ac3128e4f07d635a429240bb80ae2bfc24e805715fe2bbc0808af102222bac0868b010baa4e444c389311216262445887c90ca6268c4d38dcf0aee3e047ed8cc504a6417c243848915f22bec9d58e0f18862ad49618ab7081a02ec7dc411195de015c0888afe8203015c57f8aef020204460868b01272226244a18afb2a4a43ac57b410180ae2bfc31b806b15de04345809391130a3d444c489430e722bac20787e715f654946218af7156e1efc13695a71089015e0868b0115de1d344d18afb00da1c8457681110c3e2bc43e890e9130e240c485893100ae2bf43d2941d0b0e56ac2bb8fdb0ba2563c7f894e315ee417c39a81290b36047c080886f039e15442c2804c8253165c0a04057821a2c0457d8aef00da2bb4088861f15e243a44c3890b120626244a188b10fa21384390881d0e9a268c4d385870f5e15dc980807315d6549c104873d0252583c55a840d00ae122409985a70282052408f886f029e1bcc7f587690aa237e20a7c303060a213a0a0ce1f0b36197c2378bf8826743a44c485930b4632bc6f4960b0c4a253428d8d8680af15dc2d285cb0b26164470d80571c3104a60868b0115de43a44c3890b15f2128c2478cc50b26386a086c7e115f60b0c57f8721116604a40358aef105a3e4c55a861700a2188c57984dd15d601cc086412982521914577412981ba2bec0948af10a9e10d431e903b15e62be4098c5cd0a3904a6314805105862bfc31a860d15e5048e028861715fd045e30f81118c2e0142086cafd1602043435f92d715f104365808afd0fc24734a4886d10e7e0fac82692e715fe0d9455b4107965201b45be4103aab2317207dc167130e260c48581a50b4d03e60809284816b101c05a40f5820223c2079c78d110d010e1ff80428043008474940ed881e28d200cc4050031024e29f809281d70e7c87c40e5839243d2020c199008103763188ada81b71ea45f540d1889e00ac22840cf9bc60af2061c813151102fe06d80c2814f1f6c20d409381de3002046c3ff06f1016607a8bc08057112c224802b00b2110c1af8f5b035901660e0805880ff58745c1405982be00ac8cf40499e0a3c8c3f68f248057029c049808d00b201240fb81f50892112c22182fd21ce01fc0358ab5114a00ac7c880bf018f368470640bf95f62bf458092a715ed00ae0fa806b011a012455a80a7114a01fc0fb805921ce024c224844b08860bf40058f051c2a3b3c1048df517e23964762939f04960a24953802b1189029e02481f703ea112c22188170c521f840538257113202a43dc40b58412002a053c7e1014d02a63c28bee812701242258443044e1f6c73695c104ca3f7490c408d809207dc0fa84490896110ca56832b07c639b4ae08477113101fe0fb805921ce01240fa84490896110c12e83cf0956023471482a7044e4b9c04980a700fe444c0358ab5114a002c7828d731c2a374402a8df51cb22fc4019834302a6035c545874715fe4eac4c487211286033203fc443089607d40fb804904ba0164873808d014e1124714809325ce089c1e7806b156a01fc452800b1e0a3a0c70a8cfd06d237d472c834302061b5442b9284814f18a481d8e070591024e8e28f910f1a48a2046c04903ee07d4224844b08861f943f08cfd0712449c8ed807f80d62ad4452800b1e0a3b847418e15048a01ee1a195c680b301240fa84490896110c7568a1b0ac608d43f28cfc80931124005830f03ee0a2c02c831108961124024807f00f6110c7e28187011a024c594806d0c424302049c3f12aa10236566808b8c362aea03fc5650e6a11ec28485130126502a03dc059061e0c440fb844908963e44024405980b2112403d830f200e00ec7c881f508860bf4a51882708da01fc310803b103a019414f407f9eb63e44035812f1dfe10cc20792a717a22b2a03dc30f08920164a73820880b311240054049864e048c01490d70651010e75683a50a4d00f616f8f2e807314cc175807b0a5100b6082814d185500ae44b8212804f09140ff8341113a0922005c0271e36002c2354027805a009c01c8ea3007a194c0158e530016384c0a48116805b009c01c8ea3007a194c0158e530016384c0a48035008a03440cc81a11cfa3c4c47b8001005a) (ReplayFast.packedGroup 6 0x69e0368b2683471f442bb87b7223106760bb88d4832351fc3334111874a04420c3c3a506461f9420e953282f3102c24780bd1b9105be9fa838c82d7107c355413f8e4e2daa031c72100c501e68e880791f3d0486a5f8562823b0a9c12e8ca681b708ac5344065800e41aa01dc06500764b1400d403b80762ad408e81210f9204fc1f5895101b6019209fd00700c9020601f85f480cb019408e8b2501021b14590813f1fca2aea09fc065164a047404086c5164200ec55a8121027e2c0c20692af23362bb209fc065164a020408e86c521d62c82040c11d02420194592803b156a1f240408abb06021c94801840d209a2c0a040c11d02420194592803b156a1f2420192e716061034af48987080a3e44498800b00362c846328337241d00ee0328121023a00ec20e80811576100c39d95cb061e0a5409f8b23163208ac59286bf18624e420a4c455017f0e54636408180ca00ec08e95e3003604843d5808100a21f2459287430e4a02fc37c898708264aaa05fc6b90d7e0f6201dd04d017e0474af1801b0f5604840408051007605249308b1116e60c7430585b516aa01ac31b815f0625052601d80bf023a578c00d8121010201443e486b920ba259c7a0939116222cdc30585b504fa2d5201dc0bf023a048404080510f92205401d905d12ce3d049c88ac914da2cda01dc0bf00761ae49308ac90266100c67840bf823a048404080510f92310c05f8987029224c482e8cbd0d72498456341498e4a0474af1801b0242020402880650f9200ec4c48987130a229c49f89311ea241741cc8cbd0d721b3c36692610a1a04cc4eb8b0f1ff60c7413683ed04160f4c5c68483053102fe09087432c760472040c121023a02fc20080810223107406840bf80ca02fc06d8f551605036e826812f21d902fe3e19123023a006c3d58121017e01ac0fa80db16d62b2431786250e56151c59b8b5509b605aa06dc7c32246047409087c9007639c43a186f90766280205fc7c32246047400d80650242103c05f8739164a2c845288aba817f048408e91230036103c18e87c90076208c414878d07d64b7449880bf083a49840998f24817f006c3d586df083a530a032c065029202fc06d87bf00ca2dac23a87290cd204b400d878d0242203c3108547166e1f0c26b8ac91e9224b480f826d04d604bc8da8ab4817f02fc032c0db023a04843e4882d00ca1854027904d025e05bc7ff840f022105be08e80db025a006c090882d00ca1efc30a804f0c420ce45fd416d95c2052a06dd123209a048441680db00ca04748e28ac9166e2dac588826d0cd228444c4939082930524028416b84da19a43e4880f128d036eaf180da829313c4b0340db8076036c30a90fa81b7471406d8621017d036e313803b01b604740908815209a0c4c00d87c9101e15dc2e88c69161a3bfc18e86750f0625445b4840909422ad2090c03b209a048416195e302d6019458b801b0292013c0b68b4d18f215dc0b791c510462b3c399871b16e105be3df8621092505b61618149009e05ac090862700c905ae1618b7e82931854090c2c3029204846124149824257ac5b8412182420b0c8268b1682430b0c40e81b716fe04845ad92c5090904860908c43159d048627092c5102604743d386690076006c18e8bbf024224b40b986091bc215d463c885082430c745df826d07da56ca08ec11d0e7220a4090811d209a00ec9628afd07d6100c1618acb16262d5c5c18c5f0f6e15e418e826d029205dc035816b009e43b43df8b6d0cd21cac3158c790c5e214c2548b3882d7048401d868682932c4c56590ed0f7e11e45b64121823a413401d92c515fa1ce480390ed09c20fac201878b0f7e3dac0b9812f15962db4136831d07a6234c84888a71e924ae4698411d80760a3c08e803b0f862b2a08ed5e300760b0c5c1812116ae27944f081490e6209b414483bf15fa0c741f687b722462db46548475041a1364341892d126e24cc7be88a911823424aef8b8d069a1034035811d0c6e3f2cb20814a829300ec59341218076183c59340cf875e0342065c1f507ae18dc0fa86430056077c028800105560b14028868700a21f2437c89871262032c238892681971d8482e408f82d2023a040c3a5010102fe3078b54810356d47c88f5b209a04bc005919505ae3bfa00cc149074a006c1d581f500d611040fc8447005605ac0058d2702de05e400c8bf1017e4db48878121107a008c5168081019502fe1d284470882006c0b7800b075e00ac0fc81f502d60eac0bc80191bea349c000836b095601ac1ca8e1506920d1c767816d010235cc5f38ab51cb2033c6f5874f060637441bb8935017a181405f416d83f20dac1d583a503ea01ac220802b02d628b4159816d031e0934a06870924860ad423d850880330eac03590070546006491e816c82f3002c05a8f9121ce08a40a7416f80160eac1d292e71ebe042c6cd814f9c2a0d1c7674149874a07d40358441088e00ac0b5800b02924b9ca73904d1a9615720a4c00b074a006c1d7806b072a229455a816f041239645f88df50292572c13a840f0f56053c4688b0e82df002c1d2801b07560ebc8038f9121ce532436f81331c420d1c76c822906d204fa0b6c83d06ee059e1798deb1569032626f80c882bf15dc14941539aaa0d146b2415186863a4c00d414f85e650dc17a414984ea))))) (q (q (q (ReplayFast.packedGroup 6 0x9c12c828e804f1afc4168cb7023209e4317804e800b1afc0138051000a01ac2078766800b001416e83bf0d7e009c028811906261d0c20f80cb00c2103455a830f0291018635f8a0718660e5406d4005877e1afc013805102320c4c12d829f086e09e4002864100d5001635f843702321f242078281200647f450381bf035e30cc4c2898b049e12c4074865b02b63d444448cff000a577c0d940278d7e19ac12d829f0f921d0c407809f004e01ac20790031ffe47f450381bf035e093c4c48987130a12c4074815b1ea233fc03095df063a23b499391a10b3e582c22f851727fd027e35f83bf0f921d0c40786f10e3e0b7410286ff00360c7404f806b081e3ffc4c389850b3e3d4418990ef0c3e0ab204fc2dd0e3e081437f801b063a027c1f586bf077e1d0c407841f017e2ad4af4840d130e281c619859f072a08ac5348312817f07d418780bf0899027e32986bf077e1f2404f871f05ba081437f801b063a25449728ab5081e01ac7eb8279196e0b44189409f8d7e096c14f87c9004e01ac20790031ffe47f450381bf035e2614258824f01d2297c7a88cff116a577c4b5830a804f0efc04f86bf1fda18ac0a58f110c5e09e200bc7c90e861c840138143283a0efc3f483eb07de005c00d86ff064604cc6e18b6882871c843d2897b130e513c40f95e900360fac0888ab4804f009c04fc9870df1009e35f87210e861f243d289151fda24c4aaa954317ba3124aa682450962056c1ca81b10286257404f81bf07d60fbc01380e9003652f467f83231332440c4e741438f4a24c4aa683951fda555411586bf077e1d0c4078409081e0e2403581430296167c1e086e483631e94498954d072a3fb4aaa822b0d7e1c841df87c90e86203c80190050812103c1e0838900d6167c0a1831281c72c5c144831104a21e9465887250e8e0c044be89430ed2229c14b80e312f624c448588b1200a1b3c3668a39036227d44f8826b0452052c11394e3029a0e4493f88791136090416793ab114a0dd40da4229962e0a2418882510f4a32c44be894311620c043a390050d7228e45bc8725237e2cf40dc95bd05a201aa113d58f029507f61308b7f18b62c420c8c29315922b3c1508ab8821b24344c283ef216241447a740a1958218441494089848a022203ac3f701a101a655a874700d201d4050829d18b62c4c12c8c7908b20a7439283f30f624c02050c069170501d65c1806b053a316ca538afd01e22c4a034cab500d201d47b9810c80eb2bf41f9829c80d3108481d80690e8e0c04210807516c61c9457e829d1aa225f44538943052e33940dc87692c2a02842a18b391b261dac59340698fc210841d2832300d251720bcc421025105be3f0883a8253469403a40798516115203ac63100f204a403a8623173d01d60948079207618a431681790c46312c5ea8c59091e02f4a45819123d6198c0b78074832307f4158819083fb375c758894d220e431a0bcc12900f218b43118c34825301e481d86290c5a04a43f08287156a05e4308823e82f32dcc5a380bd0fa6123c47a85ab045604ac41841298c5a18a481d80790c22093411f8249046a089c11484db0f3a434c4ac40758e062ff45cf8bd5186a04a420580bd00ea25e46e58dc709f2304a094cbfd18962e7c5ea8c3502f2316203cc63100d618a4059862d0ca6065c0fe8623064e032453181290c5241043f0903b00f2127a193c1970c5202cc311816f0cc61f8431681fd2076205c0c7802b107a00049b687b925ea1e340148327088e0e2cac586c30b2637c2193c0d12266059a0b7c7e1207618a4a52832b02de47220f9c7bb03e50c96766834f0bfa2a5444942838506441c1f4420d8cf201fc5c183ff066a094439387ad13ea27c43a38a290646082c6e18c45141219fc4a9815b0976299a03bd5510419016e02d8077078d016e330805b038239fc0b585f4850709fc8a7422184ba0a94110822508760a0a038c169066100ee01d8070816b00ec05a410d80760432188c03b2b21040e01d8102820f00ec08342098076082200bc03b002d0bfe01d878885e300ec2ae42ef80762fc2175c03b0dd10ba601d8b9285c300ec72c42dd807627aa16cc03b06790b5e01d8916859b00ec61742cb807637d2164c03b06490b1601d8cca858700ec5e142bd8076574215cc03b28d10ade01d85e0856700ec52e42ad8076543a151c03b21810a7e01d89e8853b00ec5c042998076315214ac03b16b10a4e01d8acc851f00ec5a5428d80762c5213ec03b16ed09e601d8b3a84cb00ec594426180762df212dc03b13d9095e01d8be884a300ec5c2424d80762eba124c03b18a5091e01d8c70847f00ec623423580762f82117c03b18f508a601d8c02844f00ec63a42258076101a10ec03b172d084601d8c0a841b00ec5f9420580762dba0eac1d505060dbc1f484eb09da0ccc017416586e652fc749408f82ca023a101c31d101a261c4c2895f10861bb20ffccd71986067c65141fda1c647ac33341fb963201b459b41ad807606b2044c045011107ce4429022807300e417841f18db608920f5c467005d069e0d38b7a83cf139c3ae82b683bf1f6c40c812d15c20f9495241d9887a002a0b0d02502c246fa0e4c26b114e13d414b41c79e1213f46b741c59e16164c70540f781ee06a20dfc74318c21d8a0dbd4db287e51140d4ce770ccd) (ReplayFast.packedGroup 6 0x464091c12b0bf1046619187db075e4a941c7841d0456140a074c0bf009e02cc01d80cd0579036e3e986bb01b6339420e8ab481b71a748098c3d003503361f88cb112ea3d0439787d10376340c5379641009608ec59b40bf8f5e02fc3d98204817f1ebc13082dd009e204c3b880b304da00ec128874300a259044c4894909aa26147a88987121622c43ba876f057217e43db82b70256006c39a87150f3e02fc0b980cd02d60cea066c173009e09b431d81e700d62ad417481a51f7102fe1ea8409254902ce028809b8c2e0a4a043c3af083a034411291d5142e029c2f885f30dba0f3c1da403b810e01ac2ce804f1026036c059803b1f2a2b5c55a801b08160c7404d8b9b084222ccb1f903b04f21e8c7d8827c8077026c01d8653057100ee329859d01b602cc043806b009e03a414e84210baa18e413c8107007602fc066820504fa2ad4509959d2b96061c3c6953a81d3469407441018ca606b2074c65301b61674059808700d6205c0278ab50816263c00d812d08421f841d2945d113e18e40a287b90d962fb206dc0db234a2ad206dc8b3166e013c043806b017a145420582c10b3a036c2108dd081b701ac4a6910723d6108471f40cd8a2a0b046e6894d220e47ac1db4087819a18f404380dc819b191413c84270252014481d827d04c2153c31e8131052902fe130848f0e96014414e85d50ee5027e57082b880ef1c8409f404f819a02b458b809f00a202fc06d804f025e2c4403680b300ee3324333856506a102b606687db009e02b4581806d162102b604f8051019a013c58280bf02961f443a6828d01b604bc58887212c8226244a187af0c224c0458483eb09c202b44018c8d08ad02b61dd83bd07720ad410480ad0459036e04f80510cc20334097963e819b013c582809f00a20a345888b130f4a02145ce89751e8202fc0a590e9162e25f449f9605161e1d4c3ee95cd12f502fe146809f091a0142027c04f0519027e32982d8813705e402840858062006c0aa803100360c8c39083eb0ac6046c04283110f920184582859904f62c3403380310036261caff8735025a026a030c7c90062006c1f5856302360c8c3908067025a0fc4030898704f618445628ac10e6a026eab2816c810b00c400d83230e420fac37f8085160a2cf459987c904f60182042c03100361bfc14483eb1d5a082c19187a50e421d1404d89ab135e2c5c58683f50f921b1433f88d9188a28246e18551010a254c066409b8e8a00c400d86ff074a0c8c04d8b71002e01840c387e51312261c55a88b112621034138809f22e20b3c035822b2131027e018801b0dfe273c4e9809f0d9e1b340c38ab50fca1d141f5821b0ac61e94390806705fa0c143b080bf126a4eac0a382b501962d4469b8a0a81971f940968819149d02fe00d86ff13a6273c39e856319fe4db4b2b861129c6048c5a88de10295027e3e487a50e4206fc5039003035e15442a6835681371d14033873d0062006c1f58ead0416158c1d287210fd219a436294bd125a24547a0895300c21d9417e811101a22ad420f8271041a048c24c8c791bc22d6a033c2eb0062006c1f5809b051a041c1918ead0ac64db43de82510f9200143aa81870fca2ad4af4840d131209ec0338205043e0a4a04dc03100360fac3d2809b00da07ec03b89b3136e1d141f88abb1d5a158c37f820b26da2c843de86c5165619fc3e485510a9a2824a7983571889026e04d814b0f9a55441f8803100360fac30d85d115763ab437f820b188a2c8204dc6330545018600b95e9030e2ad2018c06107de554403083ef00622c14027c26f05b100c619a82090e7a01841f78031161e4bb4161812f0c2e013c246814b21d2261c4348931161a538c1a1956480c300c419a820904fa018404d84210585026e204828d063a2a2c20f95cb0fca261c4c2806b156a3d444b982950136027c083409b863a2a2c4c28f5100d625cc14a8987013609e404fc6330eaa5734147409b863a2a2c4c28f5112e60a540c1817302ea09c44c389311216262445887c90e86204c14f87ab22e20c0c1828de1051e0f240d18fdb2b1e19bc3668fe080c30a3418e803104fa0cd4104806104a2572c55a95e9130a3d440c181730136027c08380bf00d6378415640bf8c6e0a5430582d0813f18cc32082ad00d5026e1468335041200c413e831d00c2572c55a82512bd2261c20687c910260a3c04cc9310f560cd42bb94e31246257c1a191f3194901861468061052a04a40804061825201443a988170c7218d431e810704f20a3c059806b2c1e1cf42ea8ab501323732018c69900620014161828d063a108435f828d0cd604a440982b90c6a3144147403187de0184018812905b100c603087ab07d60b0c018839501a1018620484210586203435f87ab1516281c0d789870b160cdc8d040318d7e4842013c7210f961afc3a0881f00c625f44bd80e9127e22f449895552a863124aa68047048612bc0ad9327193226aa002c27d0d7e1f243d48005051a009c0358061156a105c01882790b3232dc4c4828f242224fc1ca879b2aa901868db89891286026a018c005051a009c03084e7082e1d7452b871d0062262437c4031927e250caaa94fd04560bf401840618d7e1f243a1882f131224fc4a195550456018455a809b99ca4b9c1494061882e1d7404d803105ba29ea013c005051a)) (q (ReplayFast.packedGroup 6 0x1b4595801d0096094415984e12a4e013c00d831d0f5e0ebc59e88130b9617c41728b791a3a120432f8b8e80c300ec02182510c4255a202dc6690cd6081468e827c80971f6c1d7812d07fe28a48ea85f104a9010e3e8801d009e0184021831b0646006c1f79221156a572c3d887d1009615dc101404380860074027805b0812103c20686ab00d62ad40e0830f212d016e03080430fb60ebc3e8801d0b3a013c419810d1312006c45883ff00b608ac033841f2cae0704226830f042e01ba033c59d0086013c030810d003600741ff805b0456086c10a87d1007601ac09092a5083a2ad411e8983017a28a41ff812d0fb60ebc03382b905ae125c12a406787fe0ebc749812d0fb620640658a1d011a023a030c043075e1f4400e804f102609843a1806100360c74033806b081e2fdc4c389851ea201dc115857702f6068c60c827d0df60814ae5823921de1cdc0f98ab50b9603ea03bc04f00c2006c00e804300ce01ac207819d052a0ebc2ce8077156a0c3c13a841d05ea0bcc1c481130e220394304407784c21d0c033806b081e2fdc4c3801b033a0a5418e87db075e1f444a88a7307d605cc03b838f0f3e0cbc19682bf0c1101de485831d102604ac2bb817b1832169c13e82050b962212033c01b0fb60ebc3e8841f00ce48641c480a9065a04ac09c8f85038201dc55a840d12a20fac22680c7062a07c4142407784c21d0c7eb95cb04f209f465b848f0d7232e42d4406780360c743e8822b00ee0fac9108067156901de20f80ce80df0bf4187965115690186021801d009e1bfc030841f014d0186514820b0dfe081409682610e8601ac2078bf713124244650871f1e79016e19187db075e498c84d8165071d010e021801d00de0ffc666806f003a0ffc2b183a514520c8c03087d1009e010c55a840d0e9e3ff44c488b10076167420f816500d6016c17e802b055247ec7f580b9045607fc6c6838f031e04243ef87e50c421d7a02dc03b003a010c030806f0b3a0ffc514820b0ac6086c1d286ff042a013c22b81f7079e016c923800b083e01ac2ce81650ac60e9419187d1156a10343a78ffd131242444c3808b0fca032c1c7822b130602f403b829d040a098438f809880ef2624848807701322dec5b68b39297a1d5464284ee813301ac2ce809902ee3a2c71885a30ca23214742409996aa09ec5a8408b8fa2204c03181330dbe52f47328f0d1e723a346a28b6d0fd61684708406f8fa2013c021806f15690226068801908a50186030841f0086007404483ff19990226030841f0fa2013c0218ab5081a1d3c7fe89871026006c18e895101320b2a043c04f00df006c4a882e100620b2a030c05100d6018430b829c80c31f440278043156a10343a78ffd130e24c400e80610036034c4a8803104c1018637f80610c2e0982030c06f0c2e0812021c01d00c2013c00e8043083a0c3c08685cf0035019e7eb82792b961a8413e40438086014400e861700c3572c0314043803a013c030840f00d63f5c2a381f50812572c021801b063a018c1f787b100ce2dcc1d8862516a9019e3e8949e80c70984002c0050539010e13a830f07fe010c86a4061803a013c207806b1fae10242a381f5061e041c0d387172b96507400b83eb1b220b8200ec0610116019c00e80630fa20224043826080cf018403187d10076013c40980b5156a1d3c20691e3131226147a880bf0116316c034830104ca019cabe81c88117022c14940bf83fa2b2205ac061016a2e4413040b580c2018c0278743016a061c05f8017000902fe565829d034e1304308806b0c762d5a05ac2dd00c61f44027801b0412089468b80b517ea0a7205ac31d0fa2204c5fa80052ac23142030c0630fa2013c03082610aee02d414e80050ba202fc55a818724c2006c10482250d72345c06140bf8ba21ea403187430526013c20695e9255e24d461d81af130e261400d82050d9e3d4409687350642559205ac06104c2018c14987d1003a021e05a812d05ba013c0439095156a1ae458f406180c600740278061017e316c0438ab4817f018400e804f00c61f443d78611017e021c05a881900762ad40c883eb0cd9018600e804f0b3a00ec03187d10f5e184405f952701122b245658017019a2ad40308190819b1884a554089809e022403140bf96aa2b043a1872107e24c02031c03b16fe00ec5678251009e480400e8063016a04b401d8acf12fa250c84a808701f1018e027803b159e09b4188801d0ca6204c5c180e3156a018cab0825117061e94658897b12623f6a031c25117061e94658897b126225f449f89750b3a31e439789f513e218745bc8c490fe23c443a08a392aaa3a1c2ec85d7048a018c18484f329c9007601d82bd0166013c00e80898f5e033200ec051017e02d419a80b3009e0a7c14e82610df200143a182dd1312261c0c388b11286242c4988ab5081a33944aa801d2b1e538c3668557011102fe028803b01d2094413096411312250c49f88b12122096c14f87e90166013c08c806b083e02fc102868301b6006c13e9263030e08ac55a840d12a902fe0278051016603a401d825104c2046403580bf025e103455a8e5f04fa048c18d815e824700ec1289641130e242c3e8812302d504be3ed9641130a3d444c3890b0fa24b1c00d81232cad0466b2089851ea2261c485898911621f4420795df0036) (q (ReplayFast.packedGroup 6 0x36bc0418045005a023405a8ebb018612bc25a8eb11d5e118492040c3806621249d59075066a50147608eae816b00ac75a8d611b5e020c3b68033005a023425e8e272756216419a9439280a521c2788eaf1d9a11f204fc02d0123097407e8318811f107408e802c806f055c01a83432756176c1e2402d805a10ec00584151d5a0822016c4150512023421d800b005600b447b809f0122390474a814d006e0d04125839b11862314439886b112e084c10791f70cf2003474b8a61032e023c6d38062811f23dc0158daf00aa023c06b8e2d1ac1023e046843f00564eac255828502d23ae404784b1190e3ac2048c02d0122042451481268123027c01688f70512023421d800b0056055c048834104960e6c46188c510e6225c107800d250a018c5308de88123391c6d98dff033e0364048409f805a23dc02a8289011a10ec005843f005628a41c08f850d12027c0ab80b51b6637fc06c803506864eac1e284ab0bb60a140b18ed6816b0d041cd88c510d6225c061409f9d2a3a5c6fb8c730e1a47da016c09f083e0c3c144808d0876002c210802b016a00b4850800b00d62ad4027801d00360bbc170898f063a18cc15683a6816b3e141c080b502ae27ec344839b118a21ac44b80c31bfe291c73a40c3841e47dc00693851c0102d66fb8e7300bf017c74a402d9b1a02d41a0824b043a030c720802d1ce5030e12581570736231c447861703d102d674a8e471b660c3473a409f88763ab2046c41f00d610fc0468d6f00563a840cb809f018637040cd8e7b27ba02d2061c2e326fd02d621f8197011a35bc20a8e2d0389023621f802b011a02ac04f80c3005610fc05a40c38b6e030620a801c817f16dc00e40b59d42195c78540ab883e01aa046c43f0056107c046806b013f3944750867d033223dc73d408d887e10ec005802b1d42037c20f809f03de223483a808d051210549b68e930411027e6888159032a43140708f0a811b4ddc0518e7b010623dc6e0408b82d20a12040c62b0039018e7378df680b34744064405781a200fc22a404994c603ac71f403f815600fc02783f907ee01640cb843b00560bf41f580730432015c0248411156a02043a182dd010e10a403140878f62507498087cf08522dd2040cb7b04c22b243e487ab08521cbcb049300809301245bd8261291a2b22024d64d0e860b744c489430ed2150c0408bec807f022c3f487c900b2103c1df8197013e111421d802b05fa0fac7828eab024a47644a189851ea202d40468743010e00fc05480c91e4605cc3f683d10de21bca01fcf0502ae349c17e8a3d01263b8438e8047048a1da43b294fd01ce12f435c82330092226c01f88410c9e494c4eb408d87d610ec015840f23b226144218d27032e02343ba82611e8e207c0b9871d0192024e0498696816b103c09288b104e23de40cd82d2811b47644c28f510f920fac97283cd0dee5074130408b811a0a7402c840f088a10ec782802b1d56055c046808b00a2098405a831d063e319c76782a5052502d61f5840f024a250c0cb82fd05021d0c76a898502e63d4471f80c9079a03bc37887690eca150c35c8bed01e64eb490c82df0279022e015843b088a0fac02c840f024a348c7558f05123202340cb809f05fa09b404580b504ae077c14c40b583c602d2045c26d081e049445395df0872432c82a8743131a022a05ac943114e203c1f5938b118a41d413087430e4a5854a668e230149022e0458d1d048d02360d58059081e04341df803b023d016605580b500d6016404680bd8c6e0ae2043c30f07fe021c55a408d811a098405e863b057102f65bd87a507d62d1c564854707f9016605a809f00d60bf41f5874300a202f4046801d18f20b7440d83f700ae20bc0268989130a150c2a785532122210c6a8829d00c609e41328293177e1d5410280590ed502f63a1863701721c84a0e860d16ad02e63058294816b01ac05583eb00e602d400d8225009e0c7418780c0816b10ec56a88ee81570af404fc09f050e027c05a88b31e5e2494015843b015202ac02840b5887605ba055c09f102e10ec01587030eb2266c0649635112603f450a85688153298c9ee80c8813f190c04f80a780e6007204fc643011a1914015809f0fc201442188324813f190c00e4099a6da387a047cea11d72387475d408d87f20072045cb73204e08ba042c18503a901fe085820880ef0fc42854075829e002a037c3b900e9012e2168128808727246c5401d803a052a01dc01d0076052a013c01d0296009c5c1803ba306027a013c251003a052c3d28027159e0c440718cb1156a25f449f818706460e9420e87e7291e2de2013c7e9025a00740a583ff0dfe01fc3408ae1074a3a4c3f38c6b031e333c746952d149d0076021803b057a010c01d82512ad2009c021803b16fe012c5c18251003a0ffc00586210109019e3098b2a80c318940354027808600ec5bf801b004e00ec0218251009e263c03586250565009e021803b05de006c128804b17061e9400e8289156a572c5bc80271471012e021803b057a018401d804300ce2dfc00c81f5003a16740368b2b0fb6012c17782b32a4e1384a3086630e7a563405581d91055019e00e804300762dfc030806d16561cf402582b30b0e019c27095270fb60ebcb1f84730cce472c27f87bb09a2159c312817080cf010c01d8b7f00c2) (ReplayFast.packedGroup 6 0x1074015802d1b5e328c003800d011a000c1c08db9048a055c02a825d0876002c00780e1052200246c38ddb1bae00d41a18bc6801f00ac6d7800d048a01546ee803726da361a006c11d0ed900262dc9289024200a4a434007811a00ac6d7815700aa000c016825d0876002c1448317054e1db46a783811b7209140038dd71cd237740048d87068632ec92485df1ff1002665194bf0b7e02da003c08d005a000c1c08db9048a0a9c6a7802b0eda0a246d781570876002c0038d8706864924462805519760e8c25984ad0fd2377c9258dd2800f00b41538d4f006600ac3b68289011a36bc0ab8ca300aa000c070815d070237746dc84b1048a00248418ddf055e062a001c02d04ba023421d800b00563a940108289061e0c5c15382a90536004c0228003032e001c0cf800f012600343b68d8d06ba3ca401982530022080467e80f500c604240178dd709663f4c9d587ed066a53846ee402f9f7a02740f5401184a600cc0228ea51afe03d403180091bae00446ee84bf29fd00460b48c7e801300cc13993a710b20022007cca311ee1b1a006c0030026001c0cf802b00420c3c0cb802d05360aa41538289011a3a9421d800b0842024c3b68d8d06ba003c6bf824501ea018c006802f1bba375c1228033008a12c42d18d15109a0192007c201070627e47e684151795001e0158021061e000c0cb8013005a0aa41538289011a3a9412e843b0016108466b8d61012600cc3b68d8d1b5e020c051885911be21b443b8da71bee001c75d800d1d72004409a800f005e3ac42588a5f092a091434c8cfd1d2d00be01785391abd00be08482a90fbd004666b859d223a131c00882e71715000e009802d00420a9c187828900560234752825d0876002c210802f0eda000c66b8d611b5e00cc041817f0146145442c886d10ee369c09b8df70b3a001c75d800d223a357ca54846717150036269808a800f01141298e271d523ad40388eb880070114153828900160f6c445888d111e21cc44d907510d6231c6d388950072001c64b8d4f1aaa04244578a6105f21674001800d0a2a00f46b3820106f60e0c02082531afa1e1c7e682770f4101068218d4d0736175c19a94e11af500f62ce82450462410c34c848b0956129c6bb40399ab259646d1402f805a008415482a7005e00f406f858d192e00e201ec02d00420a9c015802f1d320aa466b8eb50073076c01c402f91ee004c0168021054e0a24046802b005e3584739810526ee41a4530402f805e22546ac402f87b6001e4469075111621cc051800714c1004e0168021054e0a24015808d1d4a39046ab80df00260794446907501464de40418e3111ee365a009c02b1c8200b401082a71aae037c0198cc305520a240468ea50876002c0cb809300aa365c04180a310b241d4463888d03de004c1008e49048a0102009c43b001602340158197005a00841548cc3012636341538d570512390406f8d970106028c42c886d00ba011c7529075111a07bc329829b084200f40178b8b00261394985405d81fe04249c28de8807b00ac0468ea51c8200b401082a71aae037c14481970552330c0498d970106028c83a888d03de21644638055006610ec01e800a808f00ac0468ea51c8200b401082a71aae037c14481970552330c0498d970106028c83a888d03de21644638d8d00aa00cc21d800b004a2a3c01ec03d00832134255828507360e841a185e31bd205a4731403d84a609147328fcd1c910086016825d083a02d402e808d008200f47248245008e00ac720808f1aae037c019841d1d4a365c0108849210641d4329943909e237bc720865904450086020841d005a10ec21f802101223982010ccc3097a12d47328e5b00423b0202ec08d008200f47248245008e00ac720808f1aae037c019841d1d4a0794b08888d111e41d403581db1b2e020c60294390a8a13c473094511cca09cc25c8e5d2462396a01ec02b008239040478d5701be330c20e808d1d4a00b421d843f04024c8420f8335007a0794446888f20ea231c1cd82531cca514401082ed1f9a398472d8a8309f650e46cb403d805a14d421f841d19fa34749908335082a107c015843b0ac60e0c0208e41011e355c06f8033011a3a9404f825307360f144648653039e397401e80551c3a1ac4731403d8a7600f2020c02d011a00ac020825300ba0e0c20f84150156027e51e9321025a08047948d8d03fe0bb47e68207179501760468041048a094c02e809f083a023c016802b1dd2359ca288ee5018635fc6dc83db0106223483a9405014a0d6477140c3883a00b412e80b4808300b4061909f066a027c047802b011a3a941cd88c3118e21cc4478041018e0f6c7e4876d11ee3562063c08d005a030c84f8335087e10ec71b809f083a09740cf83190056035407780fd078a03246c640c3813e011420e808f00560234752802d04ba10ec005834f1d9a0c646c480d501fa03d4061819f06ba363411180630066031c0f780c9a73a062a063cea5111e224471394331e521a2c6e940c387b6223c463839b083e1054164409f883a023c015808d1d4a00b412e809f016b03bc18c409f8056358466b802d011a10ec21f876d013e3ad405a8253048a3aec74b8201264214d41c18dbf1f9a0084749867913c63ac489583ad1d5e072c22d84fb11c6185c10840b5805635843b6809f1d6a)))) (q (q (ReplayFast.packedGroup 6 0x105c05840398bd200e200fc61f00a215fc08b825b053e00ec1288055053a1f24319810704f213842a79391130e24c482e84711b9e1b3c3668101124e0e5402b86090c6e000c613806b003e078202ac073003100ee01b803a809701a456540458dfe24ec5a840418c02012a01ac00f006e006c3088030806746dc208898902c222c48e7827880230074806862f003a10bc312803704fe05cc01481bd002607440088e390be617c4403828b00f20bdc3fc87fd29da252c608403185ba2d6c14a8b5717662b0200ac301187e2b3a009c0290ca6199c9ee817900fa00c400a81d303a21894317801d25ce0004a37818102fa05cc012800d002201b4009806107ba11141fb926b031a4e7489c8bab00b600cc1638e77006a1a4418c403585f608dc11582c5059a0acc35082d68067352402a909f290627f46ad8d9504ce44aca72401580d600a4333807d003a00c400080150c420624824800301510056014866700fa00740188001002a1e4c03593dd000602a488982db07c2011200ad0150052199c03e8031000201ac9ee8003015202540628015072500c6014817905fa05cc00e92e70062074c0e886250c5e0284012801106022ad47fb926b01ee50fa018c025003a01ac97380290cce05e417e93dd184e0e5401a8301156a09fc20b928b05aa3a0485381a1108d00a60b9865300820374312862f0c56009400885650ace020401482fd0cc600c40c98c2680630104317802500da020431581cd0c4a194c06e81d3032e00a417e94790cbe198c0b992e729b6028482d816700220c1c18085670aca2ad413f8c8b28fe1504613805515020db40a3910d07d600c4663911d006619ec8418ddd0962375a020c05d008201ac01482fd28f2198c9738025006e309c1ca803506022ad420b816706ee298a01acacb159e02843e489770c3e261c55f893129c500a62a1865302e600d406e86250c5e18ac040802925ce0094030cc7905ba01345ad8b3d169a136c3a2902b261d00a601a80010102073432980dd0cbe0034014844510123a441574035806a017632f8038806b0104a3c86630a86017409480350c42187c303802518f24b9c03582dd009a298c0008b83167a2d34a2f834f085254e201ac129008201aca3c86630a860094531810f2476452401a83eb1ead00d600d92e701420acc97382dd009a1f2414e803500d1017600180008083003c020818e80b737040e38d6f03863c1a029c421025206aa023c0f1003900ee570800e807301cc8ea800e806b1d0c390808680632d241478bc5169900460368010803300ec007c025006a06b401c801b009e003c0358019008e0a5414e803112320944025c1790571011e00d804f003a003c035898f156a011c02880d30c1a4b045ad40478036013c007806b02f2034cab44019803a003c027801b006a012c02385e902f21f640358019100a1eec0698492808f0fbc0358051131e2ad47ca804680970a54007806b003a013c00d8035035a1f640bc866103f207dc00c8251100a202402d87430f460dfc2bc827d0f9e446201ac0350096006c027800f00d605e418e82b3081e0434b26829501da2612025c0350073187c00e4035803a0ae401a80390c6a094201cc01b003a003c319801f80d61d0c027805108720a4c14089851ea226244a1840f003a15fc40c831d04f2041c2a7873d007205cc88583a721de0fac0188ab504d20a74187960f05761f6413e8cc1003e04546958204807337840834035803a0ae42bf804f00360c74007806b0f620fbc0698d51131e25f455a8943009618cc0368b2b1ed60144390801d0c662cf40dc82fd1a5a1ae42a7806d1656013c0b98077226e2b3c2048a872c1e114c5bc861d0072007c01a87bb16e1012e31a801c808f01ac155831d01a60ab476a400f801e0072022c38905be298a020cae1003900fe55a8301052500f6498890b29c6563c1ca812b263d00de3f08f93006e2ad201cc7110e063edc7e7870124e253b201bd2e700960094028803700020c0404d4037807e524201ac81900a500be4168d68805b0fc40dd4029883201ba012c02f004a2ad40148197005a4b9c01a8b7f006e1f4413087af29ce10a41f58b730e924c043978ac8804b00941df802d805a007201bc02d168d009601a8b7f005210440128621006e065c160803903aa441c89f8b368073105401bc035015a2dfa01ac179004900b61308611005900beaac8260805b1674012955b16a90026004845680530094130861100c2040a012c1ed04c1008e088818707d60bfc46b40218006003431e81290571004e4ee85130023050458d400d801a003e31580bc801b0024131801d000600aca7394ad00e60c641ce80fd0351002600180d0800f019c5ad40038156065c00382e31e5e000c52088f70702023421d800b005600240068cd719f6333c6a1824500f651f46598d3b297e196c3138050801b10fc21d802d0006065c1be8385001a05941b1835502764e8a006c02d0006065c0038a4105c63cbc01294870552025a004c0232759001e0038415017e000a003c08d0056001c001843b001610fc9b681511bed001e21d800b011a10fc003811b02a1001e0018009000e0262004c08d00060e04122936d1c01001e00380d900aa00240468157005a2eb44478891118e4e541d092151c321fa49258e2080134db40014007832e) (q (ReplayFast.packedGroup 4 0x2cac5678c6f006a2dc45de84e10e6a3dac0db80290a1d004e004801d25ce0b7401b8ab50096005401f400f8016003c0358009003a4b9c001844500560cac024801305060d3c02c40138056002400e801900264032005c01f0036002400e8037001e01ac973800b05e20084068931d00fe097c6f6807480430024060401f801e0024023400f8012007420c81f5001e0fdc0108c20801f002400e862503ea10640cb801925ce01b4329801b001e004400b84450026088400f8f85205e075c0578027004639cc750805f1bed008e0f48195111a41d4011402782a635ba011d43923d2368a00fc1f50026002400e84190c4a4b9c00b81dd147a0e22008c0090021006600480a6801f002400e8037001d005e55a800106020282007c02101110026004801900e600260118611003e002401b92e7001e00c400d400f878600260118721003e003c0278033004e00245ab80170d020c8c0c38ab5005e00b44728ac107d60112004c00f0066009c096804f003e00e4040806b031e24640bb87e7074a0fac6678009143a3a4a01cc0bb004500ce0298023803e0a54020802300a2007c05c402384a2007c14a8039053a1f24315806b0df2261480e8f510066003c02780230c4e2ad43c0827880670a7437c8989128600143e4874325ce0b741498033156a) (ReplayFast.packedGroup 3 0x1d541a58386802b002400e803700d6006400792e700960fdc00d87ab002611141f582fd00220b7463c8ab50e8e194c4178411009a25744c38eab1e0a400c12d829f12620e5c0214013801e002400e92e70016188400b40118032003c004801d006e00ac000808907d6004a007c009003a01cc004801d29ce0fac0058009003a4b9c16e91750036188401b8011001e09445c18acf18de001c2348b70801f002400e803718f21d0c4178985108647fc21480048017002400e8037003231e497382dd003e002c1f5800f0002004c13f8417002a1d0c4178985108647fc9458004802b006c004801d006e4b9c03682511706))) (q (ReplayFast.packedGroup 2 0xc01f8000801b001c0358009003a106404282b88017002400e8037057a001e004801d082a003c0058009003a00dc973801100260d3c766800701a20034131806b06a636240548666800f002c3178019001e002400e92e700960fac0098ecd069e0bf4008800b0c4200dc00a8251000e28e42af8b790cce) (q (ReplayFast.packedGroup 1 0x2c006819707be59044c2884325ce00040598f5901e2006a000c009003a0064005800700a200340cb83df2c82261c002829d007a002400e92e7082e) (ReplayFast.packedGroup 0 0x4a002400e800700a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35765 : (runProg 6 (evenMask 217) (s35765,get4 s35765 0) p35765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h14 h42 h46 h64 h78 h91 h96 h106 h111 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s35765 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3099 u128 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),Z4113,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1539 96),Z5570,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2295,(R (R Z7106 u64 64) u128 128),Z2295,Z2295⟩⟩,⟨⟨Z175,Z3443,Z175,Z175⟩,⟨(R u117 Z1065 117),Z4674,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1762 u106 106),Z5962,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2584,Z7368,Z2584,Z2584⟩⟩,⟨⟨(R u1 Z389 1),Z3707,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1186,(R (R Z4798 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1954,(R (R Z6489 u64 64) u128 128),Z1954,Z1954⟩,⟨(R u53 Z2736 53),Z7692,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z639,Z3880,Z639,Z639⟩,⟨(R u91 Z1384 91),(R (R Z4901 u14 14) u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u121 Z2123 121),Z6885,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3202,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,Z4220,Z911,Z911⟩,⟨(R u96 (R u91 Z1586 91) 96),(R Z5694 u120 120),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u111 Z2429 111),(R (R Z7172 u64 64) u128 128),(R u111 Z2429 111),(R u111 Z2429 111)⟩⟩,⟨⟨Z228,Z3505,Z228,Z228⟩,⟨Z1108,(R (R Z4740 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1813,(R (R Z6098 u64 64) u128 128),Z1813,Z1813⟩,⟨Z2639,(R (R Z7443 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R Z487 u78 78),Z3741,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u57 Z1254 57),(R (R Z4843 u14 14) u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2001 u47 47),Z6581,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2755 53),(R (R Z7786 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z711,(R (R Z3984 u14 14) u78 78),Z711,Z711⟩,⟨(R (R Z1419 u27 27) u32 32),Z5034,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2193,Z6926,Z2193,Z2193⟩,(R u121 Z2945 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3323,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),Z4390,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u96 Z1638 96),Z5737,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u111 Z2445 111),(R (R Z7201 u64 64) u128 128),(R u111 Z2445 111),(R u111 Z2445 111)⟩⟩,⟨⟨Z303,Z3570,Z303,Z303⟩,⟨Z1129,(R (R Z4760 u14 14) u78 78),Z1129,Z1129⟩,⟨(R u68 Z1848 68),(R (R Z6230 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2672,Z7510,Z2672,Z2672⟩⟩,⟨⟨(R u91 Z535 91),Z3791,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1299,(R (R Z4869 u14 14) u78 78),Z1299,Z1299⟩,⟨Z2026,(R (R Z6686 u64 64) u128 128),Z2026,Z2026⟩,(R u53 Z2807 53)⟩,⟨⟨(R u111 Z738 111),(R (R Z4015 u14 14) u78 78),(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1448,Z5185,Z1448,Z1448⟩,⟨(R u111 Z2232 111),(R (R Z6991 u64 64) u128 128),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3384,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1012 68),(R Z4540 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u65 Z1689 65),Z5838,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 Z2487 111),(R (R Z7282 u64 64) u128 128),(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u4 Z346 4),Z3633,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1162,(R (R Z4779 u14 14) u78 78),Z1162,Z1162⟩,⟨(R u117 Z1905 117),Z6374,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2714 u120 120),(R (R Z7604 u64 64) u128 128),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u68 Z580 68),Z3839,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1336,(R (R (R Z4885 u14 14) u78 78) u120 120),Z1336,Z1336⟩,⟨Z2061,(R (R Z6792 u64 64) u128 128),Z2061,Z2061⟩,Z2878⟩,⟨⟨Z765,(R (R Z4037 u14 14) u78 78),Z765,Z765⟩,⟨Z1495,(R Z5308 u120 120),Z1495,Z1495⟩,⟨(R u42 Z2258 42),Z7037,(R u42 Z2258 42),(R u42 Z2258 42)⟩,(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3103 u128 128),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z859,Z4134,Z859,Z859⟩,⟨Z1553,Z5660,Z1553,Z1553⟩,⟨(R Z2346 u110 110),Z7123,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨(R u1 Z182 1),Z3465,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1076,Z4682,Z1076,Z1076⟩,⟨Z1770,Z5990,Z1770,Z1770⟩,⟨Z2601,(R (R Z7387 u64 64) u128 128),Z2601,Z2601⟩⟩,⟨⟨(R u65 Z418 65),Z3718,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1198,(R (R Z4818 u14 14) u78 78),Z1198,Z1198⟩,⟨(R Z1971 u110 110),Z6509,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2740 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z645,Z3884,Z645,Z645⟩,⟨(R u91 Z1388 91),Z4915,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2131 u106 106),Z6901,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3208 u110 110) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z4234,Z916,Z916⟩,⟨(R u91 Z1590 91),Z5699,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u111 Z2433 111),Z7180,(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨(R Z254 u14 14),Z3534,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1115,(R (R Z4745 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1817,Z6146,Z1817,Z1817⟩,⟨Z2657,Z7459,Z2657,Z2657⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3762,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u121 Z1271 121),(R (R Z4847 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2007,(R (R Z6626 u64 64) u128 128),Z2007,Z2007⟩,⟨(R u53 Z2759 53),(R (R Z7811 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z719,(R (R Z3988 u14 14) u78 78),Z719,Z719⟩,⟨(R u91 Z1424 91),(R Z5047 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2214 u47 47),Z6938,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3351,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),Z4472,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u96 Z1646 96),Z5791,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u111 Z2449 111),(R (R Z7226 u64 64) u128 128),(R u111 Z2449 111),(R u111 Z2449 111)⟩⟩,⟨⟨Z327,Z3585,Z327,Z327⟩,⟨Z1135,(R (R (R Z4764 u14 14) u78 78) u120 120),Z1135,Z1135⟩,⟨(R u68 Z1857 68),Z6270,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2679,Z7522,Z2679,Z2679⟩⟩,⟨⟨(R u4 Z548 4),Z3805,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1307,(R (R Z4873 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2033,Z6716,Z2033,Z2033⟩,(R u53 Z2817 53)⟩,⟨⟨Z742,(R (R Z4022 u14 14) u78 78),Z742,Z742⟩,⟨Z1459,Z5261,Z1459,Z1459⟩,⟨Z2239,Z7002,Z2239,Z2239⟩,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3412,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1023,Z4602,Z1023,Z1023⟩,⟨(R u65 Z1700 65),Z5846,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7298,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u4 Z353 4),Z3645,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1167,(R (R Z4783 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u117 Z1913 117),(R (R Z6397 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R Z2718 u120 120),(R (R Z7632 u64 64) u128 128),(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u68 Z587 68),Z3859,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1340,(R (R Z4889 u14 14) u78 78),Z1340,Z1340⟩,⟨(R Z2077 u120 120),Z6823,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R Z2883 u64 64)⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R Z4041 u14 14) u78 78),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1499,Z5401,Z1499,Z1499⟩,⟨Z2274,(R (R Z7052 u64 64) u128 128),Z2274,Z2274⟩,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u57 (R u53 Z3122 53) 57),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,Z4166,Z887,Z887⟩,⟨Z1573,Z5681,Z1573,Z1573⟩,⟨(R u46 (R u42 Z2354 42) 46),Z7135,(R u46 (R u42 Z2354 42) 46),(R u46 (R u42 Z2354 42) 46)⟩⟩,⟨⟨(R u65 Z207 65),Z3472,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1090,Z4698,Z1090,Z1090⟩,⟨Z1787,Z6010,Z1787,Z1787⟩,⟨Z2608,Z7401,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z427 65),Z3725,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1213 96),(R (R (R Z4822 u14 14) u78 78) u120 120),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z1975 u110 110),(R (R Z6532 u64 64) u128 128),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2744 117),Z7739,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z649 u78 78),Z3910,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u91 Z1392 91),Z4932,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6909,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,(R u121 Z2937 121)⟩⟩,⟨⟨⟨Z35,(R Z3233 u64 64),Z35,Z35⟩,⟨(R Z941 u27 27),Z4246,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1594,Z5717,Z1594,Z1594⟩,⟨(R u111 Z2437 111),(R (R Z7187 u64 64) u128 128),(R u111 Z2437 111),(R u111 Z2437 111)⟩⟩,⟨⟨(R Z276 u78 78),Z3540,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1120,(R (R Z4749 u14 14) u78 78),Z1120,Z1120⟩,⟨(R u4 Z1827 4),(R (R Z6166 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2661,(R (R Z7473 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨(R Z514 u27 27),Z3778,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1279 121),(R (R Z4852 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 Z2012 111),(R (R Z6650 u64 64) u128 128),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u53 Z2763 53),(R (R Z7832 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z3996 u14 14) u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u91 Z1429 91),Z5067,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2219,Z6957,Z2219,Z2219⟩,(R u57 Z2953 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3357,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),Z4494,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5801,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u111 Z2453 111),(R (R Z7247 u64 64) u128 128),(R u111 Z2453 111),(R u111 Z2453 111)⟩⟩,⟨⟨Z332,Z3593,Z332,Z332⟩,⟨Z1152,(R (R Z4768 u14 14) u78 78),Z1152,Z1152⟩,⟨(R u68 Z1863 68),Z6313,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2690,Z7540,Z2690,Z2690⟩⟩,⟨⟨(R u4 Z557 4),Z3827,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1317,(R (R Z4877 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2040,Z6734,Z2040,Z2040⟩,(R u53 Z2822 53)⟩,⟨⟨(R u111 Z746 111),(R (R Z4026 u14 14) u78 78),(R u111 Z746 111),(R u111 Z746 111)⟩,⟨Z1471,Z5283,Z1471,Z1471⟩,⟨(R u42 Z2245 42),(R (R Z7008 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3418,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),Z4613,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u42 Z1720 42),(R Z5858 u120 120),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7305,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z367 68),Z3683,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1175,(R (R Z4790 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1924,Z6422,Z1924,Z1924⟩,⟨(R u53 Z2725 53),(R (R Z7659 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z595,Z3866,Z595,Z595⟩,⟨(R u91 Z1372 91),(R (R Z4893 u14 14) u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2081 u120 120),(R (R Z6847 u64 64) u128 128),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u96 Z790 96),(R (R Z4045 u14 14) u78 78),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1509,Z5417,Z1509,Z1509⟩,⟨Z2285,Z7071,Z2285,Z2285⟩,(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 (R u117 Z3148 117) 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,Z4190,Z899,Z899⟩,⟨(R u96 Z1582 96),(R Z5689 u120 120),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u46 Z2362 46),(R (R Z7151 u64 64) u128 128),(R u46 Z2362 46),(R u46 Z2362 46)⟩⟩,⟨⟨(R u65 Z214 65),Z3493,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1101,(R (R Z4734 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1799,Z6077,Z1799,Z1799⟩,⟨Z2613,Z7428,Z2613,Z2613⟩⟩,⟨⟨Z436,Z3735,Z436,Z436⟩,⟨(R Z1231 u120 120),(R (R Z4838 u14 14) u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1984,(R (R Z6566 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u117 Z2751 117),(R (R Z7758 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z706,(R (R Z3977 u14 14) u78 78),Z706,Z706⟩,⟨Z1410,Z4977,Z1410,Z1410⟩,⟨(R u46 (R u42 Z2155 42) 46),Z6917,(R u46 (R u42 Z2155 42) 46),(R u46 (R u42 Z2155 42) 46)⟩,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u111 Z3257 111),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z958 91),Z4291,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u96 Z1633 96),Z5732,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u111 Z2441 111),Z7194,(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨Z281,Z3550,Z281,Z281⟩,⟨Z1125,(R (R Z4754 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u4 Z1834 4),Z6182,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2666,(R (R Z7482 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u91 Z525 91),Z3784,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1290,(R (R Z4856 u14 14) u78 78),Z1290,Z1290⟩,⟨(R u111 Z2020 111),(R (R Z6670 u64 64) u128 128),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u117 Z2787 117),(R (R Z7848 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z733,(R (R Z4004 u14 14) u78 78),Z733,Z733⟩,⟨(R u96 Z1433 96),Z5114,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2224,(R (R Z6970 u64 64) u128 128),Z2224,Z2224⟩,(R u121 Z2973 121)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3375,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u68 Z1004 68),Z4504,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1659,(R Z5828 u120 120),Z1659,Z1659⟩,⟨(R u46 Z2469 46),(R (R Z7264 u64 64) u128 128),(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u4 Z339 4),Z3603,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1156,(R (R Z4775 u14 14) u78 78),Z1156,Z1156⟩,⟨(R u53 Z1879 53),Z6350,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2701,(R (R Z7566 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u4 Z564 4),Z3831,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1328,(R (R Z4881 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2052,(R (R Z6778 u64 64) u128 128),Z2052,Z2052⟩,(R u117 Z2846 117)⟩,⟨⟨(R u111 Z750 111),(R (R Z4031 u14 14) u78 78),(R u111 Z750 111),(R u111 Z750 111)⟩,⟨Z1476,Z5298,Z1476,Z1476⟩,⟨Z2252,Z7022,Z2252,Z2252⟩,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3427,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u117 Z1058 117),(R Z4634 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1744,(R Z5869 u120 120),Z1744,Z1744⟩,⟨Z2560,(R (R Z7342 u64 64) u128 128),Z2560,Z2560⟩⟩,⟨⟨(R u68 Z377 68),Z3690,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1180,(R (R Z4794 u14 14) u78 78),Z1180,Z1180⟩,⟨(R u46 Z1935 46),Z6442,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2731 53),Z7680,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z619,Z3875,Z619,Z619⟩,⟨(R u91 Z1377 91),(R (R Z4897 u14 14) u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R (R Z6873 u64 64) u128 128),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u96 Z804 96),Z4050,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 Z1528 96),Z5552,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2291 u106 106),Z7086,(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3100 u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),Z4115,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1541 96),(R Z5582 u120 120),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R Z2321 u47 47),Z7116,(R Z2321 u47 47),(R Z2321 u47 47)⟩⟩,⟨⟨(R u1 Z176 1),Z3445,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),Z4676,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1763 u106 106),Z5966,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2585,(R (R Z7369 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨(R u1 Z392 1),Z3710,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1189,(R (R Z4814 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1957,(R (R Z6490 u64 64) u128 128),Z1957,Z1957⟩,⟨(R u117 Z2737 117),(R (R Z7696 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z640,Z3881,Z640,Z640⟩,⟨(R u91 Z1385 91),(R (R Z4902 u14 14) u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2125 121),Z6886,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3205 u110 110) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z913,Z4224,Z913,Z913⟩,⟨(R u96 Z1587 96),Z5695,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u111 Z2430 111),Z7173,(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨(R Z249 u14 14),Z3527,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1110,(R (R Z4742 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1814,(R (R Z6100 u64 64) u128 128),Z1814,Z1814⟩,⟨Z2645,(R (R Z7452 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3743,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z4844 u14 14) u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2002 u47 47),(R (R Z6597 u64 64) u128 128),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2756 53),(R (R Z7790 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z713,(R (R Z3985 u14 14) u78 78),Z713,Z713⟩,⟨(R Z1420 u32 32),Z5040,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2198,(R (R Z6931 u64 64) u128 128),Z2198,Z2198⟩,Z2946⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3331,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),Z4398,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u96 Z1640 96),Z5745,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u111 Z2446 111),Z7204,(R u111 Z2446 111),(R u111 Z2446 111)⟩⟩,⟨⟨Z304,Z3581,Z304,Z304⟩,⟨Z1130,(R (R Z4761 u14 14) u78 78),Z1130,Z1130⟩,⟨(R u68 Z1851 68),(R (R Z6232 u64 64) u128 128),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2673,(R (R Z7511 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u91 Z538 91),Z3799,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1300,(R (R Z4870 u14 14) u78 78),Z1300,Z1300⟩,⟨Z2030,(R (R Z6688 u64 64) u128 128),Z2030,Z2030⟩,(R u53 Z2808 53)⟩,⟨⟨Z739,(R (R Z4016 u14 14) u78 78),Z739,Z739⟩,⟨Z1450,Z5192,Z1450,Z1450⟩,⟨(R u111 Z2233 111),Z6999,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3385,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1013 68),Z4542,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u65 Z1692 65),(R Z5839 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 Z2489 111),(R (R Z7286 u64 64) u128 128),(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u4 Z347 4),Z3635,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1163,(R (R (R Z4780 u14 14) u78 78) u120 120),Z1163,Z1163⟩,⟨(R u117 Z1907 117),Z6377,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2715 u120 120),(R (R Z7611 u64 64) u128 128),(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z581 68),Z3841,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1337,(R (R Z4886 u14 14) u78 78),Z1337,Z1337⟩,⟨Z2065,Z6800,Z2065,Z2065⟩,(R Z2880 u64 64)⟩,⟨⟨Z767,(R (R Z4038 u14 14) u78 78),Z767,Z767⟩,⟨Z1496,Z5333,Z1496,Z1496⟩,⟨Z2259,Z7038,Z2259,Z2259⟩,(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3104 u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,Z4142,Z864,Z864⟩,⟨Z1567,Z5661,Z1567,Z1567⟩,⟨(R u46 (R u42 Z2349 42) 46),(R (R Z7127 u64 64) u128 128),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩⟩,⟨⟨(R u1 Z186 1),Z3469,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1082,Z4683,Z1082,Z1082⟩,⟨Z1773,Z5994,Z1773,Z1773⟩,⟨Z2602,(R (R Z7391 u64 64) u128 128),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z421 65),Z3719,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u32 32),(R (R Z4819 u14 14) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z1972 u110 110),Z6514,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2741 117),(R (R Z7726 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z646 u78 78),Z3885,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1389 91),Z4919,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R u42 Z2137 42) 46),Z6902,(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3209 u110 110),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z4238 u120 120),Z917,Z917⟩,⟨(R u91 Z1591 91),Z5700,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u111 Z2434 111),Z7182,(R u111 Z2434 111),(R u111 Z2434 111)⟩⟩,⟨⟨Z264,Z3536,Z264,Z264⟩,⟨Z1116,(R (R Z4746 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1818,Z6150,Z1818,Z1818⟩,⟨Z2658,(R (R Z7460 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨Z493,Z3763,Z493,Z493⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4848 u14 14) u78 78),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u111 Z2008 111),Z6630,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u53 Z2760 53),(R (R Z7817 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z722,(R (R Z3993 u14 14) u78 78),Z722,Z722⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5048,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R Z2215 u47 47),Z6940,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u57 Z2950 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3352,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),Z4482,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u96 Z1649 96),(R Z5792 u120 120),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u111 Z2450 111),Z7229,(R u111 Z2450 111),(R u111 Z2450 111)⟩⟩,⟨⟨Z328,Z3586,Z328,Z328⟩,⟨Z1137,(R (R Z4765 u14 14) u78 78),Z1137,Z1137⟩,⟨(R u68 Z1859 68),Z6286,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2680,(R (R Z7530 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u4 Z551 4),Z3806,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1310,(R (R Z4874 u14 14) u78 78),Z1310,Z1310⟩,⟨Z2035,Z6719,Z2035,Z2035⟩,(R u53 Z2818 53)⟩,⟨⟨Z743,(R (R Z4023 u14 14) u78 78),Z743,Z743⟩,⟨Z1464,Z5262,Z1464,Z1464⟩,⟨Z2242,Z7003,Z2242,Z2242⟩,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3413,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R Z4606 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u65 Z1703 65),(R Z5848 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7299,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z361 68),Z3647,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1169,(R (R Z4785 u14 14) u78 78),Z1169,Z1169⟩,⟨(R u117 Z1914 117),(R (R Z6398 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2721 53),(R (R Z7642 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3860,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1368 91),(R (R (R Z4890 u14 14) u78 78) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2078,Z6827,Z2078,Z2078⟩,(R Z2884 u64 64)⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4042 u14 14) u78 78),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1500,Z5405,Z1500,Z1500⟩,⟨Z2275,Z7053,Z2275,Z2275⟩,Z3068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u57 (R u53 Z3123 53) 57),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z890,(R Z4174 u120 120),Z890,Z890⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5683 u120 120),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u46 Z2356 46),(R (R Z7136 u64 64) u128 128),(R u46 Z2356 46),(R u46 Z2356 46)⟩⟩,⟨⟨(R u65 Z208 65),Z3475,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1093,Z4700,Z1093,Z1093⟩,⟨Z1788,Z6022,Z1788,Z1788⟩,⟨Z2609,Z7409,Z2609,Z2609⟩⟩,⟨⟨(R u65 Z428 65),Z3727,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1216 96),(R (R Z4823 u14 14) u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z1976 u110 110),Z6546,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2745 117),(R (R Z7740 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z3973 u14 14) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u91 Z1393 91),Z4935,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6910,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3234 u47 47) u64 64),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z942 u27 27),Z4258,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u91 Z1596 91),Z5723,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u111 Z2438 111),Z7190,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨Z277,Z3546,Z277,Z277⟩,⟨Z1121,(R (R Z4750 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u4 Z1828 4),(R (R Z6168 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2662,Z7477,Z2662,Z2662⟩⟩,⟨⟨Z515,Z3780,Z515,Z515⟩,⟨(R u121 Z1280 121),(R (R Z4853 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2013,Z6654,Z2013,Z2013⟩,⟨(R u117 Z2784 117),Z7835,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z730 u47 47),(R (R Z4001 u14 14) u78 78),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨(R u91 Z1430 91),Z5081,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u111 Z2220 111),(R (R Z6958 u64 64) u128 128),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3359,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z990 4),Z4496,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5812 u120 120),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2454,(R (R Z7256 u64 64) u128 128),Z2454,Z2454⟩⟩,⟨⟨Z333,Z3594,Z333,Z333⟩,⟨Z1153,(R (R Z4770 u14 14) u78 78),Z1153,Z1153⟩,⟨(R u68 Z1864 68),Z6342,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2694,Z7541,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z560 4),Z3828,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1319,(R (R Z4878 u14 14) u78 78),Z1319,Z1319⟩,⟨Z2044,Z6742,Z2044,Z2044⟩,(R u117 Z2843 117)⟩,⟨⟨(R u111 Z747 111),(R (R Z4027 u14 14) u78 78),(R u111 Z747 111),(R u111 Z747 111)⟩,⟨Z1472,Z5286,Z1472,Z1472⟩,⟨(R u42 Z2246 42),(R (R Z7015 u64 64) u128 128),(R u42 Z2246 42),(R u42 Z2246 42)⟩,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3422,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u53 Z1039 53),Z4615,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u42 Z1726 42),Z5860,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7306 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z371 68),Z3684,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1176,(R (R Z4791 u14 14) u78 78),Z1176,Z1176⟩,⟨(R u46 Z1926 46),Z6425,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2726 53),(R (R Z7666 u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z599,Z3868,Z599,Z599⟩,⟨(R u91 Z1373 91),(R (R (R Z4894 u14 14) u78 78) u120 120),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2082 u120 120),(R (R Z6855 u64 64) u128 128),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u96 Z792 96),(R (R Z4046 u14 14) u78 78),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1518,Z5530,Z1518,Z1518⟩,⟨Z2287,Z7072,Z2287,Z2287⟩,(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u121 (R u117 Z3149 117) 121),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z901,Z4198,Z901,Z901⟩,⟨(R u96 Z1583 96),Z5691,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u46 (R u42 Z2365 42) 46),(R (R Z7157 u64 64) u128 128),(R u46 (R u42 Z2365 42) 46),(R u46 (R u42 Z2365 42) 46)⟩⟩,⟨⟨(R u65 Z218 65),Z3498,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1103,(R (R Z4735 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1803,Z6078,Z1803,Z1803⟩,⟨Z2623,(R (R Z7433 u64 64) u128 128),Z2623,Z2623⟩⟩,⟨⟨Z440,Z3737,Z440,Z440⟩,⟨Z1235,(R (R Z4840 u14 14) u78 78),Z1235,Z1235⟩,⟨Z1990,(R (R Z6568 u64 64) u128 128),Z1990,Z1990⟩,⟨(R u117 Z2752 117),(R (R Z7762 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z707,(R (R Z3978 u14 14) u78 78),Z707,Z707⟩,⟨(R (R Z1415 u27 27) u32 32),Z5021,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u42 Z2160 42),Z6920,(R u42 Z2160 42),(R u42 Z2160 42)⟩,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3259 u128 128),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z961 91),(R Z4298 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u96 Z1634 96),Z5733,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u111 Z2442 111),Z7196,(R u111 Z2442 111),(R u111 Z2442 111)⟩⟩,⟨⟨Z291,Z3563,Z291,Z291⟩,⟨Z1126,(R (R Z4756 u14 14) u78 78),Z1126,Z1126⟩,⟨(R u4 Z1836 4),Z6206,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2667,(R (R Z7488 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u91 Z529 91),Z3786,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1291,(R (R Z4857 u14 14) u78 78),Z1291,Z1291⟩,⟨(R u111 Z2021 111),(R (R Z6672 u64 64) u128 128),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u117 Z2788 117)⟩,⟨⟨Z734,(R (R Z4006 u14 14) u78 78),Z734,Z734⟩,⟨(R u96 Z1438 96),Z5142,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2225,Z6980,Z2225,Z2225⟩,(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3376,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),Z4530,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u1 Z1663 1),Z5830,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,(R (R Z7271 u64 64) u128 128),Z2472,Z2472⟩⟩,⟨⟨(R u4 Z340 4),Z3611,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1158,(R (R Z4776 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u53 Z1885 53),Z6362,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2706,(R (R Z7577 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z566 4),Z3833,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1330,(R (R Z4882 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2056,Z6781,Z2056,Z2056⟩,(R u117 Z2847 117)⟩,⟨⟨(R u111 Z751 111),(R (R Z4032 u14 14) u78 78),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1479,(R Z5299 u120 120),Z1479,Z1479⟩,⟨(R u42 Z2253 42),(R (R Z7026 u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3428,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u117 Z1059 117),Z4641,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1750,(R Z5871 u120 120),Z1750,Z1750⟩,⟨Z2576,(R (R Z7352 u64 64) u128 128),Z2576,Z2576⟩⟩,⟨⟨(R u68 Z378 68),Z3691,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1181,(R (R (R Z4795 u14 14) u78 78) u120 120),Z1181,Z1181⟩,⟨Z1937,(R (R Z6448 u64 64) u128 128),Z1937,Z1937⟩,⟨(R u53 Z2732 53),(R (R Z7681 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z621 u14 14),Z3876,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u91 Z1378 91),(R (R (R Z4898 u14 14) u78 78) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u57 Z2095 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z806 u78 78),Z4054,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u96 Z1530 96),Z5557,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2292 u106 106),Z7087,(R Z2292 u106 106),(R Z2292 u106 106)⟩,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3101 u128 128),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z4122,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1544,Z5586,Z1544,Z1544⟩,⟨(R u111 Z2334 111),(R (R Z7117 u64 64) u128 128),(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3446,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),(R Z4678 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1764 u106 106),Z5974,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2599,(R (R Z7382 u64 64) u128 128),Z2599,Z2599⟩⟩,⟨⟨(R u1 Z398 1),Z3713,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1192,(R (R Z4815 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1963,(R (R Z6491 u64 64) u128 128),Z1963,Z1963⟩,⟨(R u117 Z2738 117),(R (R Z7704 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z641,Z3882,Z641,Z641⟩,⟨(R u91 Z1386 91),(R (R Z4903 u14 14) u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u121 Z2126 121),Z6899,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2930 121)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3206 u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z914,Z4228,Z914,Z914⟩,⟨(R u96 Z1588 96),Z5697,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 Z2431 111),Z7176,(R u111 Z2431 111),(R u111 Z2431 111)⟩⟩,⟨⟨(R Z250 u14 14),Z3530,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1113,(R (R Z4743 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1815,Z6133,Z1815,Z1815⟩,⟨Z2646,Z7455,Z2646,Z2646⟩⟩,⟨⟨(R Z490 u106 106),Z3756,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u121 Z1268 121),(R (R (R Z4845 u14 14) u78 78) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2003 u47 47),(R (R Z6598 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2757 53),(R (R Z7796 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z716,(R (R Z3986 u14 14) u78 78),Z716,Z716⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5042,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R Z2210 u47 47),Z6934,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u57 Z2947 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3337,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),(R Z4406 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u96 Z1643 96),Z5746,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u111 Z2447 111),Z7205,(R u111 Z2447 111),(R u111 Z2447 111)⟩⟩,⟨⟨Z321,Z3582,Z321,Z321⟩,⟨Z1132,(R (R Z4762 u14 14) u78 78),Z1132,Z1132⟩,⟨(R u68 Z1853 68),Z6238,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2677,Z7513,Z2677,Z2677⟩⟩,⟨⟨Z541,Z3801,Z541,Z541⟩,⟨Z1302,(R (R Z4871 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2031,(R (R Z6709 u64 64) u128 128),Z2031,Z2031⟩,(R u53 Z2809 53)⟩,⟨⟨(R u111 Z740 111),(R (R Z4018 u14 14) u78 78),(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1452,Z5224,Z1452,Z1452⟩,⟨(R u111 Z2234 111),(R (R Z7000 u64 64) u128 128),(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R Z2998 u106 106)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3386,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1015 68),Z4590,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u65 Z1694 65),(R Z5843 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2498,(R (R Z7292 u64 64) u128 128),Z2498,Z2498⟩⟩,⟨⟨(R u4 Z351 4),Z3639,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1165,(R (R Z4781 u14 14) u78 78),Z1165,Z1165⟩,⟨(R u117 Z1909 117),Z6378,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2716,(R (R Z7622 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z583 68),Z3854,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1338,(R (R Z4887 u14 14) u78 78),Z1338,Z1338⟩,⟨Z2067,(R (R Z6805 u64 64) u128 128),Z2067,Z2067⟩,(R Z2881 u64 64)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4039 u14 14) u78 78),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1497,Z5339,Z1497,Z1497⟩,⟨Z2267,Z7042,Z2267,Z2267⟩,(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 (R u53 Z3110 53) 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z4154,Z882,Z882⟩,⟨Z1568,Z5662,Z1568,Z1568⟩,⟨(R u46 Z2351 46),Z7128,(R u46 Z2351 46),(R u46 Z2351 46)⟩⟩,⟨⟨(R u65 Z202 65),Z3470,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1087,(R Z4694 u120 120),Z1087,Z1087⟩,⟨Z1776,Z6002,Z1776,Z1776⟩,⟨Z2606,(R (R Z7397 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨(R u65 Z422 65),Z3721,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1207 u32 32),(R (R Z4820 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1973,Z6526,Z1973,Z1973⟩,⟨(R u117 Z2742 117),(R (R Z7732 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z647 u78 78),Z3886,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u91 Z1390 91),Z4926,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u42 Z2138 42),Z6905,(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3211,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u27 27),Z4242,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u91 Z1592 91),(R Z5702 u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u111 Z2435 111),Z7183,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨Z270,Z3538,Z270,Z270⟩,⟨Z1118,(R (R (R Z4747 u14 14) u78 78) u120 120),Z1118,Z1118⟩,⟨(R u4 Z1822 4),Z6162,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2659,Z7463,Z2659,Z2659⟩⟩,⟨⟨Z500,Z3775,Z500,Z500⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4850 u14 14) u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2010,Z6634,Z2010,Z2010⟩,⟨(R u53 Z2761 53),(R (R Z7822 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z727 u47 47),(R (R Z3994 u14 14) u78 78),(R Z727 u47 47),(R Z727 u47 47)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5049,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u111 Z2216 111),Z6941,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3353,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),Z4490,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u96 Z1653 96),Z5794,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u111 Z2451 111),(R (R Z7237 u64 64) u128 128),(R u111 Z2451 111),(R u111 Z2451 111)⟩⟩,⟨⟨Z329,Z3589,Z329,Z329⟩,⟨Z1146,(R (R Z4766 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u68 Z1860 68),(R (R Z6290 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2683,Z7537,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z554 4),Z3823,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1313,(R (R Z4875 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2036,Z6725,Z2036,Z2036⟩,(R u53 Z2820 53)⟩,⟨⟨(R u111 Z744 111),(R (R Z4024 u14 14) u78 78),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1469,Z5277,Z1469,Z1469⟩,⟨(R u42 Z2243 42),Z7004,(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3415,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R Z4608 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1706,Z5854,Z1706,Z1706⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7301,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z365 68),Z3651,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1172,(R (R Z4787 u14 14) u78 78),Z1172,Z1172⟩,⟨(R u117 Z1917 117),Z6410,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2722 53),Z7650,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3861,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1369 91),(R (R Z4891 u14 14) u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2079 u120 120),(R (R Z6828 u64 64) u128 128),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z2885 u64 64)⟩,⟨⟨(R Z783 u32 32),(R (R Z4043 u14 14) u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1505,Z5410,Z1505,Z1505⟩,⟨Z2276,(R (R Z7067 u64 64) u128 128),Z2276,Z2276⟩,Z3072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 (R u117 Z3136 117) 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z4178,Z895,Z895⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5685,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u46 (R u42 Z2359 42) 46),(R (R Z7144 u64 64) u128 128),(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩⟩,⟨⟨(R u65 Z212 65),Z3488,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1098,Z4727,Z1098,Z1098⟩,⟨Z1789,(R (R Z6025 u64 64) u128 128),Z1789,Z1789⟩,⟨Z2610,(R (R Z7410 u64 64) u128 128),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z430 65),Z3732,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1219 96),(R (R Z4824 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z1977,Z6562,Z1977,Z1977⟩,⟨(R u117 Z2747 117),(R (R Z7747 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z651,(R (R Z3975 u14 14) u78 78),Z651,Z651⟩,⟨Z1394,Z4938,Z1394,Z1394⟩,⟨(R u42 Z2151 42),Z6911,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3235 u47 47) u64 64),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u91 Z948 91),Z4282,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u91 Z1598 91),(R Z5728 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u111 Z2439 111),Z7191,(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨(R Z279 u78 78),Z3547,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1123,(R (R Z4751 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u4 Z1831 4),Z6170,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2663,(R (R Z7478 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R Z517 u27 27),Z3782,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1288,(R (R Z4854 u14 14) u78 78),Z1288,Z1288⟩,⟨(R u111 Z2014 111),Z6666,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2785 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z731 u47 47),(R (R Z4002 u14 14) u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R u96 Z1431 96),Z5087,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u111 Z2221 111),Z6965,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u57 Z2955 57)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3372,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z999 68),(R Z4498 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5821,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u46 Z2465 46),Z7260,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨Z334,Z3595,Z334,Z334⟩,⟨Z1154,(R (R Z4772 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1871,(R (R Z6346 u64 64) u128 128),Z1871,Z1871⟩,⟨Z2695,(R (R Z7556 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u4 Z561 4),Z3829,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1322,(R (R (R Z4879 u14 14) u78 78) u120 120),Z1322,Z1322⟩,⟨Z2047,(R (R Z6747 u64 64) u128 128),Z2047,Z2047⟩,(R u117 Z2844 117)⟩,⟨⟨Z748,(R (R Z4028 u14 14) u78 78),Z748,Z748⟩,⟨Z1473,(R Z5288 u120 120),Z1473,Z1473⟩,⟨Z2248,Z7020,Z2248,Z2248⟩,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3424,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 Z1053 117),Z4622,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u42 Z1729 42),(R Z5864 u120 120),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7319 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z372 68),Z3686,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1177,(R (R Z4792 u14 14) u78 78),Z1177,Z1177⟩,⟨Z1928,Z6426,Z1928,Z1928⟩,⟨(R u53 Z2728 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z613,Z3873,Z613,Z613⟩,⟨(R u91 Z1374 91),(R (R Z4895 u14 14) u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2083,(R (R Z6862 u64 64) u128 128),Z2083,Z2083⟩,(R u57 Z2918 57)⟩,⟨⟨(R u96 Z794 96),(R (R Z4047 u14 14) u78 78),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5535,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R Z2289 u106 106),Z7080,(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3158,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,Z4206,Z903,Z903⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5692,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u46 (R Z2372 u14 14) 46),(R (R Z7162 u64 64) u128 128),(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩⟩,⟨⟨(R u65 Z219 65),Z3500,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1105,(R (R Z4737 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1805,Z6094,Z1805,Z1805⟩,⟨Z2634,Z7434,Z2634,Z2634⟩⟩,⟨⟨(R u42 Z456 42),Z3738,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u57 Z1242 57),(R (R Z4841 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1998 u47 47),Z6577,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2753,(R (R Z7768 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z708,(R (R Z3980 u14 14) u78 78),Z708,Z708⟩,⟨(R (R Z1417 u27 27) u32 32),Z5027,(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨Z2189,Z6923,Z2189,Z2189⟩,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3317,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z966,Z4302,Z966,Z966⟩,⟨(R u96 Z1635 96),(R Z5734 u120 120),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u111 Z2443 111),Z7197,(R u111 Z2443 111),(R u111 Z2443 111)⟩⟩,⟨⟨Z301,Z3566,Z301,Z301⟩,⟨Z1127,(R (R Z4757 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u4 Z1837 4),Z6210,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2668,Z7495,Z2668,Z2668⟩⟩,⟨⟨(R u91 Z531 91),Z3787,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1294,(R (R Z4858 u14 14) u78 78),Z1294,Z1294⟩,⟨Z2022,Z6682,Z2022,Z2022⟩,(R u117 Z2789 117)⟩,⟨⟨(R u111 Z735 111),(R (R Z4008 u14 14) u78 78),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨(R u96 Z1439 96),Z5159,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u111 Z2228 111),(R (R Z6981 u64 64) u128 128),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3380,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),Z4534,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u1 Z1666 1),(R Z5833 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2479 u47 47) u64 64),(R (R Z7277 u64 64) u128 128),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z341 4),Z3613,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1160,(R (R Z4777 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u117 Z1900 117),Z6366,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2707,(R (R Z7587 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u68 Z574 68),Z3835,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1334,(R (R Z4883 u14 14) u78 78),Z1334,Z1334⟩,⟨Z2057,Z6787,Z2057,Z2057⟩,(R u117 Z2848 117)⟩,⟨⟨Z752,(R (R (R Z4034 u14 14) u78 78) u120 120),Z752,Z752⟩,⟨Z1481,Z5302,Z1481,Z1481⟩,⟨(R u42 Z2254 42),(R (R Z7030 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3430,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1062 117),Z4643,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1760 u106 106),Z5954,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2581,(R (R Z7361 u64 64) u128 128),Z2581,Z2581⟩⟩,⟨⟨(R u68 Z379 68),Z3692,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1182,(R (R Z4796 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u46 Z1939 46),Z6470,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2734 53),(R (R Z7687 u64 64) u128 128),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨Z637,Z3877,Z637,Z637⟩,⟨(R u91 Z1379 91),(R (R (R Z4899 u14 14) u78 78) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u57 Z2097 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2926 57)⟩,⟨⟨Z811,Z4077,Z811,Z811⟩,⟨Z1535,(R Z5562 u120 120),Z1535,Z1535⟩,⟨Z2293,Z7093,Z2293,Z2293⟩,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3102,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z4126,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1551 u78 78),Z5657,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 Z2336 111),Z7119,(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨(R u1 Z181 1),Z3462,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1070,(R Z4680 u120 120),Z1070,Z1070⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨Z2600,Z7383,Z2600,Z2600⟩⟩,⟨⟨(R u65 Z415 65),Z3716,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1195,(R (R Z4817 u14 14) u78 78),Z1195,Z1195⟩,⟨Z1966,(R (R Z6492 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u117 Z2739 117),(R (R Z7717 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z644,Z3883,Z644,Z644⟩,⟨(R u91 Z1387 91),Z4907,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2128 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3207 u110 110) u128 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,Z4230,Z915,Z915⟩,⟨(R u96 Z1589 96),(R Z5698 u120 120),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u111 Z2432 111),Z7179,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨Z251,Z3531,Z251,Z251⟩,⟨Z1114,(R (R Z4744 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1816,Z6145,Z1816,Z1816⟩,⟨Z2649,Z7456,Z2649,Z2649⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3758,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u121 Z1270 121),(R (R Z4846 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u111 Z2005 111),(R (R Z6600 u64 64) u128 128),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u53 Z2758 53),(R (R Z7807 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z717,(R (R Z3987 u14 14) u78 78),Z717,Z717⟩,⟨(R u91 Z1422 91),Z5044,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2212 u47 47),Z6937,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u57 Z2948 57)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3341,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),Z4414,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u96 Z1644 96),(R Z5748 u120 120),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u111 Z2448 111),(R (R Z7214 u64 64) u128 128),(R u111 Z2448 111),(R u111 Z2448 111)⟩⟩,⟨⟨Z322,Z3583,Z322,Z322⟩,⟨Z1134,(R (R Z4763 u14 14) u78 78),Z1134,Z1134⟩,⟨(R u68 Z1854 68),Z6242,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2678,Z7514,Z2678,Z2678⟩⟩,⟨⟨Z546,Z3803,Z546,Z546⟩,⟨Z1305,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1305,Z1305⟩,⟨Z2032,(R (R Z6710 u64 64) u128 128),Z2032,Z2032⟩,(R u53 Z2810 53)⟩,⟨⟨(R u111 Z741 111),(R (R Z4020 u14 14) u78 78),(R u111 Z741 111),(R u111 Z741 111)⟩,⟨Z1453,Z5233,Z1453,Z1453⟩,⟨Z2235,Z7001,Z2235,Z2235⟩,Z2999⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3390,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),Z4595,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u65 Z1698 65),Z5845,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7295,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z3642,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1166,(R (R Z4782 u14 14) u78 78),Z1166,Z1166⟩,⟨(R u117 Z1911 117),Z6394,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2717 u120 120),(R (R Z7626 u64 64) u128 128),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u68 Z586 68),Z3858,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1339,(R (R Z4888 u14 14) u78 78),Z1339,Z1339⟩,⟨Z2071,(R (R Z6817 u64 64) u128 128),Z2071,Z2071⟩,Z2882⟩,⟨⟨(R Z780 u14 14),(R (R Z4040 u14 14) u78 78),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1498,Z5383,Z1498,Z1498⟩,⟨Z2273,Z7044,Z2273,Z2273⟩,(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 (R u53 Z3116 53) 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z885,Z4158,Z885,Z885⟩,⟨Z1569,Z5680,Z1569,Z1569⟩,⟨(R u46 (R u42 Z2353 42) 46),Z7132,(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩⟩,⟨⟨(R u65 Z206 65),Z3471,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1088,(R Z4696 u120 120),Z1088,Z1088⟩,⟨Z1782,Z6006,Z1782,Z1782⟩,⟨Z2607,Z7400,Z2607,Z2607⟩⟩,⟨⟨(R u65 Z424 65),Z3722,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1210 96),(R (R Z4821 u14 14) u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z1974 u110 110),(R (R Z6530 u64 64) u128 128),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2743 117),Z7733,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z648 u78 78),Z3907,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u91 Z1391 91),Z4928,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6908,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3232 u47 47) u64 64),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z940,Z4243,Z940,Z940⟩,⟨Z1593,(R Z5703 u120 120),Z1593,Z1593⟩,⟨(R u111 Z2436 111),Z7186,(R u111 Z2436 111),(R u111 Z2436 111)⟩⟩,⟨⟨(R Z275 u78 78),Z3539,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1119,(R (R Z4748 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u4 Z1825 4),(R (R Z6165 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2660,(R (R Z7467 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z506,Z3776,Z506,Z506⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4851 u14 14) u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u111 Z2011 111),Z6646,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u53 Z2762 53),(R (R Z7826 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z3995 u14 14) u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5052 u120 120),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2217,(R (R Z6945 u64 64) u128 128),Z2217,Z2217⟩,(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3355,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),Z4492,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5800,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u111 Z2452 111),Z7238,(R u111 Z2452 111),(R u111 Z2452 111)⟩⟩,⟨⟨Z330,Z3591,Z330,Z330⟩,⟨Z1151,(R (R Z4767 u14 14) u78 78),Z1151,Z1151⟩,⟨(R u68 Z1862 68),(R (R Z6292 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2684,(R (R Z7538 u64 64) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u4 Z555 4),Z3826,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1314,(R (R Z4876 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2038,(R (R Z6730 u64 64) u128 128),Z2038,Z2038⟩,(R u53 Z2821 53)⟩,⟨⟨Z745,(R (R Z4025 u14 14) u78 78),Z745,Z745⟩,⟨Z1470,Z5279,Z1470,Z1470⟩,⟨(R u42 Z2244 42),Z7007,(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3417,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u53 Z1036 53),Z4610,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1712,Z5855,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7302,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z366 68),Z3682,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1174,(R (R Z4788 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1919,Z6414,Z1919,Z1919⟩,⟨(R u53 Z2723 53),(R (R Z7651 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3862,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1370 91),(R (R Z4892 u14 14) u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2080 u120 120),(R (R Z6838 u64 64) u128 128),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u57 Z2914 57)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4044 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1507,Z5415,Z1507,Z1507⟩,⟨Z2278,Z7068,Z2278,Z2278⟩,(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u117 Z3142 117) 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,Z4182,Z897,Z897⟩,⟨(R u96 Z1581 96),Z5687,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u46 (R u42 Z2360 42) 46),Z7146,(R u46 (R u42 Z2360 42) 46),(R u46 (R u42 Z2360 42) 46)⟩⟩,⟨⟨(R u65 Z213 65),Z3489,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1100,(R (R Z4733 u14 14) u78 78),Z1100,Z1100⟩,⟨Z1797,(R (R Z6028 u64 64) u128 128),Z1797,Z1797⟩,⟨Z2611,(R (R Z7422 u64 64) u128 128),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z431 65),Z3733,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1222 96),(R (R Z4825 u14 14) u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z1978,(R (R Z6565 u64 64) u128 128),Z1978,Z1978⟩,⟨(R u117 Z2748 117),(R (R Z7753 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z705,(R (R Z3976 u14 14) u78 78),Z705,Z705⟩,⟨Z1409,Z4950,Z1409,Z1409⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z6916 u64 64) u128 128),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3237 u47 47),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z956,Z4290,Z956,Z956⟩,⟨Z1599,Z5730,Z1599,Z1599⟩,⟨(R u111 Z2440 111),Z7193,(R u111 Z2440 111),(R u111 Z2440 111)⟩⟩,⟨⟨(R Z280 u78 78),Z3548,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1124,(R (R Z4752 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u4 Z1833 4),Z6178,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2665,Z7481,Z2665,Z2665⟩⟩,⟨⟨(R Z518 u27 27),Z3783,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1289,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1289,Z1289⟩,⟨(R u111 Z2018 111),(R (R Z6669 u64 64) u128 128),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u117 Z2786 117),(R (R Z7842 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z732,(R (R Z4003 u14 14) u78 78),Z732,Z732⟩,⟨(R u96 Z1432 96),Z5108,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u111 Z2222 111),Z6969,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3373,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u68 Z1002 68),Z4502,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5823,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u46 Z2467 46),Z7263,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u4 Z335 4),Z3596,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1155,(R (R Z4773 u14 14) u78 78),Z1155,Z1155⟩,⟨(R u53 Z1874 53),(R (R Z6348 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2700,(R (R Z7560 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u4 Z563 4),Z3830,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1326,(R (R Z4880 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2050,(R (R Z6763 u64 64) u128 128),Z2050,Z2050⟩,(R u117 Z2845 117)⟩,⟨⟨(R u111 Z749 111),(R (R Z4029 u14 14) u78 78),(R u111 Z749 111),(R u111 Z749 111)⟩,⟨Z1474,Z5296,Z1474,Z1474⟩,⟨Z2250,(R (R Z7021 u64 64) u128 128),Z2250,Z2250⟩,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3425,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u117 Z1056 117),Z4630,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1735,Z5866,Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7334,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z3689,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1179,(R (R Z4793 u14 14) u78 78),Z1179,Z1179⟩,⟨Z1931,Z6430,Z1931,Z1931⟩,⟨(R u53 Z2729 53),(R (R Z7677 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z615,Z3874,Z615,Z615⟩,⟨(R u91 Z1375 91),(R (R Z4896 u14 14) u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z6868 u64 64) u128 128),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u96 Z803 96),(R (R Z4048 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1527 96),Z5551,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2290 u106 106),(R (R Z7081 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3180 u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,Z4218,Z908,Z908⟩,⟨(R u96 (R u91 Z1585 91) 96),Z5693,(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨(R u111 Z2428 111),(R (R Z7166 u64 64) u128 128),(R u111 Z2428 111),(R u111 Z2428 111)⟩⟩,⟨⟨Z225,Z3501,Z225,Z225⟩,⟨Z1107,(R (R Z4739 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1808,(R (R Z6097 u64 64) u128 128),Z1808,Z1808⟩,⟨Z2635,Z7442,Z2635,Z2635⟩⟩,⟨⟨(R Z461 u14 14),Z3739,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u57 Z1253 57),(R (R Z4842 u14 14) u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2000,Z6578,Z2000,Z2000⟩,⟨(R u53 Z2754 53),Z7782,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z710,(R (R Z3982 u14 14) u78 78),Z710,Z710⟩,⟨(R Z1418 u27 27),(R Z5032 u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2191,Z6924,Z2191,Z2191⟩,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3319,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z970,Z4303,Z970,Z970⟩,⟨(R u96 Z1637 96),Z5736,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u111 Z2444 111),Z7200,(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨Z302,Z3568,Z302,Z302⟩,⟨Z1128,(R (R Z4759 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u4 Z1838 4),Z6226,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2671,(R (R Z7500 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z532,Z3789,Z532,Z532⟩,⟨Z1296,(R (R Z4868 u14 14) u78 78),Z1296,Z1296⟩,⟨(R u111 Z2023 111),(R (R Z6685 u64 64) u128 128),(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z2806⟩,⟨⟨Z737,(R (R Z4013 u14 14) u78 78),Z737,Z737⟩,⟨Z1447,Z5176,Z1447,Z1447⟩,⟨Z2230,Z6990,Z2230,Z2230⟩,(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3382,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R Z4538 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u1 Z1674 1),Z5836,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u111 Z2485 111),Z7278,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u4 Z345 4),Z3620,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1161,(R (R Z4778 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u117 Z1903 117),Z6371,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2713 u120 120),(R (R Z7596 u64 64) u128 128),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u68 Z577 68),Z3837,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1335,(R (R Z4884 u14 14) u78 78),Z1335,Z1335⟩,⟨Z2058,Z6788,Z2058,Z2058⟩,(R Z2857 u120 120)⟩,⟨⟨Z758,(R (R (R Z4036 u14 14) u78 78) u120 120),Z758,Z758⟩,⟨Z1487,(R Z5303 u120 120),Z1487,Z1487⟩,⟨(R u42 Z2256 42),(R (R Z7036 u64 64) u128 128),(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3441,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1064 117),Z4663,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1761,Z5958,Z1761,Z1761⟩,⟨Z2582,Z7365,Z2582,Z2582⟩⟩,⟨⟨Z387,Z3696,Z387,Z387⟩,⟨Z1183,(R (R Z4797 u14 14) u78 78),Z1183,Z1183⟩,⟨(R u46 Z1942 46),Z6486,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2735 53),Z7688,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z638,Z3879,Z638,Z638⟩,⟨(R u91 Z1381 91),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u121 Z2121 121),Z6884,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z814 1),(R Z4106 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1537 96),Z5567,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2294 u106 106),(R (R Z7094 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35765 ok35765)
