import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s28603 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347495137287) (lf 90117) (lf 90117)) (node (lf 11879653541) (lf 119858445058094) (lf 11879653541) (lf 11879653541)) (node (lf 7047159881) (lf 9298240002412830916708) (lf 7047159881) (lf 7047159881)) (node (lf 7584211047) (lf 8560027921910960783380) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476770955) (lf 13825515604) (lf 11476770955) (lf 11476770955)) (node (lf 1369121227842846736) (lf 9150620987438333214772) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 123709085573265) (lf 1022431474957811738) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852433461) (lf 14765211674) (lf 7852433461) (lf 7852433461))) (node (node (lf 83417800140907063963435012) (lf 1135039055815114757) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16577257623) (lf 123158993207372) (lf 16577257623) (lf 16577257623)) (node (lf 9224362949183415074970) (lf 1022435875957178438) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 127555966140476) (lf 3195157) (lf 3195157))) (node (node (lf 2214780943) (lf 136347495596060) (lf 2214780943) (lf 2214780943)) (node (lf 1564847) (lf 131956025983060) (lf 1564847) (lf 1564847)) (node (lf 62129454227529) (lf 990873291411587086) (lf 62129454227529) (lf 62129454227529)) (lf 3506533))) (node (node (node (lf 1597579) (lf 123156980342830) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 1026943872020545582) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 1022431474018287628) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510795824) (lf 14765162516) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13758505101) (lf 15033073669) (lf 13758505101) (lf 13758505101)) (node (lf 16174686377) (lf 123159128260666) (lf 16174686377) (lf 16174686377)) (node (lf 14698602707) (lf 15235022880) (lf 14698602707) (lf 14698602707)) (node (lf 2023655) (lf 7674728328156437577760) (lf 2023655) (lf 2023655))) (node (node (lf 1253401) (lf 1116988373152940060) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 8486529206778466173004) (lf 16711622837) (lf 16711622837)) (node (lf 1013430876934635680) (lf 15571116136) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3195173) (lf 8560262142076933308496) (lf 3195173) (lf 3195173))) (node (node (lf 1318945) (lf 126458870415388) (lf 1318945) (lf 1318945)) (node (lf 104465954111648) (lf 1135039055815114836) (lf 104465954111648) (lf 104465954111648)) (node (lf 136905372803273) (lf 990876589946519566) (lf 136905372803273) (lf 136905372803273)) (lf 3252619))) (node (node (node (lf 319495) (lf 123157382996020) (lf 319495) (lf 319495)) (node (lf 846773498378748044) (lf 9150422829054728552500) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 130306960662733) (lf 1022405086275698708) (lf 130306960662733) (lf 130306960662733)) (node (lf 974947) (lf 87970996813846) (lf 974947) (lf 974947))) (node (node (lf 5435957263) (lf 131955757736048) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 1026938375267713082) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 1044959919260631078) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531562716496056) (lf 104464611000356) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12416393365) (lf 117660226895900) (lf 12416393365) (lf 12416393365)) (node (lf 11584825526706189451290) (lf 14631485646) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 134706081112293) (lf 7010438364923710062604) (lf 134706081112293) (lf 134706081112293)) (lf 3391803)) (node (node (lf 15369281699) (lf 1008905284254859310) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311491) (lf 1135032464785244260) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941731) (lf 96766553096206) (lf 1941731) (lf 1941731)) (lf 3408255))) (node (node (node (lf 1646727) (lf 1035930177802911802) (lf 1646727) (lf 1646727)) (node (lf 97318524477583) (lf 1117010367412633652) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 1022418280549646358) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056403) (lf 87971265249306) (lf 2056403) (lf 2056403))) (node (node (lf 14027202705) (lf 125359359058020) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 8486529196882861523002) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136904298930391) (lf 1044959920468590648) (lf 136904298930391) (lf 136904298930391)) (node (lf 9335178535360133824700) (lf 118759067680816) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18143888236557) (lf 1135019264605519900) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570810909) (lf 1135032464248373348) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407277777063) (lf 103363488743436) (lf 131407277777063) (lf 131407277777063)) (lf 3211601)) (node (node (lf 8486285992611741450374) (lf 918829987132964910) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 1135033564565307494) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 7674521155976508391444) (lf 8389533805) (lf 8389533805)) (lf 112159246352412)))) (node (node (node (node (lf 548875) (lf 810743599364210734) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 1116988373153251374) (lf 15637815465) (lf 15637815465)) (node (lf 15638012103) (lf 9298276032309361573990) (lf 15638012103) (lf 15638012103)) (node (lf 909359) (lf 7010591491709087449108) (lf 909359) (lf 909359))) (node (node (lf 13624270987) (lf 14631420039) (lf 13624270987) (lf 13624270987)) (node (lf 1450159) (lf 9298276004821570879540) (lf 1450159) (lf 1450159)) (node (lf 132506252353741) (lf 15234973722) (lf 132506252353741) (lf 132506252353741)) (node (lf 16980549861) (lf 6936714450018637217824) (lf 16980549861) (lf 16980549861))) (node (node (lf 810731505810817156) (lf 1135043454599921784) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107986675349635222) (lf 1117004865827668044) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 139103053766861) (lf 16845946950) (lf 139103053766861) (lf 139103053766861)) (node (lf 3162391) (lf 118760007204926) (lf 3162391) (lf 3162391))) (node (node (lf 270351) (lf 125358687682588) (lf 270351) (lf 270351)) (node (lf 12819341473) (lf 126458870415444) (lf 12819341473) (lf 12819341473)) (node (lf 132506789404901) (lf 6789077437138304417806) (lf 132506789404901) (lf 132506789404901)) (lf 3424615))) (node (node (node (lf 7158066364012550996100) (lf 1035923578652311559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684976293) (lf 8486529190285791756334) (lf 12684976293) (lf 12684976293)) (node (lf 14698504387) (lf 15234859020) (lf 14698504387) (lf 14698504387)) (node (lf 132507057856721) (lf 6789095455934860443670) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 113809185431691) (lf 125353251864660) (lf 113809185431691) (lf 113809185431691)) (node (lf 1482931) (lf 1117005969768775738) (lf 1482931) (lf 1482931)) (node (lf 14698569875) (lf 1022418281489170468) (lf 14698569875) (lf 14698569875)) (node (lf 13872496543863466164312) (lf 8560181050895361425440) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5972893719) (lf 98961684070428) (lf 5972893719) (lf 5972893719)) (node (lf 16711622825) (lf 8855473095452583051340) (lf 16711622825) (lf 16711622825)) (node (lf 1013430876934635680) (lf 7010402336126691033100) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3309863) (lf 15571058792) (lf 3309863) (lf 3309863))) (node (node (lf 15100813457) (lf 1035953265466703900) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 126458468679782) (lf 13356277955) (lf 13356277955)) (node (lf 8855486620552901755048) (lf 6789122473134578204686) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3449251))) (node (node (node (lf 1368199) (lf 1080962875541815348) (lf 1368199) (lf 1368199)) (node (lf 1062952877562298508) (lf 123159128211508) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8707854109071898132676) (lf 1022418280415428628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 679987) (lf 103364159832086) (lf 679987) (lf 679987))) (node (node (lf 3288604689) (lf 138552827486332) (lf 3288604689) (lf 3288604689)) (node (lf 64325524299797) (lf 1135024766324801594) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108004270019068102) (lf 1022424879364341808) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056379) (lf 96768163708966) (lf 2056379) (lf 2056379))) (node (node (lf 14564139161) (lf 1080966172666970140) (lf 14564139161) (lf 14564139161)) (node (lf 103916399583387) (lf 131955758317680) (lf 103916399583387) (lf 103916399583387)) (node (lf 134706081079461) (lf 5903651734897633214476) (lf 134706081079461) (lf 134706081079461)) (lf 3522875)) (node (node (lf 8412526037914533249156) (lf 7527109347266800336942) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 1135039061855010928) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958115) (lf 104463134605326) (lf 1958115) (lf 1958115)) (lf 3539327))) (node (node (node (lf 1646725) (lf 1135009369605242938) (lf 1646725) (lf 1646725)) (node (lf 105015105904783) (lf 1117012566435889204) (lf 105015105904783) (lf 105015105904783)) (node (lf 1071971074416656526) (lf 124809334931478) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1728691) (lf 91269800181786) (lf 1728691) (lf 1728691))) (node (node (lf 10134659219) (lf 138553498574972) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 8855473085556978401338) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136904298930377) (lf 124809335242812) (lf 136904298930377) (lf 136904298930377)) (node (lf 3383707) (lf 103366441533496) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025421) (lf 15034073116) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091067) (lf 1135039061318140016) (lf 16980091067) (lf 16980091067)) (node (lf 131407143297191) (lf 114358605185036) (lf 131407143297191) (lf 131407143297191)) (lf 3424597)) (node (node (lf 3825541159) (lf 8486421103894734667822) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489772093574) (lf 1035953273654001764) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389501005) (lf 6936669407425293664276) (lf 8389501005) (lf 8389501005)) (lf 9060384796)))) (node (node (node (node (lf 1335429) (lf 113261374980103) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 1026938374462406702) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 1022399588180606988) (lf 14564335817) (lf 14564335817)) (node (lf 16040911055) (lf 8560136008302017871892) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 136353267253253) (lf 1155085) (lf 1155085)) (node (lf 11879702673) (lf 1008918479199895610) (lf 11879702673) (lf 11879702673)) (node (lf 132506252353681) (lf 1022413883174158368) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023543) (lf 7674638256163890004000) (lf 2023543) (lf 2023543))) (node (node (lf 98966248267908) (lf 113261374980124) (lf 98966248267908) (lf 98966248267908)) (node (lf 66524279119897) (lf 1026938376475672652) (lf 66524279119897) (lf 66524279119897)) (node (lf 138553499295962) (lf 15235416144) (lf 138553499295962) (lf 138553499295962)) (node (lf 3326231) (lf 7969930296323065118788) (lf 3326231) (lf 3326231))) (node (node (lf 221207) (lf 138552827412508) (lf 221207) (lf 221207)) (node (lf 12685090993) (lf 1035953265466703956) (lf 12685090993) (lf 12685090993)) (node (lf 132506789404873) (lf 7969669057857863204878) (lf 132506789404873) (lf 132506789404873)) (lf 3285391))) (node (node (node (lf 303109) (lf 1135002772535476270) (lf 303109) (lf 303109)) (node (lf 11879620749) (lf 8855473078959908634670) (lf 11879620749) (lf 11879620749)) (node (lf 12249124497688531386436) (lf 1022413881966198798) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1085498367919587504) (lf 6493974572352735019030) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 927820697673220230) (lf 136347495596039) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1532083) (lf 123157785247802) (lf 1532083) (lf 1532083)) (node (lf 48933972254741) (lf 1022435873675477028) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641238745) (lf 14765260832) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3825475609) (lf 1026919677798285340) (lf 3825475609) (lf 3825475609)) (node (lf 136901614280873) (lf 9298239989218691383372) (lf 136901614280873) (lf 136901614280873)) (node (lf 1892579) (lf 5682263784414951669772) (lf 1892579) (lf 1892579)) (lf 3375413)) (node (node (lf 11476967587) (lf 1080990361923141660) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 125359359705188) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 7674566188674247294990) (lf 909421) (lf 909421)) (lf 3391869))) (node (node (node (lf 598033) (lf 1135006071204577332) (lf 598033) (lf 598033)) (node (lf 26941189316623) (lf 123157382594612) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 1022435872601735188) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007267) (lf 114359276273686) (lf 2007267) (lf 2007267))) (node (node (lf 10805715087) (lf 125358956404836) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447589) (lf 1080983769819512890) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270018969750) (lf 124809335144496) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 208915598835772) (lf 14765309990) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 120409073868947) (lf 112155823800348) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150620029082) (lf 126458468614246) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8707908163813707907236) (lf 6493974566855176880140) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227973)) (node (node (lf 10847144904496058220550) (lf 981886985025568814) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1468213065706651654) (lf 131956429504624) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 1859787) (lf 114358739402766) (lf 1859787) (lf 1859787)) (lf 98959536390149))) (node (node (node (lf 1384601) (lf 112159112200268) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 1080987067951743028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418129) (lf 1022407285701640218) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131109) (lf 7010609509406131847194) (lf 8121131109) (lf 8121131109))) (node (node (lf 10403111059) (lf 1117018059967332359) (lf 10403111059) (lf 10403111059)) (node (lf 12819308695) (lf 9298239979323086733370) (lf 12819308695) (lf 12819308695)) (node (lf 1117015867454570648) (lf 1022431477373730878) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3260681) (lf 118759604551736) (lf 3260681) (lf 3260681))) (node (node (lf 33537050976269) (lf 136353267253276) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091061) (lf 125358687682644) (lf 16980091061) (lf 16980091061)) (node (lf 8781695141208057757862) (lf 5534689832924518449166) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3227993)) (node (node (lf 7046766629) (lf 117661570023470) (lf 7046766629) (lf 7046766629)) (node (lf 5436416071) (lf 1080990369439416422) (lf 5436416071) (lf 5436416071)) (node (lf 1974509) (lf 6789122476433113088020) (lf 1974509) (lf 1974509)) (lf 14362402844)))) (node (node (node (node (lf 1335431) (lf 117659421491207) (lf 1335431) (lf 1335431)) (node (lf 1400971) (lf 1026940573485662254) (lf 1400971) (lf 1400971)) (node (lf 1663051) (lf 1022408384273760268) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 990899680093700116) (lf 1974385) (lf 1974385))) (node (node (lf 9887797112474236461060) (lf 138552290615420) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16174686377) (lf 9150503897146556252218) (lf 16174686377) (lf 16174686377)) (node (lf 8855446076609906966672) (lf 1022431475360464928) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712130791) (lf 101165807632416) (lf 16712130791) (lf 16712130791))) (node (node (lf 118207768879251) (lf 123156979630108) (lf 118207768879251) (lf 118207768879251)) (node (lf 11511308765289616048152) (lf 1135024767532761164) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709890961569) (lf 16846094424) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211553) (lf 14765555780) (lf 3211553) (lf 3211553))) (node (node (lf 4228046863) (lf 131956025983004) (lf 4228046863) (lf 4228046863)) (node (lf 855787295642878112) (lf 1080990361923141716) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 136905372803301) (lf 6493947546356924235790) (lf 136905372803301) (lf 136905372803301)) (lf 3457393))) (node (node (node (lf 1351813) (lf 113261778346036) (lf 1351813) (lf 1351813)) (node (lf 12684927117) (lf 837768492375031860) (lf 12684927117) (lf 12684927117)) (node (lf 114912724082829) (lf 124809334865934) (lf 114912724082829) (lf 114912724082829)) (node (lf 1085497268139327664) (lf 7231844335302459260950) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1187857) (lf 15034138757) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1116994970223018042) (lf 12550824083) (lf 12550824083)) (node (lf 12544308434414017740820) (lf 1022418281623388198) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1121531563521933528) (lf 7010591500505180471332) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805780631) (lf 1135006070465789980) (lf 10805780631) (lf 10805780631)) (node (lf 1531963) (lf 15034073172) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 990873291277369356) (lf 57731139018789) (lf 57731139018789)) (lf 3227961)) (node (node (lf 1351717) (lf 1135039055815114780) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 138553499238524) (lf 55531042054213) (lf 55531042054213)) (node (lf 909355) (lf 90169483231246) (lf 909355) (lf 909355)) (lf 3506557))) (node (node (node (lf 1106053) (lf 117660227510330) (lf 1106053) (lf 1106053)) (node (lf 91277957943850287122169870) (lf 1135006070466052148) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967751) (lf 16845537300) (lf 131405666967751) (lf 131405666967751)) (node (lf 2023651) (lf 6789122479731647971354) (lf 2023651) (lf 2023651))) (node (node (lf 11879456909) (lf 136354072682616) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025317) (lf 1035951072080609338) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426865689) (lf 1022420481854636088) (lf 66526426865689) (lf 66526426865689)) (node (lf 139104127525053) (lf 104465416306736) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 119859250946194) (lf 1026932871938015260) (lf 119859250946194) (lf 119859250946194)) (node (lf 1548349) (lf 125359359639652) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118798918) (lf 87970325725196) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293511)) (node (node (lf 11745419427) (lf 8855274920576303972398) (lf 11745419427) (lf 11745419427)) (node (lf 127008023060679) (lf 1080989269525135460) (lf 127008023060679) (lf 127008023060679)) (node (lf 1663147) (lf 5682272796012252938260) (lf 1663147) (lf 1663147)) (lf 102258473926661))) (node (node (node (lf 1006739467) (lf 1035940073407561804) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 8855464075059188760628) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132505178595533) (lf 1022420479841370138) (lf 132505178595533) (lf 132505178595533)) (node (lf 8389566549) (lf 107762474844186) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161240211) (lf 1117019160351539302) (lf 14161240211) (lf 14161240211)) (node (lf 12819259543) (lf 1035941177683918924) (lf 12819259543) (lf 12819259543)) (node (lf 121510733373595) (lf 1022431477776384068) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244301) (lf 108864268189756) (lf 3244301) (lf 3244301))) (node (node (lf 2214813719) (lf 15033073692) (lf 2214813719) (lf 2214813719)) (node (lf 516155) (lf 138552827412564) (lf 516155) (lf 516155)) (node (lf 62129454243941) (lf 6936642382528994508814) (lf 62129454243941) (lf 62129454243941)) (lf 3375461)) (node (node (lf 11342766245) (lf 1080977171944439854) (lf 11342766245) (lf 11342766245)) (node (lf 5973286981) (lf 1135039062526099568) (lf 5973286981) (lf 5973286981)) (node (lf 16980484301) (lf 7969714097152671875092) (lf 16980484301) (lf 16980484301)) (lf 125353251864604))))) (node (node (node (node (node (lf 90119) (lf 138546786828293) (lf 90119) (lf 90119)) (node (lf 12416524453) (lf 123156979941422) (lf 12416524453) (lf 12416524453)) (node (lf 13490512069) (lf 9298276031209849946212) (lf 13490512069) (lf 13490512069)) (node (lf 925807) (lf 90169885884436) (lf 925807) (lf 925807))) (node (node (lf 13624254603) (lf 14362984581) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914795094032) (lf 9298194940028278063156) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 132505178595473) (lf 1022435873004388378) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980582645) (lf 127553684439066) (lf 16980582645) (lf 16980582645))) (node (node (lf 83418980732527781374738436) (lf 1135039056419192944) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855785096216887446) (lf 1026932871938080844) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1126020317460381850) (lf 124809335324742) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227925) (lf 990899682912272446) (lf 3227925) (lf 3227925))) (node (node (lf 4228128791) (lf 138546787287068) (lf 4228128791) (lf 4228128791)) (node (lf 12819325103) (lf 136354072559700) (lf 12819325103) (lf 12819325103)) (node (lf 62129454227497) (lf 81373390077966) (lf 62129454227497) (lf 62129454227497)) (lf 3539301))) (node (node (node (lf 1335443) (lf 1026916381478387758) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 1080987067549089838) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 1022435872064864268) (lf 13893198019) (lf 13893198019)) (node (lf 13577312605488242360368) (lf 127553281785876) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 918813498284261508) (lf 15033475156) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16174686353) (lf 1026933977221201978) (lf 16174686353) (lf 16174686353)) (node (lf 14430134467) (lf 16845635616) (lf 14430134467) (lf 14430134467)) (node (lf 2023639) (lf 8560172043696106668064) (lf 2023639) (lf 2023639))) (node (node (lf 1677910037) (lf 1135002771930857500) (lf 1677910037) (lf 1677910037)) (node (lf 1515689) (lf 8855464088253328293964) (lf 1515689) (lf 1515689)) (node (lf 123709823844512) (lf 16846225512) (lf 123709823844512) (lf 123709823844512)) (node (lf 3227941) (lf 14765654096) (lf 3227941) (lf 3227941))) (node (node (lf 2214830105) (lf 131956428636188) (lf 2214830105) (lf 2214830105)) (node (lf 103366442483872) (lf 1135043453861691476) (lf 103366442483872) (lf 103366442483872)) (node (lf 136905372803241) (lf 8559982882616152113166) (lf 136905372803241) (lf 136905372803241)) (lf 3375481))) (node (node (node (lf 581639) (lf 123157383012404) (lf 581639) (lf 581639)) (node (lf 1062952877965000868) (lf 918833285667848244) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 121510062301325) (lf 1022407285298987028) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 90170020102166) (lf 974931) (lf 974931))) (node (node (lf 2214731789) (lf 136353804124165) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 1035945574522470458) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415255) (lf 15235072038) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121530463204868280) (lf 8560172045895129923620) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14563877013) (lf 119859250151452) (lf 14563877013) (lf 14563877013)) (node (lf 11584834533905444192282) (lf 15034138830) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 134705812644037) (lf 7674521151578461880332) (lf 134705812644037) (lf 134705812644037)) (lf 3440955)) (node (node (lf 12148088997) (lf 8486313017503677579310) (lf 12148088997) (lf 12148088997)) (node (lf 125907840344261) (lf 1080990368768327782) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056429) (lf 101164599672846) (lf 2056429) (lf 2056429)) (lf 3441023))) (node (node (node (lf 1187973) (lf 1035930177937129530) (lf 1187973) (lf 1187973)) (node (lf 131403519221927) (lf 1135024765922148404) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074416656582) (lf 1022425977131155478) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056371) (lf 6789140494130157486106) (lf 2056371) (lf 2056371))) (node (node (lf 7674638256168252850316) (lf 126458870669414) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424759956) (lf 8855464078357723643962) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509721) (lf 15235219512) (lf 123709622509721) (lf 123709622509721)) (node (lf 909375) (lf 14765391920) (lf 909375) (lf 909375))) (node (node (lf 33537319477275) (lf 13825114140) (lf 33537319477275) (lf 33537319477275)) (node (lf 12685107381) (lf 1117019165250486374) (lf 12685107381) (lf 12685107381)) (node (lf 135805324288199) (lf 990896381021896716) (lf 135805324288199) (lf 135805324288199)) (lf 3244369)) (node (node (lf 1384489) (lf 963882482120884270) (lf 1384489) (lf 1384489)) (node (lf 7896134315035445444742) (lf 1117024663613931632) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194637) (lf 990874391325884436) (lf 7584194637) (lf 7584194637)) (lf 13825515548)))) (node (node (node (node (lf 286739) (lf 837765197128482862) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 1135002771931168814) (lf 15637881001) (lf 15637881001)) (node (lf 14027399365) (lf 9298276037806919712880) (lf 14027399365) (lf 14027399365)) (node (lf 16175194343) (lf 7969822183543728963604) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476885643) (lf 15034073221) (lf 11476885643) (lf 11476885643)) (node (lf 16174686383) (lf 927853685907226682) (lf 16174686383) (lf 16174686383)) (node (lf 123709085556881) (lf 16845586458) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549813) (lf 90170691190816) (lf 16980549813) (lf 16980549813))) (node (node (lf 83572884127876) (lf 810743593928343580) (lf 83572884127876) (lf 83572884127876)) (node (lf 1107989974287171734) (lf 1135019264605585484) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 139103322218701) (lf 1022435876628267088) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211543) (lf 14765506622) (lf 3211543) (lf 3211543))) (node (node (lf 516129) (lf 126458199326748) (lf 516129) (lf 516129)) (node (lf 12819308721) (lf 131956428636244) (lf 12819308721) (lf 12819308721)) (node (lf 136904835916005) (lf 6936651389728249266190) (lf 136904835916005) (lf 136904835916005)) (lf 3457383))) (node (node (node (lf 1089541) (lf 1080959577006932014) (lf 1089541) (lf 1089541)) (node (lf 11476967565) (lf 8855464071760653877294) (lf 11476967565) (lf 11476967565)) (node (lf 14698504331) (lf 1022399588314824718) (lf 14698504331) (lf 14698504331)) (node (lf 132507057660081) (lf 6936669408524805292054) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113811198713999) (lf 126452763508820) (lf 113811198713999) (lf 113811198713999)) (node (lf 12550840499) (lf 1135020368278290490) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369477) (lf 1022420480512458788) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543863466164280) (lf 108862389141536) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214797333) (lf 117659824193564) (lf 2214797333) (lf 2214797333)) (node (lf 12416622761) (lf 9150621000632472748108) (lf 12416622761) (lf 12416622761)) (node (lf 827491) (lf 7674485122781442850828) (lf 827491) (lf 827491)) (lf 3457327)) (node (node (lf 123156108083344) (lf 1080989262411497500) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624713411) (lf 131956026818672) (lf 13624713411) (lf 13624713411)) (node (lf 9150634525732254580904) (lf 6936696425724523053070) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3187075))) (node (node (node (lf 1630343) (lf 1116991672560844852) (lf 1630343) (lf 1630343)) (node (lf 1062952877964951692) (lf 1117005969366122548) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8117504253868195217548) (lf 1022420479438716948) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13651122103079349665842) (lf 990896381692985366) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5436088337) (lf 138552827502716) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337364) (lf 123159933567034) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 972895731106496662) (lf 1022425978875985968) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2072701) (lf 101166210285606) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576596) (lf 1116994970222805020) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911276699) (lf 136353804828792) (lf 105015911276699) (lf 105015911276699)) (node (lf 134705543946405) (lf 6936669403027247153164) (lf 134705543946405) (lf 134705543946405)) (lf 3350935)) (node (node (lf 1368103) (lf 927843789497122862) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 1135043459901522040) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056431) (lf 990899679691046926) (lf 2056431) (lf 2056431)) (lf 138547391594503))) (node (node (node (lf 1253521) (lf 1135009369739460666) (lf 1253521) (lf 1253521)) (node (lf 105015105872015) (lf 1135026964945403956) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074416623758) (lf 1044959918186889238) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9224480056518695862450) (lf 8560081968405024210970) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10403094675) (lf 138553498591356) (lf 10403094675) (lf 10403094675)) (node (lf 12819308723) (lf 9150620990736868098106) (lf 12819308723) (lf 12819308723)) (node (lf 136904298930329) (lf 1044959920737026108) (lf 136904298930329) (lf 136904298930329)) (node (lf 3178761) (lf 104465953177656) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 125358150811676) (lf 18143888187405) (lf 18143888187405)) (node (lf 1548469) (lf 1135043459364651128) (lf 1548469) (lf 1548469)) (node (lf 135805189808295) (lf 118756651761676) (lf 135805189808295) (lf 135805189808295)) (lf 3490133)) (node (node (lf 7046766631) (lf 9150503890549486485550) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489704943750) (lf 1080989269927788644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177957) (lf 990876590349172756) (lf 16175177957) (lf 16175177957)) (lf 14361526277)))) (node (node (node (node (lf 1597573) (lf 113261375709230) (lf 1597573) (lf 1597573)) (node (lf 1433771) (lf 1080981569990950958) (lf 1433771) (lf 1433771)) (node (lf 15638077641) (lf 1022401787203895308) (lf 15638077641) (lf 15638077641)) (node (lf 16040911023) (lf 103364025614356) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143965709) (lf 136353267359864) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 8412634134196832010298) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906966728) (lf 1022418281220735008) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 991351) (lf 96767761055776) (lf 991351) (lf 991351))) (node (node (lf 1237015) (lf 95663149137948) (lf 1237015) (lf 1237015)) (node (lf 1405154423310975000) (lf 1035945575730430028) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 138553297944780) (lf 124809335472216) (lf 138553297944780) (lf 138553297944780)) (node (lf 3375389) (lf 8560226106682844512324) (lf 3375389) (lf 3375389))) (node (node (lf 4228079631) (lf 15034171420) (lf 4228079631) (lf 4228079631)) (node (lf 12685090977) (lf 1080989262411497556) (lf 12685090977) (lf 12685090977)) (node (lf 132506789404841) (lf 990874390923231246) (lf 132506789404841) (lf 132506789404841)) (lf 3375473))) (node (node (node (lf 565253) (lf 1135002772669693998) (lf 565253) (lf 565253)) (node (lf 15906250917) (lf 9298239972726016966702) (lf 15906250917) (lf 15906250917)) (node (lf 12248998395249496195084) (lf 1022425976594284558) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8892402629997261095088) (lf 6789122477532624715798) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7600842263877932630150) (lf 138547391594580) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466531) (lf 1026922976333430842) (lf 1466531) (lf 1466531)) (node (lf 12544308436063486623812) (lf 1044959919126413348) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905641238713) (lf 127554087092256) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5972959257) (lf 1035926877187244060) (lf 5972959257) (lf 5972959257)) (node (lf 136901614280857) (lf 9298276018015710412876) (lf 136901614280857) (lf 136901614280857)) (node (lf 1859779) (lf 5903624713299868942348) (lf 1859779) (lf 1859779)) (lf 3424565)) (node (node (lf 12013838499) (lf 1117019159478976540) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 126458871332966) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 893003) (lf 7969714093854136991758) (lf 893003) (lf 893003)) (lf 3416479))) (node (node (node (lf 335897) (lf 918836587491065914) (lf 335897) (lf 335897)) (node (lf 34637904994319) (lf 1026919677798547508) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898083468) (lf 124809334915092) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007251) (lf 14765178902) (lf 2007251) (lf 2007251))) (node (node (lf 11879456911) (lf 126458468016230) (lf 11879456911) (lf 11879456911)) (node (lf 103916265447573) (lf 1117012566838542394) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108003719927611542) (lf 1044959919931719728) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 208915598770236) (lf 127554489745446) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 120409073868939) (lf 117661435002908) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150619963546) (lf 131956026753136) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9003074083391570215076) (lf 6936696424625011425292) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439)) (node (node (lf 11342766243) (lf 1008908582789791790) (lf 11342766243) (lf 11342766243)) (node (lf 12027736542807803314182) (lf 136354476015736) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1859755) (lf 118756785979406) (lf 1859755) (lf 1859755)) (lf 98964972404764))) (node (node (node (lf 1646745) (lf 117661435486284) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 1117015864970772532) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1513254010118275088) (lf 1022408385213284378) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8121131093) (lf 103364428267546) (lf 8121131093) (lf 8121131093))) (node (node (lf 12013723795) (lf 1135032459349426276) (lf 12013723795) (lf 12013723795)) (node (lf 16577454265) (lf 113263388557388) (lf 16577454265) (lf 16577454265)) (node (lf 1117012018962432152) (lf 1130522266477199422) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3293449) (lf 14765457464) (lf 3293449) (lf 3293449))) (node (node (lf 10478020867438799962132) (lf 138552290541596) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564735) (lf 126458199326804) (lf 1564735) (lf 1564735)) (node (lf 9076843046387410583718) (lf 5682263785514463297550) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277145)) (node (node (lf 3825606697) (lf 119860593279022) (lf 3825606697) (lf 3825606697)) (node (lf 5973286983) (lf 1117019166458445926) (lf 5973286983) (lf 5973286983)) (node (lf 16980484325) (lf 6936696429023057936404) (lf 16980484325) (lf 16980484325)) (lf 14630838300)))) (node (node (node (node (lf 1597575) (lf 117659422220334) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 1035947772740419630) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 1022418279878557708) (lf 13893214411) (lf 13893214411)) (node (lf 62129454063665) (lf 107762072190996) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731940491) (lf 14362386516) (lf 9731940491) (lf 9731940491)) (node (lf 1450129) (lf 9298077849736501100602) (lf 1450129) (lf 1450129)) (node (lf 8855446076609906933904) (lf 1022435873407041568) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16712130775) (lf 103364830920736) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429659287) (lf 1026916379263352860) (lf 14429659287) (lf 14429659287)) (node (lf 1515701) (lf 1026940575498928204) (lf 1515701) (lf 1515701)) (node (lf 123709890896033) (lf 127558584336488) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244321) (lf 114362497499206) (lf 3244321) (lf 3244321))) (node (node (lf 188431) (lf 136354072559644) (lf 188431) (lf 188431)) (node (lf 104466222612656) (lf 1117019159478976596) (lf 104466222612656) (lf 104466222612656)) (node (lf 132506789388489) (lf 6789095451536813932558) (lf 132506789388489) (lf 132506789388489)) (lf 3482023))) (node (node (node (lf 1613957) (lf 98964972666932) (lf 1613957) (lf 1613957)) (node (lf 15906349221) (lf 981886985428222004) (lf 15906349221) (lf 15906349221)) (node (lf 121509793849485) (lf 15234875406) (lf 121509793849485) (lf 121509793849485)) (node (lf 974965) (lf 7674566193072293806102) (lf 974965) (lf 974965))) (node (node (lf 1140973581) (lf 126458199580774) (lf 1140973581) (lf 1140973581)) (node (lf 1482805) (lf 1135009369000935482) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486509076) (lf 1022421580158320678) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1121531563521933496) (lf 101166076067876) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12416393367) (lf 918836583665713180) (lf 12416393367) (lf 12416393367)) (node (lf 11584834534455804051498) (lf 126457662455892) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 107598678076773038304280644) (lf 81373255860236) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3277113)) (node (node (lf 10773132748219717271556) (lf 1135043453861691420) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 55531042086981) (lf 1035953272982913124) (lf 55531042086981) (lf 55531042086981)) (node (lf 614443) (lf 7305658328797149446158) (lf 614443) (lf 614443)) (lf 3539325))) (node (node (node (lf 1187975) (lf 119859250765882) (lf 1187975) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 119861130199092) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858267791) (lf 1022405086409916438) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023635) (lf 6936696432321592819738) (lf 2023635) (lf 2023635))) (node (node (lf 14026940557) (lf 138553095921788) (lf 14026940557) (lf 14026940557)) (node (lf 134702859460773) (lf 1080987068354396218) (lf 134702859460773) (lf 134702859460773)) (node (lf 1549287205720621080) (lf 1130507972423172152) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 1139548161054703836) (lf 107763951239216) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 119859250946186) (lf 1035940071326973980) (lf 119859250946186) (lf 119859250946186)) (node (lf 33539064504349) (lf 126458871267430) (lf 33539064504349) (lf 33539064504349)) (node (lf 108203214782563847118798886) (lf 7674638245168773726220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342663)) (node (node (lf 127005338427555) (lf 9150422825756193669166) (lf 127005338427555) (lf 127005338427555)) (node (lf 118211393151171) (lf 1135032465053679716) (lf 118211393151171) (lf 118211393151171)) (node (lf 9224444023323630321834) (lf 5903633724897170210836) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 102263507337244))) (node (node (node (lf 1812045835) (lf 1035940073541779532) (lf 1812045835) (lf 1812045835)) (node (lf 1450033) (lf 9150611980239078457396) (lf 1450033) (lf 1450033)) (node (lf 114912858316945) (lf 1022421579353014298) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566517) (lf 108861986488346) (lf 8389566517) (lf 8389566517))) (node (node (lf 7748434236364146507923) (lf 1117019159478976519) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013854871) (lf 1117005970976735308) (lf 12013854871) (lf 12013854871)) (node (lf 1126020867820241098) (lf 1044959921273897028) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3260685) (lf 114361826410556) (lf 3260685) (lf 3260685))) (node (node (lf 2214813711) (lf 125351037141020) (lf 2214813711) (lf 2214813711)) (node (lf 516143) (lf 15034171476) (lf 516143) (lf 516143)) (node (lf 66527500755045) (lf 7010429358823966933006) (lf 66527500755045) (lf 66527500755045)) (lf 3391845)) (node (node (lf 11879653543) (lf 1117005968963469358) (lf 11879653543) (lf 11879653543)) (node (lf 7047028805) (lf 1135043460572610680) (lf 7047028805) (lf 7047028805)) (node (lf 2072813) (lf 87970862596116) (lf 2072813) (lf 2072813)) (lf 125353386082332))))) (node (node (node (node (node (lf 286727) (lf 138547391594524) (lf 286727) (lf 286727)) (node (lf 15637749925) (lf 1026916379263664174) (lf 15637749925) (lf 15637749925)) (node (lf 14027399367) (lf 9150666050922397696102) (lf 14027399367) (lf 14027399367)) (node (lf 7584210991) (lf 91269397528596) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403045515) (lf 14362984583) (lf 10403045515) (lf 10403045515)) (node (lf 1369155862660448272) (lf 9150666023434607001652) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 123709085556937) (lf 124809334964250) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712114405) (lf 6493992592248802672672) (lf 16712114405) (lf 16712114405))) (node (node (lf 83418980840614172431630340) (lf 1135039055815114759) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989974287270054) (lf 1035940071327039564) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123709890977997) (lf 1044959921408114758) (lf 123709890977997) (lf 123709890977997)) (node (lf 3277077) (lf 108864402407486) (lf 3277077) (lf 3277077))) (node (node (lf 270359) (lf 14631485468) (lf 270359) (lf 270359)) (node (lf 12819341497) (lf 138553095848020) (lf 12819341497) (lf 12819341497)) (node (lf 66527500738633) (lf 5903633721598635327502) (lf 66527500738633) (lf 66527500738633)) (lf 3359079))) (node (node (node (lf 1597587) (lf 1026916381612605486) (lf 1597587) (lf 1597587)) (node (lf 11879669925) (lf 1117015864568119342) (lf 11879669925) (lf 11879669925)) (node (lf 14698537163) (lf 124809334849548) (lf 14698537163) (lf 14698537163)) (node (lf 132507192074449) (lf 5903651740395191353366) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9961448974183116652550) (lf 15033073671) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466419) (lf 1035941176475959354) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1022408385884373028) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 107762877497376) (lf 2039929) (lf 2039929))) (node (node (lf 2214797335) (lf 918833285130780700) (lf 2214797335) (lf 2214797335)) (node (lf 1515673) (lf 9150611993433217990732) (lf 1515673) (lf 1515673)) (node (lf 123709823778976) (lf 5903597691702104670220) (lf 123709823778976) (lf 123709823778976)) (node (lf 3260709) (lf 127557308317776) (lf 3260709) (lf 3260709))) (node (node (lf 1297054836503805968) (lf 136354475212828) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 4765294659) (lf 15034171606) (lf 4765294659) (lf 4765294659)) (node (lf 9150666052579048063176) (lf 84671925010446) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3408249))) (node (node (node (lf 1171591) (lf 1026919680013271092) (lf 1171591) (lf 1171591)) (node (lf 1062946280492531852) (lf 963882482523537460) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 121509793800333) (lf 1022408384810631188) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 96767089967126) (lf 974899) (lf 974899))) (node (node (lf 3288473613) (lf 136353804230776) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 1080981570796257338) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 16845684774) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072827) (lf 14765293604) (lf 2072827) (lf 2072827))) (node (node (lf 12416458905) (lf 123157785034780) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559963) (lf 125358688551012) (lf 105016045559963) (lf 105016045559963)) (node (lf 134705812644005) (lf 990874390789013516) (lf 134705812644005) (lf 134705812644005)) (lf 3473723)) (node (node (lf 15369314469) (lf 9150395804158429397038) (lf 15369314469) (lf 15369314469)) (node (lf 918844288368394372) (lf 1117019165787357286) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941707) (lf 103363622961166) (lf 1941707) (lf 1941707)) (lf 3473791))) (node (node (node (lf 1253509) (lf 1080966174076698682) (lf 1253509) (lf 1253509)) (node (lf 105015240155279) (lf 123159933517876) (lf 105015240155279) (lf 105015240155279)) (node (lf 936862535504150670) (lf 1022431474689376278) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1859795) (lf 90170288537626) (lf 1859795) (lf 1859795))) (node (node (lf 1543675923) (lf 131956428808304) (lf 1543675923) (lf 1543675923)) (node (lf 9002839869819446395028) (lf 9150611983537613340730) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136903762043081) (lf 16845832248) (lf 136903762043081) (lf 136903762043081)) (node (lf 210014640652350) (lf 127555160834096) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 15944730714125) (lf 14362984476) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548475) (lf 1135033563760001126) (lf 1548475) (lf 1548475)) (node (lf 135805324288167) (lf 104463000387596) (lf 135805324288167) (lf 135805324288167)) (lf 3293521)) (node (node (lf 2751782949) (lf 1008918478394589230) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 1135039062123446384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501029) (lf 82473304375316) (lf 8389501029) (lf 8389501029)) (lf 13825531932)))) (node (node (node (node (lf 1138821) (lf 918829990421299246) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034123428) (lf 119861130149934) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270277) (lf 1022395190134030348) (lf 14564270277) (lf 14564270277)) (node (lf 16175194319) (lf 101165002326036) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624369291) (lf 125358151082084) (lf 13624369291) (lf 13624369291)) (node (lf 11879702697) (lf 918836584202731578) (lf 11879702697) (lf 11879702697)) (node (lf 132505178579089) (lf 1022407286104293408) (lf 132505178579089) (lf 132505178579089)) (node (lf 16443547829) (lf 91270202834976) (lf 16443547829) (lf 16443547829))) (node (node (lf 810731505810817156) (lf 837765192095219740) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989973884518550) (lf 119861130395724) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1135030266232520908) (lf 124809335406672) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3227927) (lf 127556100358206) (lf 3227927) (lf 3227927))) (node (node (lf 1812127759) (lf 131955757547548) (lf 1812127759) (lf 1812127759)) (node (lf 12819308705) (lf 136354475212884) (lf 12819308705) (lf 12819308705)) (node (lf 128108608659657) (lf 7231799294908138962958) (lf 128108608659657) (lf 128108608659657)) (lf 3359083))) (node (node (node (lf 106501) (lf 1116988374025961518) (lf 106501) (lf 106501)) (node (lf 12684976269) (lf 9150611976940543574062) (lf 12684976269) (lf 12684976269)) (node (lf 1679437) (lf 1022405085873045518) (lf 1679437) (lf 1679437)) (node (lf 132506789224625) (lf 990876590483390486) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 113811198697611) (lf 131950321729620) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170915) (lf 117660227108922) (lf 12148170915) (lf 12148170915)) (node (lf 46734814781461) (lf 1022421580024102948) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543863466033208) (lf 114359947362336) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3825410069) (lf 119858847449116) (lf 3825410069) (lf 3825410069)) (node (lf 12416622745) (lf 9298194953222417596492) (lf 12416622745) (lf 12416622745)) (node (lf 843875) (lf 990869992742436876) (lf 843875) (lf 843875)) (lf 3244337)) (node (node (lf 2617548835) (lf 1117018059967332380) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 136354073329784) (lf 14161584323) (lf 14161584323)) (node (lf 9150666052579047833768) (lf 7010483402019495477262) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3219847))) (node (node (node (lf 204817) (lf 1116991671687872519) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 1135020367875637300) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 1022425976996937748) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023669) (lf 104463671476246) (lf 2023669) (lf 2023669))) (node (node (lf 5436219409) (lf 15034171527) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 1026940574290968634) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108004270019068054) (lf 1022431476434206768) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 208915598835820) (lf 103365233573926) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1269787) (lf 1135009369000722460) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 138552828084348) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003074085041039229124) (lf 990876589812301836) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3547567)) (node (node (lf 10846892702916925472774) (lf 837765193840148526) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1026932878649892996) (lf 125359359737956) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1958091) (lf 107761669537806) (lf 1958091) (lf 1958091)) (lf 95666437472284))) (node (node (node (lf 1384593) (lf 113263388958796) (lf 1384593) (lf 1384593)) (node (lf 131404458745999) (lf 1026943872423198772) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071970524325265550) (lf 15234940950) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2007157) (lf 96767358402586) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 1035953267547095140) (lf 12013707411) (lf 12013707411)) (node (lf 12416606359) (lf 9298194943326812946490) (lf 12416606359) (lf 12416606359)) (node (lf 1117015867454570696) (lf 15235252284) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3211529) (lf 107764488110136) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477269) (lf 126457662455836) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980091061) (lf 14631485524) (lf 16980091061) (lf 16980091061)) (node (lf 9076870068535266394310) (lf 14765096972) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178841)) (node (node (lf 3288670245) (lf 9298077843139431333934) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 1117018066946818148) (lf 1646665) (lf 1646665)) (node (lf 16980517101) (lf 84672327663636) (lf 16980517101) (lf 16980517101)) (lf 14362386460)))) (node (node (node (node (lf 1138823) (lf 95666437783598) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 1117010367009980462) (lf 1400995) (lf 1400995)) (node (lf 15638143177) (lf 1022405085738827788) (lf 15638143177) (lf 15638143177)) (node (lf 16040714415) (lf 990896381558767636) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887580933094851559428) (lf 136353267253255) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 132503030849681) (lf 8486421110491804434490) (lf 132503030849681) (lf 132503030849681)) (node (lf 8265082710607389065360) (lf 1022420480244023328) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147495) (lf 6936804522011184791584) (lf 8121147495) (lf 8121147495))) (node (node (lf 1252013892092182534) (lf 117659421491228) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11511308765289616048152) (lf 1080981572004216908) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 138553499295948) (lf 1044959922616074328) (lf 138553499295948) (lf 138553499295948)) (node (lf 3490077) (lf 8560262135479863541828) (lf 3490077) (lf 3490077))) (node (node (lf 221199) (lf 125358956118044) (lf 221199) (lf 221199)) (node (lf 12685025441) (lf 1117018059967332436) (lf 12685025441) (lf 12685025441)) (node (lf 136904835915977) (lf 82472901722126) (lf 136904835915977) (lf 136904835915977)) (lf 3408241))) (node (node (node (lf 1155205) (lf 837768495663366196) (lf 1155205) (lf 1155205)) (node (lf 12685025421) (lf 9298276001523035996206) (lf 12685025421) (lf 12685025421)) (node (lf 12249124496039062568972) (lf 1022431474152505358) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1085498367919390896) (lf 6936696430122569564182) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 927837190414786694) (lf 14631485573) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1466515) (lf 1035930175722389562) (lf 1466515) (lf 1466515)) (node (lf 12544182333624451366932) (lf 15235055652) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 136905641107641) (lf 91270471270436) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5973155865) (lf 1080962874132037660) (lf 5973155865) (lf 5973155865)) (node (lf 16711622825) (lf 14362984532) (lf 16711622825) (lf 16711622825)) (node (lf 1859747) (lf 6936642381429482881036) (lf 1859747) (lf 1859747)) (lf 3522869)) (node (node (lf 11476983971) (lf 1135033558256893980) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 131956429471856) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 990879888481452046) (lf 892971) (lf 892971)) (lf 3441021))) (node (node (node (lf 598057) (lf 113262180999226) (lf 598057) (lf 598057)) (node (lf 34637770711055) (lf 1080962874132299828) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 1044959918052671508) (lf 114912858300615) (lf 114912858300615)) (node (lf 2007219) (lf 127553416003606) (lf 2007219) (lf 2007219))) (node (node (lf 14026940559) (lf 131956026171504) (lf 14026940559) (lf 14026940559)) (node (lf 134702859493557) (lf 1135026965348057146) (lf 134702859493557) (lf 134702859493557)) (node (lf 1777753) (lf 15235153968) (lf 1777753) (lf 1777753)) (node (lf 1711436585663037500) (lf 101166881374256) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 102264984453258) (lf 119860458258460) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224218816401005428890) (lf 136354073264248) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1892455) (lf 7010483400919983849484) (lf 1892455) (lf 1892455)) (lf 3211591)) (node (node (lf 11745435815) (lf 8412553062806469427246) (lf 11745435815) (lf 11745435815)) (node (lf 118211393167559) (lf 138553499271292) (lf 118211393167559) (lf 118211393167559)) (node (lf 2056395) (lf 14765113358) (lf 2056395) (lf 2056395)) (lf 98959536390151))) (node (node (node (lf 1646761) (lf 123158993608780) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 1135030263480287284) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513271052884049936) (lf 1022413882771505178) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 8121131061) (lf 990896381961420826) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 1135032459483644004) (lf 14161207443) (lf 14161207443)) (node (lf 12416508055) (lf 117661570269260) (lf 12416508055) (lf 12416508055)) (node (lf 1117015867454455960) (lf 1044959920871243838) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3326217) (lf 104466221613116) (lf 3326217) (lf 3326217))) (node (node (lf 10478020867438799962124) (lf 14361985052) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228341807) (lf 131955757547604) (lf 4228341807) (lf 4228341807)) (node (lf 9076870067985174806694) (lf 5903624714399380570126) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163)) (node (node (lf 7046832169) (lf 123159128162350) (lf 7046832169) (lf 7046832169)) (node (lf 7047028807) (lf 1135033564967960678) (lf 7047028807) (lf 7047028807)) (node (lf 15906676941) (lf 7231844334202947633172) (lf 15906676941) (lf 15906676941)) (lf 15033475100)))) (node (node (node (node (lf 1204363) (lf 119858445459502) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 1080983769014206510) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 1022420478901846028) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992464) (lf 114359142055956) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112709673787531) (lf 14362402900) (lf 112709673787531) (lf 112709673787531)) (node (lf 1974449) (lf 113262180597818) (lf 1974449) (lf 1974449)) (node (lf 8855446076609772716176) (lf 124809335013408) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2040055) (lf 104464342564896) (lf 2040055) (lf 2040055))) (node (node (lf 14429642899) (lf 1035923578652311580) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 1117015866581385292) (lf 12416622761) (lf 12416622761)) (node (lf 123709622460577) (lf 1859804) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293473) (lf 14765572166) (lf 3293473) (lf 3293473))) (node (node (lf 516119) (lf 138553095847964) (lf 516119) (lf 516119)) (node (lf 104466222612640) (lf 1135033558256894036) (lf 104466222612640) (lf 104466222612640)) (node (lf 132506789388457) (lf 6936669404126758780942) (lf 132506789388457) (lf 132506789388457)) (lf 3359091))) (node (node (node (lf 122887) (lf 98961684070407) (lf 122887) (lf 122887)) (node (lf 15906152589) (lf 1008908583192444980) (lf 15906152589) (lf 15906152589)) (node (lf 121510062301381) (lf 16845488142) (lf 121510062301381) (lf 121510062301381)) (node (lf 958547) (lf 7969714098252183502870) (lf 958547) (lf 958547))) (node (node (lf 2214731791) (lf 126458199597158) (lf 2214731791) (lf 2214731791)) (node (lf 31339638579237) (lf 119861130248250) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441748119) (lf 1022425978204897318) (lf 119311441748119) (lf 119311441748119)) (node (lf 1121531563521802424) (lf 7010609514903689986084) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14563877015) (lf 113262180384796) (lf 14563877015) (lf 14563877015)) (node (lf 11584834534455804051482) (lf 136353267253332) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 107598678076773038304280612) (lf 5682272791614206427148) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309881)) (node (node (lf 10773348927599102173188) (lf 6862999539014284247086) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 97926090784102505085681668) (lf 1080989269256700004) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13355938164704931299370) (lf 91268994875406) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3359103))) (node (node (node (lf 1253511) (lf 123157785649210) (lf 1253511) (lf 1253511)) (node (lf 97318524510351) (lf 123159665082420) (lf 97318524510351) (lf 97318524510351)) (node (lf 131405666967695) (lf 1022407285433204758) (lf 131405666967695) (lf 131405666967695)) (node (lf 2023603) (lf 7010483408616565243930) (lf 2023603) (lf 2023603))) (node (node (lf 11879587985) (lf 138553095938172) (lf 11879587985) (lf 11879587985)) (node (lf 134702322458773) (lf 1117015865373425722) (lf 134702322458773) (lf 134702322458773)) (node (lf 1549304248486395928) (lf 1022425979412856888) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1139548161054703804) (lf 108863462883376) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 981886983751221386) (lf 1080976068271767580) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860085) (lf 136354475917432) (lf 68723570860085) (lf 68723570860085)) (node (lf 108203214782563297027211302) (lf 96766418878476) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3457357)) (node (node (lf 15503515811) (lf 9297996778346138517550) (lf 15503515811) (lf 15503515811)) (node (lf 127007486173379) (lf 1080990369036763238) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941613) (lf 6789077440436839301140) (lf 1941613) (lf 1941613)) (lf 102258473926663))) (node (node (node (lf 9597722763) (lf 1117004866700378188) (lf 9597722763) (lf 9597722763)) (node (lf 62125695688745) (lf 9298185932829023305780) (lf 62125695688745) (lf 62125695688745)) (node (lf 123709085573321) (lf 1130507970409906202) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852564565) (lf 114359544709146) (lf 7852564565) (lf 7852564565))) (node (node (lf 46731190542357) (lf 1135033558861054054) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819161239) (lf 1135020369486250060) (lf 12819161239) (lf 12819161239)) (node (lf 1126020867820241050) (lf 15235317828) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3162383) (lf 118759872987196) (lf 3162383) (lf 3162383))) (node (node (lf 4228128795) (lf 126450682986524) (lf 4228128795) (lf 4228128795)) (node (lf 1564859) (lf 125358956118100) (lf 1564859) (lf 1564859)) (node (lf 66528037642343) (lf 7231790287708884205582) (lf 66528037642343) (lf 66528037642343)) (lf 3424613)) (node (node (lf 12416524455) (lf 1135020367472984110) (lf 12416524455) (lf 12416524455)) (node (lf 5973352521) (lf 9150621013826612281444) (lf 5973352521) (lf 5973352521)) (node (lf 1941709) (lf 6789140490831622602772) (lf 1941709) (lf 1941709)) (lf 131950321729564))))) (node (node (node (node (node (lf 155659) (lf 138546786828295) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 1035923578652622894) (lf 12416589993) (lf 12416589993)) (node (lf 14564270279) (lf 9298240003512342544486) (lf 14564270279) (lf 14564270279)) (node (lf 909415) (lf 96766955749396) (lf 909415) (lf 909415))) (node (node (lf 11476787339) (lf 14631420037) (lf 11476787339) (lf 11476787339)) (node (lf 11879702697) (lf 9298239976024551850036) (lf 11879702697) (lf 11879702697)) (node (lf 132505178579145) (lf 1044959918455324698) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712114357) (lf 6789140497428692369440) (lf 16712114357) (lf 16712114357))) (node (node (lf 83418980840616371656237060) (lf 1135043454465704056) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1107989974287270038) (lf 1080976068271833164) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 139103322218715) (lf 15235334214) (lf 139103322218715) (lf 139103322218715)) (node (lf 3293461) (lf 114361960628286) (lf 3293461) (lf 3293461))) (node (node (lf 4228128783) (lf 15034138652) (lf 4228128783) (lf 4228128783)) (node (lf 12819341489) (lf 125359358771284) (lf 12819341489) (lf 12819341489)) (node (lf 66527500738601) (lf 6493929531958414721038) (lf 66527500738601) (lf 66527500738601)) (lf 3408231))) (node (node (node (lf 1597603) (lf 1035923580733145134) (lf 1597603) (lf 1597603)) (node (lf 11879669901) (lf 1135030263077634094) (lf 11879669901) (lf 11879669901)) (node (lf 13893197963) (lf 1044959917515800588) (lf 13893197963) (lf 13893197963)) (node (lf 132507191877809) (lf 6493947550754970746902) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 96216999387275) (lf 15033491540) (lf 96216999387275) (lf 96216999387275)) (node (lf 3959857203) (lf 1080977172749746234) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1022413883442593828) (lf 14698569923) (lf 14698569923)) (node (lf 66527500640313) (lf 7674737335355692335136) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3825410071) (lf 113261777682460) (lf 3825410071) (lf 3825410071)) (node (lf 2039993) (lf 9298185946023162839116) (lf 2039993) (lf 2039993)) (node (lf 123709555343520) (lf 6493893502061884063756) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162407) (lf 14765719640) (lf 3162407) (lf 3162407))) (node (node (lf 15100813465) (lf 138553498501148) (lf 15100813465) (lf 15100813465)) (node (lf 5570617411) (lf 125358957052004) (lf 5570617411) (lf 5570617411)) (node (lf 9150666052579048063144) (lf 6493974567954688507918) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424633))) (node (node (node (lf 1237127) (lf 1026919677798285319) (lf 1237127) (lf 1237127)) (node (lf 1062952877965000844) (lf 1008918478797242420) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 130306960629901) (lf 1022413882368851988) (lf 130306960629901) (lf 130306960629901)) (node (lf 811059) (lf 101165136543766) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 136353804247160) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 1117010367815286842) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116066455) (lf 1022418282294476848) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056411) (lf 127554355527716) (lf 2056411) (lf 2056411))) (node (node (lf 14563942553) (lf 1026922976333217820) (lf 14563942553) (lf 14563942553)) (node (lf 103916399648923) (lf 126458200178790) (lf 103916399648923) (lf 103916399648923)) (node (lf 128108474179749) (lf 82472767504396) (lf 128108474179749) (lf 128108474179749)) (lf 3506491)) (node (node (lf 15369412773) (lf 9297969756748374245422) (lf 15369412773) (lf 15369412773)) (node (lf 8412634141899923931268) (lf 1117024663345496176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941675) (lf 990896381156114446) (lf 1941675) (lf 1941675)) (lf 3506559))) (node (node (node (lf 1384581) (lf 1116994971095728186) (lf 1384581) (lf 1384581)) (node (lf 131403519221903) (lf 1080983769416859700) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781587041621250719886) (lf 1022435872735952918) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859763) (lf 8560036932408750424090) (lf 1859763) (lf 1859763))) (node (node (lf 1812111379) (lf 131956428824688) (lf 1812111379) (lf 1812111379)) (node (lf 9002857884217955877012) (lf 9298185936127558189114) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136903762043033) (lf 1022431477239513148) (lf 136903762043033) (lf 136903762043033)) (node (lf 3416479) (lf 7010609525898806263864) (lf 3416479) (lf 3416479))) (node (node (lf 33537051025429) (lf 14631419932) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091067) (lf 1117024662808625264) (lf 16980091067) (lf 16980091067)) (node (lf 128108608413863) (lf 107761535320076) (lf 128108608413863) (lf 128108608413863)) (lf 3342673)) (node (node (lf 3288670247) (lf 8412634127599762243630) (lf 3288670247) (lf 3288670247)) (node (lf 8486466154191170060422) (lf 1135043460169957496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 5903651739295679725588) (lf 7315693645) (lf 7315693645)) (lf 8926167068)))) (node (node (node (node (lf 1204357) (lf 113261375692846) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 123159665033262) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 1022398488668962828) (lf 15638012101) (lf 15638012101)) (node (lf 16175194287) (lf 7010609506107596963860) (lf 16175194287) (lf 16175194287))) (node (node (lf 7453250302387237781643) (lf 126457662709862) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030849705) (lf 963882482926190650) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353737) (lf 1022408385615937568) (lf 132506252353737) (lf 132506252353737)) (node (lf 1135043461982748852) (lf 6789194540624220913696) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 98966046916740) (lf 918829986595848220) (lf 98966046916740) (lf 98966046916740)) (node (lf 1515577) (lf 123159665279052) (lf 1515577) (lf 1515577)) (node (lf 123160135155916) (lf 1044959922079203408) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293463) (lf 108864805060676) (lf 3293463) (lf 3293463))) (node (node (lf 4228079639) (lf 136353804124188) (lf 4228079639) (lf 4228079639)) (node (lf 12819243169) (lf 138553498501204) (lf 12819243169) (lf 12819243169)) (node (lf 136905372803303) (lf 7305586271203111387150) (lf 136905372803303) (lf 136905372803303)) (lf 3457387))) (node (node (node (lf 172037) (lf 1116988373152940039) (lf 172037) (lf 172037)) (node (lf 12685025445) (lf 9298185929530488422446) (lf 12685025445) (lf 12685025445)) (node (lf 44535388872717) (lf 1022408384407977998) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367919587536) (lf 84672461881366) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 783705509597364358) (lf 136348368306260) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12148170899) (lf 119859250364474) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 1022431475628900388) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775456473) (lf 118757993938976) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893717) (lf 123157382332444) (lf 5972893717) (lf 5972893717)) (node (lf 16711622837) (lf 9150666036628746534988) (lf 16711622837) (lf 16711622837)) (node (lf 1876195) (lf 78074720927756) (lf 1876195) (lf 1876195)) (lf 3309873)) (node (node (lf 11208532131) (lf 1135032458745249820) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 138553096585340) (lf 13624729795) (lf 13624729795)) (node (lf 9150666052578913616040) (lf 7231844330904412749838) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375485))) (node (node (node (lf 335889) (lf 1135006071070359604) (lf 335889) (lf 335889)) (node (lf 34637904994343) (lf 119858847711284) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898132620) (lf 1022431474555158548) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056437) (lf 7305793441184017317910) (lf 2056437) (lf 2056437))) (node (node (lf 9731956877) (lf 125358956388452) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 1035947773545726010) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 1022435874480783408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1711436585663037500) (lf 104464745218086) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3959660571) (lf 113263388491804) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 15034171598) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9003074085041039229092) (lf 84671790792716) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195205)) (node (node (lf 88859811084653856798556166) (lf 963872586516086830) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 126458871365734) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 108861181181966) (lf 1958059) (lf 1958059)) (lf 95666571690012))) (node (node (node (lf 1646737) (lf 113263388975180) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 1035951071677956148) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 1022405086678351898) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 101165404979226) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161191059) (lf 1117018060839911524) (lf 14161191059) (lf 14161191059)) (node (lf 12819308711) (lf 9150666026733141884986) (lf 12819308711) (lf 12819308711)) (node (lf 1008925627905540248) (lf 16845865020) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227913) (lf 114361557975096) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477261) (lf 131955220676636) (lf 33537319477261) (lf 33537319477261)) (node (lf 2072765) (lf 15034138708) (lf 2072765) (lf 2072765)) (node (lf 9076870068535266394278) (lf 127552744914956) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211609)) (node (node (lf 3825541157) (lf 113261375291438) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 1135032465456332900) (lf 4899528773) (lf 4899528773)) (node (lf 16175177933) (lf 6051252713483388846100) (lf 16175177933) (lf 16175177933)) (lf 14361526279)))) (node (node (node (node (lf 1204359) (lf 117659422203950) (lf 1204359) (lf 1204359)) (node (lf 1532075) (lf 123159933468718) (lf 1532075) (lf 1532075)) (node (lf 8560262142083443769540) (lf 1022407284762116108) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080995317645164718) (lf 104463537258516) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000833945388945089052676) (lf 136353267376248) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450153) (lf 8855355991966666555450) (lf 1450153) (lf 1450153)) (node (lf 8855378520966094717072) (lf 1022425977802244128) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974951) (lf 7969822190140798730272) (lf 974951) (lf 974951))) (node (node (lf 10268893331) (lf 119858444746780) (lf 10268893331) (lf 10268893331)) (node (lf 1405189058262794264) (lf 1117010369023246412) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123709890961617) (lf 15235481688) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522845) (lf 1044956072983199812) (lf 3522845) (lf 3522845))) (node (node (lf 516123) (lf 126458467762204) (lf 516123) (lf 516123)) (node (lf 12416589985) (lf 1135032458745249876) (lf 12416589985) (lf 12416589985)) (node (lf 136904835915945) (lf 5903651735997144842254) (lf 136904835915945) (lf 136904835915945)) (lf 3441009))) (node (node (node (lf 1220741) (lf 918833288956182580) (lf 1220741) (lf 1220741)) (node (lf 15906250893) (lf 927843789899776052) (lf 15906250893) (lf 15906250893)) (node (lf 12249124497688531337228) (lf 1022435872199081998) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1085498367650955440) (lf 7010483406417541988374) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 927837190347636870) (lf 14631485575) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12550824099) (lf 1080966172667183162) (lf 12550824099) (lf 12550824099)) (node (lf 12544308436063486623764) (lf 1022413883576811558) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136904835801273) (lf 96768029491236) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10268893333) (lf 1116991671687872540) (lf 10268893333) (lf 10268893333)) (node (lf 16711622809) (lf 14631419988) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069)) (lf 3211577)) (node (node (lf 8338730055520019054755) (lf 1117024657037197340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 136354475982968) (lf 46734412161093) (lf 46734412161093)) (node (lf 909387) (lf 87970459942926) (lf 909387) (lf 909387)) (lf 3473789))) (node (node (node (lf 79791760605869320014184452) (lf 102263507550266) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169894) (lf 1116991671688134708) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912858300559) (lf 15234924564) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056439) (lf 6493974574551758274586) (lf 2056439) (lf 2056439))) (node (node (lf 10805715085) (lf 136354072666232) (lf 10805715085) (lf 10805715085)) (node (lf 101716973625493) (lf 1026943872825851962) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865737) (lf 16845766704) (lf 66526426865737) (lf 66526426865737)) (node (lf 139104664395965) (lf 103365904662576) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 119857170497674) (lf 123158993141788) (lf 119857170497674) (lf 119857170497674)) (node (lf 9224227823600260169882) (lf 138553096519804) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731273252903) (lf 7674566187574735667212) (lf 57731273252903) (lf 57731273252903)) (lf 3227975)) (node (node (lf 15503532199) (lf 8486340039101441851438) (lf 15503532199) (lf 15503532199)) (node (lf 127007486189767) (lf 1035953273251348580) (lf 127007486189767) (lf 127007486189767)) (node (lf 2056363) (lf 127552879132686) (lf 2056363) (lf 2056363)) (lf 98965106622492))) (node (node (node (lf 7379454317793767374980) (lf 123158993625164) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 8486529193584326639668) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709085573325) (lf 1022418280818081818) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389566565) (lf 104463939911706) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013756563) (lf 1117019159478976517) (lf 12013756563) (lf 12013756563)) (node (lf 16577405079) (lf 123159128408140) (lf 16577405079) (lf 16577405079)) (node (lf 121510733439131) (lf 16845881406) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195149) (lf 107764756545596) (lf 3195149) (lf 3195149))) (node (node (lf 10478020865789331144716) (lf 14630420508) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228341807) (lf 136353804124244) (lf 4228341807) (lf 4228341807)) (node (lf 1908841) (lf 6051198666989325418510) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 7046897705) (lf 1026933976415895598) (lf 7046897705) (lf 7046897705)) (node (lf 5436416069) (lf 1117024664016584816) (lf 5436416069) (lf 5436416069)) (node (lf 1941733) (lf 7674566191972782178324) (lf 1941733) (lf 1941733)) (lf 15033491484)))) (node (node (node (node (lf 1335435) (lf 119858445475886) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 1135026964542750766) (lf 11745452171) (lf 11745452171)) (node (lf 14698520779) (lf 1022425976460066828) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510992432) (lf 118757188632596) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13758472331) (lf 14630821972) (lf 13758472331) (lf 13758472331)) (node (lf 16174686353) (lf 117661570121786) (lf 16174686353) (lf 16174686353)) (node (lf 1728595) (lf 1044959918857977888) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 7305793446681575456800) (lf 16577781975) (lf 16577781975))) (node (node (lf 963853893275631750) (lf 1080959575597105180) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416622745) (lf 1135030265090900044) (lf 12416622745) (lf 12416622745)) (node (lf 123709823844560) (lf 2056412) (lf 123709823844560) (lf 123709823844560)) (node (lf 3178789) (lf 127556637229126) (lf 3178789) (lf 3178789))) (node (node (lf 516111) (lf 125359358771228) (lf 516111) (lf 516111)) (node (lf 104466222547104) (lf 1117024657037197396) (lf 104466222547104) (lf 104466222547104)) (node (lf 136904835899561) (lf 7010456380421731205134) (lf 136904835899561) (lf 136904835899561)) (lf 3424627))) (node (node (node (lf 188423) (lf 119858848112692) (lf 188423) (lf 188423)) (node (lf 15906349197) (lf 8855274923874838855732) (lf 15906349197) (lf 15906349197)) (node (lf 114912724033677) (lf 1022401787740766228) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 990879889018322966) (lf 958515) (lf 958515))) (node (node (lf 3288473615) (lf 131955757719664) (lf 3288473615) (lf 3288473615)) (node (lf 31339638579221) (lf 123159665131578) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 1022431475763118118) (lf 135804250415303) (lf 135804250415303)) (node (lf 9187586568371679461560) (lf 103365099356196) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10805780629) (lf 102260219002908) (lf 10805780629) (lf 10805780629)) (node (lf 11584834534455803985946) (lf 138552290541652) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 107598678076771388835266596) (lf 5903633720499123699724) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359035)) (node (node (lf 12148056227) (lf 810743596075876398) (lf 12148056227) (lf 12148056227)) (node (lf 97926681079912863791333380) (lf 1117018066275729508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 7674638246268285353998) (lf 1958125) (lf 1958125)) (lf 3383707))) (node (node (node (lf 1384583) (lf 1026922978548154426) (lf 1384583) (lf 1384583)) (node (lf 105015240155303) (lf 1080981570393604148) (lf 105015240155303) (lf 105015240155303)) (node (lf 113813078204559) (lf 1022408384944848918) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056419) (lf 990879889286758426) (lf 2056419) (lf 2056419))) (node (node (lf 14027071633) (lf 125359359041636) (lf 14027071633) (lf 14027071633)) (node (lf 6936804533563976614036) (lf 1135030263882940474) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509769) (lf 1022435875017654328) (lf 123709622509769) (lf 123709622509769)) (node (lf 1139548160517701820) (lf 114361021104176) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 18143888236565) (lf 1117004865827602460) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860061) (lf 138553499172988) (lf 68723570860061) (lf 68723570860061)) (node (lf 131407277777095) (lf 101164465455116) (lf 131407277777095) (lf 131407277777095)) (lf 3490125)) (node (node (lf 15503581351) (lf 927853685101920302) (lf 15503581351) (lf 15503581351)) (node (lf 127008023044291) (lf 1117019166055792742) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194661) (lf 7010438369321756573716) (lf 7584194661) (lf 7584194661)) (lf 102263641554972))) (node (node (node (lf 10403029131) (lf 1135019265209892940) (lf 10403029131) (lf 10403029131)) (node (lf 62125695688721) (lf 8855473082258443518004) (lf 62125695688721) (lf 62125695688721)) (node (lf 132506252353743) (lf 1022425977399590938) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852564533) (lf 118757591285786) (lf 7852564533) (lf 7852564533))) (node (node (lf 46732801187861) (lf 1135033558995271782) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577454231) (lf 117661435068492) (lf 16577454231) (lf 16577454231)) (node (lf 1126020867820175514) (lf 1022431477910601798) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3178773) (lf 14765490236) (lf 3178773) (lf 3178773))) (node (node (lf 270363) (lf 131948912214044) (lf 270363) (lf 270363)) (node (lf 12819325103) (lf 126458467762260) (lf 12819325103) (lf 12819325103)) (node (lf 66528037642341) (lf 7674512145478718750734) (lf 66528037642341) (lf 66528037642341)) (lf 3457381)) (node (node (lf 15637749927) (lf 117659421802542) (lf 15637749927) (lf 15637749927)) (node (lf 7047094345) (lf 9298194966416557129828) (lf 7047094345) (lf 7047094345)) (node (lf 1957999) (lf 7010501419716539875348) (lf 1957999) (lf 1957999)) (lf 136348368306204))))))
set_option maxRecDepth 524288 in
private def p28603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12f435e40138bca19ec7e1401180b2019c008806900260194823504b8cee17943675049853a085c12250478d3a0c9c158837d204a0c1c3c681e10b1e182c31786c10ada1304277847f07c5411675f8e13058a3ba2821c16518dd4106306847f08d53ce61088f388e57182401d854d04220a9c19d87450e921e6c3a6872b0f923f04476858f204240ec0e5827b04ad40fe6fd8d5902ca398281ec60d08fe18d281dc58f2073182c3185037825a07dc7c64fed8d9e3e4e7c98fec9aa7352c6a981651cb5352e0af816b1a9540d6153873f86761b5636a873e9f873f0c36750338f923f02818c293070240be19383a0a05b00d401c828b0426091280ec68720393cce286829d007200d41228217001e00340aa88db11923ccc44c502b8b9e18d280ec03700720aa480e502983ca330280cc05720320262813c60d08fe18ba812c32706fa0c12811c4790c5d4086305856ea03f1a6c27086b8a007183c14986309fff0c9c34e86ba8a9b14bc34285990a991436286803500723ffc2eb90030c5a09123bfc79b0efd400e2e59002a03b0c9c172501b8c0e1562377c7a10dde015a7fac4751fea015a286c5cb0a1a400e14e86349ff70ba41844f5f8efa1ea43da425f84be078239cd0050e721af2384c7ab0e11331627580768e730514801450d9ffe3fec28686570c9e1ce435e862d0b463d7c66b86610cae175c2e58047008a01240258c3d198a09cc267825110351dbe3b787018f5a1c02286c491091a143280cc6f70dd9405e38d81a48a1b1b1c286501582623e3239cc6b70b461ce480a90108e731b1c28684790e71405602480470cae198c18447398d8e2d3a396c7390e59404e1f3846ca02313ac807c49100ed403602380490619402e33f879f8f521e7c32547718f421dc237ec7ab0df9402619386bca00f3fcc3a246f78f5a1bda802c1472007037403b5001808e01241844fff8c9e195c19386ba9ffb0a743184ffb8cae172c32785a10c5e3fe620886b891c3037c03b450d8a1a347a46fc8df11c201da378c0570de21dca7facff50ddd3fde3b88ff58f421d8a7f8c29f00ed1c8e3d087229fd3035403b415b829201da0acc15b003a0562151c2a3054201da7f0c28b0c1e09d27efc4a107620f8a4e2c30d060a03c409d811e8f171e2c7ca8a408f171e2c2fd8a888f7b1d343a4478b8b8e16fc7ef87b70f5e1e6c3df878b0f7a3fd45348ff10c8a1a5c7f08a811fd20dcc1bb89c503be0a241384ff18be22a1430185f714f614ac2e385bf0dca0dcc1bb89c505123fc41384ff594d212845304ff38f361e2a7f8c1cb03be3ecc5404fef87c215b27f6c7bd0e7e3fae372864506753fa62e285c30a0605347ef8fe7867a3f967a987ae9fc7187c13d82709fc30d7c49b4fdf8bba1b3433b85f714f53f767d785da9fb7034c0584fd9843a3eb27ebc5ed0db93f5620d84489fa7103c03b4fd18de2015a7e7c71b0e731e8439c473d8eea1cf27dcc5670b551e3e30786348b7b1e3c2de47b18be210947e342b98d9219a415b82b91f72140a373c6e70f613f3610e85da9f973edc2ed4fc980de01cc0d54f3787c2169a278c6c91e6d13b6276807309e113462f48fc48997134432d84ca9f8f18342ed4423884e108c0144fc58d9a3f0e7ce8fc18d2e181c372455d8a5a15727dfc5310c220f8434f85749f7b19e452b478d8a6214d40f046e98dd21e342de4fbb811a05447dcc42900513d1636482b11e893ede210841d00513ed601281569f6715e42ad4fb18f121f0a7d7c5330a6a00a27d6c37d06a71b241a9475d8f361d727d5c50b0bf21b7a7cac37d1f293ea630f8fa78f621ecc3ca4fa59e5a1e4a7d1c6030dc93e5615886c9042e3e527d0ce9d1c2e05ac6b24f9f8e6e0c627cecf930f791e263d487889f370dbc7b14f99853a090a7cbc5e10d993e561b2834e9f271efc3d74f918f361caa7c7c0e902193e3618b80570e761bc63c886f09f170ad433580f5060d098e024856104c60782174c03903f206bc0e442df85be19541744f89894213f27c3c0ef01da19aa7c2c2ab069d3e0e351811e9f030aa41834f7f806e1a1c08845a78d42169a7bec65d0cd213227bdc037028201da7bcc5310ad2176a754c04b075e106c1f14ea78092084c10a81e09d4307ec0fc82429d3f3a7c1f883ef1d413a7e75383f71d3d3a8e7bc8ea907de3a8a7bcc3f507f63a7a7bbc41b0bb5042607581089eeb07cc1894f7381d605040844f71842617f420f85da9edf012c20480769edb3acc30d8eac9ed7028c2fe82429ed30d140aa4721871a0e5c76c40038f5a1c82000c009000600047b3c05707a21bac3a9c7ab0ea53d9624280768dab1ba43d786d49ec71b142f986890db93d8619a8f5f866e01da7aec41300ed3d6e074810e9e831b1c7a04f5980d613ba7abc61508d93d5625086c71e66140c21483e49ea71efc39f449985660c8c0e983048927124c03784989e573cac2814f518d92085c1a9c36506a53d3e2fd836f048d3d36297854c9e971a8c3354f49865e0b8a7a3c2b10cd53d161be834e9e871b1c2508f41884a13ea79fc6c71e653cf636482b1069d3cee3e087418f661d0279cc2a706753cde158821d069d3cd620785ac9e67109425085029e6319bc2f486ce9e5f0ea4201868507913cb63df87bc9e57129c25480288b4f14c430981df0ae916962d280750b4d) (ReplayFast.packedGroup 6 0x19dc36650e7810e02da872c2171f09438e264851708c541ae20f906a82eb10bc3dc871502e943861f08462a1bf1844329864d07c215b435884c89f0b0d8c7c243ad875a0f12855c37f215543763a68762a1b703fc0b950d98aee435e26a86a8a1ab3e7436750d381fe0d8425c86cf0ed61ee2868c35d1fcf3f9c36750cf829e1b5284cc50b2131433620a856ca19715d42b681ff0b5d432627485950d71431e0bc8e4ca18b01cc2508f3f07aa137c26484cb218703c47c150c186c21b3a85fc679210942f62f986890db51e8e3ab87a2a1770c3c17050b9810a02ba85bc6e70f4942d62508502a167082c2d450b18ce215ec35550af8e5e1bca856c141021942ae10e834ea153021405b50a79d663abc3538e9885071bcc3978282a14b15ec7b5c5e71ed5428e0e382e0a14307dc0f4879ca13f1a1c171509d822a1c24375509b8d3601c427386c120221af284cc5f90db5425e0428fdaa12b021405850938b8a1b6a848c0f102a9423e1b78faaa11b11dc20d8462a1170a441468076a1130a9c1a150878a7612cc3b58780a10b17a436646d584221b52841c3671ec54206212850709f51b561af86d4a0ff3f9419f507d81aa02d283dc5f90db941d606f81aaa0e70f3c2ac506b8a0a13ea82dc1f31f19412634186baa08f08242d4503585360a5c03b50258de61cbc142501b894213ea80cc20920231a142d44f6b877614ea7b4c211068511962e684649eab0ea41f34f2b808641d26a5c02d2031271602290728f7f14bc82d46c3802a1b0a3d9c2b520691eb624790108f5740344e247a98d8e3caa3d3c0351ed51e860258f548f3b14b483540598cb601623cdc16d1a951e66296901a8f2317c482347858be2412212fc04904bd1df61589024822300d4088477b80fe3da229dc52b0a75040601781008ab314b42ac41bb806206ea1dfc033077d0ef601983bc812b00b404a4097805a025a04cc02d0131045601f8114820b00bc08240a5807a02920e7c041039d074602081d0839b01040e64107805e041a0dec0310379040e017810287a7010c1e943d180860f422adc52d0ab51dde3d9877a8c971efc32547578f7e1e12392c7910e491bee3c886fa8ea31e843a8470d8f421c32381c7a10e051d363d087568e6b1d3439a47178e9a1c5a3b5c7770ed51d7e3bb875e8e2b1ddc38a45bd8f3616f23bac79b0f311da63d487a68e671ea439947678f521da23adc7a90ef91d2e3a587668e9f1d2c3ad472f8eea1cba394c7750e511c9e3d6874e8deb1eac393464b8f3a192a02bc6f500ad1bce37980568ddb1bb402b46eb8dd6015a7d9c6010a5a3eca29ec52b0a7914fe295853e88ab012c22a5065808a419282cc5f120b1415629990549fb701147ed50218a624082828c47920a13cce2f78f328a1b1b142864fdf80963f7a7f0c2131fc13f5e3628fd69f07011c7c1426383f6098a7c7c0371f1d3eae3628faa9f131b1c7c44f858d923e127b9c0371ee5042601b810883c301240f043e780960f9a1f5c04b07d50f9602583e487c7012c1f143e980960fa227fc6c709fd13f636384fc86af1b241ab45038d8e140a27dc6c709f514063638500814700d405141b78a6a06da1d9c5330765043e01b810e821700dc08540b3808a02ca05bc045016d15d629885749eb700dc7ad411f808e047a05ac045016902be02280ae81630114058410d806e043283cc0370221153e297854e8ae714c42b945718a6215c22b7c5310add15b6298856c839300e40e443c780760f1a1e2c03b07890f2e01d83ca879300ec1e443cd80760f321a7c6c9069d0d46364835086ab1b241aa45518a5e15422a9c52f0aa51b8636286e08dbf1b1436f46dd8d8a1b7236dc6c50db541a602290688a9b17ac2a6502d8be240b23c6c0490f193cbe01d8f2ea0eb033483a5077819a3e3283ac3f11fe941ce05780870112176a838cdd702f63a0a772cee51dc21a9c76a506f87ce14cc1d8866aa0db128c2528028a0d7181c2ad506981aa115c832445588aa0ebc1f250678ca2196435c5065811202c2831c21d070609d2830c045009209ca82fc6850b321ae27f7c69b0c1a14c42c78feea0bb012c265505b8a6a174c0e48244a0b30a7c2414ecf9b920944767504f8236413a809c69b099a194c35e46c38042109c80946c18d8219343615057998a14a282ac407081a0eca662c4e9198935360af816b1a99414e09e813b0d794146306841b08d1413e27384caa06b403401180f103c20c32194c69d0b460ca435d4e5f9cbe38fc0c68db4a067005400b81569e67183423c86348907183424186348e931d243a6903280273cb43bc4011a05a407479980110076153482680131012211441a85e50cee2086108872b86ee40d2009cf33209a1cac008803b0a9a2084411885f06ee004a410c0350072019c827829d048a1a74193903b0b9e3a9c1d08635060a195435e851d1041413e1bd85e50cf600d401c8609053a09141078fed053a40ec33d8011209d1cae799904d0e55413e7e28860a09b00d401c8359208f0a7412550358c123fb27e1c12d1f191cae1b98011007615343958809108a20d42f2867704221f4c0a786d58daa0cfa395c373002719ec008803b0a9a00d401c829d048a40ec10785cf0ba618d400988231016179481a40138d3a00ec2a680130e56217a009c01311c611fc44740598ca6)) (q (ReplayFast.packedGroup 6 0x149c0d381a90f9e168448dc639072e1b023e7cf6100ee168c360445589c21a6c3e78491091e3d8435e86c10ca6163c22a84c88f9f17342e285270c6a18bc0d392308c6f245c48c891b123e244423f860d1e7e10940a990e108d2431405780d300da034481e86370f9e149c2f586b10b5548ce305858f0c5d44de31c81b9226d48c62d082a2a45f0a8c31cc6390b7e18da916c5ef091218ba915c139023d48a63669227a16e1aa22acc5590d520f3c26a84c8a4271d5c3d750df8f6e1dd430e42b98a0610ac15c491b9236244486f8916a40b128426450df884a437c28181530f9e245286fc4a112291f3e3e687cf09423cfc0a88faf22c9405e1f0869f0991248637790169237246c34b8693123a248448a90df1221246e48b8919240a248c30192010bc2194c36687af1e5a1b941b987b50ed21edc3ba8ff30caa193448a8911084a246c30e921308de2484870877d123a072c3ce491b8aee44fc48e857d0af22484342891aa427480435486ab09aa0c3c48a891109920c140e59212a44b15fc3544f4586ce3d12911c1dd005148862c78ffe9e8f1b247a3521f8f861da4354521d8d1a071c90dc36b05c148660f08304a42f109423147a58f4a14f290ad2051245484e1e783e10aba2472908c7a50d514816902920f86de17ec36f520d8dca16e419d520b8d561da43cb520989c6149a903d1690dc948162838916a4070eb41e283a909911d7e1cb86bc8c9714ec218875f0f010afe15f864aa403480448d867d1225480690192011215480e90189230be6480c8988922a40719e448952018d02244a8ffc57704f6187a8fec6a10cd547ae30186930afe47ac37251fb8486092414d80a29fab11dc7ea50bb8f8a1f0c3bf87690a7a1aac0dc90baa147428c3e251f9838e17dc12151f78eee1e528bdd17b0f8547ce2bf853d0f4a1aaa8f4c57f0a751e963bb87a4a2831dfc8a042ab855617848f48a090cde1b32155c2ab0bc247a44e691f3122547d61258247037e086401451f386be1b4a851c7750c3d0aae2f091e90da61b3433686770cf628144df82ab06b20cbc85151f18d3a0c847c051ef8cf60d7436751ed8aae3ca2885c5f7221547ae7d2861ca3d319e436651e7a3c204f408f84bd05f2477a8f2c5a3002201da8f1c493093a035423651e181e603d48efc6b10d5e19aa08cc023003a04648b651dd9f0e3dda8edc3e707c63aa48ad51d981ea03cc33551d780fa033c051918d015e46de20d8615236d47563098270a3a7007c06881d9015d47460aa8f85015d04160728104a39f16fc2e6844ca22b16a488a85ae88a7114c2e2844aa39b111c21d85daa3970adc11083548e0f0404189873d0e0d3dde09f810a839f155c0e746f587920f142fa8f76839b1bd40e6824d015d47262e385d9089d471e011801f02a94716209849d0c5218942ed51c38d6e46d48e0c5eb0b551c4628b863488d71d3c388446588ca11aa8dfc0e1093946f6221849ca377036c24d51b98b7e173422751b78bfa44921dfc579077d46d635b85ac9f5317847d451b387ea1bba8d8c6a10c26077c2b746e18b8a1764121430b8bf61a2c37043038616197418151af825e46b60728114a3571d8c8d4c70d022938de0cd8e36a34f03dc33551a581ca040a8d1c2a90cd546860d981c8a33f145c277519d8a8a07228cdc5470b5d001e080800701294666075810a85ef0bdc176866aa32f0bec33551958a8e0f228c9c6a30999464603f80a2a31f0ad401440a580f202928c6c07d019e02c27f5cf2d1ea63faa323c6670cb20c22320c6410b7a1d143e28fea8c831904323918b8dca462679d833aa30f02048c2c0db0145460e10081c89f533ea436651818846456a8bfc69d06093f4e01d8fd2a2fb1284266517b8ed21aaa52bc67d0cfe19c452b51798b621b928bbc0bf017a3a428bac0cb0182369a8b9c6a10ae945c630482111fd945be1fe8d0ea2db41b426650d38cf6434a7d8c6971f823ec43cc516b8cd213327aac4031ea945a63b487c2a2cf06b40dd51658d920ac47a55163828641e28b0c14709de01bc0d5515f81a202d28aec61103ba15d28adc6110bb545660428156a2af1a840ef87aaa2ab0d9c1a8c2b106fa0d428a9c5e70a7d454637d8704a29f1a74886514d83be0c328a5c5e90da54526078811ea13f0c8484f51478bf61b728a2c5fb22870dbc36e5141837214f289fc6110d3e0f842b6513d86ba3ce284fc2a9213d44ee1be831b06c60e7289cc6790da144de2bb853ca26b1a543cf513381ba06aa898c68b06da1b72897c2b303c10d062da8340a25b16d4367512b8426091a894c21304e9449e346866aa24b084c2ed453f877614fa891c3470cd5448621185daa23f1a34851511d89c2443a88dc69f0cd5446623b841b21c31844870511780fa00a288ac6990ae9444e3048a30a2231a648864f8586fe3e12887c69b2219430633d90c0a21b1a1c19786bca217071c2a751098aee15ba7c2c21d1f09441e1b0867b0da144163378679173d3d263438f48a2071764123510181ae113287fd0ff150e0d6c57850ff86c20d7c51f4fdd80da01c40d5434d82a605441a68fdc8e5b1cb414250fd829e0cf287dc2ab05c543e61a28158847708ec2ed50db86c2436a87bc7010dd943d60e390f38bee154a878c5f5079143be30a85daa1db085c1a750eb8f821b9c36650e98bca) (ReplayFast.packedGroup 6 0x4c4628c930f828e13d2125c4152615090612085c7049511ae08a846b07a54c360129194a617051c22b51fd8046078415a91fca613151c2d55307881e0f22982c40907cd4c0e06b844501454c060a486b7082a13ca97fc0d70145449e1549126a5fb0ea420183c4a5f7031c21780968ec301ec04b40098ec61d843a686f700124be61f883d0a5ef082c03b52f5a3b2047a979c2f905fe19aa978c40707c51c6638c81a4a5df01f406780a285e703a408f42eb85e60bac33552ed840a3dba2b8cbc3169218442b840098012025a975c07f0f4d4b2607592c8a367010c8d952e9801e005c03b52dd801a005403b4f87a5ba042a16ccf8702150b3e16c82cf0cd54b9e1f88472800f1bdc00352e580d601bc27a52e38822037c24a52e187560f1a96fc10d25bb3dfc7c352db859e072296cc20b0b554b5e2408cc48103020404185daa35303948d452d58a8e0f1a8cac40f2329499e1d2855707a51d562f8926688c304f48a44457806a035c03b43bd88ae11742ed437187de0e941e883bd0e4e1d52185c3710615117e2f5902684cf117c23085da84bb097413385daa5a7039c1628100a5a301c403985670b59466e207919aa59f151417446f38de61cf418941d18e5207423b7c06f00da0f2401381c88207040c3b784daa59b07bc18952cb804202ca964c14302153d660378f589ebb03847ae4d3180660fe47e8479b8f3634c40b18d34a58f1a2c34481c8983b30740b7816318254b163bb8786a5873a8412f8306a58302147d752bd8ba64af2625cc4b195233641638c48a57f02f461a51438bf619448a152bd8492460c12352bb864249ea95ccc41025e326a95bc57d172149fe161812d020133ee2988cfb24fe0eec597929d8af22caa67dc57f0af62ca41dd8b9894f314bc2988a7794ee29ec2be8a7899f333e467d83f71a1d40a694e902919654ad61639166a56704cc0958c50a563033c63cc07d015d307663c816118394abe66c816f18354ab601c803504914a8e2e986670a5e14d432882470486465c95152a19fa21a9c95052ab80f602528c1c52f0a6a460a954c14309e94a9e06680bf18694a9620683c8995732ac17152a385c60722655c307150b04dc074810a95032a145404c4b9956312c1608c4299570b0c1628caaa5431cec18a482f874a20ba94fc44301454a760f881eb194933e61ff83fb19f14a6e94d816d02c630fa94dcc4b02be31e294cc0c30196308294bc6ef0dda1be4003c701000d4a5622283caa5272dc45bb4cc1998230740b58c4a998305b4660529184860b5e16b927aa51f090c18d927aa51b010401e8c2ea51701f40594cc182de303a65bccb719a6079c6604cb783ea07ac65b52899932057c6405287a4ba34828f5c5df23d54976297853124b94a1628d86daa50704fc83c5281867a05cc38a8746a4ff14bc2988b9f17372e542bc8b9aa4e703ac087525da4ba49cc93ec57d0afe26a2542c57915093e3e29a82e9039201c47c78646a4f714bc29a9246a4f349e45f4857f17e149e62bd857d17d5318e064902496e7010c01f8c6296e314bc2988b730af62dc293bc6590cca133268bcd211a2e1a9c6715275882a16aa939c52f0a6249c64d8857b1355492e32c8667249549be297853524db08140e4526b840a0912843c5e70776421a934ccfd0962345a933c29f0c694996297853307910a0e1288282a4c71f4c3eb8076a4c310f420583c6a4bf0a641058630a00319643339000a32f00dc8cb525d8a5e14c492dc9ad136e15e44d95259828241e292bc1d5041949563e087410679494e297853100c2017c2d4525186ee1d2479c524f984a05ac62951bd81b646f2857d0af050149361748270a4970474184524981b612527fcc6590ca2104c7fc5247840607228cbc0eb00fe3eba885c52f0a623ee603980710b5123c6070849a9163180c34986e4909b1a3488548478812211a16ec03f05ba3652378c6f109b520be1fe83d10763437423942fb8de61cf47ba42dd808236f40218dcf05f60bd46e183b10d0e1a3441e8dd3105e10242018dd705ba3732417c68d0d0e01046de80431b9e15ac6e688471bae0b76353882f116236e425882dd1b0520f609e84c10a97101c27943b1808236f417a8dc305f6010c6e78f5b1b06152c6e9813d0982101c2798f2f0d0a1ac46e682e90762375a2a5cf5b1b0601046de82f51b860bec0218dcf107a12c46e684030a9520f60208dbd107a0b146dc82e90a8a1a146eb86a71161152e7ad8d8305f6010c6e78f2f075215ac2a1854b1bad211e0ff8fb8905f1a9c29c88f08ad70ea41e4454b85f601046de82f51b861a9c458884d09620b146e68db90a960f221d8cdb9058a14e442342fb808236f40218dcf187a0ec409e84c1080e13cc023830105f60bd435d856720dd131e2128468876301046de80431b9e30f461d83b1098a131c8cb43b19ba601046de80431b9e0ec42b3856b1bae0bf417a81df1b92370c353837b105d0ec60208dbd0086373c61e8c3b07620bf418082f51f16047a1d8c07307ce0ec418091968ad7159c2b586b89f073e0c8cb524585621a841835243856e08841a752418aa608147a6523f8bfa09228f4c67123d148f606c80e10899440606f9100a477035c227523981a242e231bc637122948de20f850509fd0ae633482b8a46b176411082230f5148c61be83a0923f))) (q (q (ReplayFast.packedGroup 6 0x7647dd5417835e0912a0ac11d094a03ea89ac589236114b62969134a8271cd43dd5411883618342f7846320a215ac226809f014202baa07c5d10cd547fe2008772a2fb138434d917c83b7076c8ff540d823e0c1aa05c61508d150261fc877289571aa425591e8a80f053c73a54058092012c2ba54038bb209129e7c601279d500641e8462a7ff25749c3898ca7fb06bc0f053fb8c0215f434a855a8203039c08053f98afa1a5435553f79396273c89f89d6a7330acc9cc53f5884a13fa9f9c21f043600a29f8d1a702a947de33e85e323ee3daa9f7c4a10cd54fb630a84250bb54fae1dd91e882bb01fc0ae53e983be0c129d1d1b12746169a9f3c61508c54f96039910980e216ba839cff320e5095e7c8877504ae187c0e59108a7c7072c1878304a7c315f45ff53df881a0f129eec5c50bb209229edc039006a09029ecc14f13394f5e010802502a938fe87a884d1c7b103c1e24b278bc6177c5934e398836113a6d7cdaf033638e26d9ce3d033636ca6dacdb5033638fa6c5c1850312362a9ead3d51c66066c6d453d5830a06246c453d39bb6066c6ba53d1828246629e7c57d0c3d4f3660593cb980215ec60353c98afe30228f9c5df23e54f1e04080a2a78b4e1c0ab51fba3f601fc12451f7a3ee187a9e1c5bf0b9a11229e0c3831fc50eae1d583ca89e30e0c2784fb580423ed29dfc025021d4ef602b874b08e54eee02583df005107f60fe81e0a19b13cc2a590cca77309c4137861521294ede09e811ea3ab077c8ea514d8d4245329dac24725de09ba9d9c24725de44a29d8d2fd1e9a10249d553af84e23f6c13c5385856e4e141ab53ad83b209ba9d5d2410b5a3d329d4c4f3027a052418153a783c20c0a3d1c6950c0215f42ad87a30d55153e2a78f350aa50ae691a82b906ad1eae1588fd90942054c25387ab03b200a29d2c68b228945062bf86710bbe428c458827b0f8a450412153a3841610242d753a1853a4e7e2f88634a73b077c35091b1060a15dc18786aaa3ff184c13891ff0add0d560438354a737183c14585f10c62090c2bb81b9271d4e6610d81d9036d4e5e19f86450b721b929c7c5e50cee14f27bac42b00513d96253842909f534c62458f6484b7428c458827d04fe1f146988f91008200f412d4d3191621f143bf91e90f861da4851857f0d264e3c35481351a621cec7ba53958c1a11a29c9c5f12723085c12151cba70a472a9c7c57f22f745ec45850a38c06177c458857f21453f8e30991b103be15dc7f1538da1aa4dbe3d785b926dd4e2e10b8f3ca713084c2f885daa70f12848355385803e008c0ab53838bce177c583520ba416187a9c0c01f042a47ea9bfd1691161435686a86e4a01f123c8074fe5a3de3f9489e50fd854e0d6c87e52b78afe4ada9b4c20926d146a609191a8a3cb16848f251818a6246021a6c6c9069900260638008a54717049514707825a1c1a837c04b20dd4df60359198a3fb1e348fe411980ca046284dc07321351efe2e087be91c3011c470533f86364cfa969c12d25a5499e1fd9266a24f14bc89345018852140295ac1e52569497e2f8925e839f07ac0e751c3882a470a8dac20b2369432634c90c8a1631a54858535d881a13ca984c20526114b8e204935ca33b08148ce52db84064b6a179c13705e5466e102919aa5ab103c96a52bd8a3a4b8a8b3c1e522cd47a62ef91e8a2ef170495e515d8d424572052c0bb014945d60609176a14303348ba490d8d2e42823cec6970f391e6634b879884bf07ec12f477d8d3a1df2088c13f022118de31b890ca6cf033c9b3537b827e466216ec03d05b915ae201856aa517033c9455379881a499287ac68d21e914362e1850c855b0abc1564103825e040a9bbc1cb06094dd6145912aa6e71ef43dd86d0a6df3d4c19d4b87a5fa15b2580cb0126de2e3a580cb011f362e1a580c5df0bce2e2c580829d1e662ce29b8cf9515614dbe2f28b870bc22e2c7ca8ab126d62e34349921d14a20a9c1ae837926db16c42da918aa43b0aa418d921ca6d716643428ffea643105427a415b840e056a1e4c3c526420f229b4c2a30b594c262079308a6cf01f48c693658c2a02ba9b1d09526c3185485c45738d3e15ca9afc6850a9d488e0249222a6bb159c1f2535b8b8a11a29acc4e1099518ce2f88632a6af042c83c81c325d14d5606990b8a6a7007c1318080a6a3173c2ec846ca69f036c2219190a69b16fc2e78242a6971a6c2694f5d84123d729a4c08d0116176a98ac0db26290ab61568028a68f183420d85ef0bb54d163d481510051238609c88e0a68717bc20d90512683097406989c49f4f3e9c310533f8552486a99ec6530cb61af202cc4cb0d360164264533b8a6614c43328659099209de20283e484df09dc2e7826ea6730a241cd53378b1e1b0299ac5fd08914cce6e68d830962374a878d0f1089d112e225844f0bea15aa993c2b106fa4c9a998c5330a5e01cc1e4532f81a24252996c65b060d4cae18d8f808a03008401284a702aa1402994c655060d4c9e1938306a64b17848f7408f8432023a8d2c1232349002600492e68ee73f443b984dc9d5311947aa92fd1d52184423451a781f2469a991c0790176025a990c5f50a9d4c7e11585daa63b0e9497c531b880e01da98cc04312414c5e202845b07c54c5621f80a2a53f036c94f53138c5216ba966c2c52599) (ReplayFast.packedGroup 6 0xdbc56d8fd722f20a7432686530d161424a2e8a9113a614fc30487791e5a1cd61bd86e48dd31a4c47585fb06de1ba44d1873514e203fc1ad82a7176a1a8c36e86550f06462c51147838a6e1a941c0942505120e7c5f885a5250615ec7084735a286513c5da46e991d60dbc8a185fb0a561b14339829d1fae45e4898864d0ca61424a2e89570e6a0d6c52389c10bce14fc30482110ef21ba420c8a490c1a416428185db0c62464410a919d0f211cd633988eb0bf60dbc14e913122f214247eb864d0ca651744ab944501fe1cd457b8b0e8e6b0a9c14e86930ce614fc3c1875b0e6a0b2c187839b06e6483257bc2a7067227945d98f390e862bdc39990591e7e0b348c8947aa88b14ac52389c10bce14fc1bb860904221de47a986e9067e10640a6850292af24bc4ab8919054e14fc1bb82110ef23d4c1a18969029a3cfc4c354279f2a2b2aa08c8eb06de2f44475829d22f2143c7998b4e82ef23ac1b781768f1f0a4c3c7518b86ee1824108918a82ef05dca088f9515ad504647586891fae501e7ca8ada8f3f12848b2417791d619cc3cf940717d6267c7eb868b14da03fc153835b029e0de419e87430e8e1ccc38a82cd02ee06e40488790a80f0ce434988eb0d8a14bc34485f31fae268c90e8a7101fe0d6c1538bb50d46128433582b5021e053c2558de90bfe49569a481548957053c1bc92550dc90af62bf85df0d2619cc3e287c309561dfc3b4853d057a1aaa3cfcbd1179a1a247eb44ab8afe14ac34986730f8a1f0c3bf876909561e7a29fc5e70a7e3dac0dc8577269a18c28bcc5ed0dbd2fd6154831b06092f560e587a296b74f8c9fc48eb96b61a4c5fa8a7511d60dcc1be917915bd2ee6149826e91d750445ad8bf506f20dec56f8a2717aa2ee44758fd902a223a40a98faf0d4a2d7ca039452a8232d6c5fa8a75134e03fc5ea8bb928223cfc5af5411a4e6385a8bcc9a722f23cec87e538d8bee0ba28bcc6e5271a51125facb5b0ce60aec5fa837306fa0e0456f8a270c1208448bc8bd497eb2d6c8728adf06f22d6c8728adf057619cc5ea8bf5144e18241089179a43a2fbc12d8bf916be2ee47a194110a292fd65ad8bd506360aa43498673271a1f143e18ff30ed24e745fa8bb90d8e0aa425086a3224e0c148bc8beea71b3f045af8bf51e6e2ee25adcb5b06fa2d6c33994270d260dcc1c094730f5e4e344a2910714794e369c69469125d50ee2e78246a84f2d6c3498373070251cc3d794270ce650eaa39cf2d1ea61b942dc8609123251cc4e9547b83721e42a1dd469243a50eaa3cc5f1048951de1b59338a8eb076418254718cd2463c214850297672a441bb89e496b73e545ad86930ce651c45ad8bb306f22afa5d9c2a916b61a4c3398bb30da2509c1af8986a84f4874a134bb38f5e2ecc79686e50c12283a5d9c6930f6a1ebc3b48f2d273a3f045d95471957e4e3452e546b87820ecaa1fc28904893dd67b28f7509f5501e10e86a309421b1c7a393ed0bea1a3a5adcf9516b545e60e5879c96b7501c25086930d8e19cc5ad8945287e28f41b0910701fe1ebc3dc8f2d0e2a2a8479f814d02e6062c8bc9470a87f1a8c34982a90636449c1828ad7284e072c2f287b70f6a1ebc7f987691e5a1e74a388ad906f64e744e94b5b8d2619cc1bc938d16b624bc1af814f0da21ebc7968f530dca16e419f4b5b86f21a8ca0384a10d261b1c339932b224e04745ad8f431e7e14540aa800d010a4144a358dc90f5e06247968e9d0dca3f747e485ff11c2131a5adc3790ce625a45ac835f0bca3f14a1f91d516b551ce1af814f067d51c67e286e515b2182455083e10b4e274a3cec57b0f39436689f90d9202d42d620f90b4a8df17c4123545b853a17c47f0821328b5501e7ca94068abb181c2ae5407a80e0dcc1c0947128de2b2aa03c511159605644c98379280d51c650b86930c121b943e086e721d248745e6546f8ce62994349938d86f20d74153936d271a47baa06c07106465032a36d07f0da12fa62bf8be885f707cc17d546b8d9a51ac2f08adaa8d71b3436885e106be268aa34c35f0da1519e20f901aa8cb09042fb81c8a6e70d749b951d584260a248ea546386ea3f92a30c9d304264fb28c7c2b3231d51768a185fb0d8e084c9f6860f051644948308243048e5174174945fa31a09caa2ed1430bf61b1c34481c10cd60ad4a2b539b84264e6aa2dd18d048d516677e8f010d4e3ba2a2bc5d9085210ac9568028a87f1a4ca1f90d4a8ab102c23154538a2a3d0aa27c6c709421a8ca275451807200dc173544f8d16468aa25c60b28955136458801327d5512e2c48b871e993c9e7108f2709623c62a24ce8102be3882a23c6090dc951163048a26a8871f0437254419e5a22c2810c6a1204150fe30489f4a87b180c2f090d4a877269c874899ea8731b1c3078f70a41b1d0c3e1920ca6e74dcc79c54379b8a062474d4fcd8c1e3f32a1acefd1dee12c470953898c1e4e229a1d3431e654fce08d93208947133426586610cca1294251804b27e550ce0788308a8634d249f8542f9d6238840b58d6ca85b37140cd8e48a82311e4a08542b8692176a9f9d3f30bb550a623c841b0899509e56f90e915ad35260b88d48a84b4e8c9f45109a642105488451258bf6450c8925423881a0f32a10c03b0072154aa0fc40f2405507606889c4a83715dc89f5419a75e)) (q (ReplayFast.packedGroup 6 0x26a2412c55d104a2e5c1bc8f85156920962ae868d104a0de47c28aa2904b15745cb81770d1a19b4329864d06f2284421285031f0a2fd499581cb01e22e6c0aa882515c528467c28acc904b02149ca455d8d1a05dc5148a190ca61a345cb8825104619b4326906b13ce17a485f8fc50f6e0dcc7f98c0309aa284426684c9079e15743cc81cb0afa28ac4fb865508fe18342638f3f07b6021407881550052490c11082db036d300e329906b13ce42fc3da87690f6e3fcc33685e91f8a0dcc34986550c9a2f6c3568a2b061e27dc23f84250c1a118c1e793770ab930067b88acc97b71a542f0857d24512e6e2f093fb24261b325ccc1cb0ab92e5e34686870d16300c5cb81770d161a345ed8b9b0ca62e6421285030d1a1a1c5e686550c9a0c6c600847f0c1a4e542319355010a18e40aa884728653006346868b0d0e300c5e68ae706362e6c51786090ca62e6483584250a060de447a88f30caa193c3268c0111622c9c3e28ff322820c240e593fb17fe52d45e0514186d64f5c54280f105be05540df81c30116021403f914123ea16fc234847d11c20e8a8a0c8b10f8a1dd413d82330c3e46048a04b9b8ca62e642128503179a193430a8381265603c40aa808b010a0a2413a4b998d161a345b04aed87020c6ca3b42fb819a0bea575cb93173e15ec5cc4ae9a56e2e6a56cc57d0af2300a567c29d1587166431c4aa5956a2bb456c8ac3154a53045674ab595b2275e5618861a98a21845674863810a4242430cad915862ad485f87b70f5e3cb455290c51e863cfc4eb84a10efe464c21693d7078a109455a886110c603c45428155010a4e5457493330312067ca5d88b103522bac7b086c10aee3dac57081a70b3e4b72a67c463299b101c1f354cb810a0552a37c29d28dd4bde20992f6a9930c9c34e86bca98f0dbc7eb409d813a038aa62d4c51529275e2708aeb156a145c28c84df09c61354a628a9513ae141c56754c5a70e2b3a4ebc6930ce621844318aed217e1ed43d787691e5a1ab4354830f0aee48bc57488b106e60dec1d0908b13ad530e1ea8464a983128484054bf8d6a12f433554bd9dc2381c2588edaa9773a9475784b11bf5523609f8108a1df0874877538fa71e3d7c8744bb38c1e084c1458bb2a8d3183c109828b291a091a5d9cbb304e547a62f794b285330a648f44bb58a5e2ed27e6c6c91f9950a633c94689ee31b1c7b8538584424e129f6c6c727d94e5623f93948233017408c4af786d62bda8eac38123a9454e33e91528abb1a5c2ae52db8bde50a2892c6c522493dae33e8f6a964f178459351b5882a46d2898c5ed226106ce0d992daa17719c485d449588221252a5cc489089e114c8dc841d260e48b22fcc41f0bf2142436d54b3891218d2a10c07329654c562f99420a3f30a741b590f5038e47e49a6879104324c549d054b78b121542a5ac4a1084a3d0c80b851721c152ce0358496a90717c49c48213205a0a2c83086310c6a520c37054b184220ceaa4ac69f292952be1d483c6a95b17c480153e18c0618729e5d06904e945069e5914127c152ae36385310c263dc2890c60d224152a614e94a78be240f2a52c14d2947109428145bd8c1208442de52258ce2489292fc6c524bd470e10591c2a767084c9d954a18ce2179c29e51878be2461aa4fc29d2931461e14e8241269a090c8c393a0a2531854894549d8426183c1458270a9370f3c3cc548b8912522aa4cc5ed2079525e26a9016a92b0f8426950238c1a17bc811509389fa13fc3299092a927109423f8f3f26aa4e52a48ce131bf6058c0b78ded232234eaa47c5c50b9a18c24e3c35b138d52369778272a91717bc3c75489844a08cc2ed548782d23562a42c21327b617c4307878f2006090c8309483840a403aa40c4890c710f062fa8fb700520f04224507f86be51a40a7907ea8ff145427d547da6da4352a3dc55f09a5497e30a9124a23714c488d46dba4be1b6aa39cf9d21d10b2e07f835b059551863069342a8bb17c43184a6d8ce60eec53653bba77615d2a25c2071ef550960a281aa95ef0a2457b511b8942446a92fc65309f548462378436a3d3080c9a6925ea14b17b4344944a976312842818bb11f11076e10d81da97674bbc1224bb1883e145257bc21323f129b62bf921123d123ae33990a48f070a74799425b827e06aa0bbc25b02ee3e5455f417795ee05dc12d8a6d14ba1e0c15e837311611e0e53681770afe096c57b89870d2614dc30c88eb0d4a297415380ff06b6462c50785fb06de2eca12dc17714da1e0c475825b17620af445886c506f617ec8a18f9528492ec6475878304b62ec47ca8a3ca88b0dec31b425b91d61e0c53681770ce6511430186930dd22ec41b785fb06f2180c8a0820f0426096c4e0544591d61e0c5368bb102ee24bc15e942786f222c25dac5310b4a34825d8d143289d29b6a138bb11f2a509c56b899f11d6450c3c18177289e29b41ad82a71769509e7cd88eaa84b5184550541180fe4bfa5e6c37d21c92ed634986030955285e1b68f628f07509c0bb8783179a15fc4c9861911d61a942fd836f15ee299407f835b054e1a4c15e918b1162285c1b98bb3a3aa0a2410985a50486384417492591eb60c0a57bd3a511d5255e1bb88b08f07509c0bb86030d26264c90e8a650dd30d6c15384aa82ef23ac33981770d26504437485fb1f2a) (ReplayFast.packedGroup 6 0xdcc3c44a099f623f044fdc3cf0f8613243b490d693d718342314013802623aa4d6c3db08c51e763e187898ed21e24115855d0caa19343ce93e321611cae09881a51f9e0c4a392c425272914fe18d83a285f7135c26c82fa8973072c0ef879d173908ae29f822b09721224343829d06d64e8431c8783112217343059309266a14145aa422b8e4a1a1c4d6822a8c670d7c4d2422b8d0e12e4392855d0bca14fc1b5829d0bde19b41158247041e085c1098add0e562892115c68709721c9429f8b8d06d618cc328864f04564d1c5ae4633853a17bc121939304262b744d28a11144914fe2ae87250bca12e4343866d0a7e2e3458e83bb06d60a744f589e70d9e15dc3db877f0eba454c0dc8791269a0244908863293d71a1c29f8725135b26941af8bcd15b914fe29f84b90d0e17c414e903d167914fe2ae87250a7e26b2196c1592322085c12342cf8d1a1a1c32986510c9e19342f8829d27b60e8c167832b065a22449a6900f091e18c4a0285aa91f7144c28f453f91f619b42ae84b90efe17c414e836b0a7d257e06c919091f71dfc2ae872509721a1c336895f1f2a2a642f28379219e0dac9cd89ea91ef0dac14e91371121231e1f0949521c2457408e84228e4b1a2c3438bcb0d161a1c3928be7270e2fea392c6870d161c9425c868d17ce2dac2128bcb1e863cfc28a847f272a4314a5a88c5a92642e403688958b5618e2448c5f1269a18d2392c6870d1612e4328864f16d62f9c21293888b031c9439d44b98d0e12e42c08f95157116062c0868709722e7c301855d0d162e8c2f2866d1302160e1af814f21aa19147f345818d0e12e41bc837b1636282225cc687097216041bc8f9515a5160634384b917a62eb45aa855d146a17943368fc517222f7a25cc6870ca612e48358b5d0b02180c2ae8a350ca612e487487b70eea3fcc3bf906b085a1794343866d176e2e5c5f985791f5214ec30e8799019a4c7486e92e68b03194c25c906b0d0e2fda25cc6870d16194c25c8a2d16b912e62ae8a350bca1a1c33688c5118e23dc5ec8afb0f6e1ed43d783bb0efe1dd43b38f2d0a7615dc2c185790b022d8c25c837906f62aa47c289fa8973225444886030dca190c25984b9236204bc4fd877304fe11c431048f7918a231c301855d146a1794343866d296a43a43db87b50f5e1dfc3ae87671e5a28543728fc50c862cac47d88f713660eec7b584b30972160c2c0812f0ee611c40498436942b157451a90e90f6e1dfc46294b5118e1a1c1b990e5142a15e47b5837917f928561bc8aa4918f157451a85e50d0e19b45b394b5180a3f141bc8f9515dd23163438bc7146a157434386530c9a2ccc85f87b70efe3dac2bb857916962f1421286110ade15b428183dd131e23148d88a14918b23144638a1114562b1a599c687162d28d6343868b18162f9c5fd8b6b0d0e1a2c329906b1666157451a87c50efe3dac5c98bca946b41ac5998bcb084a180c2ef8b93296a3dac8fb8c090ef21d6c34b8fc10eae1e5c7d987990c3a093c1e7846f27ce28d25fecac7270e2a625ecc55d0d0e1a2c8748b6a972f1844212868d0d0e194c32683e121c2405c20890ca972715dc2bc913f18112e46308868d0d0e194c326901707c2137c8654b1b9f0a2ae2572c0e1092d28b628a8f409457054c0ee934493cf3dac7af86ce935b1edc87445b18e821b9c896833e8abb1a1c2ae868d135a1ebc7968f9515ca0de47e08bfd180216c451649ad8d0e15743468f9515ca2e545cb9429135916c6343855d0d1a3e545728b95172e28444d6455d8aba1a342d88f95156516c62d8855d0d1a279a2d8c55d0d1a28ac50282110b622e5c336897b06be1b3c3d78f5313ef0dd419f45b18aba1a345158a05172e16c47ca8ab30d260ddc37287c10dce27dc5cb866d0da12a8e85b939c95271ed43b487b71fe61a5433686550c9a156c9f186aa94571a345cb855d0cda19443278c0107022e4451585e10bd22e4c58191b706d6516a515cf8515661a4c1bc86071f0a2acc86a89f786be25ea4f3c14f12f515762ae817693ab19b432990d88abb1a34601855d0f5e3cb4349873513ce0dcc1bc90e513a9279e34986e5116217fc51593a108fe27da39ac6090e6915765cb855d0d1a279c5498b970d1a19b42fe86cd0bc22a8c5ec4a93a17e2c6a4f3cbcd0d1a2e5c60190bf13ce194c83549e79526256450889e694530e0c27882d51451300e2ae8c0186360e045144bd7881208142d74ae1883e140a566c44d0a292a8e305829d296528a632a864d27d128668a6883d0b4d2846304821106ee0d7c7c994288abb3e542ae8b970d1a284457086930c120ddc37287c10dce50a44d44a1182ee28a450c8a110aba2e5c346866d06f63c2c7e285050bd22a4a514c55d14322e5c346865306ee3f043e086e7217e50a45148176943315745cb868d17ae2b341bb8fc10f8226543739428942305dc1b98b970d1a194c50c8a11154a3f043e086e7217e41ac5494a1186e615745cb868d0cda08445088a1906e62e5c34686531f821f0437390bf285228a6835895894330dcc2ae8b970d1a19b4566821120fe2652412d0730f6d15762ae83810aba2e5c0bb868d104a28647c2866d0ca22b847e285e10bd22b8c549860f180128665cb868d14321f043739429217e25644ca938713112866349866d1f821b942dc8a11a0fe)))) (q (q (q (ReplayFast.packedGroup 6 0x3da40a68bb71e7e2d723bbc7150f711d5e34080ff05991c8e3488697214a2fca371c5e921811a367968fa28d1701fc01446878d8e4fba324d36d28fa4dbc36745b7800a00e401b82e48aeb15d45eb856e8b0f15ec16a458586be25da2aec30f2161156626a851e89b317c49ba44b98b7e118a21ac6950ab110c67ca8158867f17bc24482db883e141422442d58eee3daa167c375219d08ae2f88ffc801f3b6c29c8eb6800b08ac2ae866d0caa1a4c00782cf000a0dcc8748aa3059e003c2ae90e90f6a3e14002837906e61e245524005800a0b3c115800f0aba17943718653097205dc83586930cda0b5419f8425294618548748fc50f5e21e4589887b12b63cb445886e5165216e49ca847f20fe02142318a9507b64d149cc82db09e10cfe16a800504561b8c32984b902ee41ac57a879d15f10b56002822b0dc6194c25c817720d60b544a782d5000a0b3c115800f0dc6194c25c817720d61a4c2ae866d21d21ebc79686e50b7241fc5148a8a85ab0014167822b001e1b8c32984b902ee41ac349855d0d0e19b440f895321d21ebc79686e50b7241fc5148a8e800b08ac007855d0bca12e434982bb0cda0eec85f89ef0f6e1ed43d7877f0eba1d9c3b48f2d1ed6454c2c2858700620b5419f86e50b6e001219fc22b0972157400790bf0f6e1dfc7b5857711d60b3c1bc8f8523622a92002c4350862031c23a87630e463fd400281ba85ab1364356812d09750b3e115800f0aba179425c86e30d260b3c2e284190b9a109416a83bb217e27bc3db87af0efe1d747968f6b08621cd42bb846f0c5e27e216ac6e3059e1094115800f0aba194c25c817720d61a4c3c389de859f08ac007855d0bca1b8c32984b902ee41ac34986870cda43a43da87af1e5a1cd416789e313be207c4f48a151f890b3e1158693001e157432986e321d21ebc79687350f6a1d9c3db875d0efe12e40bb85030bca41ac343866d077627bc7b5915311d615dc2c2858700620b3c16a833f0c9210c42db86e506e60de487293f68c933fd405c80930182464485c8d2e867f2064408881f10510b5626c80fd09750b3e4888915103e2472007c6e3097208ac2ae868b13f62f3416782d5084a003c19f944d0b7b0dec1bc89dc867f1a2c2ae822b097227ec5e682cf05aa1b8c212800f0d0e194c57889f30c9228ca16acaab16d20de4a26400f8ca61b8c27d89ff045612e40bb864d0c2a438c30a86530d0e1b8c4ff881f059e2f344fd84b90456157434583cf0096003c263846f05aa27cc552837923d50b5647592c511f5003e16786e30ca608ac25c81770d1a1a1c4ff881f0b4a43145e685030ca2193c32691d7010a02ac0aa800f01e213342718077050e070c12082d524ad0b3e328864f059e4e2430785c50bb20a4c3c7838127950b3e5e6855d13f6179c11586930a561a2c4628aab13fa0b3c20c85bd0f8a1cd2167c68b118a08ac4fe8693059e1ef43e48734859f1a2c4628bcd155627f43248b650c1608ac25c81770dc6194c27d8503029a08441bc833f06b20b3c28d93a08c93194c3718503029a0de44ff89fb097208ac2ae88eb0eae1de43248f531ed123164ff822b097205dc371868d0d0e194c21294a3103e431423f88c5272927fe5e684b90aba27ec3718653045605dc3458b4d15921094a518379289a2f24306847f272a118c042815501e21a3434386550c9a4cac18d838106124d54423863893f71b8c329822b097205dc83586870d162bf458c881f165a1e741bc8bcd153527ce5e48b69103e301a4eac69313f5004e0098fc091f715ec3cc481fa96a44fca4a93f3202d1e76115855d0af61a4c33686530c9a2822371cbcd0f3a08ac50386e30aba27441c08c01154a15ec3038a2a8f3b08ac25c81770aba281c2f286e30cda0de43ce8381141a207440f89f313fe194c4ea479d86f208ac25c81770dc61954329864d201a1e7447d8a0d103a27cc50d89d593aa2e4247dc3790f3a19349958655201a2fd411584b902ee157450385e50d0e1a2c3368c0103b22d444698ba9023a108c47d8bdd0c06160c4cb48fb8c2a522c23f940111f5281e371868b143e3e141c08c0115aa2f841bc879c93ab11fc46346e38dc608ac349868b140e1cd45d78b570f861da44ea4a07945a08aa371c22b0aba1b8c34987868dc708ac349855d0d1619b4329864d17c20dec39a857b0dc62eba4ffcfc5143527ee9bf92248eaf1574115857b097219b4329864d11d6421c3bc84d50eae526c26449efa7d61dde7af90be897308ac349855d0cda12e43bb85e513f628d45058a0306f227fc4f794b51f8a281a51ac4b9146a3e544e64a3584561ddc516c6930f0e1572505c60928e60ddc37249fb8972280411586930c1227ec3728377179a2aba4fdc77728e615723c3d4730e691dde25c868b171e1a2c5c2868b1416182411586930aba19b4329864d1f2a2aec1bb8b79167e52d45ce857b0dca1b8e4fd8fb0897308ac2ae868b0caa194c32686e3171e0c6c1c08c011f020c145ce84b90af61e1c3bb8b8520d62a1458594a10372275e1b582de8dc71b8c7c2838118022dfc3ce8379155d1b8e371822b0aba1794349866d0ca63e141c08c010f3a2e244eb897d06be412c86a87af0b723d4c59d94a5067d1e763ce8fc08dc73e141bc86e306e608ac2ae8ab1155a2a74a5a8aa50af628ae54990e8942b) (ReplayFast.packedGroup 6 0x15e42bd862f20ce142264fc04701e21a2a631c40b24c930fe06f8c2b828e06aa605c0d7035530262978533260d301e075926500e6042a57dc40715f53016023804b099d300e05682749803011488b4bfd888614525fdc52f0a6249e25fbc01d1eed2f660228bd8904314c4299882097e703440d5468b8a6a14cc01a868a8f1b07ec130878c97db01ec062809497cf04b49664be386d649ba5f0c5e70c952f7e13290b896770c542c081ba954f199c328822f05c6460a54bc5c90ba62a5c5534b2f8b9217045978b3b154e18c259dcb3b0b82400c3c781ff14512cee14986590b92174c33385c10ca20c9c3c78381060e09d41d0905301aa2cec94281aa97bb15ec2bc850897b72f6c0bc817b18552a5632c852f0a62194454a86ba97b7316c0c68c2c97b300dc29a8533010a03ac0144bd782d6305a5e9ccd9192605b4957919718912f1e29785330ca242641e54bb39766325a5e2cbc508020ffc6854bc5a2de34525dbc52f0a6649825d9cc8f0aae327a5d1cba31a412ea665884b118852e8e66185571a0d2e7e169925893cf348467e8539196919f633e89e695732ae46674b97882a2e4259ecb3d172705ac0b08c3e972308243c34b8d8b9217041c8863096ff174c2e08f9896d7174c2e0824896cf17242e0863493cf17944f34b65a4d2315a5b1c2d1048d2d761288c8e96a307fc0f04b3da086310259dd0010cb2199c18383050272172429785c10a6218d4318841301be07fc8f285aa966707bc0f98ca6965f14c429a8b2e94370a4c50d4b2f85420a4c0f04b2b87020a4c1d04b298bca3f9258ec36b07452c6e01c82011fe12bee298853309820f9a57cc2e90609097e32c86670a6214d4183825f0c8d2bc6408851295df0b143834ae3840a247420a911495bb19447ff4ab9988e12c46644ab7996a338c1628c56954f07fc3c64aa38a5e14c4037806d0b512a6630d8cd4952f0bf413a4a958d7a10548234a8b83e641da539c0f1258128d620a85a8945b4b94515c411093528a62098786944b171c2e78630943f104c2934a1b8c1e418a50ac411201e13d2506c4111fd1282e0bb8418941316fc9ad4a079852315c0b58ca093ff463c7a549fd8bd219bc2be90df210927ee2d085a300ed27de3268653118927ce23b846493df19bc5ed49e99ad239f40b28e1c93bf41c475949b7880e104423149a586c2441ca0982cc923b00e497648fb9afa06246fa41c18bee07049c048c5808e012c2694879a0221b022c3cf9515b621e457888c50a0a252454b8ab7158a2a9ca5a8f3f154a05349eb88fb21fe447471f85090b0e2b8a47dcab70cf22a5c2f486cf0f721c5447d8a3f01fe05cc0c58fc491f72a5c2f48ab70cf21b3c3db877f158a447428488eb1c7e2b8a47bc799154923165538f43158921ee2fe8fd490f32b1456d85071e862a9a320c3bb0c8120a635182b30cd5207e05185f101011e06025931a86a7088c1a9476b83e6318a3a3c13b2291142620c850917c51c8e304879c86830d0486045098a12141c6058505165e17a488289b71f2a2bbc1af86cf0f5e3cb47a9835f029e0de49cb833c8c8303fc70c46338f8218fc2d84509978e3d0c5b344b78836502a20ccf9515ba0de45e9863317f610642848780883312dc5398f9515ba0a9c4d2835b08320cec3de87c917a63f045f98bb70942207c5ae44198c662fec7ca8add042228941b7841917ee0a2c307863317f644944d28f9515ba12dc539835b054e17b4a3486e1171a06e4174868101fe1c8c1668733241912de3198bfb083244c45fb4419963a178c301863317f626947ca8add228612dc20c835b14e618cc5fd8bd3289e2eda25bcbd30c662fec2fd91431f2a2b741078211144a4fb45ae4419934a2f4c3198bfb171a1d1c3b58f9515ba3fac320877916ba106492f8a25105229cc153868101fe462c3218697176e12dc5f984a1292d20a65c68005267e48740dc915317d9208620283e690330a9c33d873e90231b1ca0785028f8f07748b945b3842227da21bc2390aa510ce21b85b308651e1e298852f0b551e065ae8f43176d18ce4d286330bd22c742f28bed0a5e1e1c5fb8781144a50e45e947819f2a2b745088b8c8c673e5456e863310221e045ae860717e618245128f37176d1e067ca8add0f3a084451287810f5e3cb47e091d517e51e767f6879d0c7e46223cec6e50c763fb23c3c5e11f2a2b743c38a73264a0d7433d87af10423cb451291d517e60de47e04787a43a17847ca8add17da19dc4d2835f10422bb451247818f0e26923a3cf9515ba1d1c5fd86330e8e2fec3c08bf70f723e5456e904b264a2fb490e8a728e8f3e5456e8379134a1f1c7e08bf3176e14c43a38a73289e2f4a3a3c79d0e8e3e5456e835b29624754512479d9f2a2b741538a730f3a4e945fd479d9f2a2b74319879c90233e541bc8adc8f3b1ee43c08bf70c7e1e245fd8f9515ba0a9c9d28a728f13178436747879f2a2b74a148b8c8f032f4c3c0860f0be2084ca5693a108261e1c9f687830a6214bc2d5820503fe2eca3c3c7810c1e4e84a568413042617c414987b90f0e50e4a55852f0b5608140ff945f04891e1e58e9249048e3d3c1b58bfb14e61b8c4d24781944a2f4c7ca8add0f020a743c3863f054a0a9c539800522620c6c90e836b17f60b8c1d18bed0bca04fc83a88f68f0f3e5456e83770e8e)) (q (ReplayFast.packedGroup 6 0x4d3c64e404f809a025c027805117b631ba027c04f012e013400e929f1939013e04b804d0cca199c64c80c1019a30b4648807d00a208c407d8093012e32343c68c8f035a013c05c82bb039a459a049d25904bd014601a85350a663002026cc29018a0d5c1e381cf24ee20840268ccb018a025c64880b904b6031400083b5157225d40498370809b097c61480bb012e01343c683971859013612f81cf034a0f1c93b8821012e0134028804f0002155c1cb8c8f1766325c1d283d308d61d6400581d08aaf097c04b839718b51366000852f175212c40bb8c550a722efa0e7cc29018a031c04b8c99039e33321e3c357017230ac1e344518b9217044fd8630878f025c65043579852025c1ab83c70a3a145c64e43c7818e34421abc6590cca1334614809706ae0f1c22884d91936146c689445180020ed42e885c108a2146c65044d9818a02ec04b804d00a20004297853107a230b46488c97034a1e341d28bb307a62c4c5dd875307761db426d43d18a3634721e3c357185202ec06385c90ba2319461a84630172064484a8c8086af30a405d80c7000214c42998821260a319461a8d0b1a1e06446408bd9189e12c45b842d18a3a49dc41041cf872e097a04bc0c3039e025c0c28c10812f030c0e780972532069461380bd181a1e3460c82d1183e155c1e3804514e60d5a1e3c0010a5e14c401c88ed0a72305a1abc0c3039e05fc60941cf812e032c05c81cf18c608d4022807d0f1a339c65f8357078e32040f5817d19e10f1e1188caf232e4ad462743578196073c04b8231195e318c3c68cbf035a01f41ab41cd839a1c7a1abc71f009e02e40e641cf817a073c61d42d188b607c20e7c1cf269e327c0c28c68839f01f404b81cf1fb507c6298853304ed073e04b81a5039e05fc64341cf812e08c403e845b017205fc3c680010ba6199c2988c7318e231fc93381ad03d6155c3ac835718f62a943948377039d07ae13280ae834b104c6fa4107874a0f4204bc0c919a901ee06481a480a7041c3808718800333f49bc8cfd0a5e14cc9838cfd1a3a14bc299929500020b440f5809700f60f1c02983c7012e000416881f100f6078c0fa86f711860bd426c48c3998208bc5eb8c428def174c2e08ca716c649ea26cc5310a6a078417783c709b232b40c18c5c89b308bc95d84d924b9014e0298cb718be05e46398181030630bc3a58cba80a7014c02782f5188a3064814927b057605ac5db42d1812e0004029804f00f60f1c62a86f724f60aec1688ceb02da230c6138bb7800e1c623a5c0d317bd1bde1e3902905de0bd467a818318d5025e000807b078e0b5c0a0902923320bd45ee82d720520bd40f88c5d02f231c2000c07b078e000404b81412332320c0bc8a8518cd025e0008f4f1a020f1c67e8d1d176e342c0658d150a5e14cc9598c51005e46cc38d83cb088a025c611400199fa14bc2998c091a3a33f45db8bc500f63d3c0004097878e05ac0d24001980e0f1c099830f19fa2edc297853324ca0f2c03984452532306c37680570dee1d2c2398cff184231246a5816b0002025a624c1610ec1306e0178031005a3d2c6074c07997a0bd45b948c399fa336468e407b99fa34742978533180e01ec4619295184d230e67e8d1d180e01ec32c86510d7e0f1c66f8bb7178a14bc29983cb0ad6111460f8c231842306c02186a70196230c5428c0f005e1dca461cc1f0086308c32c8665099e230c3b94c078cb2174c33385c10a6214d460381f503ee07c40f58cc7195232e41178aa7150a4b0a603cce103e607bc6698cb3154e2006542825e80f70f1c66f8cfd1a3a2edc5e2807b10020f1c061802d19fa14bc2b593191a0920061e38cfd02d6058462a8c07190d01ee1e38cfd00f620040b581611892301c63b480199fa34745db807b078e030c0168cdf178a32c498c8cdc80f70f1c061802d19be33f468e8bb7178a14bc2998801189a314493283cb0ad601cc2168d01233246cc64186f902c201ea626c3c7018600b467e852f0d4e15ac3b9804316e62a146264d4b989e46646404801878e030c01686590ca21afc66f8cfd1a3a2edc5e2816b1962352c35388011241352e68081f7078e05ac0618cfd008614bc29983cb085a352a7a7ccb119f930de2468aa280f7025c991807b186e2f646414f4b982e0b5c60d4b77990a057c6294b718cb219445b886b916ed3ade642816319d138fe1fe84731fee136a65ec043008232f266fc1330262337a631c0cb257d2f76643817918d52a0632c86670a6214d40f0826b060d29fe29785351fba072253cc53114f22a045ee857f14fd302621683ca978f1e3432c866706190f1e1e38ca08a77082c7bd43c799fa302463183c726f219642e485d10cca14bc29983cb0ad6111426484630a750f1e29785331d6e3f245e38e3f078d3ade9bc851e95332a646904e3f8ba2170406f923a981333f49bc8c089c330e248bf4c0999fa30246318e18950314c45408a7897f72fec20c4c6398c633f270cc5c90b8238625d1cba3117938663179067250d37d629785310c5a411a66cc52f0a664a52667cd170a1233266908a991a2132c6297856a978f4cc40d54b47833631a229dccfd176e4de45a18bc70ba6199c2e08b4d0a760d7c1ac8a9f069e0e3c1234b458272452229dc5c90a5e17042988b45168e2d342f286770d9e1edc3bf853b0aee) (ReplayFast.packedGroup 6 0x214c1bb87231fca0d64412400d90fa16dc2f888370bd20034440873f103a21b4826917090db003401a803910d91cfe4408837039e202433d85f10bd200d401c8785053a41344058245054e083c39f4881801a220241bc00d0b6e21f441b8881839e00d401c881506ee21b63c28856906f17c40e788370bca20ec40a88a910da22ac7e087c10e8221d47ca8856906f20ec33d883721d6220241bc6cb0d2620da43ec00d115921c610b92ac906f17c400888ae8e470844391481d8cf620ea006c6cb10e200342f88010801b16dc0e7881d001a1a4c416884b106e21f485f87af1ea621d47ca8866906f00d401d92db112520763e087410dce42fc40e85b7039e203441b88751f2a214a40ec7c10dce17bc8269138801b003439a81cf006a00ec40e4881839e00d401d9447103b203496d880e801b1cd421681cf102e073c3658063001a02bc40e880f1e8610949ca851490eb0ddc89e4871839e20ac7ca886514221ff2436c039007652da430c3270d8121563ba93e09083001419786ba907f00e401d85f50aa520e6301861e8e3f00e401d871e904b15a441b47f5807e42723f6cfd905623cdc8ab47e78a56402a3f1c5e10da51f7e0c88d848e533a1c1638e948e3f1a1487946f79a6a37cc0b08de88aaf04c470544a390be157443441cf80ce019403180690aae128c03b92dd25d2073c37b871f0162220c9c3886d09421f8c3ef88990e52055442a850306f2053c2e887770eb220e2394c7df113217a433c87e309421a8c36380371fb213c41a383590d9e1edc3dc877f0e2a1ca407f8839000a4074893911b11262234475888e8fbf1bdc01d85070aba3e24446815507760e0c6e5819f1e051dde15386810bd243423acc6a3000a0aa43434729829a05540b983830312062c6bd471f8e3e155c2518077039e109430a87ed0e52084c8169125117e232430185e10cf21b347e285830f6e22ec42c877527811ca61bc8f9510b11c7e2ab92e925ba3cfc0aa836509e11c660c58fc08def00d401d888b141622e480e8f3f1e6e3d0c420814d11c61a0438c88e90dee21d496d88e50fea178435f80ff06c243040c5877702e51c66212925e8def10b428a41cf894601dc45184a300ee220425180770aae1bdc96e92e9084a226c9c384a11e6e21c484088ab02aa1f9c459833909e20e0c1ac87190e3e22bc798857b0afa1edc45485871fe6073a38fd38710e21a8c80e84e11076481437183cf0f6e3fcc5cc877c8e33181c34b889b270e21c425086a30e324074270883b240a209437147198c0e226c4578f31152645943c38d208def226c79f88808aaf128c03b92dd25d2155a35fc5e11f89157634493148aaf22d444385570ab916de154831b0b6d155e1b785568abb3cdc46986070d2e00ec46d86f711ae19bc35f885b06f2197c7e0883f0f860aa42db90f50ab91bde46d8f3711a6181c34b901d107e227c340865f10b61afe0ab8fd88cbf0de4153835d28f915763b4855d119d15a600282a928a1155e10985fb2559136602480450bb2173413c44a3894612c6442804b008e1a8c26984a11111128e02585a70092011402386151eae109420d935120c2171413c827b06e622dc35184d3075a27dc025804508ca011c466847f26b24eac46a88d921462342235c3a51ecd100e0ff84090ace16a21ebc403295d0f4603a83d703c102ce22d83d1016615a421080870bb50f4606a840508b64b2c1f24357a2c6001416c409381262512168c2c51c21074689f8aa4812724f4049894b0d0625340e889490d0a251c49f865305a241ac4a142d192760b542bb8579154a44fc4a041d18126252c3ef87db1282138448f847f1279024e4a1893d0126251c344894d128219b49c394b5084a24ec43085e9210a181c7e287b706e63fcc0e789490afa2a4a0e7c45f0c1a11fc2bb949b08c5024e35280050a6e1a3c907893f0d06252c0bb85071285013e28a8ae10a210136027809307a2013c02680b9185501360e881cf0126013c02686590cce194493b82d11a260d5c11881a505c21afc68d928309b24a4a1abc04f05a2073c05c85c10ba6090c333865104b60b8c53f42d1812649dc41081d10002013c026823519a2344c68180bf18724bbc21682d10962314c09f836b20f10b461b8800083a3450c0268bfd0125073e049804f009a450c0e7851b17f9073e02781450126013401a80b90ba617040e781d105ae042c5cf8243002e00741038d310145074632c804f0126073c332851d0ba213ec16884cf0a3a0d5c5b641cf81725092049c04f009a02e4049846b03a2073c00083b50cca174c33385c100a24bbc07d9425071a0e4c16d834f869e0562235c001076a17442e0844925de34340608c3883a3013405c85d10cca07448c891430a06144a1e3cc4b16ca293a1abc001076a2d920e8c25f0126013c0268035017219642e485d10cca199c32f85310ca20734022807d00a203ec8c680af03a206ac7e48147023241bc23141d180020ed432c85c90ba21704298853305b614640ac84a308c60f9c03a83652545024e02786670ca2024c941921b009a013c04992830cb2199c11881c3039a2a041844093809e01340498051039f0e5c0e6d2a718620304666409385ae013c02680b90ba600741c983970f4d013e04b80b9009e024c64c80c1019a30b46488bdf178d024e026804f012e))) (q (q (ReplayFast.packedGroup 6 0xb2a411c67b26e5205e2e29456902b19c48f9480f8d2645ea406ccfb00010826006841504124012405c13f02123e140aa4809800a4b3a402c8051d3a067c6db4805831606246e447ff9e8e4fc23fec35f28d91fe63738741054e47bc2da833a8fb700340a985cd084a50623e9c14f0b651f36729818d1ba91f2e0bd8d928f0b05e4729477b8c1e1e3c14985c720c11cfe025804709424d2a398c477211a11949b391b88e3f408c79984790bde106c30685330a62000498283b508ce4b6c91e828b18f11b0e00690231e66082423c860d08364144231934301a610247b786510cca19643c384e720a61332348c2f90cd518f60b3927e85cb00141724623801a3e2c7e545b78b2640e22d7c16917d915e600692f68adf0fdc01980cb02621bb22b6c06d00ea4d5a2aec02d01761baa2a8c45b016114ae078877a897701bc03685ac896b00340d382a289470c0c8978306877319bc33c8b8286af19bc33d8fbc85a300bc0168d32859b050c1ab42bf810a1b0a13fce1302d6358204fc5fd0432027c122425780fe4f148c8420f897618f425a40698706183c10e827080cf17ec120824700cb06c40e44063801a01dc0ad82090d7500ee2c8862e807316fc2e78248806f375c78682551da500d62ec844c805719ec7cb40118bc2518a007c60d08fe485a006c00f016600342db884b06de17ec956821710ce00441ad87fe8023018c00780b3001a0dbc2fd92ad042e219c1bb855d11de004428485df0b9e083c9ed827b0b6e212c30484ad1e721a4434b874504ae23e2006c00f001a0d9c2fd8870801b003c2db802b001a09ec168402b8d2600440318865109212b41ad87fc801b003c2ae86930b6e018c006836f0056128c42284ad06b61fe2015c067002201a4007855d0d4a16bc34980630c1200dc33885df0afe428c30f920b06ee1e5c41a875b057e14f2007c5b7001a213c006800f120e00ac008890300c6182401a803900760b343c288b111e61f142fb87750aa215dc30f86230bc611bc7ca887f10d2113403293dc801f003c01b8039077209fc70143b980c60044166800d12061c7c47985df0056182434e8f9510d208442568f390d2e1d1447e82570c222262166c00d0e7d09fe16183270a5500ae007800d00c6182413d93db06b20d94402886906ee084415384ad1fd618ec398856d0599003e006801112061f2c0318609006e00ac01d800f04f609f413f93db06b20d941b5880510d2213c1bb821100ca0a9c2568feb120e18ec398871f11e622cc07f82cb1c36385c1dc8389202a37ea29cc1651cd9003e006856f001a018c00782110af1003e006801112061f3438f88f30bbe00dc01d800f0fa61e4c41c85391c360b1c1628ef707223bb23e9c0630c1200341938f9510d20ddc7f582c10a55003e006801112061f3438f88f30bbe018c3048037007200ec70393db001e0b1c1b2861f10d21e4c1bb8fea8f9b0034483800d0022240c03187cd0f0a23ca3e6c0110d2600344818063007200ec2fb90f50aa61544427866d0aee3e544348377095a0b048bd4785801a428c39fc3770af33e54434456f8b6e213a2b6c0ff116515a616082c31c0514ae01b80391d760b1c70644ad854e462a008c035007200443c841cf8d061b72008c00d06de17c40e78011120d073e0068035007201943c2886880cb1a4c1ac8063001a462c153836b109d018e03181cf001a20c41b6856900c700340e788311012019441585ed00c612b43e64063839e202401b852b102a018c709452b839e00341b7883080cb073c0328814895b073c1ac835b255a085c40542d186de4f6a032c1cf1012073c00688310aba208c2ef86030c3219fc01b80350072019c034836f048209ec059882d0b5e0194349857f24160afe16082d081671a0c8a24065839e0034418855d1046177c30c867f0a5600dc01c803b00ce01a441685af0d2615fc8f9853d1c023b0c3bc84ad057d003639f87d30019018e07f87cc801b203c39f800d0bc20194a318063083e216a031c00d0e7e2034301882506b21e243db8775102e1784407806528c6217c42b85fd039e018c01a803900761134237861d0c4215dc2bf857904f6219c55a82450d3a14c42eb85cf0fb615bc2b680ff0166209c12990d50c86191486985391349209e01b8039007635dc29c8d7c904b17f42f08035007200ec12093dd04f611342378fa71f2d019640785b700ca018c0338069106a20ec5089262902f203c2db873f101a00342f08603104a20d43918359102d209639f883f0d0a203c00685e128c6219c39f800d0d261784407880d0c06205c1ac837b21a9205e01d85f5007215442bb8035048209ec7d4480f8e7e20340068603039e00ec405880f10461c7c87a882d10121a4c32f480f839e203c2db8808901f1cfc0e785fd101600342f08603006a00e401d93250f6e1dd440793e10c3e11bc13d94030899203e0e7800d0aee15e44138817227e203a40ec3790f39203633686790cee20fc45447d3806a00e410b8365247d1cfe7ca81cf0e7e20344058379001a073c40a90bf0f5e3cb433c85e11f8a22c4413882d102e1c7c41182d52836203a39fc00d0bc216dc39f83770e463f941af87d28e7f1cfc42e837b001a215c85f87af1e5a19e42f08fc511622ad4433885909c20c9c36085770b160b5442f472386ee1c8a39fc00d0bc2) (ReplayFast.packedGroup 6 0x15fc2be8b2087d318641f44c0d981a312a1f4d27d24b508ee20383e8845308a411d4c7781c64b723d2c5df0ce21e949124c73847a4c7a638c5c528051ca63948def1be20b046f94c6b8df24c8a56ccad927922ffa633c67b0f1131960218041007a36ea621c02f006600b469b4c31988630c2604c0431811318e1f883f71c9d31760f981ed1bf9312e6258ddb024e37c262ac42308c5310e0648c429863310c06680c51aad30be6188db098470324611455d8aba308a606c12b185d1bf60f681f31d0d15760668c0c812b00f403c802d0dde1be404a40a58aba1bf40524c51809207ec03b47298e520b0c1628e8898933a4c6e081811c8930466248c10989b04b40978ef0980307dc60045578266155a5f4cbe90831312e096812b024638ca5b1c04516c53126624817b02f235c2624cddb031a35d2622cc451e4a0fd478d4c4587fe0fc478f4c439886030c0658d5a988735440638e90984330846d380bb1aa130d661a8c43018e03046924c439aae02ec6d84c358186032c05e8d2a90831a744204c31833638ea617c131024a3772613c045019e01da611d175214236fa5f4c57d17d1014e09580529843030c05e8d26983f170c2ea844e983737dc6f081811afd30660938de4982f42a40714c119ae6379c0c08dd8981b02fc6d8443f887e4b52604c03d1b1d301e05f80c51a49300620092a08adf1c042b74bed8cc6195c1834bdf872e08c41704bdd8b82174422640e981d23dda5edcf5b000a1a425ebcecb03ce3b525e3c2c3058e3ae25e2c13d0f011e6e37b816f0f352f0e0b381691a651bde6a986f68d2312f43484bbf82c2057c69d47df977e06543ef4bbf9b2e066c71247ed9e4635b42178f188a7314e46ae44358afa10d2150c7ed091e12443d6885f05420e825ddc4e10a4d2ede00285310d42468a2bcc14501be15e2468c2130ea314bc2fb85da8e9b011446843d3874a1d343a883bf877e0f4a5d9c40103ee1a9c3b94133825e04cc09a8df097530074057408b810a022c13a4869805e4a5a2a3c4452321098e0d782630092103c2a3948910d24b825cdd1d924552e666cc8e570302389a5cacfc117852dc628390928227044c72f8179030236825b1c0d300ed2c4e06880d307412bbe20d861108cd2b86023804906052ae602481ff00ed0f5e1eb945507992ad683d850e9527035485c837f02b129fe240847d00ed29ee2e285bf008a012c2364a739cda39f452bc61b1d0519fe0cb864b833a38ba2f3c7db15490cee33f82a70bce3dac1dd87790c963d4c2dd833a942b01d403884ee84d309a483485da8e3f0dec4de46c38d861c7ca304455894211542814a0d8c1a131a4ffc35b095927ee75e8ee7058a383a4fbc4f902ad246e0d481a712362324274851d117d246e0d481a70f9e2324247891a8fdb1244247885f0d8218b41d042e585520c84172475b82da356229ec6710eb61da429e86ab03720c3c17042798c2608741c181df1fb21fb49d7808504f12696102820b05c91f9e15387e6928f295c53d86811729247e30386032225241e10382030481240e0738aee91fb039493f48f9805a03147e847f986ba1fe23edc4a1118510ee2e285cd0876020497f44d9843a3f641c184d90fb523ce29786850cd523be2fb935e91db0aa417048e98d32162c34286ba8ad715ac39848e5826a1bca213c1f927f9075e0eb8593204107763508611280a3efc1f0913f03ba07fc4618661110e109c870846d082603540438077138a471482785f52625230e89f8fbf03fe07741f086a10c22501446184c9292a047409e842311a211b2471cf5508cd238606d849691b701fc0aa48d9a58a1e6246bc59908bd2356270869b0d0a402225ac5eb08fe409c81e859b096a482415148d38d364812228c6b707450036006845091a3003450648cf801a29ca466c00d1429232600689fa8f0300343c048c7801a27fa15cc00d0571230e00688c6917f003491748bb801a448245cc00d27750f0600683c0916b00348c748b3801a3dd2457c00d28e11eae00687aa915b003469848ab801a403a454c00d11c1228e0069222855b0034156489f801a4d120adc00d02b5226e00693689133003496b4893801a48d2447c00d1eb91f3e00687ce88ab003422a488d801a4602445c00d22d9221e006906c91070034845434d801a0d323dfc00d0f7d2206006903490ff003482b487d801a331239cc00d0e7121c600690048f5b00343d642a3801a0a8a211c00d084521b60068fba90d300347db4867801a3eba3d4c00d0f5121960068f6e805300340144077801a01da42fc00d1ec1217636486c702b120fe0028389071e0e349bd8f49107e0b7c32e82af221a1aec0a382050b4217c442e92dd02a92176006805b01ae4f5c8fa485b86fa0552235c3ef08d521661238219042e055242bd2c70db9214e34d94be909f19e483f482b800a20aa405c0eb101520661ae8818859f19e4167484b8cc20b32424c6c921dd20a609c81aa8a6b14d441448458cde2e6a165c681059518f6073863c8aa303542a8410787de041a0f5c0d303d51fb61c187ec856b0ad4a0a483f800a43ea41dc005267d0b8600282e085cf001417342e3800a0b8a347c0050d1d20de002919c906b0e0414681d504dd20c600290ba905b084c9da482b855232aa413c5ef2971209614594848deb499437a42cb854e)) (q (ReplayFast.packedGroup 6 0x1c6c3758cd70312062c6e086d91db11c6e69181890316375c36c8f0c8dd7349c0fa80c90086310c8d986eb0dda1c6c3a98727074a359c70d816b00f528ae68481890316373c78286d99456035422e8d34877f359c0b58e1a874b0e941df46b5897a04ac6928c590d6a0bda004c3490982092c34d82d3189e217442990490a2a10b442e800923ae14ac4024009988a33146668c3119c21b646098edf00123b72609c02f0d4a07d430d8f1b1dde010c7e146d99e4a002478f434984961a6c30c8d5b0db20d2465546d99ab61a6c125861918260d2636c8d3910ba1104515845d010a0ef42a8834909a6194ca1846d98d36124c28785150d8e128434186d909a6469c6c0845924a9304e0c28cde85a70b4c8b1424b9a3a092c6098d49082a4c3a6a4cc13049636ec6f092e5264246440a494671a9137861258c131bbb4c8409e8d5a9a9343e41d04d399a9234e26ddcc1304964c840a1942f1415368e06b8c2a9b1f322c0cb8cf6982732c4125841109ea051c0a483a1027a18645168f4321f2356a549ceb1030a394a37fd1a50dfe1c263848dba8497304c34d8de1098212f40238ddd0d6e0e843588a9309ce3f740d58a851a3e092c06891e108ca14d44598da31b1d37866098ddd0d6e0e8427381ab01a2369e7858e5303323752627ccab02fe29ca609c3890d36313c36384a11e860b346ee86b123ce37846d38c129bc31b1c3ef91d7182537765498cb0989f0e240598a930d36313c3588d1f0d2243e43c24ddb916a0c1a505ca0b12f1342e32c8d0a8aaf04ac2ab41058246041267ec0f719f936ee09191ac8877175421d441d883a51aa469c4e111a5212e32d884a838b167c0e248cf808a233a311cae10c4536d6109943e8b070de42c147ab8c1e520a1c1c3830f5536c60a18f868cbf19ec32f4b3b83de2cea4fec60113f922e634f88b89527347427384e51b623d0c6da80471b76035442f8a929bb33b640cb8e6c9947328c0bf8c8a952741d41d08a931b973ac40bf8e809b7736d42608db11e86139c6cb885320ea0e8487c8d8a9b6b36c47a1869b09ce41d46da845b09a612946dd4db589ce41d46d88f431b6936fe1a283a09b6b044c0ac83451b6936ee8ac87849b6b36d40c581851c9536c668f869b059a186424d84e52376304a611cc231e0d214e1768852984b05846124da78cd6469c67e4da39b020562463c047097a231a6ccc669060d0dc675583711d49365e2e585d508d9364e342859f0d75363e61789689b173a04758817b1ba9126e20880df093528ae06a8a2a9b0f17442e484689b031b2489146f59c7246e42e186f49afb105435784f2964b394c785818f1d0112e66be8c7109711bf637e8e8503de3a3a590cb21164935fe8c692b125de106c92f48399f463e9441c4d7d98e209142e784629aef14cc29885d10b92533a68dc87b25dd2bbe2df85c704e123be0718d1a91c72bbc47141c5838a23ba696cd811a5a05946d04d71803e06d43d348e3883646e447184529adf368c1288e669ab7344c73081911c81355e06a90b89a2705fc6894d539d6235b40b08e80964b4a745924d51832239526a6c415275616926a5c32f074535260c481851b29351632a83089a872b7c1ad8a749a7339040cd8db69a6f37040cf8ed89a6b09a44e24d0f818a031c76f427f84fe3a6a670cd0f19552efe81f8bbf19c237b2699cd4702d63792698c5e10bc62582610c1ef03d23ad2603cc07184134ae0b7816d1a75323e6da8185191d349e1fd83f51e1d349609581311c19344e0c28e2e985f3a0471081651ad9306e60d8c2f02d6344a68dd26b00ed34566c58e9a9a27350c0c08d2a9a1f33340b58cc49a1b02f40618d2e9a17194488586ba9a0b17dc6414cff856e00a267ec07f068e0552609ceb11ada304c7104cfb8c36375a67ac15f02da39ca678c5fd045a176a656c123025a391a627c511196130b66558a73195a057c6274b5d96ba30b2603c0c9180d33ae0b281671ac1339e2fe824699c305ac6a74cdf9caa391430d8e509847186c786455d9846157266ecdd11cfa063472847cd8f9a3a0266cceff1d0205a46b64cd381b2018a665cccb1cc239040c78e9c999b35746b7861b1ad1332e6658e77030638ba665c17d218d33167038e230c36387211fc0a3047e0202659c39115290b4e00282d30d7532c67918ee30c363ca23efc7df196232ca65fd4491d6132ee208849c99731864298852f146a332265bc0b30a2932ce6d281811c5d32c60bd81791b292e665cc8cb102f605e46c34cb19b4e06347184caf81a6018a3c2c7851d61313e703861b1c451e163c28e8097274a2462747cb9d5a38740af8e7c82272e4c08987cb1cbd1e6e3cd8eb0995b29cc655815f1c39165e2cb807699573db47494ca98cd20c2237ac4532392106c20686f50752118a01ac5c7006910862298021084243c2653c1590ded326e2e085d10891326615482e285b7103416d81588dc31b842344c1382d625a2604c03f18112f0e03a8bc2981f01bc03584f2978701c42794b93822638b23cdcd4d1bd6058469c46f78f361bdc5e18d491bcd2cf659e8c151726303c0af8c12992f07146384c8f9a8a05ac6f14c8d925e269c1ae8944990f26ec4a5835d126d320e00f81c89903427c8d08ffa8107020c0514c7f8b82174c1234c7ba66a028a63cc5c52205312e2df943a9643) (ReplayFast.packedGroup 6 0x2d642f2867d1fca291a29ac5990b4615dc46488df0cfa21da25bca910cfa2b5a23dc599284602cc28a869b0a1a0b344d38b1f14ea19045f740fd845a03f41b584e7093a11eca5684b6898724a449f897d24a2244a25bca511562280c580946288f7229c23d449d81662e3a07ec36b093a08b42f7903b1e660d6407e8639295a1234193896918560e841b991390f5e3cb47e08aa5142227d207ec22d1e661a6c28682cd09ce1ac423d8047008a005402d87e5185603f442180ff182112761168f3301662d7a1dbc6b1076d0d0631c90750681126e2f88639144a18c483a860d092a4924036879b048a4f5c1e2854d238e0722249c5f10f1e41d4818447b8be21664464848d01424e848e785cf08d71dbc12243b78d364c9c25e9164841f0edc107422d86ca08b21a0c327246108b61b5800906b2458c1a0822d171602cc0d0846b14e2268c07f814f02e511ae51f894901fe38842c38510845b00245c5800914e240bc1c2837300120d0456d869b06b2268c23586bb0d0a2fac116904a88d713541ac800906822b6c1b989a301fe0a9c35890fd0e861ef43b387330f76083c3ab904b076a06e48798bea868302cc0048bf882e70a9c0b987130e2e3d4c3dd834088830dcc860822d8f5e3d4c87e4009801208b430c8391152a14bc298861917d22ed221bcd331c8108b61b7822c88430114657434987b600a2116c009070e0e5411685151e1614540c58eb0845b00241a4822d084210dc2888d1f23ae1bd221bc391070e2c4c20d86c71e7e4d54042828d0c2a097423185f5097e1e0407e84e70d1d10861a48009070e0e5411684211baa3ac40c38f0a884312dc28887db08ca130425f8009070e0e4414b84a2869300241ca8421046a0d2484b85151aa625a2210c22d069210842068009212e463405384528843002411683491fb6425c8c680a708410d260048387072a2012169c5e11f4e1f8a116c619001210448df822d05a60d9c2fc815885a70b4c0048411072a2a4c30c91bf11e2106c22085110d8e34e422e934085a7002409e841101c213d409e8c51008e130c1c3839100c6092e32a8304845b08b400483951ab508b65428009082208b41ca861911e232fc79f8992845b0dbc30c8009082223c479f8510813f06546d640098012450c12580090cb2027c664841105a614bc2988651045a10dc690846b17d20d24650446b830a31b221bc619199210448de93790b92174457d88cf23c611b4216849b19aa34846508c571a0e04ac37542d385a64aa204fc619049600249bc86510b8214c46a6910b082a2a8c55c852f0b922b8c92991b50166145404f924b10cd094e8038798810f3b3c12782531b79002612580870012051c99084370d361ac405985150a22128420f8d81185603f49eb85fd013e465488044378012021c0a39321016608b21d2ce171aca059473b43458a72381a116c0a70495063e1168345031e064c6ca43459b4a0664717422d9b9239340c68e76810f0e940438009049618641a2841525ca4c8488491910a8e08e4038813d0bea154c11685ad0c9a193c329947b23990d16125834506de14521a2c3a50012021c990814907420d1430c841500e216b434f813d221217d442e90f90942107c3ed84d3145a157c226854328610f4e05887de874b00240438ddc8153140c21588ae810f021c65b824a810f002435886b70d3610541258619010e0e9422080a90b520f4c42e80fd269215842af84370d220e8221bc69b1952134a1d2c0090d62139c34d841501520e941e9c24b07a6356a054c69b00121ac410280a9013e03f2054c437097a02a412544379a721a6c00486b11ab6021407e441d883641921d2c0fd00fe0e92043c0090d62021c2fa824b088a10da053cbb10a21021e2fa80090b16167c35886b709ce1a6c20a824b0c32029c02384bd098201dc20e80870e9a11ec1e9885d01fa469c34893491f0609bc30b43d3897a02a6059804e810f139c0238077097a1a6c1d280e3009e1b1446380a9010d029e004859f09ce029c3a68d38814f092c00484150b3e1ac4273869b074a42d405343a581fa021463b40fd90ba469c0ab8155068e1a1a053c0b30a2102660238d38810f12f434d8691118e14d405380870c2e188a004c24b01321864208800925ca13d409e8149145a4c4469c8411093a110422e83a510ba03f21d2c45d08823cfc28886c501fb34d41d0409981fa0e946d18099189d0e9607e8009150a4b946158ce114150b460b28a7281fb002466f92e518560614655409981e201fc1b281548013139c00490750012368c16884c100120264622869b05a633143528ccd01fa0dc61c48d3681fb343c16e802f01fa067c1c983891dd640dc786434987261aea168ccdf0012026416882f783363702168c19b01fb33ec6e8409989ce2fca004c4e70d3613941258619069212f4260800919560bdc1698619195646f4216843d0132301c75182d11ab237ec7598e931d563a946db81f5074a0dc41e980fd18d50266655874d03c63a8c1688d591bf63acc7498eab1d4a0dc406283d308d61be407e809885ef32ec24980d51b2e145434182f720910e9602186ed00ae1c9c3a783a488d7010c23540098c32092c004834909821a6c35a8cbb092603546cb88532092145235ac61909ca092c00491bd0692130434d82d3085a110421e8a2b0d6a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x470431a4c3187de0fe4680471f86ee16f41b0871e984718d431c860b0b55306630693a097bb011c979811b17b91bf637e81f318ba07b40af8e628dbf14c4363842522b5119e07588da82df4b6c20d8f5508cd05860b781608a1f143c36f4c1381ae5092608c01d021d301e8bb82410e4e02bc68289c49803311c648815f18e903ce08f802301e648625fdd2e518552fce334932c8d5b1a4c90386ac8103450c2fd934d01012fbe7b18066835f06bc0f04beb995a30621dfc3bf1d491a0e01780331c35073e34d8683039e002435e4ac79eb649cc8b1907900e62b1a0b7c16f290e39820b7c16302de353a5f4c6390c6a102430583e497bb1c6c3474bd1a69e2dda55bc05910ca1b0253ccbb5156e29e25c6ccf502ce39825bbc27f16bf34ac6ac81711bf51dbe686876f1ab12d660b18dec963f388474081671dfd1fd609387f484b3182412c4b13810e3b6476482551b81133e34d933d099d00368f484890c16003257dc4e120252b8e0049012801b003456dc5c720552b663068a090c69003631c85f1001a4c241224a4781b2291a56bcad702de058c69e4ad79a7e05a47124a47948e4f1a0dac1b5282d159e2b38b50958f128426584cd0d3e1e82538c6c9272249bc63948cf8996133434f83e490471b24a1546178ba2208a2d6c8cf0b5a29c21ecc3d90c2d0d2623d834908c9222e265804b11151d5e326865309990ffe35391fe87f70ffc5638f2107f63c422abc7570ace12ea1ffc3fd07fd04ce2ab813315ad1b869a686e095af3a5c09681311bf10ffe1fb83ff1e292b1e1fc84011e25077629881dc8b2f139c27280768b2b16542cb4ab3983a3252558cbc71bfe0b0470441af835e35c2549c3fd0de12a466bc815f1b39046683c810f22c60462538c8cf1499291e11391cc947f383473781651abd28ee09f92de947305242774a2d80de028a515c1651cfd26f6337922686670ccc1b0835f13792816151839a93eb46442b08c0f0a4d279653f8c548eb749cc8c8875a8f4b15fc3d249c7a74a293a0b0ce9b1ac20584739475ba9221d6c13f4907800a241a4dfcd6d1dfe05c47104923a60a11921ebcad927990eae1d583d6922719bc354490782561af2478c36b1102352a473c693158d238e349944691bf001488890c91a9613ac44048d191020e82467c36106be28da463c35f147512de0598a0a856f0ddc15b422b8cba1af20fec1fd061906c630694c722860dbc1159187036212da141c679050522be02784fc8eb705c43ad48a796ee327244ad29b192921de307828b273d188e7098e9b02be39ca15bd4471e7616ca110c6231dfd06de11082b7036d219e2e585d508c5029601e80a48b8b17142e6862e90a7172c2ea84689087194c32d86ba9063308c76c423f99e208fa168ccc505a23332411c6c70b8a173420f93c68f7f396c0c88e348f632b846ed479183d207cc764476f9a1a02ec6db41b1836220da3abc40925a22ae23a9c001076a2f723a6c6c518f2312c8a1912513891c9e468821324991c6e2ce859b00ed16be31e91510b5d1c5e231936108c91c4e34e85528deb1a746a286bc881f103c55c4129825204bc6ef45518aa2008498b46ed849e079c85746eb85264d520c9ce611b6e064c74e41b38d920dfc14490ab0732090463c8c4b11a206ca36cc57f10611ad66468d43191a0d7c1b08a3c837f0c6c0df88ec8897112c47146918d3a4c9a320c3771ed1019614e85f10f22091c48380648c473ac40b68e208bf3193499445ad86b62aaa2d4c61511a1167e87f893513720d744a4456181b646422afc69d0945154e00291a28a9b04d460045478cf219dc33d8a528a870c6c415453986f2511229ac62d07451236192832300ed09ce2e382728667248c4e389dc82570ccc0954487891a121c03b4215842a00a2261c3791f6112de36387b0893b17c47e3449b8b8a173431a449597f62ed2233c60d08f2119c79944939c2a39d40b28d62866b0284246800c866307d444a42959c52366c0c08e5883eb1054208863881fb0754181400d8bde07d2004c0b300121a6c07e8651066a1aec2e485d10b82139c2728493052a18d4800800d186e0cc2249c0fd0a22347219ac6b71719002607e84930ba2199427d84e501fa32cc28a836b09261cfc19a8bb10a6200245f886510d361aec24a8aa318550cd619a885f01421efa24accb30cca174c2e086510d361aec1d0857717c60dcc122852b09a60f3c7d8449380122f4207ec4e509ce03f414a800901fa139c27288e71101119e9a0846688f701140258464876f3c748f68ed086834d54402429587220e1c57082a2851f0a3c14a807686631284a3f42838cf62942116c5cd085631c494f863483eb473c31a412b866201da07ec22d01fa139c1a083b701fb0dac07e869b045a14341668359025612749b585f1207602cc28a84e7050652b40fa84c2850702cc28a85770d6e124c7108ef308f612544df8283140912561bb8723104617a4521447b94722acc141c2c5271d04ae07e84e50d3608b49b59423016617c481d85150a1a0b34004847b0c722894318860d092a492495e806d0172035412282e90392310c01383e518ca04aa0fac4e709ca126a095cee31e3238847948dd51d623b440fa83fb02560a0a23dc22d01fa139c27283590aee1664249847b096e14d482c853913ca19f4510453986ee) (ReplayFast.packedGroup 6 0x14bc2e085310c6a1694667404d839e40040e7805d002e04840268393065e49ec3eb810d050d073e0e781210502147461f4281839e048432c86510d7215e435e41cf983a048432c86510502114460e844d039e0a042108120839f13840e7444d983a048432c865105021134228c2090d75113660e81210a320a04210c1470cb217242e086510d7618d455181aa850304841cb828083db07cc47241cf809a073a090c327200207b432c8651064e1aec60e8415152a0484210866705c60b840a18b1a884307b41938a950242460c5bf428799da315c1638cb48503013435b8b6719924aec00083b50a5e279c4d541ed95ba04842288c1c839f35dc2e8866509f6259a0b6c2d703c9048668e8c1d00121964328812102862e7c964816d183a174433285171aee140c0f6400989c200220b6c4ef082a1aea090c6590ca20c9c0b681210cb2194419386bb17c630740b680b30a2e174c2e08bfd048905b619386590ca21aec60e8327082a05b400083b50ba2170411a844d039e02cc00083b50ba2170411a8acc839f2a5460e804d000214bc27581cf054505b660e85c90a5e17042988635146a05b40048a1482db307419385c90b8218d4551925322160a1c0b68415009a13846bb89670a0a464414042878b9214bc2e08531154e081431a8a3482db01341938c1d02da14c429982870012533401e80011942344465a8c571912338c0f7856f25a50a1e0b68c1d082a196432884eb084232840c48c3a83db01344b3416d983a10542e485c10c6a442c0b68c1d009a174433284e10a0635dc4b341e58ba617041224097812e248201ec03d0f1a32f20e7c7fb0fd20eec3f041cd98620002092ccb503ca330a01ec043007a30ca067d2b3257101360e68c1d009a051c83a8c1d009a051c0e691330b92170431a804d183a073429785310ca23f7451a8ffe809b307402681cf024a073c02680cf183a07341eb92c90df9073e60e804d0286033c20881cd02db0024277404d819e013462a8895269e33a464e816d18a504860d286ba809b30740e680cf082200240e78a39189e08e45eb8cd1000214c429994cd1a060fbc277813d16e6013409080010066342c30c8b2f03da40920e7c1cf167a033c2e485310a6630740e68009299a104432c85d10cce19442308b4308da01146ab80d5050e04ac35d89a50c8d0a1e32c85c10ca2217c6da926f0d75073e0e683d7019d04969648ab2819f033c0e78841114d033e00083b5039e33e460e81cd0d4a00cc32c86650ba6170429885330f4e002446284e509ce315444a8c9f009a134c1f28d872562033c613828703c63a849758c41040604947c68bd28f4f30740e688f0839f30740e686b7082a1e9c0a184ef183a073433285c1039e002462e804f0df91e9e60e81cd0f4e315400488f08f4f307420a86b7039a196433286670ca223c400488c509ce22541718cd300fe49bc3d348f19aee2d0a453d16318391d9610282e083db07b43b246fd9d6e32721ebd14317f9073637e88a725922a140e6851918d2064464241cd8cce194433286590dfa229c9648811039a00041da85d10b820f5c28b844d1829229e45386fd0cb214bc29886510d721af47fc820b028242cc62c88aa914f149c37e86510cb21af416b81cd0ba617041cb82448c8f2a0432347659666331a37ecd1d039a307428c85c909c2145c6bb85c1167a315444286fd0c5e2d243c88cc88dfb13a427586b705020a8c54a42818a2e14642e485d30b821c44551909511dd073600083b50ba2307427581cd0216007414086fd01ae147463d46fd983a13ac0e68c5922c613a44784561a5de1f7a140cc1d039a4b245428c64839b073460e8281114e174433284fb09d213ac32c86510a4a036c2b09033115a334c37e885f0d751bf60ac85c90ba2199c2e086fc850317440e68c1d09c200041da80d70a3a326c63d92ef003a30e49db8b46839b307427084e909d619642e485d10cca199c2e086510a2e35dc0e6828120d605648198cd30e222d4c6648cb90dfb26941b28a708503307427081cd0b92145c6bb919112be01b43aa8cb91691073632c8c1d0b92138428b8d770a32199433385c10ca2204444a8b93039a18bc35d839115322d4a0e6cc1d09c2145c32c865118c235dc8c680010a322e4c1fb842d112a13a427580330d6e31ac0238cd31802073454b82390dfa11cc94693bd0eca1cbc1408d2516b931ae60e8c658a32138428b8d77231a1f7a630c6670ca2199432c8c5f9022450c2894c41808200fc62f4c1d8cb219448044c158166144a3d3c5c90ba6170431a8aa30f4d225644a929b18de059c62041ed83da079c6524ab3983a2acc60a816918dd0f5e1eb8c9c98bb196432892c927a21af262dc0f111b5316600b805d0215207e06d8443103d309618d88ec97af08d46274a2b80c2017c3c347919942315c0b5823518510f5e6128c84824b0494649812718b50496092813118c10a566b58a2b1c3d064e1b083d6830f1e445eb417d8326061c0be8da4831b37940c08d8282f70a540bd8da9031a38ca0bdc17b02f2362262accc1182a32540b88c4083fb07f41834c4fa49e32725c6c303248a078245dc01f002a007410c88ba96b3008471e46238c462e345ac8dfa988f4e8431c860b25b12a465488daa82bf3a7470b815f1ced1c7e38f8332988b04e40794c378c72)) (q (ReplayFast.packedGroup 6 0x191e00089c48c7f00047c545db8002176a318c0010cd518be2f093e08ba705642e8cbbf0b932a146ad45c18d36241a2c5c1d711551606248848f0adf0ac41be848d0d460e841828307023631422b6c93d122225ac59489268a831b443f191048a7f04744454533909e19e42da85b90b0514c62f792328a5f2d6c42244ed97560ee42f086030b0612e67ca8abc892b3e5c0158679149d11b636681e5220910a62f085e912b90bae00082eb073d009e010802708521ea2175c2eb0745114608b8302889b03c48619205023d10862c08be687af10949f343d386be0f1e2c1863b0c7e12aa1c8c6f725de2a421c1cf9d21090d3e4a0835d12550cd60008759149905d60ba914a85cf2a1483c810f24e601ac00e84a929460f4a16bcdb3031206146c842a1810a474214fc1b503c10a1e1b581cc850315fc9c74275884a502a09bc5e1026d097e1ef88a28487161c52f8bc916ea2c541bc8776845f30b4115c623046a2efa0f8c7bf02fe061471541e59f2e19e43378980839f1a4c4c74141884a528c2348a09094e173c0a041379f2e160c3d788e70d19027e09b81cf013e39720e7c17f0312367a0e6c31b1931057e5df815f25de04da0dfc00125e603c4347854124a906ce2bb8fc11316162c0d2c95312ea264416a898882fb118c25c8611084d05b600092f282c700043cf415b8c0625ba0a4c6550455050636f8922826f0dcc0be412595f62b8a090c91b054100f632d803c81f70c3c5f540e186ca06ca067c29f0669025e1b581be80fb1a74640405180e215b2026caef105900f62548382806707bc48140019a3a01340008a2b0096012432c86650a6223145d14001807a01f402880010066013407080cf012e03ea070c5c90b8218bc070403d807a0e4403e80510066013407dcd17083101f6028803d006601342e485d1034a2e4420484630cb219942648b42807b450c01e4051800200cc02686590cca13b49548407150a134a01ec07d0066144402685c90a6214bc2d285c10c6a28a403880010ba219940a44001800200f40288397154e0e545b54001807a014411880cf072a03ec2e485c10c5e000207dc03d00a200cc0268fc9172101460198051007a00cc02681211fba28a201ec033007a0a74070403d824a00cc07d83d7140e00f2092c04d006603ec5148205019e079207dc5c90b8218d4070c04d09290006690804d00020ed4333852f0a62279c173828714ed033e01983d680fb00cc028c04d0b9217043188494807b01342e485c10c624a1a019c05100fa0384019803d091e512c151813704bd025e16b8b6a807b01442e08651007a1b74019807d034a145c04b8d170a2e0134092850508ee2d5204bc0510b82194401e86dd006601f428b8141040e22b4092403d806601f41c88800806701442e080330a2e01f40d28097204e4cec28d803d18aa00041da8b6512e900f602885c10ca200cc36e807d034a025c2e4922d0cb21994333934f15e100ce03e8051034a170404b902703e200f428b81cd0a3608d411780cf165e00ca03ec05100fa03ea0a4d1990a0501f628d807d029205b41d141498a3601f40b685d30a5e1704122836b1f1d04962e485d10cca2a1428992770a0620845ec919908da508203ec5d30b8201f412182d7074501f694f807d269e0dac7ad87de81f7014402685c90ba6170404b848f0c6247a43c3820501f60912019ca07006503ee32c86650cce19449a78c5e812f145c04b4051809a00042e4852f0b8214c402881250ea603ec0a48b970c5e056c69041498cce19443328659259220443a985d30b82091c8b1836d0a2503ee09285c900a2146402685c101f62e5c317814918aa4a1a0adcd11185220342178420829301345cb85190b921704317804d0f224a1a07dc1250b92014428c85c10e22281c07d41258b92014428c85d10cce04940a492c922c6056c11880d905c2512c4db86670ca2199432c881102c6259a0adc5190a7d052602885c1024a17240268667029208c45cb82e70c5e29e402885c9024a052406c85190ba2081c1c5815b136e196429881cf0d160a243d941cf8cb219943338651102222544b3414980a2049428c85c10746174c947412580a204941b59162824b08d402885c90b821c44092804d04720dac53c412586ca049434583850b9219642e9853106461ecc13a92ef0a0a0562092c6670ca2199402886591022450c0a48121199217242e087110ba2144c19180a10f02118c5a94097809a00041da8b65012e2ed2090c04d0b9214bc2e085310c6a169204bc04d0a5e14c457481ce806700040198ca1024a025a07dc04d0a5e14c42d2928680a3014454280fa80a3149c02880fb0cb2199c1a7828081f7014429380fb02410d3e1c78397060d04863338c7f22ee0e5c17140518a4e199c226805102423d6c5ef84508243113429385c9009a199c09093a117be0e5c1188a788243174c2e0928f0241014622685270ba6199c0289411232e14141a78001076a199c1c682e302422a9c1e340518a4e199432c84cd089a014409f804d00020ed42e4852f0a6214cc9d085a508a2220414484172562361c1f544518ba617049488120889b149c07dc393072a0482028c6650cb2133433380fb00a2361c00083b516ca2cd2210cb2116450a060b6812082c7328467681631911073e026852f0a622baa090c04d0b92) (ReplayFast.packedGroup 6 0x144c363846f16f22f2c5e4811705ce298c07f8e1f1c1a37ec353817f030a06240c58e231bda37946c18e171f2a13dc22e81be822f44ec1148ac9078a0de48f590f51781020e009852708de020c34d910f0232090c36385050942234c8be8117064e046c0a486c1111e23cc2bb840307460e843be835906e60e041298b3f15fa0cd4555833b16c1094e1b9857725fa0f3c3ed845b062e0a844f68a9b04a62cb2150c2a105a603fc1dd88fa862f28bc5738bff04a7094c3e942d395762e7412990fc8543296453e8a8311b23daa121c5270026144c11fc47716ad020e0098baf229e020c5a68527064e1b0420985770d3a1af4342933d0a0a453c237848129463e54114881123aa16f458c8b791592298c5e0835b067508e6090856f045108b685c8d3884534f5c01340db853a2c72009c5270026036c24485130452009c09042298a4e004c06d84890a2616049eb8121894211fc24786a3240a13341f2811b0b15045e23f848f0922217c99b845511a61b041f2862d103e4f5a06dc5270026036c23f896481b7048406d8527002611fc2478491091a2cac08b815f13e22cd45088a9e822f149c2478491091a12249a7811708fe21140a682290d2634e44028a8507022d7c4f882b7153d08a623f8b4a841b07cc396831682bf224c7d6411789f2207c0af86270c56045a0afc81f06c6189c315834d07390486293801308fe2d0206dc0db0026149c247849110be1b042cc8577091211fc247849110be057c29a40dba29e036c0418012822f13e43fd875a8107149c247849110be1b0446484890a1a1894314862d267a052434e86bd02420df408b8503045a202437a8a850105045e93987d7022e11420d2d07d04da09a20afc35912c6253c33e896a81b7149c00984890a25004e29380db0a0a11dc4b385270026036c2828443090a122c2b785d28267217c36040db8026149c06d84290a26057c23687af1e5a1a8c90284050266125c06a896f034a0dcc40241a5916225c2099c5270026036c289815f09421a8c266811b240a1014214846d0f5e3cb43db87750d8e11bc2408425202e528c22d845914fe04cc2468835074614e448f827b1f8218844d8415f8026144c25086c701b6149c469869b080a1d640af8ae5064e0e841c0837d02920dcc479856c82bf004c289917d0a4e036c08d875911a6101434d84a10852120480b94a314fe217c0a681490d82364c55c9047060a0dcc34d885f0d7a19b42b783a301260d6436787af1ea60cf432282a7287a24d206dc0130a4e11bc28984a101b6057c0d28ac701064d3c42286a3240a10145638b5f029a083428485870d260ce415b93d707ca47544fc420d958e2d7c2a087af1e5a1edc3ba83570bc2180c9f08577045215548d8820d0b0620149fb8aa906e6238a114c3e527ae08361be8804834b1d64289415f81b6004c28984a10d8e149c23e8481084a528c09bc7590eb61a8c90284cd08b2046c53f8133823615bc2468881074208a417e81bf0419036e009851309421b1c29388d322fa1a6c2028a8501b6125c4708ae50172035497e8c430d4a0c9c0a486c1026623cc20182dd077e061ca04813681b745f429388d3080a0f3c25086c70902405ca51845b08b21704078814d0d36235442f854702921b0484d8ab70aee2ae48238835060a207c1d183730fae0d642ee86cf0f6e1ebc7f98f530f322a9436a833d054e270a041cbbf0a06036c04140138a4e004c2828477091612144c284ed10be1b042bb8b5308de1784301861d0f2a1b9c8a784948027004c214852702be11b43db87af0eea3cb44c681cf08de4f847d1857712ca263c0c5847d09021234853415f8026144c363869d064e0524360933d11e615dc0d240138a4e004c42441379d5e20b470f40138a4e120423e87e30a261b1c21282432946356c329865b075a2a143df8bbf02be188c11c837306fa0bf411f828721e617fc22c835727ca04dc2b88509177a2dd40098b148487123428984250d8e11bc0a6934f09ee0a845428b5f086e0d5c121860305a609ec40f83a106e604da21bcbcd27ae2082150c4251a72154485c8381054210da3f1c527090211f4237885f0d824cf42bb8513294605349a7914f05ce2d7c12187e30bc221543db44518612052c55c443785ce114421b4849a84221246ad8a85023e2efc00e9184909321148a48d38908b035484a482d82d635aa411c38111a120860028bb707ce0a846ab880502da34e2228c19d1f410a8624683811eae0e8413082a108a2220a40fcdbf074520460a4933d0d8e1a7447986c107ce3ee42268ab90de9000600088ba901b000440f480180022f720b7c00102dd1ffe000941c8ff7000441147e98002291a3f0c001147508fe000823e8e270004389449d800212722a9c0010aa51f5e00092548f7f000497a47ab80024f1a114c00104511e9e0008bda84d30004134479f80022e6a131c00104c510ee000843a8f2300046d8478d800221223c3c0010ffd1e06000884a8eb300043ac42cd80020b323bbc00126811a1e00086868ea700043d546fd80023f3237bc00126911b7600091b68da300049f646cd80024e2235dc00126a50ef600083bc84bb000412e46b98002469a16cc00105b1099e00082668d1b00048ec468b80023d1a335c00123ad199e00091dc8ccb00048ed46598002479a328c00123bd))) (q (q (ReplayFast.packedGroup 6 0x2e241858b8b0d2610647f78b3886172c041858693083202cc5c7946323aa280a185c37906163e8a188c3791602228445286070d2e0cec5c58fa30cbe1f143e18b8f1fe61dd43b480b3083219d42be93fb279e4fe49f086a903ce03341888a9286772dec19d8a0316721b1c1bc8b010d8606c47f28b8e86772dec3638335870208e2185c7c10e8243f44bc429395ea0cd4185821d05263d1458c430b92a60d0c5478b0f06f20cec58b869305262c6485e8b110616291487e87430fce127c8408b0c86170a4c1858b1886870a4c58c8b0f0a0e2c3219dc29301662c6219ac9e3066a2c5419d8a4505262c640598b170d260d0c547908315fe2c4415e873486871a4c4ff895286770a4c9d28b18866b52a458742938526254a15bc66f0d2650f2149c2931f2a2a3a149c35f05262c542f08603078d0a4e0a7835f161e21cc19a81a712362c5c34982b7161a278c57a8293070211fc11f800f207a18e44238aee866b2c3c439800d15ea2c3c23f8524865b286c3c790690df90c960328520862f182c1b78f63226217b4362836f241e0a749cf85b7101a019a167c4e50012139c50242b992320a6648a8917242a18dc90084a1270e243c2f4875912160a9c1ae85391fce0534a518910850b0aa488f42619aca05a473b4223865e036a043c0871db1085610c821483fb07f46ba81951bcd07f60c4817f1ae5003603d800d00ca027626f84e30545003603286cb006a01ec11182610a2e2b6c27184df0d460a1428291e90c160034158837d0ade4e147d681fd1f6a42a4078809d0051003631c86cb02b247a42e5800d2562028404f87df097a2002142c49b0d96144c250850321523e543658513093612842818adb0c721a8c11485f111de2fa462d84d284c3145c24d84df1e6627ac870851304c21e82111cb2b05260c8c19288ab0f1e088c31c91c300c9098630687db0e4a30dc03690b8845b19bc914422385261e3c1c081df15dd06ce26384650c225332058c9f326ca423203dc0650a2e00d4058807b02be118427c84f71a72057c1be8c0f217206cc82a848d2752098440f407b806a01940588517045201ec2308d390367303c04290b9212a22d41c08a19299a0f5a03dc03500ca01ec0588505181e356c09e82f3023e13cc011801d095210543d480a329461734832809f05fe43344ef8bbf12de25c42be896c8163303c28b86cb0a2602c40d984611f6a34e420e90b9212a09e414c41b386fa3eb47ec809f044602ba058c6cb0a26303c0ac8d5b027a20f408f84f3016227cc5a040b1803a10745d480b10c2a26da03dc0650a2e00d43658c0f045a14140d9807b02be0b3c69c41b3827a452408f84f30046007420a85c50f5101ee11493df0366303c15c89f5059e2834978829d181230d462186190c7231249808c0d27aa07cc81282851d3e1cbc38e807b1836061463142cfa1721bac59593010c710ae63ef8ccb0702306405a422d981e144c11682b908621f7a15cc13d09e60a740fa422da9161e0c05a41b38d8e050c16691990f0235f42e2850281b30e743a583a2819f08b46ad403580ca13a427584e10a2e1b2c06783270d3a1b241be86910efa0e843df9149023e314434282b91f5a009406c92a5006a144a067c0cf00ca13a42758327104613840d98b6d130a180c2f08317157906ce06786030bc2019427484eb064e208c27084d50a0a0b3c1b981b3065a1ebc79686e50c762ab42c18974865b1784369835911020e8a0d9c6030bc21b2c33c8f970f6a1ebc3b38f2d0d7e1b9432184b3065a0c5c0d989150022210449543178cf2284418b432d951e2a941dd88e915810c5e2c189ce859f0c9c46840cf9f2a033c03284e117562dd4067806509d213ac193882309c214144c68ac5162a284c2f482ce85a7194467042a19d3a06147264299a99a1c5a099c5e90bca2c8a067c06509d6033c2c7813309d222fa099c5170922123c09940cf80ca145c27484eb054622fc35b86af074214343c8903106fa196406782a905ca094e2138308819f13ac46485a30a2e2b0c56d850d0be2094c050846b019d094e35786b70d96144c114809b0ca20c2427b82e90ac2091204dc8b52342026c1224243884626b4014423f8bd6117c2c4903d0b36226a11cc8770d9a41a47f042178aee0b520e8c61121c2405c1f087c7094a108a08cc5770afa0742032c0130232142c9d285ed0166451414e836f0d120e8c8c380650532215c00f929f145a311a0dfc2a701fe4a0209bc369239617ec10b915523f6215c036820106590466009850b0a0e149c7ca811912aa0564059898512ce11f44cd8999128625dc1bc944d1ab6265408d86a30be61a2453f9203248104660ac836f02c2188c94f93a51821045e5e88622810751043c940138026149c041899d0a0a25cc23f89b9090211f408b89bb13221f6c351856f136a48144a6857d079e130a08bc48108fa25844c186c708de217c0a486c1267a15dca51814d229e1a7449c88f30d0226bc7ca83bb1ed625345f0877906f20a9c2dd8f530685020e00985270106141411f40838026045c04185130a4e046428994210d461d649029079080a4bf424b80d5167e0cd4a5d80ff0312360a08cc491091e08e2041c527022e020c2898f3f084a1284363848108fa04da08bc013022e14145d7411780262d3404180130a4e11f423f8481091a) (ReplayFast.packedGroup 6 0x206c62c83c5113a0dec02e82d7191e10bc25785070d7e232a02ec51b1e4d005e0ab801700ba018427a873f09dd005e04c806100ba055c9c384f3002e005491b805f02a9055e02580150132016c02e8047008a005c0ab87df035602c444440998132017402d81ab0a3a146422880150146006c03083c50fd9114602380451a72017402d804b008a06ac28e846510dd006621b80190296116200cc45101320e3c21b845b0a3a18e42bb877b09aa012c022904106e6006444b88130d26244c8b488e288b7012c21b80452082012c02384cb11091146228843708b3012c02290411109114604c804b008a011c03084cb2622369a21bc09900ba016c0d5430d859a0b8a04cc045013101260c28dac8033006402483671fae193432a837d2019012600c8049008e0df4158830d0d46232a02fc0490ef9006600c80b311961cfc46e401988a20c5c0248017002a011402f8061003221ac4848833053a05540a7843711fe1164428921d11ea16ac2bd8d6f1cd51166484869313fe0c5a00cd131002a006402f9145241e0dbc14e92c711224a7c5f744518702114222ac6930c911146024804517710c5e3f987f70fe21f9418b847b0a2e3d0a21bc04b0092182c8b9443181ee33fc0aa442f9b5e06240c28d8c88471a4c90f88b0883b3a740bf8e76880b44fc7df81ff0d3e1844a02915d1186076c25284e313c9074689f8fbf03fe0c5c08d8a7f03a10ab600282ad0c610f7e2fe866486570dac42690f5223e0cac79a43c794d20f1c1ef8a8914d20fc6283841887bf106453486c71f2a29043c58a4b077e0d5c28485e10c06160c49b43c794c23d0c52543bf884a1c94306877720790e4617f87a705e5027604e84e309be22fca47851720350dc674c817f1cdd0b960f981f70c3d09ae068825a84ab1fec3eb41fd8fbe2a140fe41f183e2396c54281890721071634d81c5159e417c273848683bb0b94886850d0599076e79b81dc823b1a8c7f181df0b4e184c0ed821f07be22e445a811d2299087697280091eb102b61e38e93043a39141df83c71d2608747228cd7033606746e08ed90cd602b46ae8e0704aa05c41b84255878e3a4c10e8e45033637040568e0701ca067476c838d1daa48e413581870712095438343ab828e3f2419384f486e30e2476b43458d361af4797805884ab0b0c76b421d81d2381c09c821d1816357441480d11b820d1476a82f105ea0e4c3908ec904de3b5c12a817105710d1609c821d1816357441480d101d2381c69b83891dae07340b882c3125d0bde1208c4b18f21c9a10ecee3043a3b8428c83f0843b0bdc722804709aa019428d8edf02720d149bd80f1168a430c1b88d5d1a1e0eac0688085212a4d8c91c836902aa090c10e91d327710eae703812f005e0ff426a82f71c8a0b7469b82f105fa061c3b98a93277a3b94a5e842d283d0d161a282f71c8a011c26a80650a360eac5428e6d1aba343c7038dd907120e3476b8ed50c7a1c1437d92aa875739b466b866b032a37021a2c2f71c8a011c26a806519ae0d143358dc106e20654736437181e2504403f93c516890d1617b8e45008e1354032851b027235741d58ed706e203445428389068a03c40428b45212a4d8c8618157218a090c24c820686e30bdc722804709aa01946ae83ab06e23b5a1d5c16902e20eac73642f785ee0fc61e38e9285ef0bdc1dfc1911cd90ebe01083af18f50eae9bd8e0685ef3b8c1f88edb077e146477082f726f6381c76f8cd70cd648e49978d5d0c2a343c202842d25fa0eac1eb81592106144a202c3fd01ca048c8d5847287e30ed49bd83f1297a146477143f1a6f6381c09183bf1dbe0fc466b82f70cd635746878ee30a3238fc77043f1885a10bca088d5c815b066c0c88dc11cda48e499780ad10150f1e1e381851c890f1e0c4817f031637047368ed901e20bc404281a1103e0552000c5f100010efe28d8ee2876306ac282815702b203dc876433f8416219219bc13517650a3e30788ab051e18d2103c1a9034e01da0b7c4910ea9052e270869b0296407c3298c050d8205bc19f84e102961b04103869b203e194c602833700ca22ac1d8433f89c2052c360839709c2052c3608639091e124418b885e82df18e4247849110bd052e059814a82bb151c367414b82de028428984e1067e05742d085a30b1e246c88e8527092222ac42f811b02950cfe23f851e82df16840ae858f09c2234c0b783e51eca246c032416fa2fa057423f8bbb0e4a04e406888c88297133c0a593bf07c905762708316814302841df8599091214c42f7850d07e2149c270816f104e14145a040a181420f1c0508049002e006c022804707e21a741df859909c24c049528309067e0ac40ae87de81430efc24483f10b46028443e852687e3246c1f891e9077e1664244801b078e146498393c2878f0c9c1e343f18d3a0efc2d085a307e21ce420284e126020e3c57044058d3a1d7c1f8c3bf0d621acc48d83c7808e012437a43bf853a52021d8c6c1072e14a21d6cfdf09f90da61c0923886c701942914343868610621a6c2370fd10d0e0bb82828677414c3df413786d23eac09b410787e210bc1d88106862f011c82e430b86ce45e2141d37105060c2c52843118012453a185cb6f0eb22dea141cb6f06222e241858b8b05060c5c5c7428386760de415382bb05060d74324433b8622)) (q (ReplayFast.packedGroup 6 0x272c00689dd29822742006c9d3139a00344ec8603055619bc4e893870942272485f87b70f6a3fcc3b486a3139610d42f3400d93a2274c19589cb0e4a3d04a51923900190cae25089d08557276c4e982ab13b2052c4e742ab939602cc4ee82ab0f6e3fcc4e7869d064e1384360933d0992230c2bb83cf11ed0bae0a9842e856f076c5d2428f8bf635fc3a6424981660d0a0f2cea7084e09220e1c31d038623b20e0c6a30aa500ae0e089e100562c240f28f85151a0e040f8837911621f147f9828f16160db40e682990396077c9fd8b0485330c6c5fa83030d460bca147c02b161207c40e089e103ca3e14546837911621f0c3b4838105521a4c30c85e10cde0adc9ce835906561b6458141e580560a3c584402b83e202cc58585e10382278430181e5148600ac3db877505263e541c0811d151a2c14142c6970cbd0796141911d15fd07060f881c1161617840f28a4328c60a120f2c1f103822c2c2f08bcd151a079439141c1853207c430180b316121a4c2bf8b0305d6420c0e08a8c85d70a640f880b3161215fc50b8b0285330a641b5829905520bac546821106ee07c430c832d161602cc584869311621f0c90e8b03270614f2196c1f10c0617840f2879c85d72f3414cca4303e23e54546828f161202cc0088b0a851f07c47ca8a8d0c061a4c0e042859f2a2a320f8caf3050652a4583403b8c16123c01d41e586be25420e8c05b0a4907064a886e91485036e141815b1f2a036c557415b82b602cc5c1415b8d263e540e08359155e074452784ad02b628020e8c36d038307047ca8aaf01b60a0a0e0d20f05063e5455780db016625dc2858f95155e07048988a4f06b605641bc814f1ce207c459b838f293107065c1869312ee3e545578b810c061ba44e340db81b6056e1c0897706720de40a781591ced036e5c28a0106ee056c06d8a4f10ea1ef43e488e31706052c5b640db970a0c6c500815b0c12036c90e848716fa25dc1dc85e50b05056e108860906ee2e042f085850f3902761f0840503a2132a045c4a11f12140c28b849a80d33e5427184df00d2451403b93a506de483c34485190a0e0e7c1d1832305e205640338c270fbd01a604e84e1011613548ea829900d226e44dd894d0d2608441bb8fa313aa1f044d78741243a458c49c84ad21120d640a682b527b24e1c250850303821162034c08b09c210144b88069013a022c202815b23aa13540f286930cf214e4356894313320c3c32f89d5056e24b44ca835905090796349808b23aa0a6404e84e100d21cd43e086e7217e07949ff416f8eb2259a04ec08b03ae138c26f808b0c1605bc00d408b8116138c26f804b294e259c04584e309be012c363809d270e128419685eb090a16742488207051e10dc56d849b0a060bac1ab86a30f660d9e46d8c1686af1284854848b0a561a8c269822907c90bae8c3854505d50cb604584a1270e027427184df0096138493a806d040a0cb428b8adb0936140c8c89478865b12849c384e309be012c7c484fb232231c213cc507241d022e270808b136609e4270899b298225c213cc27909c21d644cd427989c224dc34b89bb0a12180432f894a811701a4339808b1362252413c89b9065a10a41bc8fc4865b4e1c4cc4279a11e022c03489b109be13844ae8279217a0f342d289ab0af60eec78b42798a0e2662045c06909aa022c13c89b50d260cb44ad8a6d1f3626a2196d387132d09e604580b10afa01a433984d506f2108a058c093228a2532045c4d5011627bc552408b8116265c30186930eb2197c499408b89aa27ba034c4e11302022c4c1806909c6137c26a8077016225fc2f8903d12c502c633789d508460adc4bd8577109a24a41ae8f95127d022e03484e11302138c26f84d5228a0dbc03b920f0d12145c28c897b07462754623897e80d3138c26f84e109aa0dcc13c837b06f225fc15c893f00960cb430780691fb21b2435185ed0bd6022c0ec868f01621e1a13cc9810d260dec1bc82b9127e3e14278827906b20d9c4be89830afa26f41ab440587c210121abc3570f1103562e785c701aa191a258d3b708c212a4a5144af8ad621ea218c30d2219005600a8430855b0054156409d802a027208ec0150239071600a81c486c700541b14207802a081a192c01506490a3e00a828e801b005400642cf802a0b3a10ac0150429090e00a82428137005404d423f802a08fa114c0150451048600a8120802700540094035802a00d20afc01502bd01ee00a807a80cb005403240a9802a02a2013c015004d129600a8578893f00542ca4497802a165a24ac01511bd124600a871a82570054095448d802a1232245c01511dd122600a8a7e890f005448d4485802a12d223dc0152615082600a820880c70054031446b802a14ea22fc01511990f0600a83c088b7005445a4459802a205a22bc015116500f600a803c88a300544564437802a22aa217c015113d0c5e00a845685af005444c42a3802a224a110c0150f9d055e00a8fd2822f005444640b1802a221a04cc015110501de00a888080c3005443f405f802a21f202ec01510e1016e00a87ac809700541514047802a21b2022c0150f5100a600a80288037005403b40198a7a1e5a00bc1170441005600a831700b6012c25884370162028c53d847b008a4d4402380170996006400d8061118222dc36f86d1117a) (ReplayFast.packedGroup 6 0x55c77c83f3008611cc23a80910996119491c83d71309055e0618efd01b2032477f943525fa10b421e8efb07fa055c3b1847282af010c72480d92352384a064c0431c92036437f8e128187032416780c2825f079c0f98ecd05de3ba2081c0d919de19ac13f40c380863924061804318560344a164101833a3bd206cc0431c9203640c88e7281d3146c83a40d9a6f603260218e490187061474d40a5880e088ca664079818603246b0404380863a6ca1b818b02fe3bd473982f101b1010e07482851df6010c6e282631dfa384c09783fd027202947e48fdd03560c5c06e819f1ac201e477a40a5850a010c13180a50a3d010e0218e1319de19ac1a78ceb1ce502961428efb05ba371406080a51ac204040cf8ef48203098c77e8e13025e00bc1428efb07fa0bc41c78ee9015a07cc3788773277a50d4a2c842d16b24c0a052c2851df637141318efd1c2604bc1fe819f1dea0e3c03cc0ad05e20bf4766818704a20292021c0791ce633bc0218d610cd60972021c26305be3bf41428efb07fa384c03c8e7301ce040ca1a812f005e031c0ab8761085a4bf477c80430202065c3b18ef508ea0bc430c8ee9068a0ac40fb83ff1d7e466c78041578df204061318efd050a3bec1fe8e13025e1dc426e80791ce61c0c08080e7020650d40178139032e065477a8dc505e20344822945905aa055a03cc263050a3bf4709812f005e3bec1fe82df027203c486182571ac2031c1a782dd1b8a01e40cf86f91dea1dc437782f109b607dca1a434fa47213c44314079850a3bec06382631dfa04bc01783fd05be0b746e28079033e4c8c97d8ef5085a3bdc17881f70ee6507ca2c42d59dd23bf40fc8201040a3b340568f0128b20104062840120b50a1614282d485bf48ac5a28e73032e065477a8dc501a20e045d442d5827241d2131c263059f146477f4263950a384c6778263097a07042608139105241d4068846512d2292407f828284c72d14739825d01a230aa12ec1951b89032e06582f284af035c12b8c0a83ef3ba40f781f71d7d05be032816e819707047ad40c999de032c06480bd1df63b5c6e292ef0bfa10e411383bd04ba4a2a0fbcee919de07a40f981f71d9a3b5c780930d04c50ac6709803103723ba482282df03de4b4c3ea90f6855f0abc170428b87e60fe477c83a91ded0a1628d8efe84471a6434f84f283f710448cf41d98a3230aa02ec1fb00b907566ef819b1af5073e091802f007e0fcc3b941c5930e05bc3ac899282df3e544a281cf02de268c2f084b70d6a071439182b8838b07142dc81cf125e3e544a291d5050a26820e2c1cf1f2a12dc35a894502de268c2f08603103905be0b78f95128905be5058379096e261c4c98bb112d2514c36381cf083e1b340e282b9133e08442f28819125e05bc41f822282df1a6c002832f059e1af2048c1d512e60a2c0ea897302de178c21686031f2a24f42fd81d905720ddc45891eb0f8a25ac3ae87750d12188430e827b0aee15f41b78f4d12da0ed435084330122312c5c341d99f2a24f40b785e303b24f843c981ed9e5a509a0eac1d512e21a4c337816f0bc63e5449e81ed057207649f087970f2a1da437386ab264a3cc4187892706b223b4154853d038e25aa0f6c1d512e205bc2f1837728c647ac493921d12d507662bb857d236225b20eac16f12d2259427081d50f6e1dd40f6862e82df25940b781d903aa07644b2892705aa25c4349866f0c06178c3db87b50f5e1dd43b48f2d11620dcc32f8735127a0ae415886a3023a14bc4b642d583b225944b4869b09c2218419389630aee1af416a868512d507664b981d9051702cc4b841d992e6259c4b189690d26141c23790bd12d6156453641d5a17e258a0e7c4b7134d070e300920a83630a6c14b805f06c60a6c14b805f10c20c9c34e86bd0512069c1c7849f10ca17e402c8c4480c3017c0328060812f12a40144019803226340d88019131a025c0e180a1130d070e00c898d012e26444a0898f03860ae41bb88e30f821b9c3fc892b243a43a44c441c3a916261a04bc9910032263414981c305720a2c2f8860f012e0e04a4e8fe1276607540ec92ef06d607241b641c3812e262433b8019131a25041bb85f1053a070c4c7903b09a2262a0e1c94106ee025c4c486770706238a04bc019131a025c3048607057244d44c540978bd200644c68941012e15dc2cc8589039e262c0e182b928c647e449541c38bd20e0457b949d1256072c8f792130ab5025e2f5809720060ae204bd463109a24aa00cc019130e24ac4a0809705720ddc0e18991069e0d640598fab131e3d8c1498975289a26221a7c4ad0166073a0e1c019012e0ae44a085e1069e1c8a04bc0191256025c4c789410166264499287af1e5a070a0f6c57710c1070e4a0837923aa3f044c540978c061a4c7ca8941012e0064495867507020de432f880f13220c3c1b79338836325942f6949f06de1e0c0d8850e812f15dc2be91b11315006604b898f039e0dac154921d1312177c0f6857f0031025e1b58005065e0aa404b81cd03861a744c38a850a860c241c081e12192081c24a41eda74a26442f082bb0c061fac3f7898f039e15fc41d862f0c3e06e406687a5102a0ff40f643b98a3601921b6c28b042651e21abd1632506149a196c6730cea19c4529432ba2c64a0c03242ab8b0e2b42006c9cf13a6)))) (q (q (q (ReplayFast.packedGroup 6 0x8ec050850d0d3a0b340fa936b0c320c9c352838902260f3404d414b816e0014910814a824b0a742f8903b064e04941d0414b8a1a0c9c34e914f05520c3418881dc824b17c414e832702e606bc09240b78a1a0cd205ac0b50c1a191a03ec07d064e0a7412685f1207606bc05b8487071204962af81390d3a03cc0d580e501ae0a7c08b40b7844601f40d7829d0be240ec7ca832726d61a7428686190d4a09341d08113024a052c050903d036a0b3402d805f284608ec56d849b0c7202e404dc1f7013619643288c0d061212a40f08367003e02dc0bd820d173106d609280b30027004c2914125844601f40d7829d049a044c19383a10be240ec7ca936b0166049499e8229115e471c0e481e10dea14ac078821528f1049603e8009044606bc14e824d022607d4277813d043a17c481d8f95064e4dac34e850d045204940e8830903c206d430b849d064e088c03e81af053a09340898f950be240ec00481f509de04f434e936b045204940e8830903c2471c10e80b50fbd07468d080a919fa51e2092cea70432116c1844113853a0c9c1d081af1f2a02cc08981250142144c0e88522824b0564286851103ca2e9409280590236219482c8b4e83cb19643c24113853a3e540ac81af0a1a02cc31c8a2510c2523c24e81f500b6087483e801b0a2204f408941af864e143414e807500da01c42d182210c722894a478843001212740fd84fb168101f61128223049a0c9c3609337053a0e8c2438fdd1f9201f431480df11521bd40d781e480fb0c9c14e83a3090e1a7428687e11fba4dac56d8227027201f444842279fba3f2418b946e844b0c9c14e83a3090e3f747e4814708f641d456d946e8447143419782250d3a088a112c0051ffe0c44126858f03bb0cbc002850d0d3a0aa40ee833b04a5088e154843083bb1a740ee41f7894e0eca0f3c2b7169d041e36383be818f031c08341419e7e05020e7d3a517dd06c642e87d68327040469640a5897e0292023c04705d5061e9fa83ac8307235c11f40d58bae0352099c5e1026502a633480a882ff0cb44a341778a2e0ee20b9c39b00420e72061cc79180d010602086ec817f106c2254095817e0252047c497156d02261ad8172808721743c3402181120e541cb838f0bf2451c01080dd072e02241c7839504b632647ee808f0d6a010a047d24309e22e32044c139004244ca01cc37906f6003201bc49f0d8213042b94021836205dc14481a7072a0e5c1c7827b20f2022401082b906f600dc7b1808f007245e4283892c811f2ac44fd4039926a0f1c8518930806f0084047828905720dec04481a702ee41e40d88395072e0e3c13d829d00863bac70b8ec1190e167c5e38be703de428c061873680430a741c78397072a069c1448177011e06c40448039052e081c01b80dd046e089c83c804302fe193c2fc8c5b163e060c28d851908761c7c7b18fab01464e0401086bb03c20f2c7bc841682ff451c0bf871f19ee060c31f88da830739dc0b38e1682ff4ac432b865b060247f446d818e806f08dc95890790606316c08b9147002e0ccc58f843b02fe196c35186a10a06153c2d280370326296a0bfc51b022e0c0c95883050cc61e7c26f834d1efa530c1ec41178c9a092a047c395071e4e2a01cc17705120e541c78117241e0e3c1ca8397051205dc04481170d8a069c83c851b0a32141c0ac829727ba00e48a285fb0ffe176c234864d0ca6195404783051d4e2d0415a825f0991045e0d3907902f102260d3817720f20a241ca8397071e080410383ed02fe0a7411881b11f2a060c0449355022e05e600b871f1aca05c470b411785720dec0218eeb1aca385c6e482dd190e167c01682c3025a02ec458860512721bcc3e285e10eea0b92044c38f072e069c144820102ee41e40bf839503063e5411282330462081c0bc820101ba457c0578089003e007424481cf022e061c25184df01e5073e2e5866308c60f44182418784ce045c21384a3060a3df40794183a28a3d8c32a8af882ff05dc14481a7072a03741cb838f0c9a1a8c35084270606430c91583511752451c118817982f20ae41bd8e77032a37220bcc3a50e3e067c0cb8d9c82ef0a241ca8397071e309441581cd05321a842134165829e2b4a080c1011a3e19aa0abc3a9075d036600280d9038104060808d52825f117413480d50779048e0a1935c8203040461780d1070204565fb80ae820b053c56841038cae19842664101985e03f65428b2481cf03f410340e58d36002435e40d98cb60b62064c4151571030e00181bc80f3039c0b2870680ab2ad42884017802e010c03c8e9a80870154677866b002e35840628ed7008639241c7810080ab010ca164017802e032402180550206345202ac0431c9206740f340178192005c0218e4901b2384c072802f1dd21fd40618efd0086392406c8e13024607dca1a84db0e121db200bc0c31dfa010c72480d91c260394091805507fa0fe4200828b1df63bdc7808017094a3ba408a870f0e161cf4380812f208a041426b8314825f4b5421f843d137d03260618efd0086392406c8e1301921c348d740c981863bf40ab8ef901b2384c0648eff008639243b1817f1d3605e47398d1503063bd43a580ad025e073c032817682ff3bfc0bf8efb0a3607120bfc18702fe39ca0f3c38d1de9061e02181911c9105fe23780c31dfa) (ReplayFast.packedGroup 6 0xa5e00f89b8851f007c403428b803e2b52142c01f150d09fe00f8a7484fb007c56f4279803e2f22139c01f16d109be00f8a3284d3007c5f24267803e2412131c01f14d5098600f851484bf007c598425d803e26ba12bc01f1741095600f868e84a310740c581971cc1092e00f8512818337240608f0684933a040ca8dd48193051c0644247864e53241c085f8845700bc0168d3a843704043e641cf88ca130469c41c3929e02444b741a5864a3d9409041678d1a4eda00fc01f049104be09781a482b738dc6d640458046176c0d8821f04360112025c60b0036164c0254137854e0de419e40b38d2a070a051c37105e2356a033c6350e220ee200fc0b3211e09e41238f9b241e092c9d2832b026e05641b7815b003e329c01080670482081400b82d104a9007e0ad8159003e0084115401f9afe056c1b79145039e05642fd93a50d8a094405187ab003e4d3441b8857248e01d41d1931128b2059c12aca6706b62b42128c0d707460e7c17887de849717ec1238f9b228a4e841b7829d230e312c31c8837040a007c5168c228107180c041861c848f05dc90741c38afa070a11ecf89047a089201ec03d09b213ea011c023003a1ae4022423f86360aa4350838127d1016e1c08f431e7e1a8c862817727ae09d443180850156016a11ec669056603dc22b423b833a062c72042378826037c00d422789ee1c4a112c6a30d0d088e20a8a1e84330bcc0e641c1897a0702106c2490a2105be043817282b707140ad920f0a16141c4aa415ba28a056c0e2820d0a0e0c2c0b785ed16e21b6c215815512ca03c40348756841b05bc4b341e580d2148a0b7c1c502b617b48a2903d08fe00840b786d70a4905be8a2800502b607142f68653210240f4010917902de01a44c2415b838a09e44cc9145039e1a4c7ca809302b60de47d1415b839e451400280350122194c34481c52102056c15e899483a34a0c17341cf9f2a07440e780b3241e141c56941d1816610620e7c1cf01660dbc9d2801706b60f1a0e7c0b313360fc4907418f864e05ca0a2c14f037d04a601080ac80db01d403689a5003611ac3b240c380ca406a04ac31d063e006a026c04d06360e340d48393004233dc04a8a85215a52340c7801d0cd60bdc057409586360e4c1c680351f2a005c193802103520c8c0e78c8719ee02b424683ed061e385c16482c71d82051417b820d1aca312c15c859f01862c4c304827d1b920bd43568129012905160d4848d06460c6c1c68021028a19ac11e822302b2471ca088617248e141422883c30891073e1918fab051e073c8c88222809b0e341c98021028a3e5400b831b006a0c9c187837b05722094026859f190e07948ea821306f219d410c8bd51549013600b831b006a0c9c7d58f6320f24e8c2d281d11c460b1c76382e90099088e0c782f504de2c4c15c402b9e4e114c015422187c63d945a04087828a021a03fd387084a1b1c28285f5246e41ac7ea873108ee113c7b2807f01f20f0c33283c11d52086c95842178586326401a420b856651d20fdc5f7048906be1fe8a9301fe1bca0bcc6a322d60c1a0b8c5bf04e5021e1c98081010e50441918317071a302c06b807f076205c42fe8f9505b6147a0b8c081010e302ca08832308a104366628ccd02e2005a043c323010252341c9838d004207940e78f9502f102060fd80d718260c8c086833f010219ac0d7918c81030e3404082f5031d02060408393071a3d44010801704de1c7c0438332821b02040fd820b06460e4c6098021021a0e4c1c68f51042d0866137936704e1020619183931ec6020210bc01724b2167c0b3ccc502ce29ca086c0d701d21144051801d021a2c7a105c1fb18260e4c010820b0c72520421b8203230d082e0fd802101ae0e4c1c68f5104161294248833f093627ac04085ad002d02060fd8c1301ae0e4c7d580811906028a040c39300421b140fd8fab0102028a0fdc39303f6005a106c3931896517425293a083f70e341c9835103f60c8c01081cf0e3e09820fdc02103c907de0ac932f010a3d0407c815483cb084c12385c305ed07762c38baa83a30fa49388508831b06349e941c9950a1f7a0dac6f713ee09520d7c5d50b961224231417b81a613c485c414b858600d2092c0eb08ce2162015c7ed0055044e6948d4103023552079d3df078a102c28f404b8096517205cc01d00461a8c29f40b782ee13ea050c0cd018a35a204dc0a101362eaa050c0b701422eba05bcba506de3e540598fab157a3d8c06d8bad05260de4a268ba68143261404d8bab0c0617841e984b881372d04a548ba480fb01ec2924035925a00d40e2405b891a1ec201ac05b124e24a401a807d0cde1f443ea8505124a42fc3db87b51fe61da404d893512561284461893313de4fe44fe890d09ae11c4472409b806a01f449389290a0a249485f87b70efe24ac25088c3090a24cc475893080fb249c49c81c5298224aa01ac03500b7249c7a1892a806b0f1c0598939038a141401a8929124a146449588d510c2085c498401392c202444dc400d816e01f415c80131f2a02dc03e800d02964dac0598a21024a289c4e085e50881004e02d80b3090e004a02dc0b7053a0c9c34e85f100fa40ec11281af0012283c275805b01e6157a02dc14b044a06bc05b807d053a17c481d8f950012283c02f80b900b618e424d8adb207a)) (q (ReplayFast.packedGroup 6 0xc4c39b870100060112027ce8b1d1a37ec394842122cd00ce027829b051200ac0138387002e008404887df015e00740878d13006502467ad82fd006604c42b48c2106261cdc3808003008a380c31e8e64808b06ec8b3800b24fe3812019cdfb1cc200cc745402b870e0084022862302c200ac0e4404f870e3092022c74b070e00840278b77008a0df462d404f950a1d2c022c0211a7100ae13292b0804f0e2c0108e9906e206243a58dc2804700241c98fc91fba21e4072401f8152009c09c81ab01a2007c0118090803f0d0c00f802705e23f247ee8139062e22a4542933d009e0b945d283450055007e01381390356034404a801f0491009e0228093003e013c1068661015212a401382611f9200840918443088e0854332846516850116049804f041a098420f80ef004203442fe8119008903d69418b1e81df0714054802302e6304c66c40a987120e4c05481ab027203bc07a8bf3009d03d65d293f5168503be05481ab027203241c9838902f102a61c480d70152007c07e80f4815301ac07780a9023d03be03583890256042c077804f164904ae068812b0cb6013c3e6412b81ae0e4c1c48365003230bc6cc804e81eb007c0e28193033e124a054c0f505ca2e92011c20d009e194c330865b04c2107c0118027004202a406b81228153007c106804f0ca6198432d879f04c2107ca1280a88247085467341198b9e1984335838919cd011632d86610ca6176c32382a30089045602786610cb6194c00f8d5b06760d0a070c64b1ced0206040826b0a360dac1ab4081802e19ac1ac808102c202041ac80e1022a0214075815507322f347b94115810a03ac1ac817b02a9038604280eb10b50206070866b01024dec0c88d4e81030344135802526f60084070803f005a05a4080851b010239bc73e8d0f015a39fc09a81f307fa42bc126811482230d540574081827e0c6c04040e1950a19ac070937b1a8e05a471740e1950a19ac56b808501d605549be80e1217103ce0688353015d03b634e81170606039419d40dd8042094437588048153140c054932c819b3a64757854d1d65032604a802500122fea04ad161004b06a4066805f03c61a9407685191f2a037400c80250a3a008404a80ad1de6388409680f3196203241028ed11d8a06b41568b3a81e7025428c8ef3004a3884096802f0a3a3c8c2748f2b1e3a08845d58501030e07dc0d940cd81ba009428c851d004202540a384f30a9610542068cb1015a3c8c7798e211e3a1a0c0f980cc81db03740108147090e07d427940dd89be081c03484e11f2a06a428c802101ba0564080824881bf067c6d240dda70e3e2411e901b2322325c12a40cd825a3caa05fc205036d02561d5851903520e4c0ed804d012a137c0128f95163e26fc46d941102b203e483540b381be03740688ad88087128439281071e7e1a8c04285eb04aa010a058c0650349029611d82a08127394c0c88e80812302446d081971b8d02460cf81951ce9015600c911d00a9020e114930507ad015634d8005229e0c84154875900120c3402a8d1e80af24f400c8083038a015c04984e10d360c9402686bc810707140bb80191e86250a02bc93d0106252c00c894301622524349866f038a4e1c02d80570a7250f2041c943038a24f42f8810680c71a8400286c705b1015e1778063006a0d6404180b1055230943498057047e0ae44ab86d9038e0972041c063006a0d640418091184a48740dc828112b1020e04186a505de186423681ed0f5d020e1778063127624fc85f87b70f6a1dd400c86930c061da43ee87d90cde04641168fa927c20bec355406380c6020c1ae8aa5014a24ec04880a700310296041835d00c62a9449e81c522320062041c0b1054e018c14f91d50572255c3e087410c820acc14c87db059d018e2aa805701060d742f0867506b20294031830f02e5018e3d180b3049e09ec15c821300c5029633a86be810719d41b986be80c71e8c0e582710c2a24f202bc29f00c6015c7ca80b080c719cc1584057838a15f414782c90d26018c1bc88391f463ec44078083084607cc3e183f3019a04d44728057054e1d3c29683a725f1018e19c86930b6a177c177825d243a00d41bc8fa30f821d0400c9089270e0b3a02ec3a10d821af4209901880a33bac6e181991c8d009601280d101ae037c0378f590a321e049bd84fd00a1009609f825b024613a401281111eee4d5c095836b055d01465a08ea9017e0a4a012c25b0246017c09f8f7f0652096c09185191eee009428e84e900be04fc7bf80ed00a203cc3c0821b02ae082402e80630d3202941db87ed12b5055e1628cb11a3e1942028c78108a6307c02886510791048e12d85190a3a048c0ab845305271fb414941578436096c09185190a3a055c180896482af101c0ab83e707c621ec68d8853141218443d543019a361192162c7ed12b9086e0ec937b05e6086a156c2bb058a021c77941db810e0132029c2c300a501260cd8048814f02740ed40978d8e025c156401f803e029a009c01f00250bde00f8b4c85eb007c5d742ef803e34c2175c01f17f90b9e00f85ac85cb007c45742df803e167a16dc01f0d69013e00f804e85ab007c5d842cf803e4f62166c01f164d0b2600f8802858f007c48042bd803e2fe215bc01f13390ace00f89908563007c4c1429f803e26d214cc01f12e5) (ReplayFast.packedGroup 6 0x337204ec0990cb64a0c3638c790482312c27f87510a360ba4086812300ed026604e85028117004403ec07d118e098a03ec36106b60a2a02dc011034e06a40128021010e0d6499e86c100b6146c04c850300fa004404380250d824cf40d381a900420d6404d82e70d36132435e891d0c9e19ac370407d86b20904102808f0135016e008835901e9016606b86170022140c32d86c70942194c3cf846f00420b9c05681410c36354452b4045802609f2005c6c703a2016417282d50ca6196c254805b27ea004403e87df276e0cec5df8045001501f633581150f350166363801100b219ac2e840599b1600440e887df013e000c1b1851700b201f425882f680b3145c02c84a10982022c28182fd045e2efc2e6861722e6037202dc2d5168500d651b80ff1539004e16d8011002600d451e8a65029e0de452487db14de1a5c3038fc10c6612aa01ac2db0cf600d456582a706f2192434b81e7179d00d60098011220e016c3d787b91e5a1c5455087db1e7e2a940a687190069016e0a791070f5e1ee47a9871521fa062c01ad0db0505004e16d801114ba441c3d78f53157e053c09b401180ae00d41538011001a004c058867b06ba016c4cd40b1856e004e00880130032071403480b08027004400981c4813b13f404cc43b18f1004e00680190452004a02dc37908a9004e351802100d206a40d39205021600dc02f8865081203941f24011838a004c04c803500324e1c02b80110572016c0934013803202642508057006a0a9c0e2938700260de404e94a300b60a7c0a682b90e923da204cc2b7006a015c1ae8c670f5e3cb43db877500220ae42f0801907020de43018fc1023a265a014c61501721a8c26484cd07aa0f6c08d8099025600a410f8c02825702649d684990156006a02cc0071f11010e30c8058806f010c01b406780ce00da011c619004502ce0598036816302c401b41278c32070a025c04b006d048e30c8574824352a401b40b5816a00da006c00d006d004e30c8012807700ec01b408b811600da083c107006d046611c8036821f060c01b4031806200da085c121006d041643b80368003000401b40fd8c324f92077c6190aad03b61988036801f003c01b40e583ae00da06ec6190975036e30c840281a7117c01b40cd8f0600da065c753006d030e30c93b0817b1c9401b40bba74200da05bc483006d02a62c98036812b164401b40938c1a00da048c60b006d02262f8803680ff17ac01b407b88f200da03bc6190b4901b623f803680c318d401b405f8c7200da02ec4a9016d01260ce8048808b05dc175403780ba017c2c3803712fe1d6452a8045029e0d8409b82830f7a4e1c3dd86e303e1017e01b80da80bb00dc5ba4059864e1a74363805d0702082c01281a90042218435e8247267a20dc5a285030c2e31c201bc03700b20ce40ee405980da016202ec32700661a741c083a101da0a3414881df00c2017c02e406d806e006401b806d14260de4022867906be053c2d891d50f822e52036c05904220ce41bd8037008a213c00c4059806e0772029c50500fe12ba01bc06d00a6011403b8f9509c20c9ca64886105be1a142bb8059270e234c8be807b02660d8c1e784090806046c0c7815d035200dc1c087b70f5e161c3d08ff31ea605343cc85b3146101660298f9514ce266456880ff00b101ee27094c90d0a0c9c0a4886111a60d8c2018e1880ef3e5403682df0556142434980450cf20de432482a70a6624d2036c0450eb226645e68ad114222bb450e403380660e8a02cc327008a138457d836310c2016408d81a103521024044849f029a1e840824053838a501c0a780450cf2014c511821106ea1ff2029c1c5029e01141af91d517e20de434b86070b62510a027c06d046d01161348279058e099c2c38339057a1d649c3828504be0de41398f3f00b60534137829705be095c09b8211037e03fc3a28743034206240d18f910ece1ccc1b1825905961354107876a8067000c0b9403180060372015c0f101f22fb418185f923f9009e03d82f4803b1384061400789c20192001c0070e960084651800280170c941a1400380420e2c00182010016001c0f5801d005608cc09785270389007600e80d3027a4edc5b1808f09be0d0a003c0270042001c0058387002e00ac1c58a85042e37ea003c189004e00846db813105ba002c001820100560e1c00b829b04621dbc69782fd1b7a07a40188dcf178a374c0198d83058621a4029800709ae3e7a019cc3d05e613140654031804e000c00582fd1b7a07a41188d2f00421dbc14e8db7026200ac1c380170062360c16180070e6e0b74434831907ea0fbc3528dd723363732018c003046234bc01680210ede009c6db8131187a0b74005802b07220bf46e98dbd07e607a4490400b8702008469c80d3019d000e1be802b004e0e1c00b802100661d2c022800b1c823a2c0938031058207bc18987370e02000c0de91670a6e3a3402788fd0319013e3a580211b6e0b7402780bb08ce3562027c29d004e0e2c01086f307da01dc0a18eaf019a0fcc2018eaa801700cc00580eb1076043a005c04500661d2c0158027070e005c0108131009e0b040f783130e6e000c0dd800b0e0e0632027ce43030236e2022c0330e9600ac0138387002e0e2c010883b05fa3d6c610804f026201146dc8e03017a0b0c39540458582))) (q (q (ReplayFast.packedGroup 6 0x1b1c33086570d92007c009801900ae01340128007004e13241e78967118600bc63e837500520ae2017c6c7032e33cc66d899713361a9c7d840278d9200640008663009a00941c482e3150a040a00fcca300260d8c00f809f0fbe009c015c37d0001009e09e800503820bfc3df401f8b9219ac009802702ee1e6c00f801302ee0792013c01f0cd6004c1928bbf00d1007e00f80239f2a000200fc01f0cd61e6c5e68018803f356c0098065000a059c17f82508027007c009820d1b95004e00f8d5b0026140c250815f0002000c10c4013803e356c0098a85056a10945a14013950a107c0af80010eb2047c00c922b00d6185c130879a80134ac409e90b9229242a40788d5724724d542608013299604f48a484c110ce070425e90c31e7a3d6c10e8f3d00121a2c0538255021e01a406e8ce08027173c2ec90e701aa118a008c3630962303c067400386d6000a005d1f107020aa41298c24800f0154000400386ca0006003800100060e2416d8016800f00040018389002e000c00083890042002c009923902b2004400384f90a0a05dca088c4b08d20b9a003c00300020e24008800b291a26fc00081a90016001c0ac40138002000c0058159002607dc01083890352008c003c8db0c2e001a011d12b04824e340b8401380020084005800102b21414a088177000613e4008948d238e21741c481a70426032c013810c8007002c000948d0022021c9eb91c702b2217401080030192004c27c8023035214140bb94110056046410993b9005e4bf4018932f10c616a406d803a8063310c89492e3198a00c41fd819f189a374c6e88dd71b8602b416e86a7151500be12681a9034e00842268717265e302441a820707da02b402880a103e603ec11590ae805750440d481a701920d64010948d010e053491c802b00720104018856716a22ae40be844d0996127c01785650b1a00d4183817f059a0bdc1528fe680830754020856708990106662805e805748e4a0881a9034e0324010948d010e0c0c22692fd188600e4018886503c60b747758f091e0e030470b812d035d008e005800110ba004c13080410dba17f47ee8011010e008c308802b0361008e00080030026098402080110016217436e8fdd1f9205648e393d7010e48e401188a9274d008e0668fc908ca131c2e7861107be008c1a14041801600040098fc91fba056427b800301924f5c02288a90081011600580010006004c13085fd01920044043885d008a2d140788c5b036a473c1a28342808b002c00080131f92056427b800301924f5c020c8cf168500ee66f819d006320c402f402f811200ec02540138002002c8e3815903ee369c5a280f10942115a003c0f909f5000e02d8001800e002c42e802f00060004008801316ed009e62582410ea249b2009c0010016471c084807128ca0492000c0010026009c003835900020dcc00880310089009e0248027008200440c48d2f02d6360a024c0270082002c0088863009206146994049800e0dcc000835900220114009803184fe05141414007900a002c43180a48003009c0208011000205dca174001804e0004020800b0022001c0ac832509d604f4035885d0a4a02940678d3909f2000c109826d19c21d4407e40078022002c0ac80410002009c9eb832510ba149427b803119c20124003865108c200540428d388093004400581590082000401393d7064a00c467082230a4a13dc42e84f30d460124a65886301ee0294269838501de0c22024c0e3100a34e400d80f102da081410a81fb04a900c6005828900060d02013d273001500060138031001621740ac91c727ae4244000808901e206c40488041042a091402483a105f2023402c836308c2089480d883702ee017a02cc00d068501260188747064e04ec10192470d46128417686310a8a017c13b80d30899009e01880890082002c42e801100923dcc1c2811900b20634030816b004e044a030c02702b5016604290a9016e02ba024c031001621741d08d39011204bc08280bb012642a2020c00b10ba00be3358c5b1a71009e024818b033e3612005c0270082002c106807c804f009c187804101460942013c0411946010403e803300b208d40bb866b0aba07f40058371015a07cc096802700fa00440bb804100ca458c3e582dd005e002c02c824b039e10b42228035277a053c1fb8e7880b300440208bbf00823d6c6ad404180b2005c02083890087010c6d281971b91010e0ca819f1ced0106020807d0042010c2e185cb0d8e019c030826100f62d3a021c04100b2005c06880890712046405a40418022021c03e80d103b2022c04c866b0d82068402c8017071204a404083a5147e0a540cb819d026a37b46a78e2f005e031409c80e90356127c4f483fd008239a40ff840f23a60784432808f1cf2010c73d82f502ea20ba04cc64f0cae1af2045c059002e0e240458d8f0cd5022e02c801707120344008808b035609ac09c867f0749022e02c8017025200841c4807d01a2076400880870a36069c94180a1074a28fc4f4829505a2065c09a83fd1bda353c01780411cd203bc2078e7b018e39e203ec2490202004202dc16f0021016602c805b02420b6a02dc2e7002101660088059001601f202cc01f002206a4010835900b6022c36382290132194c32d84a909421e7c10a809d0c2e19ac27f80590a36) (ReplayFast.packedGroup 5 0x42540358085108a425c8c68010801f00140048007108a0c9484a806b010a425c8c6800f0023471c00c93d72996000404b80eb1afa3382007c00512ca001c1a38005001221141929095212e4634363800f09ee4b241698c0e801f001c0028009007a42a2004cd39000e11841b14005802a002400e800700224dec009800502ee005c32d8f40800b003c0048015003a00440d48007168a008491c8053084a131c50487170c22001406180770075001600281db0bf1005e0048015003a00440d3842502ee01742448f410cd2503200ac6150012003c0038425002a01bc039807508fa26dc38b8865229209d4192802106d200ea00ac615000e00547a0803d095200040aa823f057d0056003817704ea02ac1c0848d002a2d14073401580ca11840524009803a001c21287591e864314000817702a605440b18255001218543c682430a924e62004c00106fa05dc004923903b6081c1a481d3022d002603280a500122012007c0bd001e01b4003801d020e00dc2e3807f002a0c9491c80b3003e008402f8847002e4ee41bf8082803f01b400a81a70649005600e8037001e01b400a854b028e149200ac0bd000e007401b8c0f21721b1c036800f010a13dc083807f1786095400a82650a3220f4052401580be03b42b183dd002a18c200ec007004600147ff802709d213ac0148001003a05dc0128f65008d0076212801f003a009c35886af0d8e13ac01480010f7e149427b865106960292014c0272592007c3638029044e1492014c02702ee0b5c7a086691349009e00f8362804b12042448ab9017d007e7ca80010eb2001c5a2800726f647c41c4909e8037056400340178152025400d4013804e00aa003c01f005200040168007150a009a003c01f005a0e241c680290002008400981a7004a06440ca80071b2a02b472380170cd6351c0b485af003203646f2402d8052007c01281970322001c00980430cd6393400082bb00422a140568d651c2e0e940268eeb03e601e2014c37d1ea1009601280e10052009406f8e7680532a14012801f00520a1c00040299fb203ca012c01f07120e3401080130352069c01280070052197473f8e6f015a00bc28f8035150a38bc01f819b1b4a19ac0188d4f000200b4062804f066e3a0a01ac0171cde0b8c6f68b1f029500be014865b0c9a00bc32e801f07120e3400981a9000e00c400082e30d46020400c403186fe0442017c0071b4a066c0b68e2e805300ac00f8027000a001c333801e804f0e240e640079916363c00386c90002007c00986c70cc6198432b86c90c9e00940d381a9071a0e2435e82e102ca3464672809b0d4e132448e8d22800f)) (q (ReplayFast.packedGroup 2 0x3e5400082bb0012003400393d7168a0014997800f28224cac18d86a106060fac604937b13ae04a40fc8051040e07cc07d83ed06261cec47c8d651a5e06646a3400f800241ac32d932a80130024006c759004500260078009000a001c84a8845064a0034607400f80120014003884521520c9400784f1000a) (q (ReplayFast.packedGroup 1 0x1400181cd027e0c6c0318a8500021a74005400180020d0a002c003063600ca000c0011f2a006a000cf95000a0004003800906360e249bd8c98800b) (ReplayFast.packedGroup 0 0x8c5e6801b0046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28603 : (runProg 6 (evenMask 217) (s28603,get4 s28603 0) p28603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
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
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h46 h47 h63 h64 h78 h79 h86 h91 h96 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u111 := (R u47 Z2401 47)
  have u48 := (R u63 (R u47 (R u15 Z2411 15) 47) 63)
  have u45 := (R u63 (R u47 (R u15 Z2417 15) 47) 63)
  have u43 := (R u63 (R u47 (R u15 Z2420 15) 47) 63)
  have u39 := (R u63 (R u47 (R u15 Z2421 15) 47) 63)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s28603 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4039 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1008 68),(R (R Z5269 u45 45) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1838 4),Z5858,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2807 53),Z7093,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4514 u39 39) u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5409,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2065,Z6270,Z2065,Z2065⟩,⟨(R u57 Z2956 57),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z461,Z4713,Z461,Z461⟩,⟨(R u91 Z1387 91),(R (R Z5665 u48 48) u106 106),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2346,Z6634,Z2346,Z2346⟩,⟨Z3413,(R (R Z7768 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4865 u78 78) u106 106),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5764 u45 45) u106 106),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2678,(R Z6897 u46 46),Z2678,Z2678⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4226 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R Z5292 u48 48),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z6006,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2883 u64 64),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u86 Z270 86),(R (R Z4561 u48 48) u106 106),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u96 Z1226 96),(R (R Z5535 u39 39) u48 48),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u121 Z2121 121),(R (R Z6346 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7462,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z546,(R Z4781 u78 78),Z546,Z546⟩,⟨(R u91 Z1424 91),Z5693,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2502 u111 111),(R (R Z6710 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3489,Z7835,Z3489,Z3489⟩⟩,⟨⟨Z758,(R (R Z4884 u48 48) u78 78),Z758,Z758⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5784 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2709,(R Z6928 u46 46),Z2709,Z2709⟩,Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4286 u48 48),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1123 86),Z5337,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1964,Z6110,Z1964,Z1964⟩,⟨(R u57 Z2920 57),(R (R Z7201 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4608 u43 43),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,(R Z5553 u43 43),Z1299,Z1299⟩,⟨Z2224,Z6442,Z2224,Z2224⟩,⟨(R Z3103 u128 128),(R (R Z7538 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4817 u43 43) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1472 u61 61),(R (R (R Z5717 u39 39) u43 43) u45 45),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2597,Z6755,Z2597,Z2597⟩,Z3591⟩,⟨⟨(R u86 Z897 86),(R Z5201 u48 48),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1744,(R Z5805 u43 43),Z1744,Z1744⟩,⟨(R u117 Z2738 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4402,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1161,(R Z5387 u43 43),Z1161,Z1161⟩,⟨Z2022,Z6190,Z2022,Z2022⟩,⟨(R u121 Z2940 121),(R (R Z7306 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4652 u48 48),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1336,Z5572,Z1336,Z1336⟩,⟨Z2274,Z6526,Z2274,Z2274⟩,⟨Z3209,(R (R Z7681 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z654,(R Z4847 u78 78),Z654,Z654⟩,⟨Z1519,(R Z5741 u39 39),Z1519,Z1519⟩,⟨Z2646,(R (R Z6847 u64 64) u128 128),Z2646,Z2646⟩,Z3690⟩,⟨⟨Z966,(R Z5248 u106 106),Z966,Z966⟩,⟨Z1808,(R Z5830 u45 45),Z1808,Z1808⟩,⟨(R u53 Z2755 53),Z7047,(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4190,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R Z5274 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1854 68),Z5866,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u63 (R u53 Z2821 53) 63),Z7119,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4524 u39 39) u45 45),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 (R u86 Z1210 86) 96),Z5415,(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨Z2070,(R (R Z6290 u64 64) u128 128),Z2070,Z2070⟩,⟨(R u121 Z2977 121),Z7401,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4724,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1391 91),(R Z5669 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2382,(R (R Z6652 u64 64) u128 128),Z2382,Z2382⟩,⟨Z3422,(R (R Z7790 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R (R Z4870 u43 43) u78 78),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u96 Z1635 96),(R (R Z5769 u48 48) u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2693,Z6906,Z2693,Z2693⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4235,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1107 86),Z5298,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u117 Z1914 117),(R (R Z6026 u64 64) u128 128),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2897,Z7177,Z2897,Z2897⟩⟩,⟨⟨Z311,(R Z4566 u106 106),Z311,Z311⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5539 u39 39),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u121 Z2128 121),Z6358,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3073 u64 64),Z7472,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4789 u78 78) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1429 91),Z5698,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2506 u128 128),Z6722,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3505,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u96 Z804 96),(R Z4889 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u65 Z1689 65),(R (R Z5791 u43 43) u45 45),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2715,Z6935,Z2715,Z2715⟩,Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4298,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1127 86),(R (R Z5366 u39 39) u48 48),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1971,Z6126,Z1971,Z1971⟩,⟨(R u57 Z2928 57),(R (R Z7256 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4614 u43 43),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1307,(R Z5557 u43 43),Z1307,Z1307⟩,⟨(R Z2236 u111 111),Z6462,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7577 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4822 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1481,(R (R Z5721 u39 39) u43 43),Z1481,Z1481⟩,⟨Z2604,Z6764,Z2604,Z2604⟩,Z3596⟩,⟨⟨Z914,Z5223,Z914,Z914⟩,⟨(R Z1762 u106 106),(R Z5812 u43 43),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2742 117),(R (R Z7008 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4414,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1169,(R Z5394 u45 45),Z1169,Z1169⟩,⟨(R Z2027 u111 111),(R Z6218 u46 46),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u121 Z2944 121),(R (R Z7331 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4666 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1340,Z5577,Z1340,Z1340⟩,⟨Z2285,(R Z6554 u46 46),Z2285,Z2285⟩,⟨Z3341,(R (R Z7696 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨Z660,(R (R (R Z4852 u39 39) u48 48) u78 78),Z660,Z660⟩,⟨(R u86 Z1535 86),(R Z5748 u39 39),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2658,(R (R Z6873 u64 64) u128 128),Z2658,Z2658⟩,Z3710⟩,⟨⟨(R u4 Z978 4),Z5253,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1816,(R Z5838 u48 48),Z1816,Z1816⟩,⟨(R u53 Z2761 53),Z7058,(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z4012 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4211 u39 39),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R Z5279 u43 43),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),Z5962,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2844 117),Z7135,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z228,(R Z4541 u39 39),Z228,Z228⟩,⟨(R u96 Z1216 96),(R Z5525 u48 48),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2076,Z6302,Z2076,Z2076⟩,⟨Z2999,Z7428,Z2999,Z2999⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4773 u39 39) u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1410,(R Z5674 u43 43),Z1410,Z1410⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z6670 u64 64) u128 128),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3430,Z7803,Z3430,Z3430⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R (R Z4874 u43 43) u78 78),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R u96 Z1643 96),(R Z5774 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2698,Z6912,Z2698,Z2698⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4246,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1114 86),Z5303,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z1945 u46 46),Z6054,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2907 u128 128),Z7190,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4579 u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5544 u48 48) u106 106),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2151,Z6382,Z2151,Z2151⟩,⟨Z3092,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z563 4),(R Z4793 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1435,Z5703,Z1435,Z1435⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6732,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3563⟩,⟨⟨(R u65 Z843 65),(R Z4894 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R (R Z5796 u43 43) u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),Z6940,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4308,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1135,(R (R Z5375 u48 48) u106 106),Z1135,Z1135⟩,⟨Z1975,Z6150,Z1975,Z1975⟩,⟨(R u121 Z2932 121),(R (R Z7282 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4628 u45 45),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1325,(R Z5562 u45 45),Z1325,Z1325⟩,⟨(R Z2240 u111 111),(R Z6478 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z7629 u46 46) u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z644,(R (R Z4839 u78 78) u106 106),Z644,Z644⟩,⟨Z1496,(R (R Z5727 u39 39) u45 45),Z1496,Z1496⟩,⟨Z2609,Z6781,Z2609,Z2609⟩,Z3635⟩,⟨⟨(R Z941 u27 27),(R Z5227 u45 45),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R Z1787 u39 39) u43 43),(R (R Z5819 u45 45) u48 48),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R u117 Z2747 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,(R Z3985 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4474 u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,(R Z5399 u48 48),Z1177,Z1177⟩,⟨Z2046,Z6238,Z2046,Z2046⟩,⟨(R u57 Z2948 57),Z7353,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4683,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1373 91),Z5582,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2291 u106 106),Z6578,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3355,(R (R Z7726 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z669,(R (R Z4856 u39 39) u78 78),Z669,Z669⟩,⟨(R u86 Z1544 86),(R (R Z5755 u43 43) u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2662,Z6884,Z2662,Z2662⟩,Z3727⟩,⟨⟨(R u4 Z986 4),(R (R Z5259 u39 39) u43 43),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1825 4),(R Z5843 u48 48),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z7071,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩,(R (R Z4016 u43 43) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4219 u43 43),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5286 u45 45),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨Z2859,(R Z7148 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R Z254 u22 22),(R Z4546 u39 39),(R Z254 u22 22),(R Z254 u22 22)⟩,⟨(R u86 Z1221 86),Z5529,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2080,Z6326,Z2080,Z2080⟩,⟨(R u121 Z3027 121),(R (R Z7443 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z523,(R (R Z4777 u48 48) u78 78),Z523,Z523⟩,⟨(R Z1420 u32 32),(R Z5678 u43 43),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2493,(R (R Z6688 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3470,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z4879 u45 45) u78 78),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u96 Z1653 96),(R Z5779 u106 106),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2703,Z6920,Z2703,Z2703⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4270 u39 39),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1119 86),(R Z5330 u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1954,(R Z6086 u46 46),Z1954,Z1954⟩,⟨(R Z2911 u128 128),Z7194,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z334,(R (R Z4594 u43 43) u48 48),Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5548 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2161 u46 46),Z6406,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3099 u128 128),Z7513,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4797 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1447,(R (R (R Z5710 u39 39) u48 48) u106 106),Z1447,Z1447⟩,⟨Z2576,(R Z6744 u46 46),Z2576,Z2576⟩,Z3583⟩,⟨⟨Z864,(R Z4899 u78 78),Z864,Z864⟩,⟨Z1726,(R (R Z5800 u43 43) u48 48),Z1726,Z1726⟩,⟨(R u53 Z2729 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4386 u43 43),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1153,(R Z5380 u106 106),Z1153,Z1153⟩,⟨Z2009,(R (R Z6168 u64 64) u128 128),Z2009,Z2009⟩,⟨(R u121 Z2936 121),Z7296,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4640 u45 45),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1329,(R Z5567 u48 48),Z1329,Z1329⟩,⟨Z2258,Z6494,Z2258,Z2258⟩,⟨Z3204,(R (R Z7659 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4843 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1500,(R (R Z5732 u39 39) u48 48),Z1500,Z1500⟩,⟨Z2634,(R (R Z6792 u64 64) u128 128),Z2634,Z2634⟩,Z3649⟩,⟨⟨(R u91 Z954 91),Z5231,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1799,(R Z5824 u45 45),Z1799,Z1799⟩,⟨(R u117 Z2751 117),Z7037,(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z3993 u78 78)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4494,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1181,Z5404,Z1181,Z1181⟩,⟨Z2059,Z6254,Z2059,Z2059⟩,⟨(R u57 Z2952 57),(R (R Z7376 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4698,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1379 91),(R Z5658 u39 39),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2330,Z6606,Z2330,Z2330⟩,⟨Z3375,(R (R Z7753 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z706 15),(R (R (R Z4861 u48 48) u78 78) u106 106),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5759 u43 43) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2667,Z6891,Z2667,Z2667⟩,Z3775⟩,⟨⟨(R u68 Z999 68),(R Z5264 u39 39),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1833 4),(R Z5848 u48 48),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2787 117),Z7077,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4026 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4041 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1010 68),(R (R Z5270 u48 48) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1848 68),Z5860,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u63 (R u53 Z2808 53) 63),(R (R Z7094 u64 64) u128 128),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4518 u39 39) u43 43),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1207 u32 32),Z5410,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2066,Z6274,Z2066,Z2066⟩,⟨(R u121 Z2973 121),(R (R Z7397 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z462,Z4714,Z462,Z462⟩,⟨(R u91 Z1388 91),(R Z5666 u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2347 u111 111),(R Z6638 u46 46),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3415,(R Z7772 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4866 u78 78) u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u91 Z1590 91),(R (R Z5765 u45 45) u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2679,(R (R Z6900 u64 64) u128 128),Z2679,Z2679⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4230,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R Z5294 u48 48),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z6010,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2884 u64 64),(R (R Z7172 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4562 u48 48) u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1228 96),(R Z5536 u39 39),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 Z2123 121),(R (R Z6348 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7466,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4782 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5694,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z6712 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3491,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4885 u48 48) u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5786 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2710,Z6930,Z2710,Z2710⟩,Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4288 u48 48),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1124 86),(R Z5353 u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1965,Z6114,Z1965,Z1965⟩,⟨(R u57 Z2921 57),(R (R Z7214 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4609 u43 43),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,(R Z5554 u43 43),Z1300,Z1300⟩,⟨Z2225,(R (R Z6446 u64 64) u128 128),Z2225,Z2225⟩,⟨(R Z3104 u128 128),Z7544,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4818 u45 45) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1473 u61 61),(R (R (R Z5718 u39 39) u43 43) u48 48),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2600,Z6758,Z2600,Z2600⟩,Z3593⟩,⟨⟨(R u86 Z901 86),Z5203,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1750,(R Z5807 u43 43),Z1750,Z1750⟩,⟨(R u117 Z2739 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4404,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1162,(R Z5388 u43 43),Z1162,Z1162⟩,⟨(R Z2024 u111 111),Z6206,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2941 121),Z7309,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z384,(R Z4654 u48 48),Z384,Z384⟩,⟨Z1337,Z5573,Z1337,Z1337⟩,⟨Z2275,(R (R Z6530 u64 64) u128 128),Z2275,Z2275⟩,⟨(R u63 (R u47 Z3231 47) 63),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨Z655,(R (R (R Z4849 u39 39) u78 78) u106 106),Z655,Z655⟩,⟨(R u96 Z1527 96),(R Z5744 u39 39),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2647,(R Z6852 u46 46),Z2647,Z2647⟩,Z3691⟩,⟨⟨Z970,(R Z5249 u43 43),Z970,Z970⟩,⟨Z1813,(R Z5832 u45 45),Z1813,Z1813⟩,⟨(R u53 Z2756 53),(R Z7049 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R Z4006 u39 39) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4198,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R Z5275 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1857 68),Z5869,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2833 117),Z7123,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4526 u39 39) u48 48),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u86 Z1212 86),(R Z5521 u39 39),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2071,(R (R Z6292 u64 64) u128 128),Z2071,Z2071⟩,⟨(R u121 Z2979 121),(R (R Z7410 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4768 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1392 91),(R Z5670 u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2388,Z6654,Z2388,Z2388⟩,⟨Z3424,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R (R Z4871 u43 43) u78 78),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨(R u96 Z1637 96),(R (R Z5770 u48 48) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2694,Z6907,Z2694,Z2694⟩,Z3789⟩⟩,⟨⟨⟨Z35,Z4238,Z35,Z35⟩,⟨(R u86 Z1108 86),Z5299,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u117 Z1917 117),Z6034,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2901,Z7178,Z2901,Z2901⟩⟩,⟨⟨Z317,(R Z4570 u106 106),Z317,Z317⟩,⟨(R u121 Z1268 121),(R Z5540 u39 39),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2138,Z6362,Z2138,Z2138⟩,⟨(R Z3074 u64 64),(R (R Z7473 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4790 u43 43) u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1431 96),Z5699,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6725,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3540⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4890 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5792 u43 43) u45 45),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2716,Z6936,Z2716,Z2716⟩,Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4302,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1128 86),(R Z5370 u39 39),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1972,Z6130,Z1972,Z1972⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7261 u46 46),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4616 u43 43),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1311,(R (R Z5559 u45 45) u48 48),Z1311,Z1311⟩,⟨(R Z2237 u111 111),Z6466,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3158,(R (R Z7587 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z595,(R Z4823 u78 78),Z595,Z595⟩,⟨Z1485,(R (R Z5722 u39 39) u43 43),Z1485,Z1485⟩,⟨Z2606,Z6769,Z2606,Z2606⟩,Z3613⟩,⟨⟨Z917,(R Z5224 u39 39),Z917,Z917⟩,⟨(R Z1763 u106 106),(R Z5814 u43 43),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2743 117),(R Z7012 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3967⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4416,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1172,(R Z5395 u45 45),Z1172,Z1172⟩,⟨(R Z2028 u111 111),Z6226,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u121 Z2945 121),Z7341,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4668 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1368 91),Z5578,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2287,Z6562,Z2287,Z2287⟩,⟨Z3351,(R (R Z7704 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z663,(R (R Z4853 u39 39) u78 78),Z663,Z663⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5750 u39 39),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2659,(R (R Z6877 u64 64) u128 128),Z2659,Z2659⟩,Z3713⟩,⟨⟨(R u4 Z980 4),Z5255,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1817,(R Z5839 u48 48),Z1817,Z1817⟩,⟨(R u117 Z2780 117),(R Z7064 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R (R Z4013 u43 43) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4212 u39 39),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5281 u43 43),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u68 Z1863 68),Z5966,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2845 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z243,(R Z4542 u39 39),Z243,Z243⟩,⟨(R u96 Z1217 96),Z5526,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2077,Z6306,Z2077,Z2077⟩,⟨(R u63 (R u57 Z3000 57) 63),(R (R Z7433 u64 64) u128 128),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨Z493,(R (R Z4774 u78 78) u106 106),Z493,Z493⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5675 u43 43),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6674 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3451,Z7806,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z719 15),(R (R (R Z4876 u45 45) u48 48) u78 78),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u96 Z1644 96),(R Z5775 u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2699,(R Z6913 u46 46),Z2699,Z2699⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4248,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1115 86),Z5308,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z1946 u46 46),Z6074,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2908,Z7191,Z2908,Z2908⟩⟩,⟨⟨Z330,(R Z4582 u106 106),Z330,Z330⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5545 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2157 u46 46),Z6394,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3093,(R (R Z7488 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u4 Z564 4),(R Z4794 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1436,Z5705,Z1436,Z1436⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6733,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3566⟩,⟨⟨(R u65 Z845 65),(R Z4895 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R (R Z5797 u43 43) u48 48),Z1706,Z1706⟩,⟨(R u53 Z2724 53),Z6941,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4374,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1137,(R Z5376 u106 106),Z1137,Z1137⟩,⟨Z1976,(R Z6154 u46 46),Z1976,Z1976⟩,⟨(R u121 Z2933 121),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4630 u45 45),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1326,(R Z5563 u45 45),Z1326,Z1326⟩,⟨(R Z2241 u111 111),Z6486,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z7632 u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z645,(R (R Z4840 u43 43) u78 78),Z645,Z645⟩,⟨Z1497,(R (R Z5728 u39 39) u45 45),Z1497,Z1497⟩,⟨Z2611,Z6783,Z2611,Z2611⟩,Z3642⟩,⟨⟨(R u91 Z945 91),(R Z5228 u48 48),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1789 u43 43),(R (R Z5820 u45 45) u48 48),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u117 Z2748 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4480 u43 43),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,(R Z5400 u48 48),Z1178,Z1178⟩,⟨(R (R Z2052 u39 39) u48 48),Z6242,(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u57 Z2949 57),(R (R Z7361 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4686,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1374 91),(R (R Z5653 u39 39) u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2292 u106 106),Z6584,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3357,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4857 u39 39) u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1553,(R (R Z5756 u43 43) u106 106),Z1553,Z1553⟩,⟨Z2663,Z6885,Z2663,Z2663⟩,Z3729⟩,⟨⟨(R u4 Z987 4),(R (R Z5260 u39 39) u45 45),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1827 4),(R Z5844 u48 48),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2784 117),Z7072,(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R Z4020 u45 45) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4220 u43 43),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),(R Z5287 u45 45),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z5986,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2878,(R (R Z7151 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u86 Z257 86),(R (R Z4554 u43 43) u106 106),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u96 (R u86 Z1222 86) 96),Z5530,(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2081,Z6330,Z2081,Z2081⟩,⟨(R u121 Z3028 121),(R (R Z7452 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4778 u78 78),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5681 u45 45),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2495,(R Z6694 u46 46),Z2495,Z2495⟩,⟨Z3471,(R (R Z7822 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R (R Z4880 u45 45) u78 78),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5780 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2704,Z6921,Z2704,Z2704⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4274 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1120 86),(R Z5332 u45 45),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z1959,(R (R Z6098 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u57 Z2914 57),Z7196,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4602 u43 43),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1288,(R Z5549 u106 106),Z1288,Z1288⟩,⟨(R Z2162 u46 46),Z6414,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3100 u128 128),(R (R Z7521 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4814 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1469 u61 61),(R (R Z5712 u39 39) u106 106),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2581,(R (R Z6747 u64 64) u128 128),Z2581,Z2581⟩,Z3585⟩,⟨⟨(R Z885 u22 22),(R Z4901 u78 78),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1729,(R Z5802 u43 43),Z1729,Z1729⟩,⟨(R u53 Z2735 53),Z6964,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4390 u45 45),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1155,(R (R Z5382 u43 43) u45 45),Z1155,Z1155⟩,⟨Z2010,Z6174,Z2010,Z2010⟩,⟨(R u121 Z2937 121),Z7297,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4642 u45 45),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1332,(R Z5568 u48 48),Z1332,Z1332⟩,⟨(R (R Z2264 u43 43) u48 48),Z6500,(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,⟨(R Z3205 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4844 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1506,(R (R Z5733 u39 39) u48 48),Z1506,Z1506⟩,⟨Z2635,Z6823,Z2635,Z2635⟩,Z3651⟩,⟨⟨Z956,Z5232,Z956,Z956⟩,⟨Z1802,(R Z5826 u45 45),Z1802,Z1802⟩,⟨(R u117 Z2752 117),Z7038,(R u117 Z2752 117),(R u117 Z2752 117)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4496,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1182,Z5405,Z1182,Z1182⟩,⟨Z2060,Z6258,Z2060,Z2060⟩,⟨(R u57 Z2953 57),(R (R Z7382 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z436,Z4699,Z436,Z436⟩,⟨(R u91 Z1381 91),(R Z5660 u39 39),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2342 u111 111),Z6622,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3376,(R (R Z7758 u64 64) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z707 15),(R (R Z4862 u78 78) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5761 u45 45) u48 48) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2668,Z6892,Z2668,Z2668⟩,Z3776⟩,⟨⟨(R u68 Z1002 68),(R Z5265 u39 39),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1834 4),(R Z5850 u48 48),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u86 Z2788 86) 117),(R (R Z7081 u64 64) u128 128),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,(R Z4028 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4042 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1012 68),(R Z5271 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1851 68),Z5863,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2810 53),(R (R Z7106 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4520 u39 39) u43 43),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5412,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2067,(R Z6278 u46 46),Z2067,Z2067⟩,⟨(R u121 Z2974 121),Z7399,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z464,Z4715,Z464,Z464⟩,⟨(R u91 Z1389 91),(R Z5667 u106 106),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2376,Z6646,Z2376,Z2376⟩,⟨Z3417,(R (R Z7781 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),(R (R (R Z4868 u43 43) u45 45) u78 78),(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨(R u96 Z1633 96),(R (R Z5766 u45 45) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2680,Z6902,Z2680,Z2680⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4232,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 Z1103 86),(R Z5295 u48 48),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u117 Z1911 117),(R Z6014 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2891,Z7173,Z2891,Z2891⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4563 u48 48) u106 106),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1235,(R Z5537 u39 39),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z6350,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3052,(R (R Z7467 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z551 4),(R Z4787 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5695,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R Z2504 u111 111) u128 128),Z6716,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3493,(R (R Z7842 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z4886 u48 48) u78 78),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨(R u1 Z1663 1),(R (R (R Z5789 u43 43) u45 45) u48 48),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2713,(R (R Z6931 u64 64) u128 128),Z2713,Z2713⟩,Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4290,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1125 86),(R Z5354 u43 43),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1968,Z6118,Z1968,Z1968⟩,⟨(R u57 Z2922 57),(R (R Z7237 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4610 u43 43),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R Z5555 u43 43),Z1302,Z1302⟩,⟨Z2230,(R (R Z6448 u64 64) u128 128),Z2230,Z2230⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4819 u48 48) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1476,(R (R Z5719 u39 39) u43 43),Z1476,Z1476⟩,⟨Z2601,(R Z6760 u46 46),Z2601,Z2601⟩,Z3594⟩,⟨⟨(R u86 Z903 86),Z5205,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R Z1760 u106 106),(R Z5808 u43 43),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2740 117),(R (R Z7000 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4406,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1163,(R (R Z5390 u45 45) u48 48),Z1163,Z1163⟩,⟨(R Z2025 u111 111),Z6210,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 Z2942 121),(R (R Z7319 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4658 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1338,Z5574,Z1338,Z1338⟩,⟨Z2276,(R (R Z6532 u64 64) u128 128),Z2276,Z2276⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7687 u64 64) u128 128),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,(R (R (R Z4850 u39 39) u43 43) u78 78),Z657,Z657⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5745 u39 39),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2648,(R (R Z6855 u64 64) u128 128),Z2648,Z2648⟩,Z3694⟩,⟨⟨(R u4 Z973 4),(R Z5251 u48 48),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1814,(R Z5833 u45 45),Z1814,Z1814⟩,⟨(R u53 Z2758 53),(R (R Z7052 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z4008 u39 39) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4206,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1018,(R (R Z5277 u43 43) u45 45),Z1018,Z1018⟩,⟨(R u68 Z1859 68),Z5954,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2835 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4530 u39 39),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1213 96),(R Z5522 u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2072,Z6294,Z2072,Z2072⟩,⟨(R u121 Z2981 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4770 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1393 91),(R (R Z5672 u43 43) u45 45),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2395 u106 106),(R Z6658 u46 46),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3425,(R (R Z7796 u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z4872 u43 43) u78 78),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u96 Z1638 96),(R (R Z5771 u48 48) u106 106),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2695,Z6909,Z2695,Z2695⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4242,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1110 86),Z5300,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1924,Z6042,Z1924,Z1924⟩,⟨Z2904,(R Z7184 u46 46),Z2904,Z2904⟩⟩,⟨⟨Z323,(R Z4574 u106 106),Z323,Z323⟩,⟨(R u121 Z1270 121),(R (R Z5542 u43 43) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2145,Z6366,Z2145,Z2145⟩,⟨(R Z3075 u64 64),(R (R Z7478 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4791 u45 45) u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1432 96),Z5700,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6727 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3547⟩,⟨⟨(R u1 Z814 1),(R Z4891 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5793 u43 43) u45 45),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2717,Z6937,Z2717,Z2717⟩,Z3868⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4303,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,(R Z5371 u39 39),Z1129,Z1129⟩,⟨Z1973,Z6142,Z1973,Z1973⟩,⟨(R u121 Z2930 121),(R (R Z7264 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4624 u45 45) u48 48),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1313,(R Z5560 u45 45),Z1313,Z1313⟩,⟨(R Z2238 u111 111),Z6470,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7596 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4824 u78 78),Z599,Z599⟩,⟨Z1487,(R (R Z5723 u39 39) u43 43),Z1487,Z1487⟩,⟨Z2607,(R Z6775 u46 46),Z2607,Z2607⟩,Z3620⟩,⟨⟨(R Z938 u27 27),(R Z5225 u106 106),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1764 u106 106),(R (R Z5817 u45 45) u48 48),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2744 117),(R (R Z7015 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4470 u39 39),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1175,(R Z5397 u48 48),Z1175,Z1175⟩,⟨(R Z2029 u111 111),(R (R Z6230 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2946,(R (R Z7342 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z421 65),Z4674,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1370 91),Z5579,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2289 u106 106),(R (R Z6566 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3352,(R (R Z7711 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z664,(R (R Z4854 u39 39) u78 78),Z664,Z664⟩,⟨(R u96 Z1539 96),(R (R (R Z5753 u43 43) u45 45) u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2660,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2660,Z2660⟩,Z3725⟩,⟨⟨(R u4 Z982 4),Z5256,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,(R Z5840 u48 48),Z1818,Z1818⟩,⟨(R u117 Z2781 117),(R (R Z7067 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R (R Z4014 u43 43) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4214 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5282 u43 43),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u68 Z1864 68),Z5970,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2848 117),(R Z7141 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z249 u22 22),(R Z4543 u39 39),(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1218,Z5527,Z1218,Z1218⟩,⟨Z2078,Z6310,Z2078,Z2078⟩,⟨(R u57 Z3001 57),Z7434,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R (R Z4775 u43 43) u78 78),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R Z1418 u27 27),(R Z5676 u43 43),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6682,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3456,Z7810,Z3456,Z3456⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R (R Z4877 u45 45) u78 78),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R u96 Z1646 96),(R Z5776 u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2700,(R (R Z6916 u64 64) u128 128),Z2700,Z2700⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4258,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1116 86),Z5310,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R Z1949 u46 46),Z6078,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2909 u128 128),Z7192,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z332 u79 79),(R (R Z4590 u43 43) u45 45),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5546 u106 106),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2158 u46 46),(R (R Z6398 u64 64) u128 128),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3094,(R (R Z7500 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u4 Z566 4),(R Z4795 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1438 96),(R (R (R Z5708 u39 39) u43 43) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6738,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3570⟩,⟨⟨(R u65 Z849 65),(R Z4896 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R (R Z5798 u43 43) u48 48),Z1712,Z1712⟩,⟨(R u53 Z2725 53),(R Z6942 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4378 u39 39),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1146,(R Z5378 u106 106),Z1146,Z1146⟩,⟨Z2004,Z6162,Z2004,Z2004⟩,⟨(R u121 Z2934 121),(R (R Z7292 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4636 u45 45),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1327,(R Z5564 u45 45),Z1327,Z1327⟩,⟨Z2242,(R (R Z6490 u64 64) u128 128),Z2242,Z2242⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7642 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4841 u45 45) u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1498,(R (R Z5729 u39 39) u45 45),Z1498,Z1498⟩,⟨Z2613,Z6784,Z2613,Z2613⟩,Z3644⟩,⟨⟨(R u91 Z948 91),Z5229,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1796,(R (R Z5821 u45 45) u48 48),Z1796,Z1796⟩,⟨(R u117 Z2749 117),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,(R Z3987 u78 78)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4486 u48 48),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,(R Z5401 u48 48),Z1179,Z1179⟩,⟨(R (R Z2055 u39 39) u48 48),Z6246,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,⟨(R u57 Z2950 57),(R Z7366 u46 46),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4688,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1375 91),(R (R Z5654 u39 39) u43 43),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2294 u106 106),Z6594,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3359,(R (R Z7740 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z676 u46 46),(R (R (R Z4859 u43 43) u78 78) u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u15 Z1567 15),(R (R Z5757 u43 43) u106 106),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2665,Z6886,Z2665,Z2665⟩,Z3756⟩,⟨⟨(R u4 Z989 4),(R (R Z5261 u39 39) u48 48),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1828 4),(R Z5845 u48 48),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2785 117),Z7074,(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R (R Z4022 u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4222 u45 45),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R Z5288 u45 45),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),Z5990,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2880 u64 64),(R (R Z7162 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z258,(R (R Z4556 u43 43) u106 106),Z258,Z258⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z5532 u39 39) u106 106),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨Z2082,(R Z6334 u46 46),Z2082,Z2082⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7460 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4779 u78 78),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1422 91),(R Z5690 u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2498,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2498,Z2498⟩,⟨Z3473,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3473,Z3473⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),(R (R Z4881 u45 45) u78 78),(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5781 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2705,Z6922,Z2705,Z2705⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4275 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1121 86),(R Z5333 u48 48),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1961,(R (R Z6100 u64 64) u128 128),Z1961,Z1961⟩,⟨(R u57 Z2917 57),Z7197,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4604 u43 43),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1290,(R (R Z5551 u43 43) u45 45),Z1290,Z1290⟩,⟨Z2219,Z6422,Z2219,Z2219⟩,⟨(R Z3101 u128 128),Z7522,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4815 u39 39) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1470 u61 61),(R (R Z5714 u39 39) u106 106),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2582,Z6748,Z2582,Z2582⟩,Z3586⟩,⟨⟨(R Z890 u22 22),Z5194,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1734,(R Z5803 u43 43),Z1734,Z1734⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6970 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4394 u48 48),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1158,(R (R Z5383 u43 43) u48 48),Z1158,Z1158⟩,⟨Z2013,Z6178,Z2013,Z2013⟩,⟨(R u121 Z2938 121),Z7298,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4644 u45 45),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1334,(R Z5569 u48 48),Z1334,Z1334⟩,⟨(R (R Z2267 u43 43) u48 48),Z6506,(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨(R Z3206 u128 128),(R (R Z7672 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4845 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1507,(R (R Z5735 u39 39) u48 48),Z1507,Z1507⟩,⟨Z2639,(R (R Z6828 u64 64) u128 128),Z2639,Z2639⟩,Z3675⟩,⟨⟨(R u91 Z958 91),Z5233,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1803,(R Z5828 u45 45),Z1803,Z1803⟩,⟨Z2753,Z7042,Z2753,Z2753⟩,(R Z3995 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4502,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1189,Z5406,Z1189,Z1189⟩,⟨Z2061,Z6260,Z2061,Z2061⟩,⟨(R u57 Z2954 57),(R (R Z7387 u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z453,Z4702,Z453,Z453⟩,⟨(R u91 Z1384 91),(R Z5661 u39 39),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2344 u111 111),(R (R Z6626 u64 64) u128 128),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3382,(R (R Z7762 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4863 u78 78) u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R (R Z5762 u45 45) u106 106),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2671,Z6893,Z2671,Z2671⟩,Z3778⟩,⟨⟨(R u68 Z1004 68),(R Z5266 u39 39),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1836 4),Z5854,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z7084,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,(R Z4034 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4043 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R Z5272 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1853 68),Z5864,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R Z7117 u64 64) u128 128),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4522 u39 39) u45 45),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1209 86),Z5413,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2068,Z6286,Z2068,Z2068⟩,⟨(R u121 Z2976 121),Z7400,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z466,Z4722,Z466,Z466⟩,⟨(R u91 Z1390 91),(R Z5668 u106 106),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2377,(R (R Z6650 u64 64) u128 128),Z2377,Z2377⟩,⟨Z3418,(R (R Z7786 u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z713 15),(R (R (R Z4869 u43 43) u48 48) u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u96 Z1634 96),(R (R Z5768 u48 48) u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2681,Z6905,Z2681,Z2681⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4234,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u86 Z1105 86),(R Z5296 u48 48),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u117 Z1913 117),Z6022,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2895,Z7176,Z2895,Z2895⟩⟩,⟨⟨Z310,(R (R Z4564 u48 48) u106 106),Z310,Z310⟩,⟨(R u57 Z1242 57),(R Z5538 u39 39),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6354,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3072,Z7468,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4788 u39 39) u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5696,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R (R Z2505 u111 111) u128 128),Z6719,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3498,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4887 u48 48) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u1 Z1674 1),(R (R Z5790 u43 43) u45 45),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2714,Z6934,Z2714,Z2714⟩,Z3860⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4291,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1126 86),(R Z5356 u48 48),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1970,Z6122,Z1970,Z1970⟩,⟨(R u57 Z2927 57),(R (R Z7247 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4612 u43 43),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,(R Z5556 u43 43),Z1305,Z1305⟩,⟨Z2235,Z6450,Z2235,Z2235⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7566 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4820 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1479,(R (R Z5720 u39 39) u43 43),Z1479,Z1479⟩,⟨Z2602,(R (R Z6763 u64 64) u128 128),Z2602,Z2602⟩,Z3595⟩,⟨⟨(R u86 Z908 86),Z5206,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1761,(R Z5811 u43 43),Z1761,Z1761⟩,⟨(R u117 Z2741 117),(R Z7005 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4410,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1165,(R Z5393 u45 45),Z1165,Z1165⟩,⟨Z2026,Z6214,Z2026,Z2026⟩,⟨(R u121 Z2943 121),Z7330,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4660 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1339,Z5575,Z1339,Z1339⟩,⟨Z2278,Z6546,Z2278,Z2278⟩,⟨Z3331,Z7688,Z3331,Z3331⟩⟩,⟨⟨Z658,(R (R (R Z4851 u39 39) u45 45) u78 78),Z658,Z658⟩,⟨(R u96 Z1530 96),(R Z5747 u39 39),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2649,(R (R Z6862 u64 64) u128 128),Z2649,Z2649⟩,Z3696⟩,⟨⟨(R u4 Z976 4),Z5252,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1815,(R Z5835 u45 45),Z1815,Z1815⟩,⟨(R u53 Z2759 53),Z7053,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z4010 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4210 u39 39),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5278 u43 43) u48 48),Z1023,Z1023⟩,⟨(R u68 Z1860 68),Z5958,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2836 117),Z7128,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z225,(R Z4534 u39 39),Z225,Z225⟩,⟨Z1215,(R Z5523 u43 43),Z1215,Z1215⟩,⟨Z2073,Z6298,Z2073,Z2073⟩,⟨(R Z2998 u106 106),Z7423,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4772 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1394,(R (R Z5673 u43 43) u48 48),Z1394,Z1394⟩,⟨(R (R Z2396 u78 78) u106 106),Z6666,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3428,(R (R Z7802 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u15 Z717 15),(R (R Z4873 u43 43) u78 78),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u96 Z1640 96),(R (R Z5772 u48 48) u106 106),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2697,Z6910,Z2697,Z2697⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4243,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1113 86),Z5301,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1937,Z6050,Z1937,Z1937⟩,⟨(R Z2906 u128 128),(R (R Z7187 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4578 u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1271 121),(R (R Z5543 u45 45) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2150,Z6378,Z2150,Z2150⟩,⟨Z3086,(R (R Z7482 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4792 u48 48) u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1433 96),Z5702,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6730 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3550⟩,⟨⟨(R u65 Z840 65),(R Z4892 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R (R Z5794 u43 43) u45 45),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2718,Z6938,Z2718,Z2718⟩,Z3873⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4306,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1134,(R (R Z5374 u45 45) u106 106),Z1134,Z1134⟩,⟨Z1974,Z6146,Z1974,Z1974⟩,⟨(R u121 Z2931 121),Z7265,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4626 u45 45),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1316,(R Z5561 u45 45),Z1316,Z1316⟩,⟨Z2239,Z6474,Z2239,Z2239⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7604 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4838 u39 39) u78 78),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1495,(R (R (R Z5725 u39 39) u45 45) u48 48),Z1495,Z1495⟩,⟨Z2608,(R (R Z6778 u64 64) u128 128),Z2608,Z2608⟩,Z3633⟩,⟨⟨Z940,(R Z5226 u43 43),Z940,Z940⟩,⟨Z1765,(R (R Z5818 u45 45) u48 48),Z1765,Z1765⟩,⟨(R u117 Z2745 117),(R (R Z7021 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4472 u39 39),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,(R Z5398 u48 48),Z1176,Z1176⟩,⟨Z2030,Z6234,Z2030,Z2030⟩,⟨(R u57 Z2947 57),(R (R Z7352 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4682,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 Z1372 91),Z5581,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2290 u106 106),(R (R Z6568 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3353,(R (R Z7722 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z666,(R (R Z4855 u39 39) u78 78),Z666,Z666⟩,⟨(R u96 (R u86 Z1541 86) 96),(R (R (R Z5754 u43 43) u48 48) u106 106),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2661,(R (R Z6883 u64 64) u128 128),Z2661,Z2661⟩,Z3726⟩,⟨⟨(R u4 Z984 4),(R (R Z5258 u39 39) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),(R Z5841 u48 48),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2782 117),Z7068,(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R (R Z4015 u43 43) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4218 u43 43),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R Z5285 u45 45) u48 48),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1865,Z5974,Z1865,Z1865⟩,⟨(R Z2857 u127 127),(R (R Z7144 u64 64) u128 128),(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨Z250,(R Z4544 u39 39),Z250,Z250⟩,⟨(R u96 (R u86 Z1219 86) 96),Z5528,(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨Z2079,Z6322,Z2079,Z2079⟩,⟨(R u63 (R u57 Z3010 57) 63),Z7439,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u91 Z522 91),(R (R Z4776 u45 45) u78 78),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5677 u43 43),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2491,(R (R Z6686 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3458,(R Z7813 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),(R (R Z4878 u45 45) u78 78),(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨(R u96 Z1649 96),(R Z5777 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2701,Z6917,Z2701,Z2701⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4266,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1118 86),(R Z5329 u39 39),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R Z1950 u46 46),Z6082,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2910 u128 128),Z7193,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4592 u43 43) u45 45),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u121 Z1279 121),(R Z5547 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2159 u46 46),Z6402,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3098,(R (R Z7511 u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z574 68),(R Z4796 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1439 96),(R (R (R Z5709 u39 39) u45 45) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2560,Z6740,Z2560,Z2560⟩,Z3582⟩,⟨⟨Z859,(R Z4898 u78 78),Z859,Z859⟩,⟨Z1723,(R (R Z5799 u43 43) u48 48),Z1723,Z1723⟩,⟨(R u53 Z2728 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4382 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1151,(R Z5379 u106 106),Z1151,Z1151⟩,⟨Z2007,(R (R Z6166 u64 64) u128 128),Z2007,Z2007⟩,⟨(R u121 Z2935 121),Z7295,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4638 u45 45),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1328,(R Z5566 u48 48),Z1328,Z1328⟩,⟨Z2256,(R (R Z6492 u64 64) u128 128),Z2256,Z2256⟩,⟨Z3203,(R (R Z7651 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4842 u48 48) u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1499,(R (R Z5730 u39 39) u45 45),Z1499,Z1499⟩,⟨Z2623,Z6787,Z2623,Z2623⟩,Z3645⟩,⟨⟨(R u91 Z952 91),Z5230,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1797,(R Z5823 u45 45),Z1797,Z1797⟩,⟨(R u117 Z2750 117),(R (R Z7036 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4488 u48 48),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,Z5403,Z1180,Z1180⟩,⟨Z2058,Z6250,Z2058,Z2058⟩,⟨(R u57 Z2951 57),(R (R Z7369 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4697,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1377 91),(R (R Z5656 u39 39) u48 48),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2328,(R (R Z6600 u64 64) u128 128),Z2328,Z2328⟩,⟨Z3373,(R (R Z7747 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4860 u45 45) u78 78) u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u63 Z1568 63),(R (R Z5758 u43 43) u106 106),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2666,Z6887,Z2666,Z2666⟩,Z3763⟩,⟨⟨(R u4 Z990 4),(R Z5262 u39 39),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1831 4),(R Z5847 u48 48),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z7076,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,(R (R Z4024 u48 48) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4224 u45 45),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),(R Z5290 u45 45),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1905 117),Z6002,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2881 u64 64),(R (R Z7166 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4558 u45 45) u106 106),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u86 Z1224 86),(R (R Z5533 u39 39) u43 43),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2083,Z6342,Z2083,Z2083⟩,⟨(R u121 Z3039 121),Z7461,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4780 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1423 91),(R Z5691 u48 48),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3488,(R (R Z7832 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),(R (R Z4883 u48 48) u78 78),(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5783 u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2707,Z6923,Z2707,Z2707⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4282 u45 45),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1122 86),Z5336,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1963,Z6106,Z1963,Z1963⟩,⟨(R u57 Z2918 57),(R Z7198 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4606 u43 43),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1291,(R (R Z5552 u43 43) u48 48),Z1291,Z1291⟩,⟨Z2223,Z6426,Z2223,Z2223⟩,⟨Z3102,(R (R Z7530 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4816 u78 78) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1471 u61 61),(R (R Z5715 u39 39) u106 106),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2585,Z6749,Z2585,Z2585⟩,Z3589⟩,⟨⟨(R u86 Z895 86),(R Z5198 u106 106),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1735,(R Z5804 u43 43),Z1735,Z1735⟩,⟨(R u117 Z2737 117),Z6976,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4398,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1160,(R Z5386 u43 43),Z1160,Z1160⟩,⟨Z2016,Z6182,Z2016,Z2016⟩,⟨(R u121 Z2939 121),(R Z7303 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4650 u48 48),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1335,(R Z5570 u48 48),Z1335,Z1335⟩,⟨Z2273,Z6514,Z2273,Z2273⟩,⟨(R Z3208 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z653,(R Z4846 u78 78),Z653,Z653⟩,⟨Z1510,(R (R Z5736 u39 39) u48 48),Z1510,Z1510⟩,⟨Z2645,(R (R Z6838 u64 64) u128 128),Z2645,Z2645⟩,Z3677⟩,⟨⟨(R u91 Z961 91),(R Z5247 u39 39),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1805,(R Z5829 u45 45),Z1805,Z1805⟩,⟨(R u53 Z2754 53),Z7044,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4506,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1192,Z5408,Z1192,Z1192⟩,⟨Z2064,Z6266,Z2064,Z2064⟩,⟨(R u57 Z2955 57),(R (R Z7391 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z459,Z4704,Z459,Z459⟩,⟨(R u91 Z1386 91),(R (R Z5663 u43 43) u106 106),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2345 u111 111),Z6630,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3412,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R (R Z4864 u78 78) u106 106),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨(R u96 Z1581 96),(R (R Z5763 u45 45) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2677,Z6895,Z2677,Z2677⟩,Z3780⟩,⟨⟨(R u68 Z1006 68),(R (R Z5268 u43 43) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1837 4),Z5855,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2806,Z7086,Z2806,Z2806⟩,(R Z4038 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28603 ok28603)
