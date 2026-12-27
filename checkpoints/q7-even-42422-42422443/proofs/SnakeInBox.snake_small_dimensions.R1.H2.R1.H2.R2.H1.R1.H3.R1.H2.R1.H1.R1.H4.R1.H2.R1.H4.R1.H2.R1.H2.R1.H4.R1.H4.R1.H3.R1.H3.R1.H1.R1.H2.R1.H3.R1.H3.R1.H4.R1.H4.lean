import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s22037 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 837768494254080052) (lf 548869) (lf 548869)) (node (lf 96218744414351) (lf 7010438364923710062604) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510599237829) (lf 7010591507102250238000) (lf 121510599237829) (lf 121510599237829)) (lf 3490077)) (node (node (lf 5167751181) (lf 117656200806486) (lf 5167751181) (lf 5167751181)) (node (lf 12416622761) (lf 7010438366023221690382) (lf 12416622761) (lf 12416622761)) (lf 121510733455565) (lf 3187075)) (node (node (lf 981886983751221386) (lf 1022439171136667668) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624713411) (lf 6936768486617095995412) (lf 13624713411) (lf 13624713411)) (lf 2056431) (lf 98964972994612)) (node (node (lf 11879653543) (lf 1044959919931719728) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 990895282181341206) (lf 114912724082829) (lf 114912724082829)) (lf 7852564533) (lf 1032199))) (node (node (node (lf 1597603) (lf 98964503232564) (lf 1597603) (lf 1597603)) (node (lf 11879702701) (lf 7231862344203410636812) (lf 11879702701) (lf 11879702701)) (node (lf 52232641372183) (lf 8191327247407931654200) (lf 52232641372183) (lf 52232641372183)) (lf 3227961)) (node (node (lf 14027202705) (lf 1035953267077333092) (lf 14027202705) (lf 14027202705)) (node (lf 105015911276715) (lf 7674539167076483022862) (lf 105015911276715) (lf 105015911276715)) (lf 1876069) (lf 9060139013)) (node (node (lf 516111) (lf 1130525562327777302) (lf 516111) (lf 516111)) (node (lf 125908377247941) (lf 8191210134026410508308) (lf 125908377247941) (lf 125908377247941)) (lf 8389501005) (lf 8926494774)) (node (node (lf 11611234443) (lf 1130525565012131902) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 1044956069896192022) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023639) (lf 810742499382820908))) (node (node (node (lf 1171591) (lf 126452293746742) (lf 1171591) (lf 1171591)) (node (lf 1482805) (lf 990895281510252556) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 990899682912272446) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3457357)) (node (node (lf 117110136316053) (lf 1022431474018287628) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389107765) (lf 990896381156114446) (lf 8389107765) (lf 8389107765)) (lf 108203214782563297027211302) (lf 1026915279751708679)) (node (node (lf 1351717) (lf 124809334964250) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 7231817313704694988822) (lf 5973286983) (lf 5973286983)) (lf 62129454063665) (lf 1026932874152804428)) (node (node (lf 97318390292645) (lf 1044959922079203408) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845455) (lf 8191201130125690634266) (lf 16040845455) (lf 16040845455)) (lf 1108019664322756792) (lf 1026915281496997932))) (node (node (node (lf 1384601) (lf 13691240524) (lf 1384601) (lf 1384601)) (node (lf 103915996881045) (lf 1044956069225103372) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844703002650) (lf 999920077514719312) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3424613)) (node (node (lf 14563877015) (lf 1044959917650018318) (lf 14563877015) (lf 14563877015)) (node (lf 8523341879) (lf 6936669407425293664276) (lf 8523341879) (lf 8523341879)) (lf 15638241449) (lf 95665967710213)) (node (node (lf 8486285992611741450374) (lf 1022420480646676518) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638077641) (lf 8191102048734865047574) (lf 15638077641) (lf 15638077641)) (lf 2056439) (lf 14630821978)) (node (node (lf 8707709976289488486540) (lf 6493920523659648335884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698586323) (lf 7010591500505180471332) (lf 14698586323) (lf 14698586323)) (lf 115457101795695841518534718) (lf 125356003328046)))) (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715651750) (lf 8191029985643268849676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510330671253) (lf 8191201142220318539824) (lf 121510330671253) (lf 121510330671253)) (lf 3227941)) (node (node (lf 774698310208405636) (lf 1035947769519194202) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1515673) (lf 7969669057857863204878) (lf 1515673) (lf 1515673)) (lf 1826911) (lf 3416479)) (node (node (lf 172045) (lf 1022407285433204758) (lf 172045) (lf 172045)) (node (lf 1613893) (lf 8191147083631627206676) (lf 1613893) (lf 1613893)) (lf 1859755) (lf 102263507337270)) (node (node (lf 12416524453) (lf 1022425979412856888) (lf 12416524453) (lf 12416524453)) (node (lf 130306155323589) (lf 7969849206241004863510) (lf 130306155323589) (lf 130306155323589)) (lf 2007221) (lf 125352647884805))) (node (node (node (lf 172037) (lf 14227767350) (lf 172037) (lf 172037)) (node (lf 11879686289) (lf 8191102043237306908684) (lf 11879686289) (lf 11879686289)) (node (lf 135804653084887) (lf 990899682778054716) (lf 135804653084887) (lf 135804653084887)) (lf 3391803)) (node (node (lf 10403094675) (lf 126452293927014) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 990883187016384526) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 107598678076771388835266596) (lf 94561624227845)) (node (node (lf 4228079639) (lf 1022413882771505178) (lf 4228079639) (lf 4228079639)) (node (lf 8412670172895966150788) (lf 990906277163565076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906480301) (lf 918836587491065914)) (node (node (lf 12550758563) (lf 1022435875822960708) (lf 12550758563) (lf 12550758563)) (node (lf 14027415695) (lf 6789149501329412243482) (lf 14027415695) (lf 14027415695)) (lf 2023609) (lf 837764097012875308))) (node (node (node (lf 1188989886728814596) (lf 117660227125306) (lf 1188989886728814596) (lf 1188989886728814596)) (node (lf 31339638464533) (lf 990896381021896716) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 990910678028714046) (lf 1777753) (lf 1777753)) (lf 3424597)) (node (node (lf 954862087049461892) (lf 1130525561656688652) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399665325) (lf 8191327224318187470862) (lf 103916399665325) (lf 103916399665325)) (lf 9076870068535266394310) (lf 94566926483500)) (node (node (lf 125906229436579) (lf 1022408385884373028) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047028805) (lf 990876590483390486) (lf 7047028805) (lf 7047028805)) (lf 974965) (lf 112159112527948)) (node (node (lf 103915728511141) (lf 124809469722718) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978771065159822) (lf 7674701303260138422298) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 1007675) (lf 810743594062610478))) (node (node (node (lf 1006739467) (lf 125358553464916) (lf 1006739467) (lf 1006739467)) (node (lf 9002839869819446395028) (lf 6493920524759159963662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 122610379350227) (lf 3457383)) (node (node (lf 972878684850667668) (lf 792714904921833492) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564861) (lf 7969687075554907602964) (lf 1564861) (lf 1564861)) (lf 893003) (lf 98959670804485)) (node (node (lf 1384489) (lf 124809335062566) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 7010555464011580047382) (lf 13758980291) (lf 13758980291)) (lf 2056419) (lf 15435874309)) (node (node (lf 34637904994343) (lf 7231790286609372577804) (lf 34637904994343) (lf 34637904994343)) (node (lf 14430134467) (lf 8191201135623248773156) (lf 14430134467) (lf 14430134467)) (lf 3211529) (lf 11677974574)))) (node (node (node (node (lf 1204359) (lf 119858847760436) (lf 1204359) (lf 1204359)) (node (lf 8781505959233624260750) (lf 7010456379322219577356) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9003002018649834406036) (lf 7010609525898806263864) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211569)) (node (node (lf 11745239183) (lf 15301836900) (lf 11745239183) (lf 11745239183)) (node (lf 94905178124558541550665770) (lf 6051225688587089690638) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14967070935) (lf 3539325)) (node (node (lf 1279055281267048460) (lf 1022421579084578838) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 97926681115941660810297348) (lf 7010609506107596963860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9224444023323630321834) (lf 442373)) (node (node (lf 15637881001) (lf 1022424880169648188) (lf 15637881001) (lf 15637881001)) (node (lf 130306155323533) (lf 990900779739562006) (lf 130306155323533) (lf 130306155323533)) (lf 2023543) (lf 8926494832))) (node (node (node (lf 1220741) (lf 14630469686) (lf 1220741) (lf 1220741)) (node (lf 3959857203) (lf 990888684440387596) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 990910677894496316) (lf 122609976631495) (lf 122609976631495)) (lf 3547567)) (node (node (lf 12013723795) (lf 1022399588180606988) (lf 12013723795) (lf 12013723795)) (node (lf 1548349) (lf 8191147080333092323342) (lf 1548349) (lf 1548349)) (lf 9003074085041039229124) (lf 918828887084204037)) (node (node (lf 10551960982613441822734) (lf 1022421579353014298) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 14430036163) (lf 1044956069761974292) (lf 14430036163) (lf 14430036163)) (lf 7584210991) (lf 12482723847)) (node (node (lf 24741897609229) (lf 1022431477910601798) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845521) (lf 7010555466210603302938) (lf 16040845521) (lf 16040845521)) (lf 2007257) (lf 954857686519414828))) (node (node (node (lf 1646727) (lf 12483166266) (lf 1646727) (lf 1646727)) (node (lf 101716973740197) (lf 990899679556829196) (lf 101716973740197) (lf 101716973740197)) (node (lf 189121973354568) (lf 7674737355146901635140) (lf 189121973354568) (lf 189121973354568)) (lf 3293529)) (node (node (lf 10256777044238822162438) (lf 1130488178395004942) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576148527) (lf 6936651393026784149524) (lf 34638576148527) (lf 34638576148527)) (lf 1908841) (lf 95666437537838)) (node (node (lf 6641602578041397330052) (lf 1022421580024102948) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13490512069) (lf 8191093041535610290198) (lf 13490512069) (lf 13490512069)) (lf 974899) (lf 116557158940756)) (node (node (lf 130304812916909) (lf 5460875833932270125068) (lf 130304812916909) (lf 130304812916909)) (node (lf 184723389907016) (lf 8560145018799807512602) (lf 184723389907016) (lf 184723389907016)) (lf 14020088513050675347516) (lf 810743598894448686))) (node (node (node (lf 13624254603) (lf 14228111444) (lf 13624254603) (lf 13624254603)) (node (lf 34638441930775) (lf 990873291411587086) (lf 34638441930775) (lf 34638441930775)) (lf 121510733373595) (lf 3285391)) (node (node (lf 6107389979) (lf 1022420479438716948) (lf 6107389979) (lf 6107389979)) (node (lf 12685090993) (lf 6789140490831622602772) (lf 12685090993) (lf 12685090993)) (lf 614443) (lf 918833288956182580)) (node (node (lf 7046766631) (lf 1130506872374657072) (lf 7046766631) (lf 7046766631)) (node (lf 1794251) (lf 7010591492808599076886) (lf 1794251) (lf 1794251)) (lf 1859763) (lf 1089648)) (node (node (lf 91277957943850287122169894) (lf 8191020978444014092300) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 990888686185218086) (lf 1744981) (lf 1744981)) (lf 3326217) (lf 1035923580263383086)))) (node (node (node (node (lf 1335435) (lf 12080627764) (lf 1335435) (lf 1335435)) (node (lf 1369121227842879528) (lf 8191048000041778364428) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1761367) (lf 990896383974686776) (lf 1761367) (lf 1761367)) (lf 3522869)) (node (node (lf 11879456911) (lf 15436071014) (lf 11879456911) (lf 11879456911)) (node (lf 105016045559979) (lf 6936669404126758780942) (lf 105016045559979) (lf 105016045559979)) (lf 1876195) (lf 3441023)) (node (node (lf 778267) (lf 1022435872735952918) (lf 778267) (lf 778267)) (node (lf 117111747289283) (lf 8191201126827155750932) (lf 117111747289283) (lf 117111747289283)) (lf 7584194605) (lf 126452763508790)) (node (node (lf 3959808043) (lf 1044959920737026108) (lf 3959808043) (lf 3959808043)) (node (lf 130306960629901) (lf 8560226081394077073430) (lf 130306960629901) (lf 130306960629901)) (lf 7986798679) (lf 783720901618548780))) (node (node (node (lf 122887) (lf 1015862) (lf 122887) (lf 122887)) (node (lf 12148170899) (lf 8191183108030599725068) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 1044956072446328892) (lf 135804653068439) (lf 135804653068439)) (lf 3342661)) (node (node (lf 1220629) (lf 1022418279878557708) (lf 1220629) (lf 1220629)) (node (lf 68723570860077) (lf 990895281644470286) (lf 68723570860077) (lf 68723570860077)) (lf 9003074083391570215076) (lf 11543085061)) (node (node (lf 12013838499) (lf 1022431474957811738) (lf 12013838499) (lf 12013838499)) (node (lf 8486466154191170060422) (lf 6493947550754970746902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1958119) (lf 102262903357445)) (node (node (lf 33538124849165) (lf 1044959921408114758) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966939791) (lf 7010609509406131847194) (lf 14966939791) (lf 14966939791)) (lf 1908953) (lf 126455380754476))) (node (node (node (lf 1646725) (lf 102263038017594) (lf 1646725) (lf 1646725)) (node (lf 103916265447589) (lf 990906276626694156) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564368585) (lf 7969930297422576746566) (lf 14564368585) (lf 14564368585)) (lf 3539291)) (node (node (lf 117657945956486) (lf 1022425976594284558) (lf 117657945956486) (lf 117657945956486)) (node (lf 69823216705583) (lf 8191029990041315360788) (lf 69823216705583) (lf 69823216705583)) (lf 62129454227529) (lf 11677319173)) (node (node (lf 1368103) (lf 124809335046180) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 7305658333195195957270) (lf 14027399365) (lf 14027399365)) (lf 2056437) (lf 14362386518)) (node (node (lf 130304812884109) (lf 8190993956846249820172) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912656949392) (lf 1044956070164627482) (lf 114912656949392) (lf 114912656949392)) (lf 14093884496544902529118) (lf 102266258800686))) (node (node (node (lf 11476885643) (lf 14362214486) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 6124994650483552600078) (lf 1515577) (lf 1515577)) (lf 9224371956933029675162) (lf 3482023)) (node (node (lf 102264984453258) (lf 1022431474555158548) (lf 102264984453258) (lf 102264984453258)) (node (lf 104466222612656) (lf 6789149498030877360148) (lf 104466222612656) (lf 104466222612656)) (lf 2056429) (lf 12080021511)) (node (node (lf 3825606697) (lf 1022431476434206768) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 8191183113528157863958) (lf 1679437) (lf 1679437)) (lf 8389566565) (lf 1089660)) (node (node (lf 97318524477583) (lf 6124994649384040972300) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308434414017740820) (lf 7010609516003201613862) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3162391) (lf 12080037940))))) (node (node (node (node (node (lf 286727) (lf 837768495059386420) (lf 286727) (lf 286727)) (node (lf 105015105904783) (lf 7674521151578461880332) (lf 105015105904783) (lf 105015105904783)) (node (lf 121510599237781) (lf 8191183127821809025072) (lf 121510599237781) (lf 121510599237781)) (lf 3522845)) (node (node (lf 9887797121270128132100) (lf 14630649946) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1515701) (lf 7231799294908138962958) (lf 1515701) (lf 1515701)) (lf 14832845012) (lf 3219847)) (node (node (lf 221205) (lf 1044959918052671508) (lf 221205) (lf 221205)) (node (lf 14161584323) (lf 7010555462912068419604) (lf 14161584323) (lf 14161584323)) (lf 1958091) (lf 98964502642693)) (node (node (lf 12416524455) (lf 1022420481854636088) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849541) (lf 8191201127926667378710) (lf 121509793849541) (lf 121509793849541)) (lf 7852433461) (lf 1106046))) (node (node (node (lf 7158066364012550996100) (lf 981886979388424246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702697) (lf 8191093036038052151308) (lf 11879702697) (lf 11879702697)) (node (lf 122610110882003) (lf 8560289150480558047288) (lf 122610110882003) (lf 122610110882003)) (lf 3277113)) (node (node (lf 936845489248256140) (lf 125352782200932) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 105015911276699) (lf 7969687072256372719630) (lf 105015911276699) (lf 105015911276699)) (lf 57731139018789) (lf 783720902088310828)) (node (node (lf 778255) (lf 1044959918186889238) (lf 778255) (lf 778255)) (node (lf 7822338331541218279556) (lf 8560145015501272629268) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8389500973) (lf 8321941511)) (node (node (lf 11745452195) (lf 1044959920871243838) (lf 11745452195) (lf 11745452195)) (node (lf 8707854107422429315212) (lf 8560289131788860375062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577781975) (lf 11543167020))) (node (node (node (lf 1237127) (lf 8456634422) (lf 1237127) (lf 1237127)) (node (lf 29140480991253) (lf 8191201122429109239820) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076770979996205891734) (lf 8191246185913173721150) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244369)) (node (node (lf 810731505810817156) (lf 1022435872064864268) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8389107757) (lf 8191210130727875624974) (lf 8389107757) (lf 8389107757)) (lf 131407277777063) (lf 1035922479140667399)) (node (node (lf 55528894341157) (lf 138003474497562) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 7305604289999667413014) (lf 7047028807) (lf 7047028807)) (lf 13577312605488510992464) (lf 112159112429644)) (node (node (lf 97318390292621) (lf 124809335472216) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071978771065159878) (lf 8560136011600552755226) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 1024123) (lf 1035922480751755308))) (node (node (node (lf 1646745) (lf 112158642667596) (lf 1646745) (lf 1646745)) (node (lf 6936804533563976614036) (lf 5534689832924518449166) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12765696389844702937114) (lf 1044957174105440350) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3457381)) (node (node (lf 12416393365) (lf 1022401787740766228) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 7010456383720266088468) (lf 8523341871) (lf 8523341871)) (lf 1049465172316979368) (lf 95666438127662)) (node (node (lf 1035920284480454790) (lf 1022421580158320678) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262142083443769540) (lf 8560036930209727168534) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2023651) (lf 14630838362)) (node (node (lf 8707709974640019669132) (lf 6789068428839538032652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 990893084097576996) (lf 14295916739) (lf 14295916739)) (lf 3416479) (lf 126455514972206)))) (node (node (node (node (lf 1335429) (lf 954862084565925940) (lf 1335429) (lf 1335429)) (node (lf 8781442908838841073806) (lf 6493947545257412608012) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134705007206549) (lf 990896383437815856) (lf 134705007206549) (lf 134705007206549)) (lf 3457325)) (node (node (lf 918813498284261508) (lf 119855224062042) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1531963) (lf 990874390923231246) (lf 1531963) (lf 1531963)) (lf 6376087639) (lf 3441021)) (node (node (lf 499733) (lf 1022408384944848918) (lf 499733) (lf 499733)) (node (lf 55531042086981) (lf 6936804515414115024916) (lf 55531042086981) (lf 55531042086981)) (lf 2056395) (lf 112159112134710)) (node (node (lf 15637749925) (lf 124809335210040) (lf 15637749925) (lf 15637749925)) (node (lf 114912724033677) (lf 990896381692985366) (lf 114912724033677) (lf 114912724033677)) (lf 16443547861) (lf 125353252061284))) (node (node (node (lf 303109) (lf 116555749425206) (lf 303109) (lf 303109)) (node (lf 797232803100295312) (lf 6936768482219049484300) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 122610110881943) (lf 990900782289698876) (lf 122610110881943) (lf 122610110881943)) (lf 3506491)) (node (node (lf 12013707411) (lf 8456732784) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 6936768483318561112078) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 130307766132933) (lf 94566925910060)) (node (node (lf 6375530511) (lf 1022418280818081818) (lf 6375530511) (lf 6375530511)) (node (lf 1630279) (lf 8191291198819703324692) (lf 1630279) (lf 1630279)) (lf 130307430383788) (lf 954865384510095418)) (node (node (lf 12550758539) (lf 124809335308356) (lf 12550758539) (lf 12550758539)) (node (lf 14966988999) (lf 7010510430214329516058) (lf 14966988999) (lf 14966988999)) (lf 16577798361) (lf 837764097147093036))) (node (node (node (lf 1187975) (lf 119859250413626) (lf 1187975) (lf 1187975)) (node (lf 33538661720085) (lf 8191210129628363997196) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549287205854937160) (lf 8191327250706466537534) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3490133)) (node (node (lf 954862087250813060) (lf 1044959917515800588) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12685058221) (lf 999920073085534222) (lf 12685058221) (lf 12685058221)) (lf 9076870068535266394278) (lf 94566456066053)) (node (node (lf 99517413531813) (lf 1022413883442593828) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352521) (lf 8191048005539336503318) (lf 5973352521) (lf 5973352521)) (lf 958547) (lf 14228168788)) (node (node (lf 97318390243469) (lf 138003609256030) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065127054) (lf 7969849208440028119066) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2056411) (lf 98967723868206))) (node (node (node (lf 9597722763) (lf 126458065109076) (lf 9597722763) (lf 9597722763)) (node (lf 9002857884217955877012) (lf 6936642382528994508814) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 122610379350219) (lf 3539303)) (node (node (lf 1269787) (lf 1022413882368851988) (lf 1269787) (lf 1269787)) (node (lf 12819308721) (lf 990876590349172756) (lf 12819308721) (lf 12819308721)) (lf 892971) (lf 98964972421172)) (node (node (lf 2751782949) (lf 1044959919260631078) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 990888685111476246) (lf 14698520779) (lf 14698520779)) (lf 2056403) (lf 15435874311)) (node (node (lf 26941189316623) (lf 7674512144379207122956) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430134419) (lf 990896382632509476) (lf 14430134419) (lf 14430134419)) (lf 3227913) (lf 1026916380069101614)))) (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (node (lf 1450033) (lf 7674539165976971395084) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 990895284463042616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244337)) (node (node (lf 11745222795) (lf 15301853284) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558541550665754) (lf 6125012664882062114830) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 14967062742) (lf 3359103)) (node (node (lf 221207) (lf 1022424877619511318) (lf 221207) (lf 221207)) (node (lf 97926681115943860034904068) (lf 7231970434992514236436) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1941613) (lf 1089590)) (node (node (lf 1400875) (lf 1022425979681292348) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 8191246163922941165590) (lf 130306960629957) (lf 130306960629957)) (lf 8523800679) (lf 8456634375))) (node (node (node (lf 1351813) (lf 15301640246) (lf 1351813) (lf 1351813)) (node (lf 3959873587) (lf 8191147079233580695564) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 8191327249606954909756) (lf 118211661586583) (lf 118211661586583)) (lf 3195205)) (node (node (lf 14161207443) (lf 1022401787203895308) (lf 14161207443) (lf 14161207443)) (node (lf 4094124085) (lf 8191183109130111352846) (lf 4094124085) (lf 4094124085)) (lf 9003074085041039229092) (lf 918828890909671468)) (node (node (lf 2617548835) (lf 1130507970409906202) (lf 2617548835) (lf 2617548835)) (node (lf 15503777987) (lf 8560289130689348747284) (lf 15503777987) (lf 15503777987)) (lf 8523735143) (lf 1026922978548154426)) (node (node (lf 33538393350181) (lf 1022435875957178438) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966988943) (lf 990888685379911706) (lf 14966988943) (lf 14966988943)) (lf 2007225) (lf 117659287601196))) (node (node (node (lf 1187973) (lf 12483264570) (lf 1187973) (lf 1187973)) (node (lf 103915996995749) (lf 8560172032700990390284) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384981) (lf 7969930296323065118788) (lf 14564384981) (lf 14564384981)) (lf 3359067)) (node (node (lf 118207768879251) (lf 1022408384407977998) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228341815) (lf 7010438369321756573716) (lf 4228341815) (lf 4228341815)) (lf 62129454243941) (lf 837765197128482862)) (node (node (lf 8412490009117514285188) (lf 1022424878559035428) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399367) (lf 6494001593950499291158) (lf 14027399367) (lf 14027399367)) (lf 679987) (lf 116556554731525)) (node (node (lf 130304007577741) (lf 5534662810227242549260) (lf 130304007577741) (lf 130304007577741)) (node (lf 184725470322760) (lf 8191246166121964421146) (lf 184725470322760) (lf 184725470322760)) (lf 1711436586065756220) (lf 837765192095285294))) (node (node (node (lf 10403045515) (lf 116556689178708) (lf 10403045515) (lf 10403045515)) (node (lf 31339772698647) (lf 8191020979543525720078) (lf 31339772698647) (lf 31339772698647)) (lf 122610245066907) (lf 3375473)) (node (node (lf 6107389979) (lf 1022421578950361108) (lf 6107389979) (lf 6107389979)) (node (lf 1548473) (lf 7010501419716539875348) (lf 1548473) (lf 1548473)) (lf 109412288176133264657432618) (lf 954862085975212084)) (node (node (lf 3288670245) (lf 1022421580829409328) (lf 3288670245) (lf 3288670245)) (node (lf 1663115) (lf 7674674279463350894614) (lf 1663115) (lf 1663115)) (lf 1728691) (lf 917511)) (node (node (lf 97318524510375) (lf 8559955859918876213260) (lf 97318524510375) (lf 97318524510375)) (node (lf 48933972254741) (lf 8560081975002093977638) (lf 48933972254741) (lf 48933972254741)) (lf 3195149) (lf 95665968250926)))) (node (node (node (node (lf 1597579) (lf 1026919679543509044) (lf 1597579) (lf 1597579)) (node (lf 1369155862660497448) (lf 8559982881516640485388) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 52232775721031) (lf 8191210153817619808312) (lf 52232775721031) (lf 52232775721031)) (lf 3424567)) (node (node (lf 14026940559) (lf 1015920) (lf 14026940559) (lf 14026940559)) (node (lf 105016045559963) (lf 7010456380421731205134) (lf 105016045559963) (lf 105016045559963)) (lf 1892579) (lf 3473791)) (node (node (lf 188431) (lf 124809334931478) (lf 188431) (lf 188431)) (node (lf 125907840311491) (lf 8560136008302017871892) (lf 125907840311491) (lf 125907840311491)) (lf 8389501029) (lf 8926396470)) (node (node (lf 11745468587) (lf 1022424880303865918) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 990910675344359446) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7986798647) (lf 6862999537914772619308))) (node (node (node (lf 188423) (lf 1032246) (lf 188423) (lf 188423)) (node (lf 12550824099) (lf 7010609501709550452748) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 8560289152679581302844) (lf 135804116066455) (lf 135804116066455)) (lf 3211591)) (node (node (lf 5704687637) (lf 1022420478901846028) (lf 5704687637) (lf 5704687637)) (node (lf 8389107771) (lf 8191201123528620867598) (lf 8389107771) (lf 8389107771)) (lf 57731273252903) (lf 11543814188)) (node (node (lf 11476983971) (lf 1130517866014703642) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 6789095455934860443670) (lf 1646665) (lf 1646665)) (lf 16040911023) (lf 102263507877946)) (node (node (lf 90673421238059478307651620) (lf 1022435876628267088) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 16040845511) (lf 7674692296060883664922) (lf 16040845511) (lf 16040845511)) (lf 1908921) (lf 11543642156))) (node (node (node (lf 1253521) (lf 102263038115898) (lf 1253521) (lf 1253521)) (node (lf 103916265447573) (lf 8191291194421656813580) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564368537) (lf 8560226107782356140102) (lf 14564368537) (lf 14564368537)) (lf 3318163)) (node (node (lf 117657878806662) (lf 124809334865934) (lf 117657878806662) (lf 117657878806662)) (node (lf 8523341883) (lf 6051225691885624573972) (lf 8523341883) (lf 8523341883)) (lf 13282128667113555558440) (lf 11678031918)) (node (node (lf 56628540203047) (lf 1044959919126413348) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270277) (lf 7674593214670058078230) (lf 14564270277) (lf 14564270277)) (lf 2007267) (lf 14362402902)) (node (node (lf 6936768500368374268044) (lf 5534689831825006821388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839167571) (lf 6789194542823244169252) (lf 5839167571) (lf 5839167571)) (lf 14093884496544902529086) (lf 837765195719196718))) (node (node (node (lf 13624369291) (lf 14362312790) (lf 13624369291) (lf 13624369291)) (node (lf 1405154423445291048) (lf 6493929531958414721038) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 9224371956933029609626) (lf 3424627)) (node (node (lf 119857170497674) (lf 1022435872601735188) (lf 119857170497674) (lf 119857170497674)) (node (lf 4765294659) (lf 7010510426915794632724) (lf 4765294659) (lf 4765294659)) (lf 1941707) (lf 1026919680013271092)) (node (node (lf 7046832169) (lf 1022435874480783408) (lf 7046832169) (lf 7046832169)) (node (lf 44535388872717) (lf 8560117995003019984918) (lf 44535388872717) (lf 44535388872717)) (lf 8389566549) (lf 1015815)) (node (node (lf 131403519221927) (lf 6493929530858903093260) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544308436063486509076) (lf 990896382766727206) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3375389) (lf 98964368441396))))) (node (node (node (node (node (lf 548871) (lf 837768495193604148) (lf 548871) (lf 548871)) (node (lf 105015105872015) (lf 7969669056758351577100) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311307415701) (lf 8560118009296671146032) (lf 119311307415701) (lf 119311307415701)) (lf 3490079)) (node (node (lf 112711552835723) (lf 14630748250) (lf 112711552835723) (lf 112711552835723)) (node (lf 12416622761) (lf 7305586271203111387150) (lf 12416622761) (lf 12416622761)) (lf 14832845004) (lf 3375485)) (node (node (lf 221197) (lf 1022401787874983958) (lf 221197) (lf 221197)) (node (lf 14161600707) (lf 7231916391796985692180) (lf 14161600707) (lf 14161600707)) (lf 1958059) (lf 98964502642695)) (node (node (lf 15637749927) (lf 1022421581366280248) (lf 15637749927) (lf 15637749927)) (node (lf 112713566560397) (lf 7231979443291280621590) (lf 112713566560397) (lf 112713566560397)) (lf 2007269) (lf 125353251962980))) (node (node (node (lf 1089541) (lf 12482723894) (lf 1089541) (lf 1089541)) (node (lf 11879702673) (lf 7010510422517748121612) (lf 11879702673) (lf 11879702673)) (node (lf 119311441748119) (lf 990896384243122236) (lf 119311441748119) (lf 119311441748119)) (lf 3309881)) (node (node (lf 1543675923) (lf 125352782299236) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 990876589946519566) (lf 105015911211163) (lf 105015911211163)) (lf 107598678076773038304280644) (lf 810742494416699397)) (node (node (lf 778303) (lf 1022407285701640218) (lf 778303) (lf 778303)) (node (lf 8412634141899923931268) (lf 990899680093700116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906676941) (lf 9060728886)) (node (node (lf 12550791339) (lf 1022425980218163268) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898083468) (lf 6789140494130157486106) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2023657) (lf 102266124582956))) (node (node (node (lf 1368199) (lf 116560715481146) (lf 1368199) (lf 1368199)) (node (lf 33538930286629) (lf 8560136003903971360780) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061472918) (lf 990906279982137406) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260753)) (node (node (lf 954846693886673028) (lf 124809334849548) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107381) (lf 8191237152325639897102) (lf 12685107381) (lf 12685107381)) (lf 128108608413863) (lf 94566926385196)) (node (node (lf 88253503491431971867082756) (lf 1130525562596212762) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 7674539171474529533974) (lf 5436416069) (lf 5436416069)) (lf 13577312605488510992432) (lf 112157702848519)) (node (node (lf 95119232770189) (lf 1022439175700070488) (lf 95119232770189) (lf 95119232770189)) (node (lf 999913480043151502) (lf 7231979445490303877146) (lf 999913480043151502) (lf 999913480043151502)) (lf 1040507) (lf 94566456623148))) (node (node (node (lf 1646761) (lf 117661971955796) (lf 1646761) (lf 1646761)) (node (lf 9002857885867424759972) (lf 5682263785514463297550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 12765696388194831515674) (lf 3408231)) (node (node (lf 14563877013) (lf 1022407285298987028) (lf 14563877013) (lf 14563877013)) (node (lf 12819325103) (lf 7231817312605183361044) (lf 12819325103) (lf 12819325103)) (lf 909421) (lf 95665967710215)) (node (node (lf 1035923583082487942) (lf 1022424878693253158) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6107537483) (lf 6789194535126662774806) (lf 6107537483) (lf 6107537483)) (lf 2023635) (lf 119855089664005)) (node (node (lf 8707709976289488437388) (lf 6936642381429482881036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 8560118002699601379364) (lf 14295916691) (lf 14295916691)) (lf 3514795) (lf 11677859886)))) (node (node (node (node (lf 1597573) (lf 117659824472116) (lf 1597573) (lf 1597573)) (node (lf 8781505959783715651726) (lf 6789095450437302304780) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9003002018649834406084) (lf 8191210149419573297200) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522861)) (node (node (lf 918828891447050372) (lf 126459138850916) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 34638710399003) (lf 8191029986742780477454) (lf 34638710399003) (lf 34638710399003)) (lf 8523604059) (lf 3473789)) (node (node (lf 499725) (lf 1022413882503069718) (lf 499725) (lf 499725)) (node (lf 97926090784102505085681668) (lf 990893083023835156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2056363) (lf 116557158711350)) (node (node (lf 12416589993) (lf 1044959920468590648) (lf 12416589993) (lf 12416589993)) (node (lf 130306960662733) (lf 8191210135125922136086) (lf 130306960662733) (lf 130306960662733)) (lf 16443547829) (lf 126452763705446))) (node (node (node (lf 565253) (lf 14362001462) (lf 565253) (lf 565253)) (node (lf 1466419) (lf 7010555458514021908492) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 990906279847919676) (lf 119311441649815) (lf 119311441649815)) (lf 3522875)) (node (node (lf 14161191059) (lf 666609717308719116) (lf 14161191059) (lf 14161191059)) (node (lf 9224218816401005428890) (lf 7010555459613533536270) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 130307766132901) (lf 837764092583575557)) (node (node (lf 6375858199) (lf 1022420479841370138) (lf 6375858199) (lf 6375858199)) (node (lf 12027664485213765386246) (lf 8191327227616722354196) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7584211047) (lf 12482723845)) (node (node (lf 1417261) (lf 1022439174357893188) (lf 1417261) (lf 1417261)) (node (lf 16040730823) (lf 8191102050933888303130) (lf 16040730823) (lf 16040730823)) (lf 16577798329) (lf 918828889500385324))) (node (node (node (lf 1253511) (lf 981886981804605498) (lf 1253511) (lf 1253511)) (node (lf 93091568025198314593337380) (lf 8560145011103226118156) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549287205854937160) (lf 999920076306759742) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3227993)) (node (node (lf 1237015) (lf 1022399588314824718) (lf 1237015) (lf 1237015)) (node (lf 103916332548268) (lf 8560289127390813863950) (lf 103916332548268) (lf 103916332548268)) (lf 9076843046387410583718) (lf 94566456066055)) (node (node (lf 125905692598437) (lf 1022418281489170468) (lf 125905692598437) (lf 125905692598437)) (node (lf 7047094345) (lf 8559982887014198624278) (lf 7047094345) (lf 7047094345)) (lf 958515) (lf 14228185172)) (node (node (lf 130304007577765) (lf 127558584336488) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071978770662473870) (lf 990896381961420826) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2056379) (lf 8412526041208705155118))) (node (node (node (lf 10403029131) (lf 14227996756) (lf 10403029131) (lf 10403029131)) (node (lf 9002857885867424645268) (lf 7010429358823966933006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 122610379350171) (lf 3309929)) (node (node (lf 483355) (lf 1022418280415428628) (lf 483355) (lf 483355)) (node (lf 1564857) (lf 8191048004439824875540) (lf 1564857) (lf 1564857)) (lf 909387) (lf 837768490630152197)) (node (node (lf 3288670247) (lf 1022418282294476848) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 8191147084731138834454) (lf 13758980235) (lf 13758980235)) (lf 2056371) (lf 15436144742)) (node (node (lf 34637904994319) (lf 7969660049559096819724) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698569923) (lf 8191210142822503530532) (lf 14698569923) (lf 14698569923)) (lf 3260681) (lf 1026916381008625710)))) (node (node (node (node (lf 1597575) (lf 12080513076) (lf 1597575) (lf 1597575)) (node (lf 62125695688749) (lf 7969687071156861091852) (lf 62125695688749) (lf 62125695688749)) (node (lf 9003002017000365523092) (lf 8560136028093227171896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3309873)) (node (node (lf 783705509597364358) (lf 15435956326) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 94905178124558541550600218) (lf 6493947546356924235790) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 827491) (lf 3383707)) (node (node (lf 221199) (lf 1022425977131155478) (lf 221199) (lf 221199)) (node (lf 112713432342723) (lf 7674692292762348781588) (lf 112713432342723) (lf 112713432342723)) (lf 7584194661) (lf 1105974)) (node (node (lf 3154485291) (lf 124809335242812) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 990906277297782806) (lf 121509793800333) (lf 121509793800333)) (lf 8523800663) (lf 95669054717996))) (node (node (node (lf 1613957) (lf 15435874358) (lf 1613957) (lf 1613957)) (node (lf 12550840499) (lf 6936804511016068513804) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068487) (lf 8560262131081817030716) (lf 135804653068487) (lf 135804653068487)) (lf 3227973)) (node (node (lf 12013756563) (lf 1022407284762116108) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860085) (lf 7010609502809062080526) (lf 68723570860085) (lf 68723570860085)) (lf 8707908163813707907236) (lf 918828887084204039)) (node (node (lf 11208532131) (lf 1022424877887946778) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 6051225692985136201750) (lf 127008023044291) (lf 127008023044291)) (lf 7449927727) (lf 102262098051077)) (node (node (lf 26941055082509) (lf 124809335324742) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730767) (lf 6936804518712649908250) (lf 16040730767) (lf 16040730767)) (lf 16443580633) (lf 963864885774172204))) (node (node (node (lf 1253509) (lf 12483280954) (lf 1253509) (lf 1253509)) (node (lf 103915996995733) (lf 990900779068473356) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384969) (lf 8560226106682844512324) (lf 14564384969) (lf 14564384969)) (lf 3391835)) (node (node (lf 83573018345606) (lf 1022420479036063758) (lf 83573018345606) (lf 83573018345606)) (node (lf 69823216705591) (lf 7674521155976508391444) (lf 69823216705591) (lf 69823216705591)) (lf 57731273498697) (lf 918829990421299246)) (node (node (lf 8412526037914533249156) (lf 1022425978070679588) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270279) (lf 6789149499130388987926) (lf 14564270279) (lf 14564270279)) (lf 111830139851395718072385586) (lf 116557159039060)) (node (node (lf 103915460010125) (lf 7010402336126691033100) (lf 103915460010125) (lf 103915460010125)) (node (lf 1513271052884082760) (lf 990906277566218266) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 1711436586065690684) (lf 11677384750))) (node (node (node (lf 11476787339) (lf 119861129461846) (lf 11476787339) (lf 11476787339)) (node (lf 34638307581975) (lf 8559955861018387841038) (lf 34638307581975) (lf 34638307581975)) (lf 122610245001371) (lf 3408241)) (node (node (lf 120409073868947) (lf 1022424877485293588) (lf 120409073868947) (lf 120409073868947)) (node (lf 1548465) (lf 990882087907393556) (lf 1548465) (lf 1548465)) (lf 1958125) (lf 12080021509)) (node (node (lf 3825541157) (lf 1022424879364341808) (lf 3825541157) (lf 3825541157)) (node (lf 14698504387) (lf 7969822184643240591382) (lf 14698504387) (lf 14698504387)) (lf 9224480056518695862450) (lf 1106032)) (node (node (lf 97318524510351) (lf 5682272791614206427148) (lf 97318524510351) (lf 97318524510351)) (node (lf 12544182333624451366932) (lf 6936804525309719674918) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3178773) (lf 95665968349230)))) (node (node (node (node (lf 1335443) (lf 1035926878798266420) (lf 1335443) (lf 1335443)) (node (lf 1369155862660481064) (lf 6789140486433576091660) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 52232775720983) (lf 8560145035292481929272) (lf 52232775720983) (lf 52232775720983)) (lf 3522871)) (node (node (lf 11879456909) (lf 1032304) (lf 11879456909) (lf 11879456909)) (node (lf 103916399648923) (lf 7231817309306648477710) (lf 103916399648923) (lf 103916399648923)) (lf 1859779) (lf 3506559)) (node (node (lf 516119) (lf 138003474464790) (lf 516119) (lf 516119)) (node (lf 125908377182403) (lf 7674701299961603538964) (lf 125908377182403) (lf 125908377182403)) (lf 7315693645) (lf 7516635143)) (node (node (lf 11611234467) (lf 124809335259198) (lf 11611234467) (lf 11611234467)) (node (lf 8117504253868195217548) (lf 8191327228716233981974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7986667575) (lf 98967589650476))) (node (node (node (lf 319495) (lf 1035953265466703926) (lf 319495) (lf 319495)) (node (lf 12550824083) (lf 7674692288364302270476) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061571270) (lf 7305793463174249873470) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260743)) (node (node (lf 10182981059645083369476) (lf 1022421578413490188) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4094074925) (lf 7674701296663068655630) (lf 4094074925) (lf 4094074925)) (lf 108203214782563847118798918) (lf 11543085063)) (node (node (lf 12013854883) (lf 1022435873004388378) (lf 12013854883) (lf 12013854883)) (node (lf 4899528773) (lf 6936669408524805292054) (lf 4899528773) (lf 4899528773)) (lf 1958063) (lf 954875280114745420)) (node (node (lf 90673421238059478307651596) (lf 124809335406672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966907023) (lf 7969840201240773361690) (lf 14966907023) (lf 14966907023)) (lf 1777849) (lf 11543740460))) (node (node (node (lf 1384593) (lf 117661435084876) (lf 1384593) (lf 1384593)) (node (lf 101716973625493) (lf 8191327223218675843084) (lf 101716973625493) (lf 101716973625493)) (node (lf 977398781112287384) (lf 8560262136579375169606) (lf 977398781112287384) (lf 977398781112287384)) (lf 3514795)) (node (node (lf 10268893333) (lf 138003474399246) (lf 10268893333) (lf 10268893333)) (node (lf 4228309039) (lf 6493947549655459119124) (lf 4228309039) (lf 4228309039)) (lf 15638257893) (lf 11678048302)) (node (node (lf 127005338427555) (lf 1022413883576811558) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012101) (lf 7969741119849947774998) (lf 15638012101) (lf 15638012101)) (lf 2007251) (lf 117655261069317)) (node (node (lf 8707709976289488486564) (lf 5682263784414951669772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 8191147092427720228900) (lf 6107603027) (lf 6107603027)) (lf 14093884496544902398014) (lf 837765196658720814))) (node (node (node (lf 7453250302387237781643) (lf 14362329174) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 171527639580712) (lf 6789077437138304417806) (lf 171527639580712) (lf 171527639580712)) (lf 9224362949183415074970) (lf 3252619)) (node (node (lf 119859250946194) (lf 124809334915092) (lf 119859250946194) (lf 119859250946194)) (node (lf 5033730115) (lf 8191102047635353419796) (lf 5033730115) (lf 5033730115)) (lf 1941675) (lf 98964972896308)) (node (node (lf 7046897705) (lf 124809335144496) (lf 7046897705) (lf 7046897705)) (node (lf 12249124496039062568972) (lf 7010609507207108591638) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 8389566517) (lf 1106044)) (node (node (lf 105015240155279) (lf 6789077436038792790028) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311307530389) (lf 8191210143922015158310) (lf 119311307530389) (lf 119311307530389)) (lf 3440925) (lf 98964502659124))))) (node (node (node (node (node (lf 1138821) (lf 918833287546896436) (lf 1138821) (lf 1138821)) (node (lf 7010555477762724118670) (lf 990874390789013516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704738771093) (lf 990895283926171696) (lf 134704738771093) (lf 134704738771093)) (lf 3195173)) (node (node (lf 112711552868493) (lf 14630764634) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515689) (lf 7674521152677973508110) (lf 1515689) (lf 1515689)) (lf 14832795852) (lf 3391869)) (node (node (lf 499739) (lf 1130488178931875862) (lf 499739) (lf 499739)) (node (lf 8338874188302428700867) (lf 990888684977258516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1859787) (lf 102258474139653)) (node (node (lf 11879653541) (lf 1022424879901212728) (lf 11879653541) (lf 11879653541)) (node (lf 121510062301381) (lf 7674701301061115166742) (lf 121510062301381) (lf 121510062301381)) (lf 2007253) (lf 125351842578439))) (node (node (node (lf 106501) (lf 102263037575222) (lf 106501) (lf 106501)) (node (lf 11879686313) (lf 990883186882166796) (lf 11879686313) (lf 11879686313)) (node (lf 122610110881991) (lf 8191210156016643063868) (lf 122610110881991) (lf 122610110881991)) (lf 3359035)) (node (node (lf 10134659219) (lf 126452293828710) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 8191048001141289992206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 107598678076773038304280612) (lf 810742499852582956)) (node (node (lf 1812127759) (lf 1022408385213284378) (lf 1812127759) (lf 1812127759)) (node (lf 8412670170696942895236) (lf 8191246162823429537812) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676909) (lf 918836583665713157)) (node (node (lf 11745452171) (lf 1022431477776384068) (lf 11745452171) (lf 11745452171)) (node (lf 14966989003) (lf 7010501423015074758682) (lf 14966989003) (lf 14966989003)) (lf 2023641) (lf 837764096207568940))) (node (node (node (lf 1630343) (lf 954865383100809274) (lf 1630343) (lf 1630343)) (node (lf 33538930286613) (lf 7674701295563557027852) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798001593970114710) (lf 8191291221909447508030) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3342673)) (node (node (lf 7822230218758660702340) (lf 1022439170599796748) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685107373) (lf 8560226076996030562318) (lf 12685107373) (lf 12685107373)) (lf 135805189808295) (lf 94565516541959)) (node (node (lf 99517413499043) (lf 1044959918455324698) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973286981) (lf 7969687076654419230742) (lf 5973286981) (lf 5973286981)) (lf 13577312605488510795824) (lf 112158508154885)) (node (node (lf 103915460059277) (lf 1044959922616074328) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074081079438) (lf 7305766421785276301338) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 1007707) (lf 94566456721452))) (node (node (node (lf 7379454317793767374980) (lf 119860995244116) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9002857885867424759956) (lf 6124985643284297842702) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 104576584825607806998102042) (lf 3424615)) (node (node (lf 14564139161) (lf 1022408384810631188) (lf 14564139161) (lf 14564139161)) (node (lf 12819316910) (lf 7674539170375017906196) (lf 12819316910) (lf 12819316910)) (lf 893027) (lf 95666572345390)) (node (node (lf 1035923583015338118) (lf 1022425978204897318) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679563) (lf 6936768487716607623190) (lf 1679563) (lf 1679563)) (lf 2023603) (lf 15301910628)) (node (node (lf 1433647) (lf 7010429357724455305228) (lf 1433647) (lf 1433647)) (node (lf 14698602707) (lf 990895283120865316) (lf 14698602707) (lf 14698602707)) (lf 3383707) (lf 11677958190)))) (node (node (node (node (lf 1138823) (lf 963869283820683316) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715618958) (lf 6936669403027247153164) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117540287063797563540) (lf 999920075367235632) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3457327)) (node (node (lf 918828891648401540) (lf 15301738596) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34638576050203) (lf 8559964868217642598414) (lf 34638576050203) (lf 34638576050203)) (lf 8523604055) (lf 3506557)) (node (node (lf 4093812749) (lf 1022420479572934678) (lf 4093812749) (lf 4093812749)) (node (lf 97926681079912863791333380) (lf 8191183112428646236180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1663147) (lf 117656670355510)) (node (node (lf 15637815465) (lf 1022421581634715708) (lf 15637815465) (lf 15637815465)) (node (lf 121510062301325) (lf 8191237156723686408214) (lf 121510062301325) (lf 121510062301325)) (lf 16443416757) (lf 126452897923174))) (node (node (node (lf 1155205) (lf 1035945568885194806) (lf 1155205) (lf 1155205)) (node (lf 3691421747) (lf 7231916387398939181068) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 8191291220809935880252) (lf 135804250415255) (lf 135804250415255)) (lf 3350935)) (node (node (lf 10403111059) (lf 1022398488668962828) (lf 10403111059) (lf 10403111059)) (node (lf 9224227823600260169882) (lf 990888684574605326) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 128108474179749) (lf 837764097616855084)) (node (node (lf 6375858191) (lf 1130506870898262042) (lf 6375858191) (lf 6375858191)) (node (lf 13490512067) (lf 999920073488187412) (lf 13490512067) (lf 13490512067)) (lf 8523751535) (lf 12483338298)) (node (node (lf 26941055131685) (lf 1044959921273897028) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027382927) (lf 6936768489915630878746) (lf 14027382927) (lf 14027382927)) (lf 2007273) (lf 116559775957036))) (node (node (node (lf 1384583) (lf 126456320278586) (lf 1384583) (lf 1384583)) (node (lf 93091568025196665124454420) (lf 7674728317161321299980) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 189121973370952) (lf 1044956072580546622) (lf 189121973370952) (lf 189121973370952)) (lf 3277145)) (node (node (lf 5838921751) (lf 1022401787338113038) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 6051207677487115059220) (lf 1564735) (lf 1564735)) (lf 9076870067985174806694) (lf 810743599364210734)) (node (node (lf 125906229502117) (lf 1022420480512458788) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047159881) (lf 990882088041611286) (lf 7047159881) (lf 7047159881)) (lf 974931) (lf 1026937272199315540)) (node (node (lf 103915728511117) (lf 1044959923018727518) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 8191210137324945391642) (lf 1712209) (lf 1712209)) (lf 1711436586065756268) (lf 810743597954924590))) (node (node (node (lf 11476770955) (lf 14228095060) (lf 11476770955) (lf 11476770955)) (node (lf 34638441930791) (lf 7674512145478718750734) (lf 34638441930791) (lf 34638441930791)) (lf 121510733439131) (lf 3457387)) (node (node (lf 745499) (lf 846758100450377748) (lf 745499) (lf 745499)) (node (lf 1564849) (lf 8559982885914686996500) (lf 1564849) (lf 1564849)) (lf 909355) (lf 918833285130780677)) (node (node (lf 3825541159) (lf 1022420481317765168) (lf 3825541159) (lf 3825541159)) (node (lf 1663171) (lf 6936804516513626652694) (lf 1663171) (lf 1663171)) (lf 1859795) (lf 917509)) (node (node (lf 34637770711055) (lf 990873291277369356) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698569875) (lf 6789194543922755797030) (lf 14698569875) (lf 14698569875)) (lf 3293449) (lf 1035923579323858990)))) (node (node (node (node (lf 1204363) (lf 12080611380) (lf 1204363) (lf 1204363)) (node (lf 62125695688745) (lf 990876589812301836) (lf 62125695688745) (lf 62125695688745)) (node (lf 9003002018649834291348) (lf 7674701319752812838968) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3424565)) (node (node (lf 9731956877) (lf 15436054630) (lf 9731956877) (lf 9731956877)) (node (lf 94905178115550791936065562) (lf 6789095451536813932558) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 843875) (lf 3408255)) (node (node (lf 516123) (lf 1022431474689376278) (lf 516123) (lf 516123)) (node (lf 117111478853827) (lf 990895282047123476) (lf 117111478853827) (lf 117111478853827)) (lf 8389533805) (lf 125353251864630)) (node (node (lf 3959791659) (lf 138003474776124) (lf 3959791659) (lf 3959791659)) (node (lf 130305886822541) (lf 8191291199919214952470) (lf 130305886822541) (lf 130305886822541)) (lf 8523800631) (lf 783720900679024684))) (node (node (node (lf 1105927) (lf 917558) (lf 1105927) (lf 1105927)) (node (lf 12148170915) (lf 7010591487311040937996) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 999920076172542012) (lf 122609976533143) (lf 122609976533143)) (lf 3293509)) (node (node (lf 14161240211) (lf 1022408384273760268) (lf 14161240211) (lf 14161240211)) (node (lf 4094124077) (lf 7674692289463813898254) (lf 4094124077) (lf 4094124077)) (lf 9003056068993060733092) (lf 954857687928700972)) (node (node (lf 11476967587) (lf 1022425977399590938) (lf 11476967587) (lf 11476967587)) (node (lf 15503909063) (lf 6125012669280108625942) (lf 15503909063) (lf 15503909063)) (lf 8523735087) (lf 102263507779642)) (node (node (lf 33538393350157) (lf 1022439174492110918) (lf 33538393350157) (lf 33538393350157)) (node (lf 13624729743) (lf 7010591495007622332442) (lf 13624729743) (lf 13624729743)) (lf 16443580601) (lf 125355869110316))) (node (node (node (lf 1384581) (lf 1026922978078392378) (lf 1384581) (lf 1384581)) (node (lf 99517816152213) (lf 8191246158425383026700) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384921) (lf 8560262135479863541828) (lf 14564384921) (lf 14564384921)) (lf 3490139)) (node (node (lf 963853893275631750) (lf 1022424877082640398) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228341807) (lf 990874391325884436) (lf 4228341807) (lf 4228341807)) (lf 62129454243913) (lf 954858787440328750)) (node (node (lf 8412526040113556504708) (lf 1022435873675477028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012103) (lf 6936723451720333836310) (lf 15638012103) (lf 15638012103)) (lf 2023669) (lf 14362001413)) (node (node (lf 130303739076749) (lf 990869992742436876) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432081) (lf 999920073890840602) (lf 14027432081) (lf 14027432081)) (lf 14020088513050675347516) (lf 95665967775790))) (node (node (node (lf 13624270987) (lf 125358687682646) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730988573316399126) (lf 5682272792713718054926) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 9224371956933029675210) (lf 3457393)) (node (node (lf 120409073868939) (lf 1022425976996937748) (lf 120409073868939) (lf 120409073868939)) (node (lf 1515697) (lf 8191093040436098662420) (lf 1515697) (lf 1515697)) (lf 1941731) (lf 12080685108)) (node (node (lf 7046766629) (lf 1022425978875985968) (lf 7046766629) (lf 7046766629)) (node (lf 14698504331) (lf 990893083158052886) (lf 14698504331) (lf 14698504331)) (lf 2007157) (lf 1015813)) (node (node (lf 105015240155303) (lf 6051207673089068548108) (lf 105015240155303) (lf 105015240155303)) (node (lf 12544308436063486623764) (lf 8560118003799113007142) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3277077) (lf 837768490630168628)))) (node (node (node (node (lf 1597587) (lf 98964503134260) (lf 1597587) (lf 1597587)) (node (lf 97318524526761) (lf 6936714439023520940044) (lf 97318524526761) (lf 97318524526761)) (node (lf 48934106488855) (lf 8191291218610912624696) (lf 48934106488855) (lf 48934106488855)) (lf 3211577)) (node (node (lf 14026940557) (lf 1032316) (lf 14026940557) (lf 14026940557)) (node (lf 103916399583387) (lf 7305604285601620901902) (lf 103916399583387) (lf 103916399583387)) (lf 1859747) (lf 3539327)) (node (node (lf 778263) (lf 1022439171270885398) (lf 778263) (lf 778263)) (node (lf 117111747322053) (lf 990896381558767636) (lf 117111747322053) (lf 117111747322053)) (lf 7315693613) (lf 8321941509)) (node (node (lf 12550774955) (lf 138003474792510) (lf 12550774955) (lf 12550774955)) (node (lf 8707800064226900869260) (lf 999920073622405142) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023655) (lf 810742499248603180))) (node (node (node (lf 581639) (lf 125352782102582) (lf 581639) (lf 581639)) (node (lf 837768498751226002) (lf 7969840193544191967244) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8191327264458147414166) (lf 7969876249829001691198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3342663)) (node (node (lf 117110136283283) (lf 1022424876948422668) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723570810925) (lf 7969849201842958352398) (lf 68723570810925) (lf 68723570810925)) (lf 108203214782563847118798886) (lf 1026915281966759980)) (node (node (lf 8338730055520019054755) (lf 1130522264061280282) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416071) (lf 7010456384819777716246) (lf 5436416071) (lf 5436416071)) (lf 62129856716849) (lf 13691314252)) (node (node (lf 90673421238057828838834188) (lf 1022439175163199568) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040648847) (lf 990895282449776666) (lf 16040648847) (lf 16040648847)) (lf 15638143161) (lf 11543756844))) (node (node (node (lf 1646737) (lf 13691125836) (lf 1646737) (lf 1646737)) (node (lf 134702591025301) (lf 999920072951316492) (lf 134702591025301) (lf 134702591025301)) (node (lf 12765696389844703002698) (lf 8560262142076933308496) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3391845)) (node (node (lf 12416393367) (lf 1130525561790906382) (lf 12416393367) (lf 12416393367)) (node (lf 69823216672815) (lf 6789095454835348815892) (lf 69823216672815) (lf 69823216672815)) (lf 15638241481) (lf 1026916381478387758)) (node (node (lf 783718705347707014) (lf 1022418281623388198) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564335817) (lf 990883187553255446) (lf 14564335817) (lf 14564335817)) (lf 2007219) (lf 117656670568534)) (node (node (lf 8707655931444491223180) (lf 6051198665889813790732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430150867) (lf 8560081973902582349860) (lf 14430150867) (lf 14430150867)) (lf 14093884496544365527102) (lf 116559910174766))) (node (node (node (lf 1155085) (lf 1026938370301657174) (lf 1155085) (lf 1155085)) (node (lf 171527639564328) (lf 6936651389728249266190) (lf 171527639564328) (lf 171527639564328)) (lf 9224371956382669815962) (lf 3449251)) (node (node (lf 119859250946186) (lf 138003474448404) (lf 119859250946186) (lf 119859250946186)) (node (lf 13356277955) (lf 6789194534027151147028) (lf 13356277955) (lf 13356277955)) (lf 1958115) (lf 98964368424965)) (node (node (lf 11342766245) (lf 1022439173015715888) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301387) (lf 7674692293861860409366) (lf 121510062301387) (lf 121510062301387)) (lf 7852564565) (lf 1089662)) (node (node (lf 131403519221903) (lf 6936651388628737638412) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330785941) (lf 8191246172719034187814) (lf 121510330785941) (lf 121510330785941)) (lf 3473693) (lf 102266661453876))))))
set_option maxRecDepth 524288 in
private def p22037 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4fe24f813e860f127418340c980620322062c0310189030e01880c2899f126c26740d78086035a06dc04301b5036602180d8812b010404a408f805e023a063c031018d035602180d4819700c406544b3893212ca25bc499096d133624d84cc8997126c26544c9893613220a8c03302a10556019815482af00cc0ab4325806a0c92191c03506450ca601a8328864f00d419342a78b9a0a9a154c5cd05510aae2e682aa855b17341564c798b8631e225ac499096912e624c84b89a3b172c68e4d4180663502696c5cb1a5931b601a8c6c9ab70b8c2478d4c80ef025403a80770a21356623680fc860b0ce424e83050ae9355e28481ab035215d46aac3e907d6008a6a9c5090a0e01f46784d51808201141054d4f8a3e050c0dd4885891a22126a6c5350b26178233dc01b06e619ea6a5c3df082535265248109163d351e0818109142d35162c383e10ae9350e597810914bd3506027801302a9334e007801101f530fe14182628baf170c2eb44bf892e14d42cd815b097d176e2e185da975315e428d85d18b861742305c6790c152c8e01880330b1232222e9c5c30ba52be65d4810315f1176e2e88cd30bb5293659181091499189e0818109141d175e2eb8626987b08fc2ba4b85987e30f420f8b849a7f050c4a74d3d82d625aa69dc4530879198e33c8662897b14cc25e45eb8cfa17ac02443d387a6173e2e780488d0315e428d849504d2099c0a082b1094e1744330c6610cfe1a2a2fcc6810bf134e63d082b50f5533661a384508cf70ce41e6461b8cfe186a2aac67f0cf61552326c67d0c9917ce34185f298df09cc2f641fb88a201240fd864e8b9f173c2f546098c9a173e33e864281ff19f430440fd81fe005c07e44e998de15ec27485ce882f0dc466c440f881e157420b4d37860a0bfc2064659847a08ec67b462d8c5a18c432c4d298b3a34a269ac6310c5919a633c866899c3172416a8ce08d27172411982d30521176e34986270b8a176c2a882909a67324c3424d318a8a084c1044d2f8b2614cc2ec4d2d8a0e15bc23e4d2b86e21442694c0cf04ed118e68884629a4f157c11d840d0632008a692c53d0a21348e19083a29a43042c58f4d1f86ba019a68ec36b07c2120423e4c698b9a319c1568c69047608f467e4d1b83f60122633c5cd0a1e06a40d58c668c4319f43104d198ca2189632d86248bcf14bc2f3466f8a5e1762279c66f09e533e62e68573047608f467c847e8d0f173423c8573055d178e2f1868699e717340d282e50555335e0d285108bcf171c68885e708c5194e2af85730821179e32985d90bce152466b46958d2a194a231c5c708c611842768cf29a2f14dc64b4c8f8b9a03dc1bb8c8f1a29177e2e285de9a2b17340d580f70559344e2cb85dc9a23170c34986970bce178c34286551a21130e02484c304fd3446231846109d2152c2e74d0f815e03ea686c0af01b511161f183e5004510fe2228565087d342e29b85c50b2e0b7c2ed4d0986e60dbc0114d078b8a173c6718d058b8a164c29985da8983125c2604d03893614e419b85a3099d34061b38cba8caf06140bf84b28bcb179432b4cff8d12195267ec37719f133ee03d80f519f30dd40114cf786da0da40114c919922195267ac01f01f5199e333869899e7153c2ec4cf1893a127c01146418cf21902677c5450d0e1a2433a4be182fa05dc5f04ced98d619ca65dc529197533ae1b285c50d2e178c32a86930bce1a142e7854b08bd33a62978ce78b8a176a672c4990a4e32ea671ccd30d25199e33f866683e3065410a81f099c308cc1484cdf81c2035266ec51719b7170c2e74cd987ce11da2ecc5c50bb1335e34285ce99ab194c669c6950d09183e33c860e99a3057c29d8162999f01140af853b193917b613e80490987188c0fdc6710bd9058602284c303f60582136c03302fe04d40aa426384c6157c1364089805e073c0444ccd87ce11e2056c0ad015615d2665c235054d332601885870b12032a663c5670ae610f2214c423085215d2662c4c506ae10d2661c13502a533062c48266997f06040bf81dc997b14942714cbb8b9a067c2884cb98a720d9c2884435808a10d265bc0a9018532d60bc827a996703e407d82a508ea1442658c0a901c6030a21ac16300420ce2218c435086215d2657c04706ae019a656c3e101f532ae0ea8ca0995302a412e80c2994f32840458ca58a520772651c29b01f1328601780888c0f1a0c3034c9f808a327a64ec17f008a04d40b141f783ee327264fc1630016019a64ec045030205922ebc5e70d0a175a64dc5c30c4e18ac2f385e50d0a195c23084630a9613a42eb4c99850e0a240334c978b8a165c17085e0992b016c22e4c938d2a189a648c5e30d2d323e2b9847e98cb319423f4c8d8b9a067c16382aa9917171416c85370332177c63b8294991308d413544b1893212c2643c5c505b603b415b819705293216141826699070c6c0114c818b960f9c248837108ed31fe2e583e709220dc423f4c7d829e31ee24c8321097131e62be8523057e174263ac5c518ea179c34285d30a9215342ee829318ef1a5c314c6890c5131d62e286270d260a4c2a885dc98e7171432986550bce178c34286970b9e13942ec4c7184660a5a637c5c707ba117a636c2ff06a216142c3832698d71a543494c6988fa15cc1564c6788fa31961f683ef0045) (q (ReplayFast.packedGroup 6 0x35dc04a4db189ea140c1cf43a59b62138a1cec3a509f60e72721c23b03520ab2720c64307a10f2e1b083d8878b0f141e54b93807e00ec5c94e3f81420f6271ec38f07b1344e1b58d129baf14a46eb4e3b815e337a71cc4031c6f381406285890159384628b8e10872313ec28781dc87030e041c885109c6b167c2ba4e33813e0e2c1ec4e31816a15d2717c13902a938b60bf815e9c5710140624e298a4a389e2c284b29c4b01742714e23898a138a710c41908b9387e05480c49c3b01b40454e1b80f203ea70cc4030189385e6738e1598ee0a42709c18702a938466778cda9c1f06240a94d1f806a347a1e9c34b07a538361f384409c130d2c4e04def9aaa1102323c57d0c8d12f62c98d050cce12f2340c3510d0104ce09981449bc7072c0a94db78af2341a273c4e71b6e0ac4163889b1bc622726dbc4e71b6e11b441b889b113a217c17085971bd2148434b8dcb0bc615f46f785d489cf36dc2408e0909ce0b1c44d889d10da21e43dd857b0b2a148c6e585c385c220da273ce091b6e120423688371136227443688790b8615ec17085971bd20f6c6e5869909ce148c2aa87bb045a35a2705c2c30a461752704c4911b6d381e6718dae9c0b039406542ab833e0aaa701c23d055937be40a82c3046a35a43dd4de39bc61a146358dee9c0314e42884dff80da03ea6fec07301f537ee157823d01b537e60bb8d1a9ba70b0c6adc57b1ab5147628e8dd2889b346c2264df7902a223c0a187ba889b193c2264df5815e035a6f9c58f0ae937c602d80c49bdf37a441b4ded8a72168c19b84c89bd7050c2c084a69bd30b8432a4de785c617726f2c5af0991378e3d685d49bc30b1c6c94ddf8af6174a6eec4eb0ba9376e27585d09bb3066c1064dd7833614423d6c5210f5937561ee84609ba70c2c2544dd1829e09aa6abc2351aae332a6e7c29d0ae936de6db889a9a53056c6944dcd8c261886310827e9abf16346af4db79b6e220a6e5ccdb19c617726dbc837113a0b846db4dc99aae0ab2639c53918e5371e2928dc58b1a12c2266c5850999370e03580229b63167c26747ef8a6e1fba6bbc2e51b61326e2be8d7688cf0aec64d84669b83037406a4dbf829e12ca3d6c5230f5936f633384be9b770b0440f4db985a621626dbc5971b6b03bc68885dc9b6706ac1554c7d8b1631f26d8c1a509d936be160857d0ba52e260898117171132162c48c849b5b143c0f04dab81c203626d4c05f0649369e1ef84109b4b0c642064b9d87c22e726d1c05b07b1368607682929b3f08d41334d9d853603f26cdc2f504112e761b8847695932e7408d8ac89b33053c6cbc5270971365617985c08cff0f8468e848101ee19fa6c9c19f054d364611a85749b1f146c6c6c57919b5362e0cf84ec9b1306ac2224d8780de32826bfc14703b9117e1ee845e899b167c2664c73866e0f0a276c2c5199513a61728d6288bf15ec2748c7308be1a5c27685d8899b137426646578d2e178c66d44cd8992133427a853b0cae35fc0af4d8587c210326c1cce30ba1360609c81508c8f02ec16083f90ba2191c3474d7f826a12ca6bec5d11a660a4a653c0ed194d18b631684669af717a41874d79830a057a6bbc2c10ba132a62bd8ca89aeb0c3431780489ae706941084d7180e602526b7c0af1adb037c06a4d6b869a08726b4c19f0559359e2f785e09acb038c0614d63834a0a9a6b0c0ad0185086e2f085ef0435129628e84a49abf053c1324d5b8a4617426a6c3e109020c8420644e999fe178c2744d45815e03e2693c2250446019a689c48119d70f8423b4ca98a42336a653c199057617446998294994705e42f64c71831e138a632c229044e019a344c0af01a908762f085ef04391a0e21f843d07d60352252c30b09490f1628183c48d030bfc19c467f847a349a33ec5c30d0101de02080768cf7003c33d44e98b8613a233cc5cb18c919de0178ca68ce3145c675466d8b8a356a32fc5c51a9919762e58d448cb7042c31344bd892e12f20f8c53103e119562e28d128c97038c65445c980da328a14ac5c90529129624a84a4828b00ac0a2430f805a0c3a186c02d06190c4601683108107009c04140d18076034205ec02901790c4e01683128c931724638432d807e0cb22eec5c50bb91916344865e8c7b19c432246358ce218f2318c67d0c691876318861c8c3318c430c460d8c621832301c6310c05191e32e864a8c0b197430246018cba1802279c67909e518fe33c86768c2f19fc30b46398cfe1922317c62f0c7118ce31786468c2b18bc31f45f18cb619b22f7c65b0c2917a63418632809317c402445e18bde01222a8c5e90091119e24682db01e60a4c2a985c5052a13c42a884ef0b8e1a5c344865508cd0a462e482908527172414942978b920a5a2eac5c30ba9171e2e285e088cf171c233445f8b8e117a230c5c708c111962e38464894f125425344a9892a12a266fc04319bd105e2e5841682c306040b04ccf82fe333a668c04519a1022604e80888caf126432b4d0d80863432666c5cb1999332e2e68cca998705fc6614cb1806232c2662c185198932de0188cb69abb01b4655415f808a057a0b1c04502c5059e02281668673011c19c4165808a05920a9c03302a511ee2e5847a88f3172c23c42af8b9a0aba23fc5cb08fd11de2e5847688fb172c23e408d805e0232045c02f0115) (ReplayFast.packedGroup 6 0x39c27a0c2391e813d766c18e70961704245854e1790de145c4364c919922171a272c4e509d6385a7adce43055a06940af4f2d86463cb41934f59813e023a7abc58b096d3d5629e8d709b8b05446e281529ea713ec1e44f078a7a0f1a318c4af02a90c3606280cb002e3c1c0a58ca0800b00b431885eb000a0c327a8c09d1e613d3e04c8d709e9b048c53f4f4b813e0e3c70e4f49822a29fa7a3c4f50a0a07727a2c5a1088d3d0e03d80790a213d0611b80229e7f00840a94e2d826a38b279ec6791e7703d40114d918b9a3642107c40f081a163c65b4207841e14141034f39846a0b14642439d873a0e6a79bccf118da0bfc2ba823b00453cd6346866309511a7624e8499064d1816302869c9e67155c2b382669e6301b46504f2f810a068403e439d8a5232841ce4e31816e38c2308c5250c213cb629284b29e5707142884f298702022a793c02d068a346a0f2c1e50152029c5d7811316cd3c965d7810316013c8e68d864f089d3c8623684929dbb027c76e4f1f8b62169c0594971849209fa0f2cb011e3e25c45b341db83b613f40f24f1f815e040c5d745ad8b5a15d278ec01719413c6e26281629e3311b42414971821225c45154f1786ba0c9a78ac35706713a2e0a88e8b02a92aae1ca808a92e325bc4b8811b1c922aaa789c06b012e022a788c18b195d3c3e05380d69e1b01b433b4f0b81523862784c589046a10a2783c0090022019a782c007001e019a664ccc901893c0e0598ef286030c041924f018186332666480ac9dff16842cf83389aeb00fc17d8d7484a309440aa4efd8d0214e42654efb84b632c2037c06f00e2144277cc42b1df134662288d1904fd3a06257832482ff05fc7404e2b815238aa77cc0e11be93bde04b8ca09deb0d7c1ec463b867a0bec196830d0bd218ea0ffc3b7077e14420fac1f503fe1442041c1b501053bce070842b01ad09ee2f0862504f53bc6015803b069e37e270cc0e51c31325602f8c949ddf006404a4eed87be114c31ac5870825000631a8d1b00020cb24eec02d068e346a12fc25f081618ba32dc65b13ba041c4f248bb9176043408388b28ccb142424c849f1db6022c02e809d02aa0772322c4a70c8a199276dc5091db522f64d188bd130a258c488817d004e31ba775c8f1129a260c12588ec9db7078c77181e09db3100c4a749c19db226bc1a289c09a7b3b6c69e895a8267092c0994ee9812e01ac04a48bb925a041445d4ee79306043445c4ee18a1215c424c849f0ab607840ee8e971dc13b964c1810712553b8e24c849f1c253b861338154929f037405380c491e3253c478824511c9253e1238249129d3b7e4b0824711cd3b761c7808a9db705dc0b889489db30d341a489a69daf3b5c085810711c53b5e478810312593b3e76788bb021223c2767c10b1d9d3b56007804b01153b4e27f850707853b4612e8eba9d9f04344574ecd9d9a26040b6896a9d9b05ec0b8895c884f0d542134ecb820624d2764c10312713b1e0f588e09d8b26f4761c54112f918ae300862a9d8302a40644ebf8c9e114275eccb7009a3a5a744c0dd1d113aee24c849f13893ae600b808a9d6f00fc01d89149d6b158c2b7844307561102759c29709e21192758c499093e3abe0c581548803126424e8401064d109e24d849d084e0ce2756c3871d570d641924e9780623a5a754c95b120609244c6462f81c6032a189c0490c5e0c4a719c3591c653a9e34b862905253a9624c849b00a2013c2714ea3918a042447e4ea19d2a170274fc8c50212041447e8e77128138f604f8e3c9d3b359c10c4e9b84da082274cc047079927160c48154849b1604251824c936f26dc4e2841f123d3a5e054806d19e13a5624c849b1d27018c03084e29d23100c7024d578b1a355a65ac5e10c4a32d2747c4f509fa0832746c26d1d023a2e29384b09d13029c0614e8785fe0c9a21dc371079110ce219843b0ae93a160c181629d07029c06e80d69d0304d40a84e7f813a32823e6c57d0af21f3273ec23b03520a9a267c4cf1af2132273dc4b9031612c2006cd1d0902003218dc525063612e273cc52903c519fe07b8db2801b003411a85730abe19fc18c84151cef039465b4de58b3e37942ba4be994862fa40da8c089ceb16a42d9857499f315cc67c4e738a1e06a40d586789ce3165c6734e6f88260e542084df387be37ca736cd830bb139ae2b9846908e6319c1574e6981be0362733c05b01a933e623f837719f139961f3843c9cc7051c66d4e61866e168c21e4e5f88e631a272ec52703c131ee69a869f19cd18462c58c7a8be717cc3084e5b99ce13bc1484e598b4613226c6c1dd03c608a40454d898ae6390c6c482ac98fb14a463e47cb8a2e36343e58e5105761f6272ac56704c9394628b85d48f97145c72887ca99b708d4644826501c603123e5c5170baa336c6d782c30aee1f2c3ca82351ca9395e0a7852703b9395672a814f0fc1395614182649ca7191433a4e5185621752270c52507360e8c258809f09c2137c0334e4f83ca07840a381a10045393615d85d49c9715942e04dbf8afa0ad42e84d578a4e36fa335c5cd1aad1876335861d04ed16d61ec809b079916ae2da85ab0ae9034e00e801701a637ba0a2c249028932e665c8338816702cc05885749c9301ac04b8ca101160254723c3670a7a375a0d1c1a302ba14ec1044e4581f2))) (q (ReplayFast.packedGroup 6 0x396a82ac60b0d1a1752829c5891c5a057c0c18264a0a3062c0a9504f847606a41574a37820a28da826cab502362df2825c14312a139b62c98e6ca093160c05d824e9c0703247608e02a08f148464d4f9385c2360a63ec2c91f2208d42c68d5f18fa3e4a822c06d004536de28d8db69f4b172c7d24ca5833e0b2465250439a662ea2739c2a51ce5129682184a4994f0b5c65350438cc232a2820c331078540fe05480f8a07b31340908aca99c7338c2ef503b857213ba81cc09d1c393de62ae85571ef210f281bc2e10cad376e29785de852b18a42f18ddb052940d62cb84eea0670dc423f503186d611fa817c39f090d40b601f803d1bd540ae1718656a0530cc42235027858a0aa2812c0731a89408e1e1835586aa0ce2810c0a9203f01cc07c501d8b42170280dc3b10a2104060398100a0331654337501786b216d280ac3df08a611020f9c181027607cc0af41cf839e3d42809c1c902fd404606c80d50b4202ca807c08d1c1e06ac156500d802e402602d80c29a4b06946924fcd894e19846c74fc98ae23f222e9c57b0ba53ec61a48fb09eef06a47bb400d802a0032069c04d01a5395e1658e568a3b15fc28e4deb8b263f32252c57f0949147e28f8dea84a304e41284f37808e3cda140c2812011402e2818476887714e421d50098316098a803c23305a63682148c1990521401617f8324a00714bc2a145f38be60862695c5cb1a553ff616a86568b1f163c2068411063e3ff2800c10b15ad3ffe0868a48992314dc6484ffd8182019a7fdc3090829338629e8dd889df08cc16a84e50ba213bc6704bb5946a04145da44cb8b4614ec2654ff9838207342884e5d833e3972670c4e51b0513be34284ef1926338272cc53b1cb13fde6498f5e9feb02c406d45d78bae0a427aec52f1eb933566e980ef19a907c616e81f09fe7016c1154ff1891a11827f7c331060d3fb611e80f505513ef62d18fbc9caf088472b4feb856e39c27f4c19718f53f9e00e80f89fcb0f9c2488e6118fd3f8e05980da999b0f9c23f8ccd06d6121a7f0c0ed1af93f7e15d85d30d0a324c6d04fdd857e360a32bc52f0cad395e0cd8e569cc3168c19b8e611fb738ec2234fd98462093a315c62b02213f5e7a180f89d4f03b416d8ea719cd3f5610a85448c7b18f43114fd38c7a0f427e8c12315693f3e28281e09edf3db47b784769f9b14cc2604cb582f232d22e9c2bb0ba537560ed852702a9335666a8dd49f9706041154fc98ab6126466182648d27065c3494fc784a615d2135c033006209aa43ac48f10e9117e246845e9f8b03dc07a8cf09f533d0c7d44fc3853e14427e0cac102362e2a7dfc367073d3ef619a84ce9f77012c01146198c321a427dcc5070ae93ede1a78f2299fb08dc67e4fb586e211ea7d9c5a11c193ec6251830e9f5f161473d4e4b8aba392a3e0c53d079113263e084d30f850cce199859f09913eb62af85670b8104fe0a0813e83e3056c0f845998a4a12c224bc4970b313ae602d8eb89f5702b40644c3d803e008461e4fa99c6203e27d3c37706ea3d04011814704c93e961f385749a5714f4695436581e20d92759c69519263aca7d1c01701893e861bd8b288b3316642aa4f9f806600bc0ed4f9d8036007c07c4f9b86ce0e826e8c01f020116362c68dd09f332abc08d8b6a9f2f2c5c0848a409f2b2de47a68b8296f3047c08d8aba95672acc5bc812314f93e4e0718e1e9f23067c11a82c905593e3e0898b709f1b048c53d43979ce633e415641498b1a05221c2c385072e14421b2c3dd06c93e2e2d0844088cb042c08689f286cb0d942324f89821604344f14f879b1a01b40f14e539ca6151267ac09d011d2ae62cf84ca89672ae408d8b8082931494258814909652ebe00d8cf4899b28ac0828bae8647161426e84cd096612dc1a882ff0a4a0c8a063c0e5018d0cd6023833500453e1604f8f309f07134c4544f818a7a08227b3cf6708ed1a1e343850f08f53dfe05d881e9efb15cc14e847c9ef7331c7bcccdf088d3dde11d8f61055d320e7398cf9055d05260a48c829cf712e473d81509c1f01b40464cdb846a336c0548c891c1e099a66dc23519b6054c0308189018a099a72ac5571ca935fe0ce8d7e9eeb06946654f7380ea0ab27b8ce6901b2037413344a78a3615e42534cfd8ae608e467e847e9a2b08d468a80f507ce33c46c84f6f86ee008a7b6c3ed06ea11da7b5c52907453da61b58cba9ecf15bc28846938ba234cc3494463891a03bc2314f65833e07727b1cf611c85384e2948e791c2607827b0c019003a03ea322c51509a6191425f460d857e065410a8c791a9e18343484d839b06339a25fc4d3097d3d7e11882b31b4113862c284e09b9317346e446578a2e195a7aec5171eb935d619e8d749bcb126c6f24ee189ee3b82000c03f00010c16023830498f7165c63d4f2f80b6387a784c5cd1e11199627b866481a701540694dc1814e370272fc4691cbd39c61198f5e82d714bc738413382d604ca0a2c1750289139e24484e68c63062c318436d86da3cba128c18904a138ae0728e2a9d030d747404f1b830a3c6a76dc4f71db5378e0c38de28f5b145c3d64d4d8b163532325c0310c953bde0358ef69d0f0d44743440186b610026ccc58d1b31333e09a8cce998700cc6614c7b85aa31ec6704f5f832e0b541484ab38236047c55946578cae) (q (ReplayFast.packedGroup 6 0x7dc64e8169030a25bc13289990e06206c093d06909aa086a06ec28d0936127c12080dd12c2058c0b38205193a018446a8eeb0f1a243c0938cb712591e3605380d481bb0a344c182410932127c139890f0f1a035403080dd02aa23c23c6c241051a260c2b18499093e156c05388f11d6205544cc80650976264c7c185c08dcf1b9c12685710f1a13a43e1c7c310420aec40247c385820acc42d478d8fea0b043e846e78a3e093414685710ab60994373814b82961e3415d82b70f8d1e363c6879905861fd23c6c57109d241d43d5414b8936156c146857104ca32740a082670a12052c2538ee1055a37043c7878d01da216a3c7c927120a09cc495478d8576216424c885709a63f32298c7f505761f72253c4990936084c11087ed0fea1fcc704851b0a62129a373c49b193a13fc2848499093e013c02086e702a608841054725930a258c1398910894f394c253451f893622a412687f1051a15c42ad851f13061c943c682671f9237044c0478d89361f0c24c88a1093e055c69f881c8e4b126c14689830ae213a4427878d0f1e13fc284849909ee127c24e855b044207740f08c9d12c2082c139806b121e008c6e080af04ce24b40aa80f300c2222463f80d88a3f126c2b884e90576213a148c98302163b9c74b88ec849b0a4424d849f03ce059c24c824d02b6258c17782e90a3e215c42d883f0af2050432288588a3f25844ae85090ae20ab4392851f021a22da28fc961051a257c2b88499093e156c28f884104ce055c3d081b31291210674b804b1e611c962b88509055a258427b81e10216239c6e08e971216010408d88d28a3f090475e8ede849b0a4424d849f03ce059c14685090ae2126427b849d0f1e22843c6884f11521c9428f884105d20ab46c7868b0c2e229c0ee81e11dc20504036814b1e6a008c40e80af045e0b041268981921e09cc4b048a789361f0c161896f20fa229a420c49b093222842848571093e13b46f0881d0f86055c82547258a1215c417782f5054d147e24d88a90522213c24c88a1093e079c0b3828d0a1215c4392851f09da3784758881d20961f0a28fc49b0932228414685090ae213dc2ad82e91f9a363c0a0868d03ba099433187c30a3e2072392c1e70a1215c44c6896b1346260413982e91bd6248c1568d71015e01cc7dd429185220a2c24d849f03ce059c0ad8724852308cc24d8499114222a415d9043052120fe4a4828d0a1215c424c84f70ab625840ee82651a711c961738962851b41e4176883f051a1c94168884112c50a36146857105e6142417682a70932126c42b884f114b134c42c4841907e15c4179850905da0a9c27f82f720f2082424d872520ee263c392883f02b6126c27f82f70a1241e417682090ae20bcc15386e3051a229c14188a5056a41a241fc28d0932126c41f884109a6210a83bc2d10dc51c9614684ff05ee142483c82ed04123822371c84f02b61f72146c57105e6142417682a709fe0bdc83c82090b76126c4b589991302268c39281e90fba1f5c371828d04ea251c49180af19e201b483b507d842a1322704c49909361fc43f984d30fd9271e74489229377271c1a7834d1375271e70489c69d5b126424e8eac9e6b146c2bc8f351b1d41ee1a4834f135141e624d849f1d091c96392878f02b61b9a452c4990936229283bc10d11953dfe12d862e9147228c7bf881ea0eb0adc161885a9e0b3c1465048e382120414471506b8932127c8314d399a7241ac4104d399a720afc15c8804a0e739bc1924fbb893e12740298fbaa0e3054c12c81e0919f241408d88cea0df249449481b5116541b60ba817912954196184841291e725444c2824911e50e2e1c583249f07126c24e842d067110162029064914b3e0c452506b914a050c3e350698932126c83445318a6214b43f850699036134c40e4ec39d862732833c4990936389602f8e248993126424d84c8a0cb0d6c34e41c98932127c0e49063830e054a762cec513993dfe0a187c49d8f256425189aa9bd73b1c4b54be7848e09245f3466b9efe21ca135c58904d619aa333cd2f0cce37aa7a9c4f51ea5418629384dd1c4d417e07e80f907c200647b7505d87b20f127a2c3e71e893e4e025805107b13de608e811716913c4616090569cc30b046d78619049d35ee0198f10827f226c428813f20bd217e0218047088d05666bd8550827f227424487710eea31fc07a80f719e2417440a82c110be344c43680c9017616847308895106e0b8409f8fa505460a74588413f906e08bc160857d0eea1dc42af8f790b0a0cac198888f0046146c0d48c9b0d1a1a2c33486171bd6093c0ac813e9cc331fc1f38e6090bf31fc3ba80f70ee203d4678905d102a0b041f3885f0a423e4c73088949f2720542be88370a66164c7c9505d87ce162482e505f913a123c43c505d8b4236427bdc5671ef5191e1858646a0b708840ef502788a6121a731ccf10b9616242ba83ed07c2398c01141f583ea01da614c235204d18766148b1707e630c2260c61d09813ee629b85489c2b0b6c0768e14852b1a5c2a682949c2b0aec63a4a3b821228ea6d9c0951ae236ca699c115158518ae31582968ba734cc2e94ce78b963ee423f46618d0a17522edc09f0795147665486610a3915262ed85490a9a38522a4cce70a92176a738c2b91ce1416616a816aa0af145c2e84e5b8b2e) (ReplayFast.packedGroup 6 0x9c45a46e5805200ac47246e3928e044c49146e18ac6156c2e046938936138a33ec2611d6119164e1841f12350fe61ed83f886b715bc24c849d0ab60ca4192835b08210e2e24c849d06b20e2a210c9b70842106c20e8914884326cc21089188c43126424e806d072a36a455542d1808602bc168460789fe141c1e345f98932126c63845f78ade126424e855b06ba41cc78b45f59b82110a26ac4ff07910a360208dc2814b029447a84d50519172620184868b7f3bc475f4531871e121a26ac0a511ea044c08d893501a2235a253c0a719e10f4e7d18ca085e33c4c1e342eb88063dfa133c38f090904ae201848281a3010445040bd8f66020442e40b9814e00c40218cf109fe141c03583c8814b02944d68267024a266a052c12b1d96042445f89ab1e960bac23680b913523be448980a501a202f41f88482817326ac05c856f0ab61124209848284cf042c4c889ab1d96042445f829b0b9235640578266825704ac4c380b902f205d44ba81c912a50bae09589870932127c1208249048e254c4c881d502ad0346052803b134e04ac4c38029093612742fa85f70bf2346c19d89c1067e269419c841901a209cc28f896485a3127c24e802f2089099e4d6811f1225052e0ba8970825704ac176899b024a04844d683b311ad04ce0fe8d70825704ac4ba907912ca00a401e816d134e0b441e985bd135104ae09588d702420baa095c12b0436042c4c8412ba0f2259409586070296254c45f813305e226420a5c499093e3aec6f18259117e043c4c84133837204ca095d0790052259401e8267094e154448984d5029616fc4d78343134a0eac1d789ad0256235a0a5c33b0ac615c42b4849b0ab626a41a08eb5029513564d3834b138216fc4d442eb85d6266a168c54105a1099e4b282f712ea05b401e80290b7626bc1338550894f05c4168c5bb135d0a366e0891284cf0cec83d83431f0626920e4c5710ab607241338ee2843701ac044414b860a2692093c113022a233206ec14b10760374167850909ee0b4410d8eb105a60b7409387dd044213240ee421b8932037441d82d1094e052c167828d09360b4c16e87dd100a213c10d88a50dcd049e06e82cf02960b4441d82dd05a61f7410d849b109e201424c84a7051a1eac0a188a5024d129e169885685a3126444980dd023a037441d82dd0a1215c416782af054e052c14682d10fa213242539069103d132627f850909910b4606e883b05ba127c0a584990ae20b3c28482a7058e055c157828d09fe0b440938693094e132628f8d9a894f158c2ad85c11c76248a168c49f029612642b880dd059e142415382c702ae0abc14685630ab613442e08e3b0992050c484421b89fe142424d8c9d1dc608220a5c49b093e18840b3828d107603741678509093213b4371853104de0b444ae84a70fe21b843f686e50fea086c310849b093e059c06e883b0a6209bc138890b0086129c3f8814b12c1086e0bc85710ab6098433e84d509a6086a253c83b05ba0372168c1411076037424c849b20d6129c168885b109e215c42c85d78af21912298c6210936142406e82cf09da20ec24f8167051a257c83b85311c12175a298c49b0c42127c0b3828d12be142406e82cf09da20ec83b86e309324144165853113051b8e28480dd059e13b424d849f0c42059c146883b0e06257c16986e28e070a3406e883b0ab615c4134849b093e18840b3827104de3704485462181ba0b3c14684ff0a1215c424d855b0c423544104820d193a147c13282690596228477b883b01ba0a342b1855b0e061704264870520dd132626487c48e0b041445c88c504e23b644584703928e0414465462181ba0b3c146822105ea1882373c98d1d5209c44e3462189fe14242b8855b1f92099483582088baf2634137896a824f25344ad826f0a3e252206ec83b01ba0bd4093424d8dce2572093c50909fe175c06e883f0e06175c06e824d051a222431089730f1a25445f0802b024e35dc165878e824f126424d881d10361c14093462181ba175c44482e50c421e3e28484ff0bae354406e828d0ae2156c1668ef704d237043c78113020a22c2310c0dd0bae0b943818621056212641658805103608cc28d85791fc1222627f85090936327417482088c431c0c2eb80dd104235dc165885b0f8e222477b862101da41bc459826111c5188606e85d711121c0c41085d70a1213fc6a8828d0ae2126c2ad88a10c4209a23c7c8a1126208143c748a18062127c24e80730152008a444c4ff0a1220fe174820c8c43327431082088f1b13fc28482090a3e268a381c0dd0482175c14684ff0a12126c24f82e90412058c64e806111e632dc7448931022624422ebc24d01ba175c16587d1058e1f743fa84990fda146c2bc82b10ba23fdc34245d78e06037412684990bae1f4434982e912a1175e12687990fea12643f6851b0af2037415885d68e0709343cc87f509321fb428d857901ba0ac424f81570baf0b143ee8233032e175a373c27312191a4e3f681430f31188617480dc8a3f126c24f81f7830a058a06ec24d0a3e1b9c4c7857101ba13a43f440dd851a15c42ad81f7121e03746e0826681bb0a344c180dd05de25bc0bc88210932206c28d8579100a1884309869304311886146898305de25bc0bc862083ef037414689830ae2126424d849f0ab600ec139896102c6)))) (q (q (ReplayFast.packedGroup 6 0x7cc1ad8a09071608042928cc307422d445d1825916da06d436386c103a2128c5cb8389171d096604c8fca840300e45468b93040209645d181d107a9096612c838b06b628240f9813b00722a3401e8b61030a12ac2568b8f16a20dec35a81b516da026411543d587160d6c50486c701021d1212cc38b06b6282401e8b611726330c1d08b51174607443c38745094609648028b8e87170d6c504813b007a2d845c985290a4e0e845d1838b06a609645cb81d10e890e2e09d85270a5200e45468b93200a2e3c1008b93007a2d8409d852707422e8c294835b141207441bd874486b704ec01c8a8d007a2d845c983af172e0e2c29481d70a4e2d441d08ba303a20d6c3c343a1830a0d5c711438b80723bdc546425986a60d445cb837b171d07ce01c8a8d007a2d840fc813b09fa07cc64e838b04b2076c04b806b0ced09661c5803d16c200e45468205171a04ec0ec8a09022e2d2c0398259058e03e21c5c03d16c207cc64e8b5100722a340fc8b6d071606d477b8a08871707cc36186cd007a00fc333435b89462e3c194c351200907ce5c9803d16c213145d18039151a08145c681f916da07cc2a08201875e2e5a0f9c71d05c21e4a09dc039151a07cc0488039151a07cc04d8b97012e282404c8b6d00ba00f45b08b9302be0594716813b098a2d440ef8ba3036a1b1c0e8c1d10a822db20f9cb93124200e454681f3123e0efc03b41f380722a3401e8b611726248448f820103fd074601e8b6100722a3448f8921172607440f981fe83a300f45b08039151a07e40c080990456074c50481d1021a2e0a146c1eb04310966084810515b202a45a540a787fa101c2ba40a5890e40c42414083805e127c24e828c80d30d842fc406582d205ec0be817708a225b2000c0a500021004202806507163a8a032c0a704b2029c27b80a500021004202835b0a0e0e84041802900d20de403289bd05a20d344be8ec3123605ec1ea803b0b9d0966052800108022732053c5b90001020e0528001080a100447e4069814a000420084051d4601940e788fd014a0004200810b132901960528001080210142df4001814a019424c849d00020d7419283951e2e102403480a500ca3ab4000835d04b2126424e8325072a3c5c20483f101060d2c34981690316029c372870303f5096628f800180021b84225825885e3126424f8ecd1bc634f212cc00104b205c419482f10dc11146284849909ee127c4a590711d750bc683c88e7021222da12cc32900021b8448182f11d760964085899882670264099444b85e2126424f8de320f23b32194c0010dc23b44178d0791a79000637080a500ca0004178840901c6387c49e8113129e2462178c00111f602940328103127a0bc431088c285e3000408488fa80d323ec08488c280031b8405280651d5a26ec0538499093a00041bc832900d2112c1f8827908a207ea034c065014a3ab4053800106f213fc28382f0800301940528ead13761b84053844b04f202947568499093a00041f8869d0652018c1ca8451009218cc1e888c1020a04240344451805200ac01386e7115d112e83c870280030294756800108960f44321864d08a1112e20c80a51d5a26c420f891701be37d449c81030bd623e2000c44b0c9e191400089b0814f02940328ead0932126c24e83510d023a1c192841907e210241bc83950c8a020e460810911f101a647c8e1f127101962b7855b014a01941ac869d08220fc40538027020a04344e18941132a034477d88db131600e403489cd069e05f40fd40698ade156c052806506b21a7420881051282034446d8069021a265477d898b0932127419283790bf2147c33e897d12d241b44ac81eb036a17cc04140a7814e23122fbc17b02e605e44ad8ed1131901964e180a50932127427b80a70a0e0e84192835106760ca41f8835b00ca112c32785f7118a26d40138105021a00fc4a089951a363bec0be898a8bef029424c849d09ee141c1d0832506ba2732032c0a50932127427b80a70a0e0e84192835106ba0cec032806306520fc41ad89cd0bee05f44c5849b093e3b440b18d3c8dcf22d476888b88bef10642fb8499093e07ec01386e71da2055445c82411a3117de7878eb68bd7106420f8e83122d163e089891a814f029c2fb858e8b7f250408188fc8b1f23f4085899505e61b82053c0a5071613fc28380a701a23a5c02383c6814f163c052838b0bee26ec3828ed10b7e032c74483f1014e1e344a340a7814a0e2c4dd80a70f1e1934228891912ae00ec01581770bd51e3e0898127122e3c4c1bc8e408f1b126c49e8925120a00ac0bb803b089a106420f8681126d1b8e4a08107132916fe1418704894f010c25340a7814a00d424f849d0dc6010c05385be8e0b17dc37045bf804601ac382458f814a0e2c2fb89bb006a15bc24c849f093a156c0318061009a016c34e83250b1e0fc42088e8902aa16fa382c11511c116fe4e689c312b216fc48d45f789321274052835d064a0de478b83f10716126c4e185f70d0210644de864586960f44304844a8bef26d44e18499093a02941ae8f1707e217dc24d864509c60d0401f804f02d2062c74b89250056113420c841f1d062412322c9c3068200fc24c849d014a0d7478b83f10bee041c4ca867d12b200ac3498169089a106474186448d2712643494703807e00f44b346e78056) (q (ReplayFast.packedGroup 6 0x15ec1608d82833300c400380550dae1b443e686cf0dbe08bc05d81431cc10156018877100aa356c3428c6b1a161bac306871680ab1bcc306874e801700c4003800b0dae1adc379857d0331002e3b88007001600d42bd90570d0a31ac02a81990da21b3c11780bb1cc2050c7d786de83331dc482b868518d61a34305852f006600d46858195042a1bac7088d4f09a212d438b4055800e0154351402f805e00cc0cf82c71cf1015e0d882e300ae00240de81990afa00c43b885170066337468386570d0a1c643868c6b064633a438b854f0c8d06f601887710e7a016438541b1800e1b6a02bc0310ee2001c0d786d50dae1b4c654868518d6015a0d7c0310ee206bc39587090af640aa0d7c7710a2e0aec029419980621dc437586f300b315ec32b405385b2014a02bd0590da100c6018868518d6001c02b86da806306643b885170a5e00cc66e8d8f0baa15f415880310d3618fc02c86110df62c8c726873280b3001c01980350daa1d043788f571b3213447ea86b2806300d40188eed00b106663b88517006200d477680590d2e178c8238d8f0baa1bdc3b382c31b321aea02cc7590b2a1dc4247866e80af342c38940559a161aaa029c1991f7100962be8fdc801300c40198589058a3222003c0070efe165c3894007800e1d84185877f08be015a003c7130616015c2bd877f206e001c02b85eb0e3600cc141803104c60b2c1588d7700ae0c2c2bd877f0b2e002427786ae8013015c185857b0efe125402a400780ae0c2c2bd877f004a001c00484950e350026012830b000e0ae40cb85230efe14bc16d8548800f00941858057005e00cc029819b03e60b2c82d85130a52001c004875f00b21d0c37e83db0c8d002618581f305960ac419680570af61dfc2e290570d161a1463590590dd61c5c387823107b6125c1218718800f00cc012828b005e066c82d84fb0012001c1f3849101f211fa029c02500ae0c2c2bd877f0d8a33743428c6b20b21aaa012c0250d7600bc019819b03e60b1c82d852900a61ca202cc5030b0a1e12012c38b061600943218143035e0b0c02c8031005e02044f241af8f0a1d0c2c283f880b30c2c15880571ab61a3c30081ad004a015416682e5006200bc04089e7022e044202acd770e6d00961c58057061615ec3bf8053004a050c02a82b10dee35dc319870880ab0e2c02980250286129437b405380ae0fc4029805906f2121c1ec8450804b0e2c3bf830b0a5e148c02b857b0b8a00c40178025006a0154161905716262794477868d036a06c4334863f0b9e13cc1a4817705fa136c1874055871600c401782f500aa06bc0d889e080ab1dfc18580570af60ac482b868d0c7e182c1c582f509720bcc174852f0a461714018802f006a13cc28e89e913ce06f44f182fd02e6015430f85e9061e3ec41a2900280ab0154018802f001209f413880d513b514763bf830b00ae15ec15890570d1a18fc33482f505e6148c0188025006a06d45828aff0b9e0bf40ba83491f62136e31b85e90be2154481684da897300c401788ad036a23a21c5c0310012001c019838b097203e456d44b9806200cc017810513bd0e2e0188033005e277c1c5810515b50e2e018803305ca2bcc57a8055001211b457b80d5025a2b3a185c0570efe00c4019830b05ca35dc1c587010d9212e43c5814301762bcc1708720897316141fc874906160e2c3648d770e02015c1f88031005e02ec040848713dd0c2e39d87210f220c2c364877f20b21dfc34b86291fd512960188033187d0c2e02b8031005e00240038033006a066c0f98221065a1e2c16581df0e0202ec2948749061603e40768ae4892b165c81d43f9806600d429284b884871dfc297819b1b1e1a3431f851b005e00cc01a82430e1614a40ef82130a8e0f3c7df42439b1e1a2c31c80570afe12543bf85c50616147425284d11bda1c3c2ca83db07f2090c2aa45eb81761bf22e7c52f0a890cb601980350659131613889f680af1c4c02a80350062188477685870bd61dfc029803300ae0164262878b1eae12e426884dd0f2213d427e85130a4e327c29786c90be61cec17282090426173a2f9c52f056e3fa2262c77f0b2e18842f584c50be61afc1c581f305961ccc15886fb0afa13ba2f9c587006a00cc25c85270d75140e01980350f0a12e429386c4898b188426285f30d2e00d40188eed0a05190e39b8d770df917ce3bf86290bc639c42f944c58c4217ac32182c30989173e2a285cf0ce513163bf852f0a46161c02a8053006600d402b80591fd213147ab84dd0972134464f84f509fa19142a2821304120b9439746458cea178c2ea46438efe0afc2be863385c23d72310c5eb0efe01540298033006a015c02c870d0e9e161419187550ea212dc25c8c9f0a2e14bc26884f509fa149c35b86210de631e415f857d0d1a3d7431f82cf1a6118863bf8d770e5618561618fe88bd717ac6c787788be71cdc3c88d7718f21bf22f5c74b0e2600d40188eed0d0a173e63585038efe140c24787588a0737a43bf44c58df635dc3994451806200bc01a89ef1f422c92225c20d19a2081a202c41307c212121eac36707450e860db8bdc87170b1c0f9435b8ae6104a196c5851b2d08064f2810515c107ce1108f9e83a30114020850f0a060842024c2fb009235d430a83f11c420cb209dc03d00722e4c5b08a8d0276) (ReplayFast.packedGroup 6 0x1b0e00b823e8c1731dc6ed43a1891a21d20dccbe9074206cc0dc8a3287430e8451145fd8c16042c2fe46b19486042458c46a985b61aa2356c5a120291aa641d82d310a91a9617082e30f911a46016802b004e2882331c2d705c6209a320c7dd05c21f4a1d4cb4b02362a9a101c20307521442315c595091e177230cc57d056a40d2308c47101f5182e51d8b108c070b6c63a45ff8aea103418480008bfb04344f34317862e116420945fb80c6368a0c8c18b032209a22f9c5330a5e1fba181c35d06060c9a2c1c06f1e51152e1a0841f089d13c624c85850ae909ae162826a89d7149c71344a7834a0b94106436986d20c1a1bec01f00420c1c22280c4849f355c12783951b8d093e046808f002e37c20dfc2c30d51064e2d385f281e30ac407882c7058a064c3bb419586423eba0c9c02b0052064c29186a50afa1aa41178e6083271dbc013802b00521bd435c857d18f21a34345868f0c16185c30081bf032a093c08881930db208b4075828f85ca0aba078c769056200ac014837d051e14a416580f1094e1bb42be84eb19361a2c30b86cd049d13ae28b8734894f1da41be828f0a520b2c07882b101da129a254c57d1cc1129e0138029022217f42fd86030c2e324c348854b1bba192437440f18562009c01580290e721bfc11880ed0222129c2ff85fd09d6198c30b84a9049e1e242bb858301e21d4c3b284810c21129e01380290c550a3e1588777094e1ab4365828f0a6631ec354428f804e00a427585d50d0a1a3c63586010d9634141478110894f129c0cb872c894f148c013802b094d0df6158861905961ac43bb8027005600b429085d50d1a1904305837d09e206fc35c46b1804e00ac3a386b10e4e1eb43614619805600a430c86c48a9715f42a546198eee1bd430c872c8977295451384bb14c118662be90470c32152a362c7470dde1b1439346cd845e1c1a364c06d01f1160611e8646818f02b4063454b805600a415a8fd8895300ac0168581095103c62a6854b004e00a407881111d6617ea308c027005a00a4190861114a22c940ea82611cf6006400e900919551b1e293819f05923e440a78c7d1f0d1b162be82311cc11b0e0cb84a7a0aa06fa003c007094d1b060038e628d7f001c64146bb800e417a35bc0071ce50e5e00383968d6b001c7b746b3800e3e9a19ac0070669052600381488d5f001c67e46ab800e3452353c0071e811a8e0038f3c8d3b001c79b4693800e39aa340c0071c9d19e60038d8889c3001c2704675800e33e2339c0071cbd19c60038dc88cdf001c6f7466d800e3552333c0071a4d197e0038d528cb3001c6324657800e319a326c00718d1191e0038d088c8b001c67d4643800e33da222c007088918de00386788c67001c6574023800e008a033c00700cd18a62e685cb01f908760db821c834307840d0819f01f118862b78ffb0001187e2b785650ad615747f1460d85ba34a22f9c0e51c6d09ae11a826a8be315cc7bd45eb8af6329a0d4c07903510c8e2b583228b9f173469245c586c21a4a2bfc57d1e21090e11a824283630dcc0d8425983f209621f4c3e91fdd15562c48d9e8a9f16246c842658b12099209dc03b027515262c48cda8a8f3d0c659451d8b123dc2281c5cb1ecd13ce0168d7489df098480944db83963d42230c0071f8a34b2009c7750f06004c0238041078a124c1b883c70a723c1c230875b0dba1db433686970bc633743be44618026011c02083c509260dc41e385390eda15343c18013008e01041e2849306e23c1c3ad86dd0cda0b8c34c861b1a521c520e8c1151515004e23087830e7e1dd40208047078a1224009853d1e0e074428782ef1aa1004e0038c810ec6004400780130dba136c3b685391f79136e171865f0ce21df2230c461096b0f7c25a4461808e01041b383c70a723c1c6408783078a12243b186dd0eda1d3417183dd0cbe1a5c67f80ef08c112e62ab855d088512d6023804308a612962d08442892f011c0218f44892b048408e8a8c8353001c0d48f3a88bf0394201845f0b42117222fc0e51c7111460578e671ae110e61e083b90a2109a62c4826887f710ac6d540df81be035406c843901650fe60038c98814f03940538e3686230bec19e831087eb3d6404581d300dd0f96036846d01f50f6e1ef85a11a750e2e2d485b31c610dee2c38410865b0d7c71f432381ca0ff471b430f800e3f147d2430b80e619ea17ec1ed03d62fea16ccaaf155207a456042bf87ca32b20ddc2211bb2081c6678f46832b14640ca821503750ae6003856d0cb2335a13ec01b1ba1090e2c482c904c907ce00385670ae6217c7f78022837b00ac6fc41b1834e024c03e41af87f6152c1fa4199834a082202bc2ed1bc101566228a4906f6310201ac4f50a0a078a019c19303bd00c6287839e80170d9c0054007800e1dfa017c1090206282a012cb03021228b2005c529073d001e00387788013092c1248a34800f0024018805700161dc400380250da63ff43684025801206ba005c5770af615e41fc874e8013015c0178007001206c401286cf057e002c2928198804b1dc402b802f001206c401885170a5e00cc38686f30b2e0b7c01240338ee2015c0178009036208542978033006a15ec0de80550a4a12d42688e10837b015c0178009058606c601887710a2e14bc00386a30d561adc353859705be))) (q (ReplayFast.packedGroup 6 0x190249ac11f02462a2a498c105118924b608c8123154923562ba8e3111a9233e49180fc80df01bc467460b8c160a4a40ec03f103924ae280850b0799012601f8048924f0ca41e1492598c2303c2a08c628e8316842ae8c6d088d135628384d48e7f1cfc3a049238b9a373a490c17102fe128a467c8cf1941247e3df82150fd1054e0ea8cab00ba054a48cc9bf12fe15044e74917893a126c28384ff204523be4778bd489eb13d427e8208922b040c4a1491396da2e5c487c5411745242661b810717ad24164828909020e2baa484c10b120b2c5c0818bbe92072c245998541165523ee6048c3b0a8230ba47ccbd702062cba47acacb02362e7a479c8a5116615043c948f1932e041c4a148ef976615045ec48af8d921e1a453c2a305cd1ede7a887868a332c5c586824515e9053645388af0a8222da051c4eb029a075405145158a2a14643db47e39852030a269c7e3042a134a460c8c10232047c5a447ab813635c235dc7ab0d7523b6242848711d30f8423f48e790a60acc40b48e5941e044c4ff4203840601da454c8a9021a042c38d89d091532de47a686b08e6b1cd47c68b6c9037206c082810313c51ee63dc88a915cd1ee6454810513d5134e3db84d30f71238e55b811b16fd0c061948301078d238608d8b988fc71f8c26987e091af08ec01148d580da0a7407c48d39ae20f1a467c529038e1442466c3671e0d049e09388ce83c314a40f0483f85060992393c83f022a1c9a41fcaa102262a1a32cced50cb233d23f7c10702062c6a3a7c4070fdd07d61dc81f48db3022c0ec806e8d9f1d3c08a811315050bf636c8115022629ea16ccec911f1074641f86cf03a107be17e82d903de302a465c3e1206523065eb8113173d22fe08e812114fd1d567bc875484a7094c6c047858a9e1e1245cc11b156922de594810914b122d65238109163922ce4508c0690af22cc4f0810d16011c7638e8857151d22ce084810b145500c627e8030916308d480747ed8fda29040828bbe8fdb041c3f646d3993a1b4c13448af96620424530481d80762e423fac7f5115e2bba017c81d005e04144f048af8212286a456cc09023e2d9a454c1030212284a3bfc77f14e1229e5188109160d0e6e27b850707351bee27b85070745111632186fb08892296616810d14b122860868a3083df07bc5f8488988da121243ac6a719810e461c883c890bb0144026845c90b7039470f4857823e2b323a1c02d004e1d0a41fc6cf169120be23784828e831d043a28bdb02ee3012413cd4715d604144f7481d805e2b7240dca0d02122b7a232c465148a042458d4805821604344f547f5820604144f947f191c622bc08188b28fdf029c12a87848fdb043450b46cd940e042456b4187830e1b323eec0fd0dfd1f5e08b811d16990bf617e82d88fa7109c30347cd86ce3daa1cec085010e0e7215fc06d057d074e28481dc8387070c0e985108f9313dc28481e08f57003c07c479394c2043461c4791873a022a3c7cb1502062eea3c6cc3902162cc23c5c4fb1b591e2627a8fce8f0f3e5c086810b13dd1e160728d608eff04244eb427596de304413a8bf48efb075c795444580461114183458b9d16162c0aa4779824a048c55e4775805200b401389e88ee3047408d8abc8edb05e40b98af08ecf1d9c08b811316d11d9e5d8811d16711d960b4816502e11d063a287408e871d0c517402b805200ac01389de8ec7047459047618e3a23823afc11d16e518862ad86208eb3047408b8b448eab2f340898b8a8ea72f240898b868ea3127461e473980761ce23a7ca9d02362d023a6c12314ed1d2e5438121170d1cee01d873a8e93150453747478226047408f8bce8e8b05ec0b981790e7e2f923a1ca530a82293a3a0c4a30e7f05a47468170894705d40be8bde862700ac251834906251cf619482ff19711cee01f803d16b11ce601e803914f11c560be87148e032d1c08e8bca8d9b010436646ff8dfe1c04090811d14ed1cde16987d6850b162414285c08e6b046c08f8ab08e67010404b806687ab0f541ec472f95aa046c537472d895614aa395cdcd04311ca619f8c5c8e4f046c5a240a38146019a390cba1023a313a38ec12302362e8a38dc12302362b6238cc11b14111c5e04d83588e2b0d3c261471383d207b4533470f8bf60352386ce3d1c660d7c209470b886e036a2c2c58509611c262e584928e0f13dc283839e8e0b162412b857482e31c140b8817b02da2fda0b8c70517de05c4602470582de05f40bc8bf28e070e342fd418183f206040af465b9806307c2a08c228c4f08f42f842018402043432d458185ca13a42e78e7d0b01080631382008e032cfc08d8a9a8dff045c08a811315011bf608a811302322a3237dc31900451bde321839e86b30d641ec46f383361bc624c85270a210ae62b882b88ddf324c635823305aa396a376c5891f8d1bae6de8d0a8dd302a46ff46e786b238fa372c34f02fa3c8a36fc3ff09051b760398079041905862578f3f1d0104d609a8161008a0d742578cc31ff2190c18046db80c23fca36cca9502362ce236bcae30212284236acb1f02062f32361c0190d851b4e09e81628da31e8c06787b28d9f044c08d8aa4898b131450e45958b2e164c2ca882e8d9b0264033448b81da03bc42543a1874221f424588868d9727c451c824914451b161b38539078d) (q (ReplayFast.packedGroup 6 0x1e92122c7bd056e214a0e5c0af1d0622ba098c131076618a42498e4908ea11cc1e083bd1a1a18a403981ad103a05046728787114a072c11a8d8b1aee04cc04a88b303b6017c02e864b1c5a0e940b88de50f2612ec4798d6a839703d4064807307ea13d41108094828318a42e141319a1a124c2398257026208d402b8489092611cc12b81310d8e362c167854f0b2235dc0e582450486050413b889d0fd2224c2cf85d684ef195434c86970b3e186c2f18d8f111e1f8443b888d206e15343064245907620dc41985170af1072e2c88489113e20e43f3889b1122379c34d8669097e167c44b41318966154c172849308e618a40758489059e229c02b81310582203437a86f90ff2033c5cd8b770e6e1c545d0413190f6227c41c88170fce04c42ce80cf045e379c5bb8699021a091430d8a07169e09dc0e581eb16d5095e3a685890c0a3e743148fc105ce088429e819b04160bb43b080a90d92076c12b8e35193915e62bc8dca8e9b12cc354c8e705760b043ff46058d522154170882487130e2480d44f581ea076c3c481a11976339413687130e9a0b9427a413190f6227c44d88390a5e033c64b860502611d3619487c5078e1d343d88d708f8b3aac1ac87b1804201740aa479b8d9202d40548c848c071ef415e88168baf175c44c43f580b632dc1bd41c390de21143018870814302840e142858efa027c1428f5883870fd40e182859b0e0e02140cc850502159c14245598ab215842e04769850632c23b1c10b165d1d86457801710e9170e7248073207e1e1a16bc5c305ad1d7e7ff8c248eb3387c02d8d7101451cde2d785a50ae90dee1f0837a8bb3027c70e45958b2a176216bcdb9106d07b60f682d686870d0c62c46418e6e190225dc02709761da22eec5950bb9198e16e86628ea70b0c3cd474d864a0ca402f88d28ccb19940368eda8e7f0ca480b43cb9c4a0f2a398c37108f91c4e2c38d848d2b3eb4132468b81523f5a335c10d12123cc452f46399642306c1248bec8c2f350c79888f88803218404087be83db0b6c20041e98c2e07a40f68a928c2f2a6c0f58baa8bcf1c4c57d81eb14d917462e88aed020a27c22e8c109020628622cccb3b02362a5a2a9c553023a046c56045539716048454544d7972e047462344498ec62b62223c00106920cf44dc43f78082011c1e24365959604545eb403385ea00ca14bc57d101106be2998e6c832f00647f3403388a6012422485b10b721744019886d058e0b141588ddf0d1618e430b8815106e02ec11781af20920c240a084b71bed00ce01985d108a6012415882970596065c3d885e7108d0a5e01985d108a6012415884d70066174402482b1032f377c34288510dde20da019c5d10b7216c422980490562112443983650af6377c34586850d1e18e430b8c930c0200cc16282c70cd6207c0d783f70612154c2cc88a3095100ce158885901da00cc16587c5032e111a019c85910e60ac4166866b103e14a40888231209201fc14b814100651746024889a86cb114c243804905621124455887310c615ec29085d10d161a1431c86951902222c1b283dd10b20fdc162866a8c932c7c2738b208bcf148c72686850dde20aa26bc80b108e15f481a882a888f1924421440185c61f6a16bc85905ae1fca187c1090d950b7e28b8cef1ca1054e28b85e6814724d447a404985ea0bcc05185630ae20ba402482df0ea6111c2ad84010b723c2c4e0856f0932127c2298483090e3c64383885f123201b41878153094609a404b8d711dee1cfc0f381ad09ae00ec48886a90e61135e000802d0bc217bc08f82191219111e20082d10e0e409a16fc2e905e6012405187531c76158c2b885b906be38f4000802d09fe15bc28484990936127c2ad845309063c6406e885f088e0c3c1d7820d02ce1d9439c8761069222f416f84d715650b7e16982df0c811b1619b86c484a7062c0ea82528dfb1bf454f811b16851bf608a811315090ea637e83a9023e1d32376c6ed128a048c46846ed822a046446f43c9999a120a051c5b901450c9e0bb817d02e209b45ed40a38092114c243848306d616842d883e70b961d6422a8c7f0922248c71880a3059a1bb446a8f9d01f23cb40398db10791028e24884970b42172c63f8e3107ce248c1b5845708a6115429488d51f3a03e41cf807301460c9a3acc04908a6121c3a98f190906172c1c685b10b420f9c4918fa91c623e941d685f08ea701242298c7f090510960578dfe88471d643a94049809216e47628c81009216e42d0801305d216c43af88ef1ec2233c212866d084601cc41e475f8232045c089892508562e2a18bc3e3062d0a360b6828c89471f4c26a43e982f2128a0b0c18b02c10c8e2b2832286df0dbc1f446b38336416a355c5890d651a762c486aa89b3173434e43eb8ebe305a024c45507d6115c2dc82e9000200b44e6897d133a05ec1a484d901360ebc77a89b506f2012226cc12111b50fae64085a108ae13641d983eb084a1f7248ac9150232049449949159342045c4a247dd8b62233c3ee89cb0232250a1f5c4d9075e32041d985a1088e0fac6fe88c091ff245447f44d988ae16c426c883d085a24ac808483d85d240f4092811f17151f7678f80d489b310ac21185b105d2168426c89230dfd1366640842b05d21f7226bc5ed09b2135c41e460b85b6182a49bc2e305b6) (ReplayFast.packedGroup 6 0xe6a137c70104e209bc4fc8105166d1c064468273144a04145d5440b8196102c6b044cd8e0213320aac78903b61e2c67281548e5b0e4c39647c98f922ed2448c11d022e2cea446ca01020a2cfa445ca37176d16662cc8115022629f243ac07b08ea03ea395ce9f0a963b047514025804a1504526437f871a0dfc395487390ea21ca43bc5410cd5179e100846d0f0d07a60f481030bcd21d608e8117167921ce5be811317711db6792810702162b720b9c1790eda05cc0818ba48e530d341a587288fb7126c2e583711c0102360468d1d0fb5218e05486c88f371e6c086810714291f8649e810511850f5e29483d70fc23e6a430c8eb020624a2423c4f502fd210e17486fe907b0bbc37f48338f961d520e9cd6504be00740558575138a074a415ca9902362cf23c2c10916411d4e3a98784901716844054407880e19a23f7c19f1b0d09d63f7827516fa09cc5fc481f962a042451e419b9d1e066a40ec10914b901c602d807090171ab441784409007110c194840c8fdf09d4138826f16ad1f862048fbe8627043408389f482ef05dc18947dd9a4230923edc0cb01921f3602d8f1c8b07027c2c140d38b423a2435680d28f970ba43f646fb9f121bea3e4c107021a28323a7c74f161d1f161ef84428f6305e43d845b785d216da395c5cd1f8507660848ad2838f071c0ec85108cdf008c3369028872310fc023866e8337066c1c881de8e3340045c043498e321cac62f834918a51ece3d989ed020a2ba23d9c109020628523d8c16d15f11e3e3ac878e8e330d2c3d843919bb2333c10342b79e8e0e42159c2b705661c623cdc79b17791e963d288fa8f630d141a68c568f530d041a38c508e570d1c1a78c548c130d2c1e886090e551e9608589028f43115c22a80668f3f2ee40818b108f3b2b4408489fe8f37041451f4795947a04145dd47859dda120a3b1c107021a284a317c62f019638147508faa8ec316842dc8e930c66110a0a8c18b02a11d66083810b15cd19ae357866a8ea70e54242474f821228e23a6ca6b02062a62069c0cb01923814069472b8696113a208c3e108210e0e20883830825039e073845c8e330aec3a947079ec6055215bc2b3056e200a159c2bd05660b043d446ef8dde0b0c16087a08e0b040c538408d811a40340474701820e043450546fb961628d237ac82705363522379c53b05711bbe41082bd0f8d083629d820c8db33c541e242b785660adc3cf46d783be0b32330c2d50b2e198235ec14f20c1198611982bb09c9014e15d851719d2014c34b85e30f95139637784e50cc1065629281948d7332dc2fe43e387c636922c6cd99081216322a5c5630a951ac626886ea852f15ec14b4479814a11e2357c10702162bba335c7ef178519a62e687848ccf24c44a0465582f21caa270c32109c1190e14182f88c3b240408488c68c1b1b5c082810313cd180e52d81091655175e2eb86b08bff242447c89c90e9d175e086810b13e10fa622d84590ccd01c66898e1d011601c4474417b87d205ec5f281731809170e2e186d9011d170e1cc806e8b6f0abc16643278ab615bc832800082f705ec19345ad80020c24383447d8d2611f22bcc7c90e0a076a2a5c55b0ae215bc2ff450383120542004c9e50012287a13ec55504fa21d227ac6f303363a6a10ec179043904de09b906289bf0f0c7aa83c483fb07f417344bf86920cf462e44bb8976045c69944bb979e048455343f587ea1d1c5a58125167d10ee2db85ac87eb045c0898b8c860704540898a7e83972e2438041c383862f2c08a8abe8387045c0908aa281031c6c5394035806a02041d084931391020601a84f709fe141c2848d2d08c2140c24481c3010209144ca41c381d6000418485710ab615bc2b485630bfe1bec74b879b0d5218740e140818cca1e6c4ca810d118900d618183a1010200d418181cb01ee03d47b6802306e208ec6868ceb09d21d643c38ee901450c0e0408909006a020461b84bb07ea0c0c21d83f5015230dc07b8f6d1a26008c70f84bf00b619aa181c0a904ae3b040cf8d131ec6190c3748302897712ec1fa84df087730dc374843a89bf02a461b80f71eda008c25f8e0f087512fe0a38283048512ee61b83f5196e016c70e843b821a297a1fac763186d0c0e2948d231c2509de38c89d8842b2b0c08d8b8c82831734172822109d20be40ed878b0f121bcc1284035810200d40a081cb9f6a0e820a0c081186e00d404086a917ae23042458e831cd21abc660403581fa020401a814106e211dc2b983ef190a3a0c12280f9026301cc7ca403581023db4098814105061e6c01a837108ee15cc1f78e4b0606321407c87cd1c3e01cc2fd843b1d2500d66ab8d5f029e137426f86a7006a0c2a0a0c08102620dc423b83ef1d8222ba098c37b01521aea040c493010204c42e58e490fd904c604084930e620fbc06d81d08103343409881cb077a050477b83b3042a30c45c08c2d148230ac1a5841f0a961ecc32780811fa5085677b82571aee3d3c450821505861b4410bc10d140d08563de887b107206dc0678a068397343409881cb0966154c172821505861ae435e86d10f2a2e6c085810d15ae281c7a88f851e623e645ca8f2f0f760d2c1f8821703f508563de887b10721f9c067810d140e3d447cc82151135095e30182c105861e720e5c1cb0966091612282c30576))))) (q (q (q (ReplayFast.packedGroup 6 0x1274003803306aa01a4072800306be1174201806b136a0cf404782610612141c27b83a307e200b475b85b9065a273403280830aa217a4188408380020c24763406b800e01a40358e7710820b24431406b80d2001c072800306be00cc22e84030ac615a4696806b074217fa035c00700d20394001835f006611742018d2d092501a600180691d9e3b5c7a58995021623f2034c5070ade01a40358477000e00cc1d089c880d7001c0198493000e000c1af803300d2188407385711d46027c2df8d5d04d209c40d6885d039e0ecc000849b093a0d544da833d08ba038475b802d093216e4174817b0e4a359c0b9406980d201ac30e800700660e8400385bd00d201ac3f880030ae2020c13481c909361274003803306aa13fc283850909320f343d582cb05d2330c104408389361274003803306aa13fc283856909ee0f3402087ab118e0b3417a82e909ea1aca035c0690fe2001c0198f2080d3126c003803300060d7c27f8f4b1dba005c035867b1de6049a001c007000601a4229803310b61b8c00380690066000c229885b11760394065845501720004184857109ee127c2de8265061a01746e28087090d01a606e8007000601a400083090a0e13dc1cf85c90cce03442514069800e16f40018e83093612741aa8eb701ca000418480b9138200b42b88499093e01a4041824110b632541e982cb04ca378c07f85f70bc2189413f8ee481ff25bc08389288007000418480b91382001c01685630ade142427b800301fe00cc42f845508ae3b3c76b82d109463ba404b8ef70e66079c10f81ad02d232fc78688c503120a4474e824d0bd903fe00180dd922e001a001c00700020c242b885bd01ba000c22980331dae330478c839b0cca09c206ec0010612141c27b8ea30fe20e7c4444003800e00041848507000601b406e8f2100073b5c00385bd084e000418480b9138215c42ad84a31dd2025c77b806b0436079c65581ad10c209a43a2800281bb1e443108c94817316e4003408f9d223a7a041c069000e02fc04187d280d3001c00083091d220e6c78984a2800f01a427f849b093e127404780070152034405c86e109aa17141b0804f00460c2c6e08eb4817301a43b480078172023c03485630a0e15bc28485710ab6339c3f086671176121405285ad07e20bcc37085c502d2061406e800700fa0ebc21e8e8281bb00041a385630ade126c24e8441118a3c5421081d28173023c03484ff0a0e02e40688e991d2d02e604780690ad203fc37080b9028a064205cc0b90ac613fc283856f093612742208f150785023e0348571011e03740ea86e103da07bc44485ad0b8a3a540c58265196d07be05485710ad2126424f854b0e562304062826500c6018482885f91dc107b60ea86e100d2023c74a8cb7058a22820eac0690ed2023a0e9c001005a113206ec0a90ad23a5c46083e50a95023e0348dc101fe1b84034808f117619f426884890a1215c424c84f709360bd417480dd1d4a147c26481df055e17cc0f685b70a2a074c1e78eb50a8633b42ca41d38482199c000802d0612141c27b839f090e02fc32f83bd04dd023e0348569011e06462a5894f0b1e2502047c08f01fe1b8474a9067028a01a42b8819104ca35ec0e980bf0106181a0e9c49b01fe1264370808f0ae201a40c882650316138c19d849f20a206b46f182f920ce3a546bd8509055a05144a784871d6e0de417381e7083e00040168e9d02f23b920c8ce9520ce158c2b785090ad2126427b849b0ab63ac4744862f0186005c65086771b1a063c68e87610925023e07f86e11d2a419c0a2806903220b2c77b83d3011e34742498607086e049a0c8c2e90dc201a474484c91dd2049a0a2c38f0bb503fe0a280ff05e622ea0a2c0690ad2152c7bf86e281ff01a42b1856f0ad2126427b828305ee0bcc74481d31dee049a034c3270002158c2b780ff028a01a475189c305a2110447e89c912360fcc20e886480d3075476785630ab603fc0a281ef064e120c6ca85090ae213dc03485c51d4a06440c588c70dad07be0ea832700020c2428384f7205d07560a280ff064e158c2b785710ad2126c24e855b0a620b442208ed31e2a0c142e0805f03dd051607f83270ac615bc2b8855b19ce120c2df40ff83aa051407f8ea30b7e158c2ad85c1013e07be28482831d760bcc17b8f0c83ab03fc75185bf05a2051475a83ab1d6e0ecc13881ad0002270c1a3802d00d217147528169030a17842f7849302e713fc284820b12fa118417381ef0431051607f8ea30b7e09c416880010612141c1ce8f131236046c46d40ff864e03fc2988f190fe103fe1938f19064e120c248849b093a234c3708f1500020b641a28ed70fe2181c7748ef70436079c0d681d510c205cc001c001005a086474e8613007e000c07f898912aa051447b48d385e63b5a463c507093e127407b86a2918b00f401d890a883f24344bd897712f2107c30448a391462f0a461c0af0d912306008804d018922f60838a76915f0bb42a948ab81fa386c66548a3821a286a0e7cea3039e16fa392c49b093e059c1d98ce083db20dc24d849f02ce07b439248a180020c242b78d59041e387a3d4c34b0f51223601387148d17141428684fd0d1509be39d87670846072c1a5826f1122222a137c26f19691c062048387090d1b7e23486de84e300041848e0f1f0a) (q (ReplayFast.packedGroup 6 0x10c04586ff19a611b422e80c3041f0b14321408b9f260de41fb83a70762011c2e6804d00220104021808b0b02083c1c68387060a1b3c14c8201018a0fc4240863b0832124a107c7cb01173e4c1fb83a7008e1734026801119a611cc23682a508ba0e2406280c3041e169c20e4047809a0044025800f01f2010402186ff07ee0ba42cd808b0402031402883d9008e12d4249858505cd163e02080430b1e041c181459b809a01040218011001e03e437f83f70b360ba42d68201018a120425a84928b5b004400780f90086010437f82e70082166c0288e3d008e23322cdc0410086004400780f903a113261d884c888bb0044007882708ba03e224bc1791a3111760208043104e1e1c14d855287ef11741fb804100863e4c1d48cd31a26230424b8f4b0b351176023804308ba10fc3ad848f0f05125e0218041014511762d685bf1a260134028849708b916fe008800f0082010c07d83a88b5b012c023804100a241722d5c0a71981166e020804304ee04240404595903a2cb22c7c0450082010c2c5cb3702362a4a2c2c3711e0d09ee01b86a104f5160e68184928b03011c02080430df915d61f385cb0b4213c22b8c0b511ae03e2292c5250b0915be091811f150514d62dc8dec898314d426045698b121a9c178419d8a52067418244c18b36056c2604563824629aa2adc2e50de6358a2aacac502362e3a2a8c7710e95153e29e84a68a9703b43054271926e09c221cc0750871151e55681151761150e1ef88028a6f127c2fa453182262e0a284c3a91b821422217cbc1021604345768a191b820d7c1d440b3816610bc6d543d78b120f5c80e452f858a08d441f451f874e1c0c1d88304831335940c4801d0b1503ce07985871e31145612a82f089eb076c3c4878b09e9087e236821e8933074414d84b285a717446ce85d6856b07dc74285c0852f3d2459e40b38166337a0b5cd6d1f5903ce23684990b42124a029c87100a6219c246816b0fbe0b8c29b85df0d2e33fc231886e80a705ac3ef82e300a6211470b886d10de145434b85e30afe20242ea8d8f058603cc434416b90de0a5c438880910da15fc3428c6b02d620a214bc0531aee2112079c6c70f5d014e079880910da20a4438852f10de416430a86970f5e178c0298e5710d20aec5d4405390e221b4414886f05aa165c02940f390de03cc70b8dbf0d0a31ac43882db0a2903ce11882411c2e219c079886f052e0ad46be82d3105114762d084468a2b34144358fe50c562192288c5a10b0e0f7c17844f7846e13da284c50914e60454576450982460464532450781da03bc426418383063e021fac63d04fd05161fa8125028913fe3239041004513de0a3826489e71684336841c85233e7414844db8bfa135613c85d686ff14f40cc400180020dfa264c0010b05102e000840a897f000434541c78002071a203c001080d12ee0008d60894700042e1449f800219a221dc00108750e26000838881430004050449d80021cda142c0010509126e0008e7480df000403744998002233a23ec0011245080e000820283eb00040fa446580021cf2230c0010ef9117e0008580826b000409a40c78002031a0c9c0010325037e00080de871700041c5438580020e1221cc0010871115e00085ce8647000419140a78002029a22ac00108bd111e0008fa488670004808443180023402214c0011e85109e0008e4688430004695441f80023da220ec0010a9d0f5e0008f0887ab000478043d380023c0a1d1c0011c6107fe00081fe873b000478f439b800233221c0c00108650df60008df281670004059435f800239221aac0011bad0cf600085aa864f00041c04077800201da18bc0010cb902b600080ac8623000465d430d800210c2185c00108510c260008546860b000428842f1800215d216fc19f1c050b660778ff085a314bc16f40dd9e260372148c01b00420dd431b4279825a1e720f9c1f30bf909c6331864084df0b142aa416b85c205aa06ec0dd0dfd09362978ce31ca1054e2468152843f02a46fe421b800217342a78d6084332b24091811f151108260398e4483e704942eb41ef8e3a1cd42a0877909ad07b6091874c8393207c0e4846483ab0bbc174885708ca1504402881e838308043dc87f505ea07020e9c3710f8100962fe88b505ea00920e7c5410ed907262a088568383150401741918232047c59e417381923b041f7903282d30e5c17486be828b0fd408c8747167d0506085872e826f04dc09284ba826f12ec08c81231535049e7c888b081ff0dc4647823b03e503867a980e081cf1e1452540e18fb61b6206ec0d91d72036a06bc47d0d0d005600d801481a33fd428e40b9810e0f5a04fc2c7028101960bc8064811f0d1c25f40838b0e0c5a035c1c1026d01a611a86c0802b00541be406584f22482003c7b7120900162368cd2800710642264001800e000418485630a0e15bc2b8856909ee127c001835f00d20194002808f11763c2c1d185bd0b720cb413285791b8a01741ea400580ca01a4001800700d61b8c74b8005096a216a002c06900ca001c001806b0dc6034473b809f1c3a0de442081ad1d2e0114072835f000215c424d849d06aa11741f885bd0b72099422382f1000a13cc26d861311b2259c146897680d7100c2984065800e01a4072800306be00cc22e806b011e02fc06b80010936) (ReplayFast.packedGroup 6 0x9040d68a8b03d606cc20f826b194906ce0258e1d03663cba0f5c217170106ce5458b6b05da012c07a8241054a0a6412181d7055633aa006c04b16d62e0400681b7140e383c798805b03662d3c5458719058632dc70f822b19862d7c0f5823509d21f9a006c8af16ee012c5458b6b17021c640868a071e62383c02d8f2f196e08ac006824104ca330c13042ab835a02a448e8f87061209ae3258b77199e09865af81eb0ca9068605488630341097e0b6841c84b701cc00242538b96003412985110b4e00d2119c2d50466165c2724253801a0c5a115c36b07ee116c6a6404f809e110a106c6050051080e1f6830683f30b8c01c41f78a520db20fac7630f2907a62ad879e839b1bd43c34175878205d2034c2c900d1070e022822a837b0c8c20341898646127a0c2c34109c105f628684c882ef37b46818185066e14d429c83cd040a057c2d1868300b63bba0bac09903e9052e1a884648083116422d8040826b157c1ad412981be250c08a88dc81bf04d41af814b133e04a409a835f1dee037c1658e8911fd04a6094894281bf04d477b814b05560d7c2e58943133e037c2834129825224720a5c13506be0ba44784135904e370441940e3876a080a06fc0ef01da0b8441140dd839a12b482840bd873a337a037c18f00cd00e60148dc1007202f408d80dd0c52015405480df0b4209ac7608e770f8a0ef403789d481bf18a402a849308da154c1af8a4881bb02a443180f900e6275205ec62900aa02a4500835f00df0f942a9405580aa047c0918a0106be2a0202ac21506be292a01ccdc1005200e402a806f1e16009c086811f184e08546258efb183602f4044817902de30345fe81f91e9d02f61a58341188e0ebc6214089807607a42f6406f80aa00a46e08039023e313202ac0291b8200e401d80a90c5221d4037808900fe009c0548553076637f48108c4508e63df405e885b1cee38ac19e83f104c2310402a872102ee2faa05ecefb183202a4624834b017a3b041208261098605d45f540bd98920fc438981fb02f205bc0be817518162fec390813517d5022603f875e80df02a443a803900fe18a4236821f1c363c6444486df081203cc45580c30a3e0e7c2948257117100e60868b7d171600e436f80f280732e2c785810d16fa02a45c68123150201cc07d80f910160b141638ec11a2602f42478400805301bc0a580e31b822b8c30686d50ab600a41af879f153604dc01c80df07f6037473480d901b6070c1b3839500c2016c00e8017178a128c04483f3068e33445d887b103f5038e0a581450dfe2cfc1af8a110c1a009c0868bb9179a038c44581bd03120cec1d9845508460d2c0e541bd82f205d40b78767174e13bc5d54189807617b426180cf04823c8c74881ca81c72cfc01d825f1efe038c175825b07e20ffc20481f7039610ec5e2818917a20d1c66c8ba7037a193a037c06f0c1a37040898105140107de2b38255097507a60678f2280df03b40a5835f03ee04dc37f86d50ab6037c7fa80d901b61e7c06e806100b6007400b808906ce0e6403785470a0a3344157820703d21f620fbcdc10dfd052e2e685cb0a95037e20c86ff085610dc0e181f70ad2045c09088d114ca2a7c0858341154a1d3422786510c4a15c42c3851101be3eb4129820d02962a422b8c053090e0fcc1ca8a9c8ad315a4081811514d915a62ad879f0daa07dc37f842b038610dc20c8ae315362f1c014803906823c8c2b489330856161c28880df203a094c5db8175174d15a6029848707e60e545e2455b820e042c571420d822e048454b41f78dfe10ac100860d05c60bd417982070c0a066c107904f034a16dc10681f71f590b8e17182e105ba1fa2171c7d505c620ea2a5c48b1265103e07b8004880b101420744ff815a359227ac36708ad10e62468882845703dc115412f8efe04bc6a141598462152a042c08502b10db621c836c89e70e8c36442038136080a270c34b069e316a264c50509fa026c03b44b585ca35dc11081bb06be13d2006cd1d01ee0034002c0050ae11286002856888bf00142ad426b800a09aa22ec00509fd111600284f2852300141484169800a05a2218c0050f410fe6002866e87d300141f443f7800a138206bc00501ad09f6002827c806b001401a43a7800a11121cbc00508bd06a600281a88573001415c4069800a01a21c4c0050d6d0cfe002839685f7001435a4299800a1aaa0a4c00502910a5e002869c84f70014353422b800a1a8a0b6c0050d2505660028680817f001433c40a1800a19d2045c0050ce5019e0028d1e80a30014338404f800a19b2026c0050cad012e002864c808f00143234045800a1912021c0050c6d008e0028022808300140334037800a0fe2009c005081202fc37b4011890a0c5c243400f85d20802002c0410086003c0088013000a20f2008c00f008e17341fb804b008a010402783b1074e3e4c0508431011635cc115400f808e17341fb804d0096013c028827b1daa3c143f7852909920144026804b009e09ec7828047058e3b542948f6506f20fdc01b8011001e0104021801307ca2aac2c082fd0e4e3e442c786cf067e35040b6802d05f612840ac427b809a004402080430532004c00285810dfe0bf4393833f05d20bb42c782010b3205b4061824104f609cc1898296800b00141fb4299808e01341fb80110082))) (q (ReplayFast.packedGroup 6 0x31fc812813a86870fdc09d41af8ed61e040d7877a865f04ec1fb813b18fe11441729024864b1bfc6ac8552862b0e34210430588722272181c3a106e2137a0f8c7e7107207c444b42078476081a050c40f0141045604983568203020c1c5810081230894048854e82270454089858a822b2cdc08a8a78856f0c0c415427b80e6343a108cf1b042109464968364810b14a46bf8085004508fe11c823704f60bfc1d342078ae608f41b48022830b1ca41a1818518bd080e72b8d570d621f620e1c0830b81069e785830482d32514217413d8ace169c128413981ce370410a40d7890639bc24240898ade1552043c1910a622f02041c283006d01f60d3807c806f0bcc01b404d809a413c06b82af06ea0ddc022c23d004500de17680370b7a172c14485b308660f0401a846d0b520114679834d0dfe3ba42f340458512172c21983c1006a11b4106403785120bb42e585a90b6616f42198e0d006a00dc2378144806f16f42d485cb051216cc2198e0d006a0bb424d803708160adc0b48e7d038601140418487062a0cbc10140378b96126c2d485b3050e0bdc1768037010e02442e58207027a02241b8835b047d021e01b85cb093616f42d482890b6610cc7068035050e0bdc2dd8087027236047168e8b1dfa0c941e283711c7a0e1c3c485b4864b3ba404d87890f160f0a043c5cb0b7a16a414485b30866383401a82ed0816021c1718f951dd217f215bc4030d86001481940878b7a16a42e582890b6610cc70680350b760bb417b849b006e102c14380871a26104c15b8403056613ac19242b78b7a16a42e582890b6610cc7068035050e0bdc17681691cfa106c7078f4b06be0ada043c487014a0e8c0d9823f0836021c12b441b82aa095a203c90509e61e1a201c5cb07da1d42098c5cb074603e42368130869b172c27f4343869a0d3c1a143fd922a04dc1af81451b8208021fbcd0d0c3e40ca01dc03b0a31085e24c85528237046c10b41d183a203f41fb85530932042c0868a710dd2275a1fbcdc107ed07460e88aa51b821c12094c62902510fee06f81d087ef10943bf43f3913e123c43d43eb98da17021e6c05d1b890e3e26884dd071e1512155c2ab12090f062488fb2873f2064247880c873b07a481c85fc871f14b444c4291a09e0a44157436f8f0e0ba46a4429384620b6c149436d85c200e21b3c0bb00a50b6631682d882bb132c72c815d06690d86288849286b7007400b83a300850d5e1b7802283770b9416381ba83b3047c0ec435396e2047c60d4351825a1b321a0c34107d6150460e811d16f50d065b2811d18010ce64488f8f176d0c9e19385d8866f187c1d443298b121452182c403064611e409542eb8852184418242c98b4e16f42d542ab84020e3c3c741b7836e195214ccad7023629c2148c1ab004509ae085808084c3039401a42518ac2144401a424b9b82369a115c41d052212820a3ce7d02a902260af8cd1094d00ee5f38be30496304a013c03b004e067c0f08484804f00ec12980271cba076c2e68f63138a055417c80610b62169c16784bb039900ee0cf81e10f16076c01d822b08ed00ee19f8e5d03b600ec151825105f100ee013819f03c2169c00840279cba076c044803b033e07843c58e5d03b6173413582610546094c0138d0d015e03542888061028e1c1a130c1db1cfa362c1308d9284d7076c0cf8e431f220ab4130c15503163eb201dc03b033e07841358e4b1f5a0ab413085a1088202bc38742618f1200ec0ed8e5d04d6392c14c8ab9033e3eb415681e10f16094c04f87ab079a0d4c19c826107b10a9e2cf8c9c853309b464e859f083902261288056807739740ed818b06c2067c27181e10f16094c71782a70b3e00440bb8034804f0be4151819f03c21e2c72e81db004e062c2d28011006a10fc1ab8c7309c5009e04f81db1cba094c13687891572392c01382190f161e246b8805f00ba0f0c0aa80211dfe110419c4027833e076c72e825304da1e243c581e1013e0a6455c82f9059e0bac01d8171004e047c16482ab0cb6033c3888088859320dc3f288950ede22740678fb70dd5009e0b88027059220dc3f2815b11290b2615582c912250c264878b6c85d70d2419481848593106c247883b0fd2226411784c085573c8c3ab87430e82407210ec89d027e10e2013cb5716aa2d6c5a98b6313f20d342a08027043900ee01e803b16b62d4c5b185410ee50a6637c826d02e20be41518299124e1dd41a48d1b0c4609fc37d42998b9a3b042888035081232dc02d8d710555094e0cf81e10f16076c1208f9105063ce46bb82991b820b2412985a50b4205c401a848707e21024175834906120d2419b8d1b03f6188c13f8c21023e2dd219bc7430edd0c2601e803b16aa34645ae42eb8f560b5639c82ab8e3a08645598715055600b42b742539f2202a411a841d0022094a164c2350b9a169c2d542ab8e3a08644468276853335dc716426b833e39740ed825105da0a9a130c05d00420552129c22b01f601cc051422b87c2051a040c71b14c6047c04041eb8b0e0bc41fe85c0828f0cfc07a8c8f0b9a121c7b68477004615742b281470c5e1e1a055ccb11aca02ac15441b39cfa065a064cc810069012e376842f02061422006c91d001a0d7c0f5400d8aa60bbc00687190366012c07a80c9196e016c0f582531c3906ce38c8b6b0096) (q (ReplayFast.packedGroup 6 0x56e6d786851926123c42a9007107503be803882c803f03bc0ad848d003e118c68885e51bd21a3c6d787f682b71f0c006851710aa20641188c9b0d0a324c3028da0828f0f9c7ed8e64827f0c2c249413b85fe3bfc1f5404584760112099c0d901b6016c0d94121831a060a081c2c504a5033e6c58146819b173409040bb837e1c7a01bc3290af10036006889c803f03bc2468466801b20dc2cb82e1001a12346da889a801b02ec029888307c2057c006873109ce232a006c15b02be220c00f800d053620dc2d3837b06da227200fc15f001a0b1c1588883106e0a2c09f889b09021eb42ea868518d637a444e400d803e0bbc167815f02b6167c44a8883001a04f424084e7006e20dc0668d0d1106057c145813f0276159c274859f001a0f842e580bb093a169c3b28103170630cc61d80cf069e1d74226410382be220c145813f019a20dc44d81330206177468386990a9a15f430d87cf1a52203a00fc15f02b6159c2748837019a3434441800d051604fc00f84e70279007e00c801f042a0b84099415b82be220c18b82a307c2161c23e8837019a3434006828b027e172c0ad84e7003204cc170810d00a9056e0af8883062e0a8c1f0858708fa033468685cb006a06f43c3835f0aa500360af888307c210742cf828b027e033441b889b112a003444082e10bba1a5c6db85e310fe382c36387b4801b057c44183e1083a167c44a88371aee14bc71680cd1e723a0c162828b027e033c006815b0fe5003641b80cf02be220c1f0841d0b3e22540668f391d060b146bb8591046a0a2c09f889b05c217cc2e386970bc6059c7058db7001a1e5c2c687ea82cf057c20e859f1aee220c145813f106e033c44a852f1c5a033479c8e83058a056e0ad8b6109ce00320afc883106e226c0b3813f10b237a434b85e31b5e363c7058801111e057c3d34167913a20dc330889a82bf080c35e884e819b220c05d8053106e12440af82d71fca225463f8d130b9616842c3831708a61ab41ed81c3086608b40669025065613442fd84c103a612f43f9415f98fe0f9c2d08587062e11f407f41339b76226a081c89b0a420b0440340ff847a16841f384910be2323c26c80fe8177040c1f880bb1106120c1ee8129110603bc0998851024220dc3f282dd110622741828ff10b2e3242099c89b05760b6444e40bb913602ec15d88370ba6401a05dc10310a204fc2e5889b0af60b1c41b81210fca02ec2c482350d8e147444788790a360b742ce8dcb113902ee081819f07e2226c40a8e03058202ec58b84e71631048616384b48207226c3dd8dd30d0a324c08187e5024222746438851027e35dc1728815017620dc17080390c91048644d87bb11060c1466a410391361eec29185eb0206220c10e8cd48207226c3dd85230bd6374c3428c6b027e20dc68b889c8203144424140f981f22aec0908c2681f304947e840e384de0b9a05cc0b91f29002600481090ac502e655982470101029611a826481431fb47608006813f029424183ef07920ba406d814481330d7c04380130401010e0218dc100ef0ba40a24075966a27d40da8b388087004c6e080868027370404c814505de028415880990086095c04f801280870d7c3c5878911da0d540f08529033a01d403b80430172120a009c0a10132004c242837111d9004e158809905da0284009824481930e34071401386be1e2c3c484f706aa0784294817d00ea004c0218482813f0d7c19f823509061214156840909fa038c018409986be026403980a901f20ac40648f4f1eea027c12b40c980e602a415880f9004e083c12b4099814201cc78580a901f202641588dc106be04cc013880b01631b44161887b019e20e2050c2b106be1fb403980a901f602845ce885a81430ac406440959ee6025204cc2b11b820d7c189803f00e602a407c810d140e3c2c5028125140204cc01389fb04ae0904104805b0136387c50183f106960bb424b89fc807f0434504403d84fa3ccc115401f803e26842e68270803f007c6d9809905f20ff40398ee9004e39f4228803d0372140c12e85d6807b1e8c01e8b8d0b7a16a41c886d0807b0b8416e8798803f0ff47a7810105f100665c1811d184d005e01e80a1002e2eb401e813b1b82040c57e40178276005c1028018803b251408288c8802f00fc00b8c430142045c5e9401782ce04ec1df83b7016239a406c861f198a036c6d5806300c2007c00e801702be10d40c084c70ab21284423817681630edc1d7813b1b82059c6398c9d035200740588e8504d205da0d4c3b7075e31cc64e813b1b82059c6b680d500c21b4c0bbc13b1b82181431c86f882cf028409d8167012606940bb8205209e0abc11e8ff500460cc4313417782ce069429e8093014204ec01e803f17fe0ebc0bb904f055e08f422e8ff482ef0b940b3c13b035206bc00cc1c7012a006400b837302ce05dc06d41c780ba016c0af801d01a906be050803d175a00f47748105145106a605081af03fe173409d83b7077e06a40e38ef683ff028401f8bd3022e310a0d9c017012906be0508cf302763ba40d4cdc10ba10286050827b0275028609d803f0b9637041af80a1075e06a2050c5cb02760d7c6e0803f014206a6593810914ad028609d834318fe172c197834d00e602bc7f283bf0662117405081a903660e040ff82b10aee144c0d7434d8686) (ReplayFast.packedGroup 6 0x742de85b105f20b941518ee900de009c045813e803b007479c800b00ae010c02982e51ae21144774805d004e05547b183c108da00d2029c00b00ae01cc0218de105f201140418bae803b002c02b801d0546014a02bc2211e9d014e02182f901060a1c37480ce803b370400580431bc213a402b82ef1ae23ba402f805d004e39743c481db043e0ef4716803509720e9480e400b8086067c2e681bb00160bbc17682a3003a03d407b805304821b1c79c82c909ee090c0349053088a37042b285a502e21ce401a846d004e2acc10c808703ae09fc1e28623029627740444053803a002c15180430b9a014c239846d00de124401a406f8b4e16c41784053803a002c151800d05de0b3c021819f0b9a009c03880411a1a056c0a885a1088e16bc029836700b3240c0918a750e9229a2029c0530ff2206402c8816803b002c1778043033e007401d8027084a1ba4020c26b1f2900ee15182cf0b9a124c2888e031e320dbc212807f096500765d780431ec6002c15182ed05de06ec2e685890d8e3ce482980a90dd20214081878b0f12124c1868583078e0f2c1eb400b9bc208f40218e7d033e332c005808305ee0a1c07d806d02a9002e01d819f0086332c0dd85cd001607e400e400b80860be411482271bc2157c02085670b8200ec11e819f19961734037862f196e154c23684850a3e0f94204800a80df15cc2b380e900de18cc09a84431e3200d2020c03b033e010c66581bb0b9a16f473b82f9044e08a4020801d1e32154a00ec02f01720204064801c817b0e8424981808077378411e8573008606ec2e68dc11a1a035405e8d6f02d6060c21b8e7d033e332c43a818b01f6008c23683070c621f7401d80c8831739f46bc819f199603dc03685831d26149c0f186311dda120c3c341839a1a370473e8cc7030601b40f94183847a0cc40114181892a08520bbc5cd0179059e244812506a5056e21283e7010d01c67018cb700e21ba20a8c68900e21092087c2cf039a3a2405140c98d4a1ff416e87d080870b2c021409b89ae04741844043858e000a017c8bf2099007608780548013020c17c4003803a000c00480430d52007e31480f9203e40941af80a909b50026001801d032e03f431482ef001211b423a801f0bce22cc7448cb71cee12fc760800d005e22942a087930192000c00e80a9203e3a2415984b2805f0eac130813d0f89007e00e80fd001211d423682ef0006065c31486c910c6230c1af801f001a026c230828502a200ba04dc01d0d9202d4314835f1186218c07e847308da000c1d8809a803f007436480b50c520d7c461886301fa0024239846d05de000c006801f1f0a026e24e802e803f002400682ef00063d1c00f8009003a1b24314835f1186218c07e847508da0bbc001802f0bb20d54173402f8f1a00bc03fc10b053100be0f2854111c5007e00e86c9016a18a407e84730939002600e862900fe00240ad86c8801301fc1778003003a3e740cb80fd0c52059c04d802f0f0e175c238800902a2032403c80050939002600182ed05de076c1598009003d059e03f801d0c52407c0adc0b5016e127200fc01f102d03263c481db0de23aba04dc003003a065c7448cb71f2a01841598dd5034101fe354800d05de000c00e862900fe407c1af80b701521e1c0e4809b01923bd424383590c6901fe001800d003a3e5474488c303aa00740cb80031f2a3a2401780fd015e0bec6a280790d120b9c18a85fa805f03f4314855d0aca11bc203400385d200bc001807f003a18a40b380e702b640940ec805482bf1274012415b80fe000c0b3802f02b3039c097c12314da04244ea40e19a92350c08c812d204a1b32001c003005f122400682b1005d000e00e80a91d820fc480f8cb700b6018c25f8e7719623a240068f9d01fa344c35d8ab304320bd41ec84090e6a02240bc802d068e04bc00f877b00060382097c2e903dd04660978d48810f0c9c7a5900a80ff0074314835f118601fc174832500aa049424a401d803a010c04382e9122a0d7c09b40878d5205dc0438119125d021e02186a9010e3a240bb801d06be07b2021c4890d520034017c15f003e205c0ac889e803b010c10082cd003a0bd4174802e803b0074244815b003e03b6442889e80873a2435480431d121aa400e848900ee0642021c843056d00be306819b04e100760bb82cd005e13e4280850d0ac215ac2e58129003a0ecc38483bd05ea120c24280330886077c0068fbf1d120c7c19081c104da062c1d2402f805e010c2e8402f83020ecc0bb82f5005e0bcc40d8179001a0b340d686a903821ee42dc80ed0f6506060bb80df05d20bd417982cd035a1aa47448e9107660ce43b38423039605e4076c34b02be007c07687770ef6227c6458e9c82ef05dc167815f003e205c7af8d350d3e227c6ed800c82ef1aa44398e8903d2059e0af801f05b6227a0afc01f10a5056e46585cb02e611e4666833706be209c04f820081df0ba409b40199782343400c401f803e03bc2be815b046218147ef415b90aa381c6f4882481df1ffc70a8818803f1aa400f80ef02b61ffc408881901da0b6c7f288130b2614cc68282951d4d056e00f815b1096221c30c883082b703bc3548daf02b61a1442a8c6b1fca213c3028d0482b703b46d786851926401c149883a81df1aa41cf8daf0d0a324c0ad80ef1091)))) (q (q (ReplayFast.packedGroup 6 0x150c01a40238002006c00b82f509d215cc2b3855f059e39f417b8225044606942498431203a110c29e83bd0421000600b822100560b843d185cd05ea13a42af8567059e0004111822519e615cc00d804f008a0e5c73e823d008e0fe401182f70b8235dc1f480c71ea2175c16182788057005c11082f519e60b3c00d839709d208f402785671cfa0fe41118d77000208942b98045008e008c2af82f70b820fa42e680c71ea21bbc26a4023801a014c12c82f705ea084c2e684d100a616e401a872d060e18cc074801304ea0b4441d401b802e0bd427485670abe0b3c67982f7034a1734024804b0b82006c313804f0662011200dccf30d1206940248dc109d208842e684370036011403d8073000e147c783401b89d215cc00d8023072e13ec25583068047088429583968037006c679868900c6370411182211aee13a46c0855f034a173418d820718e214ec22f83850e5a1e1a00cc49d0131005e0118017034a0b3c015804909223ddc0198018809334346fd402b8a9e008c0218d770092005c00082cf05e60034015817f06fd00ae77b802b023a045c1588075053a01cc08e8117005601d42bf868518d6122416785cd009a20ec0a98d2f203220c441a882d02da03d40d183350a763792026c57f0d1e1804346863f0a2e047408b82e1045e01342548109098901360a18893009a27f41248110809b06d4200838f1c51005e01180431aee0b3c00b80531dee14f40cc817f024a04745b68a0916a206d4015c7a305c21efa00bc54f1b82008c021800f0d12016c7988d77034a0b3c7c0817f0056343420c80af19be0134179829d0b9a09ec04a8125002e1d3c2ca80490dca1b2c084849d166501360078043059e01346e08d0d0d12016c7988119082e09ea026c2cf00a63bdc02680731d8202a45ce80fa809b0d446a1402380460b3c679804d009f01b4039808a809b13a411e8cf3001203ea011c2cf09d208f42b98e7d19e6069429e80910a9e0ef41dc86dd0332008c18382f90a7a04841448067017d012640c82e10ff1000600082cf003201340248d0d0179013602682cf000200640768d770092124c0278cb105e6175a027c2cf00020064039804d001603b46bb80b91a1a124c7bb80fb015211246a18485090606540ab830e809b0b3c000801900163cc40d2805d044a025c7bb844a80930b3c00080191aee02e40668baf01660af4024804f05ea027c026404f89d2096c07c404d9aee000407682cf003201242e680d30bae350c14e8100809335dc05c80cd01660af400082cf00322ebc7bb81a50b9a14f401984e9072e08f400284fb1bfa1b7445f8dc101aa1c2c003851f078d00ce29e85a105ea00cc2a786dd04f60ef40274019834a17340078c8d209e33cc157849305ea157c2b38573047a14f42a7804708ae0454019819906be024c1de82b50a6e057439688268003069416780cd000205b40068019009a413c67982af08d60bd411e8c7f01b61bfc3b3842101260ef41d9802308460c1c2a0872d0fad006604182cf000205b40668d7701ee11b400c855f0ace0a7402282f91ea2020400380a108b6098469b85368033000424884e905ea1734167800102da12746bb800d00de020c0668d0d0a9e0ecc1de8341030a019444f82e10e461c7c2f640019aee02e406680b3057a0b3c00c82f50a9e0b3c6bb80b9019a02cc15e8019001e0a7400681a50b9a0d7c00084190b42034c02481470aea0ebc210852b06f204942ca86090c0500061678d770172033405982bd0032003c68683f305ea003400780cd1aee0694167853d06e21084048819902fe00041f0846f02e6185a000c29d059e173424e847701360a7400080110e2e14ac2ab84b6817f008c19981628033003c07584e901fe0fcc00c40b990420b843fd40b38f460b843e3409f9dee153a04cc35f0766053204ac57307de0fb4237829081130bd436d867f1fda39fc04585e70112030c062813d04bd022e0298dc103e502267f685e708da1f8a043c5390b3e133a042c2a3080d02060038cb70fd901f608f8b8680ef03f4007407184ee047c09189d280a7014c0c040698456000a02fc8e1158d00761728094801f020400e800300ee01c4007805f1b8201a4043813700fa0ba4068407d89061214001858907be352c1be80d7070608fc03e82e6801f021c12880850aca017c00e80030b1201c46e0806901ae003a043c071010a01dc6e0835f001d021600e820c80bf0074001858900e201dc059404b8abe02ca00ec04b01de007403881331fea0694147401d803a02141ef80711b8201a40d282e5055e04dc02f855f085a104c329853d090a0e4c15c401d80960ba400e408580d2120c040c0df04a1012e0388dc100d233cc025808109062412025c07100d20e84099804a810301dc28880bf00e201dc6e080690abe02cc12580d7040101de37680810b9a01a41d780770916251203bc081079e15ac2b08069074210f403b800d009223c40d382aa8103142c28085cd00e201a4245894512760e8420c83c3085a24fc304837900ef12140944071828a01dc174807080ef01dc0408069091605a408f89068103173403b807181320ea2034c06906e211fc1f3861e80d30dc447483a908f6172c04f809880bf189c15785050a1e06940be83c280a7049408f812315010076171802880171734021800b00ae) (q (ReplayFast.packedGroup 6 0x8c014846d08de3ce40044023871a0e6440240098b960a0c6608045007a02d47fa88c3085217c41d68804800b00bc002803507ce001401a802f06d6124423b40058f0e00bc2e5835f005238ec0518473005e172c2d38057000e008a000c029005e172c2c383e1000212043c38411082a01b418c800500dd0006014802f003e000401d846d00122014789880502a20502004c01f0052161c000803b007e00bc23683e10b96009c00485a700de0e8c151802a804f00a4017803b08da3d2c00f8587000200fc2388405004e007c12b8c850506098c0b08fac804f009c0ed87890006053c39f403fa0722014373832d080900ee01d8028800300a4000803b8f0e387404e802f0b0e10441f085cb00ae0022000c02f07c2161c01485cb010600ec24e85b9080a000400482a30006098c7ce8e8080030d74177818f073a00040018263046e12bc06e84e300d61f6a01dc02f0052020c236803b05de0e740008003190a159c05a802b1f5900ee017801f00520f3c236800903aa3c4c1e7810b00b100a6482802f0052121c01082aa80530804482802f0b96007c2c383e11a3a1c347898759007e000c721802905de1db42a086af0076127420282a106ba18c412b81dd1e8e149c180403f803e161c4828201005e0f8438687591a3a3214141856704c600ec14081c3080a12bc0b0835d03ae07143ed84e28077080422c845b0b7219640e786ae805f01042e6803f000e3ce4152802f09061e1c025835f007500be020803f000e0a8c1778f390b9a161c28884930742012c1698267057e1e9419e80d6803f007c0178007008303f401f402f805e000c2e6803f0546010402584830a220e8468682d306be3e52025c0030b9a1e1c1af8054808300fc00b878706be1094259403f801e24141008753092500be2c48c851e7215b42b3857300ee03f401182010926120c22980d6803f172c00f802f04020d7c15b80d11fea012c6b48002805f00bc00f85cb08de11b46868f9500e60d7c2eb879d025a17f401f800300661eac020402f803e172c4828787006a34341af8f95005e11cc02bc90500de16c42d38084803f007c640402380061624203401f98fe0f9c2d085cb08da051c02b80230006065c034801f0b12321411c807900e60b9c177802b03863c6c29e820a804711b42e5800701ea0a8c1c480110042008c40f40578b9601b41af80691f2a1a2402d800b1e61015608784250145013e2118551009e18a407e835f203e02a445b846d0c05013e092807c809b21f443d882d04662122010c00d004211a42e5804f05061624026846d09020f3c2dc85a700de064c0e08237072a149402a82f51bc6098a02ac04d004211b42e583cf03820f4c1af86ff05fa0ba443b404f809a008423680031d22001c177800d0b720ba40e7866a809b0034023c02108da011c024c04d0092000a026c2c505d20832024c2e9000d011e024800705de00842368e43000233cc02384690922012c02682570162107411a852f062616941568399072a0f343f7404d8922012c24485cb056e0ef41af8087099a14fc48f85df049a1a6c3de860f03e1012e74180db01b21f341004049808e008423683790006124406880030482172c1228283056e21cc1af81fd0f361f24266834b02f20fd41e84047808614a4010846d09020dac2e58491084e07dc041804704023ba41ca80490006067c18882ad0776081a024c0d101c61bfa023c0430b96370401c82e7001205d437f40399f220b7a010c00f007211bc01080330006172c68680830482079c01282e905de011443180a9203e2acc7ca8735036e01c2022c03d00da01cc4544025801a172c00783cf00a60d7c80f80b5015212743028024807f0bb4174803c804300e4007846f0b960f3c010800f05ce3434138805306be407c00680b50152057a010c039001e11bc24083cf001603dc07a8083008a107468685a5029209bc1628e1f0a92018c02d80211dfe35c479883031f2a02c401f4045801e1204760804188de172c003800d1a1a0ba4151849d03aa3ba40204039801e11bc2408039008a003c07b85cb079e16841158ec100920d7c0234049801e01242d881770a3a229c02940498b96003c07a800b079e3e2c0238e671e61011e006800703aa0a8c24e4045801e172c00182e704e21684034806d00e6022c09c8329025d00e600783cf0066000c2c481d3203e02d428e403385ca001a015c0030b12407c71d826b0261001e003820f005200cc021802a806700042e682f900120e2c65880fb00da17f2015c00d005200042e6829f053a00ac3448dc11a1a02bc02d85a10a223cc46a4801709060f9c0a3849d004a008e1d68022805700a414e82b10b9a00ac0298017042d00ae00080390b9a0d7c014829d0002073400b805503b2039a003c02905ea39f40158d7709da362c7a781ab000e111404480bc80570bd401480010056002c36d8f510d7100ae01582f50052000400584e90446157c2b381a50b9a3d442fe808b1b8232c473b8cb70aa61704031846d1112147c05e84f50d8a32f2015c2f50052000402b8f51007217f2014c0010051008e008838d05d5006e20480ca802f3c6423683608003000417140079ade1a2436d82f8800335dc167801704420bd42748cf30abe159c2b9801b0002008c33f846d1ea202040508045000e039420683e3063a) (ReplayFast.packedGroup 5 0x5436f84a103620b9c0fc40098b4e0022009c0011b82001400182830016004437f82ef05ce079c00940119b82000c14186290152218c80f8011006a154c25983230b4e0bbc01b8244802302a480f88631b82000c1208d591f2a2acc029807105de0b9c39a81e7036d002e00280030506002c17c82e703ce16840008dc10b12004400783fb0dbe002425283bd0027000c12082b705fa166432a81ad048900460008dc1000a000c2c480a901fa407c1f384910b42028c0048f8a801700046e0800500060bbc00580a910c6407c192808a80170bbc2d08dc10b121d5400786ff00121b7c1de84a48013386409585cb0159001600285cd000237040198013003614441cd805b0012002c7608d711e62107414b80170966046c0e840098b9a00040028013003614441cd805b00c6029c6e08009055a003c02880391b0e12e42d787ed02760eac01880108037004c00382ef006600046e08005001217342af8573054608d411d81890b8214dc00780270c5e35e41d583bd003610241fd4013800e0bbc01980011b82001400485cd0026157c2b982a3046a08ec15081890b82086c00780270c5e35e401a851f00c20fc4204801b06be0ef43e4879b02aa1cec3d481791b021a440fd401b856e044c2cc87390e4e1b3c0b78f27005a0d1431185ed0bc209fc13985ef057a0a3445e4013800a00242e68001014e00d40098017093a10740f58ec0802f0ffc4174013800a00042e680a7006a00446e08009000e0bbc72182ad001e067c36f8493093a1074278804707aa02340ab81f500c21f243cd801f02f60ecc3808f5b069e0adc39c81130d2231bc18940058012173400085670b42167c2d385a509d23a0c002806100b60594003801305de0ab400e8027033e361c15b8739022616643cd801f06260d3c13980bb1945004e2d0856709d2001402d85a7006a000474185cd002e002c6b88f311f2a043403840058002002400d8e1f196e008c2ab85a50b4e001412085a1006a10241f88e830ace13a42e68017000e0bbc0b882d50052004c3d588ad11f6150408f8b7e80531c7400987ab182a30d41a48d18804716842d380350ace173400b800b0dd2344c707401b8b4200242d3803500023a0c2b384e90b4a167c2ab85cd0552390c156800f05de13f4282850f033e124c00d80a5004e008c00f8285024e3bdc023805e804f0bf41af84cc8047150426984b10e02102412781f48037000400d808d1f5e1334269801f9146041c08288e48013000414182ed015500162e082a70d29000600f8001000a121c01487871c3a016c789868900fd0016014801f000a000c0058256800b007c002802f0042))) (q (ReplayFast.packedGroup 3 0x18a402182f5000a0ac40048053203e3bdc05a80b707460384134851d00de1274012859f08e2327402780f102e20ebc1da873b001609fc3118d1b0676023c2da8387009a18145c2400b82ce1d3a004c0050002001c17a8d590aa603f42398d590c52407c05a8018800b0004002829b000d0016001800104aa162400285a1088e03f2002c0011d060ba4810832500a5000600580011b82001400182830b12004400783fb0e12124c0048013077a0d7c1d981f50042121c0608409002a169472a8363003e061c2a08026802b002c00280030002004400784931b820fec235870900260d7c1d981f50042121c20483bd0182) (q (ReplayFast.packedGroup 1 0x4024800105d2001c0cb80fd00020bd4002800311861a2468690251a8a01841f38079089609c46a480f302b1000e000800700060a0c2c4824101fa) (ReplayFast.packedGroup 0 0x1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22037 : (runProg 6 (evenMask 217) (s22037,get4 s22037 0) p22037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h16 h46 h64 h78 h79 h91 h96 h103 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u12 := (R u16 (R u15 (R u14 Z759 14) 15) 16)
  have u8 := (R u16 (R u15 (R u14 Z760 14) 15) 16)
  have u32 := (R u16 (R u15 (R u14 Z761 14) 15) 16)
  have u48 := (R u16 (R u15 (R u14 Z762 14) 15) 16)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s22037 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5336 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1167,Z6755,Z1167,Z1167⟩,⟨Z2173,Z7634,Z2173,Z2173⟩,Z3456⟩,⟨⟨(R u14 Z248 14),(R (R Z5813 u120 120) u127 127),(R u14 Z248 14),(R u14 Z248 14)⟩,⟨(R u96 Z1431 96),Z6908,(R u96 Z1431 96),(R u96 Z1431 96)⟩,Z2379,Z3866⟩,⟨⟨(R Z651 u79 79),Z6158,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1692 65),Z7108,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2743 117),(R Z4306 u126 126)⟩,⟨⟨(R u68 Z1002 68),Z6486,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,(R Z7253 u46 46),Z1954,Z1954⟩,(R u57 Z2955 57),(R (R (R Z4671 u48 48) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5417 u126 126) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z1210 96),Z6798,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2207,Z7724,Z2207,Z2207⟩,Z3583⟩,⟨⟨(R u68 Z379 68),(R Z5856 u127 127),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1484,Z6926,Z1484,Z1484⟩,Z2560,(R Z3914 u91 91)⟩,⟨⟨(R u16 (R u15 Z713 15) 16),Z6224,(R u16 (R u15 Z713 15) 16),(R u16 (R u15 Z713 15) 16)⟩,⟨Z1755,Z7142,Z1755,Z1755⟩,(R u53 Z2761 53),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R u117 Z1059 117),Z6592,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1974,(R Z7288 u46 46),Z1974,Z1974⟩,(R u124 (R u121 Z3028 121) 124),(R Z5087 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5502 u91 91) u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1288,(R Z6844 u46 46),Z1288,Z1288⟩,⟨Z2238,(R Z7772 u46 46),Z2238,Z2238⟩,Z3675⟩,⟨⟨Z482,Z6006,Z482,Z482⟩,⟨(R u14 Z1519 14),(R Z7005 u46 46),(R u14 Z1519 14),(R u14 Z1519 14)⟩,Z2639,Z4167⟩,⟨⟨Z864,(R Z6278 u46 46),Z864,Z864⟩,⟨(R u4 Z1827 4),Z7180,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2878,Z4490⟩,⟨⟨Z1103,Z6666,Z1103,Z1103⟩,⟨(R u103 Z2023 103),Z7359,(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u124 Z3102 124),(R Z5182 u127 127)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z5692 u48 48) u112 112) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1331,(R Z6879 u46 46),Z1331,Z1331⟩,⟨(R Z2318 u46 46),(R Z7837 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3778⟩,⟨⟨(R u68 Z581 68),Z6094,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1572 15),Z7058,(R u15 Z1572 15),(R u15 Z1572 15)⟩,(R u124 Z2707 124),(R Z4249 u127 127)⟩,⟨⟨Z966,Z6410,Z966,Z966⟩,⟨(R u68 Z1863 68),Z7224,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2935 121),(R (R Z4622 u48 48) u112 112)⟩,⟨⟨Z1126,Z6736,Z1126,Z1126⟩,⟨(R u121 Z2115 121),Z7513,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3237,(R (R Z5292 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5375 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1177,Z6761,Z1177,Z1177⟩,⟨Z2180,Z7649,Z2180,Z2180⟩,Z3491⟩,⟨⟨(R Z275 u78 78),(R Z5831 u127 127),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z6912,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,Z2401,Z3875⟩,⟨⟨(R u16 (R u14 Z663 14) 16),Z6178,(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1712,Z7115,Z1712,Z1712⟩,(R u117 Z2748 117),(R Z4314 u91 91)⟩,⟨⟨(R u68 Z1010 68),Z6506,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1962,Z7260,Z1962,Z1962⟩,(R u124 (R u121 Z2976 121) 124),(R Z4685 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5466 u48 48) u91 91) u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 Z1222 96),Z6815,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2221,(R Z7744 u46 46),Z2221,Z2221⟩,Z3591⟩,⟨⟨(R u65 Z418 65),(R (R Z5868 u126 126) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1496,(R Z6967 u46 46),Z1496,Z1496⟩,Z2585,(R Z4129 u91 91)⟩,⟨⟨(R u15 Z717 15),Z6246,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1763,(R Z7159 u46 46),Z1763,Z1763⟩,(R u117 Z2789 117),Z4374⟩,⟨⟨(R u117 Z1067 117),Z6610,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2007 103),Z7321,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u128 (R u124 Z3085 124) 128),(R Z5113 u126 126)⟩⟩,⟨⟨⟨(R (R (R u4 Z158 4) u8 8) u12 12),(R (R Z5552 u48 48) u112 112),(R (R (R u4 Z158 4) u8 8) u12 12),(R (R (R u4 Z158 4) u8 8) u12 12)⟩,⟨Z1302,(R Z6852 u46 46),Z1302,Z1302⟩,⟨Z2242,(R Z7787 u46 46),Z2242,Z2242⟩,Z3710⟩,⟨⟨(R Z491 u78 78),Z6020,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1531,Z7028,Z1531,Z1531⟩,Z2660,(R Z4182 u126 126)⟩,⟨⟨Z899,Z6350,Z899,Z899⟩,⟨(R u4 Z1834 4),(R Z7184 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2914 57),(R Z4506 u126 126)⟩,⟨⟨Z1113,(R Z6690 u46 46),Z1113,Z1113⟩,⟨(R u103 Z2027 103),Z7364,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u57 (R u53 Z3123 53) 57),(R Z5193 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5768 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1338,Z6889,Z1338,Z1338⟩,Z2322,Z3789⟩,⟨⟨(R Z595 u80 80),Z6121,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u128 (R u96 Z1636 96) 128),Z7063,(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,(R u53 Z2724 53),(R Z4253 u91 91)⟩,⟨⟨Z970,(R Z6434 u46 46),Z970,Z970⟩,⟨(R u117 Z1903 117),Z7229,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u121 Z2939 121),(R (R Z4653 u48 48) u112 112)⟩,⟨⟨Z1134,Z6740,Z1134,Z1134⟩,⟨(R u121 Z2123 121),Z7528,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3352,(R (R (R Z5297 u48 48) u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5390 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1181,Z6770,Z1181,Z1181⟩,⟨Z2185,Z7688,Z2185,Z2185⟩,Z3546⟩,⟨⟨(R u103 Z317 103),(R (R (R Z5841 u48 48) u112 112) u126 126),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1469,Z6918,Z1469,Z1469⟩,(R u103 Z2438 103),Z3879⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z6198,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1736,Z7128,Z1736,Z1736⟩,(R u117 Z2752 117),(R (R (R Z4341 u48 48) u91 91) u112 112)⟩,⟨⟨(R u68 Z1016 68),Z6538,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1966,(R Z7274 u46 46),Z1966,Z1966⟩,Z2999,(R (R Z4714 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z5481 u48 48) u91 91) u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u57 Z1242 57),(R Z6825 u46 46),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,(R Z7759 u46 46),Z2226,Z2226⟩,Z3620⟩,⟨⟨(R u65 Z427 65),Z5962,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1500,Z6979,Z1500,Z1500⟩,Z2607,Z4141⟩,⟨⟨(R u15 Z731 15),Z6258,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u103 Z1802 103),(R Z7168 u46 46),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u53 Z2810 53),(R (R Z4395 u48 48) u112 112)⟩,⟨⟨Z1082,Z6630,Z1082,Z1082⟩,⟨(R u103 Z2011 103),Z7334,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u128 (R u124 Z3090 124) 128),(R Z5153 u120 120)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1316,(R Z6859 u46 46),Z1316,Z1316⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),Z7797,(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,Z3730⟩,⟨⟨(R Z517 u12 12),Z6040,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1564,Z7043,Z1564,Z1564⟩,Z2666,(R Z4194 u91 91)⟩,⟨⟨Z911,Z6366,Z911,Z911⟩,⟨(R u68 Z1848 68),Z7212,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2922 57),(R Z4574 u120 120)⟩,⟨⟨Z1117,Z6713,Z1117,Z1117⟩,⟨(R (R (R Z2052 u8 8) u39 39) u48 48),Z7368,(R (R (R Z2052 u8 8) u39 39) u48 48),(R (R (R Z2052 u8 8) u39 39) u48 48)⟩,(R Z3180 u64 64),(R Z5207 u127 127)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R Z5773 u48 48) u112 112) u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1347,(R Z6897 u46 46),Z1347,Z1347⟩,Z2330,Z3823⟩,⟨⟨(R u14 Z609 14),Z6130,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1643 96),Z7084,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u53 Z2735 53),Z4266⟩,⟨⟨(R u4 Z980 4),Z6456,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7239,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u121 Z2943 121),(R (R (R Z4658 u48 48) u112 112) u120 120)⟩,⟨⟨Z1151,Z6745,Z1151,Z1151⟩,⟨Z2136,(R Z7574 u46 46),Z2136,Z2136⟩,Z3359,(R Z5306 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5402 u48 48) u112 112) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1203 u8 8) u32 32),Z6776,(R (R Z1203 u8 8) u32 32),(R (R Z1203 u8 8) u32 32)⟩,⟨Z2189,(R Z7701 u46 46),Z2189,Z2189⟩,Z3570⟩,⟨⟨(R u68 Z366 68),(R (R (R Z5846 u48 48) u112 112) u127 127),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1475,Z6922,Z1475,Z1475⟩,(R u121 (R u117 Z2538 117) 121),Z3883⟩,⟨⟨(R u16 (R u15 Z709 15) 16),Z6214,(R u16 (R u15 Z709 15) 16),(R u16 (R u15 Z709 15) 16)⟩,⟨Z1743,Z7134,Z1743,Z1743⟩,(R u53 Z2757 53),(R Z4350 u91 91)⟩,⟨⟨(R u53 Z1038 53),Z6562,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1970,Z7281,Z1970,Z1970⟩,(R u57 Z3013 57),(R Z5072 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R (R Z5492 u48 48) u91 91) u112 112) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u121 Z1271 121),Z6836,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2234,(R Z7764 u46 46),Z2234,Z2234⟩,Z3641⟩,⟨⟨Z440,Z5986,Z440,Z440⟩,⟨Z1509,(R Z6997 u46 46),Z1509,Z1509⟩,Z2611,(R (R Z4161 u48 48) u112 112)⟩,⟨⟨(R u65 Z845 65),Z6270,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1815,Z7176,Z1815,Z1815⟩,(R u117 (R u103 Z2844 103) 117),(R Z4413 u126 126)⟩,⟨⟨Z1093,Z6646,Z1093,Z1093⟩,⟨(R u103 Z2018 103),Z7353,(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u128 (R u124 Z3095 124) 128),(R (R Z5173 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z5583 u120 120) u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1325,(R Z6870 u46 46),Z1325,Z1325⟩,⟨(R u124 Z2282 124),Z7818,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3741⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z6074,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1568,Z7050,Z1568,Z1568⟩,Z2678,(R (R Z4225 u48 48) u112 112)⟩,⟨⟨Z917,(R Z6386 u46 46),Z917,Z917⟩,⟨(R u68 Z1857 68),Z7220,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2931 121),(R (R Z4594 u48 48) u112 112)⟩,⟨⟨Z1122,Z6728,Z1122,Z1122⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7393 u46 46),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R Z3232 u64 64),(R (R Z5228 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1394,Z6904,Z1394,Z1394⟩,Z2344,Z3830⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z6146,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 (R Z1653 u80 80) 96),Z7096,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,(R u117 Z2739 117),(R (R Z4287 u48 48) u112 112)⟩,⟨⟨(R u4 Z987 4),Z6470,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z7245,Z1924,Z1924⟩,(R u57 Z2951 57),(R (R (R Z4666 u48 48) u112 112) u126 126)⟩,⟨⟨Z1161,Z6751,Z1161,Z1161⟩,⟨(R Z2161 u46 46),Z7588,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3422,(R (R (R Z5320 u48 48) u91 91) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5338 u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1169,Z6758,Z1169,Z1169⟩,⟨Z2175,Z7640,Z2175,Z2175⟩,Z3458⟩,⟨⟨(R Z251 u8 8),(R (R (R Z5819 u48 48) u112 112) u120 120),(R Z251 u8 8),(R Z251 u8 8)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z6909,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,(R (R (R Z2397 u78 78) u112 112) u126 126),Z3868⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z6162,(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u65 Z1694 65),Z7109,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2744 117),(R Z4309 u127 127)⟩,⟨⟨(R u68 Z1004 68),Z6494,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1955,Z7254,Z1955,Z1955⟩,(R u57 Z2956 57),(R (R (R Z4672 u48 48) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5423 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z1213 96),Z6803,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2216,Z7730,Z2216,Z2216⟩,Z3585⟩,⟨⟨(R Z384 u80 80),(R (R Z5859 u120 120) u127 127),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1485,Z6927,Z1485,Z1485⟩,Z2576,Z4122⟩,⟨⟨(R u16 (R u15 Z714 15) 16),Z6226,(R u16 (R u15 Z714 15) 16),(R u16 (R u15 Z714 15) 16)⟩,⟨Z1760,Z7143,Z1760,Z1760⟩,(R u53 Z2762 53),(R (R Z4363 u91 91) u126 126)⟩,⟨⟨(R u117 Z1062 117),Z6594,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1975,Z7290,Z1975,Z1975⟩,(R u121 Z3039 121),(R (R (R Z5095 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z5505 u91 91) u120 120) u127 127),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1296,Z6845,Z1296,Z1296⟩,⟨Z2239,Z7779,Z2239,Z2239⟩,Z3691⟩,⟨⟨(R Z487 u78 78),Z6010,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u14 Z1520 14),Z7006,(R u14 Z1520 14),(R u14 Z1520 14)⟩,Z2646,Z4171⟩,⟨⟨Z882,(R Z6280 u46 46),Z882,Z882⟩,⟨(R u4 Z1828 4),Z7181,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2880 u64 64),(R Z4498 u120 120)⟩,⟨⟨Z1105,(R Z6674 u46 46),Z1105,Z1105⟩,⟨(R u103 Z2024 103),Z7360,(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u57 (R u53 Z3110 53) 57),(R Z5186 u127 127)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5704 u120 120) u127 127),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1335,Z6884,Z1335,Z1335⟩,⟨(R Z2319 u46 46),(R Z7849 u46 46),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3780⟩,⟨⟨(R u68 Z586 68),Z6106,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u15 Z1573 15),Z7059,(R u15 Z1573 15),(R u15 Z1573 15)⟩,(R Z2715 u120 120),(R Z4250 u127 127)⟩,⟨⟨(R Z967 u91 91),Z6414,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1865,Z7225,Z1865,Z1865⟩,(R u121 Z2936 121),(R (R Z4624 u48 48) u112 112)⟩,⟨⟨Z1127,Z6737,Z1127,Z1127⟩,⟨(R u121 Z2117 121),(R Z7518 u46 46),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3331,(R (R Z5293 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5378 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1178,Z6767,Z1178,Z1178⟩,⟨Z2181,(R Z7656 u46 46),Z2181,Z2181⟩,Z3531⟩,⟨⟨(R Z276 u78 78),(R (R Z5834 u120 120) u127 127),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1447,(R Z6913 u46 46),Z1447,Z1447⟩,(R u15 Z2414 15),Z3876⟩,⟨⟨(R u16 (R u14 Z664 14) 16),Z6182,(R u16 (R u14 Z664 14) 16),(R u16 (R u14 Z664 14) 16)⟩,⟨Z1729,Z7118,Z1729,Z1729⟩,(R u117 Z2749 117),(R Z4322 u91 91)⟩,⟨⟨(R u68 Z1012 68),(R Z6518 u46 46),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1963,(R Z7261 u46 46),Z1963,Z1963⟩,(R u121 Z2980 121),(R Z4686 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5469 u91 91) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1231 u120 120),Z6819,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2222,(R Z7750 u46 46),Z2222,Z2222⟩,Z3595⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5871 u120 120) u126 126) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1497,Z6972,Z1497,Z1497⟩,Z2598,(R Z4130 u91 91)⟩,⟨⟨(R u15 Z723 15),Z6250,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1765,Z7160,Z1765,Z1765⟩,(R (R Z2805 u120 120) u126 126),Z4382⟩,⟨⟨(R u117 Z1069 117),(R Z6614 u46 46),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2008 103),Z7323,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u124 Z3086 124),(R Z5114 u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5559 u48 48) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1305,Z6853,Z1305,Z1305⟩,⟨(R (R Z2264 u12 12) u48 48),Z7788,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3713⟩,⟨⟨(R Z492 u78 78),Z6022,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u96 Z1537 96),(R Z7031 u46 46),(R u96 Z1537 96),(R u96 Z1537 96)⟩,Z2661,(R Z4185 u127 127)⟩,⟨⟨Z901,Z6354,Z901,Z901⟩,⟨(R u4 Z1836 4),Z7185,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2917 57),(R (R Z4562 u48 48) u112 112)⟩,⟨⟨Z1114,(R Z6692 u46 46),Z1114,Z1114⟩,⟨(R u103 Z2028 103),Z7365,(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u121 (R u117 Z3148 117) 121),(R (R Z5201 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5769 u48 48) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1339,Z6891,Z1339,Z1339⟩,Z2323,Z3792⟩,⟨⟨Z599,Z6122,Z599,Z599⟩,⟨(R u96 Z1637 96),(R Z7064 u46 46),(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u53 Z2725 53),(R Z4254 u91 91)⟩,⟨⟨(R u4 Z973 4),Z6442,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),(R Z7234 u46 46),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u121 Z2940 121),(R (R Z4655 u48 48) u112 112)⟩,⟨⟨Z1135,Z6742,Z1135,Z1135⟩,⟨(R u121 Z2125 121),(R Z7535 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3353,(R Z5299 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5398 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1182,Z6773,Z1182,Z1182⟩,⟨Z2186,(R Z7693 u46 46),Z2186,Z2186⟩,Z3547⟩,⟨⟨(R u103 Z323 103),(R (R (R Z5842 u48 48) u112 112) u127 127),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1470,Z6919,Z1470,Z1470⟩,(R (R (R Z2450 u79 79) u112 112) u127 127),Z3880⟩,⟨⟨(R u16 (R u15 Z706 15) 16),Z6202,(R u16 (R u15 Z706 15) 16),(R u16 (R u15 Z706 15) 16)⟩,⟨Z1738,Z7129,Z1738,Z1738⟩,Z2753,(R (R (R Z4342 u48 48) u91 91) u112 112)⟩,⟨⟨Z1023,Z6542,Z1023,Z1023⟩,⟨Z1967,Z7275,Z1967,Z1967⟩,(R u57 Z3010 57),(R (R Z4719 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5488 u48 48) u91 91) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u57 Z1248 57),Z6826,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,Z7760,Z2230,Z2230⟩,Z3633⟩,⟨⟨(R u65 Z428 65),Z5966,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u14 Z1506 14),Z6989,(R u14 Z1506 14),(R u14 Z1506 14)⟩,Z2608,Z4142⟩,⟨⟨(R u1 Z814 1),Z6260,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 Z1803 103),Z7170,(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u53 Z2817 53),Z4398⟩,⟨⟨Z1087,Z6634,Z1087,Z1087⟩,⟨(R u103 Z2012 103),(R Z7339 u46 46),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u128 (R u124 Z3091 124) 128),(R (R Z5158 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z5570 u48 48) u112 112) u126 126),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1319,Z6861,Z1319,Z1319⟩,⟨(R u124 Z2271 124),Z7803,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3733⟩,⟨⟨Z523,Z6050,Z523,Z523⟩,⟨(R u15 Z1565 15),Z7044,(R u15 Z1565 15),(R u15 Z1565 15)⟩,Z2667,Z4198⟩,⟨⟨Z913,Z6370,Z913,Z913⟩,⟨(R u68 Z1851 68),Z7215,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2928 57),(R Z4581 u126 126)⟩,⟨⟨Z1118,Z6714,Z1118,Z1118⟩,⟨(R (R (R Z2055 u8 8) u39 39) u48 48),Z7380,(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R (R Z2055 u8 8) u39 39) u48 48)⟩,(R (R Z3181 u46 46) u64 64),(R Z5208 u91 91)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5785 u120 120) u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1349,Z6898,Z1349,Z1349⟩,Z2334,Z3826⟩,⟨⟨(R u15 Z615 15),Z6134,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z7086,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,(R u53 Z2736 53),Z4274⟩,⟨⟨(R u4 Z982 4),Z6458,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7242,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u121 Z2944 121),(R (R (R Z4659 u48 48) u112 112) u120 120)⟩,⟨⟨Z1156,Z6746,Z1156,Z1156⟩,⟨Z2151,Z7576,Z2151,Z2151⟩,Z3373,(R (R Z5309 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5407 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1207 u8 8) u32 32),Z6777,(R (R Z1207 u8 8) u32 32),(R (R Z1207 u8 8) u32 32)⟩,⟨Z2194,Z7702,Z2194,Z2194⟩,Z3575⟩,⟨⟨(R u68 Z367 68),(R (R (R (R Z5848 u48 48) u112 112) u120 120) u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1476,Z6923,Z1476,Z1476⟩,(R u121 (R u117 Z2544 117) 121),Z3884⟩,⟨⟨(R u16 (R u15 Z710 15) 16),(R Z6218 u46 46),(R u16 (R u15 Z710 15) 16),(R u16 (R u15 Z710 15) 16)⟩,⟨Z1744,Z7135,Z1744,Z1744⟩,(R u53 Z2758 53),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u117 Z1053 117),Z6570,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1971,(R Z7283 u46 46),Z1971,Z1971⟩,(R u57 Z3014 57),Z5074⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R (R Z5493 u48 48) u91 91) u112 112) u127 127),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u121 Z1279 121),Z6839,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z7766,Z2235,Z2235⟩,Z3644⟩,⟨⟨(R u14 Z459 14),Z5990,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u14 Z1510 14),Z6998,(R u14 Z1510 14),(R u14 Z1510 14)⟩,Z2623,(R (R Z4162 u48 48) u112 112)⟩,⟨⟨(R u65 Z849 65),Z6272,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z7177,Z1818,Z1818⟩,(R u117 Z2845 117),(R Z4414 u126 126)⟩,⟨⟨Z1098,Z6654,Z1098,Z1098⟩,⟨(R u103 Z2020 103),Z7356,(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u128 (R u124 Z3096 124) 128),(R (R (R Z5174 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5586 u126 126) u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1326,Z6871,Z1326,Z1326⟩,⟨(R u124 Z2284 124),Z7821,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3756⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z6086 u46 46),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u15 Z1569 15),Z7054,(R u15 Z1569 15),(R u15 Z1569 15)⟩,(R Z2690 u60 60),(R (R Z4226 u48 48) u112 112)⟩,⟨⟨Z935,Z6394,Z935,Z935⟩,⟨(R u68 Z1859 68),Z7221,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2932 121),(R (R Z4596 u48 48) u112 112)⟩,⟨⟨Z1123,Z6731,Z1123,Z1123⟩,⟨(R u57 Z2086 57),Z7501,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3233 u64 64),(R Z5231 u120 120)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R (R Z5800 u48 48) u112 112) u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1415 u12 12) u32 32),Z6905,(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,Z2345,Z3837⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z6150,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u1 Z1663 1),Z7098,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2740 117),Z4290⟩,⟨⟨(R u4 Z989 4),Z6474,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1937,Z7246,Z1937,Z1937⟩,(R u57 Z2952 57),(R (R (R Z4667 u48 48) u112 112) u126 126)⟩,⟨⟨Z1162,Z6752,Z1162,Z1162⟩,⟨(R Z2162 u46 46),(R Z7601 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3451,(R (R Z5325 u91 91) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5339 u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1172,Z6759,Z1172,Z1172⟩,⟨Z2177,Z7641,Z2177,Z2177⟩,Z3465⟩,⟨⟨Z264,(R (R (R Z5821 u48 48) u112 112) u126 126),Z264,Z264⟩,⟨(R u124 Z1435 124),Z6910,(R u124 Z1435 124),(R u124 Z1435 124)⟩,(R (R (R Z2398 u78 78) u112 112) u126 126),Z3873⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z6170,(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u65 Z1700 65),Z7110,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2745 117),(R Z4311 u127 127)⟩,⟨⟨(R u68 Z1006 68),Z6498,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1957,Z7257,Z1957,Z1957⟩,(R u124 (R u121 Z2974 121) 124),(R Z4678 u120 120)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5424 u48 48) u91 91) u112 112),Z35,Z35⟩,⟨(R u96 Z1216 96),Z6809,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2219,(R Z7737 u46 46),Z2219,Z2219⟩,Z3586⟩,⟨⟨(R u1 Z389 1),(R (R Z5862 u126 126) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R Z6928 u46 46),Z1487,Z1487⟩,Z2581,Z4125⟩,⟨⟨(R u16 (R u15 Z715 15) 16),Z6238,(R u16 (R u15 Z715 15) 16),(R u16 (R u15 Z715 15) 16)⟩,⟨Z1761,(R Z7148 u46 46),Z1761,Z1761⟩,(R u117 Z2785 117),(R (R Z4368 u91 91) u127 127)⟩,⟨⟨(R u117 Z1064 117),Z6602,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1976,Z7309,Z1976,Z1976⟩,(R u128 (R u124 Z3083 124) 128),(R (R Z5108 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5544 u48 48) u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1299,Z6846,Z1299,Z1299⟩,⟨Z2240,(R Z7783 u46 46),Z2240,Z2240⟩,Z3692⟩,⟨⟨(R Z488 u78 78),(R Z6014 u46 46),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 Z1527 96),Z7013,(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2649,(R Z4174 u120 120)⟩,⟨⟨Z885,Z6284,Z885,Z885⟩,⟨(R u4 Z1831 4),Z7182,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2881 u64 64),(R Z4499 u120 120)⟩,⟨⟨Z1108,Z6678,Z1108,Z1108⟩,⟨(R u103 Z2025 103),Z7362,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z5189 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5754 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1336,Z6885,Z1336,Z1336⟩,(R Z2320 u46 46),Z3786⟩,⟨⟨(R u68 Z587 68),Z6114,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1581 96),Z7060,(R u96 Z1581 96),(R u96 Z1581 96)⟩,(R u53 Z2721 53),(R Z4251 u127 127)⟩,⟨⟨(R Z968 u91 91),Z6418,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u53 Z1879 53),Z7227,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u121 Z2937 121),(R Z4641 u126 126)⟩,⟨⟨Z1128,Z6738,Z1128,Z1128⟩,⟨(R u121 Z2119 121),Z7520,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3337,(R (R (R Z5294 u48 48) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5383 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1179,Z6768,Z1179,Z1179⟩,⟨Z2183,Z7657,Z2183,Z2183⟩,Z3534⟩,⟨⟨(R Z279 u78 78),(R (R Z5838 u48 48) u112 112),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1450,Z6914,Z1450,Z1450⟩,(R u15 Z2417 15),Z3877⟩,⟨⟨(R u16 (R u14 Z666 14) 16),Z6186,(R u16 (R u14 Z666 14) 16),(R u16 (R u14 Z666 14) 16)⟩,⟨Z1734,(R Z7124 u46 46),Z1734,Z1734⟩,(R u117 Z2750 117),(R Z4330 u91 91)⟩,⟨⟨(R u68 Z1013 68),Z6526,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1964,Z7262,Z1964,Z1964⟩,(R u121 Z2981 121),(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z5474 u48 48) u91 91) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1235,Z6820,Z1235,Z1235⟩,⟨Z2224,(R Z7755 u46 46),Z2224,Z2224⟩,Z3596⟩,⟨⟨(R u65 Z422 65),Z5957,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1498,Z6973,Z1498,Z1498⟩,Z2599,Z4133⟩,⟨⟨(R u15 Z724 15),Z6254,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R Z1787 u39 39),Z7164,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u53 Z2807 53),(R (R Z4393 u48 48) u112 112)⟩,⟨⟨Z1076,Z6618,Z1076,Z1076⟩,⟨(R u103 Z2009 103),Z7329,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u124 Z3087 124),(R Z5134 u120 120)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5565 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1310,Z6854,Z1310,Z1310⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z7791 u46 46),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3727⟩,⟨⟨Z493,Z6034,Z493,Z493⟩,⟨(R (R Z1551 u78 78) u126 126),Z7034,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,Z2663,(R Z4187 u127 127)⟩,⟨⟨Z903,Z6358,Z903,Z903⟩,⟨(R u4 Z1837 4),Z7186,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2918 57),(R (R Z4564 u48 48) u112 112)⟩,⟨⟨Z1115,(R Z6694 u46 46),Z1115,Z1115⟩,⟨(R u103 Z2029 103),(R Z7366 u46 46),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u121 (R u117 Z3149 117) 121),Z5202⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z5770 u48 48) u112 112) u120 120),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1340,Z6892,Z1340,Z1340⟩,Z2325,Z3799⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z6126,(R u15 (R u14 Z602 14) 15),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u128 (R u96 Z1639 96) 128),Z7065,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,(R u53 Z2728 53),Z4257⟩,⟨⟨(R u4 Z976 4),Z6450,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z7235,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u121 Z2941 121),(R (R Z4656 u48 48) u112 112)⟩,⟨⟨Z1137,Z6743,Z1137,Z1137⟩,⟨(R u121 Z2126 121),Z7536,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3355,(R Z5302 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5399 u48 48) u112 112) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1186,Z6774,Z1186,Z1186⟩,⟨Z2187,Z7695,Z2187,Z2187⟩,Z3550⟩,⟨⟨(R Z328 u79 79),(R (R (R Z5843 u48 48) u112 112) u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1471,Z6920,Z1471,Z1471⟩,(R u57 (R u53 Z2512 53) 57),Z3881⟩,⟨⟨(R u16 (R u15 Z707 15) 16),Z6206,(R u16 (R u15 Z707 15) 16),(R u16 (R u15 Z707 15) 16)⟩,⟨Z1739,Z7131,Z1739,Z1739⟩,(R u53 Z2754 53),(R (R (R Z4344 u48 48) u91 91) u112 112)⟩,⟨⟨(R u53 Z1027 53),(R Z6554 u46 46),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1968,(R Z7279 u46 46),Z1968,Z1968⟩,(R u57 Z3011 57),(R (R Z5066 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1268 121),Z6829,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2232,Z7761,Z2232,Z2232⟩,Z3635⟩,⟨⟨(R u65 Z430 65),Z5974,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1507,Z6992,Z1507,Z1507⟩,Z2609,Z4143⟩,⟨⟨(R u65 Z840 65),Z6262,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z7174,Z1805,Z1805⟩,(R u53 Z2819 53),(R Z4405 u120 120)⟩,⟨⟨Z1088,(R Z6638 u46 46),Z1088,Z1088⟩,⟨(R u103 Z2013 103),Z7343,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u124 Z3092 124),(R Z5161 u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z5571 u48 48) u112 112) u127 127),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1320,(R Z6865 u46 46),Z1320,Z1320⟩,⟨(R u124 Z2276 124),Z7806,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3735⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z6062,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1566,Z7047,Z1566,Z1566⟩,Z2669,Z4206⟩,⟨⟨Z914,Z6374,Z914,Z914⟩,⟨(R u68 Z1853 68),Z7216,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2929 57),(R Z4582 u126 126)⟩,⟨⟨Z1119,Z6722,Z1119,Z1119⟩,⟨(R (R Z2056 u8 8) u48 48),(R Z7384 u46 46),(R (R Z2056 u8 8) u48 48),(R (R Z2056 u8 8) u48 48)⟩,(R (R Z3182 u46 46) u64 64),(R (R (R Z5215 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5789 u48 48) u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1358,Z6899,Z1358,Z1358⟩,Z2336,Z3827⟩,⟨⟨Z644,Z6138,Z644,Z644⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z7091 u46 46),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,(R u117 Z2737 117),(R (R Z4285 u48 48) u112 112)⟩,⟨⟨(R u4 Z984 4),Z6462,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1914 117),Z7243,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u121 Z2945 121),(R (R (R Z4660 u48 48) u112 112) u120 120)⟩,⟨⟨Z1158,Z6748,Z1158,Z1158⟩,⟨(R Z2158 u46 46),Z7578,(R Z2158 u46 46),(R Z2158 u46 46)⟩,Z3412,(R (R Z5312 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5411 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1208 u8 8) u32 32),Z6795,(R (R Z1208 u8 8) u32 32),(R (R Z1208 u8 8) u32 32)⟩,⟨Z2196,Z7703,Z2196,Z2196⟩,Z3579⟩,⟨⟨(R u68 Z372 68),(R (R (R (R Z5849 u48 48) u112 112) u120 120) u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1479,Z6924,Z1479,Z1479⟩,(R u121 (R u117 Z2550 117) 121),Z3885⟩,⟨⟨(R u16 (R u15 Z711 15) 16),(R Z6220 u46 46),(R u16 (R u15 Z711 15) 16),(R u16 (R u15 Z711 15) 16)⟩,⟨Z1746,Z7139,Z1746,Z1746⟩,(R u53 Z2759 53),(R (R Z4355 u91 91) u120 120)⟩,⟨⟨(R u117 Z1056 117),(R Z6586 u46 46),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1972,Z7284,Z1972,Z1972⟩,(R u57 Z3015 57),(R (R Z5081 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5494 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u121 Z1280 121),Z6842,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2236,Z7769,Z2236,Z2236⟩,Z3647⟩,⟨⟨(R Z464 u12 12),Z5994,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u14 Z1517 14),Z7003,(R u14 Z1517 14),(R u14 Z1517 14)⟩,Z2634,(R (R Z4163 u48 48) u112 112)⟩,⟨⟨(R u65 Z851 65),Z6274,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1822 4),Z7178,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 (R u103 Z2848 103) 117),Z4474⟩,⟨⟨Z1100,(R Z6658 u46 46),Z1100,Z1100⟩,⟨(R u103 Z2021 103),Z7357,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u128 (R u124 Z3097 124) 128),(R (R (R Z5176 u48 48) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5673 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1328,Z6875,Z1328,Z1328⟩,⟨(R Z2290 u112 112),Z7825,(R Z2290 u112 112),(R Z2290 u112 112)⟩,Z3763⟩,⟨⟨(R u68 Z574 68),(R Z6088 u46 46),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u15 Z1570 15),Z7056,(R u15 Z1570 15),(R u15 Z1570 15)⟩,(R u124 Z2694 124),(R (R Z4228 u48 48) u112 112)⟩,⟨⟨Z956,Z6402,Z956,Z956⟩,⟨(R u68 Z1860 68),Z7222,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2933 121),(R Z4605 u120 120)⟩,⟨⟨Z1124,Z6732,Z1124,Z1124⟩,⟨(R u57 Z2089 57),Z7509,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3234 u64 64),(R Z5234 u127 127)⟩⟩,⟨⟨⟨Z225,(R (R (R Z5801 u48 48) u112 112) u127 127),Z225,Z225⟩,⟨(R (R (R Z1419 u12 12) u32 32) u60 60),Z6906,(R (R (R Z1419 u12 12) u32 32) u60 60),(R (R (R Z1419 u12 12) u32 32) u60 60)⟩,Z2346,Z3854⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z6154 u46 46),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u1 Z1666 1),Z7104,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u117 Z2741 117),(R Z4298 u120 120)⟩,⟨⟨(R u4 Z990 4),(R Z6478 u46 46),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1949 u46 46),Z7248,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2953 57),(R (R (R Z4668 u48 48) u112 112) u126 126)⟩,⟨⟨Z1163,Z6753,Z1163,Z1163⟩,⟨Z2166,Z7602,Z2166,Z2166⟩,Z3454,(R (R Z5326 u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5359 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1176,(R Z6760 u46 46),Z1176,Z1176⟩,⟨Z2178,(R Z7648 u46 46),Z2178,Z2178⟩,Z3489⟩,⟨⟨Z270,(R (R (R Z5822 u48 48) u112 112) u127 127),Z270,Z270⟩,⟨(R u124 (R u96 Z1438 96) 124),Z6911,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,(R (R (R Z2400 u78 78) u112 112) u126 126),Z3874⟩,⟨⟨(R u16 (R u14 Z655 14) 16),Z6172,(R u16 (R u14 Z655 14) 16),(R u16 (R u14 Z655 14) 16)⟩,⟨Z1706,(R Z7114 u46 46),Z1706,Z1706⟩,(R u117 Z2747 117),(R Z4313 u91 91)⟩,⟨⟨(R u68 Z1008 68),Z6502,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1961,Z7259,Z1961,Z1961⟩,(R u124 (R u121 Z2975 121) 124),(R Z4679 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5430 u91 91) u127 127),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u96 Z1219 96),(R Z6814 u46 46),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2220,Z7738,Z2220,Z2220⟩,Z3589⟩,⟨⟨(R u65 Z415 65),(R (R Z5865 u120 120) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1495,Z6929,Z1495,Z1495⟩,Z2582,Z4126⟩,⟨⟨(R u15 Z716 15),Z6242,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1762,Z7155,Z1762,Z1762⟩,(R u117 Z2786 117),Z4373⟩,⟨⟨(R u117 Z1065 117),Z6606,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2005 103),Z7311,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u128 (R u124 Z3084 124) 128),(R Z5111 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5547 u120 120),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1300,Z6850,Z1300,Z1300⟩,⟨Z2241,Z7784,Z2241,Z2241⟩,Z3696⟩,⟨⟨Z490,Z6018,Z490,Z490⟩,⟨(R u96 Z1528 96),Z7025,(R u96 Z1528 96),(R u96 Z1528 96)⟩,Z2659,(R Z4175 u120 120)⟩,⟨⟨Z895,Z6286,Z895,Z895⟩,⟨(R u4 Z1833 4),Z7183,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2883 u64 64),(R Z4505 u126 126)⟩,⟨⟨Z1110,Z6682,Z1110,Z1110⟩,⟨(R u103 Z2026 103),Z7363,(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 (R u53 Z3122 53) 57),(R (R Z5192 u126 126) u127 127)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z5761 u48 48) u112 112),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1337,Z6888,Z1337,Z1337⟩,Z2321,Z3787⟩,⟨⟨(R u68 Z592 68),Z6118,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),Z7062,(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,(R u53 Z2722 53),(R Z4252 u127 127)⟩,⟨⟨(R Z969 u91 91),Z6422,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7228,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u121 Z2938 121),(R (R Z4650 u48 48) u112 112)⟩,⟨⟨Z1129,Z6739,Z1129,Z1129⟩,⟨(R u121 Z2121 121),(R Z7527 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3341,(R (R (R Z5296 u48 48) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5386 u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1180,Z6769,Z1180,Z1180⟩,⟨Z2184,(R Z7682 u46 46),Z2184,Z2184⟩,Z3540⟩,⟨⟨(R Z280 u78 78),(R (R (R Z5839 u48 48) u112 112) u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1461,Z6915,Z1461,Z1461⟩,(R u15 Z2420 15),Z3878⟩,⟨⟨(R u14 Z669 14),Z6194,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1735,Z7125,Z1735,Z1735⟩,(R u117 Z2751 117),(R Z4334 u91 91)⟩,⟨⟨(R u68 Z1015 68),Z6534,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1965,Z7269,Z1965,Z1965⟩,(R u121 Z2982 121),(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5476 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1239 57),Z6821,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,Z7756,Z2225,Z2225⟩,Z3613⟩,⟨⟨(R u65 Z424 65),Z5958,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1499,(R Z6978 u46 46),Z1499,Z1499⟩,Z2602,Z4134⟩,⟨⟨(R u15 Z725 15),Z6256,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u103 Z1792 103),(R Z7167 u46 46),(R u103 Z1792 103),(R u103 Z1792 103)⟩,(R u53 Z2808 53),(R (R Z4394 u48 48) u112 112)⟩,⟨⟨Z1077,Z6622,Z1077,Z1077⟩,⟨(R u103 Z2010 103),Z7333,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u128 (R u124 Z3089 124) 128),(R (R Z5150 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5567 u48 48) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1313,Z6857,Z1313,Z1313⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),(R Z7792 u46 46),(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,Z3729⟩,⟨⟨(R u15 Z512 15),Z6038,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1553,Z7039,Z1553,Z1553⟩,Z2665,Z4190⟩,⟨⟨Z908,Z6362,Z908,Z908⟩,⟨(R u4 Z1838 4),(R Z7211 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2921 57),Z4566⟩,⟨⟨Z1116,Z6702,Z1116,Z1116⟩,⟨Z2030,Z7367,Z2030,Z2030⟩,(R (R Z3179 u46 46) u64 64),(R Z5204 u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z5772 u48 48) u112 112) u126 126),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1346,Z6895,Z1346,Z1346⟩,Z2328,Z3806⟩,⟨⟨(R u15 (R u14 Z603 14) 15),Z6129,(R u15 (R u14 Z603 14) 15),(R u15 (R u14 Z603 14) 15)⟩,⟨(R u128 (R u96 Z1641 96) 128),Z7066,(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,(R u53 Z2729 53),Z4265⟩,⟨⟨(R u4 Z978 4),Z6454,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7238,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u121 Z2942 121),(R (R (R Z4657 u48 48) u112 112) u120 120)⟩,⟨⟨Z1146,(R Z6744 u46 46),Z1146,Z1146⟩,⟨(R u121 Z2128 121),Z7567,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3357,(R Z5303 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5401 u48 48) u112 112) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1189,(R Z6775 u46 46),Z1189,Z1189⟩,⟨Z2188,Z7699,Z2188,Z2188⟩,Z3566⟩,⟨⟨(R u68 Z361 68),(R (R (R Z5845 u48 48) u112 112) u126 126),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1472,Z6921,Z1472,Z1472⟩,(R u57 (R u53 Z2518 53) 57),Z3882⟩,⟨⟨(R u16 (R u15 Z708 15) 16),Z6210,(R u16 (R u15 Z708 15) 16),(R u16 (R u15 Z708 15) 16)⟩,⟨Z1740,(R Z7133 u46 46),Z1740,Z1740⟩,(R u53 Z2755 53),(R Z4346 u91 91)⟩,⟨⟨(R u53 Z1032 53),(R Z6556 u46 46),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1969,Z7280,Z1969,Z1969⟩,(R u57 Z3012 57),(R Z5069 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120),Z88,Z88⟩,⟨(R u121 Z1270 121),Z6830,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,(R Z7763 u46 46),Z2233,Z2233⟩,Z3639⟩,⟨⟨(R u65 Z431 65),Z5978,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u14 Z1508 14),Z6995,(R u14 Z1508 14),(R u14 Z1508 14)⟩,Z2610,Z4150⟩,⟨⟨(R u65 Z843 65),Z6266,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u103 Z1808 103),Z7175,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u53 Z2821 53),(R Z4406 u120 120)⟩,⟨⟨Z1090,Z6642,Z1090,Z1090⟩,⟨(R u103 Z2016 103),Z7344,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 Z3093 124),(R (R Z5172 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5576 u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1322,Z6866,Z1322,Z1322⟩,⟨(R u124 Z2278 124),Z7810,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3739⟩,⟨⟨(R Z543 u91 91),Z6070,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u15 Z1567 15),(R Z7049 u46 46),(R u15 Z1567 15),(R u15 Z1567 15)⟩,Z2672,Z4214⟩,⟨⟨Z915,Z6382,Z915,Z915⟩,⟨(R u68 Z1854 68),Z7217,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2930 121),(R (R Z4593 u48 48) u112 112)⟩,⟨⟨Z1121,(R Z6727 u46 46),Z1121,Z1121⟩,⟨(R u103 Z2060 103),(R Z7392 u46 46),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R Z3183 u46 46),(R (R Z5221 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5796 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1367,Z6901,Z1367,Z1367⟩,Z2342,Z3829⟩,⟨⟨Z645,Z6142,Z645,Z645⟩,⟨(R u128 (R u96 Z1650 96) 128),Z7092,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,(R u117 Z2738 117),(R (R Z4286 u48 48) u112 112)⟩,⟨⟨(R u4 Z986 4),Z6466,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1917 117),(R Z7244 u46 46),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2946,(R (R (R Z4665 u48 48) u112 112) u126 126)⟩,⟨⟨Z1160,Z6750,Z1160,Z1160⟩,⟨(R Z2159 u46 46),Z7586,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3417,(R Z5313 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5414 u120 120) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1209,Z6796,Z1209,Z1209⟩,⟨Z2198,Z7720,Z2198,Z2198⟩,Z3582⟩,⟨⟨(R u68 Z373 68),(R (R (R (R Z5852 u48 48) u112 112) u126 126) u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1481,Z6925,Z1481,Z1481⟩,(R u121 (R u117 Z2551 117) 121),Z3886⟩,⟨⟨(R u16 (R u15 Z712 15) 16),Z6222,(R u16 (R u15 Z712 15) 16),(R u16 (R u15 Z712 15) 16)⟩,⟨Z1749,(R Z7141 u46 46),Z1749,Z1749⟩,(R u53 Z2760 53),(R (R Z4361 u91 91) u126 126)⟩,⟨⟨(R u117 Z1058 117),(R Z6588 u46 46),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1973,(R Z7287 u46 46),Z1973,Z1973⟩,(R u124 (R u121 Z3027 121) 124),(R Z5086 u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5498 u91 91) u127 127),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1282 u91 91),Z6843,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2237,Z7771,Z2237,Z2237⟩,Z3651⟩,⟨⟨Z476,Z5998,Z476,Z476⟩,⟨Z1518,Z7004,Z1518,Z1518⟩,Z2635,Z4166⟩,⟨⟨Z859,Z6276,Z859,Z859⟩,⟨(R u4 Z1825 4),Z7179,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2869,(R (R Z4488 u48 48) u112 112)⟩,⟨⟨Z1101,Z6662,Z1101,Z1101⟩,⟨(R u103 Z2022 103),(R Z7358 u46 46),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 Z3098 124),(R (R (R Z5177 u48 48) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z5689 u48 48) u112 112) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1330,(R Z6878 u46 46),Z1330,Z1330⟩,⟨(R Z2316 u46 46),Z7835,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3776⟩,⟨⟨(R u68 Z580 68),Z6092,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1571,Z7057,Z1571,Z1571⟩,(R u124 Z2706 124),Z4230⟩,⟨⟨(R Z964 u91 91),Z6406,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1862 68),(R Z7223 u46 46),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2934 121),(R Z4606 u120 120)⟩,⟨⟨Z1125,Z6734,Z1125,Z1125⟩,⟨(R u121 Z2112 121),Z7510,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z3235 u64 64),(R (R Z5270 u48 48) u112 112)⟩⟩,⟨⟨⟨Z228,(R Z5803 u120 120),Z228,Z228⟩,⟨(R (R (R Z1420 u12 12) u32 32) u60 60),Z6907,(R (R (R Z1420 u12 12) u32 32) u60 60),(R (R (R Z1420 u12 12) u32 32) u60 60)⟩,Z2347,Z3861⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z6156 u46 46),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),Z7107,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2742 117),(R Z4305 u126 126)⟩,⟨⟨(R u68 Z999 68),Z6482,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1952,Z7251,Z1952,Z1952⟩,(R u57 Z2954 57),(R (R (R Z4670 u48 48) u112 112) u127 127)⟩,⟨⟨Z1165,Z6754,Z1165,Z1165⟩,⟨Z2169,Z7615,Z2169,Z2169⟩,Z3455,(R (R Z5333 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22037 ok22037)
