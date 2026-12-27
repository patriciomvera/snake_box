import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s32831 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 999890386807996438) (lf 90117)) (node (lf 15503532199) (lf 1117018060839911524) (lf 15503532199) (lf 15503532199)) (node (lf 53331750412305) (lf 1080987063388209230) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958091) (lf 1022418282294476848) (lf 1958091) (lf 1958091))) (node (node (lf 1384581) (lf 3506559) (lf 118757591285786) (lf 1384581)) (node (lf 16174686353) (lf 139646433132588) (lf 16174686353) (lf 16174686353)) (node (lf 118211661586583) (lf 8855473108646722584676) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023669) (lf 14496325720) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 100064618512438) (lf 8560172045895129923620) (lf 12013707411)) (node (lf 1564735) (lf 1144031961552699444) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 124809469083662) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933528) (lf 999917873928011788) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1319053) (lf 139646433083399) (lf 7969930293024530235454) (lf 1319053)) (node (lf 13490512069) (lf 9150611981338590085174) (lf 13490512069) (lf 13490512069)) (node (lf 9003074085041039229092) (lf 1044959918455324698) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3162407) (lf 5682272796012252938260) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597573) (lf 3506533) (lf 104463671476246) (lf 1597573)) (node (lf 7046832169) (lf 1144050653250650117) (lf 7046832169) (lf 7046832169)) (node (lf 1080978823225868432) (lf 1080983764853276756) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 893005) (lf 891813887933464632) (lf 893005) (lf 893005))) (node (node (lf 11476770955) (lf 123154362794028) (lf 91270202834976) (lf 11476770955)) (node (lf 1499191) (lf 1144037459110920236) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 1022399588180606988) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 5682236762817187397644) (lf 2007157) (lf 2007157))) (node (node (lf 5838659603) (lf 1080963973643681799) (lf 104464745218086) (lf 5838659603)) (node (lf 1450145) (lf 1117024657037197364) (lf 1450145) (lf 1450145)) (node (lf 139653010940118) (lf 15234924564) (lf 139653010940118) (lf 139653010940118)) (node (lf 1720444884563640382) (lf 7305586271203111387150) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228046863) (lf 126450682986503) (lf 118760409858116) (lf 4228046863)) (node (lf 14698504387) (lf 1008918473160163404) (lf 14698504387) (lf 14698504387)) (node (lf 9076843046387410583718) (lf 1022431475360464928) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3424567) (lf 8117306064141126238228) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1155205) (lf 3539307) (lf 999920073622388758) (lf 1155205)) (node (lf 1400995) (lf 100060793061420) (lf 1400995) (lf 1400995)) (node (lf 48933972369429) (lf 1144046255204073556) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974511) (lf 12751495230) (lf 1974511) (lf 1974511))) (node (node (lf 1171471) (lf 5234917381) (lf 999903581618815008) (lf 1171471)) (node (lf 105015642841239) (lf 1026920777309929524) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454570696) (lf 891789698677653516) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147479) (lf 82472767504396) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410069) (lf 963882479503720524) (lf 7674728336952530599984) (lf 3825410069)) (node (lf 125907840311491) (lf 1035927976699084854) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 1022425977131155478) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178761) (lf 7231844330904412749838) (lf 3178761) (lf 3178761))) (node (node (lf 3422871587) (lf 1026938371845161046) (lf 120960238452816) (lf 3422871587)) (node (lf 100344827939107644646129676) (lf 9150566957436944203852) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835915945) (lf 855774095798157348) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260741) (lf 118757188632596) (lf 3260741) (lf 3260741)))) (node (node (node (lf 598023) (lf 3424633) (lf 91269800181786) (lf 598023)) (node (lf 16040386703) (lf 1035940071326973996) (lf 16040386703) (lf 16040386703)) (node (lf 48934106488855) (lf 9371954915616207143002) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919587504) (lf 1044959921408114758) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10805715087) (lf 131950321729588) (lf 118757993938976) (lf 10805715087)) (node (lf 94300641405253634983526424) (lf 123151745400884) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610245066955) (lf 693632414584619022) (lf 122610245066955) (lf 122610245066955)) (node (lf 16577781943) (lf 87970325725196) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 8926167118) (lf 104465953177656) (lf 1269787)) (node (lf 963880284776317062) (lf 8855401025763917086774) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1876195) (lf 1022407285701640218) (lf 1876195) (lf 1876195)) (node (lf 3326229) (lf 8117423154432903200782) (lf 3326229) (lf 3326229))) (node (node (lf 125905424130211) (lf 1117012563281772634) (lf 125905424130211) (lf 125905424130211)) (node (lf 8707800064226900869260) (lf 119852807913550) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893003) (lf 1022413883576811558) (lf 893003) (lf 893003)) (node (lf 3391829) (lf 6493974572352735019030) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 90119) (lf 3244381) (lf 8117360108436166410262) (lf 90119)) (node (lf 127005875298467) (lf 1144039658604183652) (lf 127005875298467) (lf 127005875298467)) (node (lf 62127843418129) (lf 1144040757645852750) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056395) (lf 1022435874480783408) (lf 2056395) (lf 2056395))) (node (node (lf 1646737) (lf 119855827861509) (lf 14899429402) (lf 1646737)) (node (lf 3691421747) (lf 1117010363385823276) (lf 3691421747) (lf 3691421747)) (node (lf 135804116066455) (lf 9150666050922397696102) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007219) (lf 124809469722716) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 981884783251111990) (lf 114360215797796) (lf 14161207443)) (node (lf 8523341879) (lf 1144034160575987764) (lf 8523341879) (lf 8523341879)) (node (lf 15101305051) (lf 16845488142) (lf 15101305051) (lf 15101305051)) (node (lf 1121531562716496056) (lf 127552744914956) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1810581) (lf 117656804573268) (lf 999917877283455038) (lf 1810581)) (node (lf 14027399365) (lf 9371981917422762115126) (lf 14027399365) (lf 14027399365)) (node (lf 1892455) (lf 738678306463055904) (lf 1892455) (lf 1892455)) (node (lf 3440941) (lf 999881590580625428) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3424615) (lf 8117450180428713984022) (lf 1597575)) (node (lf 12416524455) (lf 100059182432300) (lf 12416524455) (lf 12416524455)) (node (lf 1728595) (lf 1035951066443415636) (lf 1728595) (lf 1728595)) (node (lf 16175177933) (lf 1022435875017654328) (lf 16175177933) (lf 16175177933))) (node (node (lf 13624270987) (lf 131950321729580) (lf 7674638256163890004000) (lf 13624270987)) (node (lf 31339772698647) (lf 1144039658134208556) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526963769417) (lf 1022405085738827788) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131061) (lf 7674485122781442850828) (lf 8121131061) (lf 8121131061))) (node (node (lf 118209782145171) (lf 1144014369366392837) (lf 108862791794726) (lf 118209782145171)) (node (lf 4765294659) (lf 918834385179476022) (lf 4765294659) (lf 4765294659)) (node (lf 53332555800609) (lf 720658410395402262) (lf 53332555800609) (lf 53332555800609)) (node (lf 140204310257855) (lf 5903651735997144842254) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6509830169) (lf 136347495596037) (lf 127556503011396) (lf 6509830169)) (node (lf 51132727140427) (lf 1117004865827668044) (lf 51132727140427) (lf 51132727140427)) (node (lf 66527500755045) (lf 124809469231136) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277113) (lf 7969822183543728963604) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1105927) (lf 3441009) (lf 127553416003606) (lf 1105927)) (node (lf 11068532857727317475340) (lf 1008906378532012076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 64327672078421) (lf 9371927891819419615318) (lf 64327672078421) (lf 64327672078421)) (node (lf 1974385) (lf 972885278296047684) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 5637570567) (lf 7969876233336327274528) (lf 1187857)) (node (lf 7010591510958326464662) (lf 1144014369366392884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9150593986187843141784) (lf 1022435872064864268) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8523800631) (lf 84671790792716) (lf 8523800631) (lf 8523800631))) (node (node (lf 5973155865) (lf 1008918475777507404) (lf 999907980739133488) (lf 5973155865)) (node (lf 1026930679425286276) (lf 963870381587464246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709622460577) (lf 1022438071759241238) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293449) (lf 8560009904213916385294) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 1117010363385823237) (lf 120960775323736) (lf 11476983971)) (node (lf 121509793849541) (lf 9371954907919625748556) (lf 121509793849541) (lf 121509793849541)) (node (lf 136904835899593) (lf 891802892817186852) (lf 136904835899593) (lf 136904835899593)) (node (lf 3293511) (lf 127553281785876) (lf 3293511) (lf 3293511)))) (node (node (node (lf 598021) (lf 3375485) (lf 999900282681229338) (lf 598021)) (node (lf 1071953479747289230) (lf 123151745400876) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12618104419007622332438) (lf 9150621008329054142554) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1085497268139327664) (lf 1022435876628267088) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879456909) (lf 136347495333895) (lf 1044957170078908448) (lf 11879456909)) (node (lf 12416639129) (lf 117653516222516) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675162) (lf 738668410858405902) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872496543863466164312) (lf 8117360102938608271372) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 119857170497674) (lf 123154362794062) (lf 8117504242315940200504) (lf 119857170497674)) (node (lf 1035945575395639430) (lf 8412697182392592056374) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 828747000475746330) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 107761669537806) (lf 3490079) (lf 3490079))) (node (node (lf 125355399856260) (lf 1144034161180262490) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535523139655) (lf 131948912214094) (lf 44535523139655) (lf 44535523139655)) (node (lf 909355) (lf 882796793074057254) (lf 909355) (lf 909355)) (node (lf 3359063) (lf 7305631311597431685142) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 7969822184643240591382) (lf 155659)) (node (lf 2751782949) (lf 1117019160485757030) (lf 2751782949) (lf 2751782949)) (node (lf 132505178579145) (lf 981902372551442516) (lf 132505178579145) (lf 132505178579145)) (node (lf 1941613) (lf 124809469362224) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793767374980) (lf 112159112134700) (lf 7010501426313609642016) (lf 7379454317793767374980)) (node (lf 12282388627) (lf 1035947767908483116) (lf 12282388627) (lf 12282388627)) (node (lf 9076770979996205891734) (lf 137998105337868) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023603) (lf 15235514460) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 1008906381149601846) (lf 120957285662756) (lf 1220629)) (node (lf 17114325175) (lf 1144037459110920244) (lf 17114325175) (lf 17114325175)) (node (lf 123710025195735) (lf 1022418280415428628) (lf 123710025195735) (lf 123710025195735)) (node (lf 208914994790492) (lf 81373390077966) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 2214813711) (lf 123154228576340) (lf 1044957172092174398) (lf 2214813711)) (node (lf 15638077641) (lf 112155823816780) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563297027211302) (lf 792721501991600160) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244337) (lf 84672327663636) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3211625) (lf 8117459187627968741398) (lf 1335443)) (node (lf 15637749925) (lf 117653515960364) (lf 15637749925) (lf 15637749925)) (node (lf 14698602707) (lf 1035953265466703956) (lf 14698602707) (lf 14698602707)) (node (lf 7584211047) (lf 1044959920468590648) (lf 7584211047) (lf 7584211047))) (node (node (lf 1155085) (lf 139646903238700) (lf 96767761055776) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 1144046255204073516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103972048137830297449857048) (lf 1022408384273760268) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7852564565) (lf 6051198665889813790732) (lf 7852564565) (lf 7852564565))) (node (node (lf 963870386017198214) (lf 112159112151116) (lf 14899527718) (lf 963870386017198214)) (node (lf 14161600707) (lf 8486421108292781178934) (lf 14161600707) (lf 14161600707)) (node (lf 1585320401323098144) (lf 747680008159674390) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 1148555359906676926) (lf 7231817309306648477710) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15100813465) (lf 139646433132549) (lf 999920076843614278) (lf 15100813465)) (node (lf 51132458688525) (lf 8486466156383682871372) (lf 51132458688525) (lf 51132458688525)) (node (lf 108807751456828358694338600) (lf 15235022880) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440955) (lf 999903580813508628) (lf 3440955) (lf 3440955)))) (node (node (node (lf 581639) (lf 3391859) (lf 7231844337501482516506) (lf 581639)) (node (lf 12819243175) (lf 1116992771199516716) (lf 12819243175) (lf 12819243175)) (node (lf 64327135043605) (lf 8855473100950141190230) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992432) (lf 16845930564) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5435957263) (lf 123154362794036) (lf 7969885240535582031904) (lf 5435957263)) (node (lf 9076653869361651826838) (lf 981896874993221684) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558296054712647754) (lf 1044912086344032268) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 17114800375) (lf 6789122472035066576908) (lf 17114800375) (lf 17114800375))) (node (node (lf 14563877015) (lf 1035940073541779532) (lf 114361021104176) (lf 14563877015)) (node (lf 47834058006599) (lf 1035927976699134006) (lf 47834058006599) (lf 47834058006599)) (node (lf 1013431976714698912) (lf 1044917583902171158) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3244301) (lf 91268994875406) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 1144031962022789206) (lf 127558113624156) (lf 1351717)) (node (lf 130306960662733) (lf 9371972922318135263308) (lf 130306960662733) (lf 130306960662733)) (node (lf 9150666052579048063176) (lf 1022435873675477028) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3408207) (lf 7010456384819777716246) (lf 3408207) (lf 3408207)))) (node (node (node (lf 598057) (lf 3473789) (lf 8560145018799807512602) (lf 598057)) (node (lf 1450033) (lf 139646433083436) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 9372063002007264231514) (lf 122610110881991) (lf 122610110881991)) (node (lf 958515) (lf 13959454800) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 139647037456436) (lf 6789194542823244169252) (lf 14027202705)) (node (lf 16711622825) (lf 126450682986548) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 828740403405979662) (lf 1810525) (lf 1810525)) (node (lf 13872496542763149099064) (lf 101164465455116) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 14832378011) (lf 126452897726542) (lf 999920075904090168) (lf 14832378011)) (node (lf 5973286983) (lf 9371927874227233570870) (lf 5973286983) (lf 5973286983)) (node (lf 107598678076771388835266596) (lf 1022425977399590938) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277089) (lf 114358739402766) (lf 3277089) (lf 3277089))) (node (node (lf 10846928731713944436742) (lf 1080987064797626464) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12322920481182758551566) (lf 1117010363385823310) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13355938164704931299370) (lf 1022435873809694758) (lf 13355938164704931299370) (lf 13355938164704931299370)) (node (lf 3490135) (lf 8560009908611962896406) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 7969849206241004863510) (lf 77978150488493595035746308)) (node (lf 3288670245) (lf 1144046255204073477) (lf 3288670245) (lf 3288670245)) (node (lf 132506252353737) (lf 1144031961552699476) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194605) (lf 16845766704) (lf 7584194605) (lf 7584194605))) (node (node (lf 2885787659) (lf 9060384812) (lf 90170691190816) (lf 2885787659)) (node (lf 11363716797751741530148) (lf 1026943867054456876) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 53332287348821) (lf 138003205611608) (lf 53332287348821) (lf 53332287348821)) (node (lf 1859795) (lf 2056414) (lf 1859795) (lf 1859795))) (node (node (lf 10182981059645284720644) (lf 1035927978779656246) (lf 8560081975002093977638) (lf 10182981059645284720644)) (node (lf 12819308705) (lf 1144039658134208564) (lf 12819308705) (lf 12819308705)) (node (lf 1144037465621479638) (lf 1022438071625023508) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 208914994790492) (lf 6493929531958414721038) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 4228128783) (lf 125353251864660) (lf 108864805060676) (lf 4228128783)) (node (lf 6107553867) (lf 1117004865827618892) (lf 6107553867) (lf 6107553867)) (node (lf 135805189808295) (lf 882793494539173920) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391797) (lf 999887088138846228) (lf 3391797) (lf 3391797)))) (node (node (node (lf 106501) (lf 3359083) (lf 114359276273686) (lf 106501)) (node (lf 8560118009301034123428) (lf 131948911951916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14698569875) (lf 1080990361923141716) (lf 14698569875) (lf 14698569875)) (node (lf 7449927759) (lf 891817186468347966) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887797121270329483268) (lf 100064484048948) (lf 8560118000500578123808) (lf 9887797121270329483268)) (node (lf 105015777091735) (lf 100061195714612) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762043081) (lf 1022418279878557708) (lf 136903762043081) (lf 136903762043081)) (node (lf 16645005540) (lf 6493929530858903093260) (lf 16645005540) (lf 16645005540))) (node (node (lf 2214797335) (lf 112155823800327) (lf 101166881374256) (lf 2214797335)) (node (lf 97926090784102505085681668) (lf 100061195911222) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123710025212113) (lf 828744801452490774) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293443) (lf 6051252710184853962766) (lf 3293443) (lf 3293443))) (node (node (lf 15100813465) (lf 981902375571374166) (lf 8117540284307098763344) (lf 15100813465)) (node (lf 51132458639373) (lf 8265123241897275113548) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803303) (lf 792723701014855716) (lf 136905372803303) (lf 136905372803303)) (node (lf 3350935) (lf 108861583835156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3539315) (lf 8560009910810986151962) (lf 1630343)) (node (lf 16040468623) (lf 963882476215304236) (lf 16040468623) (lf 16040468623)) (node (lf 102762974726246480931749908) (lf 9372026971011221946454) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856721) (lf 990900776317190214) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3288604689) (lf 126450682724357) (lf 8117504229121800667168) (lf 3288604689)) (node (lf 66524279136297) (lf 1144026463994478644) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558295504352788506) (lf 16845471756) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 17114783975) (lf 7674566187574735667212) (lf 17114783975) (lf 17114783975))) (node (node (lf 12416458905) (lf 1117004866700378188) (lf 120958090969136) (lf 12416458905)) (node (lf 56630687948871) (lf 8043744286519220420662) (lf 56630687948871) (lf 56630687948871)) (node (lf 827491) (lf 16845553686) (lf 827491) (lf 827491)) (node (lf 3195157) (lf 999900281875922958) (lf 3195157) (lf 3195157))) (node (node (lf 88255274378863047984037892) (lf 1026940570734198874) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121509793800333) (lf 9150666036628746534988) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579047833768) (lf 1044959919126413348) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211601) (lf 999883789738131478) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1384583) (lf 3383707) (lf 999907979262738458) (lf 1384583)) (node (lf 11216124826914660876304) (lf 125351037141036) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441649815) (lf 8855473106447699329120) (lf 119311441649815) (lf 119311441649815)) (node (lf 811091) (lf 1022438076188426328) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 100064484245558) (lf 8117396144929766834212) (lf 1812111379)) (node (lf 172627486720026) (lf 981902372551442484) (lf 172627486720026) (lf 172627486720026)) (node (lf 6241869909) (lf 1022431474152505358) (lf 6241869909) (lf 6241869909)) (node (lf 136905641238745) (lf 999907978323214348) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269901) (lf 136348368306254) (lf 999906882167013438) (lf 1269901)) (node (lf 7047028805) (lf 9150593966940080570422) (lf 7047028805) (lf 7047028805)) (node (lf 134705812644005) (lf 990876587061379098) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195173) (lf 120955809267726) (lf 3195173) (lf 3195173))) (node (node (lf 11342766243) (lf 1035953267547095140) (lf 11342766243) (lf 11342766243)) (node (lf 62127843434573) (lf 1080983764853276750) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941707) (lf 1044959919260631078) (lf 1941707) (lf 1941707)) (node (lf 3293529) (lf 999889287296352278) (lf 3293529) (lf 3293529)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 91269531746326) (lf 155653)) (node (lf 127005875314855) (lf 1117018059967332359) (lf 127005875314855) (lf 127005875314855)) (node (lf 62127843434513) (lf 1144037459110920270) (lf 62127843434513) (lf 62127843434513)) (node (lf 1958059) (lf 891809489886953520) (lf 1958059) (lf 1958059))) (node (node (lf 1646725) (lf 9060122629) (lf 999920073890824218) (lf 1646725)) (node (lf 16174686377) (lf 1008923970718318636) (lf 16174686377) (lf 16174686377)) (node (lf 135804653068487) (lf 9371981942711529554020) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056437) (lf 15235481688) (lf 2056437) (lf 2056437))) (node (node (lf 14161191059) (lf 963870384741597238) (lf 999907979933827108) (lf 14161191059)) (node (lf 516151) (lf 1008926169741606964) (lf 516151) (lf 516151)) (node (lf 6241820749) (lf 1044913185855660046) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521933496) (lf 118756651761676) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14832377997) (lf 139647037456462) (lf 999913479236878398) (lf 14832377997)) (node (lf 14027399367) (lf 9371972910223507357750) (lf 14027399367) (lf 14027399367)) (node (lf 8707908163813707907236) (lf 10335576090) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260711) (lf 5903633724897170210836) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138823) (lf 3539301) (lf 7305793441184017317910) (lf 1138823)) (node (lf 7046897705) (lf 1144050653720461432) (lf 7046897705) (lf 7046897705)) (node (lf 1080987069898653840) (lf 1117012562409111636) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 892973) (lf 1022425979412856888) (lf 892973) (lf 892973))) (node (node (lf 13624254603) (lf 125353251864620) (lf 6789194540624220913696) (lf 13624254603)) (node (lf 31339772796967) (lf 1035953265466703916) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 693631315072991244) (lf 66526426882073) (lf 66526426882073)) (node (lf 991349) (lf 5903597691702104670220) (lf 991349) (lf 991349))) (node (node (lf 5838921751) (lf 1080963975187660854) (lf 7305793449980110340134) (lf 5838921751)) (node (lf 12416589985) (lf 1144046255204073524) (lf 12416589985) (lf 12416589985)) (node (lf 139652943790294) (lf 16845537300) (lf 139652943790294) (lf 139652943790294)) (node (lf 210015244697662) (lf 8117243010447808053262) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1288063580436119574) (lf 126452897726548) (lf 999920076709396548) (lf 1288063580436119574)) (node (lf 14698504331) (lf 1026932871938080844) (lf 14698504331) (lf 14698504331)) (node (lf 9076870067985174806694) (lf 972865487086747680) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178809) (lf 6789194534027151147028) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1220741) (lf 3285391) (lf 120956346138646) (lf 1220741)) (node (lf 1400971) (lf 100061195714604) (lf 1400971) (lf 1400971)) (node (lf 51132995625029) (lf 1144050653250650196) (lf 51132995625029) (lf 51132995625029)) (node (lf 17114718439) (lf 15235268670) (lf 17114718439) (lf 17114718439))) (node (node (lf 5301739535) (lf 9060335668) (lf 104464342564896) (lf 5301739535)) (node (lf 100617327796375) (lf 1035927976698888244) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008925627905540248) (lf 1022425976460066828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147447) (lf 6493947545257412608012) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972893717) (lf 981896877879017548) (lf 8117450194722365145136) (lf 5972893717)) (node (lf 125907840344261) (lf 1080963973643878454) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890961617) (lf 1022431474689376278) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211529) (lf 7674566188674247294990) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 1035945571099918422) (lf 14899871824) (lf 11208532131)) (node (lf 100344827939109294114897932) (lf 9371927886321861476428) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136905372803301) (lf 1022421580024102948) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342661) (lf 999920073488171028) (lf 3342661) (lf 3342661)))) (node (node (node (lf 139269) (lf 3449251) (lf 7010555466210603302938) (lf 139269)) (node (lf 16040583311) (lf 1080976068271767596) (lf 16040583311) (lf 16040583311)) (node (lf 12618104419557713788998) (lf 8486529214475047567450) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8892402629997261095088) (lf 13288366150) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879456911) (lf 131950455947316) (lf 999920074293477408) (lf 11879456911)) (node (lf 11511308765289750265880) (lf 131948912164916) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610245066907) (lf 1022401787338113038) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577650871) (lf 7231862344203410636812) (lf 16577650871) (lf 16577650871))) (node (node (lf 745499) (lf 9060384846) (lf 7674728341350577111096) (lf 745499)) (node (lf 1035937878814244998) (lf 9150548930943806783542) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892579) (lf 747682207182929946) (lf 1892579) (lf 1892579)) (node (lf 3211543) (lf 999903580410855438) (lf 3211543) (lf 3211543))) (node (node (lf 92370051022980) (lf 1144034160575987717) (lf 92370051022980) (lf 92370051022980)) (node (lf 8707854109071898132620) (lf 123151745450062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 892971) (lf 828753597545512998) (lf 892971) (lf 892971)) (node (lf 3424597) (lf 6789122477532624715798) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 155655) (lf 3277149) (lf 999895884366217238) (lf 155655)) (node (lf 15503646887) (lf 1144039658738401380) (lf 15503646887) (lf 15503646887)) (node (lf 101553310987325458780586000) (lf 1117024657037197390) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056363) (lf 990888681689284656) (lf 2056363) (lf 2056363))) (node (node (lf 1384601) (lf 8925904940) (lf 127553684439066) (lf 1384601)) (node (lf 434227) (lf 1144031961552699436) (lf 434227) (lf 434227)) (node (lf 9076798002144061571270) (lf 9372026979807314968678) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056439) (lf 1044956066809143388) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 981884780365135879) (lf 8117540260117842952228) (lf 12013756563)) (node (lf 1564855) (lf 1026943867054456884) (lf 1564855) (lf 1564855)) (node (lf 14832853197) (lf 1022401787740766228) (lf 14832853197) (lf 14832853197)) (node (lf 1121530463204868280) (lf 5534689832924518449166) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1810573) (lf 119855693643860) (lf 118760007204926) (lf 1810573)) (node (lf 14564270277) (lf 9150666024534118629430) (lf 14564270277) (lf 14564270277)) (node (lf 57731273252903) (lf 1022407286104293408) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457325) (lf 82473304375316) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3457383) (lf 999906879482658838) (lf 1204363)) (node (lf 15637749927) (lf 112155286732844) (lf 15637749927) (lf 15637749927)) (node (lf 5839167571) (lf 1080987063388209236) (lf 5839167571) (lf 5839167571)) (node (lf 15906676941) (lf 990893079735795768) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476885643) (lf 131950455947308) (lf 8117360113933724549152) (lf 11476885643)) (node (lf 30239992635415) (lf 1080990361923141676) (lf 30239992635415) (lf 30239992635415)) (node (lf 103971162662587912732344344) (lf 738667311346778124) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 958565) (lf 8117206980551277395980) (lf 958565) (lf 958565))) (node (node (lf 819738705199775878) (lf 1144014369836744758) (lf 999913477626265638) (lf 819738705199775878)) (node (lf 13356277955) (lf 7896125297933001785398) (lf 13356277955) (lf 13356277955)) (node (lf 53332555735073) (lf 1022405086409916438) (lf 53332555735073) (lf 53332555735073)) (node (lf 1148555360443678942) (lf 6493947546356924235790) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6509830161) (lf 136348368306260) (lf 114362497499206) (lf 6509830161)) (node (lf 44535388921869) (lf 1144026463994544204) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642343) (lf 1044923081460310048) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309881) (lf 8117396136133673811988) (lf 3309881) (lf 3309881)))) (node (node (node (lf 122887) (lf 3457393) (lf 6493974574551758274586) (lf 122887)) (node (lf 11879669927) (lf 1026920777309929516) (lf 11879669927) (lf 11879669927)) (node (lf 51133264076821) (lf 9371954913417183887446) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129856913457) (lf 1044942872669610052) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1140973581) (lf 9060384820) (lf 8117450185926272122912) (lf 1140973581)) (node (lf 9076653869361651925158) (lf 112155421147188) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454455960) (lf 990868890479984652) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7986798679) (lf 6051252709085342334988) (lf 7986798679) (lf 7986798679))) (node (node (lf 10268893333) (lf 1026932874152804428) (lf 8560181059691454447664) (lf 10268893333)) (node (lf 1026932878448541828) (lf 981884780365381686) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976714764496) (lf 122055857823766) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326217) (lf 87970459942926) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 1117010364258517078) (lf 14899937368) (lf 12013854883)) (node (lf 121510062301381) (lf 8486529206778466173004) (lf 121510062301381) (lf 121510062301381)) (node (lf 136904835899561) (lf 1022425978070679588) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342663) (lf 5903651740395191353366) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204817) (lf 3391869) (lf 101165404979226) (lf 204817)) (node (lf 1071961176731369614) (lf 125351037091884) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 122610110882003) (lf 9371981937213971415130) (lf 122610110882003) (lf 122610110882003)) (node (lf 974965) (lf 1022438075651555408) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 136348502523956) (lf 14899478560) (lf 14026940557)) (node (lf 16711622839) (lf 119852807913524) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 1022408384407977998) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872496543863466164280) (lf 96766418878476) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805797013) (lf 125353251864654) (lf 999913478834225208) (lf 10805797013)) (node (lf 1646665) (lf 8486484158687564480566) (lf 1646665) (lf 1646665)) (node (lf 57731139018789) (lf 1022418280818081818) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178785) (lf 999907978457432078) (lf 3178785) (lf 3178785))) (node (node (lf 125355601207428) (lf 1026943869269082208) (lf 125355601207428) (lf 125355601207428)) (node (lf 44535523106831) (lf 136347495596110) (lf 44535523106831) (lf 44535523106831)) (node (lf 811083) (lf 1022424878693253158) (lf 811083) (lf 811083)) (node (lf 3408215) (lf 7969714098252183502870) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286731) (lf 3440993) (lf 999900282412793878) (lf 286731)) (node (lf 3288670247) (lf 1144040758115811430) (lf 3288670247) (lf 3288670247)) (node (lf 132506252353741) (lf 1035945568885194836) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194661) (lf 1044959919931719728) (lf 7584194661) (lf 7584194661))) (node (node (lf 1138699) (lf 8926117932) (lf 7969732118148251156512) (lf 1138699)) (node (lf 100067571941522) (lf 1080983764853276716) (lf 100067571941522) (lf 100067571941522)) (node (lf 9076798002144061472918) (lf 137999715950628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056419) (lf 16846127196) (lf 2056419) (lf 2056419))) (node (node (lf 10182836929063844724740) (lf 1026920777309929477) (lf 14899511332) (lf 10182836929063844724740)) (node (lf 1564857) (lf 1035953265466703924) (lf 1564857) (lf 1564857)) (node (lf 140202833862875) (lf 1022425976996937748) (lf 140202833862875) (lf 140202833862875)) (node (lf 25502318700) (lf 5682272792713718054926) (lf 25502318700) (lf 25502318700))) (node (node (lf 4228128795) (lf 123151745449991) (lf 14899724350) (lf 4228128795)) (node (lf 15638143177) (lf 963882476215320652) (lf 15638143177) (lf 15638143177)) (node (lf 131407277777095) (lf 1022413883174158368) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260721) (lf 6789122476433113088020) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597587) (lf 3260777) (lf 999907978994302998) (lf 1597587)) (node (lf 12416589993) (lf 119852807651372) (lf 12416589993) (lf 12416589993)) (node (lf 14430134467) (lf 1080989262411497556) (lf 14430134467) (lf 14430134467)) (node (lf 8523751535) (lf 12348842040) (lf 8523751535) (lf 8523751535))) (node (node (lf 9887652990688889487364) (lf 139646432804871) (lf 7969822190140798730272) (lf 9887652990688889487364)) (node (lf 93696104730988573316399126) (lf 1144050653250650156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 792710506875322380) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852564533) (lf 7231790286609372577804) (lf 7852564533) (lf 7852564533))) (node (node (lf 963870385950048390) (lf 112159246368844) (lf 127554489745446) (lf 963870385950048390)) (node (lf 8338874188302428700867) (lf 8855355989767643299894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401323032608) (lf 1022408384944848918) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 9408965512754617893054) (lf 8117261024846317568014) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1319057) (lf 139646903238740) (lf 120959567364166) (lf 1319057)) (node (lf 51132727140421) (lf 8855401037858544992332) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807751488355205353373736) (lf 16845635616) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473723) (lf 104463537258516) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1171591) (lf 3424627) (lf 7969714100451206758426) (lf 1171591)) (node (lf 11879637135) (lf 1144014369366392876) (lf 11879637135) (lf 11879637135)) (node (lf 102762974726248130400632900) (lf 9150621006130030886998) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225344864161882050265136) (lf 1022431477910601798) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 2214731789) (lf 125351036878853) (lf 999907979665391648) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 1008918473160097844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558296054712647706) (lf 1044959917515800588) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 16712130791) (lf 7010483400919983849484) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780629) (lf 1080976069681348684) (lf 999917876343930928) (lf 10805780629)) (node (lf 56630151028807) (lf 1080963973643927606) (lf 56630151028807) (lf 56630151028807)) (node (lf 1013431976446263456) (lf 1044959918186889238) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260685) (lf 7010555459613533536270) (lf 3260685) (lf 3260685))) (node (node (lf 55528357437477) (lf 1144031962157006934) (lf 15571075176) (lf 55528357437477)) (node (lf 121510062301325) (lf 8855473095452583051340) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052579048063144) (lf 1022438072698765348) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440975) (lf 7231817313704694988822) (lf 3440975) (lf 3440975)))) (node (node (node (lf 79791760605869320014184452) (lf 3506557) (lf 104463939911706) (lf 79791760605869320014184452)) (node (lf 62125695672361) (lf 117653516222508) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804653084887) (lf 8486529217773582450784) (lf 135804653084887) (lf 135804653084887)) (node (lf 974947) (lf 15235416144) (lf 974947) (lf 974947))) (node (node (lf 7674638256168252850316) (lf 918834384642424837) (lf 8117360116132747804708) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 131948912214068) (lf 16711622809) (lf 16711622809)) (node (lf 53332555817045) (lf 882783598934523918) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775456473) (lf 999903580276637708) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403094669) (lf 131950321729614) (lf 8560280143281303289912) (lf 10403094669)) (node (lf 7047028807) (lf 8412724203990356328502) (lf 7047028807) (lf 7047028807)) (node (lf 130307766132933) (lf 1022431474957811738) (lf 130307766132933) (lf 130307766132933)) (node (lf 3293473) (lf 999917874062229518) (lf 3293473) (lf 3293473))) (node (node (lf 10847144904496058220550) (lf 1080987064931844192) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12322920480632667160590) (lf 1144031961552699470) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958125) (lf 990883184131145766) (lf 1958125) (lf 1958125)) (node (lf 3178841) (lf 87970996813846) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3391845) (lf 8117423158830949711894) (lf 1138821)) (node (lf 3825541157) (lf 1144046255673950320) (lf 3825541157) (lf 3825541157)) (node (lf 132506252353681) (lf 1008926169741606996) (lf 132506252353681) (lf 132506252353681)) (node (lf 893029) (lf 1022421581366280248) (lf 893029) (lf 893029))) (node (node (lf 5033271307) (lf 119855693643820) (lf 6789149504627947126816) (lf 5033271307)) (node (lf 11363716797751741530132) (lf 1035951066443415596) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 48934106603593) (lf 639588119544446988) (lf 48934106603593) (lf 48934106603593)) (node (lf 1859763) (lf 15570108515) (lf 1859763) (lf 1859763))) (node (node (lf 83572884127876) (lf 1035927978913873974) (lf 96768163708966) (lf 83572884127876)) (node (lf 12819243169) (lf 1080990361923141684) (lf 12819243169) (lf 12819243169)) (node (lf 123160269373654) (lf 124809469132820) (lf 123160269373654) (lf 123160269373654)) (node (lf 208914994790492) (lf 6789077437138304417806) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1812127759) (lf 125351037140999) (lf 8117504248913009967172) (lf 1812127759)) (node (lf 13758980291) (lf 1144026463994495052) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394310) (lf 1022424878290599968) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424565) (lf 87970862596116) (lf 3424565) (lf 3424565)))) (node (node (node (lf 172037) (lf 3391851) (lf 8117540252421261557782) (lf 172037)) (node (lf 1400875) (lf 136347495333932) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 1117019159478976596) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8523735119) (lf 972881979761164350) (lf 8523735119) (lf 8523735119))) (node (node (lf 13758472331) (lf 100059182432263) (lf 101165807632416) (lf 13758472331)) (node (lf 101717107859607) (lf 963870381587218484) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043033) (lf 855760901658624012) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023543) (lf 7010438364923710062604) (lf 2023543) (lf 2023543))) (node (node (lf 3825410071) (lf 112159246417996) (lf 999903582692556848) (lf 3825410071)) (node (lf 97926681079912863791333380) (lf 981884780365332534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212065) (lf 1022418280549646358) (lf 123710025212065) (lf 123710025212065)) (node (lf 3416479) (lf 6493974567954688507918) (lf 3416479) (lf 3416479))) (node (node (lf 15100813457) (lf 1008923973335646294) (lf 999917878491414608) (lf 15100813457)) (node (lf 59929625468941) (lf 8412697194487219961932) (lf 59929625468941) (lf 59929625468941)) (node (lf 132506789404873) (lf 1022413883442593828) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 8117504222524730900500) (lf 3547567) (lf 3547567)))) (node (node (node (lf 139271) (lf 3252619) (lf 87971265249306) (lf 139271)) (node (lf 11476983951) (lf 981896874993221676) (lf 11476983951) (lf 11476983951)) (node (lf 102762974726248130400518164) (lf 9372062999808240975958) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057660081) (lf 1022438074980466758) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5436088337) (lf 126452763508788) (lf 999913477223612448) (lf 5436088337)) (node (lf 66524279136281) (lf 5637783604) (lf 66524279136281) (lf 66524279136281)) (node (lf 122610379350227) (lf 1022398488803180558) (lf 122610379350227) (lf 122610379350227)) (node (lf 17114783959) (lf 7969714092754625363980) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942553) (lf 1117004866834595916) (lf 14899609648) (lf 14563942553)) (node (lf 98530627489893313900199942) (lf 8265105215404137693238) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843875) (lf 720660609418657818) (lf 843875) (lf 843875)) (node (lf 3227925) (lf 101164599672846) (lf 3227925) (lf 3227925))) (node (node (lf 88255274414891845003001860) (lf 1026940570868416602) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130305886822541) (lf 9372026965513663807564) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052578913616040) (lf 15235055652) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260753) (lf 8559982887014198624278) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1646727) (lf 3408255) (lf 108861986488346) (lf 1646727)) (node (lf 1450153) (lf 126450682986540) (lf 1450153) (lf 1450153)) (node (lf 135804250415255) (lf 9371981940512506298464) (lf 135804250415255) (lf 135804250415255)) (node (lf 811059) (lf 124809469689944) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 100064618463286) (lf 8560118002699601379364) (lf 1812127763)) (node (lf 172627486654490) (lf 1008923970718318644) (lf 172627486654490) (lf 172627486654490)) (node (lf 6241869901) (lf 972855591482097678) (lf 6241869901) (lf 6241869901)) (node (lf 136905641238713) (lf 108861046964236) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14832328845) (lf 136348502523982) (lf 7969885257028256448574) (lf 14832328845)) (node (lf 5973352521) (lf 9371954895824997842998) (lf 5973352521) (lf 5973352521)) (node (lf 128108474179749) (lf 124809469181978) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227941) (lf 1044957168870948878) (lf 3227941) (lf 3227941))) (node (node (lf 100616656707747) (lf 1035953267681312868) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535523155985) (lf 1117012562409111630) (lf 44535523155985) (lf 44535523155985)) (node (lf 1941675) (lf 15235072038) (lf 1941675) (lf 1941675)) (node (lf 3342681) (lf 90170020102166) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 6789194535126662774806) (lf 286725)) (node (lf 12282290339) (lf 1117018060974129252) (lf 12282290339) (lf 12282290339)) (node (lf 62127843418185) (lf 1144039658134208590) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859787) (lf 1022425978875985968) (lf 1859787) (lf 1859787))) (node (node (lf 1253521) (lf 100064618266629) (lf 120956614574106) (lf 1253521)) (node (lf 16174686353) (lf 1026938369496236076) (lf 16174686353) (lf 16174686353)) (node (lf 122609976533143) (lf 9372026978707803340900) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 16846094424) (lf 2007267) (lf 2007267))) (node (node (lf 10403111059) (lf 963870384875814966) (lf 8117504231320823922724) (lf 10403111059)) (node (lf 8523341879) (lf 1080983764853276724) (lf 8523341879) (lf 8523341879)) (node (lf 12839366271999406669900) (lf 1044959917650018318) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 1121531563521802424) (lf 120955675049996) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1810593) (lf 117653516222469) (lf 114361960628286) (lf 1810593)) (node (lf 14564270279) (lf 8855473083357955145782) (lf 14564270279) (lf 14564270279)) (node (lf 9003056068993060733092) (lf 15234973722) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3309863) (lf 6789077440436839301140) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204359) (lf 3359079) (lf 7674728322658879438870) (lf 1204359)) (node (lf 11342766245) (lf 1144050653250650119) (lf 11342766245) (lf 11342766245)) (node (lf 1080987069898621072) (lf 1144034160575987796) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7315497005) (lf 1022431476971077688) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403045515) (lf 126450682658821) (lf 7010555469509138186272) (lf 10403045515)) (node (lf 34638441930791) (lf 1080989262411497516) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769429) (lf 1022401787203895308) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131109) (lf 6493893502061884063756) (lf 8121131109) (lf 8121131109))) (node (node (lf 84023517546404981246148614) (lf 1116992772072472630) (lf 107763280150566) (lf 84023517546404981246148614)) (node (lf 104465954111648) (lf 1144050653250650164) (lf 104465954111648) (lf 104465954111648)) (node (lf 1843297) (lf 693636812631130134) (lf 1843297) (lf 1843297)) (node (lf 210015244632126) (lf 999881590177972238) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1288063580436119566) (lf 131948912214023) (lf 120959433146436) (lf 1288063580436119566)) (node (lf 981896882577490058) (lf 1035940071327039564) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1908841) (lf 1022435873407041568) (lf 1908841) (lf 1908841)) (node (lf 3211577) (lf 96766955749396) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1351813) (lf 3375473) (lf 1044957169407819798) (lf 1351813)) (node (lf 26941055082509) (lf 963870381587218476) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 8855419057754612645974) (lf 46734814781461) (lf 46734814781461)) (node (lf 1958119) (lf 16845881406) (lf 1958119) (lf 1958119))) (node (node (lf 9731956875) (lf 5637570565) (lf 7305793446681575456800) (lf 9731956875)) (node (lf 105015642742935) (lf 1080963973643681844) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570648) (lf 1022431474018287628) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8523800679) (lf 8117261023746805940236) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825475609) (lf 981896878013235276) (lf 8560172052492199690288) (lf 3825475609)) (node (lf 918844288368394372) (lf 1116992771199713334) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123709890961569) (lf 972859989528608790) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227913) (lf 8117288046444081840142) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 1080981565829988357) (lf 127557308317776) (lf 11476967587)) (node (lf 114912724082885) (lf 8412724216084984234060) (lf 114912724082885) (lf 114912724082885)) (node (lf 132506789388489) (lf 882795693562429476) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162439) (lf 120956211920916) (lf 3162439) (lf 3162439)))) (node (node (node (lf 204805) (lf 3187075) (lf 8117360110635189665818) (lf 204805)) (node (lf 855780697633505422) (lf 1144026463994478636) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12618104419557713788950) (lf 8855464095949909688410) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1085498367919390896) (lf 15235334214) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14026940559) (lf 136347495333893) (lf 8560280130087163756576) (lf 14026940559)) (node (lf 11511308765289616048152) (lf 136347495546932) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610245001371) (lf 720654012348891150) (lf 122610245001371) (lf 122610245001371)) (node (lf 2039929) (lf 7231916387398939181068) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 117656804573262) (lf 999907981276004408) (lf 14698111123)) (node (lf 8486466154191170060422) (lf 9371909859828724056118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859779) (lf 1022408385213284378) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 104463134605326) (lf 3326231) (lf 3326231))) (node (node (lf 1026913085091496068) (lf 1144034161046044762) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707854107422429315212) (lf 125351037141070) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909411) (lf 1022418281623388198) (lf 909411) (lf 909411)) (node (lf 3473749) (lf 7010483406417541988374) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 286727) (lf 3318163) (lf 96767089967126) (lf 286727)) (node (lf 8486322021408760414342) (lf 1080990363466727526) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 101553901350691461164236816) (lf 1144046255204073550) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1663147) (lf 1022438073504071728) (lf 1663147) (lf 1663147))) (node (node (lf 1646745) (lf 9060122668) (lf 6493992592248802672672) (lf 1646745)) (node (lf 450611) (lf 1008926169741606956) (lf 450611) (lf 450611)) (node (lf 8191327264458147414166) (lf 9372063008604333998182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023651) (lf 1044959922884509788) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 981884783385329718) (lf 999917875538624548) (lf 14161240211)) (node (lf 17114325175) (lf 1080987063388209204) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 1022405086275698708) (lf 15101305037) (lf 15101305037)) (node (lf 2089211) (lf 5682263785514463297550) (lf 2089211) (lf 2089211))) (node (node (lf 990879889287708812) (lf 119852807913479) (lf 999920076306743358) (lf 990879889287708812)) (node (lf 15638012101) (lf 9372026953419035902006) (lf 15638012101) (lf 15638012101)) (node (lf 108203214782563847118798918) (lf 747685505717813280) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522861) (lf 5903651739295679725588) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3506535) (lf 107762206408726) (lf 1335435)) (node (lf 11879653541) (lf 5234917420) (lf 11879653541) (lf 11879653541)) (node (lf 6107603027) (lf 1117015860944044116) (lf 6107603027) (lf 6107603027)) (node (lf 131957302001868) (lf 1022438074040942648) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 13624369291) (lf 136348368306220) (lf 999895885037305888) (lf 13624369291)) (node (lf 34638307581975) (lf 1144040757645852716) (lf 34638307581975) (lf 34638307581975)) (node (lf 103972048106303450790821912) (lf 1022407284762116108) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 958549) (lf 78074720927756) (lf 958549) (lf 958549))) (node (node (lf 963853893275631750) (lf 1144014369366392839) (lf 114360350015526) (lf 963853893275631750)) (node (lf 14161584323) (lf 8043699250522946633782) (lf 14161584323) (lf 14161584323)) (node (lf 53332287299617) (lf 738672808904917014) (lf 53332287299617) (lf 53332287299617)) (node (lf 1148555360443678910) (lf 6789095451536813932558) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1297089471455625232) (lf 136347495596039) (lf 8117540278809540624454) (lf 1297089471455625232)) (node (lf 51132458688581) (lf 8043744298613848326220) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642341) (lf 1044959918857977888) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359035) (lf 8560117993903508357140) (lf 3359035) (lf 3359035)))) (node (node (node (lf 188423) (lf 3482023) (lf 6789122479731647971354) (lf 188423)) (node (lf 12819243179) (lf 1035927976698888236) (lf 12819243179) (lf 12819243179)) (node (lf 48933972254741) (lf 8486529212276024311894) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129454063665) (lf 13154148420) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214731791) (lf 119855827861556) (lf 8560172043696106668064) (lf 2214731791)) (node (lf 9076653869361651925142) (lf 112155823800372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1022438071088152588) (lf 1794139) (lf 1794139)) (node (lf 7986798647) (lf 6125039685380314759180) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780631) (lf 1026932874287022156) (lf 108863462883376) (lf 10805780631)) (node (lf 1026932878649892996) (lf 1008906378532257846) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8302034753247350751392) (lf 124809469149206) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178765) (lf 7010501416418004992014) (lf 3178765) (lf 3178765))) (node (node (lf 12013887651) (lf 1117010364392734806) (lf 127557845188696) (lf 12013887651)) (node (lf 130306155323589) (lf 8855464088253328293964) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803273) (lf 1022431475628900388) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457357) (lf 6493947550754970746902) (lf 3457357) (lf 3457357)))) (node (node (node (lf 335889) (lf 3416479) (lf 7969849208440028119066) (lf 335889)) (node (lf 1071961176731336846) (lf 131948912164908) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 119311441748167) (lf 9150666044325327929434) (lf 119311441748167) (lf 119311441748167)) (node (lf 958563) (lf 124809469624400) (lf 958563) (lf 958563))) (node (node (lf 11879587985) (lf 139646432870405) (lf 127554087092256) (lf 11879587985)) (node (lf 136901614297257) (lf 123151745450036) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224362949183415074970) (lf 792711606386950158) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 13872496543863466033208) (lf 7231952416195958210572) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805797005) (lf 125353386082382) (lf 114361557975096) (lf 10805797005)) (node (lf 4899528773) (lf 8855419040162426601526) (lf 4899528773) (lf 4899528773)) (node (lf 107598678076773038304280644) (lf 882790196004290586) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211553) (lf 108861181181966) (lf 3211553) (lf 3211553))) (node (node (lf 1368103) (lf 1026943869403299936) (lf 1368103) (lf 1368103)) (node (lf 43435743043599) (lf 139646433132622) (lf 43435743043599) (lf 43435743043599)) (node (lf 811051) (lf 1022425978204897318) (lf 811051) (lf 811051)) (node (lf 3424599) (lf 8117288050842128351254) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3490145) (lf 8560117995003019984918) (lf 548875)) (node (lf 3825541159) (lf 1144040757645852679) (lf 3825541159) (lf 3825541159)) (node (lf 123709085556881) (lf 1080981565829988436) (lf 123709085556881) (lf 123709085556881)) (node (lf 925805) (lf 11811971120) (lf 925805) (lf 925805))) (node (node (lf 1006739467) (lf 9060335660) (lf 8117306070738196004896) (lf 1006739467)) (node (lf 31339638579221) (lf 1117012562409111596) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 138001058127928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 127558247841891) (lf 2056403) (lf 2056403))) (node (node (lf 10182981044251920580612) (lf 1026920779524898870) (lf 127554355527716) (lf 10182981044251920580612)) (node (lf 1564849) (lf 1080989262411497524) (lf 1564849) (lf 1564849)) (node (lf 140202833862871) (lf 1022431474555158548) (lf 140202833862871) (lf 140202833862871)) (node (lf 25502318684) (lf 5903633721598635327502) (lf 25502318684) (lf 25502318684))) (node (node (lf 2214780943) (lf 123154362794068) (lf 127556100358206) (lf 2214780943)) (node (lf 5302231115) (lf 1026932871938031692) (lf 5302231115) (lf 5302231115)) (node (lf 128108608413863) (lf 828750299010629664) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309873) (lf 7969714097152671875092) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3309929) (lf 108861718052886) (lf 1597603)) (node (lf 15637815465) (lf 123151745187884) (lf 15637815465) (lf 15637815465)) (node (lf 14430134419) (lf 1117018059967332436) (lf 14430134419) (lf 14430134419)) (node (lf 7584211023) (lf 15235219512) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797105876965343236) (lf 139647037456428) (lf 8117396142730743578656) (lf 9887797105876965343236)) (node (lf 101717107957911) (lf 918834384642424884) (lf 101717107957911) (lf 101717107957911)) (node (lf 136904298930391) (lf 1022413881831981068) (lf 136904298930391) (lf 136904298930391)) (node (lf 7852433461) (lf 81373255860236) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 112155823800325) (lf 8117396151526836600880) (lf 1253401)) (node (lf 1613893) (lf 9150503894947532996662) (lf 1613893) (lf 1613893)) (node (lf 1585320401054597152) (lf 792716004433461270) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162371) (lf 999883789201260558) (lf 3162371) (lf 3162371))) (node (node (lf 15100813457) (lf 139646433132551) (lf 14899789894) (lf 15100813457)) (node (lf 44535388872717) (lf 9150548943038434689100) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404901) (lf 747687704741068836) (lf 132506789404901) (lf 132506789404901)) (node (lf 3506491) (lf 107762072190996) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1237127) (lf 3473779) (lf 8117288053041151606810) (lf 1237127)) (node (lf 12819243151) (lf 112155421147180) (lf 12819243151) (lf 12819243151)) (node (lf 102762974726248130400632852) (lf 9371981935014948159574) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13577312605488510795824) (lf 972886377807675462) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473613) (lf 125353251864628) (lf 8560181050895361425440) (lf 3288473613)) (node (lf 1515577) (lf 1035940071326974004) (lf 1515577) (lf 1515577)) (node (lf 1558296054712582170) (lf 9396051980) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 16712130775) (lf 7231844329804901122060) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416393365) (lf 1080976069815566412) (lf 118759067680816) (lf 12416393365)) (node (lf 47834057990211) (lf 1116992771199762486) (lf 47834057990211) (lf 47834057990211)) (node (lf 1013430876934635680) (lf 10067140630) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3293453) (lf 8117360104038119899150) (lf 3293453) (lf 3293453))) (node (node (lf 55528894341157) (lf 1008926172358901850) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 9150621000632472748108) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855486620552901755048) (lf 124809469263908) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457359) (lf 7969687076654419230742) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1187975) (lf 3539325) (lf 999906879751094298) (lf 1187975)) (node (lf 1369121227708629008) (lf 119852807913516) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 122610110881943) (lf 8855464099248444571744) (lf 122610110881943) (lf 122610110881943)) (node (lf 974931) (lf 16846028880) (lf 974931) (lf 974931))) (node (node (lf 1204243) (lf 918834388467810358) (lf 8560081973902582349860) (lf 1204243)) (node (lf 1116994424628641944) (lf 136347495596084) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510321755) (lf 891790798189281294) (lf 6510321755) (lf 6510321755)) (node (lf 136905775456441) (lf 104463000387596) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269909) (lf 131950455947342) (lf 120958627840056) (lf 1269909)) (node (lf 5436416069) (lf 8486511180285328752694) (lf 5436416069) (lf 5436416069)) (node (lf 130307766132901) (lf 972862188551864346) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326241) (lf 118756785979406) (lf 3326241) (lf 3326241))) (node (node (lf 88859811120682653817520134) (lf 1144037459580928096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 1026940568519524430) (lf 1712209) (lf 1712209)) (node (lf 1941731) (lf 1022438072832983078) (lf 1941731) (lf 1941731)) (node (lf 3211609) (lf 7010501420816051503126) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1204357) (lf 3424613) (lf 999903580947726358) (lf 1204357)) (node (lf 7046766629) (lf 1144046255204073479) (lf 7046766629) (lf 7046766629)) (node (lf 1080987069898653896) (lf 1026940568519524436) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7315693645) (lf 882806688678707256) (lf 7315693645) (lf 7315693645))) (node (node (lf 9597722763) (lf 119855827861548) (lf 7305658338692754096160) (lf 9597722763)) (node (lf 93091568007182266614972436) (lf 1080987063388209196) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426882133) (lf 1022395190134030348) (lf 66526426882133) (lf 66526426882133)) (node (lf 1728691) (lf 15571116136) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1080963973643681797) (lf 8560118003799113007142) (lf 1237015)) (node (lf 1515697) (lf 1117019159478976564) (lf 1515697) (lf 1515697)) (node (lf 1144037465621479638) (lf 1044959918052671508) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 2089087) (lf 7010438366023221690382) (lf 2089087) (lf 2089087))) (node (node (lf 4228079639) (lf 125353386082388) (lf 114362363281476) (lf 4228079639)) (node (lf 14698520779) (lf 963882476215369804) (lf 14698520779) (lf 14698520779)) (node (lf 9076870068535266394278) (lf 891800693793931296) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473717) (lf 7231862348601457147924) (lf 3473717) (lf 3473717)))) (node (node (node (lf 303109) (lf 3457387) (lf 999917874599100438) (lf 303109)) (node (lf 368683) (lf 139646432870444) (lf 368683) (lf 368683)) (node (lf 51133264076883) (lf 1144040757645852756) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194343) (lf 138003609010238) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758505101) (lf 100064618266676) (lf 7969849211738563002400) (lf 13758505101)) (node (lf 135802102669463) (lf 981884780365135924) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930377) (lf 1022421578413490188) (lf 136904298930377) (lf 136904298930377)) (node (lf 8523817079) (lf 8117243009348296425484) (lf 8523817079) (lf 8523817079))) (node (node (lf 5972893719) (lf 963882476215304197) (lf 104465416306736) (lf 5972893719)) (node (lf 97926681115941660810297348) (lf 1008906378532208694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 123710025179345) (lf 882787996981035030) (lf 123710025179345) (lf 123710025179345)) (node (lf 3514795) (lf 6789122473134578204686) (lf 3514795) (lf 3514795))) (node (node (lf 1335331) (lf 1026938369496236037) (lf 118761215164496) (lf 1335331)) (node (lf 100344827939109294114947140) (lf 8486484170782192386124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404841) (lf 828752498033885220) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195205) (lf 114359142055956) (lf 3195205) (lf 3195205)))) (node (node (node (lf 204807) (lf 3375481) (lf 7969732114849716273178) (lf 204807)) (node (lf 12819193999) (lf 1008918473160097836) (lf 12819193999) (lf 12819193999)) (node (lf 1761367) (lf 8412724223781565628506) (lf 1761367) (lf 1761367)) (node (lf 132506789224625) (lf 124809469542470) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436219409) (lf 126452897726516) (lf 114359947362336) (lf 5436219409)) (node (lf 66524279119913) (lf 117653516173364) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610379350171) (lf 675618016075104270) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114783927) (lf 8117288045344570212364) (lf 17114783927) (lf 17114783927))) (node (node (lf 14564139161) (lf 1144026464464650316) (lf 127555160834096) (lf 14564139161)) (node (lf 98531217821732469624815622) (lf 8412679167994082541622) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811075) (lf 1022405086678351898) (lf 811075) (lf 811075)) (node (lf 3277077) (lf 7674701296663068655630) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414894044026257412) (lf 1035947770123173978) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8707854109071898132676) (lf 9372062994310682837068) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909421) (lf 16845668388) (lf 909421) (lf 909421)) (node (lf 3342673) (lf 84672461881366) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1187973) (lf 3441023) (lf 999913476820959258) (lf 1187973)) (node (lf 1450129) (lf 131948912214060) (lf 1450129) (lf 1450129)) (node (lf 122609976631495) (lf 9372026976508780085344) (lf 122609976631495) (lf 122609976631495)) (node (lf 679987) (lf 1044953867785887832) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 100061195714565) (lf 101166076067876) (lf 10134659219)) (node (lf 172626681348122) (lf 1080981565829988404) (lf 172626681348122) (lf 172626681348122)) (node (lf 53332555767885) (lf 1022435872199081998) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905641107641) (lf 114358605185036) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1810587) (lf 139646433083397) (lf 999907981678657598) (lf 1810587)) (node (lf 7047094345) (lf 8486529194683838267446) (lf 7047094345) (lf 7047094345)) (node (lf 134705543946405) (lf 138003608715290) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260709) (lf 14899331086) (lf 3260709) (lf 3260709))) (node (node (lf 127004935774371) (lf 1080989263820882020) (lf 127004935774371) (lf 127004935774371)) (node (lf 53331750412361) (lf 1144034160575987790) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958115) (lf 16845684774) (lf 1958115) (lf 1958115)) (node (lf 3359067) (lf 6789149499130388987926) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 7010555464011580047382) (lf 548869)) (node (lf 15503515811) (lf 1144039658134208517) (lf 15503515811) (lf 15503515811)) (node (lf 62128917192781) (lf 1117019159478976590) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859755) (lf 972874283179769904) (lf 1859755) (lf 1859755))) (node (node (lf 1384593) (lf 9060384773) (lf 1044957169676255258) (lf 1384593)) (node (lf 1466419) (lf 1080981565829988396) (lf 1466419) (lf 1466419)) (node (lf 135804653068439) (lf 9372063007504822370404) (lf 135804653068439) (lf 135804653068439)) (node (lf 2007251) (lf 122060555444316) (lf 2007251) (lf 2007251))) (node (node (lf 12013723795) (lf 981884780365135877) (lf 999913477492047908) (lf 12013723795)) (node (lf 1040447) (lf 1117012562409111604) (lf 1040447) (lf 1040447)) (node (lf 123709890977997) (lf 15234875406) (lf 123709890977997) (lf 123709890977997)) (node (lf 9187586568371679461560) (lf 14899314700) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1220749) (lf 117656670355540) (lf 8117540274411494113342) (lf 1220749)) (node (lf 15638012103) (lf 9150620988537844842550) (lf 15638012103) (lf 15638012103)) (node (lf 9003074083391570215076) (lf 16845586458) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375405) (lf 7969669061156398088212) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335431) (lf 3408231) (lf 7969876227838769135638) (lf 1335431)) (node (lf 11879653543) (lf 1144050653854679160) (lf 11879653543) (lf 11879653543)) (node (lf 8855446076609772716176) (lf 1026943867054456916) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16175177957) (lf 972878681226281016) (lf 16175177957) (lf 16175177957))) (node (node (lf 11476787339) (lf 126452763508780) (lf 7231916398394055458848) (lf 11476787339)) (node (lf 34638441930775) (lf 1117018059967332396) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526426865737) (lf 720652912837263372) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131093) (lf 7010402336126691033100) (lf 8121131093) (lf 8121131093))) (node (node (lf 118209782161559) (lf 1116992772206690358) (lf 7969885243834116915238) (lf 118209782161559)) (node (lf 1597507) (lf 918834384776822838) (lf 1597507) (lf 1597507)) (node (lf 53332555800657) (lf 1022401787874983958) (lf 53332555800657) (lf 53332555800657)) (node (lf 1720444884563640382) (lf 82472901722126) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1318945) (lf 131950455947348) (lf 14899773508) (lf 1318945)) (node (lf 1679437) (lf 1080976068271833164) (lf 1679437) (lf 1679437)) (node (lf 62129454243941) (lf 990879885596262432) (lf 62129454243941) (lf 62129454243941)) (node (lf 3227961) (lf 7674674278363839266836) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1613957) (lf 3408241) (lf 14899396630) (lf 1613957)) (node (lf 11068532859376786292772) (lf 981884780365135916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133264076869) (lf 9150566962934502342742) (lf 51133264076869) (lf 51133264076869)) (node (lf 2089199) (lf 1022425980218163268) (lf 2089199) (lf 2089199))) (node (node (lf 79174434898054) (lf 8926167092) (lf 7674728328156437577760) (lf 79174434898054)) (node (lf 135801968320663) (lf 1116992771199516724) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117012018962432152) (lf 972854491970469900) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523800663) (lf 999883789067042828) (lf 8523800663) (lf 8523800663))) (node (node (lf 5972959257) (lf 1008918475643289676) (lf 107763951239216) (lf 5972959257)) (node (lf 8412634141899923931268) (lf 1144014369366589494) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123709890896033) (lf 990874388038123542) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260681) (lf 999887087736193038) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 1080981567373705302) (lf 999920078051573848) (lf 12013838499)) (node (lf 114912724082829) (lf 8855446073854818779212) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388457) (lf 1022424878559035428) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260743) (lf 14899380244) (lf 3260743) (lf 3260743)))) (node (node (node (lf 335877) (lf 3219847) (lf 96767358402586) (lf 335877)) (node (lf 1071961176731369638) (lf 5637783596) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12618104419557713690646) (lf 9371972930014716657754) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1085498367650955440) (lf 16845946950) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805715085) (lf 136348368306228) (lf 120957017227296) (lf 10805715085)) (node (lf 12416639145) (lf 139646433083444) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675210) (lf 1022405085873045518) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66527500640313) (lf 7674638245168773726220) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14698111115) (lf 119855827861582) (lf 108863999754296) (lf 14698111115)) (node (lf 1035945575462789254) (lf 8265123229802647207990) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1859747) (lf 792718203456716826) (lf 1859747) (lf 1859747)) (node (lf 3408159) (lf 8117450176030667472910) (lf 3408159) (lf 3408159))) (node (node (lf 1026913085091496068) (lf 1144034160575987719) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707854109071898083468) (lf 126450682986574) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909387) (lf 1022421580158320678) (lf 909387) (lf 909387)) (node (lf 3490133) (lf 7231844335302459260950) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 548871) (lf 3375457) (lf 7674674279463350894614) (lf 548871)) (node (lf 1384489) (lf 1117019160351539302) (lf 1384489) (lf 1384489)) (node (lf 123709085556937) (lf 1144050653250650190) (lf 123709085556937) (lf 123709085556937)) (node (lf 9224444023323630321834) (lf 122057602654256) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1646761) (lf 100064484048940) (lf 6789140497428692369440) (lf 1646761)) (node (lf 12282388643) (lf 1026940568519524396) (lf 12282388643) (lf 12282388643)) (node (lf 9076798002144061571222) (lf 9372063014101892137072) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023635) (lf 14764761180) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 1008906378532012039) (lf 8560280132286187012132) (lf 7748434236364146507923)) (node (lf 2089151) (lf 1117015860944044084) (lf 2089151) (lf 2089151)) (node (lf 123160135155916) (lf 1022413882368851988) (lf 123160135155916) (lf 123160135155916)) (node (lf 2056411) (lf 5903624714399380570126) (lf 2056411) (lf 2056411))) (node (node (lf 2214813719) (lf 119855827861588) (lf 120959030493246) (lf 2214813719)) (node (lf 14564335817) (lf 9372062982216054931510) (lf 14564335817) (lf 14564335817)) (node (lf 108203214782563847118798886) (lf 1022408385615937568) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211569) (lf 999883789603913748) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3178857) (lf 7969885235038023893014) (lf 1597579)) (node (lf 12416524453) (lf 5637570604) (lf 12416524453) (lf 12416524453)) (node (lf 6107619411) (lf 1144037459110920276) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 1044936275599843384) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 139646432804869) (lf 8560081971703559094304) (lf 7453250302387237781643)) (node (lf 93696104730989123407855654) (lf 1117024657037197356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103972048137830297584074776) (lf 747674510601535500) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 958517) (lf 5903624713299868942348) (lf 958517) (lf 958517))) (node (node (lf 7896026202252887867526) (lf 1144014369970962486) (lf 120957419880486) (lf 7896026202252887867526)) (node (lf 13624729795) (lf 8265060179407863906358) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401323098192) (lf 1022407285433204758) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 1148555360443547838) (lf 7010456380421731205134) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1319065) (lf 136348502523988) (lf 118760544075846) (lf 1319065)) (node (lf 42336231399437) (lf 8265105227498765598796) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807456308923179341512744) (lf 10738229280) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391803) (lf 101165002326036) (lf 3391803) (lf 3391803)))) (node (node (node (lf 319495) (lf 3359091) (lf 7010483408616565243930) (lf 319495)) (node (lf 11879669903) (lf 1080963973643681836) (lf 11879669903) (lf 11879669903)) (node (lf 51132995510293) (lf 9371972927815693402198) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577312605488510992464) (lf 15235317828) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3288473615) (lf 123154228576308) (lf 107762877497376) (lf 3288473615)) (node (lf 9076626847213796245654) (lf 963882476215304244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51133398278171) (lf 124809469067276) (lf 51133398278171) (lf 51133398278171)) (node (lf 7986667575) (lf 6493974566855176880140) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416393367) (lf 1035940073407561804) (lf 8117504237917893689392) (lf 12416393367)) (node (lf 1630279) (lf 1026920777310175286) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764448) (lf 138003608682518) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195149) (lf 90169483231246) (lf 3195149) (lf 3195149))) (node (node (lf 8338730055520019054755) (lf 1144031961552699397) (lf 14899970140) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 9150611993433217990732) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803241) (lf 972867686110003236) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490125) (lf 6789095455934860443670) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598033) (lf 3441021) (lf 999903581216161818) (lf 598033)) (node (lf 1071961176328683662) (lf 136347495546924) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 119311441748119) (lf 9372026973210245202010) (lf 119311441748119) (lf 119311441748119)) (node (lf 958547) (lf 1044959922079203408) (lf 958547) (lf 958547))) (node (node (lf 14027071633) (lf 139646903238708) (lf 6789149506826970382372) (lf 14027071633)) (node (lf 136901614297241) (lf 125351037141044) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956382669815962) (lf 1022413881966198798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 13872496543862660726840) (lf 7674674273965792755724) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1319067) (lf 126452763508814) (lf 999917876880801848) (lf 1319067)) (node (lf 5436416071) (lf 9150566945342316298294) (lf 5436416071) (lf 5436416071)) (node (lf 107598678076773038304280612) (lf 891797395259047962) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244321) (lf 8117504219226196017166) (lf 3244321) (lf 3244321))) (node (node (lf 56628540153895) (lf 1035951068658057312) (lf 56628540153895) (lf 56628540153895)) (node (lf 12322920481182758551622) (lf 1080981565829988430) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 614443) (lf 1022431475763118118) (lf 614443) (lf 614443)) (node (lf 3473751) (lf 999887088273063958) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 286739) (lf 3514795) (lf 101165136543766) (lf 286739)) (node (lf 7046766631) (lf 1144040758250029158) (lf 7046766631) (lf 7046766631)) (node (lf 132505178579089) (lf 1117010363385823316) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584194637) (lf 15235153968) (lf 7584194637) (lf 7584194637))) (node (node (lf 1812045835) (lf 8926167084) (lf 999889287967440928) (lf 1812045835)) (node (lf 31339638464533) (lf 1144034160575987756) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 138001460781118) (lf 1777753) (lf 1777753)) (node (lf 2056371) (lf 1859806) (lf 2056371) (lf 2056371))) (node (node (lf 83418980840614172431630340) (lf 1026920777309929479) (lf 6789194543922755797030) (lf 83418980840614172431630340)) (node (lf 1564833) (lf 1117018059967332404) (lf 1564833) (lf 1564833)) (node (lf 140202699612375) (lf 1022435872601735188) (lf 140202699612375) (lf 140202699612375)) (node (lf 25502253148) (lf 6051207674188580175886) (lf 25502253148) (lf 25502253148))) (node (node (lf 4228128791) (lf 125351037140997) (lf 8117459212916736180292) (lf 4228128791)) (node (lf 6107537483) (lf 1035940071326990412) (lf 6107537483) (lf 6107537483)) (node (lf 131407143297191) (lf 1022418281220735008) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375413) (lf 8117288049742616723476) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 999913476552523798) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 125351036878892) (lf 15637881001) (lf 15637881001)) (node (lf 14698569923) (lf 1144039658134208596) (lf 14698569923) (lf 14698569923)) (node (lf 8523735143) (lf 16845832248) (lf 8523735143) (lf 8523735143))) (node (node (lf 9887797121270128132100) (lf 100059182432261) (lf 999900283083882528) (lf 9887797121270128132100)) (node (lf 105015777091751) (lf 100060793061428) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509721) (lf 828739303894351884) (lf 123709622509721) (lf 123709622509721)) (node (lf 16712114405) (lf 5903633720499123699724) (lf 16712114405) (lf 16712114405))) (node (node (lf 1677910037) (lf 112159112200268) (lf 8560118009296671146032) (lf 1677910037)) (node (lf 55531042086981) (lf 9371864823832450269238) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025212121) (lf 1022413882503069718) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195139) (lf 84671925010446) (lf 3195139) (lf 3195139))) (node (node (lf 1843361) (lf 139647037456468) (lf 127556637229126) (lf 1843361)) (node (lf 51132727140365) (lf 9371909871923351961676) (lf 51132727140365) (lf 51132727140365)) (node (lf 136904835916005) (lf 1022408385884373028) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522875) (lf 999907978860085268) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1368199) (lf 3506547) (lf 999887088541499418) (lf 1368199)) (node (lf 16040583345) (lf 112155823800364) (lf 16040583345) (lf 16040583345)) (node (lf 102762974708232082422267924) (lf 9150666042126304673878) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192074449) (lf 1022435875957178438) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5435957261) (lf 125351036878855) (lf 108862389141536) (lf 5435957261)) (node (lf 66524279136309) (lf 1117004865827602484) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765561280206010400794) (lf 15234859020) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16712130743) (lf 7305631306099873546252) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563877013) (lf 1117004865827602437) (lf 999920075367219248) (lf 14563877013)) (node (lf 56630151012419) (lf 1144014369366638646) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859683) (lf 15234940950) (lf 1859683) (lf 1859683)) (node (lf 3178773) (lf 96766553096206) (lf 3178773) (lf 3178773))) (node (node (lf 88253503491431971867082756) (lf 1026940568519524357) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130306960629957) (lf 9371981929517390020684) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150634525732254580904) (lf 1044925280483565604) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490127) (lf 8117261029244364079126) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1253511) (lf 3359103) (lf 107762474844186) (lf 1253511)) (node (lf 1369155862660448272) (lf 123151745450028) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 135804250415303) (lf 9371972933313251541088) (lf 135804250415303) (lf 135804250415303)) (node (lf 974899) (lf 990910671921840216) (lf 974899) (lf 974899))) (node (node (lf 1543675923) (lf 918834388602028086) (lf 96768029491236) (lf 1543675923)) (node (lf 172627486720042) (lf 139646433132596) (lf 172627486720042) (lf 172627486720042)) (node (lf 51133398294605) (lf 1022425976594284558) (lf 51133398294605) (lf 51133398294605)) (node (lf 136905775325369) (lf 107761535320076) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14832328853) (lf 136347495546885) (lf 14899675192) (lf 14832328853)) (node (lf 5973286981) (lf 8855446061760190873654) (lf 5973286981) (lf 5973286981)) (node (lf 134705812644037) (lf 1022435873004388378) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178789) (lf 999920073085517838) (lf 3178789) (lf 3178789))) (node (node (lf 10847144912192706764806) (lf 1144037459715145824) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 53331750412365) (lf 1035947767908483150) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056429) (lf 1044926379995193382) (lf 2056429) (lf 2056429)) (node (lf 3277145) (lf 7969732112650693017622) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1335429) (lf 3457381) (lf 8560145016600784257046) (lf 1335429)) (node (lf 3825606697) (lf 1144046255808168048) (lf 3825606697) (lf 3825606697)) (node (lf 1008921229187940496) (lf 1035947767908483156) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7315693613) (lf 1022424879901212728) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403029131) (lf 123154228576300) (lf 8560036935707285307424) (lf 10403029131)) (node (lf 11363716796102272647188) (lf 1117015860944044076) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106603545) (lf 675616916563476492) (lf 48934106603545) (lf 48934106603545)) (node (lf 9224480056518695862450) (lf 5534662810227242549260) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838675991) (lf 1080963975053443126) (lf 101166210285606) (lf 5838675991)) (node (lf 1515681) (lf 1144040757645852724) (lf 1515681) (lf 1515681)) (node (lf 139653010940122) (lf 9932922900) (lf 139653010940122) (lf 139653010940122)) (node (lf 210015244697710) (lf 7231799294908138962958) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 4228079631) (lf 126452763508820) (lf 8117540277710028996676) (lf 4228079631)) (node (lf 13758980235) (lf 981896874993287244) (lf 13758980235) (lf 13758980235)) (node (lf 8781695141208057757862) (lf 1022425977802244128) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408183) (lf 7969732111551181389844) (lf 3408183) (lf 3408183)))) (node (node (node (lf 565253) (lf 3506539) (lf 118757322850326) (lf 565253)) (node (lf 352291) (lf 918834384642424876) (lf 352291) (lf 352291)) (node (lf 48933972369477) (lf 1117024657037197396) (lf 48933972369477) (lf 48933972369477)) (node (lf 17114734831) (lf 1044959920871243838) (lf 17114734831) (lf 17114734831))) (node (node (lf 918813498284261508) (lf 112159112134708) (lf 8117423164328507850784) (lf 918813498284261508)) (node (lf 105015642841255) (lf 1008906378532012084) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930329) (lf 882782499422896140) (lf 136904298930329) (lf 136904298930329)) (node (lf 8121147495) (lf 999881590043754508) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214797333) (lf 963882476215304199) (lf 7305793455477668479024) (lf 2214797333)) (node (lf 125907571876035) (lf 1026920777310126134) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025179297) (lf 891795196235792406) (lf 123710025179297) (lf 123710025179297)) (node (lf 3383707) (lf 7010483402019495477262) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 1026938369496236039) (lf 999920077514702928) (lf 2617548835)) (node (lf 100344827939109294114947084) (lf 8855419052257054507084) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915977) (lf 1022418281489170468) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227973) (lf 999917874464882708) (lf 3227973) (lf 3227973)))) (node (node (node (lf 335879) (lf 3408249) (lf 90170288537626) (lf 335879)) (node (lf 12819161231) (lf 1026932871938015276) (lf 12819161231) (lf 12819161231)) (node (lf 48934106587207) (lf 8855446081551400173658) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085498367919587536) (lf 1044943972181237830) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9731956877) (lf 131948911951877) (lf 999917875270189088) (lf 9731956877)) (node (lf 11511025036863824265240) (lf 119852807864372) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 121510733373595) (lf 1022399588314824718) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781975) (lf 999887087601975308) (lf 16577781975) (lf 16577781975))) (node (node (lf 7969822190145161576596) (lf 1144026464598868044) (lf 999903583229427768) (lf 7969822190145161576596)) (node (lf 127008023044291) (lf 8486466144289054965814) (lf 127008023044291) (lf 127008023044291)) (node (lf 811043) (lf 738675007928172570) (lf 811043) (lf 811043)) (node (lf 3293461) (lf 7969849201842958352398) (lf 3293461) (lf 3293461))) (node (node (lf 88255274414894044227608580) (lf 1117012562409111557) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8117504253868195217548) (lf 117653516222542) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893027) (lf 792724800526483494) (lf 893027) (lf 893027)) (node (lf 3375445) (lf 6051252714582900473878) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1253509) (lf 3473791) (lf 114359544709146) (lf 1253509)) (node (lf 1974449) (lf 136347495596076) (lf 1974449) (lf 1974449)) (node (lf 122609976631447) (lf 9372063005305799114848) (lf 122609976631447) (lf 122609976631447)) (node (lf 13651122103079349665842) (lf 1044959922616074328) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10403094675) (lf 100064484294710) (lf 999903581887250468) (lf 10403094675)) (node (lf 1414164371210584090) (lf 1117010363385823284) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 6510321749) (lf 990869989991612430) (lf 6510321749) (lf 6510321749)) (node (lf 136904835801273) (lf 8117540246923703418892) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1319061) (lf 139646903238734) (lf 108864402407486) (lf 1319061)) (node (lf 7047159881) (lf 8855464076158700388406) (lf 7047159881) (lf 7047159881)) (node (lf 9003074085041039229124) (lf 1044919782925426714) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309861) (lf 127552879132686) (lf 3309861) (lf 3309861))) (node (node (lf 12282306727) (lf 1080989263955099748) (lf 12282306727) (lf 12282306727)) (node (lf 62128917192783) (lf 1026943867054456910) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056431) (lf 828759095103651888) (lf 2056431) (lf 2056431)) (node (lf 3391835) (lf 7305658333195195957270) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p32831 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49843a75329897e4c9e20d80908f43218c3d053258d66214e43188530cfd1e664368798a6471b2c23192790b194c863ec931f90ce1d3a98cc15b01db03b4048530f8bfe1984341868b2619490634585ff0d06173432f838f0e012766341868b24821c0c382930f0bfe4c644ec931584fe19926c3c35912d931766c3818f1ab127662e685cf0e1e1c344ec8e930a86147c74c49d98e1e4c5438784f909fe31744ec53198d061a2c9208705097e12ec98c5315a62a13d460e53198e1e1c3498c531d897e4c6e25d93198a323a624ecc9db13b2024298bc7df08a94c4e1469224a4834c4c37f8e850b721734987860b0bfe0c4c18f831d05e60bac7228db30cca4c5c749852918ba49041334c5d8e1e1c3420b841b17fe31dc5e2929718b94c5e2ff866503123a1469193170e1a30dc1828b4ea62f1134728804707960d323a3c747022a210c3ae526580e649943fb5315983a309c27d841317454c4e2ff9311863a19823bdc85b0ef54c3e34585ff0d06170c330930d863a1c0a985c0e501214c260ae8090a60f09fc1925305850a0a0c0485303847a0bea980c64104d54bfe09d814908c94bf68f192fb8d5a48ba97cc2fb0f6e136297bc43106620d8297ac4d30f6f1edc3dd8806a5e71c3436c86430e5948c6182923085671b3c15947ed90c61fb241dc63507f217c441d83eea5e3205c3eb52ef81e20242975c7bb0f6d47ce8f98a3a9057213441551f38c2247cc43c8869256a1c4a8f9c23d0f5a21dc9758b25060e47cc17b52ed860a49d2975c23d0bee17cc9748ac70dba4a82974c28d06060bda973c8770f5a4b96390867705ed4b8e43492e190f221dc38f52df860e1eba96ed21d10d14b6e328827104cd4b660b184d4a5af21b4408527b8ab649ea96ac6c50c6e1c7a969c6050d3213b2159c12305654b461ac858ca517205494552cf81c6031a966c38d01214b2e9328072a5931dbc3d3c85b0f4d20ee41d886d0fa14b1e3fc87ab901a1eaa962c42f08c94b0e0db854ea46b18cc91a52c18c661c7a95fc6410cc920f641e85f0a57b18fc39552bb8c82099a95cc6db0e554ade1ac91b4a56b1ab457a473b8e7621aa959c3f90ca91cfe39f88690e2548d640a923525154aa695487eca46b1ff438f873f0cd648d2958c8790ff94a2e26a84d30bce4a2a957c63b0e494ab631f8730a4631b24391481590ee21ec39f873b10d21ffc918473d8e7a2052955c10502654a8e24c8464898b188c951871e8983130404684c489271884388448d89261a3c24652a990c621f2388c711254f49fc952c6c50c6e1c822c8c55b0b211c6e356871aa54749fc38b52a186221cb294fc22b044a160241cc7fd1072134433c85f0a53b1cfc41c85f0a5371c6494cc5f110d221e441c48058e7a201294bc62109f64a56949871110d21cfc3fe887724194a4e1cc863b0cd619bc38f842309a14a4643687fea51f0e7c1cd80368847108c3ff528da4fa21f2945c6750e3d4a262b28567006d4a1e363871ea50b21c43e6c84d0f994a0e435886d108d4a0621684f709a149fe9368876a4fb218c414527b86b2164293cc82b109a1fba93bc5f11006213441e5275851a0bda939c151025549c62158462a4df1ff4936c87910d149ae322820ca4d303f408d526785c601cc3d4926590861d1a931c32b06c50796022822503c94986433876ca4bf10c4274525d8206040434f525b82561b8c09651d98dc2476292cc3830841495e348869d0915495623584730d3d42be92a90a3044642ba92ac21f044242e286ac04302aa0242241c595070e120a0f2c1c303c9433602c9254a18b431486a836d219943161b98379218949561978360a4a7475c1b3838107060f72241c0570905494602b82290121493e272860ea49b0e74307524b90ce1e3a241c20d006a0d9223ec48308fa1a7a924c3830849491e02c838701214916876864d21b91de64338778a47f015c91f5243844a015c0e1820ca483015c114923f841a007c0484001802a0024000807306b61d043e2c8650f8948f638686d1245948ee2078090a47348cc26a82f90ffa19c491bc73f246b21a438c52338f5a1ed439f873d10d22014918c4d309aa19bc917c5e10e3148b6323830f0e5948ae17882f3012148a636483090e4d489e1c88090a44b488c38c88690e7e1eb442782f70bda19fa911c5df0bc619fc17b922190a6218c3d8521f810a130a3e7c7cf0be21cf441f521d90f21eb290dc28f05ce07ec1655219851a1b2417f9217a3f61c82211c73b10f5107620e8089084547c62ac86b30c3e47c290ac4990a5d484e2b0857ea4231b8c34f520f8e1e0e74276520d8c760e6438f867509a1482e1c58700a413058c17f52078d5e481631187129557322c1838c8b1556480e434873f0f5a21dc900c7230e4a19dc8fbc5e905ed2aae55586af16352aae389862315551ebe8fb873f10d247b43d7873b23ff21ec8fec7230e4a19ac2ee8712a3db0be433891eca3f721ec8fcc86d0f5d47de3d6887723eb0be48f9c6770e4547c60ea8570a3df0fdc29751ed85f6178c38951eb871a17628f4c7fd0ffe1cfc39d886910f6479e38885dd0e3d479614682fca3c710b427c84d0a3c30cac1c086b70691477e0b182faa3bb21e443b51db8e7a22028ecc5630c8a082c2d151d7865e0da28eac6dd0e65174e1ca835907dd17462e8808f0ba5) (ReplayFast.packedGroup 6 0x1ffe183816305f219f417d85ef0cee17a4390887b10da1ffc26c456f8ab215ba2b8c5590ae14a9e02c92a6a3cb014c8f2527380aa49ca91bc70d246d4b3e02992ce99b3158c66c533b8c524cea97bc05925ed4ab638692aca57b1c3495e52b98e1a4ae292dc05524b549ae02b926aa53f158494f5269808649a2931c05924c54aae02a92aaa6b718ec943525f8e1e497a241c22b090548b6386922c841b015c106436580b20d921b4c05906d10d8e02c836286c301641b0436780b20d9a8ebc05923ad1cbe386872e8e5b1c3439647318e1a1cc2395c70d0e551cce3868732a3ab1c348ea44eb8e1e13aa274c70f09d113be38784ee89cf1c3c27344ed8e1e13b20e7c567039d0cce2b283328b47158c2d1412d80aa04b2097c055025d04ce02a81328263015409840c780a6031a05fc041017d046e021811a8257015409545818ac216022c2c5610b0916862b185a08b3f158c2cf459d8ac616722cdc5630b35078e02281e283d701140f541e7808a079a0f4c04503d10d1e0238346868b011c1a2434b808e0d2a1a4c04706910d36023834c8b0715842c145878ac2161a9a5c0532695235602288d49263189c49852d38e1e4b4a8f0c04723c1477e0b1923323bd21de43b887910d2293c9038ac4a6b3188459947358e6a00629abc18f05fd4d560c88f56815302a4307486b90da21ac38953539efe06448455351a2ba45543739138a69f0d942b283310d3d476e34f810f23b54d362198435006d476e3038605015e4a223ebc6370b1d1c9e31d83f10e4e476c3eb534b81ca4792953c32f06c5482e342868d0e01479605480c6a24b1adc2e18700a0ab187c0ea8246a0a3016424642ef872a0fdc1f842ed85de0bb27f3d125235115fe35b920b0afd1c2e865856b21291c2638486810e153e662aa8905897a24127a0c151029e1c12176c2ed0121245684b8f99052e42da46ac079004e079a445c05500ae0b4a3d6cf411fce066c8284787a0aa3fb40cd8f44899f1a5c4a785b9247a011c498888b0c464d4426788d5122a27e4504823d0d5e0c149a544cf80fa020403f894f0b72020c91f827f0c82169491e934d04ce08ec30691e5099e22e4182934e899f1aac2ac862303aa0a2c953856f0f0e0c1440e88791232218c3d6884f0d8a21bc17e867f0e320584267842909e213b448451e58d561564311892b11de284c14486cd03aa15bc3c3881d10f2218c3d6884f10de479433f871902c2133c21484f109da27929a6c6ab0c46253c2dc8641247a0c049a65351911609fc320894f0b72169491e804712620bac1858325036e4d449a9830714114d4e18386ab0ab2188c47789f503aa15bc40e886310de1c6427f89b2a6a3188c9a788d513f2282411e86af26954d3e31186ab269b08f495388ef11b64d2e31b926ca54f08f40ea828b1bba1e1a445c94f0b72011c49888a71146186c44586af247a22c43898307254d4b5e96b886aa693050493353478d0e11bc38253458ab220643cb856f0532169416a8702a6871aac30d855910321e5c4348571053e113c38c53418d564cfe30d8712a66f158c99b533d8a7206323c3c55910321e1c2b782470b4a09c4330478b909a1e2a99dc041008e104c1f353398732478a99bc5b90da6336299ac5b925cf18f4330526d8e2649b497347d5909a1f52997c01d003613940b4531d89ba05a239fc73f0f594496892858b23314c6e149869ea62b08f4976481f85321e7640f884d0f391e2640e88630f114c3e3018664a443488433f529b842237e2920d33500e548de31f872c9bbb21e43d682f699b318f42ce47fd8ffa21e4407852e93b31b5425a8700929f190413f8660926f0bac36b87029263158449848299052218c3e949318d6e170c2bf4839a52a224a34bc6970082011c98789d90e1a1824920865d10720f942788937126222c249bc61b0e1e24c44499295113520e62dc870f0e1a20e430e85a50ab21c3c38686ab1d0a24da498c041008a24c24a1c84d103d24c670c8ddd048a336241cc55912ba253c44889430c6e08f430d86ab126224dc1cc84f9246e20e2920c5ff262924de44b89371366267c4c5823d0c6e0e5c27d929a9d0b1aac733c61b1ca3156419b85030ada20744318e3790de1c626fec6370b191d1642d874500e5243640e886310dd1a5e4ec930f1ca21a5c2ff866524821c3c386868b0d060a14982922b263a1c12076d31901da1c12482c4bf012103b60ac80ec8d2f186c2dc85a50ab2014c02c86970dfe24146fe890c90a321b4428867e9bfb39d473383eb1a11243634a805500b21a2c24889651d0a1184733490580aa356234bc05700aa1c3c38686970d161a0c38282cf120a356448682a91c6d243602b8dfc920b125c497890d123623ec31b931b096a2414217835926454c6e497891109ea4a52728d30f24823944345868326361c1432e932f24551d1e3a38072a65b014c996524b8fea1d6643387589ca349044ec930f263603ac077841b082e39423a7c74f249609e2728c5691d0a36cc7288cd8a66b4c7c3a153338ede06b2728c70f069a143c7288e93088e0ee42948ba0a6374c6c20d8e990e1e1c3428f533189ea4cc298dc65d0b9e4c6c99793289773306c2818bb8a66313ec27c8ba0a6374c6c997c5ff00a6182c996c05704d14c6e387870d26360242995c27705c61e9e3d38790a4c3)) (q (ReplayFast.packedGroup 6 0x48f429153f182c613629f7c1b50aa94fb61cc86b10c36478c27c9384a76312f42df8700970b2e145a18515171a2db431d93b127d70c1c39253e9831e40829e0c17b01e54e2686e90d707d63d2a5c2c51f10ef0c9c2bfc30f25e5127e0839398864f2d0c24f83270afe21dc5c2938916c20d648da838527814ed62268fc6a713127c193857f10ee02345c2939b086212cc9da8b8d17164e2496a887b0e761a8c9ac84e70a9617e41c483830722484c3409322a7830e0c284854a893f2d0c5b68b85093e2db42bf8b8527364f045c6449f893e2d829dac32710ee12f42bf808d0daa4c8c1c181b70aa54b468e784ff16a50c9e2bf887725a20c9c5b6938927b218ac1a1839d0a16139c1ee868707224f82968cb4316ee15fc43b8b85064e2db49ec839d25a22d841ac91b5070a472c24c8b52a5a3023436a84b90862123c9b084ee864f2e145a1863916ee15fc43b836b011a156c48e892127b20e9c9688b6102621b2c1ac904727aa46d408f884f0b220e141c183690702085c8e591c3064e469c24c8401268f0ce43dc8072a5a315fc5c2939b171a2d4c96a84f310f64a449b5457fa68e15fc9da8b4325a22d4a9f3c84f0dd2205c42e52d1970a2d841ac8b8b16ee1afc96893e6a76b2d4c2bf8b8b271a2e345bb93b517094dce40e85a50dd115fe5c28b7726e62d843658877168614841ac86d10afe2d4c9f3c49909fe1ab421584630e324f9639d87eaa6e721dc5c286d516a61ab42bf84ff0e3221a495891dd26e64b545c6457f8c22186c5bf85c90afd4f8e0db8554a7c318ac1a19212a7bf0c1c145872110a221ea9eec80510814d9e19b9366a76f1cec42f5399829e04aa43bd3b727324edc5c2939b10ed4f665998b77168610741fb91c2a76f4edc9a3cb85268e2d849ec8876a7b706ec91553d98a262db424f8b42a68f2e1428a934717194ede5c293b710ef2e3443b92d4a7af481c52753b7a7ae48f49db53d796ee145c5b684f516860e649eb886925624b629ebcac50d5e1c5224fc91d1242127c5a953d5873210bc413882d25224bc43f884d907e6066c234449f86b218e41cc842f0d96156c35691e3100620043ea882b0fda214c1f983ef109e164423180c306fa085c0e0849f0e861e140f853d3885e125c2318b530fd64f4694891e2a79f09ac136824104194f36217849d23c64f2e23187ed10014f263ca8742a78f0a2c17c53c5a1da438437390baa7871d0c3ca82769bfb18746fe536789ee4d9c43053c1a5aa4ec643d929127614efe3118718a77b14342aa53bb860e1c829dcc223042a1f5a9dbcb6116ee2e2c2508b8516860d9c1ac84c1235d4bf6948873b25f94ed696a887b27671cec3539280a4331b5404584bb0e124864382535989e2141c9ac8718a7630e649d7d1e316a54d1e96a887b25224d1c5a953ad814a4b3a9d5c0a5018d4ea632393a78da21caa9d2c73b0e314e86365887f274221f29d1c27d04f602429d0c82b0fda209423185a5273f125c384539d90e61c629cdc64725714e665a18b8516c20d9c95b5397861e4e5632387309043058c84047e78ada114c3f38820a72714049c8c6210e314e3e3569280a71b1b6c916538ba4de1c522e9c3f70ba54e265c58b8516fe17442d491d2a70f1a8c9bec62109f64df49c2d26f0e314e0e3ea8802a7030644299537f8e7a14ba90ac4ff24294df621784fb26f70e5c26853798a0e139a9bbd089031e411a9bacf4b032e3c9a9b9c51716864dac5b65371843e499a9b7c22d03d54db611a85d4a6d710b49b4c39909a14d9e22993658fc620029b1c03302554d86082812aa6bf1a8c389535d8d4e129437453478a222d0c99c8b6ca68b1d0c3ca8278a65318842808710a6471234245843502554b463118a4ea543144421884e6a50313fc38a5253846a486635b85d4a3bf1ac46fec3370ad921e625086e890db08b40f14867846a1762432c32b06c9218e24e86e890c30e5c940485b8d664d1241dc3951075216611e91de90af156c991485588324ca22bfc5610afd213e36592d0909b0164929484b860a48622e9c6390ba51f5e2ad87d690871a3c9a348338e1a4a82412c55b1bf915b62ac856c822700ec089458d8ab616320eec03d03b9076601e81d883b700f40ed41d7807a075a19dc03f06750ce601f8338867b00fc19e40b7807202da059c039016502d601c80b4817300e405c4125809a049208bc03b022d07ce02781f283eb013c0fa41f1809e07c208cc03b0231077e01e81de83ef013c0fb4115807604521aec05106b90d6e028835a8b1f156c2c747e190da1f8240dc86d10351d2e43c874a902f21e441247e990f21fa23e0c8430f811e0e42187828efb210c3be475390861d4a3edc84310651e4e42187928f8f210c3ed47bf90861f1a3ddc85b0f7d1d6e42d875a8f1b1eec3c647f1902e1fc23f3c8170fcd1da640b8768907b213441e4837909a212a40ec86310c11e6e431879a8fc7218c3f147c390c620723dcc7b90f8520d63dc88368ff71ee43fd47dd8f721f723e5c7b90f95203640688348f2b20343ca4785901a1e123bfc80d0efd1cde43387368f7b219c3de473590ca1cd23c0c8650f0119fe42c867e9083215c33f483f90aa19fa3a5c84f0cfd17c642085f08e9320fc2f840738e9601ca3a1c74900e51d063a180728e731d0403940198e72006239bc7370031) (ReplayFast.packedGroup 6 0xfdc5d948418ab62102a2dc6a30e29505e2159416a8b31ab49df54578d9e048c2325455893214c2a29c6bd0e455146a288c15094a315aa28c4a1093230faa27c20b05a551363108716a897041409644d18cea179c268544985120ac2a23c1230561511635e942ca887201c40292eb110247d2a20c1d50d6615ba8fac30723e950fe36e8647106550f635f8852a877178c38c543981a602e2a1bc16305f950d60ea829894c7188453154338c36188c5525431885a134aa17c3370ae1502e1468303281550b638c927f0e4550ae36f869ea85317ac26854278d5e4efaa12c7e10fd5508e368872ea843027401b541f8c8e1caaa0ec6d30b45506e36f85a2a83318ec91454178246505624e8464a827127422954118d9e1b0c62b540f82460d642344c518d9a1b3c628540d829604aaa05c807100a4bac44092090bd248a2531c62314c550263648830a80f156c3668852a803205439143d787ae183a9ecc303051a058c17f85ef25b14ebe11e92e8a74b063c0c99018a6f31a8c3568c3ea6e31d2c4345359811e022c26552ff9082119297dc1230d9e4a8e21592a2a5c71a8c9c952c582461b3c96252d1851a0be2940d23305f149ae0a881308f4f1e9c13c51df810a109a81ec6ad0e293dce81e81951ee545c60a6812a966718ec95783f716660bba8abc7590e8138de04284ca96c318ac1a44b43847a0a2c17e4b33833214ca490c39d0a1613b248fd2d70a610a563f1881d10a6115414a86ec893f1af435192e283fb4e9443d41218c361aac38c411f823e4a040fe812116da2d4c34383551666140c193c509239d048619381fd27ae2e3408f91df093d047e5a9811f1716247c5b6832703fa4a045a186a327ae2e3435e863b0e3e21fc43e887b0faa1f8c3f6881d0e764d648e7850316660d542188b6102424bfa48fc32703fa4f5c5c6811f093f2e2c35e849f168520c621692fa893f0c9c0fe93d7171a18ec1cc871f10f64a449d7411f8dca047a1aac39d26f1047e1938b8b0da64a049d881fd1246247c5a9811f09e2140c59981b70aa2153c20a890524561704381411f97160d545b683270da64a049d881fd1246247c08f870527b60d46284854e823f2d4c356832703fa4f5c5c6856325022e2c369835516da127c5b086c72762125c25f8131023e2ccc3108e3708561f8c3f6845324d60cdc5bf411fa5022e2c25f8b43064e1b4c0fe8923123a248448f839d0a0e139c82092f7023e46c41a886452746166c8ab85c10dfe24148b880c926e11fa63698830893f1c3c21884b50d3e123c24f870486ab0c9c94081fd16862d4c9eb8b8d09f24dac4018805128621cc3f484b516c21b1c1aa8b7f0c361c6a3f4c6d32762248c48f87010e0a1fa49ed922b166610542a95281a5022ddc0fe93d90a164b42949c6ad0d8e12648f38530a5030c9c0fe928116d91fa62db87e90c3a2dfa940cb7727ae2e345a18b53073210b427984d1252620144399280a7ff1a7c9fec32d06894f5e36c86430e55477e35b8b5316fe13e48ef52e3a3d213442f085e725c61c6297dc6ad09f24bf48f484d110f64bea9e9c1930a614aa69548464a3cf2044407873b23ba479a99fd1dd09a24bee2f3871ea3bf1ac4216861b0e3221a49588b8582c6134a3f4c5a50b6e477c5bf47e5866e1874358842b08a61f943ef89430fd215b423188778b4a0d3c2cd48318b6e4eea1aac4f90da610bc2db93bb24d61c041a787eb27a61cec97d41fd864e2d0c5c28877171a07f42c4835516ee14443508b6126b621f440e87ed0d8e1a0431d8b53085620c45c5849d0dd2118c2d2834f277520c65b08b5308561b1c35086b7158a2dfc2ac93de86ab0d545a943fda8061c7a1aac6a10c76247449084ff06aa2e2c35e871f10fa21ec440881d0e761cf438c861b07f90d5627f86a10d6e2dfc30d93fe83fb2e149fe8b4310ee2e3431d81fd17161af438f887b0e7621f440e87ed0fc621fc3ea83270d460d5441852ff8e761a8c418d33f16fd0d565c5851116c22d0c5a981218ad21a8c2c4891d1242127421586e90dda118c232837325fe088c1aa81210b5e20c440687590f7a1d0c06193d716660e541fd83f0a7af15a41d3833b08ae4f5c08953fd968621dc5c681fd17160c9c5bb863b0d7a1c7c440873d10fa20742c493fd280150160b092dea7fb2474490856916a60ff635184a509fe1ba4298852f0dda06a40d583fd04461d0c40685ae83fb07f41938b4310ee2e345bb852127fa5006a008b52a80749fc389540196fe1aac30d863b09fe4ffe38c93eb90d247749f553fd8da616dc3808471277719142cd5029838e078a0fec877171a2e142888b610d8e2d0c31d81fd27751386072826a83fb2e142888b6116a610ac35683270da64ec443b8b8d0d8e1c3c2b18923123e21f43f187ed24d62dfc2ac8853050e1a7c26d84370872138497b8349026607f459983370a06114c8148461232d07f636993b1036e07f43828555082a48aa0fec6d3097e14f41ef83dd017602f42f98037012207f42d1526b8da616dc3808703092e0bc4231834f0b3616842f9926b038616029fdc28b27e54fe61958360a7ef14049c993f587ee4dfe9bf8872a7e71c4c96e82f8970b0c9c5c285230c861b645b68b6116860e649f98b8b26e62d4a420c7f110814dce35186c1279a12748f1834f10024dcc2cd53f3970a))) (q (q (ReplayFast.packedGroup 6 0x342a6cdc56b1b3555ae028804d1a8155a606c9344aacf1a3434c85630aca0d8c24855659d3a3a0c3738e34aac70e4c2eb5561aac214b42958e78aac339ac2948e68aabf17bc26b555d8ac2159c11881e68fcf187419b87e6aab7393c2268e82aab3366c2268da4aaaf15842b28348aaab20343a155539d0639cc2968db0aaa30f2caa7c389068d55361548d2aaa97169caa4cdd91a3a0a5c71855478ac2158c03d80790ba95516106826687a703ac1e953c9a79209d2aa0c0eb083d537e2e6865ea69f1acc2b58298a58f365c6c582971a19499672e8e7b08c23532921c5610ac64786046808b0ba9280e0788424935b059c0b280369337042c0b44331809a0cc479348e9a4ca12aa2bec2e3258e12b2244c5f30bf609aa241c15108f204ba198c04f1ea2120c15d8f5b066201447b692691e2215f47ba815108f20e1426391e10d6e1be47b481e509123dfa2bed2691e22013c7a8848305763d6c19880511eda23a42268f69070215f2474c04f1ea2232414b8f4f03ca15e435b8f7f0dce26b22bed2691e220cc40288f6d23c20cac2cc85770afa3dfa46bc0ef083d16661958348890701447b68a030905165e3e087f68907120c0468130890716647ba80511eda013c7a884831efe165c097814b029e3c447ad87090dce26b422693f91ed1165e19880511eda00cc01880fd06ca3c442cb857d8662013c7a894df1eb61b9c4d688e9089a0a5c7b48f4f0afa0d222cbc0511eda013c7a885970d02478435b95411ed23d3c226856b133516660288f6d009e3d442418f7f066205441c2812f098e03f48f086fd0d6e3c447b48f5b03ca12267a782970ad6235a198c04f1ea201447b68d091a0e0cc40a88479070a131c244812f006653942cc83648913015416382c305761c0c2ca934e89031204244869e86630cc40288f6d140712147be4331809e3d440288f6d066216641058d071a1226fea72813286633dd40278f5100a23db46848d0710ca3da4aa283312486120c7a785851efe15ac4cd89bf093a280a198c2c705861a7c1988368aa8b551c2419545029e1c22aa3c2c705761c12aa2c12f090600c438494a38452083292dd25b294604aa934c14b24d1550e0e181e2aa83079c0f282310b3954fe2c38231242553ee35294faaa7b0e7428384eaaa77199c1918708aa7348ac04885cf0e114b86364872090bb4b8442e5537873a139aa9ac03103cd54ce36b82ccaa6354c438484bd097e19a698286678cd217cc3335531883614f420c922b0e1154be31484130cbd213e2ad884eaa5b49bc26b552b8e3249bc9b447fd8ffa4da2a94c719276e1ba29c0c3ff073218d430a84f50e3221c443488730faa4ac439e83f127021352a93c8050c2a4e72399c5170e65545ea8b864ea7cf18d42ad85ab27cd54960a78130902f205c434552390e220dc32755218862122a999c74526654ed68d393b52395547e0b18fdcaa3b144492f551b8a220d52a8cc0d504ea02cc98f878ea3ef47dc39044418f362074429829b08821bb2a8bc81d1091545636f859aaa2716d431e865eaa2318fc95c550f896a1c12a86c9431005542e289872aaa1308c40f55507871a0d32a82c6710cd619bc35087a10fda0ac423282d5092e1c12a81c35910ad540611e82f6a9ff16941388650a9fb05843d754fb8b5a15b2a7cc62b07ba0f9490980eb0b96172404854f78d5e1c4aa7ac58b23a153ce21889208e3713fc38d54eda9da0544096927308de0b04a7554efa9de13fc27a8a74a9e3173c2678090a9df29dc27c8a8ca9db041c08494eb8df21bcc34f54e9852e075aa73c12f29cb0424083869ea83b191413343e78baa50742ed43df87ce17e41ef54e382260b7c3d5875e8ec30db419481150ec20ce2a70c0090169537e0a7822905760bd2a0dc4c10996022ca0d85d8a9bb15cc1e683468b27164c1b154db8bf618341f154d98cb2195c30754b7871a18a4a5b54d78dfe530ca6ac6270bad534e2a186648ecb1f2c3b254d180a2013481954cf8c861ccaa66c52d23950f4e1e98426a99703ac21254c9870e0d9a539c5f30c020f8a3dcc7b9094a128453947b994fe126454447618f721d82a63c64d23a55316047808708490cee2d3833aa9871bfc2ec54c186e61d12a5fc2a10246518c81f42d18dc21914105859c85930b4434882c8a97b0f3c07594bb805e02faa5cc82b107d52de2b98346a96b037ca4254b38af60d22a58c10b0d3d11de01280e501224fe49318645040211dc2ce54af81ee0452a56c543098552ae2bc81e6a9530a840fa54a788f24fe2a52c45d09850af615e82b50d3d528e161869e8eff07643aac77f0ea952862bd81e6a93f12141b0549d8eb20452a4dc011016952663bf875ea92f0aa40df81f4a92b027406f80c6a9271a6c34682cea92319cc33d948f8e4252368fd82f6a91708b40f35489845e079aa43c6d70595500627a9400a59b011c9665485813a02faa41c6b10d661a9457a54818e962172a3fc37b1cdd37c672b8df10b1639faa3ec44b022951ee285851ca8f30ae409854778e8620342d95475885e10ac61254738c461ab43895471a8e22c9435a8c42a8e31a9c3548af6a8df4edc38a486587022192a36c1bf03ad51ae90993e110c951a6023804107c1519e364942ca8cb188c38b5463829a04c23b1c1130eb21d8aa30c19b1e7d517e1449406a8bb) (ReplayFast.packedGroup 6 0x5a2e01780c6ad130814132443b805e10ea94fd29f0b0247ac2c3560b8d4e582aa9fc5872a7e078a422d29d10895a1e1818b56ad0b082cb3382d3059600ccb41c14f02595a0610586e105a20b2c2d282d50dd553fe322826729fe1672b3fc28d02c610bc91092d0acfb14549cd567b848208140e7567985a247641c390cda5ee4334276456f8c361aac2b756778a1213aeb3889ad09d213ac21c9675874600dab39c209039d59c621b83a109cd59be2b189a3251148ee20a923aacdb1c4c96e92e8acd71b4439652db8c8a0b4410585a525b559a6a018ddd90d217a46ee467582c61c9439185e90bce19d497c5667a3b2578416856618d6616b4b30551b8862546ab32c78d10e9598e38485490ccd500ea018720a64f1064993550185165402ac4c5ad2b11598616b86c30dd556e609f95b88afb05242be541b8726506aa78c5cd29e153e635b94f888ef007423b40ad8c1202b20fec61503f9595e30a96568b2f0ddc2cb47f582861fd2adfc36d2b7d02de10880b6ab4b085cad2400780a2001aa71c14129c54f9e36593e6a79b1b049e6483b8c2e20ea90bc6c9242d58f60a4963cac0f1af4b03546b8c5651aaa48c5e52921505e3679416a6cf1ac49b35219811a4862970c63325c156ce0a095b2a9d3086ca7454d78726535aa61c23729854ec636993b0a5fb13e497e565f8716131aa50c231294153761c894dca95708c4a5543d581be0f52ae5c14b2b9556ee29e95baa9670e34a5955ed845657b246bc54911ad51b6108946ca9f7184ca7d565d82aa046a2c9c3870b25213e31c884eaa27189ca89549f8706527aa3cc14f28f14ee636293b894c7185453154338c2a50ca3ebc6c50fad209636288248663012c198459987021662b2dc38b2aad533e36c94ceacb30e0c95346978bee1a5a931c38124c5485e182921725d902b6a5880ad02d13d660ca8f5883fb07f49705657a8064b82925c1432495595636892bcaca70e7428584eaaca3188c53b564f8f6e0bf2a47c5dd0bc6523ab26c5c30d6e24dab25c6e10b4559261c984caac8f1a3c276530984664c22b22c6450b3d52eea5d8346abf70d14afd8348ac870dec06e8738ac830e3c263563f87060d9ab1ec6e705c5168636f85a0ac77013409e8744ac731adc2c0563784860984054563581ca4eaaa3ec0f9028651f23ddc1490e890ce601f87bb0e8a003c19c5261a4c206b2b19c029069158c62bd9508ac5f1e4c3b8562d8daa1252913c235244d58ae05680ab0c1d58a60778426ac4f00d40f355978656565ab12c0e5083d588e314860e8b2f165c19c56218db648da1dec3950779587e343868f0e09210e24686d51086122a136c38306c50996136860304c958762db82d0ac372dec8ec8c7aac3313ac27684310a41585e2dc8708ac1f2d841f141a5ac1e0692b0ac0e12755584eacf944b09d95846218851709cd583e3b48880ac1b1a24166560b8d9612749f356098c2a53dab03c6a307f958161ac85a910ad52be09b94aeac07053c15c812aac031fdc25755ffa63e575aa58c10d296157f604a80cb016957ee3158580abf300fc1ba92caabef1bdc37e925cabeb014499955f38c921072a4ec0332939576604b80d724825762af8c02b018d57be07280c6a93b11e41b04765824a1d941ae47f5895a52743fa45978b2e12aaaf6c595041957ae2ca838706c557a61c68348abcf0e0c1b055e582ba1bfcaf1c393098d57861c38360abbf0cac1c08344abbb0e2c26155dba87e191c97994a304cd576606b83b50169575e04b80b4abab08dc04855d381c2031aae8c5c30c4e1982ae7d4e5025957361c28360ab9703f409652478462491aa60c0512981572600e80250121571e0e38292ab8b006c0118090ab870ee405a55c1a9ca56aa46bc38f11ad56fe0288329268d028e11b85d681430284051860eab7b11d499855bb871e054423a84c2ab7300ec0d6876d0ede1d643a2800b022952ce2bd8346a90b0e34a594225844a550a3a3c03b0e8d4cc60a8944a87ab0f54a424bb9a6622ee427f8501173d56de12782590c1d56d62278760878f03ac1e380a3017d02de05b875528d956ce07c8297022556c6045808d0b2a1762ad7c3870b2a4a9aad6c57903c956ae0a88475025956a602795a78e861eac16f55a5809e0dcc2c587432b471e140fa55a181f2050c225924b822a492c255559f88fe0424096559d820a49ca90fc089243d076e10881bf03b51efe11b822f0b01001e3df92cb000e0d6aacdc425083e566631483e4a7f30e049fc522781e2489aacbc38907960d12acac4611aa5206e40d8826ab27029494455919aee14b46b9558f80aa015ca4947fd885a1ff2ac6c52d1c51562e68681431b4956262d58c30aaeb158cac49575066e2f645eac5a717a956262d685a917a60cdc61c55878ac2158c5898b170b562c5294dd57f25363762ac2c147027e345aac1c0d3012e02caac0c5610ace522aab8c15709952c76ab88b1caaff087410b8db6aafb034c06d8cc4aaf70f641a54e139cde14b473f4df9aaf6384c1098df8aaf7088410b8de09cf739b42968e7aaaf3345c2968d14aaef20f43d982fcaaeb15842b18c3f187730d42d38c3aaae72ea45d285a9174555c62d38b20aadf15842b3948898f355bc63985ad18f155be2d485ab18e955b690e87969c3f389470f83b5197135866b58d61052e)) (q (ReplayFast.packedGroup 6 0x5e64bd286c32f422a32bd2d7a327165e6452457a3851a4e2c1458abeaabf557c17f57a1885a1a9c27c9224af3f1b0c3539792af3b4c7c05c542990de21a442992b128515e6ebcc8a8ca9f71a9c2d694faaf3308f4a3992dd05ed5cceb998b7aaf2f2ddc5c2c6150e3221a4958842d17095e5611e96af872a5ababc9c303051a10b40b1979109b217ae2f785eb24424822bc8c303051a058cb5f578f8d7a4b02943c633250d5206353842b29015e362b185d11d391e263c49054af170a2c14f578984e20b54192479d83aa51043ce829eaadb0a2c11e81d505fa55b414f5787860e540295fc27f257d179618397872a0217949105787860e5c2443d8720a62f1a9c215849d0e964c5abc2c60d04d55e0e90e8818af031ccc3009610aeff16d4330577d83aa4d0abbdd73d28b15de617481af06495dde36e851b0e5d5dd613f8264a88710b4a21538b86164e2abb9c50b2a6d5dc63139212aedf0814165561b8d3a5b5c1d084eea717586c9c586bd0d4e5db4183849d0dca4e2c260943f0a424622bb6d66915f55dae29084eaaed30d041995675ace259d4273576782ce0e8c27757658c761c7a9c5d7672716586c35383070d7a5d94310942caecf4e2cb0d86a70a065d9635e966908622b4c18394fda9fa2482b0dd43f2ece1a9cbb2943f16221c5443887d5128621a49c58aa1243a0a2c21882a1047a188ca8082fd02c2067c4908c0317920e54b6d8c7b2c360b441a785a507e6510431a8c772e2631f2b6dc55b2db55d96a1f97652ecf312c588828b2ed221bcbb3576988561a9c40e96c710c65b4463d5765a87e140c5e49765271610c4490816116220a2c17e92eb10ea5d9e9038aa0aecb08f455057638c6e1642b69c4f9288613e40b196d3162148be948873b245e5a3ab69c28b0e2a21a4958921d2da65a3a9c5d43f0d4e5d8c27c938aaec7318458186bd2cd30c1c145948f2cd253da9c5c16327165bfabb0c46310015d7e231886e98e716b4639575d873a5842231c6c1093a10ac3f6881d08c621dc431575ba9ee51cc51a5759903a1a9c35f85ab287a10f437453cd86b24f32babc28b26e253dabaad2b126715d4e93796feaea3146c188574fa43a50daba6c6dd061a48daba1d74315a55d2e2819224ae93140c9c857478a2e0c42b6bc28f2dad5d16b08860125715d0e58683f915c15d0628b9510ae7f08f4b36573da5ba4c0ab9dc4e702fa13bab9cc4310a2e13ba852c4410f611cce36d87329ea7429480381951ea5510e0b1944309a55cde7e291c9089a4692b84d1f92e1110e6969843909d933663708cd8a923438481f818f210147de31986152805108e21193688cff524433f885325d621f48fb54918bda5242b9ac6332c0d5cce35e8830ae631a1c24a572f891e12342198362ae5b0e742859610ae571b6c28b872eae5343847ba8195207d5c9e24e8a82a573145c95c5709ae122142b71c39d0a1624849698439886e10e4b71860eae4b020c023804100fa566ca3450bf9ec2406c0ca90beae470e241a657218c422f12b55c3ff0c6a5aaab67d64907265b3ab8fc4f326d55206360948110c55c761c5834c8f9f1f3c1de571b808e01142c35367885a4d9ab8cc439124150562159414ae2f0e741f157158dd2111c2b64435825210d408757138b6a0b42a1ec55b2879120602c934d0902043ab88c50309f22f0ab5bc3e32d6e0f92b87c6050d3d5bd614686ad2de95c36356970b88565b1ab84c5ed0cf60bdab7ac42b2de95c1e1fa854cae0b00b4b3dc28f2cf608140e286012d195c0e10394feae030104021818cadff13e4a18568f89f25a3ab7ec6b72a7d5bee19b83bca88f1b3ca2356f98da6166ab7bc19b1eed5bd63679224ade707cc3c18770a9f71ba421f94faada31694168564380ae01642d141c183825b44b2156ad8c625ab2989c6c326255bc622096ef90de1c52b5cc42d2d711106361828908814c86990840aaddb18c42d586bf0b1d548636d9520878700fc01c83c2add700ec01f8458add316ac35f86eaadcf18d432856c78ab65b1ab72c78500314c6e019803526355b8e1218241006d5b8630f856cadbf10c434f56dd8a225482b6dc63925395b6601a83412a7d5b5e148803690c71a9c43144d789ae5b562f782faad371a9cb4d54138856504ab66c6352d995b4e2f782fcada31e040f851b986920f7a77fc20b05953bbe8dc83b51dfd218e36088629ddb3bbc1d98eecad9f022c2ed56cd87f2193ab65d4b503195b263d884d70bd6214ab63c6cb10a55b160f682d505955b0e32186d90b395b0607f811aad7f2004403885325d617b417f44418d4e1102b5ed3ab03195aa61c5834489ef13dcb5456bb86b24f5442756b98732135a8eac241040e073a21dc43b02d10c46323831123a950563609414ad6f103c1a456b5806605a2b59d4b102d14936314924c9eab42ac7aa819520110f061ca83c0ad6303a405f56af8c4a20f285bc1052c053d6685b8f5920254ace31a92b2ad5b16ac32856ab906e1952b54c42d072e135ab53c5f32d4b18041ee56a387160d22b50c5b72d3f1b4c2ce569d831e42aa2c0c6b70b6e1fa42c0858507020cac3158344ad371b0424e86ecad33055c08d56978b5a5a42b4ac05906be00dab49c15102595076105941ca89f1b84a2756918b56320ab47c42d09ad5a3613392cf04dd495e92b92730929) (q (ReplayFast.packedGroup 6 0x3e417f53178d864c5c353828d2cae214c43793912fd1595e35386c3051a4c5c1939157093a2edcba4886f10d2214ca6bd21d2fc54c5e9ab83270d4e1b0c372828d2dde5f6c98b85250982595c28594d6acaf1a9ca3786a722ae5f8458454d79cee595a98bc3270d861b941468493082614340db91c923823a3c87394d7098e036ca409317027e05740a881ad06fa00ec8ba90430ede0b640268744afb7455c19393572fb65bbe24b84a509264f8e209850d27c54d5e8ab83272dde10ac9ab884b094a5f6e353976ba8de2c02b77c6e5064e4d5c260884b0d4e1b0c146976b10a65bbabb5c4a51d014d5e19386a722ae4d5cbed886f10d24874bb586a70d860a3442997e38bda4ba217fc30305fd4d5e0db97e30a120c9c353915705424f949ab976b8856316430a976b15154d5e35386c3051a1c54437886910a648742f68da71a8e0a341819356afc71a9c8ab83272fbe5f8c624849d2fc95f7e216842b18912126bef8120864f2124193939b8a2e4e6abf6c6392f290c9e19397ed2fe313fc42557ed90920c9c8ab951b0a06110456c4327afda21242888326afdf0cdcbcf57ed909612943539157051a51bc51e83032f315fae311976aafd3455ca378ad8afcf111c7da57df8b525fa271bc0891c6d1f3e1ca87ceaf3f0fdc1de5759810a1082a8bc6310b56545a56fc63507fe193a424d7df0db62124548c30f246d2126bef979f0db60a3456f84f109fe124c28a81b727ae1cac39785510c5e0c041fa97991526185454885ab2eb221243274adfaf3e1a9cbf3884b094a51bcbf586150e3221cc39e852f07fe2b7abf5c6a72fce212c252946f2f3e2c12bf4d3b726b95f9eb3e97deaa2f545c9ae57e5961251be36182d728de1bb2befd79f22ae5f7abf1c6a72fc31b0caaf57dfafbe51cc54b57df90d248749d78a96aabf0c0caaf53138d4e0c0c98957dda43a0bf2bedc719272218545ed55118a2a5442959c61725655f661bf88e8afaf306c2508c10afab0cac1a357d3883a4612be8c3ff0ca95f3e20386170ca95f36319864ead5f18ecb5754a1a3ce14ba0e1c1c329415f2e2099512af9318041f2576d8d4a0a3416b81d52a025db43d857c7847a186441e4b9587fe101c5ca57c5880e2b2ab52c4c729af18a4209839307165a94a97442388465eea3ffc23729ad19d63ff91fb0ce95f0e2788554af83104cbd757bf8c8209a28abc6c32f7d045e8ab8116af7f1a8cbd257bd8c762b8abddc63b0e415ee60ab818caf4b0a34182948f0e265e94a0157b7af5a05742a757b58bf2180433057b38dbe19142ce57b1810e021417a57af8c524afabd6c54f2c821542bd4c4130ccd167e31e859eaf4f14342098550ae0f1ba432784972e0d4e2e05d839f07c54a3e315928f271600daa7dc14b025d4e2e1a083dc8927124c187938b10962dec35e8b7b2f5221a48ee97651679512616b9448a14b2074353855929f5110616b84410bc6177c85292e8a807523ca0157a590d217a490e92eca9f753ec429542b8ac650aaa8ac6452a295e6e31e86df0b6a166ab64c39d0a165862b10c0252c41557e14681632f225b24aaf5797ae4e0bdabb5d3af2e4f4b7438c57258c7a5c9a425d79f051a124c42583012f355c663008268acaf21443f5941688831a9c16b94f72cda21bc2f684409097212c361849306021a9cb2b830f2f2d595ea909669161954863199656a7cb04cc95597189097124c36186a710960c3c24983012f4e5e5cb9286c30d4e59a4bb593e52a415db63cd8298aed71b0c35394172ed9212e180884b2f4a5d2443491dd2ed65d04bcb576baeca5eb2b92c39d0a165dacb08c6292e49212e314850b073a0c04bd3870f0862584449097972f5a5c940b0816502ce190431d928910964932bcbd79715415eb6bcb8a68aed718a4320870f2ed65b8abd3d79711415dae0b381650c821c3c944924d04825daabd2ca5d2f2f0a34bcc5695ad2a168abaad75510d15cce30a8718ac4301dc08d5605846643529b8c55926e20482a90d74915a550ae218942aa79b16a430f879ca42f08f490b4877872a193c43b83ee89274e2c35384932a425814b998b6709f25e5c9c58b6725e658845ba8b5b167a0e649e657338606124ab02d52127160c0cb998b66aa434e2cbd297a706062d6c215849d0d8258145bb97a927165482b02d2f316ea2cf431c83592c0a215c5b985a52f57189c4a757a7af4a4e2cbd38b5b16f65ea443491dd26b62cf2bd4d47314915e9ebd2830518960c14bd3947315415e9e182886f103a5a6c16b8b10af4b5cac9c597a386060c1c5bd57a1a72249fc9ad570384825c0aa1dd1f90e7650ec17b577f8c82253cbadc26504564f3a546d4952c6a0f8a249c49315195c9e313977ea5c30e4420f4493af46124c372972689275eacbd197a509265e6454e8aa125c2185443d873b2eb5124e36186a71c86124c31e97992f52140cbd34493af3210c424985032f415eaebd186e52e565c9e260918b2f325c9abd4caa12f4e4e4443491dd0e4218ec53457a788621c3c5508a5d14d22484926863b02c2212e11d884a89272a8454d84932f431c3c55088a1113e2a6c52e8637124205840b3816510964a2411d864124995486438886f10562074a908b75299e190c36c851708c62d6aa90d38b0d4e16ac31888630b1a1ba45ad834f092e145ca904a8daf46) (ReplayFast.packedGroup 6 0x124c4c857f58a5614a48de5763b0421bb2908d6d724215ce631086a30b56548c9c851b18b9a173c0484f77a37e3ddc1f591b0adf31a8cbfa56d5a38646d41f58f7caa6f10c4a9b550f8db610c49ab550b8c765d8aa61c1e32c71527632186d92c8550461f58f22a81b16e4b7c5247808a491a241c385293a120a9abc05500b2125292bc69124ad4cae36a950ea5d31b8c147869e991f11848234c6d855207d262bc0fd281930fe27e9356900f30fcc26886923ba201c6478307309d2e2eb9c86010e652abe10f932a900f530c5578c6d0c8e4ae462b943f1716048ca0892e9100e1ec43f692a3187d302e0a7944a964321ec8fc887d0f3621fc3c589430c3e08f414586b303aa510497682470532609414f857106f208849a44aaf955e2c8440384f5284e21a490e92b1047a134a5ecd6d52471201e4038a9f17b219d463648079816323c403938d18ad201e54f8bd918da0e64647943f17160a341818163085e136440392eb2412530e11e8aae991313ec9c84bd98a1232246478bd90a22315c6058307155e611c59051ed860a5bd28ebd4c30af216725eccbd902c232246478307309e21ec819d1f90e7647b25eccc89191e5474a9e8c57187e2f6460586c72eca21ec39d952e9913614460586010a26542cba293d70d1e1b7462b8c8923ae13a45c583592556048c81958518a26139c34786472a154e0e1cc96d927060fca7b1c1911ec5613e9578c0ab09b51cc557581fb03e21fab87c38306c949ee187930698ff0a2c3579796985b19c43894b798d9649ea587c70f2e1e13ba54fca9f185a2de4c258b0e96f30c1c5bc8c7eb0970a2cbcc573f8c465cfac24c2092c95611ea809845a3f6595ac21c0bb07c91cfe2ac861b25324d0233dc73f05f919b633c866d0ce619ec91258418ae21f0c4379340b07f158c2b085d6a91b250ca20526da4da60fc338948cb07f1c84335926cb07b185438947498ab218741ca8748abc3168c2ce832f2bc149ee31c927aadbf0e6426a548f8e1e5b7a6eed48f280637743894b79860650fc5bc583ba5ba0bf20ebcf5b202e065485d400d843209d43c8877b0e8a00340eb44d382c650dc33e84d2b07310bc9f85837a6064b749a048798d8221e2ad3c1a90356569a424c6bf09fe2122c18d83107b960d6314841330670e7428383dcaad30914ab4583183160f82c17c6312d8960b643492b130575c7c6065829a28e15ac87b52a18a124a82c13c4f90241609612480d5048d4cfe958933eb047455c5a45821894a124ac0fc9431bf95c5630d86bd0b524b5443f887d10f6250c40e873b2e2a0482964c145035a4b2416f581d860e4802c0dd27f0e49606630d871a8f9f0cdc3e753bd88264ef2c0bc6cf2f25114e21584528ec703dc09b876288a7126422952e58c760e5441e87b310fe4b92c0ac77d0f51604e146922125d96046284980f836e1542c06c6330e49602e215849925fd54ae21684f92a556026285851ab00f0ffc38d92d724294bfe14681230d9e4bfab5dc6cb2d756016078842089ef058c27b57a58d925e92b62c86f103a21c441586bf0d421a24340858f2d8a1baac01c6412499600630a871aafff4b5c38a44f789ee49bca974eff8d121a0477f573dae7a51ca917c4f9245d5ff6028804f2b51116e01d803f08b55d4eba9871aaff7036cad357f98c7e542abfbc62914bd5fd635f86150b5654a240bc6152dda205c38c5589871e280a61ccc33187e16a461c4c3bab1230eabf9c51305fd5fc62e18666afdf18541fe57e9870a0d92bf2c6d50e0d500631d83fca73b4b5c299528bac565aca40ac8152516500439288050cd617749ce57e3805604b2bf0c1052fbf02940b457db87d640e2aeac3912ba95e9e7be8195208d2b7690f8adcaf1b0ffc30a852f25ae1c62bb5c2eb0dae1c12bb1c6bd0e3d5d862d29440839b0734149575b85121ad44285759826204ac36a94e4ae931bf4237869eade345547d2844d228d045e0a180f9022d5bbe25093f6adb310bc9b4456f8ade243409043278c520c9a33ac3070ce95a962b0978ca85f1ac4a1756738c565b62926c70f249958f6111963cacaf1b1cbdd5611a6765842a15c70f285556a63629762aa5f1ab4ba44dfd8d6237f2a61c28f2ce5510630f9440a8df0e4ca6142958d520a52a14c03d2b51207e30f944103aa207aa0bc6290cc14dc62d48c8497e74e5c2898bf2a6af1874bf7531786024ab2989c5032de9478ebf58a6497e718fc916830f04fe253c95f86d92eb60e44b124add871e107a406c42d09f250a438c85df0bc2214c40091e28b5f104c1f183df14e60e6caf4952e88830804bd943278826199217fc4130a1a5e9c2a581b12d490b662d782ff101a0b6419384f908822be4425c513272d203617f832722ae110458045afafe20b6217fc49d08560c9c35386c3051a0a8409194170fd62144740926b1aa90b66989842b05fe10b41938af905b21a9c37285af1096130425291c90a162b3c9fb8adc8b5f142428991ce877b0234bac42ffa62619e435382d72de10b6e36c976085b3455c19382d908564d5c353976b08565f7c3538497094a10fcb778493176e06dc28497490c4215544388bf307ea1f341de42d9a6ae192435386c3051a4dc4b2b946f262e17b42ad85df0e3221bc43487e3103a487422a84530dda1ba41bc82d90b5e203416d875f0226))))) (q (q (q (ReplayFast.packedGroup 6 0x33406c8ceea85350a42fa894f257e51a61159858a85309fc346868525061c0cc51830b2b1e0c92941c2eb1c8d3596346868530c61c0a66fc5a90b4e201a221cd65031e064466f411988860c0c08c4d1d848a54625c6c651250660f2496c2ad1a75046608c827f0232627c6b5954c8233627c221830102321a342fe86070bea1a1413398a30e061984aa64443888651a4496989f0d1a1a1438287030232158c5c4892b125e15845c185fd0bea186c3558b8d0cca173c42a8b7b28522cdc68e88270e762d5c27f8718a85304643468685313e1c0c2b08b830d56186c2d28e5116ad34762d2892f082e2d1ca78884f09762d925c6c1190ac2110c5c186ab0c3624b43468685313e1c0c2d286050bea15945c68d1d16ae57a47289831166d347608c8563171218c42b08b830c3616941fa9523268124b608c856308862e242b08b83171e16a4b528e43062e04642218b8f28d217f42fa86491a3a1994c519859041e08c4b3f81190ac22e0c3528563171216a4494892d313e385c71a8ddb1bf636c474180d9028a186c9a08871128615b41bb942903aa4d12b3fc1190ac6110c5c486bf0ac22e0c35285a9092e1ba4c42885eaa9b04642b18b890ac22e0cc348b8e8887110ca34c3151c8535ae34685610ac61a14c338702991b158c2b382270419155eaa68d968887155c2b08563191a28f458f8b19051a188c11e86ab275e5e5c3d987b11286501c2b6844315ed3596695819b19cd03fe02185670aca029407f80369ac3185430d8c848aaf32342ab4d27812e54622abcd650ac2155c6b5856703d20a2430385fd265a0464c518267062e399cc548d270106020402394691ac26162693d2d30316159c2b289ad25a606246934e6782c613d49404d6bb12231da6b0c5610bea158c04084cf0ba9349e2b086af0ace07a4c4f8d61031a058c27898a92fd6142c5548a651cce2a022abc6070bfa4cb4c4f81190d1a17d43428c8d1aca628c69387050aae12fcc4994f09a4f181c2fe8119191a3594c5182690ac2627c99685f50ac6174495f989330b2031c9d58081011600ac0958d2702c662aa6b2d89f1aca35aa2abc56131421b34c4f868d0aae158c34287050e0612f425a85d5010259fcc55d8a90a124b4ac54ca972f06319ab3fc6af2f2659fc60c4c8db13e1a342fa86850b4a253c3818c8cb14f0a34c52c23d2f2d628e2b18567045608326b5d89f0d1a15842fa86850e06253c6438ab3191a5e0a6b2c2d71c61349e6b28d27055235aaaa6d54d1b1d62862b0856319062ab4bc18b1eb13f046472398958bfa181c18e9894b13b627c7295371b13a367a646cc8d0ac2158c4039371191551fea3f837f06fa39a2a3fd47f1cfd55462b085652aa1627e737858b1bdd62766c7858b1b59626ec4d8e9c9c8f158c2b394a29b97391c2b58dcab13737ec2c58e64aab3556468658999d3a393c2b58ddab12f0b7c6d658958626099ac49c5fd0c0e17d4140826901ca1992c48d7831541623e59b8bab05b22f72c46c78d04915e0ea2097832a0151a630285610bea010450488b111de51a40ea8dc712b9622e45888b5236162261c99548b0ff08dcc2c5549846a60fa6e3cdcd195a0ed46e34119aa9261fc11b811905d661642fe85f5063a1992c42c73b268161feaa48119262317f42fa9310b0db15842b2955706961434c36555baab63482c32cca91b2609146c54ce39a4e338c0ca8d5cab1f563c346869b30c95526ac781190d1a1a6caa4827f062e619616682cb029a17f42b085f50ac61994330839101de08aca7885d6ad234874c43554b8436087c6dd55498232524e185930684f3087c06c8278847307fc11c4deb8ac6159423c83649b6f36dc2b58dea9b3713fc2808baa9b03188428087169a3b17f42fa86608f4b284c2d48a2284a31a3434d82cd04a2524a16fcd9b1b15046608c82eb0ac615842e896908233619415085670aca563cc3f98852a9662247188d1d0282622caa48dd904360b7ca7187a501ea03e498f87592512360408c89ad013e02945848cd31a0a13dcafe588b8ac2159c0f45889b0ca32343429885126d621e1459501047a064c17e554b8ac2158c02288ef1412552c50958858d361a34c31830b0595620e14b94e2ad2361943429690b10300f410d9332b08718142fa9842b0ff49a4c3c5691926e5a42923c231248e0f9e1c983e6a5a7159c2b292d2b0fb0a5c6e8587b8c6218d460458798d1a1a6c18582ccb0ef0a2c14c58759bb6385c1228cd6b0e7376c71a82971a4161c62b08563302b022404385d4a8db0b84c0a946cad235a94646c56319194b4e4d692d2991b5a442d685a719195a462b085632d22321ac37c64d1c2d61b630285610bea15941c4986b87c60d2ac34c5a92d49619e382839326d9619618585630ac261942e882eb0d1a1a6cc3182cab0cb158464285631916619417588072ade2c8c2d48dd903aa2ac2ac9c1052b2561962b08c850ac6322c34686850e06201c2d48e9cb0c71a342b085630d0a1744115870530c30e4c2ea585f86160c92c2ece3730b70e3c2125859872260fac2bc5fb0c061982397c5150e5d61561c7932709954c2e1c7930aa227444c8ad82451e0d56a696a928d2b51614e84a90ab048a3b72c28d0991dc20914858584f89262a7ac26d0e7239214b48e05109a2a244241228efc841300d41048362b08f) (ReplayFast.packedGroup 6 0xc6c4964c538d1a1a6464e84908fe71fcc66b44ab99ae035c73984ab19ae035406580c9071e314c0ad8ca519de014c2128cb1195a006c0634cb182b6132a656c5fd0bea46c43304ca58642314e4fc8db08957335c4fc84ab0fe6152429e8da88fe7035c73944ab99ae035c34686990956124465a8e728957335c06a80cb13f200046298ca50fe632b42558d2b0a82151c9328ca11a9132b600085631b4a33f470485410a8e31e412992651cf237c41dc8bb08fe7000419a86050bea0f942a38db08957149406a80cb13f201ac03780010ac2158c6568ce71b26367c63c8253065211849b8835d176231343e283370fe612aa656c0010a82151c9328ca11d2132966298cd701ae27e400083350c0a17d41f08da11a86394c7348461194a14ec7364ca59cd200047358ca18772111c5ce4c9d8706559a629c5630aca0da24fcc0d3019a3324abe8c9d13f23284b1a98a893f3034c6648c532afa31e466980cd193a094c6588cb51986162c4fc80532b2632924fcc0010ac2158c02289f90ad632b2652c0d31992329466480d318a6033464e8255032632f2664c0cd292a341a65cc001066a372c2c58db6996b158c2b2826c98f30e449b64c53996a5254a7844ad8442088c10e84ad1c010d2e06c81ac8003393cb2d8000856f33e40ca8d4282ef0dbc96540019c9e62ac00040118ac2159c6fc948b253500060008177042e0044c35834b000205dc10e8011041e62b415b44adaade36ea15bce47056e61acc5e8dc3032e34ba1a5c34b1bf234cc0ca819719d609546f3434bb15a55bc94d417780020044ab7986b2536391c15b82bb1c7e065c6a940019d06393c63c955130d6069caa9800081ff57fc3a040019c9e15842b298b91c9e31e4aa8986b0ac21594000957b2af9000663c8e4f2aa251fc00884ad316600043fd986b028e0b541a580ff18a6335c3a08073263e1f74aeb8cb91a2605dc6b84cb9aaa232e40bb8d8499733454685840d07d6193466d93ad1a1d03fe07f8e4e869731e4727955128fe0044c5987fb30d6051c01d87450ede06b4c3540018ff661ac0a382d51c9e554402385610aca555c1a5807b07b255f4629874100e64c7c3ee840b1ca63314aeb8d73016a57f40008cf908c2564c6a14c53807a00e4c6247fb9bda62b4ab544ad9c9e158c931986b1c9e31e4aa88e6f01b6051ca3f85610aca398402884ad19a600e43a0931f2aae0d2c04483a7016a57f404980c71a0912b67278c7901ff15842b2957a8023393c63c85610aca03fc00884ad2af6334a3a3c0f90e8d12b67278c7901fe004434686850e0e61acaa885610aca0d2c1ec8cc9198a32e4373852d0a1a2a7a07fc5610ace083c07f8223043a079c6df40ff841e15842b38e31043602c60f38dd8802312b4c3598bb1c9e31e4aa8947f002261ac06980391c9e15842cc95f51cc100467278c792aa20044256986b01a600e4c5d947f2b2257d47114011895a61ac06980390d1a1a1438398bb1c9e31e42b08565002202c468b834b0b320e9c72b94c10ea203fa058c6e7153e393c2b085650a1a0d2a008c4ad30d602c434686850e0e62ec7278c792aa251fcac880110dce61b454f40118022395a256d86b3176393c63c955128fe15847098d772af212b471480110b32395a008c22330d6034c01c8e4f00a253043a880390e821d642b085670aca555c1a5808f074e02d4008811303ce61f2256d86b1c9e31e4aa88e131aee55e473d852501a600e434686850e0e62eca3f80470d32158c2968e250dce088cac684dd3166394c02894c100e61d443fd84ad093262c4aab8cf900f6023cac98e1b0922627462944ad895a117428d58b39c9e56462b08598ab1b61ac7278c792aa2034c2b195913166025c01c85610aca53043a898b9016935dec3580d3007262ec7278c792aa215842b2834b0b320e9c0bb9591012e02d43a88d772982395c2968e529aef630c111958c81ff02d4afe809719fa03fc6bb44e18bfa181c2b185670452083492882b701e21382c62ccad2ade32e2c61c223043a3894ab78dccb18315842b185ad0b5627eaaa6c0552a9931e672785610aca57a463c58bf835a58bc13a58af80a20dc49994c799c9e62bc63c4cb581b2034c65a58a9831e3292ab0c46111d137b6028804f1bd9482ec548e5a98f361acab081a70bfa17d42aa920b153e197c63c8e9cb17b15842b381e6b177051cacac1451c51561e61485a9184d386e346869b0ac6159c106825f05992c7673f95951cc124b66f2892d1c352c6e2b19587163a337c2d68b1ab1730e9c1a558b78d321a6c0bc810ea1ab08dc86a4b1d8ac62c74ac355498bfa15842fa85630ba2552433258b59cde0fac73058b3a4c6394ac35ce4f30d662bc73958b18ac21594225834b1cd60e9c1ec95fd19894db62b0856326d91eee1b887bab15f0e24aab536d8cba4db2c56c2bb1c8d61aec358db0b15715842b295e8b0d761ac72758a99cf211846a4445988561162c35c3f50302061430285610bea1594c35586f9d3a61bc73958a19cda0fac72e4deb870a37aac4fc68d0d32624e02a80590921624663c8a9ea843014ca105869871e132263cc5610ac631e2aa6c0fd25111e0e09d82a92a9a0b8c3c187a881ff014c07f570f8ac61594b875867812e0354059567f8a7a139aac7c0950165004e00980b2aa9b085415481f0a9e3)) (q (ReplayFast.packedGroup 6 0x4bc45688b90d7a24ac43491dd0e460c04437881d10e2250c3d286a32e2a156444996e10dd210fc2238853050e5a0445848b9912604bc45688b928e621a48ee950b11f124960208047073a142cacc48b9915a455c09747a58f4a24ac434921d112604bc45691572f0e22e23d2c12f125621a48ee92d5115a04bc495886923ba542c49287a52e2625ba3d2c8ad025e24ac43491dd0f4924ae449862326be22b2492c12f115a5e3ca8589729127224c44b48e79062226a449c12f115a1a8c35e889311ce23be31997ee91cf04bc45686bd10621a8c02080471122226c454839d0c525f041f083e5308e60841fa84f12941224e09788ad0c42581c31d8892915b22b431188e7124a04bc36489ab0d5a23ba473c62313561ab40978041008e0c2c389887110d2250c41b91dd25aa283c16885a511ce51045009713100e18cc96092db0c9e19cc11d85fb0c1a0fd494e83e112f20e544ac49198d92604a484c2d10b4a225ca2088c691eb11348d148efa80225e246dc2d705120a62458c8a711b615be0ea856e90434d3c8f847f3880e548a3d2d50b12d51e762ac93248e17185438b44d3a5b217bc26945d783363fba222d04f28c23f92097c12f247a11122cdc6ad0c2a54aa2c1c615300d13f6a828800888b26cc477812f1162111450484fd13ca160c284859b036e5c022cdc1d502c20a2c11e97dd2685160e0ea862313661ad403e8041008e020c4fa84ff0e3221c44a1942f12ba142c1ce959b07bd13f645881d50c461ad427c871910e221a44a192b123e25104a17895d09fa27d4b8f897e89fb16940218021008a020c286933b1f421fcc22686450da6166c88584b506c1111647788b10c461ad400f8045008e24c435b96fd0b0a286c31585a50b6e257450985030c621c6443888370c46193c1fc897e86cb1c2c872412f825e22c409789b3144624ac477830b0d4e188c22283651426191410586e105a25c4c2d28a1b307a21c4437883708c627444bf86352a562b7ca7f89e513ea183495043659446011402383650b4a16ac2c1862714350d9651186a70102020c2c4830b09fa1764313971b14460d94b62863912fd13f602280470b0a160c3138a1b305e60f2222c12f1366288c49588ef0516188c3538045008e02040418a090d7215640ea934309fa1e7450985d70f4a1afc22291008f3b2824311830b14461a9c02280470102020c168892d0b4a176c40f8e5104fe0b544ae8325030a584227ed3cd0f3a5b445094451828a3ea21b2d207116104be097864700fe007400d8083287e0d9427e8925025605a495c84c713961144425984e88a3048c0218047093235147c3902708a2602a27ec365287e191c00e801b02d24ae4652808300fe191c00e801b02d24ae42638365287e01f40208047093a212cc238821265e1374acd82d907be23d427e8eef233d2086021804727690d96a1f864700fe007400d808311fe05a418192b9098e261c410884b132104be1b2812f132201fc04184cb287e23fc1818821271a261a410d43f00fe007409588ff13561284091830f203104bea1f88ff00fe0074b3e812f130e048c425951f13150d96a1f83651042249454f967d13961b3c356979310962782481c6b1302d20861b2943f00fe020c249967d098e0b6402180471206127484091a11f82113cb9b850902c624221b2d43f00fe0084041852509960d94410845d06c20b6447c8cad0afe2462656c4a506b246ba410c4a5287e191c16c8903257220844844ca585b2240a1b2d43f124a01fc03e801d00420204041830f245a4bcc36d923f141e0d9409789cb093225e41ac9127205e0ab48bd4ca186b249c264ec6bf0b564d72222c4450e95228e30d8623114524ae49589b305b2288a629c6233149313624492be8fcf1ac43f3492d85a217e43068587283a09fc2ed47f39436169c50947898f125102383c28b0d6a140c31087068f930bac1924707ae4e0be22bec3070516500a2abc05700a61834300826e87b757f41f5932086b70ca403987cb294a0d6a1eac0e524b1096e1ea825b1d7d0f562ab804b1e4a013c8008253201609141128ff884b7012c792825b00b6018402f94b507aa062c0c0818707b640dc8208fef1f1240ac295844f2b71155e0258f25009e4004129900b0012017ca8c94951d7d0e061c097d484b7012c792804f200253446a78d4d0afa022407180e5206e096c12f8261203a183cad792a7208a198c16894cf0aae047c1848a1c8aaf155c326900a8afb012c792804f2002353c6a69637018d155e02790010096094c79244aba9d25264ad94441a4c611049fc406f861a1cba035c6e70af9005e00b8187002e01ac0bc818113f2110c6ae406b802e62dc02085670aca508200bc9f919ae035425587f318a65c3c00b8e051b2634dc7048461030a000419a86050bea0f946508e0c802f1fcc2558c532e1e27e400083350ac2158c63c8557002e0a8464683231a5636946d693711b3e1184626958105bd005e2ab8cd7019627e400b82530646339a00bc5570fe631e42558c532e1e27e4035806f00da000438383231b4a363c9b88d9f065211841ae87650f92005cad147078aae27e41918d2a8aaf1fcc25589f90aae0944646868d18f21a143838c532e1e5604ab285610ac62e045c38b6319722c722abc251191a155c4968d57055237ea496c251191a) (q (ReplayFast.packedGroup 6 0x1c224c8c30b04f607fc132498ba87e2fca4c3c6bf2a2d16be31485ae92ff1b84b42497988ba52fa23bc38308ed25cec1097d6903f1acc40f496f8d6655b2056c6050159258601f95be92bb55d4000495989fe4a4a4a9c01b072608d498c411381ee044a38dc3b506721d4405a8009002a1c6a4a4c2bb273105de06d817691ff43ac8c981991ef9239e39d91f9051653dc2f182f685a70b4c16581092d05232e96a92311235230e8218f79032a439a455c1911e45223636f9642899f13d427f898e82db05b426781a513ed133e0b689491305069627f89b682db133c465888d11fe016447383ff12a60e74b0c816d115606941f590d6834b058418381a5255d22ae26788cb11ce23fc44683ff12a60e74b0c816d115600a403d852b032e4abc43d873b118618a41a483dc918704844ff48ab92b214ac4ae416d82c205b4b8b862913fe230c455495d80b2014c02a8f1507d63fa24acc05900a60154a08903092a7254c26788cb12ba252602989491ef1239e4ac88cb12a6133c473895d89fe24ea4acc9591196239c44688ff0052015403d839d2c3225744b0844f06920f7c812816d032a431a4b0c88d11fe0e74b0c816112c125aec42887a92c32674461889892bb23fc1ce961900aa40e47de819502d643724acc0531ee11d8622780f7026e1d824a9c4cf12a6232a4a5c6810d0e1242473c0531295232e44684cf119625b246ecedd21b20ed486548cb919621ec39d981912c5230e1839836911b223446188cb10f61cec90388949197016491892d512e2476447d488d80b2014c44685212da9223647f8959099e223427f843112765014907488d92b2133c47f805311ce14844a5805907fe2574471979b1196237435692d510f61cec9df888c92bb0ffc31d80590d5e25744aa979b12a21b142be495d886218acb8b8179241d2566267895380a614041fb894b9ede252602c91c107d646ca496c05900aa10c449644cf91fe25a44a58521099e2652496c6d509210fee1ca83fb01860fc2267c431125a254cc27802900f625241a28959066e27b449884cf13e5256602c805323363d9c1f5919692a7483c4508161060e5dea496c5031292483c45081611259252e02c80532da9251e02c8055086258b2492c52721b523fe28f805900a623fcb6a91cf09ea259a47fc51f00b2014cb6a896891cf01640298f7691c30d54a9e951b27f24bdc1c1838507be05b42a6486190c254346fe42c185821a7a255c1bf0955233e23a926a857b053cacf82bd025604c424394e4918f16f497348bf803648aa458d34b018e109420f80a70c82588a454c01b2ba9229e1c594a6914700e407f45db9de23c243738f02867b0ca41b6833c814708bc34f94ab0af2176c051863d3091227e1ba803f01b605143a0489b8112021c2ec48298b1a20a41f748918d461ab4611488f8d461abc95a487781a6575a42dc03b00723aba41cc635106e1f541fc887690670e5431a83ee904730dc30f882328821f0c43794f6904730dc30f89b529ee206611e828b03aa1acc30f887110de21a44a1878b0f3648748f88247304a61dc14f82fd06f2087c0a087468f934984ac1479d8036024498482350e051e3631385c32c711c7e35684f9270a5a3a38dc03f076a0dd49a345f1832a3a82267c3f9238110fe3579732876306640d08fe0875f54040ea921d10b50eb636e883283fb1acca1a412f876e4502041c6150c6608f4183926c8103140420391c080fb18842ac81d5010247c4041942710e21e2c03e883c81070eb41dc988d0be10206310881910461f0c94e878d10de09241d8942680fb0ebc12440478c7a5032022c6ad2a55006e00d871f025e23fc47388ff025e1b24362888f114e1c7c02284f9025e10fcb0e88a31071011600d889a803b0a2c3ce401b8e3e1ab4097801b003a0106b99886923ba22c200ec12f0e3e140c00e8891117222fa00ec04709e201041ef871f003a112c227801b0c9201f40418425234214f48d340218c660c240fe401b80361c7c21f812f008e0084498892511460114484871a808b011438f889f119e251c4f583371125011638f850309fe251a021c27f06161f22010c01b0e3e1ab409789f111c222a427f828b003f188c11e83072f2d006e38f812f008601040db8509031a058400d88e111520a2c11e830705fa1c1c90e977d0089006e21f807d0036007c01080810106190413f84cf0bf217ec06392a1091209a41b0830b281a083203fc3370a06224a022c43f00fe27f44a986b7008901fe21f80471262133c314894a803b231c0db8043008214240c68161087e149438f812f00fe010c020801d008e3ad47e28fb51f36140c22380d31f8212d40968f8b027206b43b6931f017224b6183973c918f1c7c09788c712574e3c484c8f910d123fe38f86ad0c461c4c434812f11f348748ee981c918f1c7c097889f119e22e6183984a91630c1cc064045808a011c456c62b0b0d19463198650912f0c14c534893a84e24348f8471f887e1c7c09788c7112e481c43888691286477496a899f2c3a0b44bb089988f4b1aac9c9471f825e23fc38f88ff10f647e444b9315025d1c7e364871f0c76258221fc12f115a10fc3d2915711fd1e9621f87a5025e24ac43888691286477496a8909133d10fe3d2812f115a1a8c45c892b2e2a21a48ee950b087e1694168896e887f) (ReplayFast.packedGroup 6 0x18d491e8aa7094248b436c8aa306b24f9c2d5866f10ad10d627e8a85287e292c9cb8469151e29ac2898a990d9e10d42d2884f105a1fc43f08a78886b2a14476939708d22a3c5358359287e292c091851315321b3c25084670fde1f542e98435129d136610f933288d310bc535839927e211a4a1f8a4a88d320043f684d9154e1b04217812308d20d6427ec57f15451366323842f07321b44b35943f0602292c0b1828d02461b3c26c84fd2d7d23b691e8aa691cb14cc96b871691c31b0493e881d287a163422f86e891bf1a9cbb148d985ae1b0c37648d3811a477a462c16325a12306b218a10914b520c58b86b51869222637186e110c9221e1229582865b0e341968348820713b4081811a907f03e4c41483b879e0d12413c0d72bad206e2ad835910751ed611e97c70f660bea392c5610d6e1a7a268c7b50e461c9440284d08ff3055caee47e182464a8a3dac8810e4622043da87248fbf1b4c2db86b70e051ed62f486770f6a48223ccc67d05f11e5e27c83990e3e5ae42f1964e8eeb0e5c64484fb2a591c060d8815e8143028405f4203840616f466c45c98062078a1ecc039007a00fc01d8fa11d620f647ce45b3836606bc6a145918b86197a2b8c6d5096a4492258c3bd0a99116e20d93ee88af1b44bfc42ab9036209214ec84f251a4d6a033c6372a05001e09192a9245100160028571000e0924033923d140e1adc14e89d9139d0a7635b893712520aac366855b136210ac356803f00761d2c3cb87df053a4e7c22b406780ce116c91e8a0688b7169412486310d6e48f44be89b10d5a00fc01d845b104e20ac3f08799096224a417586d70e0a125c25a84570856273a258c6ad0ab61b34155883f053a10ac99589ce88b7213c4e784b50daa1c1417589290d9a0aac2c6829d069e1e5c6e192b12672278a14ec03d00760b5447686af05390aae14488ec80d34974b4c4067a47a281c1e08a1880cb15ec84c40078492001c362863700ca1abc46040658afa2302031c50d0aa1001e00285710492018c03380071226506443e89970d8a1ab403286370d8a00f401d879b24fa16342d2870905aa36ec4694067800e244c362855b069e0d644de84b51b86234c4eb86af0512265c21693dd2671001e4cb86ad00ce0d3c1ac89bd096a370c00389d680cf0bac4cb86ad0c6e1b1403287090b4a234c2c688270f322362032c03f0076125c25a89bd085649c4a12845680c7092431b86c5000a1adc22d835926b621fc415858d0b4a24dc03188fd0d6e18dc362887f105616342d28937110a21ec39d887d0fda1f8c356842b2dd649c4a9793a109e2125c47993e11219018e124800508b60d6431b86c526b621fc415858d0b4a21f43f687d52b52018c35b8571007200ec032883300ce24d4443862b27c251ac9098efb1f720f3c4cc91ab0c9a32e48a640678fda10ac155970c80cb149403480670b661f6c3fb812300c90aae155846880cb0194034846908ce10ac2584507906a1dd222dc06308b60f044e2445b80c6261435692d508b321ec39d983c8783170cbd540638d8a12d40318887125a20c44444063896a1b5489286b70e0a0b5417587010b4a018c2e48637195a4b541e086ad0d5e23121e0c61510fe21ec41b873b0c9e1c641fa97c280c700f401d891d11be1abc144829d0f2e4774a0c4005849211644e4967d000a2882003c8a526ca4ce2002c9a90d8a00143ef91dd2eca25da002c6ad0c6e1b144e48525000a018c032806900ce22944ef951b12ae188428193910e22116c43884af0f9a20ac3fc87f707821e140038591061207c222cc24913521ab44bb835908b228849ad887d0f362364472445992ee11643ef87e3256221bc99c952f13be255c289850711c246d222cc42b0d5a00fc01d88a508b2115c4ef84f1092e144c9614dc38daa5b726ddc2890539243617982f1195a33f42aa48a589f2229246cc03d00765e2a452c42d2dd5092646c88a50c4600e401e920710e21e2c11e82488ae3186c9a0890d0ae10f0601c803f078115c601e803f0d5615c2270c0d504264904c33401b803613826dbc01b2a9935de00d930a9ae7006c9694d4f803661526a1c01b236134de00d92108cd3006c3344d3380365a52697c01b251d345600d96d69a27006cb3a4d0f8036586a21cc01b0871120600d84809a17006cb714d07803659da67ec01b247513ae00d84ea99f3006cb374cef80364c9a675c01b261126b600d89ac99b7006c9134cd3803654e2664c01b2a61330e00d94f8997b006c9a64cb980364e8a656c01b27b5329600d91da986f006c7cc42ed80360bb2482c01b120903b600d80ec97e7006c98c485580362152511c01b2609286e00d92889427006c9284037803600da048c01b0121283e09e9560825f283c097914f076a450a097c3b9025d283e7748ee707663b921adc36d06b526fe34c868f0d2a1a1c4df4a09b03660f2500c01b071e4bba4fed375034206647f949f58daa5d220bbc05102ed1f2606987c8912f188c44b47bb80a21eea3c1c2150f0527c634e925693d71874b7d49e58d5a5e4a419c3f9106501be36d806e8f1308f43c449e18d5e61da4e8c6012bc1272e2b392e8936b1a9ca0949b38c725aea40bc6a3102d26ae356922e822704dc089472f8db61cba21ac6272fed0a46148843484b7013412d499f8a2e543a4ccc15502ae)))) (q (q (ReplayFast.packedGroup 6 0x1d1e09f87469d6700ec01f80391d653b667738ed89c9f01447274f9386de0dd48114c35986a3e0c09d8f929f5b3eb40c9818f200d3eb683181971f993ea6324974307fe5f127c0cf8102720514802864d202900561dc80149dcf03647734ed99dce037406a8ed89d6300ec01e80391d613e8e01796b4857f072c15f82929e8744ec8c8864d2305004e14b8012962f3d0c10d8223221d111658b84449f0304e40a2900e9437087c109909a821f043c50d4f678aca4c6a798cf31032a3f4a794c03f01b63e02554c04d1ecd11162228aa91e5206847e54fa1831e065c8374f9981b262fa777c13f1ddd0ce610c821f211d005619c8f9900293e760f1803506c1005601f87450ea20ee4ae18015268d3e663a894e09f1b3e348a2836d22953e361bc8373227d3e26b158036838f071c0f485670d3d3e1e107954319a53e1610d822321e93e061ba93329eef3e8c3268fac9edf26140b44f6780a2013c7ff4f43a1f208748b945f1831e17c278ac04d1e293cce02b822701213cbe22e93f89e4b3c94833481f8c92207c54f4eb9831e3ae2795cf5720ce066c8064f25a162063c8064f21880e0ffc4994f0b93fa3d948618195204139ee7858e7a9e2b012c78a44519496114278ecfd5032e41b2639cc73153d3c4e016803102d130d60a0813f026e3f8a616cc3518593c3eae281689363014c4d84f0dab8a02fa785cf0d0322063c7854f0d9f06066c7874b1795522c5c0cc81971e2536ee85d90cf1b76416c86e81411c093bd60d9842485c30aa4170437d86fa47141b991aa86fb0df41b791b69d933bd4760819d1d913c0e0d981b730b53b9e78180d301b63b9a781cecf01ae42a2752cea51e76032c7674ea99d523c0c06b80d11d453c0e76c80cb1e853aa606980db019a3aa277dd05b1e96066c7f94ef79ee2065481c4eef828a04e47c24ee5a16e23fa771c05301be0242711ce231f3531ce2d58c729d4b034c0668ea4836306c40da80909da314ac8a84b8d8c2a1a8c5c64ecd9eae42c40ca900c9d7f26f43904eb589ea2392757c5f70c120f8a750c4ab214139e683f8e7921b938c609f8e309cf73c347c681951f0102a612180a904d139e60c790389cdb471429591d0816f091405b4e51848a02e2727c04b1e41033e06780d51d45049607b8124941f01345074e2581b23892723d049032a3dfa71fc195208938c60a181371fd538a609c81471f0d38960678f4a9c473e2c0ca8f10913f1d6444f4e1b8d6e484a709c94f04fe1222704c03f268d38161ba95d89bcf1c34387851c9bb317d430283e085830b040954dcb97723a4a6ddc051009e42726bbcd77226a086487c4d778436087c8794cd399a635dc1108213223935de6699117042e44da669c2150446087c88c4cada23e084c89c4c35842e088c84d4c2da13e085485c4b9988fe26fa5afc1453101001e3638006903f201c20383ff17311e2614587892f12207a58bcfd1209e06547974aa99552067c0c9819d1e292aa62228191031e3c72160c46f0581175e55485d7031e3c92554d0570bae3d1a553cecd1d5e3adc7688ecb026e0aa410a829728d9240e5e68ba71766240c5df4aa58426087c7fe4aa395462a9478283b31ded2a961da83b723492a8e8ce8efd0772470254cc21b043e43da547d043089e40b238dc3750e3519ce31c9502898b18ec310823d098a1c5c33996af10e12a1621793cb2db129e611e8623185a0bda535c6cf085e13ecaaf44fd89fa106420d8855117e0a0c19248a98d5e4ca239fc15901de22a20efc4f92dfe49bca2c41dd847a49b2089c3990c6a1cfa036c0531aed004e089875d0ea61df40ef81dd00da004a52fc1c503c5292e0a1814702923e4a2bdc57b2c4e52ca51bc0f10cba0e442104a2182b6130a50cc6452d41175e0c885d6942310aca2b4a079e56412c0ca8fcc93bf10ac367940e90a30d6442887eb24e12616016898493af072c10649cf823a1e1c0c781951e65272686383b91db12716145828d159126f636486c50d8e2d7a4d8c0e3012126a67cd8f91031e3e2a4ccc6332f79038607080e30649265e02a805705912616015829292fb47ecc064977873249da4abc057045602420e3c1c703d10ebe14583ae926b2a4cbc18c6492531ac435a8b18923b53348e148fd860a2b12479d06720fe1934845482395ee208c54048ed86062cda0dfd12b22d6441c0df903690af00fc01e80391dc520b611281eb04f6099a410c1a70a61205614597832a0216943d987b10e12250c3cd82d510412006019803505251fc6047808b09851fbe31d87212cae4a943648b5e837f06fc3c147e184ba4d2c30744678d5e5e9221ac467086a2aa451b86af2f4a0c2c525446788ce2a3c21a86751551119e233843515521fbc52f951b150a1b1c18387e10e451fbe21a8aa90c4229ac51b863b27d653da233ca9908ce13fc53c446788ce10d45548307231d1f8643d88e7146d174e18381631029119e2338aa70d4610d455486bd09e20c1c8f4942d0bc2188496c8a5f0a162a3a233c4f108ce50cc21a8aa912121c5a233c467030a010a233ca4b086a2aa423397a483774aac81041b9837606e42e98d43097a152433445d3837606e46698d43083254ea27ec41b083222fc384865d064911a60df821103b25264a5744678d5e28da21ad38d272e2a142348a8f0a262a645358435154a) (ReplayFast.packedGroup 6 0x41648c249f58dfa12ec4fa82b52eb1037686c80dc9e573f2447980f91e56443a661ccc3004e54fa8a7c4bb00aa5d642378d3692fb25f417c514bac92132c1c7838b07be2f028a2d5eb0929450e7e3813f22b646d48d380d912c14506a9b841c9f9b3d9c7e6502b80a240aa89fc5f70c120f9289ad65b204544ae35b85cb0e0510ceb51859908661252267c4cf132a13e44ea50f3871e3bd26acc6812e6134266d98d59032a342286bc44f1fd1428e2db967306c54236072985a8b3b16741b14fdf9d6e09147ef4fe9a35243cc8a34fa79f8e52bc82340dd986a3e6c85d90dd1fe6430c7f490d70076087c06e82a706de499a7bbd1c3298e456a49bc2c912ae24da777d78508712f3e7bb8fa686730ce4846821b214527267778bce91bb272446e4eed9dda0edc1dc91628be717cc2fd82669dab089481482ca93933b544e44fab827e3eaa893c03b2691407e80f90e2a24b4ddc8754bd5a14e0ee47674bcf97aa2f3a88ec033069143a68759025239e46d482387611f8d034606880dd1ead089e11393969c7f38fc8745033a43a0be2752c64f2066211a067c0cf1d4944661c593fd2e3a5aa435b8f669f733ee4871511786f20dcc8cc4faf827e05147d7510f954645b47de91c1235646740a095b48baf175c8445107986a286c552906b20ee087c7945105871e0f7a880c4350b4e2a6a76ac3b707663b5287cca5f0c1d43d61ef862b0aee5c5c94550ed8a1a1302723ce4721d9089e113909b247a56f487a830f0a7e3c2a87ad3ab010e50fc1878fdb01c1439618a8f0aa18f40340cb913c8c9b41147238ecd0c9a3bda729c6472cd515d600093331e520db472943e784623c3cc38928b0aea07941f3508b819a034c75650259ed20654816443b89c610ea7b7c10b1edd3ee67bc8fad832a410a784c36d20493bde77b90dc844f3c2484d853f0a7a14dc1138fad0e523ee4ae58157098e0e2c83883de9f731c3425e9037218e52547dc86f900d13ee681b8fb92115431eae59064a1170f7c1a480332d313ee635b925d2cba1c0a7d6d09b044e055c29b853d0a7e3c247d68fb9292a597c1ef4fb9ab9611127d6c5370a7a59ac0c38a72844f439484d853f292a089c1868fac844f439478480bd213614dc29f94950a7a422c18e90c7088a089cad5926b020e3ee2845d09b25e64394a4a853d0a7e1924192946f2115431e86384449fa34bcca1f8fd0a18f56ac0a8926b2b921b741c590c69f9b3f34afd50f38c9a4672872d09b0a6e14fc0c650c7ad4e1cb280bc1370282405a5b0c50b241e0f7cb8b843707162d82406c6ad1019286e8678ee12162416c50d8e04a0c7418c0c7903499c70c5c0c64ca58d0a1a6c34c8ca48887110c67140cf81b2033a85bc139028a405a824d049201a193481c50598c9a46527f8c5f32f913dfe15682a922c13d268109003054a405a795cf2b0c9a41240cd8f7e9e633d2482c819b1fe12f062878f30977b2f0427a8bbc8f3b3dc483f819b207103a6074879ca0034114479818f1cf23c9432690489e1348f48008f09216e13027c0d0d920b63fcc0ce90c29e1340040ab8649247a431c84d85250a7e14dcaf195cb02ae131c1c58187208a23cc76c8f09263e1db40d68bff06263e02784cefd154621da77eceeb1e12193477e50d9a1b241cc0cb8fdca1b3064c9f45001a00214dc84dd23d0981132603d80770991423e97986d904be168a7e4cfc91f494006800832121354006324923d218e130429f922d031a1b64a4a900121174114847908b0c9a4d4a865d49503192ffe5ff9044a18f0e3c29e88d309913f267e4864d1f7942e60c88f649f5b49ac8324bff91e63eb45ff81930c9a461285bd5cb0a7e0c540ab811b00564b3c22250a9973e2e445ce89b31749427e0b193f29e632ee478fd1c122b219348e847ad8f5a3cc40c8818f1e3d42768ac8fa5089e451a84dc18d296a5ac40159693062a1112847d04511e606447b8508ba6aa23ca840c18d20e352548325015a02a06327ddc38f084d2a96759818f154a3b04702902c9f6b44147da8fba8b933f3411885c8a0db08c481450659df6413e82790639e6e06547ee504f8322063c7934a07940e413c0c8818f1e31413e79d819b1fc14026071879c9faf4024b4e9064939f0c5c39648ab8b4660523c3cfd7139e22ac3c3504b8b820242822d2452161407e841818f20813d167f681a11e892ffe5ff9071031e407a7bdc03b266538fe71f8f7a813f027c05f43d7acb60f5a81bd65b204d0e7e1ef802f073e583a818c4dd0a1d40be4ab825f01e52ef62d58bbca057013481850278bea18141ee50238bea18141f2410f8d361a64087501981fa53ea80ad4950889403e03d80770985393e0268e4e9fff023c7ff500b80f601dc2634fe980a201347f4500781120214263500599a62aa43a25001872617647ffc08b098d3f5e4e78fd69ffb59c47d14fdb82ba0bd25ffc193032e3f6a5cacb9517fe2e541fc8bc49ddf16b42d58bca986b3bbc61a46f1870a0d9a377c6ef0cd61bc27fcc23d2aed320e2ac855b190507160e281e89fcb18ccc3d4113847a044a787d5c91e1d3f560638fd3805a029caa24fd18c8e4f3a3dac1630f693f360e395c70e493f2e48883ff11f53dde09f8f76978313d42808bc09eef05147bb4fa7827e05147d34fb98dba0b2a7dac29722d13b9e30a95232c11)) (q (ReplayFast.packedGroup 6 0x11d40c4845d074e0f2c8da83af23a6456c88b839e875f04fc7d78d2313e90e7e11080d900a23acc39c87410f8a1ef48d3833b86520cec1ae437d802605f47284293802605f43248293208a0ce68468efa852719247288293031e06548468f36852719247ee8191211a3c9a055d7671a1d004e3248013015661bcaa38001066a409c06bcd331d2102ae0098001066a19241c780ab01ae06048119628837b000419a94cb2046107206bc0010c92385c7488db12d4a08844fc9891035213fc2808e9712c211c4732401381ae06f41c98cb1002605e414981bd01ae59240a891248527004c0bc847520e106fe9d581d68027192406b81bd037e61741c98e372c925b3c045815702ba05442b485d9031a1b7c7fe8293002610c4b9d84952756183430095eb04d106fe0de80d7037e11c4239847508d60e4c32496492d9e022c03b815702ba15a42ec818d064a0a4c009870f02ca139419c92550aee15e419991d513590ce632483932c92022c2ec82bf0c8a506a009cf131772078c82191591e0a3f148ba9111048a004a149ceaf14e643d2143d02924a907de2198db283d73ecc7c8819d1f15075ebd390ea837b06fc0de818102f239420e5c179200106f60df8e47037e3ddc0df80d71c6e11ac23881cb02b60c7c0bf816f0996452c276838b0379072e0df80d71c6e40049d5864c837f035c080c64930b903de16088fe81af12e425d80ab01ee035c37c86ff064a040402a8475030205fc0b781b324be02441078231037e2ee47499759054216220dfc95714e6536c133410181ee035c37f83250df202ac25d84b9030205bc0d989370202463c821819d2109040625c86d5097604045dc870f2e5658640b685f90c02479477741018df229cc1ef8eaf0e5a05b404885cb065a3d9cb5140d78156040472380d6820303dc25d86d502fe046c19281010dfa523c0df40d7815603dc36a84b91f92035c175831f0dfa0bc482281bf0e1e10c4b95948f1ece05b481495fb17fe05e40b281cb08e23c7c8248fe91546065c3b0917e837f1bf418f80ab0daa12e45e08e5102f20e7a06bc0ab09761b5425c83250e0606040b781b30d0e1adc06b972b09d2483cb0c84712e3a06f68f28f2a81af23cc7e48f1f1782133ca7783a707be02442cc96a3041e00d40f48efd0076412480b910906fa013406b9241104d03de05586d5062e07dc37c8bcf0e1e10c4ba2948f29da01a46e5817902ca200430a82bf062e02ac76c8161050e1be418983010daa1b9418585c905263d9c0de96a9154606fc07b9043225e1e0c8ba41bfa162614419c81d681ef5aa455186d509721b9407b847106c61f7c0df8b951f5214ac1d78a5c81ef2a8c07b852b03d62f2207bd0391f7a03dc88748018e1e29cc1ef90f52d460c2c4004dcba41e5b2c8324bcf83ee1be418b80ab0daa12e45e78179073e2ee474994ed29625f7c4614bcf89721b54055831703ee1be45e78dcb08ea3a64a764dcb862e42025e7c18700d20e7c6e541f7862e0c4c05586d509721c0c35086b71ca205d40bc8e3f1c8e5d147e4803b1db241145e78e5102c2411478f83010c9a412412f804d19a65ecc7bb8fe508e20df499981f71cd938fe71f8bc09ca34004723c4751eed38fe0bc8fa3237138a6a4a80c7031a00acb4c4dc39a2a0b326bed07d0326460a160d4e5058134ce6b98bb88e37035c38d4a098c662822169c69d05a50f6e1b783da88a304fc2284d0b81aa39422e9c4f50ba52a9e30a8ade826f0844a4b4125826e04924f8c21f1f09272e09f8e288af708c42bd483b871220ea1cdc39b2ed125f625a8dc2914708bc0f1448180621202006c03d0019045e01d81168f871f0c85248298c7220a23acc0d311450f6e06b83da8afb1abc2be46958c625ce221cc70f0871192e3878d0a8b3b1b7c69944eb98060fe45e441cb88621c3c27384eb2ce218044e581cb0b3a27c21cfceaf073e01a4b59818c815712e432480ab083a532c89a4589a2ea3f14842883f222111b67bc90e703224212219ce3d032635f205bc6c5106102ae36a84b90c92107484694cb084a531487980ab0e1e10c4bae9141073a483c238847502c205d40b38165016e1a8435b86f90dfa0c9476688c31c8e192c18093bb03ef07dc504973d104507de88084ff1412208a05bc47508e2495481480b706263c2a05bc6d50dca0c9405b870283af09d4553979d0f1d02de15f8c3500ea0e9c3248ecd03ae087c21980b7054234dc17197690f4660543c0858903ed02de14981bd016d10ce21990a0816f1e0c7608f8b1e4e3fec04a8297016d10ce80181951ea10ec67a983b11e32065c79d41eb860e25f2055d23d0c92107484684b9299643cc28f80ab0d0617fc3058695227e09a40f5831304d507ae36a84b9064a1c0c18581eb031a49a424a90a3086507ae7d1959d228902ae28f8649211a43cc05580ad862623fa055c51f0c92423487980ab02ea49a42eb40ab8c9243cc84684b929960c9436a818d02c207ac37c94ed296202b40b480ab11861924879832529da0c0428f908d29de1864185898529d611b42d28649083a0e9c1fa90e9079a183c3178ea483d7192425c94cb21e60c940c681eb061656720f5c6d50e061adc32490f30a3e12e4a65908d019e53142198eb303d6230c61a851f1eb238fc8758331153240941bc87410eb23e9c2278fc6a0b3) (q (ReplayFast.packedGroup 6 0x10c4285839d124205e41f28293129d0cb60ea921d26850a4e2e196331a850a1e3148497050e253c2d285c31a86133c14989ed12d226544ea88a10c3e0112149c29313b623342b7889c85270a4c1d7880f0cde19ac99f42878c52253c2e18d433116208c4c189e90c460112081d0f30026040c218892102c2095c3d78301064a0bac12cc303023d095e63e8b2318822ac411e828b09fe60eca2c410382060fd4009849704ae0a1c175825911fa1abc19683af060a2dda1d7c4f52ffe0a4a196c30516d90a4e27a852e84b3125c00983f50206095c14382eb0626096462f8b0d18562a745bb86af09f2225a12cc6fd07ea1b5424b8e4500d209643158e1b2c720f2c1e788a31e26063212cd43304b21abc3558b14850f1b5438183250d421adc180943304b2317c5868c2b153a08f427c8c7e84b31c4c439873d052614ba12bcc6f18fa2c8c6208ab109ea60b4a13410389761b5425c86f9050e040c11896312a1240a40f1862b0b6e523c013803119860244b4c86090c020f1cb2c80ef07ce0632081d0f3050e1bfc37c84b900260c941808259020616dcb398aab04ae1c3c218892102ce10940b080751a6e047c19692a510f647e4968432d98fa310455884ff2ef5095e1e7855b04ae31bc63e8c41156230341cc971f0c4608f431c927684af1b1412b8c5f161a30ac15fc28b1019095e180825729de147c8894257a54a3c14888915910f609149488a7d14da5c7c54941038b4a095c081832d29f9096637c88ad06021be42d286d50972004c0818431228211c43878921291e532c21294b1057e3fc4455410382060964149c4ff09ea3082143c6ff0df2169425d86d5002613c41e883cb02fa061428583250602096489596730b0e54fc0368a5f005a089437c82690bfe453c28f85d684b3095ca19871710d2477426889351609095e5918c852f062ac2081cb0d153a5e0c63a4065b13627ea009c01300ca192418e8d6b0002560430285610bea158cb528b1b18e661cc0ab81750312061c0818e9119ae56241f183b91779093e8f295b683d7014c80440e1850e13ac1ff8b9a80cb0a4c009831506420c74032864904ae0384a5a824f04a64b3c9d691e5005e00ac12c96a92d320ebc759870f08620df4307847508e611c431682c9130a1c94a0d81ea875f143c714437d88625cea0f5d0d903d60ebc764429380260c5412b938d063a0384190806504a60df41c9838b05264b3ca4a8e29005a00ac5b0818910da147c8929273054242241e490bb1f3630b441f90988793064c8c943af985a36ea1bec2570026014c1908065275a525465c815116c2147c892435ba39e470c29590ea852705e40be83de84af095c23a82928677185491a429380260c84872425780260c5419088fe849b093412b860e80cb1924ac48013802601940c2829302fa36146d8818f1aad0a4e032829330de004c0c28649000200fcb2d845d1bd6062420e83a71c2e3a746d88d211cca03642569117027e0cea19cc68d0d321a6c3428b0f0672143a149c01302fa0a4a19cc68d0c0a1a642fa8495196a60c2149c649002601942b19243072661c44ab85610bfa491ca378189031638d46fd8ddb1b0a3484c3a84aa80cb004c0c28064850f101c27540dd923e1c5a055c0ab018b03140ce819f1e4d031679b81a11fb902ae7b29021033641ca032c01302fa004c0c5829301560e4cb2481511c6e03740328345005e031c832406585260e4c00980ab2ae2192406e96cf018a59240ae832502a20e9c03290650792317412e826307ad03760628293015659240ae83250c920544b678e3700260374287843120ca4794b9d825f04c611c4a0d40dd8c560f848f29064818b0404055c01302fa0a4c37c80dd002611d423780c50976143c02a86d50e1e523c055975881bb0314324841d0dca0a4c37f80130312031489284711e4a037473c8287031612ec1c9902f052644942388aa90df21b54009850f0e1e3c9437f8189186a062c4d48fa901e600ec185911914362a9482f829720d50a1e0628293002606240c582311d62172ca83822b041e3b6437f8c3509760e4c73c912508e22aa41438a1a81ef1f141ae40c5818a0a4c37c84bb06b601b407b80c506b6004c0be84bb00da1924827833886b70314160c6492989031614986f90dfe031423a8e9909761b5416040c580260a4c1ad850b02fa031432490650726449423885d50a3e190c847435b85260d6c23a86d50df21bfc25d8e9905830b04192435b802605f48328293045608c4009818b1db205f40c480c50dfe12ec73c912508e20d6c7cd90bb20b64264c288ea086b713c411883d90456083c0438393050e5a2caf4428795523c9461a8aa5220e41ec83b83ff06b503ce814948e818b0a4c2e586f90976031403680f7052612ec37c85cb0026031431583cb0b0e01b4684828703ad0316009850b02fa062c0c482930b961be425d839306fa0154237847508f202441cd80f31d3203148a7437d874e1bfc1be8065986a216c86e90b11f3642ec770905b1fe6209c10f804d0ea238143ad90cf2b6601921bed0d9224a0c3c28f40f788ea11ec74c80f685270a4c080801302fa0614728429380260614149847506fa43aa19dc0510e8201cc3de87cb06750e7e10e822319a60794878435b80a20d6a1bec64906fa107432484b900260df41e9829308f2) (ReplayFast.packedGroup 6 0x1ba4109835308060fa40a48743107a23a43c2823f05b207c23ccd823182d135e3cc84d685475ba415188e0987f1a443824c2d873249dcb6c45ad8b5a51022abc3a30742155c01b48398c2e20e25ffc35910512de613f8b79109e07b42d285f3129d2f9613f95d0979f07b45bc4bc791c221ba5e2d3410e26188c21a4bc18b562e3222fc45f10a52ef621594b897431abcbab4b958d9e0a344294b77873a56625b0c60d039d2d4e2fc86010cbd2c5e348870293e31a1c3478702873f27c41cf90fb043244da49ad0592279216e42d893521812c566bd818f1a992c3e4cb8dc295eb272c7188f9495a7085410f911a954b422c0658f4a953b0e1cad88956873f08841cf4a6d80020cd46ec4a69a16a3e5c14b90948877043421d4a638a0226564ca8a62915302344544a63973a12945da4a5d94ba129424c8afe94bb2ba42508af4925724ac82990bd033a3faa48ec91d21d517162e385c501210f261e490ea94370e249fe465ba696196cadb49f580a2012c7b5485b926a216a4f9c6d70e0a1a24167438d871a255a4f5d5ef005e579a4d8c9b103263d8a4d8d06f03323cd249ac9351f423f6237ac6fb0dea1a7a4d4c5fb0c06198a4cac4a109322ea249bd05b1e96067c86149358326063c80e492ba74a3c72494d193032e411a492c2530591247e10f8f98895b12b47a290be91fb1abc01048d78e121c1435b9506919b186cb9048b98c361aacc2048b18d5a2822456c6af051619ea455c44f1f8122a60428424914704f40a48fe290bb051409c901090b7415c0ce8fee90430c0c52948198d5e1ab457b480d84160b22400cb6505b2316a3fec0eb013d1f9e09d8fea8f7b1ab435586af15dd1e0e5db8123166d040e3118102840f081c134476185d20b9c04846a18d4651120fcc24103f11a6e35e885d0dd517fe7488e830a5236c22e4c5c90bfd17562ea984c8b1316248e7464da3f21cec53c45ff8bfe438a304c417082202422ffd1bf0a5a471a2ecc52109d11756bfa90e10a4e43722e4c5c9124a437a2e4c5290a5646ea2ccc0eb01411626875852923950a4e2e682928b0f17e430086648b0b13fc2808ba68af30a5c1228a2a8adf00041dc83b3198913ce07288b089d74104b7b908289a346d48e9858b226113167898fa3020a3e2225dcfcf1e5a065482644b98c4608f433d44ad895a065c0ca8f60895b406c0cc8f2289570dbc1ba919688df11bc85580d51db911be06c80d31dd111ae7c38b1688670e3cb12425787260e3c33341f983f209a20e3c38b220906f6000837906da398208ccc75066e2f1a03ec1190daa01f434281bd0e06173ca1485fd0c0e17d425d84b907b219940368268837b1bfc9884119838e01f400085610026046461589f318ea0cdc5e3850b1ae504660e3807d0c0a12e41be8517023206f40b68d72823301f40e3860506fa145c08c850b04ad071e03e81c706730c746b541c7a71a01f434c86d50ac21a4c34281c70a3e12e403e955700021a6436a93571c22375410c83391d122ee41d390233086061c0bc8181021e346c6d48deb089e450a19cc07d0972555c0098189030a05f40c583391bd6000401f8e111baa346c72e8da9199e086409f805106da55a21f3c1690bad0f868d994f5225d0f661908315144601540298f0a80fb01f425d84b907a70c8418a827b197226c402a8f0a87a3188428083f711c90f3e27987fc80fb48f403e4287851a0a2c55e41038c3610d2079c8b9153901f624b807d01e6199cbf885a50dfe5ebc14383250602040c1e783d115da29dcbc18c2687a30f441d78a5c87a3188c11e83d90a063a1463f8b0a879f199c37f832506025ebc2dc97f1079e0f4452b8a2f115229ea1e8c623047a07741e986370a0231fc57843cf8cce1bfc192830124064e3a081c823079e040c53283af9d0a10d2143c18502da16ca081c9290c4608f46298c7f0cfa2b643f38b1881e7004c08180f304ae2c346158a9d178e1abc1458503003d095e009892b174e29f428084c517d103ce081801318fa2c8c6208ab117b601fc53184ff047a3214a13887110d21f3460692b10d6e13fc36a83952f3e5c7cb6d833518de2aac3ef85b705e203cc2c241038206095c0098a9d0c4630ac600804518be5014a7942578206004c24b825715e629f4357828b0c4608f4bd2867b0e262d4c0b0887305d653cc185873d18420c9427a882084af24ac081c01318fa3104558825709fe51640b08869256253ccc158c6e80fb040c20e82870d2e0fd436a84b9083e235c04380e5075e0f441f08aed14ee2e845f18c27047a18ec03e43e187c229a452e84350a0627ac942812087c30f64281945910e21f341f08ae113d62c2a1f0c6ad0a06225c03f804316e50f665698bc5051607549a1921d262a010c59743d1892e0cc41e883d914ae299c28093f528990f661e98501098a51345f28adb07af21c440c948c87a72e8c35580432f4a2ca21e8c497271e13fc9bf42878206107434b83f50daa12e420f88d72a82021c07283af10460f3c1438a7114ca2a8421a8121250a30fa1e7c50309fe2f22143c82328b221c43e6828715b22b9c4f58b18850f208ca2c8869243a08f431186d518fe0a1c180817d064a27d422243af8f1a1adc498902927fd0a1e11e8623051631fc17e830102c20c940c686fd00d1040e1fa84bb0972040c3148417050e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4c26140af9dde04640ab868d0d0a006c25e81eb01d205d43038605015e36dc2214119803610cc777868d0d0a046481b8c79261904662198eef00fa046480780d682331a34342811904a24c4438142519dde006c0748433031a12fc3468685097a07ac29285630aca01f4bf4804b2b02000401f86ff18f215441ed8ea92b7a32941288c8d1b7e15d208cc339003503a625e84bf0d1a1a1407480232d61006e00d84e11dde01f408c838f02ae130a349c18720451386777843302320e3c00d807d201e130c0a884e100020cd481181793086043a270ceef00fa006c219900f1a6610cc74841198bea17f427086630866000419a9027003661bc7488585023230aa270c01b1dde01f42fe85f50726199492184c280371a34342801b09c21c0c0c3956f1cb91386777801b02ea14942b1856500fa5fa4000803f0dfe55746cb81871bf649a4695956b30f2628c3498d931b3e357465498651b1e0db42704693aad6000401f933306da35040c78d7080373bbc25e84bf0a4a10cc2b1856500fa5fa400083350d1a15843428693113e1c0cab781bd0ff6006c6fc8e911a42113c7508001007e27e409f9332913f17f47778693086612f430386ff113e173c9968854913f15942fe86050c0e15842fa987130c61084b5b949504d11a4e2198eef00fa1a342fe86850d261c0cab7889f2cd651e44aa8def031925560bc8e5c913f10cc77785fd0bea19940008335204e1a4cc37889f1ae6154403e8522913f00042b089a712aa0cdc4ff4693886615442fe85f50cca3bbc03e95471ae6148c187966a88670624219407d896a01f2219ceef113e150c03e8c810d1a17f434287030d264e9c0be8d0d08665d3493584428867150cc0484328d273bbc44f854300fa062c0be838f0a86130c34981511a222c546d44d118a8651ec2194d0d8a8615842b187f130c1046600085610231227e44f868d0d0a32043814ca5827e0514688489f9dde32940be889e994b17f42b085f50ac65604118866530c1227e6408eef1aca158c2b28d0d00fa5fa4025889e8d271a3434984c3201e0544652489f800236c47398ddb1a42361471a821b113e56ca6b2cc811dde0e4c2fe85f50cca365c9218d651c0301f42614d659902359477785630aca12d4bf48ded03163802640c17d1901397600083350ac23972640ceef1902150c1c7807d1961320677786ff2ade158c2b28d0d00fa5fa43fd818b19023b6494d8e01800200fc6d88e731a42361466b813f1c09320677786ff0bfa17d432f80010ac2158cc378ddb1d3a15ac64092833135343677785371d2d012e02582531bd9232610a82131c01045e6d28d0d1aba3b2446481169ddf1a143468dbb0e093ba674685291cfd3a86c4b9371186137ee4fc8d9301aa32a26ddd2833129345e223844f1a2d250600085611282262419b89c099cf0e5441448dd9b7600021edc001066a368465488dd1b3e0f6c6734d8b9b1608446c74dbf9bb608446fd4d979d42552c10c8dbe99ef365caca8da4809701440258cf69cd300041ba83771cd13b66346869300ae094cc568ca49d975614ac54ec980020cd4aac4eb39d623a1427b8c649d6329f442c8c209d4b08c4c304d978292051c6cb4ea1aa963802680d8a11a0137bea4a84429b9b37bc1088dcc9c632a7c2499586897738c450384bb0f5a087c708803f278539e62c589c29cdb00e4765400d848a00324f6ca9f13da16a44f74e5db13261d421a4e578bfa17d472b86609a7701ec03c983e9a5734ec6cb813b1a5534ee09c81451a75395ec3f86649ca31224bbf4e478c7e370a722d5131b8535ae7a482a71ad538fe3138629296e553c3334e37890e4062718c7ad06ee0db483190d09c2305147084e298f521e4e3c98276995b1c3c9274ad395a632b249bc9370332064c79b4e11827605247f544bb8976384479e819b1fc538460c8818f1e3537ae0d08eb69bb3199c11b974d0c7e4bcc6e58dc29bab44847bf90209b97023404782f49b87199ca6a86649b770db41bb8e5690bb0a5c0064579876a15e23f3c8a310ba1f9c8594db38026089a6bdc21b044644526b5c2ad223d2c6eb52987316352a968458aa51dc1355e36a961f092135362fd930e9a470dc41bb91989a37346c0a28faa9a3742d40a08f969a1f14a4bec4365b0a60d9421a4ccf8d3a124254ec219043e084c87749cb93962a7263ac37f06f2432247acfc311ea471a57acc75160d2a767188af5027a3e0a44dca9d0b2a226a525c24503b111462288a4b199d228e0a388a29a1328bc51d82d91451333e8598141028a3e522dfc5bf2095331654f8b1122ae2afa661d509046218ac87c4cb182ba130a650c6cb19412fbe6588b93080e2fba658c3ff28b92b0e57882d9158531d657582d9157931ce11e96da98bf307c16c8b6a8f131e24bc148d98d5223622c8c6270b212e2636586cf1711317635186af15fd311e351973284df18e41374c2d8c8a09aa60bcb5918220b64623478986021e225fdcc7105b22dc25e7cc2322ae2d2a5c6cbfb05b22cea41eca6f22ae29023e7c5590f9d081e12082068b8308042e0969e8dd31a8c374466d8d5a225a201c14f29cd09be1ac855b085e4da49c18c2d1006030411d882b179e09ba1f4c66d25c908fe1ac93a083e3156c30a86a30b561afcc1e8b8d10e221bc4158837103a5bb42c6864f2dd2) (ReplayFast.packedGroup 6 0x2f7c5f582a317cd10fe93f980c8867308457588fd16950ca6194835c87b75ccc21f86ad15d50d8e09981310056021406342e18fb6580216fc6270cc50b4e9558f0a83831a8cb99886f103a21c441b86150c6216acb7c88170d2a5ab4b7488e1094608540e042a38d465ccc437881d0c6216ac1518816856f18ccc0d870a84a32f0c1fc8bfc849f549cb6f41ef83de163a103c00101c6093a0f5c88f2e65079e11093c883bb1af437541d383a626c482b819f1e8d074e4d890c0838b1a2461f41bd860224da08cc1b909f9005e09d8016822f1a3c169410f8d8e2e2207bc645040d03a632285c081af3f4c9e7406580763812025c1c5105901260a2891e8037188c0ee4017842a0b82008c21b107d000600d80650aea045c6b980170022000419a8bb90302408a00bc1b70023006c00083350ac2158c2b3804b00f2015c02c8d3b00224dc46d689fb03ce0b7a008c04b003601dc03c807b002215842b18567009227b400b852903c6132c00d8d3b00b2015c00085610ac637446f8856b13f502c603b807500f201ec78640178096004400d82b7002e117426440498036012c69d805500a6354c0ca8d04802f006c69d8059037a015400b80570092045c000803f1a9237d472d8e8d0272085c194858b015f03dc39c404b8022045c00d8001066a02bc0259027071e55c408b804b00020cd4c2180af204e0e3c81180110036132c0a88179021d02be08b80110036158c2b080af0bfe38c2057c0af022e0044000803f0ac217d42b18e8d1b5a39fc4fc8ee906ee111c0a38c27132635cc60d8bb909f653bc05888e912c211744268e60816315842b3820f03a602c2057c1170022006c00083350ac2158c2b285d100960e9c813841118f261fca3483630bfe33dc0f58a9f092630a45f18e65065225841ac89f90b2e3692025c11701ae004600d868d0d32012c07480110a7a4d5c8054011803634ec02c80550a4a627c15b8011082609444a08b1d0a060094011801b0ac233e44d785a91339004615b801b1a76016402b805500021a342fe85470022046405798c1088e37c44604119837a005c000803f1cfe354c08c8e60856f627c00d8d3b00b2015c02a81170ac63a346fa8e5b241639e2074c01b009634ec2fe85f50cbe03a2128c05900aa006c69d989f12822c7402b856312b625441ed849d1be103a6025811700020cd4813805500a615d4074825107660adc6d040e980a6016408b8001066a409c00d8d3b1cde34141d998b51265012e074804b0a7a3a5a128c01b0ac615844e48bcd19be2f4a074c4330bfa17d432f8575022e000419a9027003603a412896a48867012c00d988908650f6e00d85610ac655ca128c01b0ac202bc4ae850309f22eea074c1171ae5012e025868d2459012e08b85551ae6153c65a868d0d32012c29192690921012e08b85551ae609442a78cb50a4a1a3434c852308ba12442ba80e91d96192446e85fd0bea0f6c330804b2b02000401f8db11d063a7427089f91a1e62b4abf43db9d96237400d94692aba37b41ed4251800215d4128801b088515d608b8e9080cb34ec02c80570ac22354032456f80ea01ec2124547b13e006c69d805900aa15842b189c713fe283466f8b1c822f061408b817d062a36c46c281931c851386ab28cf7000200fc19a8db11c6a3a74c4c89f91af651da19cc0f1071e33aa0f5c8c91bc2087c6f2411783120ce408b81eb0316006c72e935931790ce608b801b03d60e4c9ac983e83d717f42fa81eb0cc213820f5c01b0bfa15842fa85630ba2199465a818b030a37ec00d85630ac2174476585fd0bea1994c2c8231041e51a43248001007e23746f68e1730ea4d1208bc18903d6045c2a185470a4a15842b38339196a237402582832852079c76583da822f06240f585430a8e006c000803f0bfa17d476583390832198472b983f28d232d4107823111ba37b40c58dfb0e8a1dbc0f58543196a23742a385251d9605f40d681168673150c27041eb831629b42fe81eb003600042b085f50ac615bcc44865f1d3a39cc66b895d076a0ce22b7c18b0bfa07ac2fa94d30036158c2b085d10ace07a472e41eb836e06240f544e18036000419a955b088702bcb524433803617f42b085f50ac619942e841eb8316149400d85fd0bea10ccac0831d08863b2c734801b000215842b195490ba20e1c3249429009607ac6d08ca91d92362c38d41eb80020cd44fc81eb1b8e2d7c70f44438cbe2c6a219c18b0ac2159c0f4801b0bfa15842fa85630cca174472e4117a58e045a057c01b0ac2158c61d80ae87b7000401f8db11b7e27e4999433993922f320f5c1eb1b1606b43b887c7081a37320f5c001007e01cc99987dd081a3682057c01b0ac2158c61c401b9dde02bc00d807d03d6152480741eb9dde01f40f580af00b2014c03d801b00020cd48138181144214fc744856f1a0224ca128c4471d0504662238a0e815f006c777815b00fa02bc2a4838f098502be3468685015e36ec38140af9dde01f400d8001066a158c2d286ff12a602bc0f5902702fe06046b981190ade42a42278d2083d7061400d411980020cd48138e0d1c5a374c7358ccd0af23462074cd170001019600083350ac2158cc4c8064815f1a342fe85610bea158c34286651d4a1c0a00dc001066a10cc08c869300361a34342930d1dde01f4057811902ae)) (q (ReplayFast.packedGroup 6 0x353413441bf87b606fcba683110a6e01020dfc0210866010429b86a12662401c0df46a180420f6c21980410a6e0c2c80381d310b61896af8969287930f24844443387b610cc20d84190ec2524a219c4330a12148c2a945e784fe4afc185820b0be510ce1ed8543292609fcaf2866687b7099c29b8021200e49ac375402189ee010425e84bf00420bac65c985e800f10ac96280070fd6179c9e8402189ee010429b93a90a12143427b8041096a14dc27886a100420e5c1ed862506061ab4146981718a62a2a1edcb57166e2d94356937c804349ac278912502c20cec1ed843310d21ab48ee8021250e2d62350c4f7008212d493585370d4205f442d46a189e213dc02084b50a1a14242a184bd097e1a8412c811f24d614dc65c80e9120a1d1412f93c10bad1d163228a192d3e240c2d28eb28d43096408f8c510d4231044f283968d43314475886ad13ca225c54944f783ce16e435087dd03ce16e435084f70a86106c20c82ed0e111a860f385b904ce150c27bc4bd097e19a226ac68905950a1e1ac8a8483cf1a8429b84bf097a12d42a18a230cd2169437f832506025fc4b2a84f10a1a14243de81030e3221a48ee921d0086079c41189bd2f762ce498a8a6683cf040c3de828703ce13dc02284d48d43010c13344c98082099c29c949304fe4afc18586a083cf13240f346a18be605f415d8f808cbf0c1c35043af8c4e171432f42678082099c1d793970a7249ec187827f1bb1129e31392be875f48f41334287850e314c1d74267894e1d14133947109e22d5cbf58a808e8b1d1425382670a1a13dcc4747458a12129c1338bfb1849129e13385090a1a13c42538bcf07d31d145aa830507d11d168ab8b29252e2ce21f4ca7f17d62ea4311823d07d1129e13385090a1a13c42538307085a1ab433b88591079129e35684a70d2a1af4183942c8cef108c24f86770d92314c528469596de225c54a4651a31245e42268fb089ab295444b8b2684cf0104284850d09e2099c00fc287072e190413f95d10f7a135400f83af0b4a199c3848591862604621d7c3af14b513565a597eb14e90e5e61287e116e1099e020850d09e2099c2a982a38832106c320811904fe22fc18095d12c2e0a8c1cb8443885a1ef427b844285471ef426489c510461c64022842d10de3024a038b4684cf010428684f10a7209fc95f86670c2216e43288267085a1ab438c804509ee21bc1518b9684cf09fc33385b90b9e169495f86111a9a19042c88697072e0c0419282670f7a07b44eb87190d2621c4434842910564ac43eb936917cd0e5e34a839709a91a5642c8a5689ab058c42c84d52816290a328d2bf0c22079c31244438886216453042518d2e1b54b978251029e1c2442196590d3d129e311862114b5110e36292a5084621f4151cb2728be2b2a0f5cc21100e0b645b641e789ee07060228b9a80830104a1f81e70082070408f8509184248f416c88068383079c020850d0886142428684f1247a22440f5922d0db2305c0e082a3165907061518b6f120e242c0e08b6a85470b64bf58a9483d722445cf8c23169630441519733183e21c436c864310722f820f3c04103ce07aca1f850d023e110c9bc88070a1a0b6460a8a6b174d07ae020943f008214340f584438a2a1b6c9eb8553077a0946991838304da4d8cb9741eb89e207ac3568b8483d701040f384f1245a1b64221839909e2058c26a880510e607aa0f3d23d00831d142848041184214345df862103ce13c418382510d42201a128c2510dae0bac3ee87050b4a1adc7428c6484a31ab408f97eb152501060f387450a1213c412888910081094630a83fb0d5a5ccc438883704a20bac3ee85a50ca209c4192830114110946b99886923ba0084183825087f718cc183801b14e909469578b3a83cf14243a28c6f184a14345e184f10ff62fec63881e70aa60fd434a8c6b061647641ea88fe83cf31c45e1952f10e220dc3ea862113ce278c29c825117fa39c486e91bd0c6a5e5495996cd07f6051c25381e68ff714242868bc3184a1fec5b884f10fc11fee36b82eb0fba1c142d286b71d0a319a3f0c6ad2fd62a5a3d3c6c328911d1628684f10e8a1e9c3f09443174d1f860b1833a8fbb0bac38447a78c420e5c0b1830724711d163a2850d09e21e9c3ee8bdb0c2a2b6438fc1630d5a0a2c38c871f10d217bcba747dd89ee1e9e5d581630f4e51c49c8886925625b7c5f647a78dae0bac38286b710451d16286874517562cdc14681630f2e2e6a3a2c4f10e3713dc312cb572d0e0a340b192808c3b1874312843485570aac6fe423f847e595a37ac6cb17fd19b65a28beb0cda29ba307c21f0f4e0b8a131c2630c1d1bae0df912480030004656469f8002536234cc0011985100e00084028d27000437a465b8002196a346c001300516660008598898b0004262424d80020932342c0012b9d198e00094e681530004054460f80021f82050c001014101a60008068857b000415e44f3800213ca051c0010145181e0008d368c0b0004a474481800212022ffc0012c5517f6000924c8beb0004b1b45c1800256da2c7c0012b8115e600094b08aeb0004afb456b800253922b3c00124b5159600094ec8ac70004a75447d800211f22b0c00124a9151e000860e89fb000434f44e18c2a5f32264c6230c422992251c9df24f2213a221cb3917d2) (q (ReplayFast.packedGroup 6 0x14470c81110526456406d81ab0a5a0d5c3a340dba2aa0dc4149915901f204440e08e192496036c1abd6f1069e45421a9c25f15a5036e06d803b315d0d3e29c838909e50a4e29495a0852304240d38e192b9604b4046829122a20a4cb1a9495267a13ca149c1e722aa0a448a882ed2b960424096814f1f4a04cc1988f57019a06440cc9067227a0b145698293064714a40be915885db0ddc1b89147229a0a8e195949e852700ec0e09332852304240968085052244f40c9819920ce4eac7ab429183ce45541bd852d021204b40a795cb02660704162911b15a6013c06d8f7b1f490426082906703223d5c0d380fd1f4a042408380f5005600cc0f3915500aa38640638089010a03948a8852d06f60a4c22e8291090e568492591592de2099c1a487250f2d0a4e098943f0a42148c119c5090aa9079e0e081e70466456c89e95bd2b5611d44679067006600ac162819122362b4c7ab804f292a031cae68eeb01ca50fc8a691510a420dbc29b8759076e4562128c0c9018d08ce0f3913d28f207be23a915a83cf064c83395bd22b507060a28139027e44e48068fa501fa59720acc0a10c4e52ea076c5272395039e1fa9214818714dc133401f896a1b5400f89d90d0e624c38480c30b22199a061c0c3096a007c38482330daa276434398930fba0bcc1338cef1059030e25a801f0e120c8c25a801f0e12056433398570832106c2a08a130e8a4cdc1768250803f16e42e680ed0b9e039c2e681b1003e001c06185711776169425a84f70aaa2b44003811906025e0c52d40c38b9e039c2e681b10382007c2dc85a50ae212d400381e717222e945d189390d5613dc31d83990d8a186c22d855501220fd409a8829069e0d4c1ab829316525064184887f0e4e250c41580c30ada07bc704429385da049c6ab41e78382173c07385cd036216e42b884b5000e13e427b85550086046418084428383007c2b89511000e2f445d5861b0381007e149801f01ce17342e79511096a001c0d881e70aaa010c27d82a283cf173c07385cd036216e40f342ab8f7a1c62149c5cd0b7203b64be92a72541007e2e680e70b9e06c407385b9096a007c0f38554803f03b407385cd0b7216942b89511096a1a5c1fa841b003e22fc6ab834f254e1a7c11d8293055631ac6338bfd0c7218843e742ab874a2fd41558bf6874b0e5431d83ef0fa64bc493e8749104a318a149cc1f184a2f843628ce6803f03b407385cf19de049c25a9511000e007a076c4b509e2173c07385cd0362116c61b86e50b7200142b895110a06263460e8c1f15d6309408c8301254a2c8453a40e78b9a173c2dc85a50ae2544425a80070d2e01540298029004601d403b8745125a0e9407380ed0a8214e434f823b05260f7427d8503131d0f767878786852724ec4998951129a251427c936b0c76156c30d897681db001c2b885a5096a24b4a8880e700aa1b5402c84910d3a10a42dc81b70aaa13c4076893312a22514362842306020c2444588f681db12d40db855509e2001ca8885710b4a24b407380550daa016424884290b7203b4180829326f6200c402894311024a944d18dfd13f50a4e4ed89dd131e607c95240ed896a06dc496805500ee01d402985cd0b9e3c3c22240e792be26dc4f488611415001e9f180ed07ba104c31484bf000e60cc05e8292800f03b41ee85cf000e02f448240078df603b41ee85cf0b9a12fc77184b5092e039c20985231072260c47d896712c6001c4b2483980b25b5237dc6d10c7e1bec91b45af80aa4192073c0e701db0f742e1850d0b5d039e1ee85c30826039c07680290a1a4ef425a95e52d46265cb5386fb862a0c9a076c0e707ba173c20980bd0a1a30da073c3dd0b9a173c0d8850d07ba01dc076832701ce104c14996a681db1b5c1ee85cd0b9e1bec0768839096a579418d899690731b5c37d83230e091bee1ee85cd0b9e1be437d81b100aa015c4f943dd907206e42098b530a1a18a41ee807b005220fcb1c8348907f009c03c81e29073104c5a9850d0c520f742aa883900f200a401396a303c61e3241cd7a9082614342aa84bf097a288a416c70906461552396c6470e59205e7a882a91e4d1ffe4df84ec8ff715ac93947e184ce153a3cbca9f0927124c38d46859e821a122a6c2670a99091e31192052cca091a3a2c05520a11c6e576965129ee21a48ee8745185e0c1c38d4745aca253dc434921d14ee4ebca1f8b4c8e374abc5f146178c2e5b3234ac6311781184634a8bb70c2248f45da46118e362ecc5c986350d2a2edc3088525127e24f40f8857f17611c6e5678a59172608f431186af0d2a2edc38d86dd2cda2caa38dc695176e184414597f9175a058c3cb8b9c8d431a8c35e91f68d2b2e4c31d83070036296233bc0410a9918465678611176e19b6183865591f2239c43491fe8c2318445678baf2e9a2eccb048871247a20dc5da8b93154e16942d582d11761134e27a84d28c232cac56786af2e7e2962295c52b0ca9154e2ad86cb177a213a264c5ab136510ce1138a96872f0e5ca49827f05ce0ba467792bf0bce199c3ff84c90aa50fa63519528872f06fc13384b70966150c01086690b4a150c95f86270c221424286849709e210cc1cb866d060e1a541f486ad085a19da34ac8910d290e5ec47839718864d9c64344338d4610cc35e95288867623c38d839687b7) (ReplayFast.packedGroup 6 0x2c6014807b068a0164023830108ea21f43f6887f1056015c14e85a501622a8c3088951126624ec7f3844719410a761fc85031346258c14e898887f318444a8884f12650e9638e83a50e3a0fe418081210a420164023871d005201ec4968345092e24c4205894d23de25b223ad2d5255e25c2221c73b0d5a4bf49df889c881727dc4f7871b119a1ab438844018a061c6a1fcc50f02d90fbe02b80532ee90f9e012802326390f7602c80550d22333a1c1c383136d0e96278816c8707455c480437b860e4aba1bbc94709950d7e285816c86af014c02a802500460f9a1a9c62b2e2d02de292807700a6015403d80b7098625944ac84991ee502de292807700b201ec3a284cb008e251c4b880b712cd0d3e1a789af094226221a7d8210932273219ec05900ae18f4b254329ae9a18fca4e805300f209fc18793ce86474dfc38b42ed8c6a5f42167c62b1c350ad6809818f20d10a4e2da96c281d703ac05f4291a71e613a128c8752c1107be35a970a83cf18fc2fe41db8c6a0e541fc83f0838314049c9887110d221cc3ea91dd0e7a2cca0ddc1c103762c1c4258b2515ca0c1c31d81e68383070440381bb160e076c5928633060e079e00d8a3a83b7201c54f943f271a0c3c5638aff02460c0c572902107fe4f94be941c183762c1c0e08b25153e47cc47583070c8228ec3d788f902c221a432594650a022b5a0e0d74d158e0c0c31f92b915fe048c8f9830f13164f9481041bb8cea2c94a1f938d061e2b1c57f81630606048c0dd907283571ecc43f9200830713d43858869256248742694177828a053606c84d882871b8cc498606825b0c5c0554125a18642e483941098ff611ec93540f98a2e089a06dc3d729ed034637192db04164764322970304860d7c2ce8d150252513a013c10522e1005e00b80271eb5026618c80aa804f0c7c7a580171eb601547938313032e3d9200bc05700aa3c9c40b8017004e588404c8f10804f009c03c810901a1005e02a8f2700b23db403b807b08ba11847ba8f7d01b6005a068c1e31e9d005e00b80551e4e01647b684611eea117402b88171ea2085409d807700f604b43d484c70dca0b8a00bc0551e4e01647b684611eea117480580f9002e015416a805700521b9436b82cf2c421a247888703052e04947a794851ed1005e07c801701a104b602c8f6d1ee20dbc02b8055102e22147938f7d08c23dd47a8821502760cc40bb92cb1e9614fc488840111f5034602b8055102e22f200bc0551e4e01647b684611eea11747b8900b00b23db41b7805500ae0b541648f271ea2085409d83310dca005c3d4888301a24b2a092cf7100aa015c16a82c91e4e01647b68f51042a04ec198803f024a005c3d495f901a305dc068831b1e95049602a82d500ae0b3c084906d1e9d042614b96211e2103e602c8f6d00aa3c9c2308f7500f601dc22e8f7d01b714f426140998ec6049201dc099216200ec80680f920ce067406d40f9813242c407c96151ead03e604c90b1007640340d080da81373804265403b82de07048a8817f1f4a00ec0a1814122aa44e41c78108807705fc7d2906701f207048a8814d00aa00ec89c873f22ba04241c7809a8213419c18c81c122a203bc02a87610211026e8aa837f1f4a023c1c48383228e5bc48a681150eae1d743e287c1067a15a4c14809b08ba1fd42d48328813754d4096403b82fe3e9483380f90382454416a81ab0ebe1eac01d836b071e0e441c491552de245749a8963d0fea0a8422e9462807707048a880ef029a015404d8091007607bc3f8403b8076451c0a6805503824544077809120ce06ac3af87ab05aa05fc7d280f922aa5bc41bb81db0542518c22e87f526a2255c0c1911a8077053402a81c122a203bc048906703561d7c3d5817f1f4a079c8aa803b02620a840edc0112c7a43dc118915c8077419c0f3803a83070a9406dc317227900ee22e9155029a01540e0915101de024410781ab0eba1df416a817f1f4a03e401d915b05da12148a680512596036c8ac844b0fea4d44118895721ee446c008829703b60a842b4911d0255036e70c834f0306036c7ab41e783824544add915a835705fc7d280f9038245440a6809b022a06148ac909d28fa0e240d59154838305fc7d2814d013605bc83380f9063e44e40a08181030a3bac8ac83b7104e1d443ad811528fa42748aa838b035728840b9c07d099504260a6812b005644f40d98108822308bca4486b705e904260cf80c71ead036e0658eea81470e444ab409b836e42c404cc1a701463c947668109201a456cb1a915101b60294128804d218e070470a81ab22b23b449998111035a05cc775876d0ee20edc98f87c7287202d4205840d0c32026c04c96e70c6a21120d5c0a3034e05f47924173842e097c88d41118146069ca4a8ecc821300ec01c8fa502e63baa06dc37b06de0dd48aa914d228e11c49fc40a3a2b6079c8aa80db20ce0c8c0f39155052212148a692691f4a00ec084837100a2070405193328213034c0668eeb292a3d5a051c29108fe121c06d906702123864051913915a6088c54c915d2b5a159c27e81272b8d028e148848708fe12140848e192c064e644a482b5227a446c0cc8211042e3d5c87b915d0d26028c04493aa81b7079c1488485229a1174084819103263d5c89e960306a6036c9348fa481b706447ab915506e2)))) (q (q (ReplayFast.packedGroup 6 0x102e00b87e0872f005c1cb43af802e0eba133c01704cd06fe00b81be8043005c0104339802e0ce21fcc0170e7d0fbe00b85be87db005c2e243eb802e58121f3c0170c110f8600b876087bb005c26241b1802e06c208cc017023106e600b81b887b7005c2d943cf802e24321d2c01714010e0e00b90d486ef005c6a7435f802e350a1abc0170cd10d3e00b8d2e868f005c68a433d802e344a194c01708710c6e00b864a8633005c68342cf802e33f2156c01719dd07c600b89ac834b005c66d416d802e33220a1c017259902de00b8cbc8163005c61b4091802e241203dc01717e501e600b8854806f005c01b4077802e024203ac017117d016670888a3216501568c4852d2305014e1ff88e48053548c9af40258c6a07c2011c9f12cfd005e00b81b700f1005e00b8023004a00a44dc4025804a174c0294029804a005c01480b1034a008c38e80590a3202dc8da4053804626ec012801713aa10bc0588029034a27bc31b855b0d8e234435793de802f005c38d8029002e1ab401189bb0856009405881a513de18dc2ad86c727be234200bc023004a1c7480780170a4205b200bc02901620694011802507ea01d4029805500f6270c362841f0a16262400b84ff0d5a479c7d68532805300a4012871d00461482014c0230f2e0d3c03b80b130d2472a011c0550046014c01481b703ad00a602c80550046123403b807b06ee00a401280b102864b5491889ef055a24420a1c02913aa21ec97e871a805302c403a807b084a00940148811101e4a448ee92d5028618f4446414393ba25c427a920c805302c402c80550046123424b83f500a65e9c29a4023804a1c7403c81b70a3e008c24b8079036e069c01280b107ea0b3c0b080290a6a204440791f923ba47d2014c969060e18ec00d88a08047009438e8079036e016402a894b07ba0c640d380b107ea008c014833d0e1e10c449681431196220418d87970e7a0ca219ec0250e3a01e40db851e865313fc2994319a856147a03cc31900f10c6e03b8059004600a402a807b099626bc4a5814307050c660b092df00490b3e058807500f653cc20f416d80b201540b691ca855b01d403d833d0849069603a805900f6011c21240578e76516a012c057004a069203cc0530b5d009691e8329036e0094011805300aa01e418a93970a2605a4222407980f602c403a84210a1a06dc03b80790a9e0ab44cf9640855b06dc1ab407980f601d40db807700a6015403c85131e1e0ab41898444855b06dc1878324834b014c0d289b700aa41944fe81612e7a22d20d2c057016215242a0874513a6016402a816d00ae02c42a08549239505b664791b4818b13fc8d6405780ae02c403a807b0652109205bc9dd06b2259a02bc9f7034a26dc02b80c513a5015e4db89f7016e27a427a80571416048443492b102d9015e4fb80b713d226dc05883f5055a27dc05b89e909ea069402b89b7016201d403d84a5144e170c212429d8a32473a02bc05900ae16841f08a16834b23c44fb80b713d213d405883f500ea01ec35781a5053a285c18c8427143e0f2cb9986150c6226dc4388987106e289c32785a5059d0c660d280b701620c6c287831907960b3c513431b816e069405885c3144e0c664f489f707ea26dcc1082ad879e260a14ec05900ae0a742da859e853b15bc05841a593ee02dc4f484f51416048443492b1136e05b6b8f8982818b126427f900f239102de4fb80b100ea01ec212841f0a1602dc0d291ce816f18a44c18053002e5b2429081610c82223445a8a170ab618e41f7894f06160c042d2892f2606188c366828d0f663fe441583ed0b1902c605882ad016e287c33688e2816f0ab405b83a50c6605b42788053002e016402a831b02e20314055879d06320c2c7e586c90e4221ec94891f907b60d1c1af82a905390f6e4b48f2127b25b244b343a582da014c02a89f7063605c43ce83ff13050c6e029805503ae0f9c83240b7855a06dc05b898300a601540db906502c227f405b980d10f647e49818894855b02c418d82ad074a50fc47d8123271a25921d2c055061e408218dc0b1055a01640298017061e0c6a156d49d06021cb4368805300ae099413883a50602014c02b82650e5a1b44138943f293a0ab41818926855b0ab431c83da855b246c1a382ad06bd0f6e5e0830312450e964ba89710d2a25ea058c0b107dd0d7e029801700b20154bed9034863746141f5917e816302c4194831a868f014c00b805900ae44a41f5912c8637260c0298057016e0c6c32083da816f014c02c9389002e015477b819507d640d2058c0b1060202dc957887b094e0d1c39d86a317890d1e05884a706024abc43d873b00ee01d4014807900f6281409084f1257e18a44ad83471e1a2a8a14ed16d07d6459a05bc30112f6514c43d873b268225b4a898971112a18dc180801a81630c0402c805700a6011c05896d5236a44c48e1847512e2162c43f887b09a2250c39d85c312da0484355861b0ada02dc1d98007126502de4b480b712c502c602c80470e3a0c04058800708ea21ec1af84cf053a1c74003835f00b2011c180847510f64a441d28443131d0e969b592950c46226214ec96725fa258a058c059008e0c0423a88810e7a21ec39d871d074a007c291801f00b2011c180847510f61cec014807b0a120d1449880b1024246cc4e08d8713f5) (ReplayFast.packedGroup 6 0x5edc6ac84770bad09e66a28da303eb05d417040b582fe02d40c483891cee05cc0ba853d203d02d601c817f031211bc6d38e0b1d16351c0a3817504420dfc0268d790a8e1ce2039c09d00b2347c93481f5016a125c0bf80391b220354694804d00e507d605a814905aa00e4069818903ea09e21e2c4fb0a060fea0fac0d303ea15f213cc5af1d1508760a280d30abe1564122856d03b20e9c3bc876d0f1e06b413c85250c92234a05ac0b502ea08741aecd4505c3063c6ba421d82ea0e240b9853d26ed02d616a803902ea05fc6ad90af1b56364469480970a8e0354026813b0e9a1ce405a8373074e577c6ce421782fe36ba0bbc05106e205da0fac1450a5214fc28381ac81e307d4150812a80e736ac6d181490b01016674d8d1f00b205fc0ab83a5045a0e3c0788f33063a335401c8073042e36746ca8d991b1a36240ba88a71ab634a409bc097026d085e66a8059063a085c70e838f01e2055c7998de9074a08b46e2803902ea35b404b813724d234f209bc04f0abe15742ad813701f65b9210bc1751b060e3c0b9853d031e352c4538e6280e7347c66a805902fe055c1d2831d00e636540ba8d69031e49a469c407380e636ba0b9c15702e61fe2039c37300a200e4107855d0ab61564069814500e61f2c41a835d0b6211743728ffe80b30c7410b821d00b232dc6638cbf0b1633040a4853f0dce0dfcacb87db19961fdc2948f2f095d01660bf805905c206242a78e4d0546398a170ce8100b21c2417083c5153e1b9c71943c59cc612142ce93f91b310b863848e330dce2a7c0c4858880b305fc01c80591caa388469f8d9d06fe228c02680d30b19016601c82e11b3234a46d18d9500b20cac026858101963394af3926304a65eca170c5910b3e0b847248d45193206541e28cfa85c3034c01c85a90656565c2d7852905c234e42d083d5992a0f161ea83cd078a1702170c2e108ba579a2d4ce1d0b5234f22d7ce2b1a8e16a602685808b3f034c01c859d0b2216a42cf8c991a8a196c0ca8cfa8b53325469c865b0b430654678459f8b020b84026845d27f234f22cece810a523934acb8e8e8b030dfc2c6421d842e392c72f817f043915f66a8818f032a35fcb1a8d028a8f013401c855f0aba151a10ecdab02ea35fc0c78e950546354210bc31d01e2085c6688e4b1cfa38bc01c8389029215f410e80d302fe36aa2bec21b042a375c1128df6843b0dc4028855f0ab61d0c05785710f0a11746a8814b20323ccc15081f51bed085e18e80f10abe15742ad83730afa0e242c08217196e331c111853f105e1f143c0835d0a9a117464f814b20323ccc15081f5195d085e2c8837300a203c401c80d31d0216342ce8217043a378c1128dbc8b3b01441b9858d0abe02bc2b8845d1a72052c80c8f33054256946f14591828a051c713458d8446555429f458b82fe329a2c0c58102fe368a2c0c3730aba156c0bf8d950a7e20bc3e2835d0a9a1174ae58d288afb0dcc2ae855b1c3a392429f882f0f8a0d742a6845d2b9634f22b8c04d08c202ba2b7c529069515b62af8559048a07643bd87511a1501ee116807a8143180c0504567871e1524510409d8302159c6cc81791ada0644679809d2bdd159ea5e883a87d703c41f5454d8aba156c230835c8a8f025c07d8734815f15742ad8371015d0726195859329ba57b42ca81c92cb2151a170c6e706fe0b8429f4235846a050a29fc55b0ab21b9c111837f0b6114ee32480408a730e3ca5645358a3613b4300966b0a4111162db84448a4f3b0475681951dc1146604880410161134628c84f902c6146426894308a3315a441144f785164d0a26cc4f90e3d13464028873304d07ee0fd81ce899f1a9c35486a515dd0b7e2e182de818714ec06144c58d465bba1a1c50d059e60ccb8b8343017a01da253c42b0ab61b2c42844918d02583223fc3ff164d10960df8554883b10945ce845d050a2eac91e8ba9061e011c20e871b25e62e942d593970a2642a220ec047172218d41428bab247a2ea4351845d044e0c3c324852507fe265420e918127ce2e941818b2905a216947738acc88f71b142be4475860e006a222c6b727621f7c4ec85810fd20bc47ce4047808e2e9423a8ba90d7e2e9c221844517560c3ca889397173a2e44289863906b22de49ea83fa88eb11d42218ba7037211ec0218b2888f7011c5d28307254a21ec8fc93af14ad110e2218acd0cda11d691e8baa888b011c5d286370d8a15f45664443888610969c6842488871c6c5d38b9d098226541428bab2e9a2ca40918979207e549493d4047808e2e9a21cc3e12925011e023842597560a163368acc808f011c36f8a90808f0a145d5974d14ae0a145d586d9159a011c5d48b29246e0c0418a97252eda2e8a142cb9d159a2e449ad887b0e76481c52b4047808e577c4988ba3159a186c49c94f707ae295a141c1b90cce155414282830121091e11e82468843290c8ab8a7e87f72bac1fd8421184a10945a5974d184210e4b0443fb87f63094212943f16950fee1fd8425169510e62108c2514ea48f4434921d10e220dc38d861518462f8456f8439275e2d2a21cc5a50b560b4460f43fb88720fec610443995d610e461186bd0d5e59a221cc1b90085109e975887529ed109657586af2e7e29d2210c66d15d50346447983c802f005c06840c3802e030a20fc0170a99)) (q (ReplayFast.packedGroup 6 0x8bc0d84275ad520d141c4854a839f12fc1af98572f6a087425e84e70d3a27c41178a13039e0c6208dc01f0a7a159c08d9331047358d40eb411b803e08742b3811b031a14f400f80070ace52d42eb804324d5046e934853d097e106c00f85670bae031c015811a8463087c55793c31f260dd41b782a9224508762a280208437155410bc04304cd084603985752d31083e0df855083eb08f445641f3847a058c91984d305fa20143388873277d07660b1945b039348cc43492b109a5070e75e8195031e3aacb1a8ec4834b541cb91866683372bdca978ad883130a2c19695008097001c00f923d084a0fd4025882315d22bc4142819b15b5012e0c4804b16022b9c56c819b872a1bd20c4cb131d0a2b52025d2a510fe21ec415873b2a5e18444278aca80871904021830b2c9a09fc175977907b6012c33387dd1c2608e403641739a4646841b691ae82a71564357828b08561d2c27b41458a42075a0a1c437066504f627a83fa82771a2458b41378c560d0a050c5fb014103f635488da81f7133c45240f185be3912074c02b090103366b58dd4816b45848c586e7232902be34084d4813b03a41f780910e11025e23e836080e7055cb2f40598daa01f438240398082153a00cc1051291000e04e8d1f00b239340019269072200e400c807302ea0e0c1fc8d5b01ca066c672407380e6157c2ad8559196e365407781530146050c6f1820f046236f412281d9019a1dda039c0731bfe36540a981a480e705541fc81a51b21006601c83910032025c03980af2c6236f2057c155034a58c46dc409799660fac65b4073834e0e44039817502aa0e0c0d280e5140d01ce069803d027237fc32e81a502ae389c0ca8cf107aa38842b8821104a6378a00cc55f0ab203640398219012e091400c81d90ef61d4405781751ad102be1c881750706039409d4097872232dc0ba8383194603940c88c9a80e705d40c796311abd00e61c88d3902ea0e0c1fc8d2501ca34a40c88cdc8033157c2ac8219048a1dfc44340039c9a000c00c803902fe34a201cc14b034a00e40bf8d908073157c2ac821f0b16025cb188039048a07643aa9866807305fc6c440198722051400c8c9f01fa052c0d28cb300e600e4657838d01ca326c0ba8191194501ce3c0876b0312332c09b856f198d00e610f80f08033051401c80d3003201cc05a814b034a03ec6ef8215015e380c1518e0e81f7051410f80fb0a520d2c3b5876d0f024c7c09e81751ac6221c43b8db5074e15ea09ec21f029603f4078c55f0ab603c207dc18901a600e46f980af1cb20a8c74340af809e157c2ad8371015e1d0c22e87852952406205ac019028a34c410a80b4819b1e040f940b581a606246a385290abe156cb7981ac80e700640698039028a0b540e180cd016a03ec69a865d034a06246a38529035a1dbc3dd80731a7d03ee0e18d2d019a157c2ac824503b21dec3a8958302ea349205ac0d30abe15640a581a5071a039405a817501f609140ec877b0ea2560c09dd58f19c103ee67681911acd02d60a5838d01ca070c67481910169033610d81f51a5a052c0d24019872200640b980cc80330064066d2691a8901c612287c8803314f49348d4a8007393400c82170006063c0ba8d6280073934001821700e204ec0e1831503ea0e4411580cd031e034c01c8571027a06540e480fb069507266b3963519d903ee3b6877902ea157c2ac80fb1acd04f62928529032a04f412f8cfe827b565c1e5962519e903360c781751aea055c036819519c102d60ba8d5e80e3070c001821700e206940fa813d019a034c2af8559048a07643bc878f04e901c60e18217000601c405a81f503920cacaf541f58436087c6dc41c981a600e409d85711c0608746e440b582ae381c6e7821f043901c60ab81c30006085c0fa865d01a600e409d82d5016a1f142a380710ae2398c039c595113648644324071823a0b54038821b0a9a324c6af80731b9102d606980390f4602d410d80cd832e370205ac65d027615c405a82e305420a9c64b81c91c7102d6372889b1cc501ce1958593039253742ff8889161d000e00c8391195e08ac0018ca701de054c03b4003803232bc1158003198e055c03681750be1000e00c8caf038632ac10d803d027601cc659831519760a9c00180cd04a6326a039cc91027603642b8800319820a840e440038aba156c0398cc106e215c423080030ec901ce195859504d9006605a8cd500e61e141c882790032025a07dca4b1abd025e0ba817f1ab5006601c804d0abe157404b80fb003109e601c80730f02085409d804d01aa1ce43b587a305520b8c09b8175027604741ae84a9069504de0b98525069502d605a8cb3056a09e401c839101de01dc1188db902d604dc6b342b582a609e66c8813d831e05d46b340b5834a054c18a8daf032e3902039c2150abe156c63640599c9a016404e8cd480b3027402c8d1f00e649a405a817f04f205d40aa813d1b22359c0c78d34827b355406a80390abe1574026813d056a025c0c780fb1b561cdc1bf82210e810ad609e83891ab635fc0ca822119c215c40728d6f088201da13cc0391bfe38bc69c88a31b2a0354110837f009a1ce42a381951ad258d467840b5816a13c41c4817f04f205cc0ba853d05c20ad46ca42e1871205cc29e817502ae5a6401996a906920f3416787bf0d6e) (q (ReplayFast.packedGroup 6 0x39c5228a53250e21ec39d861529ee28a2125d23d1452092c5298a510c2a15fc52686310b561a8c0738a4505162f1ca7b424b94a21a8c319861501ce291436083fc81cf009c0628a490472291c27c8a42804f009c52980e7149e18540628a490496291411c8a47252a2902125c02714a6039c5278a4126b621ec39d824b2e65039e0628a4901ce5f0451f40e781ce2914125802714a65e84520424b8d5a290a073c02714a603145248239148e039c51f92971481039e06297c11491009e0628a49004e212c5234027804e293c52081632dbe200c41580c514925444522830f25e62de45264027818a29240db8615004e291c5208647061e59f49798a4504de2932062c24b01ce092c06286db1521092e52981e78cda28a2062c0c501cf0d7452740c581ce291c062829e81cf18fc52284f514820a7c1cc84a114860a1c52686d926e5031652280c5147e131452040c59482039c28580c481cf18fc52286d901ce04fc521975f3031039e36c81e70c7e29142da82931486092c23189a91026039a062ca45053e131451f862909421b942928a4d109a0d6452184c101890d765208647247a29443519381148e4ae4522858314850d5e320835f07b219820fcc64107b207e2076d1cf01da470a1a5c56b2d250d262688b188687510409f433f82c25b22172ce2905c90cf60a8866286731be42c7432d98e621a214fd23d14a107f6bc181d50c3e1acc11e828b0f661ec44a1878b0f3647c482a982503fa0a7c1bc821f224d0ca69d58fb8856b0a2cb84428f851608f415a9500840710b42178ae883d71b4436e81ea80cf019cb9b88ab234107ee1d1860d0d1208e425b82ad040659646ac812903f600da054c65b015257ba140d51d0a220a3c14042e386025402170d44b2b96063210bc21d042d0a1e365828685bf144421892a106325d9cb3d42db872a4a64a9742b5833a0bf2118c23d0f6a19e497c4063836e018a013c0270a2608c2154c30f063a576a147c69d051e042c19e42a79082277a14acb8f2e7e2aca11cc5110a12547414a85092a3a06dc288823930210a8e066811e836b24a487540278a221424c0780270c921444a8d82a3036a152492c848c85474a849a5851103ae009e32485090a22546ca8e80272b3a12c49b04295804e567420542858e2a1c5c33786710bc64bd417e40ef872203bc03b42818dc61812134c28d060609a2135c8e70f3e1e9a134c42f0bd660e42179790805318540144249900e29f416c8a4e8487192433b42418026130211fd50926de1982054c641015108be1328e1301463132109c55709dd04fe117821316d204fc5ae822d2e822dfa109c13f16ba08b45bf8213170654445b984f503e610d209fc13f045f084c5c1413f845e149422e8913122e2d3c24c842b09fe1ab491e8b8109821b04740843502064efc1f4886f10e61f8c40e82950e7a114c22a86ed242a14c41ba813f04465fea117cb7304262e0c117923d170108be1178b69045a2dfc1098b830c7e144c1878730845f2d3c27c849d0d8208b45bf8213170618fc59f828726720b6c5be422d845a2e0c117938d044d08be1168b83061e08bc5b9822d170619249798b7d047e2e042e885ab239a12849c68b5c847f08b491e8b828463089c205422f845e2da459f8615008a2d3a117c22d10962e0a116c63308ea10d2109c66d1581073e6be90da839b099c2aa41c383863b720dec0d504ed04960de8124834b3f9c12441658442084c899414380961c22097c649115102a612180a90bea09aa08dc28f2edd0466a4a826480ab0154860404180821552033c22f2e6d012e0dc821b0836106403a402389e2019c0258007083a13ec1fd85b904fe09e4011961680cf13c413c806680f705940e6800080cf13c40258007083a13ec1fd801f00ce10641b386970c9219040a195d1034a04bc08c811b050a1c2432c807b04c6166427280cf19c649a472784ba828710640038a3707b212fc384412f8362173cb3140678086019c278804b000e107427d83fb08ae1b9434b801f0c92050c2e685cf0b86541ca6481b10162086c04286ff0df21bcc331864105023534002832510460c040348c35025e304c5f389a115e230c453d8b212cad04be06484f1254a21fc41588250fae5ff40f6826901be3bb409793b9155e4f0c11882a91e11050e278828280f71964320869f02860ca412081f080cf13c42d282830b4a012c003841d09f60fec278841b0832019c25f853d01220c6403d89f10276008c2738f33045a2d8203dc41b012214f419c81ce80cf13c42d282790e11012e0dc84f10546155413f827900ce112c2238003087a112491e801f050a05b42dc85a5064a0c04021807b000e140c0258611047e2cdc5eb84a3173508fe021923d0c22043c11f975b123221ec2f48ebe847f2cc411f8b268547125c033d23d003e13c40dc8279050a05b42dc85a5008601ec00385030d5a184421582a300ce4bfc59b40678856010c1538b3100ce2c9a153c42b0d5a4bfa151c5590ab62f2a142c2850a9d09e60dc801f05e60bc413c82ad2bca086a011c6672f6a008a117c44b2fcd01ee27885c30f1a01ec384822f04f30bcc156828280f701ec2e184bf097a14f41ab42759d4e3aec0ca8ed280f7001c498878d0b8613c413a833f04f201ec142c11b0aa101ee3c6854900f65fc213cc54f0e12) (ReplayFast.packedGroup 6 0x94c93482a3024a1c240be823500cd06ae16f8307035620dc32a831d062a0c8498383150642430c1388a39146a18cc15b86150a550b7e183864d05bd0a9654b8b0901ea319a149c6d705a2203477f8f4107dd03d635580f4842b01f438441c780b2148207ac1d5048d02d601c82a5062a4bcc18e832104e209fc9c6872d287e0854372829304a603344678e3702624aac099808d006203d4433886d278a02d40c981c6842b047c0138695042a2dd2152c31d062a0c84138827f04fa4e34a1f923d153e201c30a829304a606ecb048871106e0bb45a28293019a57c409942a39e1656f409242158c321a8c902869510e25aac5a041c7a0c241ac7c8907320be085415298828073071c01c8315064206d4a2583c8838f021418a832107924eac47f403986420c541e48039062a0c840e397e111fd071e18a8321036900e618a8321036a00e43cb82a3038e1b8c0938129062a0df419083a30742137c01b858906b6486c1d242a388620c5419082a2838f10c418a8321038e0a8e27783a3259e074a0e3c0390f2e0c840be959d0b1100e6218831d062a0c8498386d500fa01642458709070e280cbb9803882b70234501414185920a8a032c16f030206140bf822900fa06dc0098321063e056c3cb84cb2c920e3c1c5838504ae071c2c290851e0a45d47e291c123664694235814100a20192114c1b702b6130c0b781b709820e4c1ea8317063e06140c089f10a6a176411443d5862e06dc18f84c11442508c1c989f1030a05bc29a43cd8a3a3dda1e5cc430d5a2acc311823d240a21a490e81bb2a0222b40db830102c206ec26c8f81024a31c4934850921950e5e447973e871b10acba543838c1a5c62025c6ff009506c60d8840a860b08f418242098c0218343718495091e12cc953820923ad07160e28393027500e6343868100720c8418a831d123a235c1c19767259e23fa1c1c71b0a1e2ee487188f5231a065c934817503263f621bccaa10f1231da01cc039030a152a1bac42b07f50dc60f8892081bb188428080dc86db5d549c74171971605c4bc04361887e60021aed52f19120fea09ec4ff027900f601e8e6c86b35f8c06341e3805a078a182c305308a4bb217fc4b5036e145401c42f78fe64e4a16fc87b24024b748fe42d3a1223fd40ca8f4c854f0c5401d422b951208ac62d84750456316c31d8bf085330c1c9f9422ba87e08aa134c30f03d508ae5b18a8918ba5cfa029c61500a507ae0f59395287e4bcc386827f05a639441158541015257bc93d85f3005a528a0f5c72d0d7650fc9ca80c30a26191cb3592f30e5e0a640f58227018a09a41fd8c1711222e3421582df16de31a414682a685bf0fecb058c5e84d3058c8399085060613e45a88b55167213245a441eb8d76201c08f937903d60b641348c1485a750fc32392f30112023c7ea8fd08457191cb3592f30cca391c333822b0be50afe1e98324853f0c9438487050722494a14cc72f036e0a4e169812481570494a3180aa850f08e418582de85030a0411c41d1961216940d781b3036e318454b862329ee21c44a188372882319c1f68c6f154e2ff20c5c18b030a13c45848a970d5e481c145823d0c4621bc62988ad0f360c04143832505aa0a640e8819330a10a1e54b8b09240e21c441b862304e209fc6378bfd25660bb45e1850d18c109be0db8396806700cc0158129161d093e6cd8401179107ce27a81f28453071c5dc91ce839b06dc0e642238726057403b42139e7e3d742968f5e83cf31ec6258c7716221b2c0a940cb825210c42779705042502ce1148fda812b0254065874f01650676073828b08561ad40f386c105b2093c111819d0496109c17b424f8bc617b45d042238cf60bf42ef9220833b079c16c80e7049653dc43787ed033a50520f3c1e70f2e039c145842b0d6a088c127851327ae09bc367828729ee2e84a6b8868850f18549119317100d09be215845d170e156c3658ba10c42185459a82ff100d093e1278b6f09f240f443492b126722d12127c6b5049e5cfc54a424f8d9e0afa111c0e7051610ac35a8223171e1b1c183867e8447039c35a84670529079e073938f10de1fb497d828b0d6a088c0f3824b8c46009a0f3d38f10e61cf40f3867b047a009a111c28b2f32009a0f3c4ff03265152073c26f03ce09bc12781bb05b22aec073849309fe1b0445d88b70d4621bc43987e3103a1cf4229887911be0de411184ff2b4e5152073c1bb04de0b6455b824b01ce0a4c1278abb053e0a1c57a97f90a261b6456186f1256d0a1e24e938727da13e41438ab5027e5f2c561429f8376092c073826f049e0b6455d849d2396030c28991c909f22bd2149c26f0376093c16c8abb093a092c0738ac5044e18541498abf156e01148e5851315e90a4e2c18ab6849f06ec137824f30421e5c35182d909fe0a4c562978d156d0a4e0dd824b01ce0a4cba08af48527093c3cb826f037613fc0ec424f8376092c073826f0d4608e4a888af505b2058c55b8ac509f2093a137c1bb15721a8cb9f8d08849706ec12591571571092e0dd86bd0d46455c125830710622bd411c8abf09fe50b43118d0884971c740dd80e722ae2aec0dd9157156e4d6c43d873b03cf51cc68440e795920b6457b40c5ac6a58542aa4027804e0314524824b149e008c07381e714a6290c28184f9147e5fcc523424b8496))))) (q (q (q (ReplayFast.packedGroup 6 0x13fc35693bf10e201ac02b807f190a0294b0e8aab0ab65fb460640a580061494403982101b90146035805700a101ae484938f0005015e02b923d100d015e00185253042015c001806b15c60db4582406b800613fc35680d705161c54434921d152608f405a950080af015c16c9747023d015e16c811f0dba0c34a0f82d9023e1b9400185250982608427f805700d62044297853103b231145f7850b150e461c311823d032622b457e40578dba000c27f805700df1b0429298210fd6204442f92a30a5e14c4b4d811d032a0fd40d3819705aa24ac1099187059a029426e899a80d74ecc001c06b000601bc36380b681230bac36b830b064a02bc13d827d04161464048829e816f01ac00183070caa1c8c43d864d147101be037806b00060c1c543984b15f901ae134806a8007000c63780d71645000e591800300a30a2cbcc8ab08007000c591828b00de31641808259022e082c64580511819000e0358b23051614240378c590d5a3034001825900a2322cb3c8ab102c212e2028c6ad094e154c24b849d0b4a1f74403401dacce4764105897f0c8a0142001c06b00de1424145870f18b210ac35680b717b60e741aa892102c20be43d8970d191603349128853003a32140bc862b06a60f94546853d066a0d0400181f1089638ec12680f6819b287436786c1023e201c17587df190a07f455840b7851601bc62c86ad26260e34383811f0d960584b3c8c8a80df01ac05b806f019a13e421680d71646127c40384b52ed62b8c35b830702c60e64081923881af058c26c828b0bc6178417e87b72d1d0336037806b019a0a1c63740cd81ae0c1c06640d780d60a1c58240cd80d60a1cc258a92816f033427c811f00de02dc9b5880510e62204a0c8b23284e2ac2066c11f00d608e40378c6f17f2506443d91f9262a2a4a05bc06f28123032037c06b05fe201c03782d9023d01be037806a8113449415c917680e30c34729406b8f2e48f463e80f316190186729879680bf1b1c14585e480bb07540a9405b934a30cc1eb8a7c80ab27442764051a7f200bc01a86892a7e17ecb46404f98d62ab40ef8c3c80331af4363822a802300fc0d2400f80720c92006d1b32c7e4702005cfdf1fc1002600780110012125c12d804f001a0b1c1028051016e122c005825f006600dc197837d2fc1003e0088009092e096c027800d058e081402880b70916002c12f8033006e0cac06380e52ba6117400c8311292a003c02e80cb039e0154183816313cd0156763907520ae0ed4296859724d211347c7405180160034027825f04b6004422e80190622082c150800904a65254030805f00a2030401780a501960154af58307130228544f383990c72058c1f99069210e1f444d5806a80ab014477c916500a2452412d822524d2440c02d8fb68023013c006820b03fe096c16382a104be002c02895cb00aa00bc05283691daa004202ac25b0032013c006820b00a2031cae98089010a0d9ca2590790326434a00cc04f001a082c12f805122fa00641b3836901125a2a00cc04f001a082c028825f22fa498c150800b0012125c129949508ba006401795eb04da08940664019a2f252547798009092e096c007805d2ba657bc8c18055076a165c9348650801b013c12f800b04a6525412d8c57001a457c89d8ef31f62016c11290fe801b096c62b804f04be0984004849704a6525400c91710256023404580852756031c06b94cf001a01c40c6826703ee13ca038c497083e073c29697a2801b013c0058253292a078c006401984b6315c027825f0016002424b8253292a00c40158105018e574c04380e5041a107c0e794cf2f4614b4112800c8017002424b804f04a6525412d805d00320aec0a789492a4a315c018802b020e097ca5180c72ba6533c36f80e52646107c0e7800b2f4614b4875400b806238f489d8ef320de430402a80e900e2044487f4009809e096c00482a1058a0b0c15d813b24d2002c23c897f0de1002e0288fb722ca0144027800b00be538c14b80f48277096c934804f04b6002415d916f0542002c02f8fbf29c60a5c112910c80b7016c02e8061048a2172004c04f04a6525412d800900be014409d848322a63c040a08d1d22190506112804e8277452477c9519048a03d61129102809f013c8984011a0f245947db80112205033602d805d2276457c8c48ef321fe46447a182450dce183a006c05b00ba018476f90ad122a003484b40b590d221cc90e873d27a60bf2057c6d7015e0b2402c8684807309fc0d58039016a51c413880cd147a2c8c5888623240a21c441b82ed15cd03360d58039016a51c407a8ab1240a21a490e80cc81eb00e43cb80b5035600e4a38983d10d2487443888370c2a09c41768a71019b0a2c18e8315064209c412384b92a0205840c98f8121760a5c9348f9a80730c8418a831d260e06ac05a803904e204ec0e2815b1e16094c0a080cd045a009c07a8ac882b702d40d58321062a0c749838039027607146b08271119e2e6438485a5038e0a4c11a817d26c2056c2ea4235846a0492149c2a502c65d4c41142358e1e24843168206838f0de458841c58d6e071a09dc1ab016a00e418e831506421b5c09d86b700b25dac6f382a30696249209dc315063a09f41498321260e07148f0870902760544a9941c584fa0c8418a831d07a60714a4395331046) (ReplayFast.packedGroup 6 0x9fc06684c7200e04d40ab8151029a05dc1a681d9296a5af20ecce23089e2a3c86781951ed105de0b88282829b09fc02695070ae60a0a066c0310a2257941c9853d036e1424387852503fe008c066834d21ce42dc026c03b21ce47048ba9043234a087c0268f28801b16940db85090aaa0fd40ec81cf03f200ec28481b70aaa04441fa82df00621444292814d0dca01d4123802322ea001400690e702ee47220a6c1b700621444134814d17ba184456c828b093a3a04a40414d8a12155408883f505be00c428882690a4a54bc281862110e221bc87391c90f9a1e6c40e83c3029a0f64400414d828e0364431849b144a06ec999814d043227820fcc5a500621444289841d17da30641ca86f5187a09ec41141e19186512c2364031836e00c428482812ce24a8418c85510a9e12d425b86b903f207ec0f082b683f300c4284854f25420c6411c8281096a546c35c8431041215441c7934b065e23fc1628382806314240188319005a031c07285508063075c18c80312d260d420fbd82109fe14c2079ceb501e623920c1c47f165d02de9c68183016e0fec0ce8c168307060c134879702c61854351938103e65d4c5334183a71a07dc0c18269153d07de54a8269072e5d445b741b982c608c2053c1f903ee01da04cc27f01e901ee42581b90e1a106420d85170132138c27284dd04fe09f491e92ab0f2e05bc0bc85d52c6a029c0d2829f0d320de403d8259095a1ca427e85770d71096691e827f2e521ee42949850814f48f43cb88c314c65ca204cc099014e09643478920814f106c13e851701321c3413f81b9034a041414f839109e60c5c9f2906481330c3c13f809904b2003c34781b3030a13b416392e106bd026620d851704fa5494053809920c9029e91e827d2f62031c01680a70551106e1878376883306e495c909a840f17e41038418831f4174849818f1fed0b9610f82e488334d2c1af41158a0a2024405875b0ea6526c08a4417833237aa209c461045502e655280b90a4d104618a8f7688032decb9f8aa0805318c42d5802887fb035406c8ee087f3306411c871a87e73f2407a43f1926a03d2131c1cf04c50fbe341868b0e090fb61698199032e3c5a1f5cb111542224c63b43e9a1ce410c0cb918e87cf1dcc0d643e58b4a03d21a1c343004d000ebdf800280d7192403540918c920242025c04b000509fe13f800284df09bc001408f811e000a1abc357000502a60548002847f08fc00141fb83f6000a052c0a50005008e011800284f309e400143dba60e000a020c6490081086e10d8002845f08bc00141438286000a021c043000502be057800280e301c400143d98872000a0acc15900050f061e08002800f001c001401f803e000a1dec64907790f5ea49800287ab4aec00143af875e000a1d2c5e700050e8e71f800287431a7c001438d9b86000a078c0f100050e1e3248ef4870b19245f7437d96a6000a1bccb7700050dde956800286db2f94001436987da000a1b3c68d00050d7e2c3800286ab4c04001434b87ce000a1a0c3d90005095e12b800286731924781432f8c926012195c6491f750c9e709800285ff192494f42fb87b6000a16fc45b00050b36bf88002858f5ed400142c3918e000a15dccd900050ae6c2b8002856f0ddc00142ad86be000a152d77100050a7ea0b8002853360d40014297864e000a149d3bd00050a0e95f800284fb5d34001427bae4a000a136d7130005098632491ea84b70ab40014259a46e000a126d4df000505b60b680028493534c0014247a66a000a03cc079000508d634b8002845b253c0014223a57a000a10bc6492491084e2e3800283ff170c00141f98b7a000a0fbc5bb0005078e2dc800283b3197400141cf8cb2000a0e3c657000507163208002837318fc00141ab8c7a000a0d2c629000505c6313800282b7173c00141418b9a000a09dc417000504ae2098002823f106c00141178822000a088c41900050416332800281ef198400140f58cce000a079c4ff07f503a61ff83f0816f0c3405b404782c6011a066c6f30671032e27a81d8816f07acbbb408f811e07e2057c0a5050500ce3718032814b06e410b40a18c160282038c27f2f51016e11b822280af00244fa40518e1e2ee2023d23305f6178c5ec40038006015c0384003808e000c028920714f9011e023816310d2487402d81eb06020c34968811e80b7011c05284f500b502960238163050a21a4958921d2dbe135c269830103d63002038c003188101460018af2808f014440386a3008e0a84b9f824880a348f40238003188248c4184887b0c9a29f2023c051008e01c202bc66d060e26640574047823e000c57980470cda31041868170808f000c57980570616011a02bc0030a2e015a023c00315e610c4bb980470c4202dc05281610195029631080a4816f000c579885b02c20296188828b0d5e000c14c8c4080a30144038c00307f50146001811f00a201c46208307014902be00d8a38814b195457940718a260c42035c70f036e0242028c05100b7000c38d405180062bcc02880578cda3102028c00315e61abc038945117d24fdc221828b0c8e29f490384b900b60584315831a800701ac02b800309fe2c8c06b8c6f05161ab4028830104b22ac411e93bf10de21a490e82fd02c2064c0528bdb124253cc08b8c5904165c3455540a58006)) (q (ReplayFast.packedGroup 6 0x89c028807302c6027c0ef8af6813f058c40c828b1686035c3d8882318321f7ca3a96c7187901ce33a8a3d01ae2a02036c4c1003601b42a1853d078a473a036c4c1200e06fc04f806d00e60264b54409f813e02fca5a802b2d26419204cc02f1f4602fc671406d87be051a028c01902ba0144036838f0a72130c29e8023239d01b600c95e50131014600c815d2bca590404c401982ba006429c8051098243b4b2f8537003601b40bd813880db579400c815d0a720144260831f0a6e01b416a808981120f22036c31f0a6e49ac20881b480a3057400c8539063e5794028853702ae3ddc18a80e311fd014617586fd0dee057400c8539063e5794028850f0e1e100c18e8f7720624002028c15d003214e411395e50a160c741e6401980da00640568cb107160e3c02840ad85e20bac37e86f702ba0c7caf28157097a0b3c2a880bd1d5e0f7c108818d087615e47e6406d82ba131c1c596410032014618e81648033057402884c7071659042608dcb0616006c551831f0aa252d400c405182ba0c7c1788051071e01b4261853d0159014618e82f105d61bf437b81730036579478f805102ae12f406f8fe92e3a5aa401a814d0bee530a0a6d3fd1ecd037eaf2831f208a0ee41d98efd01be3dc473a8403032a4122028d5e50e3632c4028838b00d205320b9c01b0a4a487c195808082cb0f7caf2831f208a0c4c0bc83f1032623ca0abc4bd00e9053686b83f2828f2a8c00d4139a34e3c1c1da91c2822b1adcbf240598d6e016205cc12501723e0207cc161168503869c98869243a21c441b87cd080e140430a83032fd649d496885e90bde5f3c17b83bf0442349a068c615250e581c11540a182c613d40e4828480ab394c05b401b81c209a400d8ad900361abc145805504fe02840218bdd083a035c5e182870c222e6c360849d094e2f5c13d8bd100ba2992050c0550d5e006c59b988f0036008c8f1405585161abc00d80d101422cdc07c82870a1218443c18b9b0d9e045420e842b2dea0ad43cf87eb0566511c23289df03da0b5424b844b17ae587c36987df00aa29945e8816112dd045600d826b17b903e600d861505161abc84f8bc281a30a2c357801b01a22f0c0b184b914c903460db870f050e024420e801b173618441458bdd01a21b04b05886f0f862f5c5e8801d86160072070c0f9022a006c5328ad9047a185400d8bc92c1222b44348873243a1cf4a80824f032603842994115822a006c56c86af00862cdc532824f2fd5045600d824f00362f7456c8a6500362f24351871510e61cf4434921d05162d0c629819303ee107207cd38d01f2146c9cb40f9883a0254030807b300221cc39e92152736184200dc307022a03e432a80430c66006c51541158caa06eca29887b0c9a28aa07cc0f908ce2b2c31d9217145503e63368ab481df0bac1f78090819b06941f140c5858203ba050c30711d901de96a830706f6514c603406f834a0a0a030c0612e5a01dc037879700f6089c72983132c3d01be03b806f09b601ec11383f500c202842ea40b9ab96432a050c4db03021a3c53989ce80ef018403b816f124101de1fa80610a1601ec11385d5012901be030977300c20fd428596530d1e05e4539872a80c301ec04a840700c213c491e881f0142060c18680770dba01ec20383ff188e21bc40e873b193a2e5c32194cf0e6603e40378384814301ec91e881f05b201da030c07b00c201de38d84070839018603d806100ee10c428b8fa909d21ad40b0861527f501de03b8095a47a1e5a030c3012f02018403bc07b044e101c1c2841d093210acc0084ff0d5a39dc4378b95080e060c18686dd30021cec27f83111ca601bc40f404d84f20f6a00cc2a3008100568229049032e24d2008c219012900360db80310a22142403b95cb009a08cc08882df002a0034092818d219a51e405095cb08a2063409283310e1e09fc15380eb078e3894017813907420d1416282bb19a605cc00893c2801b00c428880772b9604740268015001a14940b092ab181605e42288aa504fe010c19282a700320c04162872315a622043b481a3035a1e4c3b84077809a142416f8015001a00c428884cd13fa4194461802300321c8c43d873b013e149c55288c300465ca4832852502ea388c4e5844b022a0eec033404d8a12005400680310a22149424b853d009a0a8c0668019060241944618ef70e4621f43f6817920ca05845528527076e1074308927106de10343ec931f2e7a02e200ac1b70a1200c4288827f002a01dc11980c50222047c7c083d906c50056018825d292a06dc13f803b07fa1c3c103851100ee08cc0628111023e27ac1d084ed07b2097cb228165143626fc13b8173002252443c8963b002901de0db8031292a14440268fff200e095c9d597b900ed04e63ff9064819b0544263961307260df200acff3208640b47608147088e0052026c1b70046439c01885110e1e149429e84bf03c2081cb0983e92086095409c82cd01ea5c74025804c80cf223c389400d801a1424018851104d206dc13f80f50222047c29e8143019a05d403381710459019e1a68066819b09fc16384ed0d0e4ff4152882307b20674400406780ce208a006c269029a00c42888c19001a579424b85a5036e09fc19280cd15ee0c0462188e70d82217c374414d8062144400695e5072614f40db85090a4a) (q (ReplayFast.packedGroup 6 0x2ac17785e90c7231fc556820b104102ae055819907a102ae28086af0c421c64434921d278e06441e840958066018c00d86210a021abc38c8871106e02b405583010616025463f8027018208ec0708002815700cc00d86210a021abc38c8871106e02ac056c27105da09fa055c5010d5e188438c88710faa0fdc13280c105de17a463f88ad0326239204ac0470c42140435783010616009c145946714e231fca1d85e90fa20bba03fc07f1f7205f42eb407f82de0614275406d808e1abc019828b0cda20847338a972d9205849fd82f90c2a040c97581c506da21d4033c2911501018e023866d14e101760238a708067011c036803300c61aac02e97a518c1018e38d8047085a01b435896d280bb01b402e861b0e3600cc5b380451679017638d804700c613e402e806d309e010c2b4816306760d22031c05d00662c0a02ec0470066035c3368c608067011c036803300ce01fc04a861f00c62dec5ad890f0d8e017406d4063808e01b403f809503aa00cc38d80ab1896018c98a40ab8e3601b403f809503aa1b3c0a94095808e01fc03686b300ce2a84bd2802680ff011c0338033157e2c4457d8a35060a2b82033c0670066006401c871b012a1c6c05c80ad016e011c036828b268648740198569154202ac0f3807f16860c04322801b02c217cc18d409580da15a40f280b9015a025445c40b9808e00cc58880bf15f502b603681d50159025603683370036142c358803301720484885886f10d211343cd91dd2f16025205cc447089e3e7c934817502fe063a05bc63300da1ac4019830723ee11d43638a82815b011c3368aa0812b011c588928715f500ce023806d0ad21e5c38d8095008600cc278850b00360cdc1f5830700da1ac45044033812a01b43cb80430c260bac38d86b10daa10c418580330236155c2768161015a0c1c50440ad808e2a840fa8b10812b011cbd184930e3601b40558095121e2afc01381fd2f0d025638d806d0d620252055c04700da2c440c48aa0812b011cbd2840080f7011c290406d8f2e02ac0368043012a01ec319961d015a11ec54d40ad80da1e5c04a80430c2a1abc03d871310d24874bc340ab80da1e5c0218615012a1abc03d871310d24874bc38434812b01b43cb804300f618cc23a8a3480f7011c588804700f6318406b871a80f7011c588804700da1e5c0218c772c3a31ec318855b154208f430a828b2c1222b443781610e3607bc62594f3012a006a036c06d00f5027e14482d70d861e6c3d080fd05360ac423482ae80f701ec54f80470d46100203dc047198a011c54f86bd0d460a2cbd18ddc80db01ec036409585b6300a03dc04700f62c4455083c1012a54049758250812b011cbd1407b808e01ec1e08633012a1abcbd19520812b485c51a407b804e011c1e0808316f501b6023813f18ee119c585406780861e5a031d21d09ed0186280939d25c5015633e9436808f09a404a923d271a015403d806104d2146c115805500f604f444781bb0516088c1bb86bb0602011c1ba922480c30154134807b0a36015413484c100f601b48e5405584d2025491e806300aa4e341878061025e58d407283591f0101866d9938d00c201542ea84f10c2a019c472832310d21ee4b488a5c80c3018405b4073aa02067c5a1406380aa0c3c0f5800f1e16049447f8063181501b63cb80cb12e5015618b9397036606dc0c2816f00aa47949c6922d2c8e146a02ac16f030a4e5c0d7812d2b3e01b41d6860109da0152036c16f272e02ac031c51700a9006600c9693020e4cc4935806300a2027c114806d064a074c129948680db0c04039401980c608a404f801903ae44940da8e992fbe0c54086810b0ac6027cb1a8f7680c7027c11490070dd6130404f80190452054499896410792018c036409f8032089c2914073803201cc04f88b107f5006611380190a42006402882290e1e02b405c80c70072003c90f96530bae0cac2b28f76818f006490f8625018e08a405c9124818f006411385208173006490f8167018e00641149331044e0512056c019098102460dd800f06020c2c447983d0d4221a44e290328033024400c80b881230244336805101221abc1138497051602b45388a8b1502129c2158aad0fbe10d42ac92ff00d6009a056c09100a202b2048c229097a12fc018853d0a121c3c113849701a220645808a3d15ee10ac071819b073a584c04883d31592037c97f85591631038e434921d275e024456440d18c6602fc23a8a30817f1b1c94388ef10f61ab48fc873b145e0c1c53c40b98c2a019c43491dd017218cc06840b98c2a019c437881d0a1200c405c80e70d5e089c24b829511b2009c30c8509006202e411380ad0376223cb9f9735159102e6114830b064a02e49d682a2815b08f430c82290a1202b403388ad10d2058490e82e3017102b6357823d0c3208a4018853d0e1e089c25f84bd01220afc1e9926b060202fc5048c7f0f621fb4056882318322fb43ef80df187a206c00d40ad897e08a4018853d0a12089c24b80ad0a06006c06f8c4f142204fa06fc509026e0d4c2e581ca817f540418082be815b0a2c3c481d500fe16949a1801b13e2487407c920e813f08a40398433044e08f4584828b07f618540c59799115a0c040b080b880e708a411384cd0cea01cc26081bf0a465eb410790eb02a25e9cb1a937680e7) (ReplayFast.packedGroup 6 0x19d431984750cda28ca007c1b700120084007401380120bac3ee82150031003e0db8019021a153a004c88f00120c1c22c980d0013004c4478009027a5cfc06b4009802605340048195111e60f443788690fda487400e881d02e6009c16c800e803b4ebc11e828f286e038414380f9282a04fa00ac13d275e035a009c009032a1a8c009801b307a21c44378837103a00540a280bf01ae007406086bf0b5600a434a96e90dd21024202814905ba4f2200ec2d10b4a185c02e401580361a8cc1e88710faa21a490e8837002a00d401282d10b4a185c11e803701be0a1c00e403782c601543ba403580361a8cc1e88710faa20ac434921d006a21bc40e830b054206dc292855b0d7e18c42d580290d2a5ba4374827104e6125c132853b296a1024be383a907563b74c4392c8806b07b410596ed0182009606d807303b6048200ac0350d4660f443888370c2e0174351983d10e220dc30b894301ba16b405b4013801206540098035111e60f4434921d10de20744388837128600540a98863004a031a01ac5a505a2066a012c12d0b5a02e200ac30b0c2a149422e8287002a01740a280bf0c6a009400b80c0802b08f400a828b0b5a50dc05a401581d202b408980dc802718ac004830b0a1a06dc0098287002a49a40938129006e00fc01a803b1f460d3c24295ef03a50056315830b002a0ba44068038802b0024143830b036e0054b608f80802b0024286830b036e40540bc8047275a4eacbef9635010e042c1ef944f04c20052023c30b036e3c2a01bc6e3050e143418581b724d2049c094803f02d200dc0c6820502360c7408c403f8a1a06dc05d938b031a0b3cbf0899080270024185888f0c56143400e884d007600fc0098038807f00640db82e705d204dc167810d048500eeb398687073500e624882c9044a0bfa009c50d0c560074c1e886f0fda21c441581b72b96004c01c80bb271606341fa816102ce00a40274039861604741a382cb03da5bb404194150271004e0ab983d10d24874437881d10e220dc2868615036e1a3c35d801300625c1c2d580e30242166c041401386161434086839d2c2613b41b8808502c24eacb4482712d5a03045a180da801f5984354809e80130204032803901fa002418f83870712469c01f8321007604bc06291d3044206cc10b91b500ae0ce48e5836b074e45dc0a481811e0e03540078961211205ac9da400f81aa03fa004c03901fa3a640328081074e00cc87581a9008e003c8bb82a7043e004c84481911efa525427980091e0e0dac3ac4013825e00ccb1a817d02f2075c2c4801305c1011e01c80fd00ca0b0409782d505ea0224b1a8ee503ad00e6023808100ca1c3c0bd8091020201ec2719635058204bc17a83131e16121415e86b9073607c401c9688808f02040bd809102c2014c02341018a1600cc0808588812303b404040658102024403280ed82de05ea032c091006603f40c2806501d9024601980810122142c07e824112390246019819306b50206019801b2be60244040419380f600cc00985d4812300cc00d84072be6061486e809120fe064c8c2830b00a6039a048c09109ba470a048c0fd2385011e0238090833f011c40c419d808e0fe20cdc0472d2d013e023804e8333011c2ec4195808e0f2a0c7c04704dd062e023829c8313011c0e84183808e0d220bfc0472e2105ee02396c8821f011c0874173808e20820b2c0471905055e0238fe482a7011c411414d808e27120a3c0472d0d051602388ae827f011c5ab413d808e2b2209cc04718a904b60238b00824b011c5a34121808e3022086c0470a45041e023851c81fb011c28f40f9808e2d92074c047161103960238c4881c7011c63540e1808e2dc206fc04717f903760238ae681b7011c58f40d7808e28f2068c0471565032e0238a96818f011c54540c1808e2ab205fc047116502e60238c4e816f011c60240b5808e319a056c047163102ae0238af68147011c5404095808e2fb2041c047187901b60d281c506820d5c09d810480cf071413f806700a600cc0dd806d06165de40418103012a006c037829f0276045c11780a309e6182c1ea40958a02197a041c27f06165de4136817100ee0a0c116887b04261cec1a592e3003501b602980e700cf00cc029806700860f040368083003624246c04083808e09fc01d82350782071437281a500de0a7c11f813b022e13cc17d82ad00ea389409a82e522ee43f428f82452d9205e4778406d820600cc0138435060e1b24355942d09fe28ba033c08300a600cc5178063860e0d82029c66d008e018c31186af0066481c434921d00a607ccb9f828b0972621c5fe8b4702c25b2400d850101ba23942038043181e60845f64053808e018c9038869243a1abc0198067003607ccb9f828b047a12e4c43950102c25b245b8813d016a014c0218c7130420fea033c03300c6481c434921d310e0f42031c09500c60c2c0364063808e0254336828b00c6178c30a8103015607141b6886900cd018e023828b006619b404a806329ee21c443480b7106e02ac06080ad047612241328c2d06aa08945568aa707fe169c01485a5086a58e455940b7808e00cc43888690faa4ac490e80ab09a608ec2f485ef152e03a41b340ab808e00cc958921d09a60bf419f8a96812b011c01980630d5e006c280862103821c6443887d5012a)))) (q (q (ReplayFast.packedGroup 6 0x4d4174814f02aa000413390152756006c1e284ac8003004c00481b7052607340e781c7046e06c4133827f0e1e1664189818d0152000452f800b04ea105c74f81971d45002e1d88011004e09141f68f390342002a013c027061205ca008c009002a0b4c122821900223e6479f4005802600240c780130012001c11b825b02ee0012014c009017a0332002c00900260014003823705ea06dc12d8555074a558a003c0130012001c010800c800f008400d83c5000d00960048a9d04ed008600980090039001e0098009000e0076095806e800f0024009800d0012004c00d81b7000e084c30e83db060200142d286af0e3221c4434894323ba48741858343275e00744628034803b506441e4007802600240c78006803300240c78012800f002400981b7000e15541c9855107b6001413f81c505060c2c078838d0bee233c00c828708e211cc35c85a30ac2097c7b787868033004c00481b70aa2003408640078012004c0db827f023e071c0e7825b000e092429e81510652407a003c0130012063c7498013001206dc12d83db000e052c0ba800904c61e1a003c013001206dc0e781c70b32096c1ed870119c60f7414383d7255500160048013036e012c00f8007046a010c0ad80a507b600140e381cf00f2096c2cc826300321c049558ce28033004c00480a5004606dc93481750f0d00160048013002a008c052827f009607fca848d770dca078c002801f2992056c0218235000e06dc10d80b12a0e1be43798069067a032468d8fb514d240ac2559332802b1494009c009006609fc00c80150026455c00e832505aa00942d2802100361404310865e804b1a8c0ee869b10be177443540218012069413f80f501ee045c09d862f07c2092cb03401d802a004c8ab830128a621ec326830b004d005600a805301ad0056004801300a61a8c9028869243a006400a801d05aa0f5a00ec0090026014c019827f01560024351920510de207431184ff094a0c8c37783f507c9004e009805303750066004806700a6069c019801900360f4406e40198012019c0e280190c46069c13f803300de0a7c1fa8eb501da062200cc009038a00240d981af034e004c13f8033003a0fd400c801b034a0d2c14f82c306d210d401080c101a221240514021802625ac03b401d801203d408283af014e069421a801b0f4a006443483f723ba01dc02e40198a02018429980d11022203c183873b23ba4e4c335872280270024019801905e6004c00d850107821ef4021805300ce04f4bf580d6803300241e08103003213c41558869243a002402180670051006600480330032007417d85890282026c0a8835b07b608d413181d6803b1c2403e8009003a0694116401d80121c2413f8add01e9006600c870900fa01ea00cc00905f60f6c18081ff0f7a010c019805300ce035c0a6801d18a5005e00483c0802700240e281a500da045c126400f8086002630a80130012003c03e8017003206dc020819f0042009407483fb006e0384bf5830302fe20542078415016a01d402c4037801206dc07740258026185400b800f0012008403e8025012a054c31a83990d6e06e4bb58146804b058c0ef402180ba032c02280a2803300cc00b801300a6028407440178012003c03e80130c2a0a1c01980210e2e006443882eb061620dc02980dd0c6a2a9c00b85a501b604542d380ac8043003c14380330026007200cc00f050e004c30a871710d24874014400f802618540048025036e008401c803b01ae031c357828b0e3221c443787d5001e01ac00c817300ba009c0918041006e1b3c023403b801e00e401281b700120084009861500d600fc38c8869243a00ec00a40478032006c1de8833026240ec6a3845e807f004c0cf403b80261abca1397eb10e221a409287d5243a0a3c039988703b63fb49f2801a807300940db80090042004c01c800f00d60064020803b27ca103c20a819f079e1c24b0f85a5124205840ba8701059e0afc04e85cb0602054c01f812d2f0602e201fc165029a043c21588530f624c0a01dc009004a003c03580390a4a004c00d8503033a02540a98445047a206c041400f801e009201cc0130072032c27c80a28073004c0638025001201ac00c8173004e00dc00d8503014500de00481b700820fd436781230026017431a80d705161abc01085250c2a103c1ce80a3079e10ac384961f056a169427687670f3e211c3298161288e01240d140258066004c30a8039004a101c00d803b0e2e21bc43487e3243a067c01f817b0a1605840bc803707be0d4c19a845302a500fe0198019020e062c0c2891c807700cc01283ff002600cc27f8094804b00e400c803300760094278807b0b91009601980130c2a009201cc033002618541fa803b0072006c2808025804a1c5c434921d018e04b4c4388e4804b1c5c439873d10d2487490a802511c900ee00c80330c2a00240d3816f063e0614b0f819901e500e61fa80190066004c30a8039003200cc285807b0b1100e6083858909e21c5c472886910e6487439e8025242a03940b18037818e2d0c0964035aa02032a014c0530029009605198870155007629284ff00a602aa009c01300c618cc3368475145d004e0048033036e0074143801900820fd4183863308ea19b4c06887f10fa20dc3d084e10b4a004c38482d5004e28c41469446803b) (ReplayFast.packedGroup 5 0x1a005c0130012002c00e801a8017000456d8001000a00240038003145a1ab4281889707ae2ada001c0010012004c001800b01ea047c088807507c2039a005c0010012004c003800b00360b542d2804b111e06ec00681dd276e0d72005c0050026000c00480710a1a04ac149835f0052016a003c0010156000406e8001000a00240098007003e008c02180a5009a04b409e83012de9001e00081bb01ce00040048013000a000c00384f90a0603a400d828700e20a5c149812d0b4a06ac24b842b0ce6036a003c0130012000c000800701d20a1c096849d0d82035ca2c886f0fc61fb44da8ca1066a036c14c81ab04f61b8400d87e50159001e00180090002060c13d80db0732035ca2c8623065900160db80128007002413f4001801209fc00280130012000c00082e905ce096c07a4005802606dc00483d70007002400980010006007c011814300a202bc0b680052b3a58d403f40058012004c00f81b7043a008c935901e8007002400981b7000201c413f80f500060f6c00280070016004c0618c57031a03ac01593988017004c0db80031f02001e009800904fe000400180f5023e4eac19340058012004c13f81b700060f6c00082b9081602cc1ea4003802600240db800104fe03d4001840b0a8600c4038801b045a17dc0b886b9078a042403f9635203d000e0048013000209fc07a811100e2006c0db80c30a7a0c4c11685f702e20014001963504be57bc0c6802f005a024c4c28c57074607a43f386b9012e001c23783c5050e002c06a80d90bb63adc76d84131dad002e5ea80d31d723b0a003c01300120054554885704fe334c0db80071fae3e3480293330ea2429cae18ece800f004c004801504fe334c0db802527861e541f390c48007004c00a800906260014000822d02e209fc07a853d057201c40db8003019e08941cf80070fce002c0ba8a0704ee1e543b981ad1e2a00f479893c306fe0dcc63a838121a1002e00980090626000413f80f50a7a06dc00282b90006001c3f3822d02e208941cf80c302220b1c0388ce302be096c047820100160434b1f81f109c60d34199400b80260054004827f0572000c00381b7019e08b40b880c301ea044408f807100360a1c04c8345078a0d940e18f55035a58bc0de40078026030c62b8ce326c24aac0458287090a3c4ca8a820c800b004c0048001045a05c42fb81c504fe03d40618111023e01c43fe94b5030e03ac0ac802b130a1ae40028b990266121c27e40058012004c07d800100e2006c13f82c7036e1e1c73d87ad078a113c14384ed02a610a4210805f0f31000600383130012004c0db8007000a0574149808d010a)) (q (ReplayFast.packedGroup 2 0x401880128003006400a80010406000400780070016004400d8005084601143648ab88033001c00d8001001e005457c8abd23da0fea002c301001a004c00c800500120132007c00f0019006e00680130012008a00ac00d0026002400f400d80020044003800d2c0e06ea008c6210042006a006c00b0c76) (q (ReplayFast.packedGroup 1 0x4774434800280030004005800f002a001c00287ee8007000c00d801105550006000800903c60032001c01700190006000800d000600240b680128003) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32831 : (runProg 6 (evenMask 217) (s32831,get4 s32831 0) p32831).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h47 h62 h64 h78 h87 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have good : Claims4 f s32831 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z7224 u47 47),(R u1 Z4 1)⟩,⟨(R u87 Z950 87),Z4682,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z2039,(R Z5734 u103 103),Z2039,Z2039⟩,⟨(R u117 Z2744 117),Z6450,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z166 68),Z3885,(R (R Z7391 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u87 Z1218 87),(R (R Z5156 u86 86) u106 106),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2230,Z5853,Z2230,Z2230⟩,⟨(R u121 Z2930 121),(R (R Z6685 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4332 u106 106),Z7544,(R u65 Z421 65)⟩,⟨Z1553,(R Z5389 u90 90),Z1553,Z1553⟩,⟨(R u62 Z2362 62),(R Z6090 u47 47),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R Z3099 u128 128),(R Z6875 u47 47),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z4551 u103 103),Z7782,(R u94 (R u78 Z692 78) 94)⟩,⟨(R u68 Z1848 68),Z5496,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2608,Z6286,Z2608,Z2608⟩,⟨Z3498,Z7037,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3782,(R (R Z7264 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),Z4725,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2079 u103 103),(R Z5764 u106 106),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6505,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4164 u86 86),(R (R Z7422 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1341,(R Z5177 u86 86),Z1341,Z1341⟩,⟨Z2248,Z5962,Z2248,Z2248⟩,⟨Z2946,Z6715,Z2946,Z2946⟩⟩,⟨⟨(R u15 Z506 15),Z4355,(R (R Z7604 u64 64) u128 128),(R u15 Z506 15)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5412 u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6166 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6910,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4571 u106 106),(R (R Z7811 u64 64) u128 128),(R u15 Z722 15)⟩,⟨(R u117 Z1914 117),(R Z5665 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2663,Z6326,Z2663,Z2663⟩,⟨Z3575,Z7091,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3809,(R Z7287 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5091 u86 86) u103 103),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2140,(R Z5785 u106 106),Z2140,Z2140⟩,⟨(R u117 (R u87 Z2836 87) 117),(R (R Z6597 u64 64) u128 128),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z281,(R (R Z4269 u90 90) u103 103),(R Z7458 u47 47),Z281⟩,⟨Z1379,(R Z5321 u90 90),Z1379,Z1379⟩,⟨(R Z2289 u106 106),Z6001,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3002 57),(R (R Z6763 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4480,Z7661,(R u4 Z560 4)⟩,⟨Z1744,(R Z5459 u103 103),Z1744,Z1744⟩,⟨Z2489,Z6206,Z2489,Z2489⟩,⟨Z3351,Z6938,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z825 1),Z4600,(R (R Z7839 u64 64) u128 128),(R u1 Z825 1)⟩,⟨Z1949,Z5684,Z1949,Z1949⟩,⟨Z2701,Z6365,Z2701,Z2701⟩,⟨Z3637,(R (R Z7166 u64 64) u128 128),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3860,(R (R Z7331 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u87 Z1174 87),(R Z5133 u86 86),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2198,Z5822,Z2198,Z2198⟩,⟨(R Z2907 u128 128),Z6646,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4298 u90 90),(R (R Z7482 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1418,(R (R Z5366 u90 90) u103 103),Z1418,Z1418⟩,⟨Z2332,Z6037,Z2332,Z2332⟩,⟨(R u121 Z3040 121),(R (R Z6792 u64 64) u128 128),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z599,(R (R Z4514 u103 103) u106 106),(R (R Z7704 u64 64) u128 128),Z599⟩,⟨(R Z1813 u103 103),Z5477,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6238,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3420,Z7005,Z3420,Z3420⟩⟩,⟨⟨Z894,Z4638,Z894,Z894⟩,⟨Z1973,(R (R Z5709 u103 103) u106 106),Z1973,Z1973⟩,⟨(R u53 Z2724 53),Z6402,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3708,Z7190,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3745,Z7234,(R u1 Z8 1)⟩,⟨Z958,Z4690,Z958,Z958⟩,⟨Z2046,(R Z5746 u103 103),Z2046,Z2046⟩,⟨(R u117 Z2749 117),Z6474,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z170 68),Z3942,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u57 Z1239 57),(R Z5162 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2235,Z5863,Z2235,Z2235⟩,⟨(R u121 Z2934 121),(R Z6690 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4338,(R (R Z7556 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R u15 Z1572 15),(R Z5396 u90 90),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u78 Z2378 78),(R (R Z6100 u64 64) u128 128),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3103 u128 128),(R (R Z6883 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R Z4556 u106 106),(R Z7788 u47 47),(R u94 (R u78 Z697 78) 94)⟩,⟨(R u68 Z1857 68),Z5502,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2613,Z6293,Z2613,Z2613⟩,⟨Z3530,(R Z7050 u47 47),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3787,Z7268,(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R (R Z5073 u86 86) u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2083,(R Z5769 u106 106),Z2083,Z2083⟩,⟨(R u117 Z2782 117),Z6514,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4174 u86 86),Z7428,(R u65 Z214 65)⟩,⟨Z1349,(R Z5182 u86 86),Z1349,Z1349⟩,⟨Z2259,Z5970,Z2259,Z2259⟩,⟨(R u57 Z2950 57),Z6725,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z535,Z4365,(R (R Z7617 u64 64) u128 128),Z535⟩,⟨(R u1 Z1663 1),(R Z5444 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2467,Z6173,Z2467,Z2467⟩,⟨Z3256,Z6917,Z3256,Z3256⟩⟩,⟨⟨(R u15 Z765 15),(R Z4577 u106 106),(R (R Z7817 u64 64) u128 128),(R u15 Z765 15)⟩,⟨Z1926,(R Z5669 u106 106),Z1926,Z1926⟩,⟨Z2668,(R Z6338 u47 47),Z2668,Z2668⟩,⟨Z3585,Z7123,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z88,Z3828,(R (R Z7292 u64 64) u128 128),Z88⟩,⟨(R Z1101 u30 30),(R Z5095 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2148,Z5795,Z2148,Z2148⟩,⟨Z2859,Z6609,Z2859,Z2859⟩⟩,⟨⟨Z334,(R (R Z4275 u90 90) u106 106),Z7463,Z334⟩,⟨Z1388,(R Z5326 u90 90),Z1388,Z1388⟩,⟨Z2293,Z6010,Z2293,Z2293⟩,⟨(R u57 Z3012 57),(R (R Z6778 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4488,(R Z7670 u47 47),(R u4 Z566 4)⟩,⟨(R Z1762 u106 106),(R Z5464 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2498,Z6218,Z2498,Z2498⟩,⟨Z3357,Z6944,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),Z4609,(R (R Z7845 u64 64) u128 128),(R u65 Z849 65)⟩,⟨Z1955,Z5692,Z1955,Z1955⟩,⟨Z2706,Z6373,Z2706,Z2706⟩,⟨Z3649,(R (R Z7172 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3873,(R Z7350 u47 47),(R u4 Z151 4)⟩,⟨(R u87 Z1178 87),(R (R Z5141 u86 86) u103 103),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z2215 u47 47),Z5829,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z2911 u128 128),Z6654,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4303 u90 90),(R Z7486 u47 47),(R u68 Z372 68)⟩,⟨(R u96 Z1426 96),(R (R Z5373 u90 90) u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2344,Z6045,Z2344,Z2344⟩,⟨(R Z3073 u64 64),Z6825,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4528 u103 103),Z7719,(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1817 u103 103),Z5482,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2560,Z6249,Z2560,Z2560⟩,⟨Z3465,(R (R Z7015 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4648,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1978,(R (R Z5713 u103 103) u106 106),Z1978,Z1978⟩,⟨(R u53 Z2729 53),Z6417,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3716,Z7195,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,Z7243,(R u1 Z12 1)⟩,⟨(R u4 Z973 4),Z4700,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2068,(R Z5753 u106 106),Z2068,Z2068⟩,⟨Z2753,(R Z6482 u47 47),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z174 68),(R Z4142 u86 86),Z7402,(R u68 Z174 68)⟩,⟨(R u121 Z1277 121),(R Z5167 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2239,Z5874,Z2239,Z2239⟩,⟨(R u121 Z2938 121),(R (R Z6698 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z440,Z4344,(R (R Z7563 u64 64) u128 128),Z440⟩,⟨(R u87 Z1597 87),(R Z5402 u90 90),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2428,Z6126,Z2428,Z2428⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z6900 u64 64) u128 128),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z707 15),(R Z4562 u106 106),(R Z7794 u47 47),(R u15 Z707 15)⟩,⟨(R u68 Z1863 68),(R (R Z5653 u103 103) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2639,Z6301,Z2639,Z2639⟩,⟨Z3547,(R (R Z7067 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3794,Z7274,(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R Z5079 u86 86) u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u121 Z2121 121),(R Z5774 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2807 53),Z6526,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z228,(R Z4186 u86 86),(R (R Z7433 u64 64) u128 128),Z228⟩,⟨Z1364,(R Z5189 u86 86),Z1364,Z1364⟩,⟨Z2268,Z5978,Z2268,Z2268⟩,⟨(R u57 Z2954 57),Z6734,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4470 u103 103),(R (R (R Z7631 u47 47) u64 64) u128 128),(R Z544 u79 79)⟩,⟨(R u65 Z1700 65),Z5449,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6181,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨(R Z3261 u128 128),Z6924,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4585 u106 106),(R Z7827 u47 47),(R u78 Z797 78)⟩,⟨Z1933,Z5675,Z1933,Z1933⟩,⟨Z2690,(R (R Z6346 u64 64) u128 128),Z2690,Z2690⟩,⟨Z3593,(R Z7142 u47 47),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3835,Z7299,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u87 Z1160 87),(R Z5099 u86 86),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2156,Z5807,Z2156,Z2156⟩,⟨(R Z2881 u64 64),(R (R Z6628 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4288 u90 90),Z7469,(R u4 Z341 4)⟩,⟨Z1392,(R Z5355 u90 90),Z1392,Z1392⟩,⟨(R (R Z2316 u47 47) u61 61),Z6021,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R u121 Z3026 121),Z6782,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4496,(R (R Z7677 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1770,(R Z5468 u106 106),Z1770,Z1770⟩,⟨(R Z2504 u128 128),Z6225,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3375,(R (R Z6970 u64 64) u128 128),Z3375,Z3375⟩⟩,⟨⟨Z864,Z4618,(R (R Z7851 u64 64) u128 128),Z864⟩,⟨Z1964,Z5697,Z1964,Z1964⟩,⟨Z2713,Z6382,Z2713,Z2713⟩,⟨Z3682,Z7179,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3877,Z7368,(R u4 Z157 4)⟩,⟨Z1182,(R (R Z5147 u86 86) u103 103),Z1182,Z1182⟩,⟨Z2220,Z5836,Z2220,Z2220⟩,⟨(R u57 Z2918 57),(R (R Z6669 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4312 u90 90),Z7501,(R u68 Z379 68)⟩,⟨(R u96 Z1438 96),(R (R Z5377 u90 90) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2348,Z6057,Z2348,Z2348⟩,⟨(R Z3078 u64 64),(R (R Z6838 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4536 u103 103),(R Z7727 u47 47),(R u78 Z682 78)⟩,⟨(R u4 Z1827 4),Z5487,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2585,Z6266,Z2585,Z2585⟩,⟨Z3472,(R (R Z7026 u64 64) u128 128),Z3472,Z3472⟩⟩,⟨⟨(R Z938 u23 23),Z4658,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z2001 u47 47),(R Z5722 u103 103),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R u53 Z2736 53) u61 61),Z6430,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,⟨Z3722,Z7200,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,Z7260,(R u1 Z18 1)⟩,⟨(R u4 Z982 4),Z4717,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2073,(R Z5760 u106 106),Z2073,Z2073⟩,⟨(R u53 Z2757 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4152 u86 86) u106 106),(R (R Z7410 u64 64) u128 128),(R u1 Z181 1)⟩,⟨(R Z1310 u30 30),(R Z5172 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2243,Z5934,Z2243,Z2243⟩,⟨(R u121 Z2942 121),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4350,Z7576,(R Z466 u14 14)⟩,⟨(R u96 Z1638 96),(R Z5407 u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2448 u103 103),Z6154,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),Z6905,(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4566 u106 106),(R (R Z7802 u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R u53 Z1885 53),(R Z5660 u103 103),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2659,Z6317,Z2659,Z2659⟩,⟨Z3564,(R Z7079 u47 47),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3801,(R (R Z7282 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1018,(R (R Z5084 u86 86) u90 90),Z1018,Z1018⟩,⟨(R u121 Z2128 121),(R Z5779 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2818 53),Z6573,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4254 u90 90),Z7442,(R Z254 u14 14)⟩,⟨Z1373,(R (R Z5317 u90 90) u106 106),Z1373,Z1373⟩,⟨Z2276,Z5986,Z2276,Z2276⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),Z6752,(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4475 u106 106),(R (R Z7642 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1734,(R (R Z5454 u103 103) u106 106),Z1734,Z1734⟩,⟨Z2482,Z6189,Z2482,Z2482⟩,⟨Z3325,Z6932,Z3325,Z3325⟩⟩,⟨⟨(R u96 Z803 96),Z4592,Z7833,(R u96 Z803 96)⟩,⟨Z1942,Z5680,Z1942,Z1942⟩,⟨Z2697,Z6353,Z2697,Z2697⟩,⟨Z3613,(R (R Z7157 u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3841,Z7305,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u87 Z1165 87),(R Z5129 u86 86),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2161,Z5813,Z2161,Z2161⟩,⟨Z2897,Z6637,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z351 4),(R Z4293 u90 90),Z7475,(R u4 Z351 4)⟩,⟨Z1403,(R Z5362 u90 90),Z1403,Z1403⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R Z6028 u64 64) u128 128),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u121 Z3036 121),Z6787,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4502,(R (R Z7684 u64 64) u128 128),(R u68 Z589 68)⟩,⟨Z1782,Z5473,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6232 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3413,(R Z6989 u47 47),Z3413,Z3413⟩⟩,⟨⟨Z887,Z4626,Z887,Z887⟩,⟨Z1968,Z5702,Z1968,Z1968⟩,⟨Z2717,Z6394,Z2717,Z2717⟩,⟨Z3690,(R Z7185 u47 47),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3881,(R Z7380 u47 47),(R u68 Z162 68)⟩,⟨(R Z1208 u32 32),(R (R Z5151 u86 86) u106 106),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2224,Z5843,Z2224,Z2224⟩,⟨(R u57 Z2926 57),Z6674,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4326 u103 103),Z7518,(R u1 Z392 1)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5382 u90 90),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u62 Z2354 62),Z6078,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3092,(R Z6866 u47 47),Z3092,Z3092⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4542 u103 103),(R Z7773 u47 47),(R u94 (R u78 Z686 78) 94)⟩,⟨(R u4 Z1834 4),Z5491,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2601,Z6277,Z2601,Z2601⟩,⟨Z3489,(R (R Z7033 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨(R u87 Z944 87),Z4674,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨Z2033,(R Z5728 u103 103),Z2033,Z2033⟩,⟨(R u117 Z2740 117),Z6442,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3730,(R Z7212 u47 47),Z3730,Z3730⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,(R (R Z7226 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z952,Z4683,Z952,Z952⟩,⟨Z2040,(R Z5737 u103 103),Z2040,Z2040⟩,⟨(R u117 Z2745 117),Z6465,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z167 68),(R Z3910 u90 90),(R Z7392 u47 47),(R u68 Z167 68)⟩,⟨(R u96 Z1226 96),(R Z5158 u86 86),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2232,Z5856,Z2232,Z2232⟩,⟨(R u121 Z2931 121),(R (R Z6686 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4334,(R Z7549 u47 47),(R u65 Z422 65)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5390 u90 90),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u62 Z2365 62),Z6093,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R Z3100 u128 128),(R (R Z6877 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4552 u103 103),(R Z7784 u47 47),(R u78 Z693 78)⟩,⟨(R u68 Z1851 68),Z5498,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2609,(R (R Z6289 u64 64) u128 128),Z2609,Z2609⟩,⟨Z3503,Z7038,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3783,Z7265,(R u65 Z24 65)⟩,⟨(R u4 Z990 4),Z4726,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2080 u103 103),(R Z5765 u106 106),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u62 (R u53 Z2762 53) 62),Z6506,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4166 u86 86),Z7423,(R u65 Z208 65)⟩,⟨Z1343,(R Z5178 u86 86),Z1343,Z1343⟩,⟨Z2252,Z5965,Z2252,Z2252⟩,⟨(R u62 (R u57 Z2947 57) 62),Z6716,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨(R u15 Z512 15),Z4356,Z7605,(R u15 Z512 15)⟩,⟨(R u96 Z1649 96),(R Z5414 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z6168 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6913,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4572 u106 106),(R Z7812 u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R u117 Z1917 117),(R Z5666 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2665,Z6329,Z2665,Z2665⟩,⟨Z3581,Z7107,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3823,(R (R Z7289 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5092 u86 86) u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2141,(R Z5787 u106 106),Z2141,Z2141⟩,⟨(R u117 Z2843 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z290 15),(R (R Z4272 u90 90) u103 103),(R (R Z7460 u64 64) u128 128),(R u15 Z290 15)⟩,⟨Z1381,(R Z5322 u90 90),Z1381,Z1381⟩,⟨(R Z2290 u106 106),Z6002,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3003 57),Z6767,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4482,Z7663,(R u4 Z561 4)⟩,⟨Z1750,(R Z5460 u103 103),Z1750,Z1750⟩,⟨Z2491,Z6210,Z2491,Z2491⟩,⟨Z3352,Z6940,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),Z4604,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z840 65)⟩,⟨Z1950,Z5686,Z1950,Z1950⟩,⟨Z2703,Z6366,Z2703,Z2703⟩,⟨Z3641,(R Z7167 u47 47),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3861,Z7334,(R u4 Z148 4)⟩,⟨(R u87 Z1175 87),(R Z5134 u86 86),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z2210 u47 47),Z5823,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2908,(R (R Z6649 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z366 68),(R Z4300 u90 90),(R Z7483 u47 47),(R u68 Z366 68)⟩,⟨(R Z1419 u32 32),(R (R Z5369 u90 90) u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2334,Z6038,Z2334,Z2334⟩,⟨(R u121 Z3041 121),Z6798,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),(R (R Z4516 u103 103) u106 106),Z7706,(R u29 (R u15 Z615 15) 29)⟩,⟨(R Z1814 u103 103),Z5478,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6241,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3424,(R Z7006 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4645,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1974,(R (R Z5710 u103 103) u106 106),Z1974,Z1974⟩,⟨(R u53 Z2725 53),Z6405,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3710,Z7191,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R Z7235 u47 47),(R u1 Z9 1)⟩,⟨(R u87 Z961 87),Z4692,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2052,(R Z5747 u103 103),Z2052,Z2052⟩,⟨(R u117 Z2750 117),Z6477,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z171 68),(R (R Z4126 u86 86) u90 90),(R (R Z7397 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5164 u86 86),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2236,Z5865,Z2236,Z2236⟩,⟨(R u121 Z2935 121),Z6693,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4339,Z7557,(R u65 Z430 65)⟩,⟨(R u96 (R u87 Z1584 87) 96),(R Z5397 u90 90),(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R u78 Z2383 78),Z6106,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3104 u128 128),Z6884,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R Z4558 u106 106),(R (R Z7790 u64 64) u128 128),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u68 Z1859 68),Z5503,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2623,Z6294,Z2623,Z2623⟩,⟨Z3531,(R (R Z7052 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,(R Z7269 u47 47),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R Z5076 u86 86) u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2086 57),(R Z5770 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2785 117),Z6517,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4176 u86 86),Z7430,(R u65 Z218 65)⟩,⟨Z1355,(R Z5183 u86 86),Z1355,Z1355⟩,⟨Z2264,Z5973,Z2264,Z2264⟩,⟨(R u62 (R u57 Z2951 57) 62),Z6727,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R Z540 u79 79),Z4366,(R Z7620 u47 47),(R Z540 u79 79)⟩,⟨(R u65 Z1689 65),Z5445,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2469,Z6174,Z2469,Z2469⟩,⟨(R Z3258 u128 128),Z6920,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4578 u106 106),(R (R Z7822 u64 64) u128 128),(R u15 Z767 15)⟩,⟨Z1928,(R Z5671 u106 106),Z1928,Z1928⟩,⟨Z2671,Z6341,Z2671,Z2671⟩,⟨Z3586,Z7124,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3829,Z7295,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z1156 87),(R Z5096 u86 86),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2149,Z5801,Z2149,Z2149⟩,⟨Z2866,Z6621,Z2866,Z2866⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4276 u90 90) u106 106),Z7464,(R u4 Z335 4)⟩,⟨Z1389,(R (R Z5352 u90 90) u103 103),Z1389,Z1389⟩,⟨(R Z2294 u106 106),Z6013,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3013 57),Z6779,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4490,Z7671,(R u68 Z574 68)⟩,⟨(R Z1763 u106 106),(R Z5465 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2501 u128 128),(R Z6221 u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3359,(R (R Z6945 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),Z4610,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z851 65)⟩,⟨Z1961,Z5693,Z1961,Z1961⟩,⟨Z2707,Z6374,Z2707,Z2707⟩,⟨Z3651,Z7173,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3874,(R (R Z7352 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u87 Z1179 87),(R (R Z5142 u86 86) u103 103),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2216,Z5831,Z2216,Z2216⟩,⟨(R u57 Z2914 57),Z6658,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4304 u90 90),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u96 Z1427 96),(R (R Z5374 u90 90) u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2345,Z6050,Z2345,Z2345⟩,⟨(R Z3074 u64 64),(R (R Z6828 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4530 u103 103),(R Z7720 u47 47),(R u78 Z679 78)⟩,⟨Z1818,Z5483,Z1818,Z1818⟩,⟨Z2576,Z6250,Z2576,Z2576⟩,⟨Z3469,(R Z7019 u47 47),Z3469,Z3469⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4650,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1984,(R (R Z5714 u103 103) u106 106),Z1984,Z1984⟩,⟨(R u53 Z2731 53),Z6418,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3718,Z7197,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3760,(R Z7245 u47 47),(R u1 Z13 1)⟩,⟨(R u4 Z976 4),Z4706,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2070,(R Z5756 u106 106),Z2070,Z2070⟩,⟨(R u53 Z2754 53),Z6486,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z175,(R (R Z4146 u86 86) u103 103),Z7406,Z175⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5168 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2240,Z5898,Z2240,Z2240⟩,⟨(R u121 Z2939 121),(R (R Z6700 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4345,(R (R (R Z7565 u47 47) u64 64) u128 128),(R Z461 u14 14)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5403 u90 90),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2430,Z6142,Z2430,Z2430⟩,⟨(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),Z6901,(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4563 u106 106),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u15 Z708 15)⟩,⟨(R u68 Z1864 68),(R Z5654 u103 103),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2645,Z6302,Z2645,Z2645⟩,⟨Z3548,Z7071,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,(R Z7275 u47 47),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R Z5080 u86 86) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2123 121),(R Z5775 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2808 53),(R (R Z6529 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4187 u86 86),Z7439,(R Z249 u14 14)⟩,⟨Z1367,(R Z5191 u86 86),Z1367,Z1367⟩,⟨Z2273,Z5981,Z2273,Z2273⟩,⟨(R u57 Z2955 57),Z6740,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4472 u103 103),(R (R Z7632 u64 64) u128 128),(R Z545 u79 79)⟩,⟨Z1706,Z5450,Z1706,Z1706⟩,⟨(R (R Z2478 u47 47) u64 64),Z6182,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3263,Z6928,Z3263,Z3263⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4586 u106 106),(R (R Z7829 u64 64) u128 128),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1935,Z5676,Z1935,Z1935⟩,⟨Z2692,(R (R Z6348 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3594,(R (R Z7144 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3837,Z7302,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u87 Z1161 87),(R Z5101 u86 86),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2157,Z5808,Z2157,Z2157⟩,⟨Z2882,Z6630,Z2882,Z2882⟩⟩,⟨⟨(R u4 Z345 4),(R Z4289 u90 90),(R Z7471 u47 47),(R u4 Z345 4)⟩,⟨Z1393,(R Z5356 u90 90),Z1393,Z1393⟩,⟨(R (R Z2318 u47 47) u61 61),Z6022,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R u121 Z3027 121),Z6784,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4498,(R Z7679 u47 47),(R u68 Z583 68)⟩,⟨Z1771,(R Z5469 u106 106),Z1771,Z1771⟩,⟨(R Z2505 u128 128),Z6226,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3376,Z6973,Z3376,Z3376⟩⟩,⟨⟨Z877,Z4620,(R (R (R Z7852 u47 47) u64 64) u128 128),Z877⟩,⟨Z1965,Z5698,Z1965,Z1965⟩,⟨Z2714,Z6386,Z2714,Z2714⟩,⟨Z3683,Z7180,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3878,(R (R Z7369 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1195,(R (R Z5148 u86 86) u106 106),Z1195,Z1195⟩,⟨Z2221,Z5838,Z2221,Z2221⟩,⟨(R u57 Z2920 57),(R (R Z6670 u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z384,Z4321,Z7508,Z384⟩,⟨(R u96 Z1439 96),(R (R Z5378 u90 90) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2349,Z6069,Z2349,Z2349⟩,⟨Z3086,(R Z6853 u47 47),Z3086,Z3086⟩⟩,⟨⟨(R u78 Z683 78),(R Z4538 u103 103),Z7728,(R u78 Z683 78)⟩,⟨(R u4 Z1828 4),Z5488,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2598,Z6270,Z2598,Z2598⟩,⟨Z3473,(R Z7028 u47 47),Z3473,Z3473⟩⟩,⟨⟨(R Z940 u23 23),Z4660,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z2003 u47 47),(R Z5724 u103 103),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2737 117),Z6433,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3725,(R (R Z7201 u64 64) u128 128),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3776,Z7261,(R u65 Z20 65)⟩,⟨(R u4 Z984 4),Z4718,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2076,(R Z5761 u106 106),Z2076,Z2076⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6498,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4158 u86 86),Z7412,(R u1 Z182 1)⟩,⟨(R Z1311 u30 30),(R Z5173 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2244,Z5953,Z2244,Z2244⟩,⟨(R u121 Z2943 121),(R (R Z6709 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4352,(R (R Z7577 u64 64) u128 128),(R (R Z490 u90 90) u106 106)⟩,⟨(R u96 Z1640 96),(R Z5408 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6158 u47 47),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R (R u62 (R Z3184 u30 30) 62) u64 64),Z6906,(R (R u62 (R Z3184 u30 30) 62) u64 64),(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4567 u106 106),Z7804,(R u15 Z716 15)⟩,⟨(R u117 Z1903 117),(R Z5662 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2660,Z6318,Z2660,Z2660⟩,⟨Z3566,(R (R Z7081 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3803,Z7283,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,(R (R Z5085 u86 86) u90 90),Z1023,Z1023⟩,⟨(R Z2131 u106 106),(R Z5780 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2820 53),Z6581,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4255 u90 90),(R (R Z7443 u64 64) u128 128),(R u78 Z263 78)⟩,⟨Z1375,(R Z5318 u90 90),Z1375,Z1375⟩,⟨Z2278,Z5993,Z2278,Z2278⟩,⟨Z2999,Z6755,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z554 4),(R Z4476 u106 106),(R Z7657 u47 47),(R u4 Z554 4)⟩,⟨Z1735,(R Z5456 u103 103),Z1735,Z1735⟩,⟨Z2484,Z6190,Z2484,Z2484⟩,⟨Z3331,Z6934,Z3331,Z3331⟩⟩,⟨⟨(R u96 Z804 96),Z4596,(R Z7834 u47 47),(R u96 Z804 96)⟩,⟨Z1944,Z5681,Z1944,Z1944⟩,⟨Z2698,Z6354,Z2698,Z2698⟩,⟨Z3620,Z7159,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3854,(R (R Z7306 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u87 Z1167 87),(R Z5130 u86 86),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2162,Z5815,Z2162,Z2162⟩,⟨Z2901,Z6638,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z352 4),(R Z4294 u90 90),(R Z7476 u47 47),(R u4 Z352 4)⟩,⟨Z1404,(R (R (R Z5363 u90 90) u103 103) u106 106),Z1404,Z1404⟩,⟨Z2322,Z6030,Z2322,Z2322⟩,⟨(R u121 Z3037 121),Z6788,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4504,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z590 68)⟩,⟨Z1787,Z5474,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6233,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3415,(R (R Z6991 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨Z888,Z4628,Z888,Z888⟩,⟨Z1969,Z5704,Z1969,Z1969⟩,⟨Z2718,(R (R Z6398 u64 64) u128 128),Z2718,Z2718⟩,⟨Z3692,Z7186,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3882,(R (R Z7382 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u96 (R u87 Z1213 87) 96),(R (R Z5152 u86 86) u106 106),(R u96 (R u87 Z1213 87) 96),(R u96 (R u87 Z1213 87) 96)⟩,⟨Z2225,Z5846,Z2225,Z2225⟩,⟨(R u57 Z2927 57),(R Z6678 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4328 u103 103),Z7520,(R u1 Z398 1)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5383 u90 90),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u62 Z2356 62),Z6081,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3093,(R (R Z6868 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u78 Z687 78),(R Z4544 u103 103),Z7777,(R u78 Z687 78)⟩,⟨(R u4 Z1836 4),Z5493,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2602,(R Z6282 u47 47),Z2602,Z2602⟩,⟨Z3491,(R Z7034 u47 47),Z3491,Z3491⟩⟩,⟨⟨Z945,Z4676,Z945,Z945⟩,⟨Z2034,(R Z5729 u103 103),Z2034,Z2034⟩,⟨(R u117 Z2741 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3732,(R (R Z7214 u64 64) u128 128),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z7227,(R u1 Z6 1)⟩,⟨(R u87 Z954 87),Z4684,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z2042,(R Z5742 u103 103),Z2042,Z2042⟩,⟨(R u117 Z2747 117),Z6466,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z168 68),Z3914,(R (R Z7394 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u96 Z1228 96),(R Z5159 u86 86),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2233,Z5859,Z2233,Z2233⟩,⟨(R u121 Z2932 121),(R (R Z6688 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4336,Z7553,(R u65 Z424 65)⟩,⟨(R u29 Z1566 29),(R Z5393 u90 90),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2370 u14 14),Z6094,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R Z3101 u128 128),(R (R Z6880 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),(R Z4553 u106 106),(R (R Z7786 u64 64) u128 128),(R u94 (R u78 Z694 78) 94)⟩,⟨(R u68 Z1853 68),Z5499,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2610,(R (R Z6290 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3505,Z7042,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3784,Z7266,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),Z4727,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2081 u103 103),(R Z5767 u106 106),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2763 53),Z6510,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4169 u86 86),Z7425,(R u65 Z212 65)⟩,⟨Z1346,(R Z5179 u86 86),Z1346,Z1346⟩,⟨Z2254,Z5966,Z2254,Z2254⟩,⟨(R u57 Z2948 57),Z6719,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z517,Z4358,(R (R Z7611 u64 64) u128 128),Z517⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5416 u90 90),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2454,Z6169,Z2454,Z2454⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z6914 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4575 u106 106),(R (R Z7814 u64 64) u128 128),(R (R u15 Z729 15) u47 47)⟩,⟨(R Z1919 u103 103),(R Z5667 u106 106),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2666,Z6330,Z2666,Z2666⟩,⟨Z3582,(R (R Z7117 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3826,(R Z7290 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R Z5093 u86 86),Z1088,Z1088⟩,⟨Z2145,Z5792,Z2145,Z2145⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z6600 u64 64) u128 128),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u87 Z310 87),(R (R Z4273 u90 90) u106 106),Z7461,(R u87 Z310 87)⟩,⟨Z1384,(R Z5323 u90 90),Z1384,Z1384⟩,⟨(R Z2291 u106 106),Z6006,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3010 57),Z6775,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4484,Z7665,(R u4 Z563 4)⟩,⟨(R Z1760 u106 106),(R Z5461 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2493,Z6213,Z2493,Z2493⟩,⟨Z3353,Z6942,Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),Z4605,(R (R Z7842 u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1951,Z5687,Z1951,Z1951⟩,⟨Z2704,Z6369,Z2704,Z2704⟩,⟨Z3642,(R (R Z7169 u64 64) u128 128),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3866,Z7339,(R u4 Z149 4)⟩,⟨(R u87 Z1176 87),(R Z5137 u86 86),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R Z2212 u47 47),Z5824,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z2909 u128 128),(R (R Z6650 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4301 u90 90),Z7484,(R u68 Z367 68)⟩,⟨(R Z1420 u32 32),(R (R Z5370 u90 90) u103 103),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2336,Z6041,Z2336,Z2336⟩,⟨Z3052,Z6821,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z632 78),(R Z4520 u103 103),(R Z7715 u47 47),(R u78 Z632 78)⟩,⟨Z1815,Z5480,Z1815,Z1815⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6242,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,(R (R Z7008 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R Z913 u86 86),Z4646,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1975,(R (R Z5711 u103 103) u106 106),Z1975,Z1975⟩,⟨(R u53 Z2726 53),Z6406,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3712,Z7193,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3756,(R (R Z7237 u64 64) u128 128),(R u1 Z10 1)⟩,⟨Z967,Z4696,Z967,Z967⟩,⟨Z2056,(R Z5749 u103 103),Z2056,Z2056⟩,⟨(R u117 Z2751 117),Z6478,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4128 u86 86) u90 90),Z7399,(R u68 Z172 68)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5165 u86 86),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2237,Z5867,Z2237,Z2237⟩,⟨(R u121 Z2936 121),Z6694,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4340,(R Z7558 u47 47),(R u65 Z431 65)⟩,⟨(R u96 Z1586 96),(R Z5399 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u78 Z2389 78),Z6110,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6885,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4559 u106 106),(R Z7791 u47 47),(R u78 Z700 78)⟩,⟨(R u68 Z1860 68),Z5505,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2634,Z6297,Z2634,Z2634⟩,⟨Z3534,Z7053,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3791,(R (R Z7271 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z5077 u86 86) u90 90) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2089 57),(R Z5771 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2805 u86 86) u126 126),Z6518,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4178 u86 86),(R Z7431 u47 47),(R u65 Z219 65)⟩,⟨Z1358,(R Z5186 u86 86),Z1358,Z1358⟩,⟨Z2266,Z5974,Z2266,Z2266⟩,⟨(R u62 (R u57 Z2952 57) 62),(R (R Z6730 u64 64) u128 128),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R Z541 u79 79),Z4367,(R (R Z7622 u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R u65 Z1694 65),Z5446,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2472,Z6177,Z2472,Z2472⟩,⟨(R Z3259 u128 128),Z6921,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4579 u106 106),Z7823,(R (R Z784 u14 14) u32 32)⟩,⟨Z1929,Z5672,Z1929,Z1929⟩,⟨Z2677,Z6342,Z2677,Z2677⟩,⟨Z3589,Z7126,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3830,Z7296,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z1157 87),(R Z5097 u86 86),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2151,Z5802,Z2151,Z2151⟩,⟨Z2878,(R (R Z6625 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z339 4),(R Z4284 u90 90),Z7466,(R u4 Z339 4)⟩,⟨Z1390,(R (R Z5353 u90 90) u106 106),Z1390,Z1390⟩,⟨Z2295,Z6014,Z2295,Z2295⟩,⟨(R u57 Z3014 57),Z6780,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4492,(R (R Z7672 u64 64) u128 128),(R u68 Z577 68)⟩,⟨(R Z1764 u106 106),(R Z5466 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2502,(R Z6222 u47 47),Z2502,Z2502⟩,⟨Z3372,Z6950,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z854 65),Z4612,(R (R Z7848 u64 64) u128 128),(R u65 Z854 65)⟩,⟨Z1962,Z5694,Z1962,Z1962⟩,⟨Z2709,Z6378,Z2709,Z2709⟩,⟨Z3675,Z7176,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3875,Z7365,(R u4 Z153 4)⟩,⟨(R u87 Z1180 87),(R (R Z5144 u86 86) u103 103),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2217,Z5832,Z2217,Z2217⟩,⟨(R u57 Z2916 57),(R Z6662 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4309 u90 90),(R (R Z7488 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1429,(R (R Z5375 u90 90) u106 106),Z1429,Z1429⟩,⟨Z2346,Z6053,Z2346,Z2346⟩,⟨(R Z3075 u64 64),Z6831,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4532 u103 103),(R (R Z7722 u64 64) u128 128),(R u78 Z680 78)⟩,⟨(R u4 Z1822 4),Z5484,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2581,Z6261,Z2581,Z2581⟩,⟨Z3470,(R (R Z7021 u64 64) u128 128),Z3470,Z3470⟩⟩,⟨⟨Z917,Z4652,Z917,Z917⟩,⟨Z1990,(R (R Z5716 u103 103) u106 106),Z1990,Z1990⟩,⟨(R u53 Z2732 53),Z6422,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3719,Z7198,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3762,Z7246,(R u1 Z14 1)⟩,⟨(R u4 Z978 4),Z4707,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2071,(R Z5757 u106 106),Z2071,Z2071⟩,⟨(R u62 (R u53 Z2755 53) 62),(R (R Z6489 u64 64) u128 128),(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4148 u86 86) u103 103),Z7407,(R u1 Z176 1)⟩,⟨Z1291,(R Z5169 u86 86),Z1291,Z1291⟩,⟨Z2241,Z5910,Z2241,Z2241⟩,⟨(R u121 Z2940 121),(R Z6701 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4346,(R (R Z7566 u64 64) u128 128),(R Z462 u14 14)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5404 u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2433,Z6146,Z2433,Z2433⟩,⟨(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),Z6902,(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4564 u106 106),(R (R Z7796 u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R u53 Z1874 53),(R Z5657 u103 103),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2649,Z6305,Z2649,Z2649⟩,⟨Z3550,Z7077,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R (R Z7277 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R Z5081 u86 86) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2125 121),(R Z5776 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2809 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4188 u86 86),Z7440,(R Z250 u14 14)⟩,⟨Z1370,(R Z5315 u90 90),Z1370,Z1370⟩,⟨Z2274,Z5982,Z2274,Z2274⟩,⟨(R u57 Z2956 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z546,(R Z4473 u106 106),Z7639,Z546⟩,⟨Z1712,Z5451,Z1712,Z1712⟩,⟨(R (R Z2479 u47 47) u64 64),Z6185,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3317,(R Z6929 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z799 78),(R Z4587 u106 106),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u78 Z799 78)⟩,⟨Z1937,Z5677,Z1937,Z1937⟩,⟨Z2693,Z6349,Z2693,Z2693⟩,⟨Z3595,(R (R Z7151 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3839,Z7303,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u87 Z1163 87),(R (R Z5127 u86 86) u103 103),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2159,Z5810,Z2159,Z2159⟩,⟨(R Z2883 u64 64),Z6633,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4290 u90 90),Z7472,(R u4 Z346 4)⟩,⟨Z1394,(R Z5358 u90 90),Z1394,Z1394⟩,⟨(R (R Z2319 u47 47) u61 61),(R (R Z6025 u64 64) u128 128),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R u121 Z3028 121),Z6785,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4500,(R (R Z7681 u64 64) u128 128),(R u68 Z586 68)⟩,⟨Z1776,(R Z5470 u106 106),Z1776,Z1776⟩,⟨(R Z2506 u128 128),(R (R Z6229 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3378,Z6978,Z3378,Z3378⟩⟩,⟨⟨Z882,Z4624,Z882,Z882⟩,⟨Z1966,Z5699,Z1966,Z1966⟩,⟨Z2715,(R Z6390 u47 47),Z2715,Z2715⟩,⟨Z3684,Z7183,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3879,(R Z7374 u47 47),(R u68 Z160 68)⟩,⟨(R (R Z1203 u23 23) u32 32),(R (R Z5149 u86 86) u106 106),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2222,Z5839,Z2222,Z2222⟩,⟨(R u57 Z2921 57),(R (R Z6672 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z387,Z4322,Z7510,Z387⟩,⟨(R Z1444 u90 90),(R (R Z5379 u90 90) u106 106),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u62 Z2351 62),Z6073,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3087,(R (R Z6855 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4540 u103 103),(R (R Z7729 u64 64) u128 128),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u4 Z1831 4),Z5489,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2599,Z6273,Z2599,Z2599⟩,⟨Z3475,(R (R Z7030 u64 64) u128 128),Z3475,Z3475⟩⟩,⟨⟨Z941,Z4670,Z941,Z941⟩,⟨Z2030,(R Z5726 u103 103),Z2030,Z2030⟩,⟨(R u117 Z2738 117),Z6434,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3726,Z7206,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3778,(R Z7262 u47 47),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),Z4719,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2077 u103 103),(R Z5762 u106 106),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u53 Z2759 53),Z6501,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4160 u86 86),Z7416,(R u65 Z202 65)⟩,⟨Z1312,(R Z5174 u86 86),Z1312,Z1312⟩,⟨Z2245,Z5954,Z2245,Z2245⟩,⟨(R u121 Z2944 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z493,Z4353,Z7586,Z493⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5409 u90 90),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R Z2450 u79 79),Z6162,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3211,Z6908,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z717 15),(R Z4568 u106 106),(R (R Z7807 u64 64) u128 128),(R u15 Z717 15)⟩,⟨(R u117 Z1905 117),(R Z5663 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2661,Z6321,Z2661,Z2661⟩,⟨Z3568,Z7087,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3806,(R Z7284 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R (R Z5087 u86 86) u90 90),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z2137,(R Z5782 u106 106),Z2137,Z2137⟩,⟨(R u117 Z2833 117),(R Z6592 u47 47),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4256 u90 90),Z7456,(R u78 Z269 78)⟩,⟨Z1377,(R Z5319 u90 90),Z1377,Z1377⟩,⟨Z2285,Z5994,Z2285,Z2285⟩,⟨(R u57 Z3000 57),Z6760,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4477,(R (R Z7659 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1736,(R Z5457 u103 103),Z1736,Z1736⟩,⟨Z2485,Z6201,Z2485,Z2485⟩,⟨Z3337,Z6935,Z3337,Z3337⟩⟩,⟨⟨Z811,Z4597,(R (R Z7836 u64 64) u128 128),Z811⟩,⟨Z1945,Z5682,Z1945,Z1945⟩,⟨Z2699,Z6357,Z2699,Z2699⟩,⟨Z3633,(R (R Z7162 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3858,Z7315,(R u4 Z145 4)⟩,⟨(R u87 Z1169 87),(R Z5131 u86 86),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2189,Z5817,Z2189,Z2189⟩,⟨Z2904,(R Z6642 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z353 4),(R Z4296 u90 90),(R (R Z7478 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1409,(R (R Z5364 u90 90) u103 103),Z1409,Z1409⟩,⟨Z2325,Z6033,Z2325,Z2325⟩,⟨(R u121 Z3038 121),Z6789,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4510,(R (R Z7687 u64 64) u128 128),(R u68 Z592 68)⟩,⟨Z1789,Z5475,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6234,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3417,Z7003,Z3417,Z3417⟩⟩,⟨⟨Z889,Z4632,Z889,Z889⟩,⟨Z1971,Z5706,Z1971,Z1971⟩,⟨(R u53 Z2721 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3696,(R (R Z7187 u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3883,(R Z7385 u47 47),(R u68 Z164 68)⟩,⟨(R u96 (R u87 Z1216 87) 96),(R (R Z5153 u86 86) u106 106),(R u96 (R u87 Z1216 87) 96),(R u96 (R u87 Z1216 87) 96)⟩,⟨Z2226,Z5849,Z2226,Z2226⟩,⟨(R u57 Z2928 57),Z6681,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4329 u106 106),(R (R Z7521 u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5386 u90 90),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2359,Z6082,Z2359,Z2359⟩,⟨Z3094,(R (R Z6873 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R Z4549 u103 103),(R Z7779 u47 47),(R u94 (R u78 Z688 78) 94)⟩,⟨(R u4 Z1837 4),Z5494,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2606,(R Z6284 u47 47),Z2606,Z2606⟩,⟨Z3493,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z947,Z4678,Z947,Z947⟩,⟨Z2035,(R Z5731 u103 103),Z2035,Z2035⟩,⟨(R u117 Z2742 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3733,Z7216,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,Z7229,(R u1 Z7 1)⟩,⟨(R u87 Z956 87),Z4689,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2044,(R Z5744 u103 103),Z2044,Z2044⟩,⟨(R u117 Z2748 117),Z6473,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z169 68),(R Z3934 u106 106),(R Z7395 u47 47),(R u68 Z169 68)⟩,⟨Z1235,(R Z5161 u86 86),Z1235,Z1235⟩,⟨Z2234,Z5861,Z2234,Z2234⟩,⟨(R u121 Z2933 121),(R Z6689 u47 47),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4337,(R Z7554 u47 47),(R u65 Z427 65)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5394 u90 90),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨Z2376,(R (R Z6098 u64 64) u128 128),Z2376,Z2376⟩,⟨Z3102,(R (R (R Z6882 u47 47) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4554 u106 106),Z7787,(R u94 (R u78 Z695 78) 94)⟩,⟨(R u68 Z1854 68),Z5500,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2611,(R (R Z6292 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3527,Z7048,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3786,Z7267,(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),Z4728,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2082,(R Z5768 u106 106),Z2082,Z2082⟩,⟨(R u117 Z2780 117),Z6513,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4170 u86 86),Z7426,(R u65 Z213 65)⟩,⟨Z1347,(R Z5180 u86 86),Z1347,Z1347⟩,⟨Z2256,Z5969,Z2256,Z2256⟩,⟨(R u57 Z2949 57),Z6722,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z529,Z4360,Z7613,Z529⟩,⟨Z1659,(R Z5443 u103 103),Z1659,Z1659⟩,⟨Z2465,Z6170,Z2465,Z2465⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z6916 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z758,(R Z4576 u106 106),(R (R (R Z7816 u47 47) u64 64) u128 128),Z758⟩,⟨Z1924,(R Z5668 u106 106),Z1924,Z1924⟩,⟨Z2667,Z6333,Z2667,Z2667⟩,⟨Z3583,Z7122,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3827,(R (R (R Z7291 u47 47) u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1098 u30 30),(R Z5094 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2147,Z5793,Z2147,Z2147⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6602,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4274 u90 90) u106 106),Z7462,(R (R Z329 u79 79) u103 103)⟩,⟨Z1387,(R Z5324 u90 90),Z1387,Z1387⟩,⟨(R Z2292 u106 106),Z6009,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3011 57),(R Z6776 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4486,(R (R Z7666 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1761,(R Z5463 u103 103),Z1761,Z1761⟩,⟨Z2495,Z6217,Z2495,Z2495⟩,⟨Z3355,(R Z6943 u47 47),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),Z4608,(R Z7843 u47 47),(R u65 Z845 65)⟩,⟨Z1954,Z5689,Z1954,Z1954⟩,⟨Z2705,Z6370,Z2705,Z2705⟩,⟨Z3647,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3868,(R (R Z7342 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u87 Z1177 87),(R (R (R Z5138 u86 86) u103 103) u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2214 u47 47),Z5827,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z2910 u128 128),(R (R Z6652 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4302 u90 90),(R (R Z7485 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u96 Z1425 96),(R (R Z5372 u90 90) u103 103),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2342,Z6042,Z2342,Z2342⟩,⟨Z3072,Z6823,Z3072,Z3072⟩⟩,⟨⟨(R u78 Z634 78),(R Z4524 u103 103),(R (R Z7717 u64 64) u128 128),(R u78 Z634 78)⟩,⟨(R Z1816 u103 103),Z5481,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6245,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3462,Z7012,Z3462,Z3462⟩⟩,⟨⟨(R Z914 u90 90),Z4647,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1976,(R (R Z5712 u103 103) u106 106),Z1976,Z1976⟩,⟨(R u53 Z2728 53),Z6414,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3713,Z7194,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3758,Z7242,(R u1 Z11 1)⟩,⟨Z970,Z4698,Z970,Z970⟩,⟨Z2067,(R Z5751 u103 103),Z2067,Z2067⟩,⟨(R u117 Z2752 117),(R Z6481 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4130 u86 86),Z7400,(R u68 Z173 68)⟩,⟨(R u121 Z1276 121),(R Z5166 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2238,Z5870,Z2238,Z2238⟩,⟨(R u121 Z2937 121),(R (R Z6697 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z436,Z4343,Z7562,Z436⟩,⟨(R u96 (R u87 Z1588 87) 96),(R Z5400 u90 90),(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6122,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6886,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4560 u106 106),(R (R Z7793 u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R u68 Z1862 68),Z5507,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2635,Z6298,Z2635,Z2635⟩,⟨Z3546,(R Z7065 u47 47),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3793,Z7273,(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5078 u86 86) u90 90) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2095 57),(R Z5773 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,Z6525,Z2806,Z2806⟩⟩,⟨⟨Z225,(R Z4185 u86 86),Z7432,Z225⟩,⟨Z1363,(R Z5187 u86 86),Z1363,Z1363⟩,⟨Z2267,Z5977,Z2267,Z2267⟩,⟨(R u62 (R u57 Z2953 57) 62),Z6733,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z543,Z4368,(R (R Z7629 u64 64) u128 128),Z543⟩,⟨(R u65 Z1698 65),Z5447,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6178,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R Z3260 u128 128),Z6923,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4580 u106 106),(R (R Z7826 u64 64) u128 128),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1931,Z5673,Z1931,Z1931⟩,⟨Z2689,(R (R Z6345 u64 64) u128 128),Z2689,Z2689⟩,⟨Z3591,(R (R Z7127 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3833,Z7298,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u87 Z1158 87),(R Z5098 u86 86),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2154,Z5806,Z2154,Z2154⟩,⟨(R Z2880 u64 64),(R (R Z6626 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4286 u90 90),(R (R Z7467 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1391,(R Z5354 u90 90),Z1391,Z1391⟩,⟨Z2302,(R Z6018 u47 47),Z2302,Z2302⟩,⟨(R u57 Z3015 57),Z6781,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4494,Z7674,(R u68 Z580 68)⟩,⟨Z1765,(R Z5467 u106 106),Z1765,Z1765⟩,⟨(R Z2503 u128 128),(R Z6224 u47 47),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3373,(R (R Z6958 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z859,Z4617,(R (R (R Z7850 u47 47) u64 64) u128 128),Z859⟩,⟨Z1963,Z5695,Z1963,Z1963⟩,⟨Z2710,Z6381,Z2710,Z2710⟩,⟨Z3677,Z7177,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3876,(R Z7367 u47 47),(R u4 Z154 4)⟩,⟨(R u87 Z1181 87),(R (R Z5145 u86 86) u103 103),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2219,Z5834,Z2219,Z2219⟩,⟨(R u57 Z2917 57),Z6666,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4310 u90 90),Z7490,(R u68 Z378 68)⟩,⟨Z1430,(R (R Z5376 u90 90) u106 106),Z1430,Z1430⟩,⟨Z2347,Z6054,Z2347,Z2347⟩,⟨(R Z3077 u64 64),Z6833,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4534 u103 103),(R Z7724 u47 47),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u4 Z1825 4),Z5485,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2582,Z6265,Z2582,Z2582⟩,⟨Z3471,Z7023,Z3471,Z3471⟩⟩,⟨⟨Z926,Z4656,Z926,Z926⟩,⟨(R Z1998 u47 47),(R Z5721 u103 103),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2735 53),Z6426,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3721,(R Z7199 u47 47),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3763,(R (R Z7247 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u4 Z980 4),Z4708,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2072,(R Z5758 u106 106),Z2072,Z2072⟩,⟨(R u53 Z2756 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4150 u86 86) u106 106),(R Z7408 u47 47),(R u1 Z180 1)⟩,⟨Z1302,(R Z5171 u86 86),Z1302,Z1302⟩,⟨Z2242,Z5918,Z2242,Z2242⟩,⟨(R u121 Z2941 121),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z464,Z4347,Z7567,Z464⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5405 u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2439,Z6150,Z2439,Z2439⟩,⟨(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),Z6903,(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4565 u106 106),Z7799,(R u15 Z711 15)⟩,⟨(R u53 Z1879 53),(R Z5658 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2658,Z6306,Z2658,Z2658⟩,⟨Z3563,Z7078,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R Z7280 u47 47),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R (R Z5082 u86 86) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2126 121),(R Z5778 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2817 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4253 u90 90),(R Z7441 u47 47),(R Z253 u14 14)⟩,⟨Z1372,(R (R Z5316 u90 90) u103 103),Z1372,Z1372⟩,⟨Z2275,Z5985,Z2275,Z2275⟩,⟨(R u121 Z2974 121),Z6749,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4474 u106 106),Z7641,(R u4 Z548 4)⟩,⟨Z1729,Z5453,Z1729,Z1729⟩,⟨Z2481,Z6186,Z2481,Z2481⟩,⟨Z3319,(R (R Z6931 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4588 u106 106),(R (R Z7832 u64 64) u128 128),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1939,Z5679,Z1939,Z1939⟩,⟨Z2694,Z6350,Z2694,Z2694⟩,⟨Z3596,(R Z7155 u47 47),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3840,(R Z7304 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u87 Z1164 87),(R (R Z5128 u86 86) u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2160,Z5811,Z2160,Z2160⟩,⟨Z2891,Z6634,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z347 4),(R Z4291 u90 90),(R (R Z7473 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1398,(R Z5360 u90 90),Z1398,Z1398⟩,⟨(R Z2320 u61 61),(R (R Z6026 u64 64) u128 128),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u121 Z3029 121),Z6786,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4501,(R Z7682 u47 47),(R u68 Z587 68)⟩,⟨Z1777,(R Z5472 u106 106),Z1777,Z1777⟩,⟨Z2507,(R (R Z6230 u64 64) u128 128),Z2507,Z2507⟩,⟨Z3412,(R (R Z6981 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z885,Z4625,Z885,Z885⟩,⟨Z1967,Z5701,Z1967,Z1967⟩,⟨Z2716,Z6393,Z2716,Z2716⟩,⟨Z3686,Z7184,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3880,(R (R Z7376 u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R (R Z1207 u23 23) u32 32),(R (R Z5150 u86 86) u106 106),(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨Z2223,Z5842,Z2223,Z2223⟩,⟨(R u57 Z2922 57),Z6673,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4324,(R (R Z7511 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R Z5381 u90 90) u106 106),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2353,Z6074,Z2353,Z2353⟩,⟨Z3088,(R (R Z6862 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u78 Z685 78),(R Z4541 u103 103),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u78 Z685 78)⟩,⟨(R u4 Z1833 4),Z5490,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2600,Z6274,Z2600,Z2600⟩,⟨Z3488,(R Z7031 u47 47),Z3488,Z3488⟩⟩,⟨⟨(R Z942 u23 23),Z4672,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2032,(R Z5727 u103 103),Z2032,Z2032⟩,⟨(R u117 Z2739 117),Z6441,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3729,Z7210,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3780,Z7263,(R u65 Z22 65)⟩,⟨(R u4 Z987 4),Z4720,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2078 u103 103),(R Z5763 u106 106),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2760 53),Z6502,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4162 u86 86),Z7421,(R u65 Z206 65)⟩,⟨(R Z1313 u30 30),(R Z5175 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2246,Z5961,Z2246,Z2246⟩,⟨(R u121 Z2945 121),Z6714,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u15 Z500 15),Z4354,(R (R Z7587 u64 64) u128 128),(R u15 Z500 15)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5411 u90 90),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6165 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6909,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4570 u106 106),Z7808,(R u15 Z719 15)⟩,⟨(R u117 Z1907 117),(R Z5664 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2662,Z6322,Z2662,Z2662⟩,⟨Z3574,Z7090,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3808,(R (R Z7286 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 (R u29 Z1041 29) 53),(R Z5090 u86 86),(R u53 (R u29 Z1041 29) 53),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z2138,(R Z5783 u106 106),Z2138,Z2138⟩,⟨(R u117 Z2834 117),Z6594,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4266 u90 90),Z7457,(R Z277 u86 86)⟩,⟨Z1378,(R Z5320 u90 90),Z1378,Z1378⟩,⟨Z2287,Z5997,Z2287,Z2287⟩,⟨(R u57 Z3001 57),(R Z6761 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4479,Z7660,(R u4 Z557 4)⟩,⟨Z1741,(R Z5458 u103 103),Z1741,Z1741⟩,⟨Z2487,Z6205,Z2487,Z2487⟩,⟨Z3341,Z6937,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),Z4599,(R Z7837 u47 47),(R u1 Z814 1)⟩,⟨Z1948,Z5683,Z1948,Z1948⟩,⟨Z2700,Z6358,Z2700,Z2700⟩,⟨Z3635,(R Z7164 u47 47),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3859,(R (R Z7319 u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u87 Z1172 87),(R Z5132 u86 86),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2191,Z5819,Z2191,Z2191⟩,⟨(R Z2906 u128 128),Z6645,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4297 u90 90),(R Z7480 u47 47),(R u68 Z361 68)⟩,⟨(R Z1415 u32 32),(R (R Z5365 u90 90) u103 103),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2330,Z6034,Z2330,Z2330⟩,⟨(R u121 Z3039 121),(R Z6790 u47 47),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z595,Z4512,(R Z7702 u47 47),Z595⟩,⟨Z1805,Z5476,Z1805,Z1805⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6237,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3418,Z7004,Z3418,Z3418⟩⟩,⟨⟨Z890,Z4637,Z890,Z890⟩,⟨Z1972,(R (R Z5708 u103 103) u106 106),Z1972,Z1972⟩,⟨(R u53 Z2722 53),Z6401,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3707,Z7188,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3884,(R (R Z7387 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u96 (R u87 Z1217 87) 96),(R (R Z5154 u86 86) u106 106),(R u96 (R u87 Z1217 87) 96),(R u96 (R u87 Z1217 87) 96)⟩,⟨Z2228,Z5851,Z2228,Z2228⟩,⟨(R (R u57 Z2929 57) u61 61),Z6682,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4330 u106 106),(R Z7536 u47 47),(R u65 Z418 65)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5387 u90 90),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u62 Z2360 62),Z6085,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3098,Z6874,Z3098,Z3098⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z4550 u103 103),(R (R Z7781 u64 64) u128 128),(R u94 (R u78 Z690 78) 94)⟩,⟨(R u4 Z1838 4),Z5495,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2607,Z6285,Z2607,Z2607⟩,⟨Z3495,(R (R Z7036 u64 64) u128 128),Z3495,Z3495⟩⟩,⟨⟨(R u87 Z948 87),Z4680,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z2038,(R Z5732 u103 103),Z2038,Z2038⟩,⟨(R u117 Z2743 117),Z6449,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3735,Z7220,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32831 ok32831)
