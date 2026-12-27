import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s20079 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1135002772535476270) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 9371900854828492554298) (lf 7046766631) (lf 7046766631)) (node (lf 6107619411) (lf 1022439173015715888) (lf 6107619411) (lf 6107619411)) (lf 2007251)) (node (node (lf 13758734477) (lf 1035945570965700694) (lf 13758734477) (lf 13758734477)) (node (lf 1466531) (lf 1144027563506401358) (lf 1466531) (lf 1466531)) (node (lf 14564376788) (lf 7674692289463813898254) (lf 14564376788) (lf 14564376788)) (lf 3326211)) (node (node (lf 1677910037) (lf 963857189729648670) (lf 1677910037) (lf 1677910037)) (node (lf 17114325179) (lf 1144040757646000230) (lf 17114325179) (lf 17114325179)) (node (lf 140202699612375) (lf 936852083566051388) (lf 140202699612375) (lf 140202699612375)) (lf 3309873)) (node (node (lf 34636696838159) (lf 8486430111093989425198) (lf 34636696838159) (lf 34636696838159)) (node (lf 14698520779) (lf 1022424877619511318) (lf 14698520779) (lf 14698520779)) (lf 893003) (lf 3342697))) (node (node (node (lf 1089541) (lf 102263641997370) (lf 1089541) (lf 1089541)) (node (lf 12550758563) (lf 927853680941187148) (lf 12550758563) (lf 12550758563)) (node (lf 102762974726248130400632900) (lf 124807187071036) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7852564533)) (node (node (lf 7600842271574581174406) (lf 1144034161180262490) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 104465551376534) (lf 116555749556308) (lf 104465551376534) (lf 104465551376534)) (node (lf 9224371956933029675162) (lf 8117414150532183326740) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162383)) (node (node (lf 14698111123) (lf 783720900679024684) (lf 14698111123) (lf 14698111123)) (node (lf 97322144410151951708749891) (lf 1022420478901846028) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 6376071249) (lf 3195205)) (node (node (lf 122606218076311) (lf 95665565597742) (lf 122606218076311) (lf 122606218076311)) (node (lf 114912724033677) (lf 1022438072027676698) (lf 114912724033677) (lf 114912724033677)) (lf 1859787) (lf 3187075))) (node (node (node (lf 1368199) (lf 112159246712908) (lf 1368199) (lf 1368199)) (node (lf 8707655931444491223180) (lf 981896876469731404) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9002984002601856041108) (lf 1022439174492110918) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2089211)) (node (node (lf 14026940559) (lf 8053981191) (lf 14026940559) (lf 14026940559)) (node (lf 68723570860085) (lf 117655261184086) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103053766869) (lf 7969840204539308245024) (lf 139103053766869) (lf 139103053766869)) (lf 3326231)) (node (node (lf 14832607387) (lf 927836089292013612) (lf 14832607387) (lf 14832607387)) (node (lf 1630279) (lf 846754801915494414) (lf 1630279) (lf 1630279)) (lf 843875) (lf 3440975)) (node (node (lf 1319071) (lf 1135020364117164084) (lf 1319071) (lf 1319071)) (node (lf 100949364644900102929432590) (lf 1022408385884373028) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 15906480301) (lf 927828393717252126))) (node (node (node (lf 1812045835) (lf 113258758340686) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 1144026463994839116) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610110881943) (lf 7969633027961332547596) (lf 122610110881943) (lf 122610110881943)) (lf 140204511707326)) (node (node (lf 46732801155093) (lf 774706005379743774) (lf 46732801155093) (lf 46732801155093)) (node (lf 69823216705567) (lf 1144034160576168026) (lf 69823216705567) (lf 69823216705567)) (node (lf 8523604055) (lf 7674701308757696561188) (lf 8523604055) (lf 8523604055)) (lf 3260709)) (node (node (lf 990895282853150860) (lf 1135001672419672108) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 5973286983) (lf 846758100450377748) (lf 5973286983) (lf 5973286983)) (lf 108203214782563297027211302) (lf 3440987)) (node (node (lf 11074289796) (lf 126451891093556) (lf 11074289796) (lf 11074289796)) (node (lf 1712209) (lf 1022425978204897318) (lf 1712209) (lf 1712209)) (lf 16040714415) (lf 981879285692973100)))) (node (node (node (node (lf 1138821) (lf 116557292929076) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1035930175722520634) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 1022424880169648188) (lf 14430150867) (lf 14430150867)) (lf 1859763)) (node (node (lf 81604190059559036492267526) (lf 1135024762768031830) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538661834789) (lf 8043744303011894837332) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794139) (lf 855762001505796110) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 5972893717) (lf 1035914782559731742) (lf 5972893717) (lf 5972893717)) (node (lf 17114325151) (lf 1144052852273938544) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612319) (lf 7969930293024530235454) (lf 140202699612319) (lf 140202699612319)) (lf 3522869)) (node (node (lf 86441664369572614550765582) (lf 954858786031042606) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14698504387) (lf 1022438071759241238) (lf 14698504387) (lf 14698504387)) (lf 811051) (lf 3506539))) (node (node (node (lf 565253) (lf 1144016568860000314) (lf 565253) (lf 565253)) (node (lf 26941055082509) (lf 8043735291414593568844) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 1022435875420307518) (lf 119311307530389) (lf 119311307530389)) (lf 8121147495)) (node (node (lf 2214731791) (lf 9060614244) (lf 2214731791) (lf 2214731791)) (node (lf 94905178124558541550665754) (lf 1035944470044786772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 7674566193072293806102) (lf 1810525) (lf 1810525)) (lf 3293455)) (node (node (lf 102815008776331) (lf 1135001672419278892) (lf 102815008776331) (lf 102815008776331)) (node (lf 1613893) (lf 1022431474018287628) (lf 1613893) (lf 1613893)) (lf 778273) (lf 3342661)) (node (node (lf 105014031999119) (lf 9372080992216517935150) (lf 105014031999119) (lf 105014031999119)) (node (lf 8117504253868195217548) (lf 1022408385615937568) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1941613) (lf 3416479))) (node (node (node (lf 204805) (lf 1144026464464650316) (lf 204805) (lf 204805)) (node (lf 1433647) (lf 1035940071327170636) (lf 1433647) (lf 1433647)) (node (lf 52232775721043) (lf 1022438075651555408) (lf 52232775721043) (lf 52232775721043)) (lf 8389369917)) (node (node (lf 11879587985) (lf 138546787516423) (lf 11879587985) (lf 11879587985)) (node (lf 1548475) (lf 117655798153302) (lf 1548475) (lf 1548475)) (node (lf 16980353243) (lf 7969849211738563002400) (lf 16980353243) (lf 16980353243)) (lf 3408159)) (node (node (lf 12684894349) (lf 954857687056285740) (lf 12684894349) (lf 12684894349)) (node (lf 98531217785703672605851654) (lf 936826794463068174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1859779) (lf 3244369)) (node (node (lf 87650737709102135901454371) (lf 116555749425204) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 122609573945487) (lf 1022421580024102948) (lf 122609573945487) (lf 122609573945487)) (lf 7584210991) (lf 981871589111578654))) (node (node (node (lf 10403029131) (lf 1144027564110495822) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 9371900865823608832078) (lf 1450033) (lf 1450033)) (node (lf 999917878962176150) (lf 7674701295563557027852) (lf 999917878962176150) (lf 999917878962176150)) (lf 1040509)) (node (node (lf 116558232961156) (lf 837756400163045406) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564859) (lf 1135033558256894052) (lf 1564859) (lf 1564859)) (node (lf 8523603999) (lf 7674692308155511570480) (lf 8523603999) (lf 8523603999)) (lf 3227943)) (node (node (lf 34636831121435) (lf 1135001672419770412) (lf 34636831121435) (lf 34636831121435)) (node (lf 7047028805) (lf 1022431474555158548) (lf 7047028805) (lf 7047028805)) (lf 62129454243941) (lf 3318163)) (node (node (lf 56628003282983) (lf 138546787582004) (lf 56628003282983) (lf 56628003282983)) (node (lf 7583965263) (lf 1022439172344627238) (lf 7583965263) (lf 7583965263)) (lf 7584161841) (lf 1144008872278605868)))) (node (node (node (node (lf 1138823) (lf 8926396468) (lf 1138823) (lf 1138823)) (node (lf 3959775243) (lf 1035930176393625658) (lf 3959775243) (lf 3959775243)) (node (lf 14430134419) (lf 1022431477239513148) (lf 14430134419) (lf 14430134419)) (lf 8389599349)) (node (node (lf 96216999387275) (lf 119855693725786) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987297813) (lf 9298122900026426048596) (lf 64324987297813) (lf 64324987297813)) (node (lf 52232909840411) (lf 891790798524825614) (lf 52232909840411) (lf 52232909840411)) (lf 3293449)) (node (node (lf 50031738707987) (lf 1144001175227236382) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564849) (lf 1022398488668962828) (lf 1564849) (lf 1564849)) (node (lf 140202699514015) (lf 8191327250706466537534) (lf 140202699514015) (lf 140202699514015)) (lf 3473723)) (node (node (lf 122606352326811) (lf 981880383795314734) (lf 122606352326811) (lf 122606352326811)) (node (lf 51132727140421) (lf 1022407285701640218) (lf 51132727140421) (lf 51132727140421)) (lf 1941731) (lf 3359091))) (node (node (node (lf 1613957) (lf 981896877879017548) (lf 1613957) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 954875279242330188) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 134704738771141) (lf 1022431477776384068) (lf 134704738771141) (lf 134704738771141)) (lf 7986798679)) (node (node (lf 3288473613) (lf 139646903238756) (lf 3288473613) (lf 3288473613)) (node (lf 103916399648923) (lf 116556286525524) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294605) (lf 7969849206241004863510) (lf 51133398294605) (lf 51133398294605)) (lf 3277077)) (node (node (lf 10805797005) (lf 7822338316140471222316) (lf 10805797005) (lf 10805797005)) (node (lf 97926681079912863791333380) (lf 124803965845516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 761937) (lf 3260743)) (node (node (lf 8191075032088930599054) (lf 1144016568389681204) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8707854109071898083468) (lf 1022421579755667488) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389501029) (lf 3383707))) (node (node (node (lf 335897) (lf 963883579015348302) (lf 335897) (lf 335897)) (node (lf 34637770711055) (lf 1144026463994675276) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106488855) (lf 999917871176597592) (lf 48934106488855) (lf 48934106488855)) (lf 1139548161054703804)) (node (node (lf 1543675923) (lf 138547391594616) (lf 1543675923) (lf 1543675923)) (node (lf 16980091067) (lf 9372081014206750490710) (lf 16980091067) (lf 16980091067)) (node (lf 16980353229) (lf 6936768495413189017636) (lf 16980353229) (lf 16980353229)) (lf 3522847)) (node (node (lf 14832279693) (lf 9371909854331165917228) (lf 14832279693) (lf 14832279693)) (node (lf 118211393151171) (lf 1022438071222370318) (lf 118211393151171) (lf 118211393151171)) (lf 107598678076773038304280644) (lf 3490133)) (node (node (lf 8338730055520019054755) (lf 117655261069364) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 122609439662223) (lf 1022435873675477028) (lf 122609439662223) (lf 122609439662223)) (lf 8523735119) (lf 86870345056286))) (node (node (node (lf 7453250302387237781643) (lf 116557293158484) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914795094032) (lf 981897976518230094) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777753) (lf 7674512145478718750734) (lf 1777753) (lf 1777753)) (lf 8389599345)) (node (node (lf 10256524826167014998022) (lf 9298077834343338311710) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1564847) (lf 139646433362020) (lf 1564847) (lf 1564847)) (node (lf 69825364451407) (lf 7674728336952530599984) (lf 69825364451407) (lf 69825364451407)) (lf 3375405)) (node (node (lf 52229017165847) (lf 9372080991117006307372) (lf 52229017165847) (lf 52229017165847)) (node (lf 5302231115) (lf 124804502716436) (lf 5302231115) (lf 5302231115)) (lf 66528037642341) (lf 3424613)) (node (node (lf 10847144904496058220550) (lf 918836586618650682) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912858316945) (lf 1022421580829409328) (lf 114912858316945) (lf 114912858316945)) (lf 974947) (lf 954858787574546478)))) (node (node (node (node (lf 1204363) (lf 139646903238708) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 1144016568390123578) (lf 11611234443) (lf 11611234443)) (node (lf 51133264076869) (lf 1022438074309378108) (lf 51133264076869) (lf 51133264076869)) (lf 8389566565)) (node (node (lf 113811198828687) (lf 119855828107354) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564839) (lf 981901274516242516) (lf 1564839) (lf 1564839)) (node (lf 104576584816600607743361050) (lf 8191093040436098662420) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244301)) (node (node (lf 10671579275) (lf 1134993975838441502) (lf 10671579275) (lf 10671579275)) (node (lf 1548449) (lf 1022407284762116108) (lf 1548449) (lf 1548449)) (node (lf 1144036915530023070) (lf 8191291225207982391364) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3350935)) (node (node (lf 105014166282383) (lf 95665565499438) (lf 105014166282383) (lf 105014166282383)) (node (lf 59928551661581) (lf 1022421579353014298) (lf 59928551661581) (lf 59928551661581)) (lf 1958115) (lf 3506547))) (node (node (node (lf 319495) (lf 112159246647372) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 963882478497087564) (lf 97318390243469) (lf 97318390243469)) (node (lf 134704470204565) (lf 124807723941956) (lf 134704470204565) (lf 134704470204565)) (lf 1040507)) (node (node (lf 5436219409) (lf 1135033558861054054) (lf 5436219409) (lf 5436219409)) (node (lf 9224218816401005428890) (lf 9372081013107238862932) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8389369941) (lf 7969849208440028119066) (lf 8389369941) (lf 8389369941)) (lf 3211543)) (node (node (lf 12684845205) (lf 9298077842039919706156) (lf 12684845205) (lf 12684845205)) (node (lf 954875284410613892) (lf 1022405085873045518) (lf 954875284410613892) (lf 954875284410613892)) (lf 5973352481) (lf 3440973)) (node (node (lf 1318945) (lf 1135019264605519924) (lf 1318945) (lf 1318945)) (node (lf 52232238784527) (lf 1022435873407041568) (lf 52232238784527) (lf 52232238784527)) (lf 8389500973) (lf 3539327))) (node (node (node (lf 1187973) (lf 1035941172919189582) (lf 1187973) (lf 1187973)) (node (lf 105015240155303) (lf 112158240014412) (lf 105015240155303) (lf 105015240155303)) (node (lf 103367511432038939215151126) (lf 124809334554716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2089087)) (node (node (lf 10403094675) (lf 1144052852743716988) (lf 10403094675) (lf 10403094675)) (node (lf 16980091053) (lf 1135026961187111002) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 7231970443788607258660) (lf 6376087631) (lf 6376087631)) (lf 3277089)) (node (node (lf 990879889287708812) (lf 9371927868729675431980) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1035941177349128326) (lf 1022405086275698708) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 65427989127239) (lf 3490135)) (node (node (lf 55528894341157) (lf 126450683117620) (lf 55528894341157) (lf 55528894341157)) (node (lf 8781587041621250719886) (lf 846767996055027750) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16040911055) (lf 1144001175697211422))) (node (node (node (lf 9887797105876965343236) (lf 1144030862041055239) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318457409680) (lf 1144027563506303054) (lf 97318457409680) (lf 97318457409680)) (node (lf 5973401625) (lf 7674566188674247294990) (lf 5973401625) (lf 5973401625)) (lf 3162371)) (node (node (lf 118208171532435) (lf 954849989938020382) (lf 118208171532435) (lf 118208171532435)) (node (lf 17114325167) (lf 126451891175526) (lf 17114325167) (lf 17114325167)) (node (lf 52232641437727) (lf 7969876248729490063420) (lf 52232641437727) (lf 52232641437727)) (lf 3440943)) (node (node (lf 34636696870935) (lf 918829989012013102) (lf 34636696870935) (lf 34636696870935)) (node (lf 5302214667) (lf 1022408384944848918) (lf 5302214667) (lf 5302214667)) (lf 108807751456828358694338600) (lf 3408231)) (node (node (lf 15503581351) (lf 927843785336537146) (lf 15503581351) (lf 15503581351)) (node (lf 14027440272) (lf 1022431476434206768) (lf 14027440272) (lf 14027440272)) (lf 811059) (lf 95666438012974))))) (node (node (node (node (node (lf 286731) (lf 1135002772669693998) (lf 286731) (lf 286731)) (node (lf 3288670245) (lf 963872582355566650) (lf 3288670245) (lf 3288670245)) (node (lf 5839151123) (lf 124806381764656) (lf 5839151123) (lf 5839151123)) (lf 2007219)) (node (node (lf 7527046280383705464964) (lf 1035945571099918422) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466515) (lf 1135020364117508174) (lf 1466515) (lf 1466515)) (node (lf 14564376788) (lf 7674701296663068655630) (lf 14564376788) (lf 14564376788)) (lf 3416479)) (node (node (lf 2214797335) (lf 981871586896986142) (lf 2214797335) (lf 2214797335)) (node (lf 140200551866527) (lf 9372081023002843512934) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245099679) (lf 8117540273311982485564) (lf 122610245099679) (lf 122610245099679)) (lf 3375413)) (node (node (lf 52228882882575) (lf 927837188266770478) (lf 52228882882575) (lf 52228882882575)) (node (lf 13758980235) (lf 1022425977131155478) (lf 13758980235) (lf 13758980235)) (lf 892971) (lf 3359083))) (node (node (node (lf 106501) (lf 102263507845178) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 927853681478058060) (lf 12550758539) (lf 12550758539)) (node (lf 102762974726248130400632852) (lf 1022424880303865918) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7852433461)) (node (node (lf 7600842271574514024582) (lf 126452763508836) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1531963) (lf 116556286427220) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 8191201126827155750932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211535)) (node (node (lf 12550627467) (lf 9371729710346070769708) (lf 12550627467) (lf 12550627467)) (node (lf 13356277955) (lf 1022421578413490188) (lf 13356277955) (lf 13356277955)) (lf 778329) (lf 3227973)) (node (node (lf 105014032031887) (lf 1135002771931398190) (lf 105014032031887) (lf 105014032031887)) (node (lf 121510062301325) (lf 1022439171539320858) (lf 121510062301325) (lf 121510062301325)) (lf 1859755) (lf 3219847))) (node (node (node (lf 1630343) (lf 1135019265209892940) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486540) (lf 981896877006602316) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002017000365523092) (lf 124807858159686) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056411)) (node (node (lf 10805715085) (lf 9060679792) (lf 10805715085) (lf 10805715085)) (node (lf 68723570860077) (lf 117655798054998) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853205) (lf 8117414157129253093408) (lf 14832853205) (lf 14832853205)) (lf 3162395)) (node (node (lf 10805747853) (lf 7896161321232462676012) (lf 10805747853) (lf 10805747853)) (node (lf 56630687899719) (lf 1022420479036063758) (lf 56630687899719) (lf 56630687899719)) (lf 811075) (lf 3457359)) (node (node (lf 10805829777) (lf 963886874261880884) (lf 10805829777) (lf 10805829777)) (node (lf 100949364644899552838074382) (lf 1022413883442593828) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1957999) (lf 954849991347306526))) (node (node (node (lf 2885787659) (lf 1135020364721520718) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959783715651726) (lf 9372081008709192351820) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 119311441649815) (lf 7969714092754625363980) (lf 119311441649815) (lf 119311441649815)) (lf 140204511576254)) (node (node (lf 10182836929063844724740) (lf 86868935213086) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823216607263) (lf 1135026961187274842) (lf 69823216607263) (lf 69823216607263)) (node (lf 6376054815) (lf 8117423166527531106340) (lf 6376054815) (lf 6376054815)) (lf 3309861)) (node (node (lf 1302559) (lf 1144008871808630828) (lf 1302559) (lf 1302559)) (node (lf 7047028807) (lf 1022421578950361108) (lf 7047028807) (lf 7047028807)) (lf 130857387704518) (lf 3473755)) (node (node (lf 94569074278532) (lf 8053981236) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465229) (lf 1022431475763118118) (lf 5436465229) (lf 5436465229)) (lf 7584211049) (lf 94566926385196)))) (node (node (node (node (lf 1204357) (lf 119855693643828) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 102262098395194) (lf 3154485291) (lf 3154485291)) (node (lf 14698586323) (lf 891816086956720188) (lf 14698586323) (lf 14698586323)) (lf 1728691)) (node (node (lf 81605370651179753903570950) (lf 1135024762902249558) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538661834773) (lf 963886875201421396) (lf 33538661834773) (lf 33538661834773)) (node (lf 52233044189267) (lf 7305793436785970806798) (lf 52233044189267) (lf 52233044189267)) (lf 3211529)) (node (node (lf 5972959257) (lf 86868935606302) (lf 5972959257) (lf 5972959257)) (node (lf 140200551768223) (lf 1144052852273938552) (lf 140200551768223) (lf 140200551768223)) (node (lf 140202699579599) (lf 8117504245614475083838) (lf 140202699579599) (lf 140202699579599)) (lf 3359035)) (node (node (lf 86441664369572064459407374) (lf 954858786567913518) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14698504331) (lf 1022439171270885398) (lf 14698504331) (lf 14698504331)) (lf 614443) (lf 3539307))) (node (node (node (lf 1155205) (lf 927853682350473292) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 954875277900152908) (lf 33538393350157) (lf 33538393350157)) (node (lf 117112149942421) (lf 1022439173955239998) (lf 117112149942421) (lf 117112149942421)) (lf 8121147479)) (node (node (lf 3288473615) (lf 8926462052) (lf 3288473615) (lf 3288473615)) (node (lf 94905178124558541550600218) (lf 1035944470581657684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869909) (lf 7969714098252183502870) (lf 6241869909) (lf 6241869909)) (lf 3178773)) (node (node (lf 120409073901723) (lf 1144008871808237612) (lf 120409073901723) (lf 120409073901723)) (node (lf 55531042021443) (lf 1022435872064864268) (lf 55531042021443) (lf 55531042021443)) (lf 6241853521) (lf 3162439)) (node (node (lf 122606218043535) (lf 927843783054671924) (lf 122606218043535) (lf 122606218043535)) (node (lf 8707800064226900869260) (lf 1022413883174158368) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584194661) (lf 3441021))) (node (node (node (lf 204817) (lf 1144026463994478599) (lf 204817) (lf 204817)) (node (lf 34637904994343) (lf 112157703045196) (lf 34637904994343) (lf 34637904994343)) (node (lf 52232775721031) (lf 1022439175163199568) (lf 52232775721031) (lf 52232775721031)) (lf 114852565098911132447113276)) (node (node (lf 14027071633) (lf 138547525812336) (lf 14027071633) (lf 14027071633)) (node (lf 16980091067) (lf 1135024762163953750) (lf 16980091067) (lf 16980091067)) (node (lf 139103053717709) (lf 7969930276531855818784) (lf 139103053717709) (lf 139103053717709)) (lf 3440927)) (node (node (lf 14832377997) (lf 9298113870836938735660) (lf 14832377997) (lf 14832377997)) (node (lf 98531217821732469624815622) (lf 1022431474152505358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1859747) (lf 3375445)) (node (node (lf 11208532131) (lf 116556286296116) (lf 11208532131) (lf 11208532131)) (node (lf 122609439695047) (lf 1022424878559035428) (lf 122609439695047) (lf 122609439695047)) (lf 8523735143) (lf 981871589245796382))) (node (node (node (lf 10403045515) (lf 963886877550231636) (lf 10403045515) (lf 10403045515)) (node (lf 26941189365801) (lf 963883576666538062) (lf 26941189365801) (lf 26941189365801)) (node (lf 972895731106496662) (lf 882782499758440460) (lf 972895731106496662) (lf 972895731106496662)) (lf 8523817073)) (node (node (lf 1237015) (lf 8043699237328807100446) (lf 1237015) (lf 1237015)) (node (lf 12819325103) (lf 1144040757645852772) (lf 12819325103) (lf 12819325103)) (node (lf 52232909938767) (lf 8117414165925346115632) (lf 52232909938767) (lf 52232909938767)) (lf 3260711)) (node (node (lf 52229017165851) (lf 1144008871808729132) (lf 52229017165851) (lf 52229017165851)) (node (lf 5973352521) (lf 1022435872601735188) (lf 5973352521) (lf 5973352521)) (lf 66527500755045) (lf 3514795)) (node (node (lf 56628003266595) (lf 139646433427508) (lf 56628003266595) (lf 56628003266595)) (node (lf 5436465169) (lf 124805710676006) (lf 5436465169) (lf 5436465169)) (lf 7583965233) (lf 918829990421299246)))) (node (node (node (node (lf 1204359) (lf 9060614196) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 1035930176930496570) (lf 11745468587) (lf 11745468587)) (node (lf 14698569923) (lf 972880880249536572) (lf 14698569923) (lf 14698569923)) (lf 8121131109)) (node (node (lf 113810124972175) (lf 119855693824090) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716799950764785700) (lf 9371909876321398472788) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 104576584825608357357961290) (lf 8191291195521168441358) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326217)) (node (node (lf 50031738707979) (lf 86869472575518) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564833) (lf 1022399588180606988) (lf 1564833) (lf 1564833)) (node (lf 1144036915530088654) (lf 7674737355146901635140) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3506491)) (node (node (lf 88521357582479) (lf 981880384332185646) (lf 88521357582479) (lf 88521357582479)) (node (lf 44535388872717) (lf 1022408385213284378) (lf 44535388872717) (lf 44535388872717)) (lf 2056429) (lf 3391859))) (node (node (node (lf 1105927) (lf 981896878013235276) (lf 1105927) (lf 1105927)) (node (lf 90673421238057828838834188) (lf 9298113888429124780108) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311307415701) (lf 1022435875822960708) (lf 119311307415701) (lf 119311307415701)) (lf 8121032793)) (node (node (lf 5435957261) (lf 139647037456484) (lf 5435957261) (lf 5435957261)) (node (lf 9224227824150620029098) (lf 1135023662652325972) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605909) (lf 8191327228716233981974) (lf 68725718605909) (lf 68725718605909)) (lf 3293461)) (node (node (lf 12684894363) (lf 8043699245025388494892) (lf 12684894363) (lf 12684894363)) (node (lf 97926681115941660810297348) (lf 1022398488803180558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 6241787937) (lf 3293511)) (node (node (lf 8191210140627843104918) (lf 981896874993221684) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1695823) (lf 1022424878290599968) (lf 1695823) (lf 1695823)) (lf 7315693645) (lf 3408255))) (node (node (node (lf 598041) (lf 981897977390645326) (lf 598041) (lf 598041)) (node (lf 91277957943850287122169870) (lf 1035940071998275660) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65427317907527) (lf 1022439175700070488) (lf 65427317907527) (lf 65427317907527)) (lf 1139548161054572732)) (node (node (lf 1812111379) (lf 138547525812344) (lf 1812111379) (lf 1812111379)) (node (lf 1548461) (lf 1035947767908565082) (lf 1548461) (lf 1548461)) (node (lf 1135028616763703500) (lf 7674638258362913259556) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3178785)) (node (node (lf 14832607381) (lf 981879283478380588) (lf 14832607381) (lf 14832607381)) (node (lf 127007486173379) (lf 1022439170734014478) (lf 127007486173379) (lf 127007486173379)) (lf 107598678076773038304280612) (lf 3408215)) (node (node (lf 1351717) (lf 117655797940276) (lf 1351717) (lf 1351717)) (node (lf 131406606491791) (lf 1022438072698765348) (lf 131406606491791) (lf 131406606491791)) (lf 8523735087) (lf 86870479274014))) (node (node (node (lf 1155085) (lf 116557159006292) (lf 1155085) (lf 1155085)) (node (lf 11216124826914660876304) (lf 113257214672974) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5973401685) (lf 7969660050658608447502) (lf 5973401685) (lf 5973401685)) (lf 1024121)) (node (node (lf 84023517438318590189256710) (lf 9371864810638310735902) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564831) (lf 138546787582052) (lf 1564831) (lf 1564831)) (node (lf 52232909873183) (lf 7674737344151785357360) (lf 52232909873183) (lf 52232909873183)) (lf 3440941)) (node (node (lf 34636831121423) (lf 95665028235310) (lf 34636831121423) (lf 34636831121423)) (node (lf 6107537483) (lf 1022401787874983958) (lf 6107537483) (lf 6107537483)) (lf 62129454227529) (lf 3457381)) (node (node (lf 10847144907794660253702) (lf 9298077849736501100602) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14027440332) (lf 1022424879364341808) (lf 14027440332) (lf 14027440332)) (lf 974931) (lf 963865986829303854)))) (node (node (node (node (lf 1597587) (lf 954865384510095418) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 1135009369001230394) (lf 11745452195) (lf 11745452195)) (node (lf 51133264076821) (lf 999902478013808700) (lf 51133264076821) (lf 51133264076821)) (lf 8389566549)) (node (node (lf 6420178585566483398790) (lf 1135026961791287386) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1564823) (lf 981901275053113428) (lf 1564823) (lf 1564823)) (node (lf 104576584825607806998102042) (lf 7674638249566820237332) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260685)) (node (node (lf 12550660251) (lf 1144001175227400222) (lf 12550660251) (lf 12550660251)) (node (lf 1450145) (lf 1022408384273760268) (lf 1450145) (lf 1450145)) (node (lf 1144036915261587614) (lf 936856481612562500) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3547567)) (node (node (lf 122606352326799) (lf 1144009971320258606) (lf 122606352326799) (lf 122606352326799)) (node (lf 100344827939109294114947140) (lf 1022424877887946778) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2056431) (lf 3252619))) (node (node (node (lf 581639) (lf 112158239719429) (lf 581639) (lf 581639)) (node (lf 103915728511117) (lf 9371909871923351961676) (lf 103915728511117) (lf 103915728511117)) (node (lf 9003002018649834406084) (lf 1022431477910601798) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1007707)) (node (node (lf 9731956877) (lf 1135033558995271782) (lf 9731956877) (lf 9731956877)) (node (lf 9224227823600260169882) (lf 981902374027870294) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369933) (lf 7969930273233320935450) (lf 8389369933) (lf 8389369933)) (lf 3227927)) (node (node (lf 14832328853) (lf 9371864818334892130348) (lf 14832328853) (lf 14832328853)) (node (lf 112163408068740) (lf 1022407284896333838) (lf 112163408068740) (lf 112163408068740)) (lf 729121) (lf 3457357)) (node (node (lf 2214846489) (lf 1144026463994478644) (lf 2214846489) (lf 2214846489)) (node (lf 52232104501263) (lf 1022438072430329888) (lf 52232104501263) (lf 52232104501263)) (lf 7315497005) (lf 8926396423))) (node (node (node (lf 9664774276) (lf 113258624057422) (lf 9664774276) (lf 9664774276)) (node (lf 97318524477583) (lf 1135019264605814860) (lf 97318524477583) (lf 97318524477583)) (node (lf 103367511432038939215052822) (lf 124809468772446) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8523604031)) (node (node (lf 10403111059) (lf 1144052852273938439) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 9298194960918998990938) (lf 1564735) (lf 1564735)) (node (lf 8523604059) (lf 7969840206738331500580) (lf 8523604059) (lf 8523604059)) (lf 3359011)) (node (node (lf 990895282853200020) (lf 1035922479141126188) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1035945575395639430) (lf 1022407285298987028) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 65427989127207) (lf 3211609)) (node (node (lf 88253503491431971867082756) (lf 7517012020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8781650092566125297806) (lf 1022420480646676518) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16040911023) (lf 1144001175831429150))) (node (node (node (lf 81000834017446539126980612) (lf 981902375437156438) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 9298194954321929224270) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 7969714093854136991758) (lf 8120901717) (lf 8120901717)) (lf 3195139)) (node (node (lf 14429642899) (lf 954849990474891294) (lf 14429642899) (lf 14429642899)) (node (lf 17114325151) (lf 1135033558256975974) (lf 17114325151) (lf 17114325151)) (node (lf 69825364418591) (lf 8117450201319434911804) (lf 69825364418591) (lf 69825364418591)) (lf 3457327)) (node (node (lf 52228882915351) (lf 918829989548884014) (lf 52228882915351) (lf 52228882915351)) (node (lf 6107521035) (lf 1022413882503069718) (lf 6107521035) (lf 6107521035)) (lf 108807751488355205487591464) (lf 3424615)) (node (node (lf 1035923583015338118) (lf 927843785873408058) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027423888) (lf 936845487771353136) (lf 14027423888) (lf 14027423888)) (lf 679987) (lf 95666572230702))))) (node (node (node (node (node (lf 286739) (lf 113258757996596) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 981886980865081402) (lf 7046766629) (lf 7046766629)) (node (lf 6107586627) (lf 855787289937690684) (lf 6107586627) (lf 6107586627)) (lf 2056419)) (node (node (lf 1171471) (lf 117656670568534) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 1144027563506466894) (lf 12550824099) (lf 12550824099)) (node (lf 1777878) (lf 7969849201842958352398) (lf 1777878) (lf 1777878)) (lf 3514795)) (node (node (lf 5972893719) (lf 981871588239163422) (lf 5972893719) (lf 5972893719)) (node (lf 12819226783) (lf 138546787582064) (lf 12819226783) (lf 12819226783)) (node (lf 140202699612367) (lf 8191327249606954909756) (lf 140202699612367) (lf 140202699612367)) (lf 3424565)) (node (node (lf 52231030431767) (lf 927837188803641390) (lf 52231030431767) (lf 52231030431767)) (node (lf 14698537163) (lf 1022431474689376278) (lf 14698537163) (lf 14698537163)) (lf 909387) (lf 3391851))) (node (node (node (lf 172037) (lf 102263642062906) (lf 172037) (lf 172037)) (node (lf 1417261) (lf 9371873843126332932172) (lf 1417261) (lf 1417261)) (node (lf 102762974726246480931749908) (lf 1022425979815510078) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16980549845)) (node (node (lf 1187857) (lf 126452897726564) (lf 1187857) (lf 1187857)) (node (lf 34638710399003) (lf 1135023662652227668) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224362949183415074970) (lf 8191327227616722354196) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244303)) (node (node (lf 14698111115) (lf 927836086473228332) (lf 14698111115) (lf 14698111115)) (node (lf 14161600707) (lf 1022424876948422668) (lf 14161600707) (lf 14161600707)) (lf 778321) (lf 3260741)) (node (node (lf 122606218076303) (lf 1144009971320356910) (lf 122606218076303) (lf 122606218076303)) (node (lf 121509793800333) (lf 124804905369626) (lf 121509793800333) (lf 121509793800333)) (lf 1663147) (lf 3375485))) (node (node (node (lf 139271) (lf 1135019265344110668) (lf 139271) (lf 139271)) (node (lf 8707709974640019669132) (lf 9298140910026889052236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834291348) (lf 972891875365814352) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2056379)) (node (node (lf 11879456909) (lf 138546787516421) (lf 11879456909) (lf 11879456909)) (node (lf 68723570810925) (lf 1144031961552814166) (lf 68723570810925) (lf 68723570810925)) (node (lf 139103053766861) (lf 7305766425083811184672) (lf 139103053766861) (lf 139103053766861)) (lf 3244315)) (node (node (lf 12684894357) (lf 8043735273822407524396) (lf 12684894357) (lf 12684894357)) (node (lf 56630687948871) (lf 1022424877082640398) (lf 56630687948871) (lf 56630687948871)) (lf 811043) (lf 3490127)) (node (node (lf 1319057) (lf 981901273039798324) (lf 1319057) (lf 1319057)) (node (lf 122609573945543) (lf 846766896543399972) (lf 122609573945543) (lf 122609573945543)) (lf 7584211047) (lf 963857190602063902))) (node (node (node (lf 1812062219) (lf 1135020364855738446) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715618958) (lf 954876378217087054) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122609976533143) (lf 7674593209172499939340) (lf 122609976533143) (lf 122609976533143)) (lf 1148555359906676926)) (node (node (lf 10182981044251920580612) (lf 86869472083998) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1432179320012783646) (lf 1144034160576233562) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 8523604047) (lf 8117450188125295378468) (lf 8523604047) (lf 8523604047)) (lf 3162407)) (node (node (lf 18144022454295) (lf 1035922479812231212) (lf 18144022454295) (lf 18144022454295)) (node (lf 5436416069) (lf 1022424877485293588) (lf 5436416069) (lf 5436416069)) (lf 130857387704486) (lf 3490139)) (node (node (lf 11544076420) (lf 138546787516468) (lf 11544076420) (lf 11544076420)) (node (lf 62127843434573) (lf 1022435873809694758) (lf 62127843434573) (lf 62127843434573)) (lf 7584210993) (lf 94566926450732)))) (node (node (node (node (lf 1335429) (lf 126452763508788) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 102262635266106) (lf 3959791659) (lf 3959791659)) (node (lf 14698602707) (lf 1022425979681292348) (lf 14698602707) (lf 14698602707)) (lf 1126034062429536434)) (node (node (lf 81605370723237347941498886) (lf 1144031962022789206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 29140480991253) (lf 963886876006727764) (lf 29140480991253) (lf 29140480991253)) (node (lf 52233044189211) (lf 7674728318260832927758) (lf 52233044189211) (lf 52233044189211)) (lf 3227913)) (node (node (lf 1269787) (lf 86869472477214) (lf 1269787) (lf 1269787)) (node (lf 1564861) (lf 138001326563388) (lf 1564861) (lf 1564861)) (node (lf 122609976598687) (lf 8191291221909447508030) (lf 122609976598687) (lf 122609976598687)) (lf 3391803)) (node (node (lf 88521357615255) (lf 9371900848231422787630) (lf 88521357615255) (lf 88521357615255)) (node (lf 1679437) (lf 124804636934166) (lf 1679437) (lf 1679437)) (lf 109412288176133264657432618) (lf 3285391))) (node (node (node (lf 1220741) (lf 963882479369502796) (lf 1220741) (lf 1220741)) (node (lf 59927477755949) (lf 8486457149184428113996) (lf 59927477755949) (lf 59927477755949)) (node (lf 121510599237829) (lf 124807321288766) (lf 121510599237829) (lf 121510599237829)) (lf 8523800679)) (node (node (lf 5435957263) (lf 9060679780) (lf 5435957263) (lf 5435957263)) (node (lf 94905178115550791936065562) (lf 9298194957620464107604) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241869901) (lf 6936714444521079078934) (lf 6241869901) (lf 6241869901)) (lf 3195157)) (node (node (lf 8043618172539877081226) (lf 837764095402262572) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 1022438071088152588) (lf 55531042086981) (lf 55531042086981)) (lf 761945) (lf 3211591)) (node (node (lf 122608365592727) (lf 954865381221548084) (lf 122608365592727) (lf 122608365592727)) (node (lf 8707854109071898132620) (lf 846764697520144416) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584194637) (lf 3473789))) (node (node (node (lf 335889) (lf 1144026464598868044) (lf 335889) (lf 335889)) (node (lf 26941189316623) (lf 112158239916108) (lf 26941189316623) (lf 26941189316623)) (node (lf 65427317923927) (lf 124808529248336) (lf 65427317923927) (lf 65427317923927)) (lf 139104664527069)) (node (node (lf 14027202705) (lf 139646903238768) (lf 14027202705) (lf 14027202705)) (node (lf 12685107373) (lf 1144031961552912470) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 8191291205416773091360) (lf 14832804045) (lf 14832804045)) (lf 3473695)) (node (node (lf 14832607393) (lf 9371900847131911159852) (lf 14832607393) (lf 14832607393)) (node (lf 98531217821735768226848774) (lf 936826796073680910) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 59930430971941) (lf 3424597)) (node (node (lf 11476967587) (lf 1135023662652096564) (lf 11476967587) (lf 11476967587)) (node (lf 113813078204559) (lf 1022425978070679588) (lf 113813078204559) (lf 113813078204559)) (lf 7449927759) (lf 86870344990750))) (node (node (node (lf 11476787339) (lf 981901276059746388) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 963883577471844430) (lf 62125695688749) (lf 62125695688749)) (node (lf 999917878962077846) (lf 7969930265536739541004) (lf 999917878962077846) (lf 999917878962077846)) (lf 1040505)) (node (node (lf 47830836387863) (lf 918821192918990878) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325087) (lf 8053981284) (lf 12819325087) (lf 12819325087)) (node (lf 69825364451415) (lf 846773493948710960) (lf 69825364451415) (lf 69825364451415)) (lf 3309863)) (node (node (lf 18144022421519) (lf 1135001672419835948) (lf 18144022421519) (lf 18144022421519)) (node (lf 7047094345) (lf 1022438071625023508) (lf 7047094345) (lf 7047094345)) (lf 57731273498665) (lf 3375461)) (node (node (lf 10846892702916925472774) (lf 1144052852273938484) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7583965261) (lf 846773493613166640) (lf 7583965261) (lf 7583965261)) (lf 958563) (lf 918829990555516974)))) (node (node (node (node (lf 1335431) (lf 8926462004) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 102262635364410) (lf 11611234467) (lf 11611234467)) (node (lf 14698569875) (lf 1022435875286089788) (lf 14698569875) (lf 14698569875)) (lf 8121131093)) (node (node (lf 96217938911371) (lf 119855828041818) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025196665124454420) (lf 981901273710936148) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 104576584825608357357961242) (lf 8191327224318187470862) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178765)) (node (node (lf 10404368998033136959498) (lf 1134993975838375966) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819243169) (lf 1022401787203895308) (lf 12819243169) (lf 12819243169)) (node (lf 1004422578034032798) (lf 8191246189211708604484) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3522875)) (node (node (lf 105014166282391) (lf 1035923578652753966) (lf 105014166282391) (lf 105014166282391)) (node (lf 51132727140365) (lf 1022413882771505178) (lf 51132727140365) (lf 51132727140365)) (lf 1941707) (lf 3424627))) (node (node (node (lf 122887) (lf 1035940073541779532) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 9371900864724097204300) (lf 97318390292621) (lf 97318390292621)) (node (lf 134704738771093) (lf 1022438074846249028) (lf 134704738771093) (lf 134704738771093)) (lf 13872496543863466164312)) (node (node (lf 3288604689) (lf 126452763590758) (lf 3288604689) (lf 3288604689)) (node (lf 9224227824150620029082) (lf 1144030862041284692) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605901) (lf 7674566195271317061658) (lf 68725718605901) (lf 68725718605901)) (lf 3326229)) (node (node (lf 14832378011) (lf 918828889500385324) (lf 14832378011) (lf 14832378011)) (node (lf 97926681115943859833552900) (lf 1022399588314824718) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 761889) (lf 3342663)) (node (node (lf 8191210140627843072142) (lf 112157702848564) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 52232238784583) (lf 1022425977802244128) (lf 52232238784583) (lf 52232238784583)) (lf 7315693613) (lf 3441023))) (node (node (node (lf 79791760605869320014184452) (lf 981897977524863054) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 91277957943849737030778894) (lf 1035940072535146572) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 52232641372183) (lf 124809066119256) (lf 52232641372183) (lf 52232641372183)) (lf 1139548160517701820)) (node (node (lf 1812127763) (lf 139646903238776) (lf 1812127763) (lf 1812127763)) (node (lf 16980091053) (lf 119854284439642) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 792723701350400036) (lf 1826911) (lf 1826911)) (lf 3211553)) (node (node (lf 14832607373) (lf 981879284820557868) (lf 14832607373) (lf 14832607373)) (node (lf 127008023109831) (lf 124804100063246) (lf 127008023109831) (lf 127008023109831)) (lf 107598678076771388835266596) (lf 3424599)) (node (node (lf 55528894275619) (lf 119854284357684) (lf 55528894275619) (lf 55528894275619)) (node (lf 8781650092566125297862) (lf 1022439172210409508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7449731119) (lf 1134993976442454046))) (node (node (node (lf 42334217707533) (lf 116557293224020) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702701) (lf 113257751543886) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 7674521152677973508110) (lf 66526426882133) (lf 66526426882133)) (lf 1024113)) (node (node (lf 10256777027746147745798) (lf 927828392710619166) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2089151) (lf 139646433427556) (lf 2089151) (lf 2089151)) (node (lf 69825364451359) (lf 7969930285327948841008) (lf 69825364451359) (lf 69825364451359)) (lf 3457325)) (node (node (lf 52231030448159) (lf 95665565106222) (lf 52231030448159) (lf 52231030448159)) (node (lf 5302214723) (lf 1022405086409916438) (lf 5302214723) (lf 5302214723)) (lf 62129454227497) (lf 3506533)) (node (node (lf 11745419427) (lf 9371864826031473524794) (lf 11745419427) (lf 11745419427)) (node (lf 114912791199888) (lf 1022425978875985968) (lf 114912791199888) (lf 114912791199888)) (lf 974899) (lf 981880385338818606)))) (node (node (node (node (lf 1597603) (lf 981886982274367546) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 1144016568390189114) (lf 12550791339) (lf 12550791339)) (node (lf 48933972254741) (lf 1022439173821022268) (lf 48933972254741) (lf 48933972254741)) (lf 8389566517)) (node (node (lf 7600770206283894702214) (lf 1135026961925505114) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1368215) (lf 9298140914424935563348) (lf 1368215) (lf 1368215)) (node (lf 122610379350171) (lf 7231970434992514236436) (lf 122610379350171) (lf 122610379350171)) (lf 3293453)) (node (node (lf 14698143899) (lf 9372080983420424912926) (lf 14698143899) (lf 14698143899)) (node (lf 104466222547104) (lf 1022413881831981068) (lf 104466222547104) (lf 104466222547104)) (node (lf 6376104025) (lf 8191345268403510935620) (lf 6376104025) (lf 6376104025)) (lf 3359043)) (node (node (lf 122608365609119) (lf 1035923579323858990) (lf 122608365609119) (lf 122608365609119)) (node (lf 100344827939107644646129676) (lf 1022425977399590938) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1958091) (lf 3408249))) (node (node (node (lf 1171591) (lf 112159112495180) (lf 1171591) (lf 1171591)) (node (lf 6936768500368374268044) (lf 981896875664425036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8117540287063797563540) (lf 1022435875957178438) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1007675)) (node (node (lf 10805715087) (lf 8053981189) (lf 10805715087) (lf 10805715087)) (node (lf 1548349) (lf 981902374564741206) (lf 1548349) (lf 1548349)) (node (lf 68725718556749) (lf 8191327230915257237530) (lf 68725718556749) (lf 68725718556749)) (lf 3277079)) (node (node (lf 12684845197) (lf 927836087949836332) (lf 12684845197) (lf 12684845197)) (node (lf 116561454579844) (lf 1022408384407977998) (lf 116561454579844) (lf 116561454579844)) (lf 663585) (lf 3490125)) (node (node (lf 1297054836638023696) (lf 113257214492724) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 100949364644900102929465414) (lf 1022439171941974048) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16980484301) (lf 8926461959))) (node (node (node (lf 1138699) (lf 113258758275150) (lf 1138699) (lf 1138699)) (node (lf 105015240155279) (lf 1144026463994773580) (lf 105015240155279) (lf 105015240155279)) (node (lf 103367511432038389123694614) (lf 6936615359831718608908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 115457101795695841518534718)) (node (node (lf 7748434236364146507923) (lf 1144052852877934716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576082975) (lf 119854821408858) (lf 34638576082975) (lf 34638576082975)) (node (lf 6376087583) (lf 8117414159328276348964) (lf 6376087583) (lf 6376087583)) (lf 3178789)) (node (node (lf 990895282853200012) (lf 94565517000748) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4899528773) (lf 1022408384810631188) (lf 4899528773) (lf 4899528773)) (lf 57731273252903) (lf 3359067)) (node (node (lf 88255274378863047984037892) (lf 8053882932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8781650092566125265038) (lf 1022421580158320678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114718415) (lf 918828890909671468))) (node (node (node (lf 11610988683) (lf 117656670470230) (lf 11610988683) (lf 11610988683)) (node (lf 3959857203) (lf 113257751642190) (lf 3959857203) (lf 3959857203)) (node (lf 103972048106303450790821912) (lf 7674584203072756809742) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3227907)) (node (node (lf 14429708439) (lf 9371900839435329765406) (lf 14429708439) (lf 14429708439)) (node (lf 12819325103) (lf 1144040757645934694) (lf 12819325103) (lf 12819325103)) (node (lf 69825364353055) (lf 7969930291925018607676) (lf 69825364353055) (lf 69825364353055)) (lf 3506479)) (node (node (lf 34636696870927) (lf 9371864819434403758126) (lf 34636696870927) (lf 34636696870927)) (node (lf 13893214411) (lf 846759199962005526) (lf 13893214411) (lf 13893214411)) (lf 893027) (lf 3457383)) (node (node (lf 2751782949) (lf 954865383100809274) (lf 2751782949) (lf 2751782949)) (node (lf 5839167571) (lf 1022435874480783408) (lf 5839167571) (lf 5839167571)) (lf 111830139851395718072385586) (lf 95666438078510))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116557158711348) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 981886981401952314) (lf 7046832169) (lf 7046832169)) (node (lf 6107586579) (lf 882808887701962812) (lf 6107586579) (lf 6107586579)) (lf 1859795)) (node (node (lf 43433863667727) (lf 117656804786262) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550824083) (lf 9372081009808703979598) (lf 12550824083) (lf 12550824083)) (node (lf 1777876) (lf 8191210130727875624974) (lf 1777876) (lf 1777876)) (lf 3383707)) (node (node (lf 2214797333) (lf 9298140884738121613342) (lf 2214797333) (lf 2214797333)) (node (lf 17114325167) (lf 139646433427568) (lf 17114325167) (lf 17114325167)) (node (lf 122610245034143) (lf 891817186803892286) (lf 122610245034143) (lf 122610245034143)) (lf 3473717)) (node (node (lf 86441664369572614550798350) (lf 7896161322331974303790) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 13893197963) (lf 1022435872735952918) (lf 13893197963) (lf 13893197963)) (lf 909355) (lf 3457387))) (node (node (node (lf 303109) (lf 1135009369605242938) (lf 303109) (lf 303109)) (node (lf 33538393350181) (lf 7896161338824648720460) (lf 33538393350181) (lf 33538393350181)) (node (lf 119311307530437) (lf 1022431477373730878) (lf 119311307530437) (lf 119311307530437)) (lf 8523817079)) (node (node (lf 1140973581) (lf 8926396516) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558541550665770) (lf 1144030862041186388) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 7969687076654419230742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260687)) (node (node (lf 14698373275) (lf 94566053478444) (lf 14698373275) (lf 14698373275)) (node (lf 8338874188302428700867) (lf 1022425976460066828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 6376005665) (lf 3293509)) (node (node (lf 122608365592731) (lf 1135002771931463726) (lf 122608365592731) (lf 122608365592731)) (node (lf 8707854109071898132676) (lf 1022407286104293408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9224444023323630321834) (lf 3391869))) (node (node (node (lf 204807) (lf 1144026463994478597) (lf 204807) (lf 204807)) (node (lf 8707709976289488437388) (lf 9371927886321861476428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1761367) (lf 1022435876628267088) (lf 1761367) (lf 1761367)) (lf 2072701)) (node (node (lf 14026940557) (lf 138547391594608) (lf 14026940557) (lf 14026940557)) (node (lf 12685107373) (lf 1035945570093285462) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 7674701306558673305632) (lf 14832853197) (lf 14832853197)) (lf 3277083)) (node (node (lf 14832378005) (lf 954857686519414828) (lf 14832378005) (lf 14832378005)) (node (lf 98530627489893313900199942) (lf 1022425976594284558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1892579) (lf 3178833)) (node (node (lf 2617548835) (lf 116554944118836) (lf 2617548835) (lf 2617548835)) (node (lf 114912858267791) (lf 1022420480512458788) (lf 114912858267791) (lf 114912858267791)) (lf 7584211023) (lf 963857190736281630))) (node (node (node (lf 9597722763) (lf 1144027563976278094) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 954876378753957966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 999917878962176198) (lf 7674638245168773726220) (lf 999917878962176198) (lf 999917878962176198)) (lf 8523849849)) (node (node (lf 14295408787) (lf 837756399626174494) (lf 14295408787) (lf 14295408787)) (node (lf 1432213954964602910) (lf 126451891093604) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 6375989279) (lf 891803992664358950) (lf 6375989279) (lf 6375989279)) (lf 3211559)) (node (node (lf 18144022454287) (lf 94566053969964) (lf 18144022454287) (lf 18144022454287)) (node (lf 5973286981) (lf 1022425976996937748) (lf 5973286981) (lf 5973286981)) (lf 1071983720075411622) (lf 3539291)) (node (node (lf 1368103) (lf 139646433361972) (lf 1368103) (lf 1368103)) (node (lf 5436465225) (lf 1022438072832983078) (lf 5436465225) (lf 5436465225)) (lf 7584161873) (lf 1135001673023848492)))) (node (node (node (node (lf 1597573) (lf 126452897726516) (lf 1597573) (lf 1597573)) (node (lf 3959808043) (lf 1135009369001066554) (lf 3959808043) (lf 3959808043)) (node (lf 14430134467) (lf 936852083230507068) (lf 14430134467) (lf 14430134467)) (lf 2007157)) (node (node (lf 81605370723245044590043142) (lf 1144031962157006934) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 33538661720085) (lf 963886876543598676) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909905947) (lf 8191237152325639897102) (lf 52232909905947) (lf 52232909905947)) (lf 3260681)) (node (node (lf 50031738740763) (lf 1134993975838277662) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819341489) (lf 1022395190134030348) (lf 12819341489) (lf 12819341489)) (node (lf 140202699579551) (lf 936853183077679166) (lf 140202699579551) (lf 140202699579551)) (lf 3440955)) (node (node (lf 88521357615247) (lf 963865985822670894) (lf 88521357615247) (lf 88521357615247)) (node (lf 42336231399437) (lf 1022405086678351898) (lf 42336231399437) (lf 42336231399437)) (lf 1958125) (lf 3482023))) (node (node (node (lf 1351813) (lf 963882479503720524) (lf 1351813) (lf 1351813)) (node (lf 33538124849165) (lf 954875278705459276) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510599237781) (lf 1022425980218163268) (lf 121510599237781) (lf 121510599237781)) (lf 8523800663)) (node (node (lf 2214731789) (lf 138547391594596) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124557991190806554) (lf 9371981933915436531796) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369947) (lf 7674701301061115166742) (lf 8389369947) (lf 8389369947)) (lf 3227925)) (node (node (lf 10805797013) (lf 9371783753541599313964) (lf 10805797013) (lf 10805797013)) (node (lf 97926090784102505085681668) (lf 1022439170599796748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 6241853473) (lf 3227975)) (node (node (lf 7010483411371519295630) (lf 102262634922036) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8707854107422429315212) (lf 1022420480244023328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7584194605) (lf 3506557))) (node (node (node (lf 598033) (lf 963883578881130574) (lf 598033) (lf 598033)) (node (lf 34637904994319) (lf 1135019264605716556) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232775720983) (lf 1022438076188426328) (lf 52232775720983) (lf 52232775720983)) (lf 1139548161054703836)) (node (node (lf 1204243) (lf 139647037456496) (lf 1204243) (lf 1204243)) (node (lf 139100906021037) (lf 1135024762164019286) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353237) (lf 8191327234213792120864) (lf 16980353237) (lf 16980353237)) (lf 3490079)) (node (node (lf 12684796045) (lf 963864884968865836) (lf 12684796045) (lf 12684796045)) (node (lf 98531217821735768159698950) (lf 1022435872199081998) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 57731139018789) (lf 3473749)) (node (node (lf 12013838499) (lf 1144030862041055284) (lf 12013838499) (lf 12013838499)) (node (lf 122609439694991) (lf 1022431475628900388) (lf 122609439694991) (lf 122609439694991)) (lf 7449927727) (lf 86870479208478))) (node (node (node (lf 13624270987) (lf 116557158842452) (lf 13624270987) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 981897975981359182) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 999917328870719638) (lf 8191327223218675843084) (lf 999917328870719638) (lf 999917328870719638)) (lf 1040497)) (node (node (lf 47830836371475) (lf 918821193455861790) (lf 47830836371475) (lf 47830836371475)) (node (lf 17114325179) (lf 138546787516516) (lf 17114325179) (lf 17114325179)) (node (lf 52232909938719) (lf 855780693203468336) (lf 52232909938719) (lf 52232909938719)) (lf 3326247)) (node (node (lf 34636831121431) (lf 1144008871808794668) (lf 34636831121431) (lf 34636831121431)) (node (lf 7047159881) (lf 1022439171136667668) (lf 7047159881) (lf 7047159881)) (lf 66528037642343) (lf 3391845)) (node (node (lf 88859811084653856798556166) (lf 918836586081779770) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 101553901283135817486237712) (lf 1022420481317765168) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 958547) (lf 927837189810274350)))) (node (node (node (node (lf 1597575) (lf 138547391594548) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 1135009369001164858) (lf 12550774955) (lf 12550774955)) (node (lf 1744981) (lf 990895278759051324) (lf 1744981) (lf 1744981)) (lf 8121131061)) (node (node (lf 113810124955787) (lf 119855693889626) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466519) (lf 8486484175180238897236) (lf 1466519) (lf 1466519)) (node (lf 104576584825608357357895706) (lf 6936714443421567451156) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195149)) (node (node (lf 10671579283) (lf 1144001175227334686) (lf 10671579283) (lf 10671579283)) (node (lf 1548465) (lf 1022405085738827788) (lf 1548465) (lf 1548465)) (node (lf 1144036915530088606) (lf 891820485338775620) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3309887)) (node (node (lf 122606352326807) (lf 95665028628526) (lf 122606352326807) (lf 122606352326807)) (node (lf 51132458639373) (lf 846761398985261082) (lf 51132458639373) (lf 51132458639373)) (lf 1941675) (lf 3473779))) (node (node (node (lf 188423) (lf 112159112429644) (lf 188423) (lf 188423)) (node (lf 103915728511141) (lf 963882477960216652) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510330671253) (lf 1022439174357893188) (lf 121510330671253) (lf 121510330671253)) (lf 1024123)) (node (node (lf 5436088337) (lf 126452897808486) (lf 5436088337) (lf 5436088337)) (node (lf 9224227824150619963546) (lf 1144030862041350228) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 7969714100451206758426) (lf 6241820749) (lf 6241820749)) (lf 3162391)) (node (node (lf 10403094669) (lf 918828890037256236) (lf 10403094669) (lf 10403094669)) (node (lf 97926681115943860034904068) (lf 1022401787338113038) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 729169) (lf 3375437)) (node (node (lf 8191210140077751713934) (lf 112158239719476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535523106831) (lf 1022431475360464928) (lf 44535523106831) (lf 44535523106831)) (lf 8389501005) (lf 3506559))) (node (node (node (lf 1187975) (lf 113258623959118) (lf 1187975) (lf 1187975)) (node (lf 97318524510351) (lf 9371981929517390020684) (lf 97318524510351) (lf 97318524510351)) (node (lf 103367511432038939215151174) (lf 1022439175968505948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9335178535360133824700)) (node (node (lf 10134659219) (lf 139647037456504) (lf 10134659219) (lf 10134659219)) (node (lf 2072765) (lf 119854821310554) (lf 2072765) (lf 2072765)) (node (lf 6376087639) (lf 7010609514903689986084) (lf 6376087639) (lf 6376087639)) (lf 3244321)) (node (node (lf 846764701211852940) (lf 9298140892434703007788) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 963883583311200390) (lf 1022399588717477908) (lf 963883583311200390) (lf 963883583311200390)) (lf 65428391796839) (lf 3473751)) (node (node (lf 55528894308389) (lf 119854821228596) (lf 55528894308389) (lf 55528894308389)) (node (lf 8191291231262545068174) (lf 124805576458276) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 17114718439) (lf 1134993976576671774))) (node (node (node (lf 9887652990688889487364) (lf 1144030862511161428) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879686289) (lf 1135020364117344334) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 7010483402019495477262) (lf 8120901719) (lf 8120901719)) (lf 991345)) (node (node (lf 10671546515) (lf 954849989132714014) (lf 10671546515) (lf 10671546515)) (node (lf 12819226783) (lf 1144052852273938532) (lf 12819226783) (lf 12819226783)) (node (lf 69825364418639) (lf 8191291214212866113584) (lf 69825364418639) (lf 69825364418639)) (lf 3522861)) (node (node (lf 17044242358287) (lf 837765195719196718) (lf 17044242358287) (lf 17044242358287)) (node (lf 6107553867) (lf 1022407285433204758) (lf 6107553867) (lf 6107553867)) (lf 108807456308923179341512744) (lf 3539301)) (node (node (lf 15503515811) (lf 927843784531230778) (lf 15503515811) (lf 15503515811)) (node (lf 114912791199888) (lf 936845486160740400) (lf 114912791199888) (lf 114912791199888)) (lf 811091) (lf 95666572132398)))) (node (node (node (node (lf 7158066364012550996100) (lf 102263507779642) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 9372080998813587701818) (lf 11745452171) (lf 11745452171)) (node (lf 51132995510293) (lf 103361073143868) (lf 51132995510293) (lf 51132995510293)) (lf 7852564565)) (node (node (lf 7600842263877932630150) (lf 1144034161046044762) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819161239) (lf 1035944469373681748) (lf 12819161239) (lf 12819161239)) (node (lf 9224371956933029675210) (lf 7969840197942238478356) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326221)) (node (node (lf 12550627475) (lf 783720899873718316) (lf 12550627475) (lf 12550627475)) (node (lf 4765294659) (lf 846753702403866636) (lf 4765294659) (lf 4765294659)) (node (lf 6376103969) (lf 8191327260602071187536) (lf 6376103969) (lf 6376103969)) (lf 3178821)) (node (node (lf 87421577519247) (lf 1035923579860729902) (lf 87421577519247) (lf 87421577519247)) (node (lf 121510062301381) (lf 1022431474957811738) (lf 121510062301381) (lf 121510062301381)) (lf 1958059) (lf 3449251))) (node (node (node (lf 1237127) (lf 112158239719431) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488486564) (lf 8486484170782192386124) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9003002018649834406036) (lf 1022438074980466758) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2072827)) (node (node (lf 11879456911) (lf 8926462064) (lf 11879456911) (lf 11879456911)) (node (lf 33539064504365) (lf 1035945568885309526) (lf 33539064504365) (lf 33539064504365)) (node (lf 121510733455565) (lf 7674692299359418548256) (lf 121510733455565) (lf 121510733455565)) (lf 3293463)) (node (node (lf 14832328845) (lf 8486430109994477797420) (lf 14832328845) (lf 14832328845)) (node (lf 116561924366468) (lf 1022413881966198798) (lf 116561924366468) (lf 116561924366468)) (lf 827491) (lf 3408207)) (node (node (lf 10805829777) (lf 113257751363636) (lf 10805829777) (lf 10805829777)) (node (lf 100949364644900102929465358) (lf 124805308022816) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980484269) (lf 927828393583034398))) (node (node (node (lf 1006739467) (lf 113258624122958) (lf 1006739467) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 1135019264605880396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610110881991) (lf 7674485122781442850828) (lf 122610110881991) (lf 122610110881991)) (lf 140204511707358)) (node (node (lf 1220629) (lf 774706004037566494) (lf 1220629) (lf 1220629)) (node (lf 69823216705583) (lf 1135026961187209306) (lf 69823216705583) (lf 69823216705583)) (node (lf 6376054863) (lf 8191201135623248773156) (lf 6376054863) (lf 6376054863)) (lf 3195173)) (node (node (lf 990895282450497676) (lf 94566053871660) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 5436416071) (lf 1022413882368851988) (lf 5436416071) (lf 5436416071)) (lf 108203214782563847118798918) (lf 3391835)) (node (node (lf 88255274414891845003001860) (lf 139646433263668) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8781650092016033906830) (lf 1022424878693253158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114718383) (lf 954857687928700972))) (node (node (node (lf 13758472331) (lf 117656804687958) (lf 13758472331) (lf 13758472331)) (node (lf 1532083) (lf 1135020364117442638) (lf 1532083) (lf 1532083)) (node (lf 14564376788) (lf 7674638246268285353998) (lf 14564376788) (lf 14564376788)) (lf 3260675)) (node (node (lf 963857191810515078) (lf 8043744273325080887326) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819325087) (lf 1135033558257041510) (lf 12819325087) (lf 12819325087)) (node (lf 122610245099727) (lf 8117504244514963456060) (lf 122610245099727) (lf 122610245099727)) (lf 3244337)) (node (node (lf 52228882915343) (lf 927837187461464110) (lf 52228882915343) (lf 52228882915343)) (node (lf 13758980291) (lf 1022420479572934678) (lf 13758980291) (lf 13758980291)) (lf 1007725) (lf 3309929)) (node (node (lf 3288670247) (lf 954865383637680186) (lf 3288670247) (lf 3288670247)) (node (lf 6107603027) (lf 1022438073504071728) (lf 6107603027) (lf 6107603027)) (lf 2007267) (lf 95666572296238))))))
set_option maxRecDepth 524288 in
private def p20079 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x72636d81c880ab1a4c02a468b8d220152344c68b00a91a063448054800f1a04003467f8cfe001a33ec67d000d19ee33d80068beb13d4170810f055217ec31c82ab0b1617d42c3865d0f661ea43af849a854f18f415342af8c7a0aba154c63d05510ab631e82ac8c9718dc325465d8c72197224bc63b092d126e31d849a892718ec24944958c76125224cc63b0931154e29f85528aab14fc2aa4d97807a366238ac6450e29166e13f859a9a5318fc6944d8d8c7e36326aec02d1ab9356e0218d5a9ab3190c6ac41fb808207ea1adc04306b50d66021835886af010c1ab46638c82198a330c6410cc1197e320865e8ccb190433244a38c86128a250c64309410aee32282ba894f190c253449f8c86127a252c6430949348e3218d228ca718fc32941d18a960742193c549064d027e01e809e814700f405145678a8e159a07fc03f01fd028601e80a0813700f404d409d807a0272041c02b010503a601680e88acb151c2b245638a8e158a0f2c02f03c9078601781e083c700bc0f1433b80620cea19cc03106710cf6018833c867f00c419f42b38c8a0aca15ac64505690ade32282b68573191415c46578c7e195a32ac63f0ca9194631f86508c9f18fc3274d918c863642662c02f1989354e3218d968f0701043c147858062354a33cc7850b1901be33c800680db026c036806f0b4d0c961ad8549064a183267ec60d01ba36fa208c40f0822007a65fccfd197e14dc6604cfd8a7a14ec67e4dbf8b4616840388d7e9b7b16d40ec8230870f0e1c021846c9b770dc41f183be870f11b4234832506b1025e1c3809700e1331600a81e098ef331463b83b7198d36e630c85b10a7e18dc3b687030f4a155414a841f0c951bd63c786f49a6b083c69a47438f1e1d0a6dbc2930ee71dcc3c787069b6b1dc43cf86f29b67331c29b8cc89b631bec3884daf83fa2faa12bc25704ba0aea54ecd6707351dee3bd879f0e8124be3c787728d1b1e6c34680548e931d2402a425984b207ea35bc7a10d6d1e4e3d487930bf91ab63d186ac925724ac160892e948b03440794a33948a12ac2568a32948b291425b8a9c9b5b00fc02082a08f2b18843bec79f0f2a17f2350c7a10d41157e31884570efa157a34bc7a30d2d36ae065805a9b5300dc35c80f294d713b42788a6a9b4f1d2c21147498d1a1e6c3a44d718182016a6a0c2ab0d9a126a222c2a101b603fa21ec43d0c0211123aac0cb07f11c5608d8d408d9b1c5438d87668d971b341e085370a7a116c0c487550f3e1b2a366c7410e861e7c3c787550d9a116c29d81889adf19042eb86609ad3190c6b44d4f8c7e1894267864e8f0f1e7c3aa45938f0e26bc6b189eb0b26163c17786609a47102c69149758b8e0f942c6878507791d163b587448f0f164c2c787871ac6197c4f54927819a016a3c3c9e31ae21e1c4eb84d51ade27a42df8927041a277429f85bd136e278c31e85a90b26353c284850511ca26fc1f183710b1a1e243b58745077e021c4ba47879ade27a42de89b7095a1e1a6d2c71b0e291e1e4f18d711ade27a42de89b706e613542df8927041a277429f89e30c7a16a46a7858d0f0e1e3c3b184970926043c20088e50a1e274a6a7c5930b9225d66a789749b4709d41314da19a8e1e926cfc40109ae124a6cec63d021e137424b4d9b819a0fea6cac6451b2935d62a08d749b3302fc04e4d978b42181c2524d958566180c3284d938c8a0ba413f82b49b230e0420584bf0949360e32284150572349c14282871b0534fe32286530caa180c69f46c38f421b0a36cc6d90d1f1a3c02a44158c8a16941108223082936261648d888f0b1e143d4873e9b031e1c2c647a78c8a182c14282871b02129a341c6830f4d363e04c83da9b13046c6c4475d8f621d726c6c625099e194a6c5c2d10c8a16f426886549b13191413f82ff0569361e07e82a08ac315042b047838a8e152c0fd46878d0e1e0c2c647658b1a1e943d887828d0b1a143b24d858f521d7a6c1c38b1b030e2400f4d7f8a92152c00f473b8f1e1cea6bec3ff0962124a6bdc60b08dd35e613f82cb0b3535de3cf877a9a5f34bc2c64d75868a15823bec77d0f1e1d5a2cdc59f0b360ba41594d738b1a1d8c3c787869ae319bc4f54d6f8cea278a6b6c3fd08ad35ae206850301fa11ba6b4c6250982193a6b3c75d0f621cda6b2c40d08dd358e33789e29ac31d743d887a48df71e3c37d4d5f8146006407f4d5d81ae03a2347c78d0d1d356e19183589ab310342504d57815e06f26aac02d00b508560208213042a07ea6a9c54906753546020805a8e57010c02d46df8f461b7a385c7a10e5517be3208d4e8b0318dc38587130d0e1a143d28765092a125c2f785810c95353e2ef82f90cc1353616e8087030d15f62be85830bfa0a9c3ca879f0e1d352e39e858d0d0a1e226a4c5e107bd351e3d8870a9a8b03f40db44138826129a6a1c6451a83085c16382b69a6714fc31085b51a6534fe2cb82b29a7b1d741ff832d0d0e1d2c2104d3b821e0aba27fc643081a13fc1c2849e9a73190c20684ff070a129a69bc7b30e1b1ea43864d3584fa0a9a699c1d90aa934c6087820f092a17ec1574d2f8f521e12696c63b07fe12cc2494d2b8c76043c1554d298c4a195a693c4a50c160ae220ac4a50827104c20a801e9a4b151c2ed81f90acd348e260849e9a43137c1b883450779) (ReplayFast.packedGroup 6 0x36943db84d105ae25dc2fa85ff0c1e193470883cb1c2e27f21e5c10f05c209f43c582af1bf608242c385e10cba169c31686270796349457c45f58ece369432885bf1bde27f44e48947057e17d26f7c7671b4a37bc7088e170bea0afc33689669c2f285423d8e169bdf188c6f74e1787fe27bc6ef8a0a9c2319b44f14def9bde2722704c27f05d20aca1aac5d906aa158a700c163091235e628c8517059609fc1748d7904e60ad41598dd71b5a16941108223026a047c18e827900b202fc066801f06a20f626fdc66d134137d60ec86210aa537be30f89da92ef2ad452e8af107fe187c6ef847b160d1b462c582ae8997061c7068e11161109ce1638dee845b0bbc1658df51bee19420c3c1871c36058c320848905ea17bc6b786610b1e170c2cc85dd12ee37ec0878273045a102428a42738952382424b84cb06ee29fa116c7630ece1b446d2822d0c4a09cc3064dfb9a9e285a4bbc2f50cc217742e1858f1ade17bc0c38e1b095238743b187670da236944bb822d095238743b38da50ec61d0c49784d105ae19443078dfb1c2e1e2a6fdc98912f226844ce8dd1132d27e6314877c84e7043c301827b0ca21e2c15e82d5055a0834490422d8e861bec31d88c9118a268c57d8a7f05ba083c2a08377010e09cc6958769045a094a4bbc4a905ea19842ee8e1d0ec61d0c2e185ef142e25dc4fc80871b7613444f7478b85ba083c3c541879c36061c17a86610bba17bc2548dfb021e13347008e0905ba083c3b187670e8636943c58e1784fa388a380c21304c509ce16e8272830f386c0c34273841e043c1bb85d5010e37f46a683c31c0e062c12a80b706be07fc13981030e0125ce08782ac830f0bd433085dd0bde12a470e86850f5e1d9c6d28e171bf6043c0c3864b0b060ab4695827d05ba25ca0c3ce2705820b740c389bc9c3b387408789fd148a27e2714c10f13dd389e4bb82c112e5386e180827f1c361982712c3ff0929388e4da8e031379382e19685549c13382c24b850b1c113886341864a9c3f0ddc2ea83c29c3b125424b83ff06ee2992707c3731b3916e630e85b91c1d386e2cf82bb02820aca70cc067003d385e30e861b1391385613a831c8ccf199c56e445988ea1162709c5b71b9938463368b049c1f0b143254e0d8ce619a458347978baa1e5a705c497092a0dcc2008a369c130ddc1b98a209c0f021c2ea82529c0b02042e0821304ea090a658c16502d232c236cc6d90379061e1bb8187092e1d8c29e87431bf9380e04385d51b75380633989a09bff10041ff8a8c9bfb0ddc04385d5077d0aa62c082a89bf719cc50a418786ee021c24b81870da21d9a6fcc37d0a2937de2c786609beb180c330859f056537ce4d086731345376e1668dda9be30e046f44def842e0aca3a4c74907dd37b62eb865e9bd70bac6eb4de98b8202041d64de78c461df26f2c32306ad378e2d984730c3e0ff425b8de1865a10841cd873b0e9d1d663ac85fc843f184c20084751bbd024610f809104c5377e19687b09bbb01ac04d4ddb842e0ae26ecc4570f0e1d82380c7010d15375e10e82b29bab373424b4dd380d6028a6e8c56b0f4316cc3d047b189621ec43b54dcf9b0a1daa6e6cd610c95372e2dc864a9b9319ec3514dc781ea1adc3404dc580d6365a6e1c06b0139370616b86548ee312b41b98770897f12fc205849e9b3f12b46904d9985f2177c3324d818aa235f621087510ee91e261f187889abf03040504d418e861d8a69dc5bd0ca134d62de84cb0c9d34c626885bd0ca9349e20084b51a430dcc2494a4587fe25d61bb849284ef09dc02d47b188421d343b047a98582192c6d087808f471a2c38082728f430cb42a8479f841e0aba3cdc5dd0cbd1d063a0878708ad1e6605f80a08f2f082c3b443d78b3a0f5a077c32306b503b607680ef00de1a023b5c3730ed51b2e27386ca8f2318f46a0478f86e225d22bfc2dd1a6101b601e806c8abf15042af44459b5a1112209c643082515f62bf857c8f1b1914693478b8c7a34ea3c4c5cd1a41095e32282568f0318f469a477f806e291212cc04104b11dc631d8d9e8edf00fc6af476b8c7635f2155c63d0555154629f855081c7009407141dd804e07720efc02703bd076e01381da866b00a419a433180520cc2197c029065d0cce014833280f7008c03d4077804601da03cc02300f103d601b80f481e700dc07940f1806e03c2044c0350111023601a808c811700d4045408f806a023a0f7c03903dd07c601c81f083db00e40f6433780520cda0f9c03903e5039601280e4869300ec1a4434b80760d2a1a3c03b068d0d3e01d834e869b00ec1a647318f521dba349c7b10d250c863d8832083931ec40e4467f8f1a19fa392c78d0e491bae3c686ea8dc31e34370469b8f1a1a6a353c78d0d4d1cbe3c687308cfb1e6c33e47238f361c8a374c79b0dd11aee3cd86ba8d5f1e6c357471b8f361cba384c71b0e111bde38d86f68da31c6c36847598ed61d623a8c76b0ea11cf63b5873c8d9f1dac36747698f1e3602382c79f0e091d363cf874c8e531e7c3b847198e321ca23afc7190f011cd638c87348e431da43bf47178ed21c5a380c7690e011bb63b486ec8dc71da4371467b8f4619ea38ec7a30e4101be3d0806e8dcb1e8437245fd8f3217f236dc7970bf91a4e3c885fc8b1b1e2c2c646918f121632190c71d0641)) (q (ReplayFast.packedGroup 6 0x167c2d283de9e1b0f241fc4ed782ce3b5a21cc0c71e1910ae21c842b0c1910b61cf842d06713cd606583fa9e670e8419d4ed986463b62798c3c91e5f03041fa4f2d8b6e0dcc25a839a9e57048c08f8d7e80db02fc0364f2986e20e6a793c2d71b19099635086b701160004078425f84ca167c12f42538b92094a792c5930ca909ce13f82e904e5375e13f8dd69e47152419e4f21817a370a2afc3450ad2157a78fc3450ad6157a78ec5090cc53b260688ec89cbf0d9418f83b51cbd39560808e549517153c5454f1b8e661bb40f94f1986ae15941ad4f1780be3c5a2cbc2510b2d3c5e05380789e2b039c2434f05876a3c12789c1c703d93bb60328eec9d3b06ac74e4f1187a2066c71e45978aba07ca123c45f090908f611e8597048d3c3e07a8eaf87ba0d2a725ce0d16091d6e75781bc88fb11f4725875a86730c8c19c4f0d87420fd2785c0b3072601e2784c06100f13c1e2858a329e0b0d7c1a34f0389863c0620584a49dff244c33989149d930404764464d831a193277ec05f014e022a72bc0a71cad3bee1e48ef981820fe2764c0e50d561adc7644e5f88aa0d1a3edc7db0fb2016a01dc03b1cbd3bc60d08ef09ca71a5c7294ef7872e01e23bcc0cb07e915863c987790ac13bd61e2845f06ad15962ec85649de7041c7274ef188c21932777c25101113bb61db808a9dd705dc7184e67804a399a6eec31f0aba0d220d1c1a31bb901ee02f839300f53ba601580c300b50cbe1ae831f068e0cbc38e872c946717743324a298a161e6a25ccee9146612e425d8a289dd312bc5194ee783421932772c45101e53b8e23080fe9dc31bb40f84edf83fa071c0ef4edd87a2370a76dc10101a205ec7264ed9873e10dc19c4ed780ca022216ac5bf0bfe0b5276acb5d0aba2d9a769c45117193b460358d7e9c7702a471d4ecd8b463b32767c0a916953b367568244953f15bc54f4ecb82023b2606880f09d7315a452a4eb79d6e30e41b28c4c9b5f3ae46d78bd683b70a3c0ed4ec78d620392762c02f00560912761c0af1d83018403b4ebf885e121a75ec0b901562d2a563c54715922b1c5614ebb851e271a75cc20504022f0275bc36d06d230c275ac0af016e2ca2729c6ad1ca53ace5b3845116ad3ac61268b54955712345c44a2d954615a45554a2b946228b42b58a2a9d5f1b4c35b80f09d5b152c0f04eab9a8e1c0a754c54f17653a9e08180f28f4702d43d14ea5807600dc5c14ea38c0e151c2a4846b08d20f141ac4ea1883e271a623cc470a7214cc6274c47989214bc62347219d221c8274fc58b093136062d9832d1b013a5e74b8bb29d3b0f2471e4e9b89ae100424a4e998a920cf469a87849d2f14f46184e958a9210b419e4721976e14dc5dc468b8e421a2a749c5470a92117c1ad4e918a7614f46234e8f873e0cea744c02d1d113a3606383a107f53a2e06383f49cd3041c1008e6898a73104629845117153a2606c80691afd3a1e2ff864e82430494090801e9d0b177428886649d07072c0f14d358c4a34d222bc40108ad3a061428221056539fe2e082449b07049c2638d82836f00fc01e81b6825704ac3d3812b08260aea3d3c60b0f4d104e2d282210446104a2a8c32d0aa139f61c0849e9c2711041d2843e9a4f349c25a8e128f4f129c1c587a68e630b2c70445538e62154a73dc27f05651b6e3b486da9cf324bc3b145518aa20e6c73bc73d0ee9252e3a183bc8f3b083415347318e621e724a2ce77128a12bc4a54e77895612e44ab4e7584a207b2739c46301fd0ec62c7859d07550ea61d88595075139c61428221057139861ae831f01ca39841974e6f8aba07ba736c3c707e91b9635b86e501e207b40b18e6b8492026a734c0af004600dc0688e679c961a221eec7350d810f5e1eb83dc9ccb175c332469f865e1c6434f44bf870212fa185c5df06161992731c4cd087d398638c86b4958f15a45634e5f86c61a3272ec0cd07f135ee07e8d7b1b0d396e2ed81f90ac9395e08080d10306039472b808a9cb30f1c04f4e39817638e272bc6af0d49395606880e49ca7038c00080769ca30a5c3064e4f81a60392726c77f0d72392e35680e48dc7123436246b38dc61aca724c3230679390602f8e409c8f1a5c3514e4581c6199c07942838506007a721c05f011939060458e410d451b1606a811501e61aec3624e418d2e01e271fc06100ee045436186949c7b019c05d809c9c7705b40818e3101aa1a9435d80f29c73019c0414e37897212bc54b4e358c3e188430989ca88af18ac23b84d708ad38ce06a80f09c6301940454e2f8d7603c2716c1ff03e538ae61e8be50aba3152714ce2713d6188c55b4e278c2a185c4e74d93882211a20edc1c703b508e611c81e2893b2dc41478bd6830f061c24e89778592364a322c2171c4e25da265c6450995389e30182b89c370ff42114d79817a0282333c6ad0d71061e0c38e1b15c2058c6bc866715bd388e1718e1d8ba6197270bc2cb1b25372e30d8dca9c1716cc7054e118d361ac2700c373073937ee6f78a8d08f62b226f7c47708e62ac24bbc5bf059e19423dbc1f90541193606d80fe8c5b082c703460f860219822fac20f1a55132e13f860c879714dc1cd4187830e132c26783ca85ab0b5432843cb9c0212a41e584d10bea27f47078a2e8beb0ffc3b58e2909290f2e0b184890a32380431f87670d0a) (q (ReplayFast.packedGroup 6 0x6ee27381ba8bf714fc2d986791b7506ee16e810f06ee1b240dd87110ec63f0a24dc5fb093506ee0dd80870baa0ddc16e820f0c7a14fc37d87431f7a1e5c70382551bfa16ac0ff83e70f451b2608783771a9a1b246c2870d1f87126c2fd879e9f8319dc58447978a7e1e5a790c18f1e413efe17a8d6e846308cc05882308f2f16d43cb4e1b88e6386a039c10d00e50f362d283cd04cd352e1968d4a9f7b083c7af45898b12126a2e5c32d0b6612dc2e541a18342055a3b4c3fd0ed13eee1ff832d096210923b4c4730841172e1f18d4a8af70dcc25883ff0b660cb431c853f1f5e1dac3d387630ec224bc39d87690e9a1e841ce839b0b961094102836d016604242bd4a9d8b5612ac19683730ed60fb454e4fb98bde26827dbc5dd1f6b0bd43304fb38ad2346a7cece0313413cb67a48b0a95430cb43d085e71e5918b62e480870c5a0fa47ce435186a211ba54fcaa1156215ac5544a2d953e28b2579c56f0ad22bca7d8c1d91f5d1a2e1f183711bc50f2e3b587630e760dcc19685b307961e9a2bdc68b0af53ebe3b58e791c153eb621d8147088139f617a8e7c9f57036c035812c9f530e147d04a1389923702508ca130cee2842044c05f01113636018803d017e016a3c6c2d11b1910563c684c908293e7e2dc82c503b2399e14987aa92eb100427589749be30344733430386e61da2095c30302550ac61b482b0898f131c6f84e0b8c3e382a15ac2ed05691e8630f87a09beb16d46fa478d89920b4409382b90c063e7c3c64db78b6a37d40ec8db69a53133c16c85bf1a513ca62d98f289c2b0bec3314c9385a63852051c0a319253d0e2df8f429f4f0b5c6984fa5857e25c27d1c2fb1add3ca61968f289f4302646a44d4b86e2352a794c3e31e513e7e2ca86569e7f083479f467986e219e27cec3c10e8a1bf20adc0df02b539160688e449f37165469445038992140a7ccc4db15bd1b463868d850da13e5e3578e549edf0fa452d4933895e12ec49946d18da2126a685c3e31a151c06194844285ef026417b82750bc21c023dcc4c30a0516166d287b90e261a1420084ed0cba161424d46c5888e1b122fec53f065a17f2316c26d0c590e0e03f838307593d960438e1e8a0f141c7b74dcf9b9e1d4a153c20f054d36862a38f648e0b14fc2d98768854f0a9c6d0864a85271c141494da38bbe368a193c351064d3e5601f803d035d3e4616b8f909f270b5c3284f91899237da1b5c06f06d538363388e0c9d3f3a7c1574f5986e23d627c7c4c909fd374630a8dd0825714240954f8d8b6a1a427c5c2f51ef51dce0ec8df50ee60a52755c27d041a07641568eab0529369e315861507fa11d43498da69a7f0ba469f4f89855a3e1e6a3876c86130c247b94f8585923d127afc3771ebd39f633086630bba14521c5c4c71cf90496092838b094d3e0e13a82431c7a1c0215ac2c905693e0609389769eff35740ab4c8585ba021c6424f7d8b561da26accd4712e5195605e809c8beb0b742fa42838b7e0b6432a428185020a0a281c11d0a05141e2ce8f7c89470e1428384a28a07140c6ac47658a8217343b24141893e05042534f7d881a1404253465589921952519c505146535161828d449ef714043314f798a0a1e6a7bbc3091e393dd626a8dec9ee7143c3314f718bfe194220ac12708293dbe280865e9e83142408e8f409edb1b347124e7b86fa0eaa167c2cf1cf525964ae856b12c93dae16882fc93f312ac4fc4d4b9a963ca26d4c67b020236a215ac11b0569377e181871493f3136452247a787fe377a22cc3fd08b117662a089f8897b12f42598a46889b168430643898bb2158a15bc44d0ef90ac62a78330850b087415d82b7050a0a1c158859d07160e243d38041003d3da62598e249b1f12cc6c74f678c0212927afc5d50ed1159e02080430acd1bae0f686eb0d790b361668e7a8397072c0fd47b78a823d7a0e8c28103a11d4618287b68bfb10843a885fc9ecb10343064e01896238027b1c58b05590cf619e83a880e701cc06f815e9ec33cfc7aa4f5f8c621df22c4c63d0ec21d9c3be8da50b120aba7aac4b11ea93d76017802b0479116631584589baf12c46eb4f5b818a020a7acc5bb0ed13d5e577856b15f5375e30f832d1bae3d561ff83730931375e73c855485fb0bf46eb4f539ae61262581c56916052bae2b78aea9b1f0ffc24c42b18c160ac425247a784c2365c133441388261e9c15d42ff84fe0bfc15d421b8bc2363a0fac0d701fd074610d81f503a13d461058dbc9e8b183c2cf8f449cf7085c73d4f4f86ae34927a6c1e11cfd37561b984b51ba9174e2e485d3156937de6fb86548f3b09f415f879c953f15c454f40ed806e03b22b0c5410ac111f6084847c864b010c192478f8b5a1e3a2bfc63d0afd165e10085968f630ffc3d84ddf8c3e377a6d5c03f1b553bb60568eec9bbb0da46ee4ee5820a3b9203dc0ad00f5076e0fe81da9e97041c0724e41814e3902737c2011cdd061e26a81869c07139c7014f498cea3832190c543064107262a281c89d9b16447664edd834a3b72322c2cf0c89390e0538e429c0b0b4c702477f82021dfa742c3091d093d1e2f0809904cd3d161808e7a9bfb13cc6fe4f4385b219520dfc1bf00b53d061c084c709453cfe36682ac86d70dac05c86809e7b00dc082868c9e7714342364f3981820f240d28dc29e6f) (ReplayFast.packedGroup 6 0x2ed24d0c36306c231524b3c5491d1d24ae626855d17c5246e5d4855d177d244e1b4836f1865241609c8d5c91bb30bc2a78bcc91872c94595841d162123062fe8bbe8b07160c5fe44cb95e2132c4f3470f8b46182438748bf9bea3e1c3ce48bd8a96078a3dbcb25072a30c23d9cbab044e2eba3abc92b058a0b0c4d84745964230241c98c108e1f3cac15c47058ce627aa37ecbff17a608a459646f9987e14cc61d46d18a8e1524231835a8d972f042a78bde8cbb10cc7914643955e15ac55b45fd9d522e9a2e8cb0315ed14e62c88f7088b717442c885ff08b63e4c4f6445b88b614e42e885fd05a63ab45eb82d70c8517f622d85391d5a2f5c2e885a30b2217fc7048c21093a17f4328864395ee07644b845fd9842168c2c882d5047e091446e8a1f06223a2461682a51749174633a845a8b0f16842c88fc28243152c2a481208b072d7c20e8bf28b0316442ff81490296195a2b3c14b074d06262a381888a73151c29c41218242354a09cc13901ce053c6df45398a7215c42b48b008a73151c5758af4846f152c11b81e2899707644b5447997a6153c61a445d80023d2a22dc5a308b6382450c8af10a8e2bf422e896b01da279c309856b057e09f46db445d8b46116c7048a1915e2151c57e82d51612279c07682c10ad6308222dcaf10a8e2bf40768ead13ce15ac5eb81d905a625aa20ac0db1da1104e7588bea8807235433988d887d70fac076867515e62bfa1f5c6730cee3d5a1f3cab5156e15c455343c3815e041c0de43c19e5a38347e042ff8cde03b2094c22302520bfa1bcc4090c4a132a1bac8250cee20821b5c5d70acd0bbe1ad8fa085a3319414c8c688557138426d8aba8553217442d801e850b372404541eb8cda03b20f4c40d0c8618346d081898a920d620c3c50d036504ae095890509d22b92095c4db09ba246a076c8bf11860aa456e80ed142a04ac52c82c91b0504ae0768a1505522b7446188bf031203b450a82a915ba230c45f81eb055607a44b380ed142a0aa456e88c3117e10540938587160a2c1c4f184bb025614142dc891314fa1eb40c38743050a3e72155c38d01da28541548add118622fc1558415160a12ec7a4812b0a0a244c53e83f3030e342a155c0ed142a0aa456e88c3117e07ae093841283d303b450a82a915ba07a40938d4283d303b450a82a915ba230c45f8189882a03b450a8fc5160903b615581eb03122ac415582a915ba132407682ab03d22c1c31e82a915ba13fc7a18a7d15da259c2e8820d0b950b3625b8f28855703b472541e981da2c1c1668ac903122ac41fe8def01da2c1c317863d15da278c13e81e903d73e9c52c41e98c3e12dc2fe418983123c9c58241899e9203b67dc858101da1c3c3c387110e861bec168891305ba083c1548add118222f45648f7914fa17540438e0704aa06240ff80870baa18c41a281eb06d503b607681899f7e2be2076c2d112260b7410782a915ba22f42e78f7914fa139c04382ef03d207ac2c08ac9031218c41a287570e860f041e183e707d60de41ba80ed0d950626168891305522b747bc8a7d041e0b7417781e903d6062437e8e07010e139c2e785410c7a230445e8ac90c620d141b5873f08060aac52c83711a5e16a42db8d691609100e5588def1ad90aae168891305ba083c1548add1b2234d40868b050cba0aaa1b5c4e707820f0c1f383eb06f20dd4076845d08b6100c23c836a8313244c1548add1ef229f404384e70b9e22f436787450b022b24318834507820f0c1f383eb06f20dd407681890a72116a2c0c2a91f162b72177c91305522b747bc8a7d010e173c12a86f91aee129c7c58ac885a30aa47bb8adc859b19a458242a985520b442688a59099e2ac425482cd160e136c17742d185522bb436882a905ae0aa41688a1513c6076415f82250b021894558857f895615ee0f28cdc85a30b3458384db0552230445e82d115da15fc4d0820b13c618842c08625156215ec3d945818ca60aa22bfc21d15da08944f181d905d60aa416882cd160e161c74082b303c6180c6718d3b095a2962177c3cb15d90b362bf82a905de28543d98ab115da12ac16683ca8aff0aa4177878d14290bbe1548f27059a18ec55882ef14b20dcc3b5876305ea3ee4330820f15da170c38242ef9f4e0aa2166c4d909ae0b32154c2a909b6136426b8d74859b29f45148ac885532c144f18fc712ce3d2415482c105990aa615482cd942a0bbc16642a98c3a12bc13e857f1226043c154858105ba25cc4d085831c0a375452c457f84fa1874257863b03820bec1848c931ade2b244d08af908021edc38787610afd3f1e4f18b05095e16e43d28d470eba3d247dc857f8afe244c17d83091f8e2b2433289750bba29f22bfc57f1f0a28527e3c50f0a222b244ba8a7c9f8b0bbc7a44d75959229f45148b068f67362c52c46d19e86259a32ec2c113c5161e38a89a105c63624489458589da10042c286d1055e1ecc2c3865c894f18c46ba444d8c8611342534f7d857a0afc7924de787fe379a6d8c53f1ef934ae1078e071b6234aa7e1c07f075d3e363d6892f1be93c7e6b781fa9b7714fc31e820d1f19361629f85b306e21a426bac5cd1ae91c5616482fc85db0bb438a4d4d80d2007a3d1c2f50cc51e5e6b78afa8e1b173478f45cb8a7e172a33cc63d09e6043c1bb8fbd0e221d8c24dc49b0f15)))) (q (q (ReplayFast.packedGroup 6 0x69c6d68d7e833b09bc0c2803916ca00b42d085a30c1216442ff810d062e051c0a181450336067461a83af18120ae432b8c2309720a9407383751b7d0c9601e8e18862f2ecc0b18317011f040c06a803916ca054c0a88c09164a023c7618e2f0d3109be0b1803916ca122408e8b9b1aa603540a9814702a230245d98b25015e023c71f426180722d940b2816d173601ac5a2425b81ae35fa0edc5911d0d061661b8185186a00e45b285910bfe096c0ed865684b716842c8818504c20ebc5928c37186a096c5cd848d0c0e127c01c8b650a9609bc0f18bcb0a3e2ecc0a28c09045e24cc4ab426f830a00e45b28c3504c230dc76681db828a076a130cc37030a30d401c8b650286076a12dc03916ca061461a8c37025e076e28f8bb2830b30dc01c8b65028e14a45d9406b807a01aa0bac5470a920d6a047c225045e22f45e5408b8a9615240158d4c80d3096c3c1403b80c202c403b4039830a1a5c01c808f00d22fcc0ed8bb3020e00ec04586d704de30e2045c0b5011606f40ba8c2304c22c9409f831682eb05d40b98c371e722d1218bc535186909c61d9834684df01a45f9820703b62ecc05a810715f2009435d826f0d1900ee0348bf303b62ecc0838025007509be489832480771bfc05a853b0a5230cc61b8e93187230bc103803a8117031c0608b25168a022c02f807684c302d4045807700be3ab45a28bcb0346080c124826e83b701a45f9808f0072061434b80df0b42181c2c885ff026604c409a8c09164a0ebc61a84430cae08ac058807700be2d1479c849f097101a604781850d5a152c0ed8b25005601a411c813d1796302414781311766041c07180cf01a235fc01f8b8083b709840ed81851d5a2f2c18d8bb3020e394c117868e84c302bc57541ed84ba068a0edcead17960a3c347408f83b62ecc0c286971736023c59281ed06362fca0f6c0b101163b020edcb9b011e2c940c28697020e3b0c130808b03b63022047cb9b15f207b47568bcb04e2023c1028c3884e300e42a38549009e30e4489836317020c9461786bd06b21a9c1d983c71dd62d120f6c1ed15da098606981850d5a038c1478af683db00e401581011b562e02047cb9b01a606143568bb3020e038c7568bcb051e302404781db862e2fca047cbb3020e2e6c01280b50d1a1a940478b451dae09341278bdf0532308a047c0251766041c05a8b9b005600e406f86070c12152c2a4803d00ce007c06e8e9d186e05ac36c40399d2e00e45f9808f17be16642d18313184609841258bf3186216642c885ff0632198432885eb134a19a44d1408b8a96089411481e3179500e60c286df011e2f7c138869703da2d140ed8b2500be00e45d98077044a22f41a18bca807307b45a281db164a017c0c286df011e2f7c13880391d6e30c434b8025020e2b745e58f1703fa1a34352808b02e60c44611408b87c6022a0edc3170a9608e45e5808f17be061436f86ad18120a3c0ed82250ace01a45cd80d301c6041c575c31b1765159e2d085911eb60e9c09f814b17362ecc0698aea83db0614356803d1d5a2f2c0f68bb3020e159c01580671afe033c3db8c0915630a3c07147b78b42164411d8155074e38e22b3c08f17be061436f8ead17962c942b3868f862e30220f6c1850dbe023c5ef8bcb03da2c941a1c3431812159e11781da86872c940c286df011e2f7c1388697026605345cd8c350f6e3c220f6c1490ace07b460442719862152c05c80ad016602dc5f98b45164a2ecc0a482390ace30245e581ed844a076a047ceb718621e0c04780b9015a2fcc12d8b44811f023c14e8b8102021e0c1248af9004a1a3434786ff0d7a2c041388bf2811f1e0c124829918460a745c081ed0d7a1a9c1a18bf304b62d140c0808f07660edc0c48c2e83db0a64611829d17021e0c2cc85a316023b2c5f9826302de080c5d98bcb017a00bc6a84185804a16642d186b903da0a7414c8b0115f21e0c5c0832518462fcc7658263020206140bc8c3717363ce461880b90d120d0e1038c38864b2e042a385491d6e30e41b18c2f06b20d6c1e283c7088e30dc5a281830efd09c605c85eb04e1091e330845a83db2f7c2cc83250536308c558829b18461b9c0f68051020e04245d98c33048e065c7718c2f003230e42cb855d168a07cc05e8e6a83db0a6c61186e7004a0d0c5798c3903da071c57bcead179507b673a81f103da2d142ae8249035602841e88c2e86870d0c579c20118710d0e05280390d12244c61c432597be00e437386b9004a182430285470bfe2e04150810101a23b2c07a844706222fcc0ff8b03186e2bcc0528af7064a1a245a28c2f049a0d0c7164af395e60c4c5a2816d17652bde30486050a8e17fc05280c1064a2bdc3444af386262ecc05a81650d122e6c79c8c311dba2bca581c4470a8e152422a835b185d2c0614c8783053a096c6118b81168a06047654afd807208043444af9807200dc5ef829d17012bde6188af386be30ba489c91306c61b446174aed829230222b3c5a10b22159c71c4aeb820e038a56ec8bd044a01da564c1191afd2ac661b8aaf8cca196e32d845a94fb02a405a8b3e920b00b44824a598ad615a40764a15942a05940b38b34942b2dd40bb8b3880d700b42a5854900d6036400f47578eae287c7d289ec93c72de45c6855d170526c676a8b70925724ac61d491b9236) (ReplayFast.packedGroup 6 0x982137c06b04dd0f7e76681e287b702341378039006200f46b843d5816a02bc58e43a5965614bc5964383934230f41b78c428633042c0818b8684df2d3c2978b5084c71b6461f4261988e0232123c02700462c620fac7831b5d05fe05b8ece82b331547698c4281772e9c0348ba9038e033c03380bb16b2181c3048b7501ba04f43728baf0d562ac2046c08d0072056459c803d02fe0304018805a831f2eec2968bb882ff2edc3908e950a622eea0acc03902b2063c1a180cb1d323a5432e80310c0e12141fc817f078e0f2401e846f082a0c640af41ad878e356a0c7ce991d2a19743c280310b4216441d680c30b32168430386090a961524242817f007a019c00f818f013a04c406e86d108c20f520c7c6070c12064c0c780dc82b306b42c885ff03ea053432880d902b107d62c885ff0c9e0364626853118b106b601c8e990196181c1fc817f07920f1c2338547007203bc06583f91e46181c2ff8967087e3a642a4833b0b3216841ef84bf03ea06b41308247157a12bc56742478b32197c336845a83eb064c0fa417f81b22d520accc4d0a6e3152046c039011a056401c8f230072091c20986070a9217fc0bf84cd087d06762cc83150cc105fe2a383b31ab6067413780310b4216442a48e9506760eb409886070c120ecc2d084a502fe03742c8854b0a920e0c00f8609062636b2123c3b30ea9081659383bb165d05fe0cb83ea82b3151c1d98d5b176a0edc1dd8bb7177a152419d838d06862c5c78b86990d5e3c8c20b89670c0e17fc0bf8b59087e056472a8ef116e905fe1a1865d17722c5c0538023040a2efa046c0390a8e1524131808d176a356c19d838d02fe259c1a183c517762c5c5de8e4103062dd4368851d177105fe2a4833b1c92151c0778d5b010a16642d08bb707b63a4c2328bb916ea05fc1d2852b177505fe1c684170b42164458b83ad1e2e10dc34c8f9716b1023601c854902fe0d0c19d838d0ada2c9c053805f1e2e1a54350808d1c82091c1898c248adb3c8c1a18967010a00c42a38d5b078a15b402186070c1218142ff8dbf01ce10fc3688cfc8adb105c30385910bfe04cc0978657087e1b442b6805f01b22cc22b6c0d918b62cc45b88e5717190f8608b8ac882ff00e420983e1010a16642d086070b4618242a3859707b2310c5b3868f02961e141c68131010205242c084a5173a303415c83ef02fe29ec50882c3127d0fbe53b893d058627da0bfc02506da02b401a85690ada0fbc3a48747020204243508b83187a38c40b1817f07d63102347c5490dad165e2cc85a10c0e151c2a485ff1ab639241ed833b1d26398a1f0c0850b32168430385470a9217fc61d8d5b01de39241ed833b082e3a4c232838d170a104c5b48e131caa2ca4358869b1e2d098e01c83e104c6165a209c143028e1a3a131c4130b420d042cc808507b2168c2a38313184e098c06486a712562f8c133825113011a9e0188d5084c7309c62680850b32168c2a38bf904c6093c4bf89810ad2260a123c599048d104e353854906760e3478b86950d42390c72085990826091e16d82e3048d104e209831b06262fc2209c6a70a920cec1c68f170d2a1a8472182490d2e029c0118035010a151c2a5824f049a1b7c0fd84128dbf3c8c20b80310a8e152c1b182070d121b7c35d8dab03f62de236fc3430062244c37f803f1b7e035c36f46ff9e460d0c01886ff0cba039c6df804117ca04145bc4913825e1bfe2a3854b03f62d7236fcb5d053e2d8a353c343006a00c4598836306362c7405582070d4e36ac791841706862c4c0978b110d7704046f846a781563c8c20b834300622c546d58b1302ee3bac35286af0d761a9a354c6ed0d5105f60be831516451a9e72a80d516223b9432e8b2a8b2f15245db83431e460cec58b838d0046017c05380790d321a54350808d0d5e105c5df8205177219745ac8e5516ea0a745d4825105362ec2102c3630dd23ab45d382051e7a2dd414d829d1762165c5d443e180720f8429886a717763a5439044cd899a0cea353c5310d4e00e236ccc4f08a22e22353c5a10682166404283e107b2152435386d786761a3c2668f228d4f16842d186090262052c2c0814902860ae460c8b6d0f0a37a42a581e317a60a3c4d589c105862492347c5a10b2215241d6833a8acf19245d743eb88c214520d6c60708d630fc0d68c4e86871524799431798ae30fc22a8b8884df312c1db8c4084c3314c130844b089e2e0a130cc3d08aa2e1a045c03f01b6022a0d6cc59171218cc2288ac6833b0ee41dd8c3a80e3391c03b403980722d940388c33033a051c29d8bb2834f181c01f804308d506164998938825316842c885ff0251023e71b8aad09562b6a038c071030a11845c0808f033b17fc61c85910c9e03662a383ea80e3121401c8b6500e207d45c0808f186a30cc06c8d53025e14bc5d940d980722d9403881f51702023c61a85a10c0e16442ff843b01b22ecc094c143028a0ebc32b84b881b300e45b2807103ea2e0404781a71865023e01c8b650276051c5cd8bb304c2023a038c18500722d9401685a10c0e168c2c885470bfe036401f80d71dce06b40d58d7f173604a4611807100fe05440a78c35094a302432b82a50972284421d8e93185e0a745ef855d187103665c080d9033a2e6a0d3c52f186903660c2803916ca00b430480d90232)) (q (ReplayFast.packedGroup 6 0x5ae01a832911ba377436540f9971a2f5c1308b711842310c0b8845501e30a3c72240c5807200f401580671afe045c6cb4003807a00ac0338d7f007201a42a58239008a029430480c501e2365c04f824904ba095c0b5818901f23a74001830b17aa196c5e440f9819e00d42d086070c12151c5b980dd16ee2de45c189e302a2071c18f8e6f142212940f686e6800700d40b5854f00ce0294078809f0072365c01e802b1afe01a430386090a8e17fc0778e9d01f21134185817508b6000c5b78b5d03ea2d9a001c0671b2e029404f830b08b618242ff8607089a00d42a7824902c600f40158d7f019e01a42a38003051e077c60e8bdb181a07d6535855d15a5077e01a854f007a00ac0338d7f019e01a4025804f014a055411d8083071a077c39387190dda1ad4072841f17ce30fc0e38e6e83bf00d419b8331083e0c7c61f40038096013407186ab0d621b0c3708edf03be2e4c5f4800314d604520b5c03900ce0294078809f04ba365c0628b8d185a3a74185865b18b503c6062803d0056019c6bf80cf0072152c11c80a50b320ecc1e483c701e205ac5c681a90cca196c616416b8a9600e411c8067007a00ac6bf80cf018a0ecc1e483c701e202940fe816b03e907f603480350b32168c304854717262e445b98b9d1bba071c0d4855d0e66199415d8b9914221bb422d82df1cdd07d62a580390472019c01e802b1afe033c06283b307920f1c07886090bfe181c2268069009a029401a83290b3207f40d4866503ea116c04d8249048e1b2c46e8ddd0aba3c6a123c4db120506a60d4825d013507f601a86070c12151c06e8b7713c605442a78aab15a507d6033803d005635fc1e481b901ee06ca0f6c0350052151c0e3854f0cf6044c56940f18c1217fc303844d007201a402280a5006a00a42d1854717d22f545d18b8b1882316c0e380f1063e153c2ae8ddd12122b4c39681a90cf60aec0898a0881e3058c0b4809b04ba30aa062c0c502c605940b88e3d07922e8a062c03900ce00f40158d7f0c0e182407580dd0a9608e40678151018a01a4025804f014a00d40f6809f07660f241e380f117d22f8418f8455010b021407940f1819e012c078804f0d7a1cbc0fa851f188107d601a831f068e377422a8c5a83db152c01c823900ce00f40158d7f0c0e182407580dd00d2013412481f50d7e07b43768b931e262e420fac0cf009603c20f6c03904ba09240a780690a9608e402686bf0e2e1bb40fa81ed17923c4c5ee41f597b63c4c5e341ed854a0b92062c03900d2012c02680a517a62f9c5d081c702ca023404f82490dd603c2046c0eb0096013c01a83b307920f1c18b8c3f01e60c7c042c6bd0e5e0d1a01cc0b5016e181c3048a7d07aa2fe401e8067005635fc01c80eb010a2ffc09f815101b9021605a8a7d016e2fe404283c90a3e3002042c0b5016e2fe405283f880732dec74e8529180100d601c808d010a00d41ea834303d900d60fe8039006a3a540468f23082e1e141c680c504b62cb40fa8ba10b2216841d68247020e355c2948c571e723bc45a8816d171109865d28b551e72316a12dc0390686023401a8e9503fa14f462442478daa00e401a8f23082e031404686ad1de63a543c2838d048e395412d834304c2022c5c285331711098601c80351d2a02345cf85331741096e01c80351d2a02345968b151626147c7788b2e848f1a5c356845d00f107b6042808d016e02d45fc41ad968e3a4c5a94085810a00e401a8e950f0a0e347918417011a03140fe8b2d015e06b461f824703da2e820d6c039006a3a540428b2d0b221e142d083ad071a151c6ad81ad1d261b441d98b5118ae2e240c18e40848f023401c80351d2a02140fe8b2d015e1e1462c80c5020e00941c68f23082e0d8c1238b511e2e1a6434b86af15fa39545f3829d1711091e01c80351d2a02140fe8c59165a03147918417011a00c401e8069082a2f9c7348b8883fb14d404641f5815e07b67798e111e11031601c80351d2a1974046853516d9021601c80351d2a1974046834303da07d409e8039068600d479184171d2a023406282470a66149c5a88ba118ae3bcc74986ab0df21a8404240c5818a00e4018803d00b507d6062854b047200e41a1803103ea363402d85a10b32010c1ec8041006600fc046817f020e00e401a8e950a8e1be40fe8bcf18222d2c5c2828f02da39144078345100907f601c80351e46105c74a808d0a660d7c5e98b8917ce07f435d4247811a00e401a83431d2a14d462441f5807200d432e83431d2a02340f6cb6d0a662da205fc0bf03d900d601c803512ce3a4404641679d5a2c62077c03f04b502463108772810b059c77640358072098430385ff1e4610fc07380ef006a02341378039006200fc1a18d711b7d00d601c82611e46181c2ff843f01ce15242a5803101de00fc00f805d06760e341a1808d0a8e02144828ecd03c6024401a83831ab60fc402d4035848e02a401a83a51e2e1a6434a868d0d42042c14d829d18522f940b98eee812300fc2cc8daf03ea016c14f80cd012103be01c82611e46181c2ff843f01ce152419d83430062168c2a583db010a03bc0f18cc502723d32077c08d0a8e00e475180ef07060c647528343074a00e41a18247011a02a42a4833b071a00c42cc854b1e2e1a643468daf03ea010400f805b019a0a6404843db87b6) (q (ReplayFast.packedGroup 6 0xe462a8b6b17a23054627854f051e3a82046c6070b42129401a83290b220e9c25c8c488073152c00282390c0e00d419485ff08823a8c0ba803916da2d6c7598b7108322a2a01cc0350652107401c8c43181a2f3446e8eba807303442288038810b000c025803517722d6459c8b8f083a03440568a1501ca2edc3558ea302ea1adc7728bb480eb152c11c8607006a0ca42ff8441000604c409e8bb916b22e9c5d7841d00cf0a3c46089c6809b152c00282390006012c02686070c12011406e81310175001e3038035065217fc2208005000618242c8800717562ee45ac80ab0172034459c8bb7011601147518bb501ba114409f813d0cae00e2003c0050b42181c304814b0262160425280dd008a001c03a8b4f08a2019a03ac44701562ff40ba845117e9001e03a8067015a02ac5fc8ea3000d019e59f8b4700ce3af203ac607006a0ca42ff8441068211ac00380ab1666034401c8b4e808b00ac2a58549064900e60278035083a11f43398a90800f181c01a83290bfe11042c18bff152212bc54440058006012c01a83290c0e168c2c885ff000e02c402280851d4605d40028bf517562dec5fe84511f5a00e40a3814d16be160c12180d11cc201d44a14039806a0ca42d08591075e00e45ff4005800e029c001800500d20c6c59c4005810a011475181750006012c027804d006a023418d8bb91752246c5da831f08a20d2c7878733000a3b82046c00306362dd2022c045010b001c05980b117f2000c18d8bb6810713944274045814a0fe401a8045000e02c40538b3f01162fd418f8b7b009e181c1d983c908de30042408455082e0d1c197872d072e1ab45ff8e55085e2d7a022c31b000e02c40538003014a00d4194854716722eac01e808b00d2246c02d802f1182228a01cc3970832289a003c007164e000c58b8039008a3a4c0cd8b0f015a2ca4033cea302e9011601c8003162e019c58780ab163a0c5459785990089019e5978003162e16640cc8045955e2c8a01cc007164e010c5898003162e012c01a83290b42181c2a385490bfe00e40168147025e2cb42528b15025210ec0738e931afe2cbc1ad805d091a05ec3624039800e2c9c0ba8607006a0ca42ff8007164e00e45978e930882230c5888b13088e03440018b17009600d419485a10c1216442ff8e550d561adc0798045162a04d409983af165a195c25c84ff03d10116052817902ee2c8c587808b07a22ca405080b904ba2c7201cc007164e2c4c02586070a8e152426a8175088e11a41ac879b08b600e420b848680732c440688e550d561adc27480f2800f2c4c01a860706820c7c0038b1101a200e426a845508de01140338083161e060c1dd80848107115401a831f0096013c0528dc307660d1c39a86c101e9019e022845509aa00d418f86070c1217fc58a844d02f6021426c88fe808b115426a8035063e0d040018b170b32058c0428205161e066433284e508b500e601c8b2901722c74001831b162d00e65978039161e0294786403980062c5c055831b1639001e58980a5006a0ca42d08591000e111c22a8451165e2cac01c8b0f015a2ca4240842f075e0fea01cc44700062c5c05285a10c0e01ac033819b1652051c05c84a5163a067428b4007800e2ca40018b17028e14c4596400780062c5c01a831f1626012c0278007161e02ac58e8b31025e2c5406a817d01e61ae438e81670a9e0ac40a38333096e2cb2003c003162e00d418f8b13014a01ac58a80d5000e02141d98147006a0ca42d08591075e1de2003c06b162a00f4016816302f205ec5918b2f0792051c05082f902421462001c04f014a00d405780a90072000c75a8b0f00d22cc458d808b164e0c7c2ae80071626011458a80d502ca019c1a583dd1d4d019e0458b2708aa3c345974045806a022c593831f00d63ce45888b2f02e21154757877e800f02bc00180391d6a2cc40548b0f00d22c6c0458b270aba011401e8415000d011601a8547005e01144514007800602bc0548b0f1d6a00f4003802d1ae101162a78b18800f02bc0018b15007202a4587806916363ad4598808b164e157401e80a5006a151c03382371632153c00388a3035235fc591816901ee2422003c003015e00e40548b0f00d22c6c58c81c7006a3ad4598854f1622034c0458b270aba0c7c022804f0052151c02e829b164605a4003867f12121cd436381ab1bba0d2c08a84eb165d019e0dc8156800700e405b80350a9608e40018bcf00ce153c6264067816e152c01c823900062f3c0bf806917c6071c01e802b00ce35fc067803506521edc608804b0b46182404682b301061b7437086b1018a2e140778ab116d10316025804d014a1b92041c1c7009a02942ff8edf03ba089416282bf010634ec507408d8072000c0bf803d0056019c6bf80a50c0e182412e81a90346355406e40038152000c0468b47006a00e45aa854b04722cec2a7802b014a151c6a88b3d0aba229402d40858096013c042408d814a010c015805a8007000c045c3c70311000e2c88039000604f42ff813f0cae00d4194803d1d12181c22185a11e72127c045810d0056019c6bf80cf00d2152c11c80a90096151c23780c5076603e4046816b16ae2dbc5ad8b5d16ce153c2ae8455157d02365c48c5702e202320b5c04b009e00d420f80e50d561ac4385872502d62a5455284b5066d) (ReplayFast.packedGroup 6 0x49a09ec02f0062202c44887e1103a0cb40ec82bf05ae3362093ce5b101903e64558815112e3ebc0ec807f0fc903d6041807f099212dc336802f006222ac3f28815065a076467240f191a203be336808281c700dc6e340d3810602c431280d281bb235433b88cc81a700b401880d308121214267843c81a700b401884cf0885023e04783ae813314fc3ca4083810617bc79388d90bde0262062c27d021e3cfc6ce40b98b6e375204cc6751199023e1be83f8810b0fe41d840838bde020c16b84028107016438a85ef00d220a443b88190106021404787e9080634c426488b110923ec444f408590ee00c4042809919f610742438d02813300c420d841f090e33e2042c877005a00c464e8ca10832121c64f4083857a023c40c82bf0fd101d61a28d6c80d301a402d80750106021404c800f09aa02e40fc835b05de0f5c1be83fa817714fc34386f11b7902e6182800f09aa3d1c2d280b8810b01d40418099060a1354042408380d2016c04180bb00d2016c0078075018a35ac72d8358818b020c034805b09ca1384427408380d2016c26a8d9910ce020c26f888c810701a402d84d51b32219c041887700ea13643dc889e8177136c2728852811b187c6c0408581fa0232041c08300ea03f418284d5010a0264046c1c10369021603a84170106135424380fd08d20e1c3058750810701a402d8075010a020c00784d51b32023442484ed09ee20c44158fa91cb60d6a046c06900b601d4042808309aa366405d84e1011902ee03a806900b6003c26a837d0173396c177408389aa36644168e5b001e1354041837d05dd020e041888c816319a4055c8c70cd62342042c07500d2016c26a8d99010a02ac05884e109b621ea058c4d500d2016c03a8085001e0d6c7d480b110fa0cb4440887d109e0e3401883f7110a0f947d940b189aa3664034805b00ea0214055800f06b60e34015803109ee0ff442c8857065a187c42d83f70ad2346c6358d17072a112c6c040ab801e0d6c26a888d09ae227c7d4808d89be219a042c38d060a003c26a85db1a4a07e47a783cd0132086c6cd825e80eb01a402d84d51b3201d404287db011a02ac27087c481573e3c33487d4811b13943df408580ea01a402d8085011902861968d32810b13a426a8d99010a0e14271888d1a7213fc264840d1b32236430d80a107162122050cd9911b212a408685b7024e0504414881904fa0b0432587a51a8e0ab410687e9011f09d47ae408d80ea01a402d84d51b3202141c284e910ee348c201408589d2139c433407f85b2021203ac06900b613546cc807f00d2016c26d8074810b084c2df8ec480eb13546cc807480ff227c27487c880eb13743ec406989aa366401e804300ea01a44348d49070a01fc450830509ba1f6a034c04309aa366403a804100d21f6c1828d7b09be223a03fc041007a16942ce826680eb135403a807f010a0c140db84e510a213b408e8854810b02143e384f70f81021627d84fd10a101fe0218041007e1354237860b081a0a84182807f09ea13f442a407f8f8213c43e540758086010401e84d50bc235241c28f3704ce0c1427484db0f9501a6021803f09aa13cc27c88a11aca223a033c0c11cd901360b281030eb500e66ae8429086a1832003c5b30aa100160028d19076e3452002c3bb0772344a001c003006a0ca430386090a9617fc002800716ea052c0a1813102922e245ab844301ba2dfc20f8045166a02ac5bd8b8d04722ddc2a78eba800f00140018035065216842c8854b0bfe001c0a18151029e2eec32b8039047201345db83a70722159c4608a4e809b000c00280070286152c01c8239026e2e3c0a78baf0b2217fc0a88657177600d419488c1009a2ce450a806500ce19245c78a150a8e152c4878ae9035e096448d40678006012c0ba8189078a111c3718bbc809b152c11c80350652050c4608609026e168c0a782b9175e16442ff81510cae151c034808b123628444ec82c115d100e60028007026e000c0a1814f0c0e16840a884a5175602ac59c804501ce3ab42c885ff0cae2eec2d1823f174e1ecc4a24007800a00ac001804b009e00d419486070bfe001c098813d027e2d645dd844301a2107c07286ab0e1600e45d580ab01722ce45db803d01163ce41f08bb5177a38f418f845504e100e60018baf16b2001401a83290a9608e40338ba6800f001401580030096029401a83290c0e18242a580dd008a001c5ac8b39171e03440558a15175608e46a88ba711822ea401c8155175e0a3c07186b31dbd00e60018b59006a2eec20f8ec8800f181c30480dd000e0014015804b014a00d419485a10a9617fc0a581490b02110c252803901561204223804d0472354403a8b6d174230645e9817701e101d601a83290bfe181c2218547011e12e41c685871afe010c4d88043006a034420f8e61101230341478bcc809b00d45ca8bff16be03540bb841f1c9900e630385a10296129401a83290bfe110c2c0804500962ccc5a88b3701a2107c25c8481071a111c7308edb0359001e002802b006a0ca42d086070b4618242a585490bfe11040038239009a01d406e8085029605242c084a5057200e45a78b3316a22d0c59d841d051e20244d689c5139a007c16184b500fa01fc4984039800a001c0268075010a0524303814b0bfe152c11c8581006a0ca422080ad011a))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4c3988e1705fa3624104810d131a23f426e812d0ec6125c1b984d1146904b62da892f025a37d453483550c85078622d8aa706f22b1208dc1f9045a046c0f084cf154d078608d81f909a207e411681e1099e28d20f0ce17021a1cc410482cb05fa08142da853f03f212a4116837303fa133c2e9898c82930cb46be8e0a823708140fc84a91f0208b416587310b36385c17e82090b4a0884111810d03c6052429f81d90b6a05546c5884d14c225f408f811b08f6007c47981e109ba295c24a8763025a28941a9856283c316d40ec86290ad607820a4c2fd1336134457a847b1166105c086862314a2047c09d811b1eaa007c48887630ec213743a187b11c060ca453c8149158a145c23f862b03da31440be420583f208b44b1853f1f02256425482cb0e62385c17e8209021a248c10284d1127616cc1b981fd0b9225aa102c45b08020ffc4a88379129907f631d8f5283f712ac26e849483f30b2c69f41f592d619dc4b7409780fa086404b41ed83da0a241468ca283db32641458cde83d338d44ee86231545070e2a083450f1d06d678583930d3d046616f8e1c8127024c0e181b4812f046404b41e18c26154c31a41df8c760c0a0eec027005218842aa41cd9cee34ca09cc631068a1734275837708021d041de4005800a04e20e3c00507c106fe002870e8243001409041b7800a06fa0d6c0051b2506ae00284108353001413b41a3800a35fa0d0c0051aa10676002872a803f001400f405b800a016a0ccc6070e0200d20cbc5ef1e3d0626002892683030e8419f417f89ce18b20bec63b1bcd013606a804c805b09f401641758c5e16120b9c2dd1a5505ae16e86c882d318ec7de41678c3a3e7a0b0c4ab079502462da809082bf187c7dd413d857e04f20aac5b31bad00c606080308293103c1934089814e0222093c2f9024d05061098f82827b1884755412d8c763d7a093c2131b4503c62c7859507b103be0b98181195103763b58e790f41027e3b88d410f1102161e983cf0b4d01b63cc83d300d9020e00282811b0d01a60b280f280b30c7c1ae833280630f1c04e402f868a115a015caa70c4209f415f83e71b6d00860608e58801f0414079400d8b7e002e11e8243039a0782004c61b096637346c74005800a01a4004800b0fd5002601880088017021407780dd0055002606e800f01de02146b78359001a01a40fd802f000a002402c809f0042002c4318843117222bc2b480f10fce020c41380bb0faa3dcc444834519ce32441288d068177021c16e8c88810b0bd407740318cea00ba016c61d005900ae02c802b00620214330402f8016231c45385b10042187406e80690ff2001441b80ef00b200ac01883f907520ec425486610c1e0b6c3d4881e805b0b041534005800a037442d800b0cea218a002c00500d21fe400580690cea2002002c00b025a0504016805900d204b413c80dd071a0fdc0778009013e003c018820b1bda0d6400280bb005e021c09e815519ee0eec679402f805600bc62f8c7d045231fa05dc5bb06e2008400583e50722231c45a86370c3a0b143b2864a805b0f8c26a805900d204b413c85d506e203741c683f7005e00c40938087027a0524105815517f6334c5fb8f590f5a33c4117802f00b203741c683f719a600840168c9b05222fec0058399072e02ec32588ae82ab03bc017824f04da08a43e682fb19c1052600581418fc619d43f3413d8056319c127824d05a1049e02c8069025a09e42ea837101ba0e341fb8009013e0084005802d005600bc0188c8d18be31f4638812718fe0efc1cc8229051e0a4439f8e210fcd04b62ea837100b203741c683f7001201a404f8021001600b4015802f00620f8c0968b4d191a317c63e8c711692049c1cc828f0522320409e84d5077e1cfc3418d2f0c96083c1638826827b1e8c077412d81de021c096813d1c2a002c0a0413d801604f40a0c6750fa904f6077800b0a1e142433a888911361dc43b182fb0e8635bc3c488b8825b021c07780210016231c3e6861d025a13542878509110a224c69382c11bbe207a096c0870f9a38540774127805600c4646839718bd03e61368f5081bb02c47db80dc81eb19d433980ec804320440058675102d002e16b80ef00d20164010800b00120034007822d05ea35bc331866103f6163c2cf85dd0ca23b14301827905420c740cb8a1301ea19dc40f87bb0ff2229c15487cd0376224a07ac06900421ff43de88ab1046217c3e881bb112d03c60348059005e089413681d904f23352077c0b101b9034e1668d6713f100160028c8d191e0ed464540b18cde07aa055c3771ae627e2041c02b005e085c1638e7e80ff1a146dd406980d2020c32380b080d303c4055806900fe1f742de80d3043a0bac1658d9481a703bc016802b0016002416b84d102c2057c0e0812c8157020c06980aa81df16f40158031070213141d740d380d203d4077883d102a076416b881501a603e415f88231a76180c6f540f990e600b4017803119b2325c20e848719b501a603480f081eb020c33688aa80d3034c07a880700fe1f7c7b5881b057e21bc0ec805900d2020c016802b005e0bc416b8cd719be325c17087c31d9207040d08cac81eb0164034808301ea03e403f8f6b027a19ac453805900d21dac3b0874d0ec624bc1ff86150106189c31c853f1f5e37447dd877d051a) (ReplayFast.packedGroup 6 0x30fc18f81b5165a053c022807d0cae30640df80f716a2078c1db847907dd0aee243818e84c715ac56c4227952a15ac54b420b829a00d42a3820b0956090c090822684870d641be423f829a0c620c7c14d031d069e0d38043008200fc0a6854718b22f9c61f826307b10566021803f0c0a05340fe81a707ce05640208547108220d410584751c5508f62a382bb149629645294227868615ac51e420b8a8e28aa0a9c1a7008600fc0a980d90cea05644454153834e010c01f8547110e22a445b8a5902b105362c885ff02a619440a6859906220eb20a9c2d7029a166418783ac829b05340a98539029a051c0a68ebf04163ab411380d90a763152113c5a30b2208fc01a83290729082e0a9814d829a16442ff865105ae0536175814d0b4616440a58243117a08f4105822701b203d424e8928829b0534175c2eb063a0bd413642eb8b320bac136429f8a8e28b41f8426184c200d419485470e8a0a7c61082bb14950fc62a38a9e85a30b4425784bb1065085e60e803518b62cbc10b8bd48483168c2c882410dfa02ea1f5c3eb00690a7e01a8bc70a9e3082115c5a30b2208fc01a832918322ffc62c8bd308f20a7a113c22704562c621f0c3f91e5e015c0024395974e23043d980ba85870b0c1f08034841700d45908bc7041630820c7c18f0a6a0e521f5c419083e2daa1f3c035105e21ac196887e87cb315c624852717750f865d38baf162e085c5df43db80ae0fea1ecc55d11050eb6330826c85cb0b941ec422f875a08ba150cf670c9d065e17a819705410a061408efe874319b448b42ef85de34042f48ce885bf27bc52e82df12f10ce61d0833887af139426d8a7086a32b9426c8a848357007c0d58350835b11b402181ac87ab15bc2b889948017170400542b788920ada1e9c1d90b6a08ca03ac63100e908661f9821887a319b408d417d82fa29121e7c3e31edd091e1bb8975048e1d8c29b894a879b09b408d8a190cee28721e5cab514ba087457843538a82173c0ef41f7871215941a981f6878308341078920877f14fc6a5425184a2387a1dec3771ae625d205cc61d01710ee62b88df482eb09f40ba43a7835e0f240d9434185be0d043c04119823234dc1d3438789820e1a130c035065209820fec5ff0c12181c0fe43b1876211ec23989d28763270c23b89ca85170a2c65b8cc902f232aa10cc21907710eb629d83ac843308641d843b98432333c2928cca8343068478c43b18a6e148c66643ad8a6e32d21d5c47708e628c205bc0b7016a33d21d4c0af016e31b2145ccb1051501c602f8070859b24cc16640a9815e02a463043a785be1e7a1c3cf9b1e010e161c38384874b0afc50543a3874611ec239898e8747262c23b89868733186c30c861d138d0e5629d8c4e85fb102c17e84a0870f14b429a8cc0870b340c29d8cc2870729741f18a8086ff00d41cb839116510df61be8a9b095a28c21bec4ab096e290a1bcc0350652020416343718866121a1aec03506d20d74621435b84fa27921acc4c902410d1e01e804307ad07de0fb801e868728fc1968ad2868334dc08c433d81a602ea19dc3ad06fe0cf219bc625090d0c9e18f835d06950c96385834a837b040c0de406981aa01a218cc12109710c5e337867514c50876258821c862b13cc7b24069820601a20b5c4f302d50c360cf8faa85fb145c28d83851e010aee15d82fc861702a40578c5c860b0b1415f89f2860716ac2d780ba85fb3ae452642f187460fca177c5e70bd633b2175c30d0cc10b961c08df885a32114256889c859b24e42568956854f0a9c47884af11d50b2e2c885a1074d0b1e2c885a1075d0b0e2c885a304890aee2b8856f14910ae64dc84af13650ace47288e9057e2382158c16f02da320a11ec035047a2c745f78c03042e2f0a0ccc5ff03310a9e25684bb120d03be63a80ef195d0a7e11380ba852317142af42198a520862146c6750cee269a145cca702de32e2140c675050101b62f786630cc2163c036428986ca0cca140c677123109de63c80ef198d09d61c68f16845319bc4b7408f811e0fea105c229041501c60388efc84e312142438447082e09be3bf86671ca909b605883c084cf247433a891684c316442d083aa84bf19bc1e0425d88a23b941ee834c84b703b41f683e9144509665108a2f13f22902111c4ab0445095e2568e0e83f3083c0fc424f9bda2842126c5df0cc1091e2008dd912e908ee2598f691ac2372a07bc5a10b320f6204dc01901ee026a11cc1d91b7a36d47054237868a1e4c3a98d6c845f32ec29e8cb6844713740878f6d12e5088626a8a9c843b187c69e8f54839f073c0f141cd859a0cb40e6421b8c3e188c4ef42198a7a14ec68f4217845e082e2a780ba8057273c4a6802b14010826337811a840b36cc29d853d1a1105f60be8760817702ec4b1866f12b902ee05d8205125902ee17a86610bba24f42cc858f1ade256c4ae85ef0f4619044af856f01760c2478e894f12a60fa423b8138817724f448f88df05ba02ec6af806d1a1e17ac67742058cb2046c4b0867512b907f6306843b065200d208dc22d0236279c33b89ea83f3172434341ed89ba2a7208dc2730235078633b8a5c82373e04116811b15ca08b47c0867715c105261ff8373065a382c7d781490eea1484096c73d0735046e10281f9095208b4165811b0bee10041ff81e10f1a)) (q (ReplayFast.packedGroup 6 0xcea078c08105b20032041ca310cee28ba02dca9b0cee2a62008c0110355015e0088082808700440c4403f802206da01ec0111dd1005e00881a8802b004402d40138b660662008c011002603d47d388d28027004433b8fa7007d00461ed8011002607ac4674013802219bc33b88d6802300440098fb70cee2182009cfb710b9004600a80110bde005a008c0130baa021c00888210c7a083c273803d007f03d4465403d9f4e20e42fd88a880230044043803d07d20bd464140178ff619dc3ff4015802a00441b58043007a005c45b87cf05f60c240d38c77110e225429e853b0271005e33b87d305f60c242428204802b07043e786770fa5004e18081c68023004416d81c6802317bc0088013002a19c43fd401580260044308867106d6005401f88b71042173c16e87cf1eee065c3d183091d0a204c44a827b09aa221c42e82c10241004e0768675002317bc02b801101da209400980f71005004e16e80f710ca076c3eb401180ae17bc0098011002a005c0788677055220841a3851105ba1f3a078c043007a1fbc40180f1068e1774282850b0a22353c26a81b50fea1fcc3f887f7043e1fb20edc511068d015e1ba805701da234c07bc2db1f4e3e4479386631082226443a82211159015e16d836b00ae076c2a086290cee232c69485bf1e86198c4388a130952204c26a80f71129076e33b88b680af17bc02b82790cee0b6c46587fb05ba1f3c0e082d70639071e13f8dac836b010c01e82e50a29069e0e0811d1f29068e50b89e5057e25a2090c20f024105062c98141135e03d44f481a311ca27746a789cb1ac627ac0d384c909a2275c4db810f043a034c1d88a29137d069e07a89e90b2637020d1c1a713ae06d40d141bf89a23d0a0dac0f513d2069c4eb83731f4e26da0d3c0f513d2164c6a789cb0992140c08e82a10946274c4ee8381137e1a2c4db41a38346385417f89ea834703d44f485931a9e272c25583ff09aa124c3b0878705fe27ac287851113a60ec44df80751f4627820ccc3ff06e63782005c4c7010239740054141859202c47a289ea824f19042ef82f9024e084c0a0806b1b3103be13b82b101dd063e1ee80688317040c7194185878a379208fc287023e376a0b9c76b0ec21d347d7828f02bd05662db83990c95054e23b80ec829f0afc11c414d821e13cc1bb849a824318c409041498992133c058813308fe0eac33b8a611462290c1fe84d7149a3edc1f9825b1446347c14885151f4629520a2c389008607da099ca390cee28da071c4f306ee175404385f5041e0b74087817302d61c443898791016a1bec3a186cf080e095418a8dfd031607fc1af810301c504a6106827d057e088a090c3450a8218f420083770f26158436d873f04a215f207bc27d02f9039e13e878a81b3036452c899d0ae2267a06cc99907aa265a063cab5143202144f3408f9efe06ca045c0870df61d0c6fe85eb04a50216087861b04fa0b0432580090f4a162c6ac407d8b5a16ec4b54071841e1e2c2fc81de80db03046e14003800601b2035c003010901160018e508073000c01c4041800610aa01acaff068a2b3a00fc4ab003d00ce0538070803f187c0a4400586c20972001c5ff0b22168401a8329029a000c00f8033090e06640028145025e050c32b8d53075e0b42019c01f0006053401a83290b4218142c885ff03fa069c01986570b02051409983af07d6354c0ac84ad10d900ce0a9801f829a007c0ed8032803f000c00f814d006a0ca42c880cb011e121c0a18198806705340908005000600d4194854b059612e40cc814502863b340df837f030a078c15c830504c1007e00f8605029a07f400283eb053e14b462a401f829a048430281fd000a000c01a8329025100160a68c59029a076c06c4003829a00d419485470a960014020804300062eec48d8bbf114a17f40f182d5117612ec1bc8834800714d400281a70006111c242400380860d7401f8003008200cc0a6803500522e245f38c3f18b2040c100831f0aba0c943404005829a00d4194818f000a161c0d18f150332121a002c54b003e01ac00283df0585001601a8045003e01ac58b8397031e053406380f7033206d42428447082e0f8400283b301160cbc5da406b803e06d40a68121008a031c07b8199006a16442ff851f00d60e5c1138b2f0cae3cc4002406b808a147c00f81b5018e03dc0a6819901ce04840c785910a9617fc03e8657037e057476682cd0572071c03581e3042e0c1477182a7168605b45bf407d829a06642428447082e00d41f0800507660f24045832f1881007e0c7814d008a031c07b8199036a1214223854b0a92039c00f8121082e16442ff8e8b029e01f41d98657037e0b3411382b904160c1428f8bae844f151c25d84ad15c6098c56d420b8bfe05342c88657006a0cbc15c8305181a3a4c60e41b5808a031c0da837f047906d62a58549029a011406380f70332039c00f8121006a16442ff814f00fa195c0df82cd0a6a2edc5d78391060a0ae207bc14d0a8e08fc10584b7095a090c0908226818f011429a8bbe808b053401a8329008a0b2c16380c700b501160a682bb0332152c2a480451b3603dc073814f003e08ac03e81e281ef053462c8ead029a00d419484790481011601a814d031e0aec0cc8c5906d2105c19485910a9615242ff8c4901ce007c02e83e51d26) (q (ReplayFast.packedGroup 6 0x4c003806b003e02141b9875d0a9e07542a6802704fa0894310853f0c76100407b8693096a02dc22984990f5a0c8408881130e7619f41cd839d0d3202cc76041898d321c6c33e8321076a15641a641558026001c00f806b010a188404ac4b101510216006827d0c4214fc51a83ff1a8e153c2a681d30912298c25e82c1010a192c47987ab0e9a108404a858b06ee0ab451284910ed228d453184bd1476143419f84d31a39025613e863b07fe1a4c24484bd0582192c3d580850eba34b400482b714760254343855702a9025651d810d09aa11c4479820f012a25f20aaca5706aa1364512409583a203f46a280950359037633f8ec6816f12d41608158803f004c03580b70b66037400f80f7825a2ae206ec01304fa188425a82c11cce056205bc27d0c42122451a800d14c616c425e82c11cce192a035c0070026188429f863b00d600ac1ff80b71096211c49d89f50b6a076413e82bf041a03dc0c48dbd046208cc103817d01ba01e40708699052a04f437487070e0604444978d470d2615543ce832b0cfa0724125815483130afc13e816183b218840b0417d841a0afc13e81d90b6a18843468699027e08cc0b0c2930de505562ad81f2827f037403c40f78ae6297206ec2bf00c20dec07b40b780d600ac0098621027e0372035c0130c42122405b811b059212b426980dd03b204fc55c82c519ba078c0e78e71056a043403580b8827f0764093c5b3003d0376256894d015302a42928160816f004c51a893b03b2046c53182c509660b2408d848909a633740f181cf1ce20ad4086806b0475001e00380dd002602dc3b68df51276003418b40b7800e28d406e8013016e27d40788a630966049c139893a816f02dc1bb8a25146a0ffc310853f0c7609f43498a610c5218ac52b8355147502de51a83ff0b56188429f863b14c202dc4fa827d03f21a4c4be86291cb6295a05bc0f10ce2298a003c0dd002618841b980b709620fb400340b7816e037606e8ab4825b03c4006802a81bb037452e41279f1a16e206ec3ff002618841b984b101ba0234290800682430ffc258832d02be04242104013939e04844dd821b09621e9c29280128243148c4e78161137503de1ff820d04fa04f415687110e2624bc3428d33083e1262078c20901ed03ae30a86170c26271a073c2f901b30b5c6fb40758ef61e22026c3fd0a8218c411b400d801a19bc08d804c80d7137447e88f302aa2442026c00d0cee01ac02680750b7e284c572407580d601340068d2900ea02de33b8ab680eb3d0c26884a900ea01ac026800d1a5238a453083ed00e302a457a406b9e8634a400684d1099201ac02d80830c760dcc0388075028209f455185ef131617241078db10e221d8c3c5877111f60c2454740758cee0032038c67713fd01ae006867709921344006814100d6290c0a4883b107e27c42f78a29061225ec51188ef03762932035c623099212a400683ed00e2281c1b98a0d153a01ac26a824e80e3188c26484a91a52003431e807115ae17bc4c985c9041e172c5388e85145239f2038c3ed0b5a02a405b85ef00ea172403840b78ee227e45618a2914e901c610787630ece0d4c6d28ae700e23e8c48640a982c2148c009409f8a7e0cb4096869080eb0dcc4cc800701a6004c06c898506aa0e8a035c569000d0136337800c806708540e58244801b0034073830901ce00340358e85006601347bb8a41157629bc3458ad480d734a4078404d89120034694847f01da00cc23d80e71bbe0fcc0268259026628847d1876109ae294c3c38074809b03b40268a6d09ae087c539404d895611ec06984d907c631144ed8a0b158209f4315817c806700340738d291f460bec7428f771f4e016c5548f7314ca020c04f8a8c801b0a0c006803305562b8426b8acc80673d0c268800d033234a46fd847f01ce0a0c17682f301da070416c85bf044a18fc09383b305ee0624090804d006601ac79881a5045d01ae08180eb02c606bc09d813f015206f436986b704ca3b2c639403382c632dc09f81a518c600cc63d404d81d604340d783a700d601346648cc1054a065a026c04d075208d405b4121824237fc0d3866d1569069e6cf87610f0e11643368acc833302c452e418982c6333c6828d1105be06240d98cbd01d60a944fe8a0308b2373c5024189827604fc6528c6f078600cc3698c950d6e0c347658cb2824f0fcc2898d1f0cda0e0a006cf43024e04fc16c80170019049e0738d2905063d0c07e82f301da070426881b309aa04843368ab514ba11ec3d38af081cf0b6469880e71a5216fc0938a1300b5049e07382d90b7e06241168283024e281452089910c7a2b541078e7d1f6a28a42e185cb14dd062607680e7050604863368ae081cf039c076847b031206fc09088ed0f46242c26a87a6824303b407382d9024206240df81990c2a11ec25583ff0b7e13740878e250ec21d9c6d2812705ea35bc0d3827d136a1e9c4ed41a78c7617643c5899c833311ec47389ef09ba1e9c505418985b234c407380ed024234a40c481978cda28620c4c3a108f619b408783ca824303b4090810d0c89048607380b108f634a416c8d31059e0c041e540f783d6046a073cd2901da039c1e889fc81cf34a447c8f4309a2020c07682d90b7e19b412b8ab50ece049c6d2898901ce2722078ce8501e2397404084d10b7e) (ReplayFast.packedGroup 6 0x2d840288045009d01460148719004e2eb4024871d0daa00040de8b7c809f062c5cb404b80521c640138bad00921c7c35b80011d962df2024c00116fa00dc00c816502da05bc5cb8b41180a02fc5f680b500aa07fc14c8bd8808f11441934045815e04dc58f402d8a5e305a013c03f0e461a6438c802900022df401b80190082303c01380a5019202f4061805517da2d0458f802d040601ec5ec8bc5044a3a0a013c041181e00fc38f870b005200045be85430a8206746058e5f064e0d2460d844707660edc013851b168217bc6bc40418196005201fc369183d009e0008b7d006e15142a1819103362e5c5a080d5004d00e60a38c16804f01940374001853a2f6401680011826009c1b78c1e804f15142a0829d17b207c429f86ef0ebe00046098c1f0c6615e200dc367003500862978bac8037150c29f841d0665000600d802d0a8a150414e8bd903e21bbc39a85430002111c23084631836302c782834f181e0ecc1dd8ef9168100062418b0d0072009c5d6841700422d842a285410a7e301c14e800117b200fc0f886e70d5a1c747a58059019e39cc605400182c6009c5d6841700422d842a285430a8214fc14d829d180a2f6401f81f10dce1ba4356871d0d4a3bcc7a58333172e0004027819f1dde2d0201fc1ff17da010c019c53d181d009e60f841700422d8401f8c07004e1c7c38c86b500821c2c5cb80330c99010600c8e4e807f2c3401cc431084e0112019c5430a82111c2318c0b06c60d2a016c201183d009e2a1853f066a0a241c68f35181d0086586802080332c3400c8bad020e042c0818b6118262df4010c2970071006602580510a8a150400c8c13021204145b08b7d025e035c14b829d172e2f640f886e70d2e2c340a38143182e2c7c0308ef7180e010407440198092011c02885450a86150400c8b7d02022d840138bd903e21b9c0978020804f00fc00c8b7d02022d840258049008e15142a1853f053230140a3812f0286305c5cb8b1f02f20354030806f0cfe1a543638ef700f2045460384b1086623da010cb9701aa19ec0308143163d007e0978b968033012c02885450a8200640b1818d032a064c5cb8c051682019414e8bd903e21aa477740198092011c02885450a86150400c8b410042033c06d8b9700ca19ec373801e8043014c02885450a86150407f8e73088e302c1a587330dda007e0f8801a8033014c02885430a8202f400c80ff1ce6111c605834b0e661bb400f801b853a2f6200cc05300a215142a185410036006407d809b013a09241d9829d17b207bc377873506920684605401f8a8a15040f8401d88363952009c2dd06ee13cc08786790bee17b42f885f90b11004631d80aa80130f34009800913ce3e9c4f6867102810026004801f04fa00444b5801d161212cc0b3401d801200444b582bf0996007c00984d105ae15fa008c0090546007c10d8013071a00443ab801d0cea25c200ec27d0252058400e8d470f3a08340ec85ab07a603e4118813f0d3a1c5c173401d841a07642d5827d0eda1bc43818db903ba37d4118829511b615cc2ba80e102f900467d380128013004c006801f0a7e18ec0358027001227b4584827d0b5638144d484ab002205a4543801d021a008438986851c4a3a6c26a8ad105e603f404980148043003470289a9041e070416989ed04fa0abc16d8017802e0c7200ec00d03820b4c040853f02ae037c00e850d15a2369c585401d8102070416982f3011d004600f800d0956070416980131c0a27b413e80810b820ffc10d87110e9e1d8c4fc8a87012e00440ab80df1aba386c212842315a20ca4238850d1cf63cec01081b08023025c00682d3021a045c74d8e9f092a2b4416d84d506aa03f4008801d0066015a004c705003e12cc2d8801300d6009c040821b0a7e09f4160864b0f5a1eac3d2874d1a8e002408686751c0a0b4c0e089a502ae05a401680df1aba2a0416d8e1b030e2b32004cf63001101ae00682a3003e004c03b8e0500d501de00f8b090b6212cc063406b821e00341ff867513da26a413e878b0e261a140fd4027801a099a00fc0f7156a19c455b4013800e007c0138a00800f018c069806b00ee047c006806309620ffc003801304fe376c08681231eaa021454381450ba22c2203bc06b001a018c00f8a1f00ee1d3c497873b1542286203bc06300260ffc258806b001a007c50f80850ed60cb43108425084202cc39c873b0e521eb403b8e0a816712c419685b306e614841cd4085865a18843b187610d0a24bc3a687af1c16109403bc28f02b1018e00f89f5004f09cc035401f80d6001c00986210912007c2a680850f4a009c51a800d14c612f4160864a804f02143d2874b0e6e001c00f854f0026075c2a6802704fa01ac112862106e602dc07b83ff096238040af812108420e6c059828f06de02e434486971d8201dc0318f608173003446d4085800e007c2a7801303aa1534013806b044a1d74042837302aa21e40c480f7096a0b0405b80b91a421eb40888113080a06620c4c15510f2004c003806b003e02146a3854f03aa1534013827d044a188429f863b032e06243498405080e123c24580f706e609f416080b7055a1eb410881998e7619f41cd839d0d3202cc03b418990f20dcc3ae85f301ee12d405b84990f5a0444089873b07360e741b680b303123b020cbc15510f2)))) (q (q (ReplayFast.packedGroup 6 0x6416b80f1001a03b400e8029063607140e0802d19d617ac1fd8cfe805b3df4159893712aa25240f680ba80530df40148f7d126e2554015c949015202ea014c653066e0e12013c1d9063a334416d85e9117d006679380f113fe283430f8fa713e2000404a8a06800303c40768019000227ec7bc866f14390006000801981da19bc16b84c91e4a3c9c078800d0032003c57a802b039a25ba00ccfa714c2003e17a8f9080033e9c0008a231ef202c4530400181da003400089411ef208a2000ca130b2a132416b86530c0212940868f2504fa16a4076863d041a3df400082ad0cde1c446d2892f0dea003c2c680191a660e3c1e9401994ea3de457a400f85ae132479280ed0b92178c2f28df5001e039c4cc40118c7a0c0c1be8011144629c4533894114ea0dcc1068a9d013e135401385c30cbd00461be83030b8e00a40088955067a2522008c63d041a00442e3863d1546016c29f8d8500321a143378a8f04ae2adc18488fa8023171c1df8ad7002215042f68ae70cde3efc038402986fa290c0418937149a13641bb807f1489009e1eb835080132b840048af0804b275447184ef09e6274451489bc8047008c53784d714d9008e26f84d9157500866ce86cd12e5001e20b8006803f13440a4400385ea000a00ec0eb03d1006e26c8246803318ec1de40038c82000a00acadf142e05ac53f400f84da00346988f27002a0504076866f079a07d45308af5001e2ada00ac6770cda279c57883cd12d6297455a800f841a053a002c28d1be50006019801f16c200546098025000a00fc5d6801b182e106c0008b1f0262010c5cb4001802a304c00f8b610036305c20d8033000a00fc5d680cb001e00940008b7d01a2008c01b80190a8a150c2a0801d01ba1aac02e805f0e162d0401880410139006e019801b180e001401f8bad073e032c1fa83b3002a304c012800116fa007c5b080d1004600dc2a285430a82052c58f802118160d3c396867b00c204d45cb402180660f140148c1a801f058c002c00116fa007c5b080d1002a304c012800f0d72006c60380330a8200841d9800518160f1460d80291d1a2c7a010c5430a8a00045be801f16c2034401180370cf61ab400a8c130036301c0198439163e007402f8c1716820e7c7974015806600845a080c1002900860168c0b00422c7c0008b7d003e2d840688023006e15142a1805f0cf61cb401c83b3004e307a01cc5430a8a00045be801f16c20344011803700422c7c02f867b0d723b2c019800116fa008c00f8b6101a2008458f80370a86151402f867d0d3200fc5d682750ef100b60108b1f00022df400f8b6101a2008c019801b180e00dc2a2854306463bd460d802906ae111c0168b4100be060c6d4402d8072006c603832300422c7c0198ef5183600a41ab8447085a305c0008b7d01820fd41c6802d02c605ec0368b968073008458f80330036301c1918ef5183600a40578755175900b600f8b6100022df43bf86b90a3e1a5c5d68f091e422e5a014c00116fa007c5b080d1004600cc01b83b3078e2d04053805f030600a2013c5430a820d8c1a440218066006c7468c06803f007c00d8371180d007e019801b180e00045be8c13004a008458f801f182e3b646058361004e051c39a8bad0d8201a4024402180420094019801b180e00045be8339028604dc6058bad172e0d840c78026803f14bc00f8bac8043006c6038437182e00840168b1f003f007c0128023006600045be80370a8a150c06a80610cf61ae4007817b02ee306c77d8b40805b006c6038437182e14bc0a18bac804b111c019801b180e000401e8b7c804700cc00d8c07004a008c5b08b1f02862eb401c8c13007610dc016403d889e114460d8185181500ee00d8c070066008c0c08b1e807310cc0c04033807200cc5d64039981e00ec5cb803d163e008c0308039168202f400a403980022df406a81770071010e0008b7d006e00642a280d5004a150c06e806516820394355870b00ba15041378edb02c6306c32a8f1100830ecc1a78c0a807704d46078531182d00e6056801b180e00045be8037003215142a1867b00521ae41d983b701e6302c2238de4805315142a18284804f150c2a084510695006e2a1853f004e00e4609836700360cc45b080450072304c29f8543004e0d9c1998419182e006c5b0800116fa150409d8b9701aa051c5d6803f007600a4605403b9dca0f7402340298082009c01c8c1300362d842a1853f06ce0cc41c683330832305c0a38bad007e00045be813b172e035401480370032151403382f116820fd458f830b00ca033433d806f17da1a8c3448695007609ac0444041804e00e4609801b16c2150c29f836706620e341998419182e051c5d6803f00022df409d8b9701aa15041d980051816019c1e28b411836113c71d40398086303c01c8041175900e60218c0f007200fe000803f16f900e601c8b61000209c45be404380722d8401385430a7e0d941448331083e0e4c60b8b1f029614f45d64039804e00a42a1853f183e0da41988039175a01140008b7d006e00642a0853f00862fb410380b500aa1d7c2f48576807314fc2a18027183e0da41988143163e0e5c01c404982762e5a022cc0f07260e4458f8151182d00fe0b2816d02e22e5c5a08f391835009e01f8027175a1c7c35b8719005200045be80490096) (ReplayFast.packedGroup 5 0x1c5774023800e29fa010c0071345007e0038b08803b001c50b401b800e2b7a00cc00715f5004e00388c88023001c52d400d800e2aca005c4010c5615043ac802e800319d433b80010016286c7c280108017002c008867700021724009400b802219dc000800b1d0a0c2417d8a83159e12146b783e915fe00d40e0800d15c614247a08218801b18c400d852d0271002e31e80110cee000448c80190f463ed42f784d50bba175c4d38a8315fe083c0068ae30a022b3c01a81c302fe297c4b682d30015006616e80138bde269a008c6770002097a007c10f02e9003600687110ec60532006c20f011500261368007800219b40008677001e001c08d80010022389c50c82d713ce00344b582bf041a09f455a800915e2132c26480a10eda1ddc6a386f70e120ab41e980730529004600780070236000450c89e7001a0b5c267861704fa25ac03e8af10996083415f801315c20e1c008810d01be04f2009c9e712d60afc26584ad0af50046312840b070e110c0868329055a3e1c2aa400f9e4e001c007800d023600040098677095a0dcc008847b003200747ba87a6802327f44e4894711f20044062401d891211ec1ff80190f4e049c046802503b2259200cc9db0176282c094890a8027001c00782d7001a0e3408d80011d0a0c2417d81c107e611fc3318cbf09aa19dc6fd80110f4e276c1d280ba802327f44e482bf128d003e0068f27001e001c08d800105ea3ed42f78f910b86177402d8677140a0f04537863d0b95003e0078001099219dc56a400f85ea0362003c0071f4e000433b8a4a800f046c0038fa7000219dc4f740079f4e003c0088a5d001a003c008893b148e0b5c000801311e607040318571001a24ec26789bb04fa001c15f810d02b60242009c10f000e26ea008cfa71e4e020c000847b00263a141848fa3002204cc5298a411bfe2884011870c80273e9c0068e7d145217bc0088935148223b451089790b6a004a008c6770001003e00780011f4e0782003c27d0772083415f8f88800303b400682d7005a07940a0801900023c9c7d3800700b6290c4aa8ad7041a0afc01382690471001e7938fa70cde0044003812c802300640a0801d057e0834008827d005200047938fa706fa3a145148031003e0dcc010401180320004793800d1f4e096c0084007800e2bd200ecf27003a00047d3837d001a00ac49b403191de23ec486837307da034c6f18a9d11ea2404514812a805b0064793800d005a00cc018894880673e9c006800100320704016803301e2050415982bf126e255426e8172806702ec018c2bf028100b616b80ed06363e9c79a82ee805300047938fa706fa)) (q (ReplayFast.packedGroup 4 0x4400684e90051004600480071452003400385011b320084014840d0046021c1c5812507e600d4051400f9452008a006c007023a141c005c1eb003d001e00480071cfa3e1400e800700363a14011802705ea18ec076802b0066185c0058030800f0bd400681e7004e28cc011800f0a12399400c80071e820042007c03f00420bd451980230052009c0a98f85002e0072006c027001e007c17a802b01da054c30b8fb71f6a1e8c01880230b3a13547c2801d0c7a00cc005804d003600347bb8f03088a09fc00e82f5004e28cc0118153007e00840148017890a00ea007c02709c2009c317803f0042003c0158d89003a0d0415e803903820bcc00b400f8086007401f802100520b8c013862f0cb200ac13e800f0232006c086803d005600a401f8021004e010c00e862f04fa388c3da8639001a0ff404c802480870ba413f844512ed01061f486650bbe00840438c8705ba3e1400e4005890a0c4c00280379e0e0022002c1c1007e0c4c0dc80010012001407a80371ef63e1400a403f8bde002201ec4c305f900ee1d98249190a1dbc6e98d790515001e03a84a6800b001c0024015800e005201cc007034500de0038280806b001c1e74033800e0d6a018c0070f2d00be0038f98805b001c462402b800e2792014c0071229009e0038aca804b) (q (ReplayFast.packedGroup 3 0x2c00e802900060b8416e8017003d000e01480030012001c783802300160074006801b088e00b412680e30041000e00180290022001c00280150032002478380231cba009c0208d0c804f001c0048f070046118422f80ef0a7a31da00cc007003200dc0114019802a001415e80030766371471e81571d7e057200ac005057a0c72002c005000700a4005801d001a006c0038447005a07ac00f8f07049a008c010801501c606e429d82bd063a000c642400b9f0a002a00bc5ef00410046006801b002200a401784d9003e3a140114011801a006c00384f309ea003c00f400d802e007c008800d0052001c273800e802f) (ReplayFast.packedGroup 1 0x203d401280050052002c00e800d0036001c01680130162007c00180210376003a001c3070005001617980038006001c7b980088007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20079 : (runProg 6 (evenMask 217) (s20079,get4 s20079 0) p20079).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h48 h64 h78 h91 h92 h96 h100 h112 h114 h120 h123
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u116 := (R (R (R (R (R Z2718 u84 84) u100 100) u114 114) u120 120) u124 124)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s20079 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4246,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),Z5550,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u57 Z2095 57),Z6482,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z274 78),Z4602,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5749 u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z6995,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,Z3327⟩,⟨⟨(R u4 Z548 4),(R Z5026 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1592 91),(R Z5867 u124 124),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2439,(R Z7757 u116 116),Z2439,Z2439⟩,Z3550⟩,⟨⟨Z722,Z5263,Z722,Z722⟩,⟨(R u117 Z1905 117),Z6202,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2724 53),Z3800⟩⟩,⟨⟨⟨Z35,(R Z4408 u120 120),Z35,Z35⟩,⟨(R u117 Z1067 117),(R Z5659 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2157,(R Z6562 u116 116),Z2157,Z2157⟩,(R u57 Z2955 57)⟩,⟨⟨Z332,Z4648,Z332,Z332⟩,⟨(R (R u91 Z1393 91) u123 123),(R (R Z5775 u114 114) u120 120),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2344,Z7133,Z2344,Z2344⟩,Z3382⟩,⟨⟨(R u78 Z632 78),(R Z5069 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1680,Z5990,Z1680,Z1680⟩,(R u48 Z2459 48),Z3633⟩,⟨⟨Z744,(R (R Z5307 u120 120) u124 124),Z744,Z744⟩,⟨Z1963,Z6278,Z1963,Z1963⟩,(R u117 Z2747 117),Z3866⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4504 u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1125,(R Z5683 u120 120),Z1125,Z1125⟩,⟨Z2186,Z6642,Z2186,Z2186⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z367 68),(R (R Z4711 u120 120) u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1507,(R (R Z5803 u114 114) u120 120),Z1507,Z1507⟩,⟨Z2380,Z7448,Z2380,Z2380⟩,Z3430⟩,⟨⟨(R u78 Z688 78),(R Z5145 u124 124),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1765,Z6061,Z1765,Z1765⟩,(R u57 (R u53 Z2518 53) 57),Z3683⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z5371 u90 90),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z2002,Z6350,Z2002,Z2002⟩,(R u117 Z2789 117),Z4080⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4544 u124 124),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1177,(R Z5706 u124 124),Z1177,Z1177⟩,⟨Z2222,Z6726,Z2222,Z2222⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z456,(R Z4918 u124 124),Z456,Z456⟩,⟨Z1569,(R Z5834 u120 120),Z1569,Z1569⟩,⟨(R u48 Z2407 48),Z7533,(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3493⟩,⟨⟨(R u78 Z704 78),(R Z5181 u114 114),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u4 Z1827 4),Z6129,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2639,Z3737⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5409 u90 90) u124 124),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2030,Z6422,Z2030,Z2030⟩,(R u117 Z2848 117),Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4276 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5572 u114 114),Z1023,Z1023⟩,⟨(R u121 Z2112 121),Z6538,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2943 121)⟩,⟨⟨Z302,Z4614,Z302,Z302⟩,⟨Z1293,Z5753,Z1293,Z1293⟩,⟨Z2295,(R Z7007 u116 116),Z2295,Z2295⟩,Z3351⟩,⟨⟨(R u4 Z561 4),(R Z5042 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1598 91),(R Z5871 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2443,Z7782,Z2443,Z2443⟩,Z3570⟩,⟨⟨Z730,(R Z5273 u120 120),Z730,Z730⟩,⟨(R u117 Z1914 117),Z6218,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2732 53),Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4418,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1088,Z5664,Z1088,Z1088⟩,⟨Z2166,Z6582,Z2166,Z2166⟩,(R u57 Z3001 57)⟩,⟨⟨(R u4 Z339 4),(R (R Z4680 u114 114) u120 120),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1470,(R Z5779 u120 120),Z1470,Z1470⟩,⟨Z2348,Z7196,Z2348,Z2348⟩,Z3388⟩,⟨⟨Z639,(R Z5086 u90 90),Z639,Z639⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,(R u64 (R u48 Z2464 48) 64),Z3641⟩,⟨⟨Z748,Z5312,Z748,Z748⟩,⟨Z1972,Z6298,Z1972,Z1972⟩,Z2753,Z3875⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4510,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1129,(R Z5693 u114 114),Z1129,Z1129⟩,⟨Z2190,Z6658,Z2190,Z2190⟩,(R u64 Z3174 64)⟩,⟨⟨(R u68 Z377 68),(R Z4715 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z5811 u120 120) u124 124),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R u78 Z2384 78),Z7456,(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3462⟩,⟨⟨(R u78 Z692 78),(R Z5154 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1788,Z6077,Z1788,Z1788⟩,(R u121 (R u117 Z2550 117) 121),Z3691⟩,⟨⟨Z833,(R (R Z5378 u90 90) u120 120),Z833,Z833⟩,⟨Z2012,Z6366,Z2012,Z2012⟩,(R u53 Z2810 53),Z4090⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4552,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,Z5716,Z1182,Z1182⟩,⟨(R Z2238 u123 123),Z6850,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u64 (R u48 Z3267 48) 64)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4976 u124 124),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5855 u114 114),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R u48 Z2411 48),Z7646,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3501⟩,⟨⟨Z708,(R Z5188 u120 120),Z708,Z708⟩,⟨(R u4 Z1834 4),Z6146,(R u4 Z1834 4),(R u4 Z1834 4)⟩,Z2667,Z3756⟩,⟨⟨Z924,(R (R Z5415 u90 90) u124 124),Z924,Z924⟩,⟨(R u48 Z2038 48),Z6438,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u64 Z2877 64),Z4186⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4298 u90 90) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R Z5577 u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2125 121),Z6546,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z310,(R Z4626 u114 114),Z310,Z310⟩,⟨Z1308,Z5759,Z1308,Z1308⟩,⟨Z2310,(R Z7020 u116 116),Z2310,Z2310⟩,Z3357⟩,⟨⟨Z618,(R Z5046 u114 114),Z618,Z618⟩,⟨(R u96 (R u92 Z1637 92) 96),Z5958,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2447,Z7788,Z2447,Z2447⟩,Z3594⟩,⟨⟨Z735,(R Z5288 u120 120),Z735,Z735⟩,⟨Z1935,Z6238,Z1935,Z1935⟩,(R u117 Z2738 117),Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4482,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R Z5669 u124 124),Z1098,Z1098⟩,⟨Z2176,Z6606,Z2176,Z2176⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z346 4),(R Z4690 u114 114),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1479,(R (R Z5783 u120 120) u124 124),Z1479,Z1479⟩,⟨Z2353,Z7260,Z2353,Z2353⟩,Z3417⟩,⟨⟨(R u78 Z680 78),Z5128,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1735,(R Z6022 u116 116),Z1735,Z1735⟩,(R u64 (R u48 Z2468 48) 64),Z3647⟩,⟨⟨Z753,(R Z5339 u90 90),Z753,Z753⟩,⟨Z1976,Z6314,Z1976,Z1976⟩,(R u53 Z2758 53),Z3881⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4520,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1146,(R Z5697 u114 114),Z1146,Z1146⟩,⟨Z2198,Z6677,Z2198,Z2198⟩,(R Z3206 u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4722 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u78 Z1536 78),Z5816,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u78 Z2394 78),Z7502,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3467⟩,⟨⟨(R u78 Z696 78),Z5164,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1802,Z6086,Z1802,Z1802⟩,Z2581,Z3713⟩,⟨⟨Z859,(R (R Z5386 u90 90) u120 120),Z859,Z859⟩,⟨Z2021,Z6382,Z2021,Z2021⟩,(R u53 Z2820 53),(R Z4110 u124 124)⟩⟩,⟨⟨⟨Z225,(R Z4576 u120 120),Z225,Z225⟩,⟨(R Z1207 u32 32),(R Z5729 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2242,Z6895,Z2242,Z2242⟩,(R u64 Z3275 64)⟩,⟨⟨(R Z514 u27 27),Z5000,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R (R Z5859 u114 114) u120 120),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2415,Z7661,Z2415,Z2415⟩,Z3527⟩,⟨⟨Z712,Z5192,Z712,Z712⟩,⟨(R u53 Z1874 53),(R Z6162 u116 116),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2677,Z3778⟩,⟨⟨(R Z941 u27 27),(R Z5529 u124 124),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2060,Z6458,Z2060,Z2060⟩,(R u57 Z2920 57),Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4310 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1059 117),(R Z5583 u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2147,Z6554,Z2147,Z2147⟩,(R u57 Z2951 57)⟩,⟨⟨Z327,(R Z4640 u124 124),Z327,Z327⟩,⟨(R u92 (R u91 Z1372 91) 92),(R Z5764 u120 120),(R u92 (R u91 Z1372 91) 92),(R u92 (R u91 Z1372 91) 92)⟩,⟨Z2320,Z7092,Z2320,Z2320⟩,Z3375⟩,⟨⟨(R u78 Z627 78),(R Z5054 u124 124),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u96 (R u92 Z1644 92) 96),Z5974,(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨(R Z2451 u112 112),Z7805,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3613⟩,⟨⟨Z739,(R (R Z5300 u114 114) u124 124),Z739,Z739⟩,⟨Z1943,Z6258,Z1943,Z1943⟩,(R u117 Z2742 117),Z3840⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4500 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1114,(R Z5677 u124 124),Z1114,Z1114⟩,⟨Z2182,(R Z6622 u116 116),Z2182,Z2182⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z353 4),Z4702,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1498,Z5788,Z1498,Z1498⟩,⟨(R u48 Z2360 48),Z7365,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3424⟩,⟨⟨(R u78 Z684 78),Z5136,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1760 u100 100),Z6042,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u48 Z2472 48),Z3674⟩,⟨⟨Z758,(R Z5361 u90 90),Z758,Z758⟩,⟨Z1986,Z6330,Z1986,Z1986⟩,(R u53 Z2762 53),Z3886⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4534,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1160,(R (R Z5702 u120 120) u124 124),Z1160,Z1160⟩,⟨Z2212,(R Z6694 u116 116),Z2212,Z2212⟩,Z3211⟩,⟨⟨(R u65 Z418 65),Z4730,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u78 Z1546 78),(R Z5826 u114 114),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u48 Z2403 48),Z7523,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3472⟩,⟨⟨(R u78 Z700 78),Z5171,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R Z1814 u100 100),Z6110,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2621,Z3722⟩,⟨⟨Z882,(R (R Z5403 u90 90) u114 114),Z882,Z882⟩,⟨Z2026,Z6409,Z2026,Z2026⟩,(R u117 Z2844 117),Z4118⟩⟩,⟨⟨⟨(R Z250 u14 14),Z4587,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5742 u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u48 Z2249 48),Z6940,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3317⟩,⟨⟨Z532,(R Z5017 u120 120),Z532,Z532⟩,⟨(R u96 Z1588 96),(R (R Z5863 u120 120) u124 124),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2419,Z7743,Z2419,Z2419⟩,Z3539⟩,⟨⟨Z717,(R Z5254 u120 120),Z717,Z717⟩,⟨(R u53 Z1887 53),Z6182,(R u53 Z1887 53),(R u53 Z1887 53)⟩,Z2690,Z3786⟩,⟨⟨(R u91 Z961 91),(R Z5538 u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6470,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R u57 Z2927 57),(R Z4238 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4248,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z982 4),(R Z5555 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2099 57),(R Z6486 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2934 121)⟩,⟨⟨Z277,Z4604,Z277,Z277⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5750 u124 124),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z7003,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,Z3331⟩,⟨⟨(R u4 Z551 4),(R Z5030 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1595,Z5868,Z1595,Z1595⟩,⟨Z2440,Z7759,Z2440,Z2440⟩,Z3563⟩,⟨⟨Z723,(R Z5264 u120 120),Z723,Z723⟩,⟨(R u117 Z1907 117),Z6206,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2725 53),Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4410 u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5660 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2159,Z6570,Z2159,Z2159⟩,(R u57 Z2956 57)⟩,⟨⟨Z333,(R Z4674 u114 114),Z333,Z333⟩,⟨Z1447,(R (R Z5776 u114 114) u124 124),Z1447,Z1447⟩,⟨Z2345,Z7134,Z2345,Z2345⟩,Z3384⟩,⟨⟨(R u78 Z633 78),Z5072,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u65 Z1689 65),Z5994,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u64 (R u48 Z2460 48) 64),Z3635⟩,⟨⟨Z745,(R Z5308 u120 120),Z745,Z745⟩,⟨Z1965,Z6282,Z1965,Z1965⟩,(R u117 Z2748 117),Z3868⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4506,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1126,(R Z5684 u124 124),Z1126,Z1126⟩,⟨Z2187,(R Z6646 u116 116),Z2187,Z2187⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z4712 u120 120) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1509,(R (R Z5804 u114 114) u124 124),Z1509,Z1509⟩,⟨(R u78 Z2381 78),Z7449,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3441⟩,⟨⟨(R u78 Z689 78),Z5148,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1773,Z6062,Z1773,Z1773⟩,(R u57 (R u53 Z2524 53) 57),Z3684⟩,⟨⟨(R u96 Z792 96),(R Z5373 u90 90),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z2003,Z6354,Z2003,Z2003⟩,Z2806,Z4082⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4546,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1179,Z5707,Z1179,Z1179⟩,⟨Z2224,Z6788,Z2224,Z2224⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z461 u14 14),(R (R Z4948 u90 90) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1573,(R Z5835 u124 124),Z1573,Z1573⟩,⟨(R u48 Z2408 48),Z7535,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3495⟩,⟨⟨Z705,(R Z5182 u114 114),Z705,Z705⟩,⟨(R u4 Z1828 4),Z6134,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R (R Z2660 u116 116) u123 123),Z3738⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5412 u90 90) u120 120) u124 124),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u48 Z2032 48),Z6426,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u64 Z2864 64),(R Z4174 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4282 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R (R Z5573 u114 114) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2115 121),Z6541,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2944 121)⟩,⟨⟨Z303,Z4616,Z303,Z303⟩,⟨Z1294,(R Z5755 u114 114),Z1294,Z1294⟩,⟨Z2296,Z7009,Z2296,Z2296⟩,Z3352⟩,⟨⟨(R u4 Z564 4),(R (R Z5043 u114 114) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1599,(R Z5872 u124 124),Z1599,Z1599⟩,⟨Z2444,Z7783,Z2444,Z2444⟩,Z3589⟩,⟨⟨Z731,(R Z5274 u124 124),Z731,Z731⟩,⟨(R u117 Z1917 117),Z6222,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2735 53),Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4470,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1090,(R Z5666 u114 114),Z1090,Z1090⟩,⟨Z2171,Z6590,Z2171,Z2171⟩,(R u57 Z3002 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z4682 u114 114) u124 124),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1471,(R Z5780 u124 124),Z1471,Z1471⟩,⟨(R u48 Z2349 48),Z7197,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3412⟩,⟨⟨Z641,(R Z5087 u90 90),Z641,Z641⟩,⟨Z1720,Z6010,Z1720,Z1720⟩,(R u48 Z2465 48),Z3642⟩,⟨⟨Z749,(R Z5329 u90 90),Z749,Z749⟩,⟨Z1973,Z6302,Z1973,Z1973⟩,(R u53 Z2754 53),Z3876⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4511,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1134,(R (R Z5694 u114 114) u120 120),Z1134,Z1134⟩,⟨Z2194,Z6662,Z2194,Z2194⟩,Z3183⟩,⟨⟨(R u68 Z378 68),(R Z4716 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1530 96),(R Z5812 u120 120),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2391,Z7474,Z2391,Z2391⟩,Z3463⟩,⟨⟨(R u78 Z693 78),Z5155,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1789,Z6078,Z1789,Z1789⟩,(R u121 (R u117 Z2551 117) 121),Z3707⟩,⟨⟨(R u65 Z840 65),(R (R Z5379 u90 90) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2014,Z6370,Z2014,Z2014⟩,(R u53 Z2817 53),Z4092⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4556,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1183,(R Z5719 u114 114),Z1183,Z1183⟩,⟨(R Z2239 u123 123),(R Z6861 u116 116),(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u64 Z3269 64)⟩,⟨⟨Z493,Z4994,Z493,Z493⟩,⟨(R u96 Z1581 96),(R Z5856 u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2412,Z7648,Z2412,Z2412⟩,Z3503⟩,⟨⟨Z709,(R Z5189 u120 120),Z709,Z709⟩,⟨(R u4 Z1836 4),Z6150,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2668,Z3763⟩,⟨⟨Z930,(R (R Z5416 u90 90) u124 124),Z930,Z930⟩,⟨(R u48 Z2039 48),(R Z6442 u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u64 Z2879 64),Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4300 u90 90) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R Z5578 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2126 121),Z6549,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2948 57)⟩,⟨⟨Z316,(R Z4634 u120 120),Z316,Z316⟩,⟨(R Z1310 u28 28),Z5760,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2316,Z7024,Z2316,Z2316⟩,Z3359⟩,⟨⟨Z619,(R (R Z5051 u120 120) u124 124),Z619,Z619⟩,⟨(R u96 (R u92 Z1638 92) 96),Z5962,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨(R Z2448 u112 112),Z7797,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3595⟩,⟨⟨Z736,(R Z5289 u124 124),Z736,Z736⟩,⟨Z1937,Z6242,Z1937,Z1937⟩,(R u117 Z2739 117),Z3835⟩⟩,⟨⟨⟨Z88,Z4484,Z88,Z88⟩,⟨Z1101,Z5670,Z1101,Z1101⟩,⟨Z2177,Z6610,Z2177,Z2177⟩,(R u64 Z3069 64)⟩,⟨⟨(R u4 Z347 4),(R Z4692 u114 114),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1495,(R Z5784 u120 120),Z1495,Z1495⟩,⟨Z2354,Z7284,Z2354,Z2354⟩,Z3418⟩,⟨⟨(R u78 Z681 78),Z5130,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1736,Z6030,Z1736,Z1736⟩,(R u48 Z2469 48),Z3649⟩,⟨⟨Z754,(R Z5355 u90 90),Z754,Z754⟩,⟨Z1977,Z6318,Z1977,Z1977⟩,(R u53 Z2759 53),Z3882⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4522,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1153,(R Z5698 u120 120),Z1153,Z1153⟩,⟨Z2206,Z6678,Z2206,Z2206⟩,(R Z3207 u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z4724 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5823 u114 114),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R Z2395 u112 112),Z7506,(R Z2395 u112 112),(R Z2395 u112 112)⟩,Z3469⟩,⟨⟨(R u78 Z697 78),(R Z5166 u114 114),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1803,Z6090,Z1803,Z1803⟩,Z2582,Z3718⟩,⟨⟨Z864,(R (R Z5387 u90 90) u124 124),Z864,Z864⟩,⟨Z2023,Z6386,Z2023,Z2023⟩,(R u53 Z2821 53),(R Z4112 u124 124)⟩⟩,⟨⟨⟨Z228,(R Z4578 u124 124),Z228,Z228⟩,⟨(R Z1208 u32 32),(R (R Z5739 u114 114) u120 120),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 Z2243 48),Z6896,(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u64 (R u48 Z3276 48) 64)⟩,⟨⟨Z515,Z5001,Z515,Z515⟩,⟨(R u96 (R u91 Z1585 91) 96),(R (R Z5860 u114 114) u124 124),(R u96 (R u91 Z1585 91) 96),(R u96 (R u91 Z1585 91) 96)⟩,⟨Z2416,Z7667,Z2416,Z2416⟩,Z3530⟩,⟨⟨Z713,(R (R Z5204 u90 90) u120 120),Z713,Z713⟩,⟨(R u53 Z1879 53),Z6170,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2678,Z3780⟩,⟨⟨(R Z942 u27 27),Z5530,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6462,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R u57 Z2921 57),Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R Z5584 u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2149,Z6557,Z2149,Z2149⟩,(R u57 Z2952 57)⟩,⟨⟨Z328,Z4642,Z328,Z328⟩,⟨(R u92 (R u91 Z1373 91) 92),(R Z5765 u124 124),(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,⟨Z2321,Z7112,Z2321,Z2321⟩,Z3376⟩,⟨⟨(R u78 Z628 78),(R Z5055 u124 124),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z5978,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨(R Z2452 u112 112),(R Z7806 u116 116),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3620⟩,⟨⟨Z740,(R Z5302 u114 114),Z740,Z740⟩,⟨Z1945,Z6262,Z1945,Z1945⟩,(R u117 Z2743 117),Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4501 u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1116,Z5679,Z1116,Z1116⟩,⟨Z2183,Z6630,Z2183,Z2183⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z361 68),Z4704,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1499,(R Z5792 u120 120),Z1499,Z1499⟩,⟨(R u48 Z2362 48),Z7383,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3425⟩,⟨⟨(R u78 Z685 78),Z5137,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6046,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u64 (R u48 Z2473 48) 64),Z3675⟩,⟨⟨(R u48 Z765 48),(R Z5362 u90 90),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨Z1995,Z6334,Z1995,Z1995⟩,(R u53 Z2763 53),(R Z3959 u120 120)⟩⟩,⟨⟨⟨(R (R (R (R u68 Z174 68) u76 76) u84 84) u100 100),(R Z4538 u120 120),(R (R (R (R u68 Z174 68) u76 76) u84 84) u100 100),(R (R (R (R u68 Z174 68) u76 76) u84 84) u100 100)⟩,⟨Z1161,(R Z5703 u120 120),Z1161,Z1161⟩,⟨Z2214,(R Z6702 u116 116),Z2214,Z2214⟩,(R u64 Z3221 64)⟩,⟨⟨(R u65 Z424 65),Z4731,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z5830,Z1553,Z1553⟩,⟨(R u48 Z2404 48),Z7526,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3477⟩,⟨⟨(R u78 Z701 78),(R Z5178 u114 114),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1815 u100 100),Z6114,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2622,Z3726⟩,⟨⟨Z885,(R (R (R Z5404 u90 90) u114 114) u120 120),Z885,Z885⟩,⟨Z2027,Z6410,Z2027,Z2027⟩,(R u117 Z2845 117),Z4120⟩⟩,⟨⟨⟨Z251,Z4590,Z251,Z251⟩,⟨Z1235,Z5745,Z1235,Z1235⟩,⟨(R u48 Z2254 48),Z6941,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3319⟩,⟨⟨(R u91 Z535 91),(R Z5018 u124 124),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1589 96),(R Z5864 u120 120),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2420,Z7744,Z2420,Z2420⟩,Z3540⟩,⟨⟨Z718,(R Z5255 u124 124),Z718,Z718⟩,⟨(R u53 Z1891 53),Z6186,(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2691,Z3787⟩,⟨⟨(R Z966 u84 84),(R Z5539 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6471,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,(R u57 Z2928 57),(R Z4240 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4272 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R Z5562 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2100 57),Z6533,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2939 121)⟩,⟨⟨Z281,(R Z4606 u120 120),Z281,Z281⟩,⟨(R u121 Z1279 121),(R Z5751 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),Z7004,(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u100 100) u112 112) u124 124)⟩,Z3337⟩,⟨⟨(R u4 Z555 4),(R Z5033 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1596 91),(R (R Z5869 u120 120) u124 124),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2441,Z7760,Z2441,Z2441⟩,Z3566⟩,⟨⟨Z724,(R Z5265 u124 124),Z724,Z724⟩,⟨(R u117 Z1911 117),Z6210,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2728 53),Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4412 u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,Z5662,Z1076,Z1076⟩,⟨Z2161,Z6574,Z2161,Z2161⟩,(R u121 Z2978 121)⟩,⟨⟨Z334,(R Z4676 u114 114),Z334,Z334⟩,⟨Z1450,(R Z5777 u114 114),Z1450,Z1450⟩,⟨Z2346,Z7164,Z2346,Z2346⟩,Z3385⟩,⟨⟨(R u78 Z634 78),(R Z5077 u90 90),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u65 Z1700 65),Z5998,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u64 (R u48 Z2462 48) 64),Z3637⟩,⟨⟨Z746,(R Z5309 u120 120),Z746,Z746⟩,⟨Z1968,(R Z6286 u116 116),Z1968,Z1968⟩,(R u117 Z2751 117),Z3873⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4508,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1127,Z5685,Z1127,Z1127⟩,⟨Z2188,Z6653,Z2188,Z2188⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z372 68),(R Z4713 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1518,(R Z5806 u114 114),Z1518,Z1518⟩,⟨Z2382,Z7454,Z2382,Z2382⟩,Z3445⟩,⟨⟨(R u78 Z690 78),Z5149,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1782,Z6070,Z1782,Z1782⟩,(R u57 (R u53 Z2525 53) 57),Z3686⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z5374 u90 90),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z2008,Z6361,Z2008,Z2008⟩,(R u53 Z2807 53),Z4086⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4548,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1180,(R Z5713 u120 120),Z1180,Z1180⟩,⟨Z2233,Z6812,Z2233,Z2233⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z462 u14 14),(R (R Z4949 u90 90) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5836 u124 124),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R u48 Z2409 48),Z7542,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3498⟩,⟨⟨Z706,(R Z5183 u120 120),Z706,Z706⟩,⟨(R u4 Z1831 4),Z6138,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R (R Z2661 u116 116) u123 123),Z3739⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5413 u90 90) u120 120),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2033,Z6430,Z2033,Z2033⟩,(R u64 Z2868 64),(R Z4178 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4294 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R (R Z5574 u114 114) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2121 121),Z6542,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z304,Z4618,Z304,Z304⟩,⟨Z1296,(R Z5757 u120 120),Z1296,Z1296⟩,⟨Z2299,Z7010,Z2299,Z2299⟩,Z3353⟩,⟨⟨Z599,(R (R Z5044 u114 114) u124 124),Z599,Z599⟩,⟨(R u96 (R u92 Z1633 92) 96),Z5914,(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨Z2445,Z7784,Z2445,Z2445⟩,Z3591⟩,⟨⟨Z732,Z5276,Z732,Z732⟩,⟨Z1924,(R Z6226 u116 116),Z1924,Z1924⟩,(R u53 Z2736 53),Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4478,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1091,Z5667,Z1091,Z1091⟩,⟨Z2173,(R Z6594 u116 116),Z2173,Z2173⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z341 4),(R (R Z4684 u114 114) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1472,Z5781,Z1472,Z1472⟩,⟨(R u48 Z2350 48),Z7205,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3413⟩,⟨⟨Z651,(R Z5109 u114 114),Z651,Z651⟩,⟨Z1729,Z6014,Z1729,Z1729⟩,(R u64 (R u48 Z2466 48) 64),Z3644⟩,⟨⟨Z750,(R Z5330 u90 90),Z750,Z750⟩,⟨Z1974,Z6309,Z1974,Z1974⟩,(R u53 Z2756 53),Z3877⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4512,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1135,(R (R Z5695 u114 114) u124 124),Z1135,Z1135⟩,⟨Z2195,(R Z6666 u116 116),Z2195,Z2195⟩,Z3201⟩,⟨⟨(R u68 Z379 68),(R Z4718 u120 120),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u78 Z1534 78),(R Z5813 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u78 Z2392 78),Z7476,(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3464⟩,⟨⟨(R u78 Z694 78),Z5156,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1790,Z6079,Z1790,Z1790⟩,Z2573,Z3710⟩,⟨⟨(R u65 Z843 65),(R Z5380 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2016,Z6374,Z2016,Z2016⟩,(R u53 Z2818 53),(R Z4106 u120 120)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4560,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1186,(R Z5721 u120 120),Z1186,Z1186⟩,⟨(R Z2240 u123 123),Z6869,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R u64 (R u48 Z3270 48) 64)⟩,⟨⟨Z500,(R Z4998 u120 120),Z500,Z500⟩,⟨(R u96 Z1582 96),(R (R (R Z5857 u114 114) u120 120) u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2413,(R Z7650 u116 116),Z2413,Z2413⟩,Z3505⟩,⟨⟨Z710,(R Z5190 u124 124),Z710,Z710⟩,⟨(R u4 Z1837 4),Z6154,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2670,Z3775⟩,⟨⟨(R Z938 u27 27),(R Z5417 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u48 Z2044 48),Z6453,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u57 Z2916 57),Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4302 u90 90) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1056 117),(R (R Z5581 u120 120) u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2128 121),Z6550,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2949 57)⟩,⟨⟨Z321,(R Z4636 u120 120),Z321,Z321⟩,⟨Z1313,(R Z5762 u114 114),Z1313,Z1313⟩,⟨Z2318,Z7028,Z2318,Z2318⟩,Z3372⟩,⟨⟨(R Z621 u14 14),(R Z5052 u120 120),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u96 Z1640 96),Z5966,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2449 u112 112),Z7800,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3596⟩,⟨⟨Z737,(R Z5298 u114 114),Z737,Z737⟩,⟨Z1939,Z6246,Z1939,Z1939⟩,(R u117 Z2740 117),Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4496,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,Z5671,Z1105,Z1105⟩,⟨Z2178,Z6614,Z2178,Z2178⟩,(R Z3076 u28 28)⟩,⟨⟨(R u4 Z351 4),(R Z4694 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1496,(R Z5785 u120 120),Z1496,Z1496⟩,⟨Z2356,Z7301,Z2356,Z2356⟩,Z3420⟩,⟨⟨(R u78 Z682 78),(R Z5134 u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1737,Z6034,Z1737,Z1737⟩,(R u64 (R u48 Z2470 48) 64),Z3651⟩,⟨⟨Z756,(R (R Z5359 u90 90) u120 120),Z756,Z756⟩,⟨Z1982,Z6322,Z1982,Z1982⟩,(R u53 Z2760 53),Z3883⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4524,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1155,(R Z5699 u124 124),Z1155,Z1155⟩,⟨Z2207,(R Z6682 u116 116),Z2207,Z2207⟩,(R Z3208 u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z4726 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1541 96),(R (R Z5824 u114 114) u120 120),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2401,(R Z7510 u116 116),Z2401,Z2401⟩,Z3470⟩,⟨⟨(R u78 Z698 78),(R Z5169 u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1808,(R Z6094 u116 116),Z1808,Z1808⟩,Z2585,Z3719⟩,⟨⟨Z873,(R (R Z5393 u90 90) u120 120),Z873,Z873⟩,⟨Z2024,Z6390,Z2024,Z2024⟩,(R u53 Z2822 53),Z4114⟩⟩,⟨⟨⟨Z244,(R Z4580 u124 124),Z244,Z244⟩,⟨(R u96 Z1210 96),(R (R Z5740 u114 114) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2245,Z6911,Z2245,Z2245⟩,(R u64 (R u48 Z3278 48) 64)⟩,⟨⟨(R Z517 u27 27),(R Z5009 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 (R u91 Z1586 91) 96),(R (R Z5861 u114 114) u124 124),(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2417,Z7673,Z2417,Z2417⟩,Z3531⟩,⟨⟨Z715,(R (R Z5205 u90 90) u124 124),Z715,Z715⟩,⟨(R u53 Z1883 53),Z6174,(R u53 Z1883 53),(R u53 Z1883 53)⟩,Z2679,Z3782⟩,⟨⟨(R u91 Z954 91),Z5531,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6466,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u57 Z2922 57),Z4224⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4390,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R Z5585 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2151,Z6558,Z2151,Z2151⟩,(R u57 Z2953 57)⟩,⟨⟨Z329,Z4644,Z329,Z329⟩,⟨(R u92 (R u91 Z1375 91) 92),Z5766,(R u92 (R u91 Z1375 91) 92),(R u92 (R u91 Z1375 91) 92)⟩,⟨Z2325,Z7129,Z2325,Z2325⟩,Z3378⟩,⟨⟨(R u78 Z629 78),Z5056,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5982,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u48 Z2455 48),Z7812,(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3621⟩,⟨⟨Z741,(R Z5303 u120 120),Z741,Z741⟩,⟨Z1949,Z6266,Z1949,Z1949⟩,(R u117 Z2744 117),Z3859⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4502 u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1123,(R Z5681 u114 114),Z1123,Z1123⟩,⟨Z2184,Z6634,Z2184,Z2184⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z4709 u120 120) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1500,(R Z5793 u124 124),Z1500,Z1500⟩,⟨Z2365,Z7389,Z2365,Z2365⟩,Z3427⟩,⟨⟨(R u78 Z686 78),(R Z5142 u114 114),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6050,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u64 (R u48 Z2474 48) 64),Z3677⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5369 u90 90) u120 120),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1998,Z6338,Z1998,Z1998⟩,(R u117 Z2787 117),(R Z3963 u124 124)⟩⟩,⟨⟨⟨Z175,(R Z4540 u120 120),Z175,Z175⟩,⟨Z1163,(R Z5704 u120 120),Z1163,Z1163⟩,⟨Z2215,Z6721,Z2215,Z2215⟩,Z3237⟩,⟨⟨Z436,Z4732,Z436,Z436⟩,⟨Z1567,(R (R Z5832 u120 120) u124 124),Z1567,Z1567⟩,⟨(R u48 Z2405 48),Z7527,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3488⟩,⟨⟨(R u78 Z702 78),(R (R Z5179 u114 114) u120 120),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u4 Z1822 4),Z6118,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2623,Z3733⟩,⟨⟨Z887,(R (R (R Z5405 u90 90) u114 114) u124 124),Z887,Z887⟩,⟨Z2028,Z6414,Z2028,Z2028⟩,(R u117 Z2846 117),Z4142⟩⟩,⟨⟨⟨(R u78 Z262 78),(R Z4598 u114 114),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u57 Z1242 57),(R (R Z5747 u120 120) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2266,Z6953,Z2266,Z2266⟩,Z3321⟩,⟨⟨(R u91 Z538 91),Z5020,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1590 91),(R Z5865 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2421,Z7754,Z2421,Z2421⟩,Z3542⟩,⟨⟨Z719,Z5257,Z719,Z719⟩,⟨(R u117 Z1900 117),Z6193,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2722 53),Z3789⟩,⟨⟨(R u4 Z973 4),(R Z5547 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u57 Z2086 57),Z6474,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2929 57),(R Z4242 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4274 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R Z5563 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2102 57),Z6537,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z2942 121)⟩,⟨⟨Z301,(R Z4608 u120 120),Z301,Z301⟩,⟨(R u121 Z1280 121),Z5752,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),Z7006,(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u112 112) u124 124)⟩,Z3341⟩,⟨⟨(R u4 Z557 4),Z5034,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1597 91),(R (R Z5870 u120 120) u124 124),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2442,(R Z7780 u116 116),Z2442,Z2442⟩,Z3568⟩,⟨⟨Z729,Z5268,Z729,Z729⟩,⟨(R u117 Z1913 117),Z6214,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2729 53),Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4414,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1087,Z5663,Z1087,Z1087⟩,⟨Z2164,Z6578,Z2164,Z2164⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z4678 u114 114) u120 120),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1469,(R Z5778 u114 114),Z1469,Z1469⟩,⟨Z2347,Z7183,Z2347,Z2347⟩,Z3386⟩,⟨⟨(R u78 Z635 78),(R (R Z5085 u90 90) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1706,Z6002,Z1706,Z1706⟩,(R u48 Z2463 48),Z3639⟩,⟨⟨Z747,(R Z5310 u124 124),Z747,Z747⟩,⟨Z1971,Z6294,Z1971,Z1971⟩,(R u117 Z2752 117),Z3874⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4509,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1128,Z5686,Z1128,Z1128⟩,⟨Z2189,Z6654,Z2189,Z2189⟩,Z3158⟩,⟨⟨(R u68 Z373 68),(R Z4714 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1528 96),(R Z5808 u124 124),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u78 Z2383 78),Z7455,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3446⟩,⟨⟨(R u78 Z691 78),(R Z5153 u120 120),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1787,Z6074,Z1787,Z1787⟩,(R u121 (R u117 Z2544 117) 121),Z3689⟩,⟨⟨(R u1 Z814 1),(R (R Z5376 u90 90) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2010,Z6362,Z2010,Z2010⟩,(R u53 Z2809 53),Z4088⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4550,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,(R Z5714 u124 124),Z1181,Z1181⟩,⟨(R Z2236 u123 123),Z6823,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u64 Z3265 64)⟩,⟨⟨(R u78 Z473 78),(R Z4975 u120 120),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1578 u27 27) u32 32),(R (R Z5854 u114 114) u124 124),(R (R Z1578 u27 27) u32 32),(R (R Z1578 u27 27) u32 32)⟩,⟨(R u48 Z2410 48),(R Z7616 u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3500⟩,⟨⟨Z707,(R (R Z5187 u120 120) u124 124),Z707,Z707⟩,⟨(R u4 Z1833 4),Z6142,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2665 u123 123),Z3741⟩,⟨⟨Z917,(R (R Z5414 u90 90) u120 120),Z917,Z917⟩,⟨(R u48 Z2035 48),Z6434,(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u64 Z2876 64),Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4296 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R Z5575 u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2123 121),Z6545,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2946⟩,⟨⟨Z306,Z4620,Z306,Z306⟩,⟨Z1305,(R Z5758 u124 124),Z1305,Z1305⟩,⟨Z2308,Z7013,Z2308,Z2308⟩,Z3355⟩,⟨⟨Z615,(R Z5045 u114 114),Z615,Z615⟩,⟨(R u96 Z1634 96),Z5954,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2446,(R Z7785 u116 116),Z2446,Z2446⟩,Z3593⟩,⟨⟨Z733,(R Z5282 u124 124),Z733,Z733⟩,⟨Z1931,Z6234,Z1931,Z1931⟩,(R u117 Z2737 117),Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4480,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R Z5668 u120 120),Z1093,Z1093⟩,⟨Z2175,Z6602,Z2175,Z2175⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z345 4),(R Z4686 u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1473,Z5782,Z1473,Z1473⟩,⟨(R u48 Z2351 48),Z7259,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3415⟩,⟨⟨(R u78 Z679 78),Z5114,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1734,Z6018,Z1734,Z1734⟩,(R u48 Z2467 48),Z3645⟩,⟨⟨Z752,(R (R Z5337 u90 90) u124 124),Z752,Z752⟩,⟨Z1975,Z6310,Z1975,Z1975⟩,(R u53 Z2757 53),Z3878⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4518,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1137,(R Z5696 u114 114),Z1137,Z1137⟩,⟨Z2196,Z6674,Z2196,Z2196⟩,(R Z3205 u128 128)⟩,⟨⟨Z387,(R Z4720 u120 120),Z387,Z387⟩,⟨Z1535,(R Z5814 u124 124),Z1535,Z1535⟩,⟨(R u78 Z2393 78),Z7480,(R u78 Z2393 78),(R u78 Z2393 78)⟩,Z3465⟩,⟨⟨(R u78 Z695 78),(R Z5159 u114 114),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1791,Z6082,Z1791,Z1791⟩,Z2576,Z3712⟩,⟨⟨(R u65 Z845 65),(R Z5381 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2018,Z6378,Z2018,Z2018⟩,(R u53 Z2819 53),(R Z4108 u120 120)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4566 u114 114),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1203 u32 32),(R Z5728 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2241 u123 123),Z6875,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u64 (R u48 Z3272 48) 64)⟩,⟨⟨Z506,(R Z4999 u124 124),Z506,Z506⟩,⟨(R u96 Z1583 96),(R (R Z5858 u114 114) u120 120),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2414,(R Z7658 u116 116),Z2414,Z2414⟩,Z3506⟩,⟨⟨Z711,(R Z5191 u124 124),Z711,Z711⟩,⟨(R u4 Z1838 4),Z6158,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2671,Z3776⟩,⟨⟨Z940,(R Z5528 u120 120),Z940,Z940⟩,⟨Z2053,Z6454,Z2053,Z2053⟩,(R u57 Z2917 57),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4306 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R Z5582 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2136,Z6553,Z2136,Z2136⟩,(R u57 Z2950 57)⟩,⟨⟨Z322,(R Z4638 u124 124),Z322,Z322⟩,⟨(R u92 (R u91 Z1370 91) 92),Z5763,(R u92 (R u91 Z1370 91) 92),(R u92 (R u91 Z1370 91) 92)⟩,⟨Z2319,Z7085,Z2319,Z2319⟩,Z3373⟩,⟨⟨(R u78 Z626 78),(R Z5053 u120 120),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u96 (R u92 Z1643 92) 96),Z5970,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨(R Z2450 u112 112),(R Z7801 u116 116),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3611⟩,⟨⟨Z738,(R (R Z5299 u114 114) u120 120),Z738,Z738⟩,⟨Z1942,Z6253,Z1942,Z1942⟩,(R u117 Z2741 117),Z3839⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4498 u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1113,(R Z5676 u120 120),Z1113,Z1113⟩,⟨Z2180,Z6618,Z2180,Z2180⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z352 4),(R Z4696 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1497,(R Z5787 u124 124),Z1497,Z1497⟩,⟨(R u48 Z2359 48),Z7302,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3422⟩,⟨⟨(R u78 Z683 78),(R Z5135 u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1738,Z6038,Z1738,Z1738⟩,(R u64 (R u48 Z2471 48) 64),Z3671⟩,⟨⟨Z757,(R (R Z5360 u90 90) u124 124),Z757,Z757⟩,⟨Z1984,Z6326,Z1984,Z1984⟩,(R u53 Z2761 53),Z3885⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4530 u114 114),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1158,Z5701,Z1158,Z1158⟩,⟨Z2210,Z6690,Z2210,Z2210⟩,Z3209⟩,⟨⟨(R u65 Z415 65),(R Z4728 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5825 u114 114) u124 124),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u48 Z2402 48),Z7522,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3471⟩,⟨⟨(R u78 Z699 78),Z5170,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1813 u100 100),Z6102,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2618,Z3721⟩,⟨⟨Z879,(R (R Z5394 u90 90) u124 124),Z879,Z879⟩,⟨Z2025,(R Z6394 u116 116),Z2025,Z2025⟩,(R u117 Z2843 117),Z4116⟩⟩,⟨⟨⟨(R Z249 u14 14),Z4586,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 Z1222 96),(R Z5741 u114 114),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u48 Z2248 48),Z6937,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u64 (R u48 Z3281 48) 64)⟩,⟨⟨(R u91 Z531 91),(R Z5015 u114 114),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u96 Z1587 96),(R Z5862 u114 114),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2418,Z7675,Z2418,Z2418⟩,Z3534⟩,⟨⟨Z716,(R Z5231 u120 120),Z716,Z716⟩,⟨(R u53 Z1885 53),Z6178,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2689,Z3783⟩,⟨⟨(R u91 Z958 91),(R Z5536 u114 114),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6469,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,(R u57 Z2926 57),(R Z4232 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4406 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),Z5586,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2154,(R Z6561 u116 116),Z2154,Z2154⟩,(R u57 Z2954 57)⟩,⟨⟨Z330,Z4646,Z330,Z330⟩,⟨(R u91 Z1384 91),(R Z5774 u114 114),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,Z7132,Z2342,Z2342⟩,Z3380⟩,⟨⟨(R u78 Z631 78),(R Z5067 u114 114),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u1 Z1663 1),Z5989,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2458 48),Z7834,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3632⟩,⟨⟨Z742,(R Z5304 u124 124),Z742,Z742⟩,⟨Z1961,Z6270,Z1961,Z1961⟩,(R u117 Z2745 117),Z3861⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4503 u124 124),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1124,Z5682,Z1124,Z1124⟩,⟨Z2185,Z6638,Z2185,Z2185⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z366 68),(R (R Z4710 u120 120) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1505,(R Z5802 u114 114),Z1505,Z1505⟩,⟨Z2379,Z7447,Z2379,Z2379⟩,Z3428⟩,⟨⟨(R u78 Z687 78),Z5143,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6054,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u57 (R u53 Z2512 53) 57),Z3682⟩,⟨⟨(R u78 Z786 78),(R (R Z5370 u90 90) u124 124),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z2001,(R Z6342 u116 116),Z2001,Z2001⟩,(R u117 Z2788 117),Z4078⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4542 u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1176,(R Z5705 u124 124),Z1176,Z1176⟩,⟨Z2220,Z6725,Z2220,Z2220⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z440,(R Z4915 u114 114),Z440,Z440⟩,⟨Z1568,(R Z5833 u120 120),Z1568,Z1568⟩,⟨(R u48 Z2406 48),Z7528,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3489⟩,⟨⟨(R u78 Z703 78),(R (R Z5180 u114 114) u124 124),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u4 Z1825 4),Z6122,(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2634,Z3735⟩,⟨⟨Z888,(R (R Z5407 u90 90) u114 114),Z888,Z888⟩,⟨Z2029,Z6418,Z2029,Z2029⟩,(R u117 Z2847 117),Z4150⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z4600 u114 114),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5748 u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z2289 u100 100) u112 112) u124 124),Z6976,(R (R (R Z2289 u100 100) u112 112) u124 124),(R (R (R Z2289 u100 100) u112 112) u124 124)⟩,Z3323⟩,⟨⟨(R Z541 u76 76),Z5021,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u91 Z1591 91),(R Z5866 u124 124),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2438,Z7755,Z2438,Z2438⟩,Z3547⟩,⟨⟨Z720,(R Z5262 u114 114),Z720,Z720⟩,⟨(R u117 Z1903 117),Z6194,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2723 53),Z3799⟩,⟨⟨(R u4 Z976 4),(R Z5548 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u57 Z2089 57),Z6478,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2932 121),(R Z4244 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20079 ok20079)
