import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s13541 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 101166210285606) (lf 155659) (lf 155659)) (lf 11216124826914660876304) (lf 1085498367919390896) (lf 139649654702126)) (node (lf 113810124955787) (lf 103916332548268) (lf 3260681) (lf 15301640288)) (node (lf 18143888236565) (lf 62128917192783) (lf 3359083) (lf 96766418878476)) (node (lf 1035923583082487942) (lf 66528037642343) (lf 1080990363332509798) (lf 118757188632596))) (node (node (node (lf 1613957) (lf 114361557975096) (lf 1613957) (lf 1613957)) (lf 33538661720085) (lf 8389566517) (lf 139650057355316)) (node (lf 5436219409) (lf 1613893) (lf 3178785) (lf 16644014200)) (node (lf 52229017165847) (lf 1777753) (lf 3187075) (lf 675618015739559950)) (node (lf 15637881001) (lf 811051) (lf 786460) (lf 118757322850326))) (node (node (node (lf 1253511) (lf 114362497499206) (lf 1253511) (lf 1253511)) (lf 11511308765289616048152) (lf 13872496543863466164280) (lf 131948912312374)) (node (lf 10201768068) (lf 5973352521) (lf 3522871) (lf 1144046255204073568)) (node (lf 104464343359638) (lf 69825498701855) (lf 1089564) (lf 108861181181966)) (node (lf 103915460059301) (lf 15906676909) (lf 10603642910) (lf 12751192090))) (node (node (lf 9597722763) (lf 1548349) (lf 14093884496544902529118) (lf 102262903668794)) (node (lf 3825410069) (lf 1941645) (lf 3490133) (lf 81373255860236)) (node (lf 93469629776035) (lf 129757943210148) (lf 1106016) (lf 87970862596116)) (node (lf 8707709976289488437388) (lf 16040911055) (lf 125355869110316) (lf 107762877497376)))) (node (node (node (node (lf 548883) (lf 11140841510) (lf 548883) (lf 548883)) (lf 1080961229026328744) (lf 958563) (lf 9150620984139798331438)) (node (lf 7600842263877932630150) (lf 69823216705591) (lf 3260685) (lf 1015904)) (node (lf 33537051025429) (lf 1080978823360086160) (lf 3457393) (lf 7674701295563557027852)) (node (lf 3288670247) (lf 136904835916005) (lf 11543085084) (lf 855766396733440022))) (node (node (node (lf 581639) (lf 107764756545596) (lf 581639) (lf 581639)) (lf 103915996881045) (lf 8121147495) (lf 12482723894)) (node (lf 14026940559) (lf 56630687948871) (lf 3195173) (lf 1117005965339312206)) (node (lf 17044242358287) (lf 8120967257) (lf 3416479) (lf 9529671694)) (node (lf 11745468587) (lf 1958059) (lf 16643981340) (lf 855771894291628058))) (node (node (node (lf 1384581) (lf 13959413840) (lf 1384581) (lf 1384581)) (lf 136351858458792) (lf 16712007864) (lf 12482953274)) (node (lf 47832447049751) (lf 14564270279) (lf 3440955) (lf 1117018060235931748)) (node (lf 53328528793629) (lf 53332690018385) (lf 1026915281966759980) (lf 127552879132686)) (node (lf 97318390243469) (lf 7584211023) (lf 10603986974) (lf 15570108442))) (node (node (lf 80999653353768227677749252) (lf 33539064438813) (lf 115457101795695841518534718) (lf 13825212494)) (node (lf 10268893333) (lf 44535523106831) (lf 3473751) (lf 846753699786342412)) (node (lf 99517413499043) (lf 1892455) (lf 16644087928) (lf 6789194534027151147028)) (node (lf 91277957943850287122137102) (lf 16040714415) (lf 98967723868206) (lf 10738188320)))) (node (node (node (node (lf 89069703970948) (lf 104465416306736) (lf 89069703970948) (lf 89069703970948)) (lf 3691421747) (lf 811059) (lf 113261777895476)) (node (lf 2214731791) (lf 105015911243935) (lf 3195157) (lf 15301836900)) (node (lf 33537319477261) (lf 52232775721031) (lf 3424627) (lf 114358605185036)) (node (lf 7046897705) (lf 132506789388489) (lf 442396) (lf 7010483406417541988374))) (node (node (node (lf 1630343) (lf 972880879913992252) (lf 1630343) (lf 1630343)) (lf 101167217803412) (lf 8523800663) (lf 786486)) (node (lf 11879587985) (lf 1035941177416278150) (lf 3522861) (lf 1144027563506270286)) (node (lf 52231030431771) (lf 16644776088) (lf 3539325) (lf 87970459942926)) (node (lf 12550791339) (lf 8389533805) (lf 1080977167783411740) (lf 828759092217905178))) (node (node (node (lf 1646737) (lf 15570108510) (lf 1646737) (lf 1646737)) (lf 1531963) (lf 1040507) (lf 136351925076026)) (node (lf 10201784454) (lf 14564335817) (lf 3547567) (lf 12617277500)) (node (lf 88521290481808) (lf 1585320401457315920) (lf 125353251864630) (lf 792714901499101204)) (node (lf 103915460010125) (lf 7449927727) (lf 139648580960286) (lf 7305703374689027883040))) (node (node (lf 11611021453) (lf 68723570810925) (lf 17114710206) (lf 13825441870)) (node (lf 10805780629) (lf 114912858267791) (lf 3408225) (lf 6936696424625011425292)) (node (lf 8412490009117514285188) (lf 128108608413863) (lf 131950321729622) (lf 7969840197942238478356)) (node (lf 105015240155279) (lf 13577312605488510992432) (lf 102266258800686) (lf 91270471270436)))) (node (node (node (node (lf 565253) (lf 118759067680816) (lf 565253) (lf 565253)) (lf 31339638579221) (lf 991349) (lf 126455917625396)) (node (lf 3288473613) (lf 105015844126878) (lf 3277079) (lf 139653412798566)) (node (lf 18144022454287) (lf 12618104422856315822150) (lf 3375481) (lf 6493920524759159963662)) (node (lf 15637749927) (lf 893027) (lf 12482723868) (lf 96767089967126))) (node (node (node (lf 598023) (lf 118760007204926) (lf 598023) (lf 598023)) (lf 93696104730989123407855654) (lf 7986667575) (lf 17046683702)) (node (lf 1812127763) (lf 5973286983) (lf 3260721) (lf 1144050653250650198)) (node (lf 88521357582479) (lf 69825498701911) (lf 3441023) (lf 101164599672846)) (node (lf 1417261) (lf 16175177957) (lf 1144050653250650140) (lf 12616957978))) (node (node (lf 7379454317793767374980) (lf 104466222637226) (lf 1711436586065756220) (lf 927843784262795322)) (node (lf 2214797335) (lf 14027366541) (lf 3260753) (lf 666609712409772044)) (node (lf 10805772432) (lf 1876069) (lf 1026922978548154426) (lf 6789122476433113088020)) (node (lf 8707709976289488486564) (lf 17114734831) (lf 11543167020) (lf 7969840204539308245024))) (node (node (lf 81604190059559036492267526) (lf 103916332548268) (lf 3547567) (lf 16107044950)) (node (lf 14563942553) (lf 1071971074416623758) (lf 3408231) (lf 87970325725196)) (node (lf 88858040197222780681601030) (lf 130857387475110) (lf 1117018059967332359) (lf 855765299369590804)) (node (lf 8781505959783715651726) (lf 132507057660081) (lf 11677728814) (lf 96768163708966))))) (node (node (node (node (node (lf 286731) (lf 103365233573926) (lf 286731) (lf 286731)) (lf 132503030849709) (lf 1085498367650955440) (lf 927837187193028654)) (node (lf 113811198828687) (lf 12685050028) (lf 3178765) (lf 15435874400)) (node (lf 18143888236557) (lf 12396644407632502259728) (lf 3285391) (lf 101164465455116)) (node (lf 1035923583015338118) (lf 66528037642341) (lf 126452763689062) (lf 9932881940))) (node (node (node (lf 122887) (lf 12348801080) (lf 122887) (lf 122887)) (lf 93091568025198314593337364) (lf 958565) (lf 98964368785460)) (node (lf 9731956877) (lf 15369576645) (lf 3211553) (lf 139654620758136)) (node (lf 34636831121423) (lf 6510288983) (lf 3219847) (lf 82472901722126)) (node (lf 3154485291) (lf 109412288176133264657432618) (lf 15301640220) (lf 10067099670))) (node (node (node (lf 1646727) (lf 118760544075846) (lf 1646727) (lf 1646727)) (lf 136901614280873) (lf 13872496543863466033208) (lf 8322285622)) (node (lf 12080816260) (lf 7047094345) (lf 3227961) (lf 1144050653250650208)) (node (lf 104464343359630) (lf 69825364418639) (lf 10604290078) (lf 114358739402766)) (node (lf 95119232770189) (lf 1941677) (lf 102265185058846) (lf 13959299098))) (node (node (lf 11476770955) (lf 33539064504365) (lf 14093884496544902529086) (lf 1144016568389992506)) (node (lf 3825475609) (lf 129756332327052) (lf 3359063) (lf 5903633720499123699724)) (node (lf 1351717) (lf 1062977070777794724) (lf 15301910628) (lf 90169885884436)) (node (lf 1433647) (lf 16040911023) (lf 11543740460) (lf 108862389141536)))) (node (node (node (node (lf 1138821) (lf 101166881374256) (lf 1138821) (lf 1138821)) (lf 1080961229026328720) (lf 958515) (lf 12080037940)) (node (lf 7600842271574581174406) (lf 69823216705583) (lf 3244303) (lf 17046683744)) (node (lf 33537051025421) (lf 5973254165) (lf 3482023) (lf 7969849200743446724620)) (node (lf 3825541159) (lf 136905372803303) (lf 11677319196) (lf 10066542614))) (node (node (node (lf 1171591) (lf 891816086621175868) (lf 1171591) (lf 1171591)) (lf 846777897163456660) (lf 8121147479) (lf 102261024309302)) (node (lf 10805715085) (lf 98530627489893313900199942) (lf 3227943) (lf 113258019864654)) (node (lf 34636696870935) (lf 103972048137830297584074776) (lf 3441021) (lf 6493974567954688507918)) (node (lf 11611234467) (lf 15973843114) (lf 1015836) (lf 87967238717466))) (node (node (node (lf 1646725) (lf 127557308317776) (lf 1646725) (lf 1646725)) (lf 136351858458776) (lf 16711876792) (lf 12483035194)) (node (lf 84022336846697872777953286) (lf 15638012103) (lf 3473723) (lf 1117019159747559526)) (node (lf 10625473221738958618640) (lf 53332690018337) (lf 11678031918) (lf 5903633724897170210836)) (node (lf 103915728511117) (lf 7584210991) (lf 131951999451166) (lf 90170691190816))) (node (node (lf 9887580933094851559428) (lf 68723570860077) (lf 2089198) (lf 126457662455886)) (node (lf 10805780631) (lf 52232238784527) (lf 3178841) (lf 855760899175301132)) (node (lf 99517413531813) (lf 108203214782563847118798918) (lf 1089660) (lf 7674638249566820237332)) (node (lf 91277957943849737030778894) (lf 1974385) (lf 11677384750) (lf 127554087092256)))) (node (node (node (node (lf 106501) (lf 107763951239216) (lf 106501) (lf 106501)) (lf 3959857203) (lf 13651140118578578866226) (lf 12080300084)) (node (lf 3288473615) (lf 140200551866543) (lf 3162391) (lf 139653278580836)) (node (lf 33537050976269) (lf 52232775720983) (lf 3473779) (lf 118756651761676)) (node (lf 11342766245) (lf 8855486620552901755048) (lf 126450682740764) (lf 720658410059857942))) (node (node (node (lf 139271) (lf 118759872987196) (lf 139271) (lf 139271)) (lf 103366241058964) (lf 8523800631) (lf 16107044918)) (node (lf 14027071633) (lf 126457663250566) (lf 3457327) (lf 131948912312406)) (node (lf 52228882882575) (lf 136354006106264) (lf 3359103) (lf 90169483231246)) (node (lf 11745452171) (lf 8389501029) (lf 1117005965339246620) (lf 936845484885409818))) (node (node (lf 1384601) (lf 94905178124558541550665770) (lf 1007675) (lf 12483264570)) (node (lf 10604437638) (lf 15638077641) (lf 3260743) (lf 14496325720)) (node (lf 10805821592) (lf 1585320401457315872) (lf 131950321729590) (lf 846758097832853524)) (node (lf 130304812884133) (lf 8523735119) (lf 1080950779504410654) (lf 7674638256163890004000))) (node (node (lf 774698310208405636) (lf 68723570810909) (lf 17114710206) (lf 139651802185806)) (node (lf 12416393365) (lf 131405666967695) (lf 3440993) (lf 7010483400919983849484)) (node (lf 8412526037914533249156) (lf 131407143297191) (lf 131950455947350) (lf 103364025614356)) (node (lf 131403519221903) (lf 13577312605488510795824) (lf 837765194645454894) (lf 96768029491236)))) (node (node (node (node (lf 1155205) (lf 11811930160) (lf 1155205) (lf 1155205)) (lf 33538930286629) (lf 8121131061) (lf 131953475846196)) (node (lf 5435957261) (lf 139650796044462) (lf 3326231) (lf 136355548954736)) (node (lf 52229017165851) (lf 12618104422856315822102) (lf 3408249) (lf 81373390077966)) (node (lf 11879653541) (lf 892971) (lf 1144016568389681180) (lf 103364159832086))) (node (node (node (lf 79791760605869320014184452) (lf 12751454270) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 93696104730988573316399126) (lf 2039929) (lf 113255469662262)) (node (lf 1220629) (lf 5436416069) (lf 3424565) (lf 125352647884896)) (node (lf 105014166282391) (lf 53332690001951) (lf 3473791) (lf 103363622961166)) (node (lf 90673421238059478307651620) (lf 1974509) (lf 94568603549726) (lf 936853181466918938))) (node (node (lf 1006739467) (lf 12752224443) (lf 14020088513050675347516) (lf 102261024538682)) (node (lf 3825410071) (lf 1712269) (lf 3375445) (lf 5903624713299868942348)) (node (lf 2617548835) (lf 57731139018789) (lf 13825515598) (lf 6936696429023057936404)) (node (lf 8707655931444491223180) (lf 16175194319) (lf 102266124582956) (lf 103364830920736))) (node (node (lf 81605370651179753903570950) (lf 103916332548268) (lf 3383707) (lf 16643981398)) (node (lf 14564139161) (lf 130855844044942) (lf 3424615) (lf 7231862344203410636812)) (node (lf 783718705347707014) (lf 1908841) (lf 125353252061284) (lf 104463537258516)) (node (lf 1450033) (lf 1085498367919587536) (lf 131953073193006) (lf 7010591501604692099110))))) (node (node (node (node (node (lf 548875) (lf 7231979452087373643814) (lf 548875) (lf 548875)) (lf 132503030833321) (lf 1085497268139327664) (lf 95665833902126)) (node (lf 6420178585566483398790) (lf 1564735) (lf 3195149) (lf 16107044960)) (node (lf 33537319477275) (lf 12396716465226540187664) (lf 3375473) (lf 7969840193544191967244)) (node (lf 1384489) (lf 108807751456828358694338600) (lf 131950321827952) (lf 127553281785876))) (node (node (node (lf 188423) (lf 7969849227131725791292) (lf 188423) (lf 188423)) (lf 103916265447589) (lf 958517) (lf 1080962874937835572)) (node (lf 10805715087) (lf 125357748953220) (lf 3244321) (lf 17046683772)) (node (lf 52229017165839) (lf 8120901719) (lf 3375485) (lf 720654007852548110)) (node (lf 3959791659) (lf 1958125) (lf 15435874332) (lf 792721498568917018))) (node (node (node (lf 1187973) (lf 13288325190) (lf 1187973) (lf 1187973)) (lf 136901614280857) (lf 136904835801273) (lf 139646433230902)) (node (lf 98966248267908) (lf 13490512069) (lf 3359035) (lf 139646433460320)) (node (lf 855771900802154638) (lf 52232641437727) (lf 10604306462) (lf 118756785979406)) (node (lf 103915460059277) (lf 1957999) (lf 113260301500446) (lf 14496235546))) (node (node (lf 11476787339) (lf 33539064504349) (lf 14093884496544902398014) (lf 1080966173472718906)) (node (lf 5972959257) (lf 44535523139655) (lf 3408215) (lf 720652908340920332)) (node (lf 55528894341157) (lf 127558718357668) (lf 15436128358) (lf 7010510426915794632724)) (node (lf 26941189316623) (lf 17114718415) (lf 139649520484396) (lf 114359947362336)))) (node (node (node (node (lf 1335429) (lf 846773493277622320) (lf 1335429) (lf 1335429)) (lf 1080961229026295952) (lf 974947) (lf 102266661453876)) (node (lf 1187857) (lf 69823216672815) (lf 3260687) (lf 126459138850916)) (node (lf 18143888187405) (lf 186924762071108) (lf 3359091) (lf 855760901323079692)) (node (lf 3825541157) (lf 136904835915977) (lf 12080021532) (lf 6493974572352735019030))) (node (node (node (lf 1237127) (lf 108864268189756) (lf 1237127) (lf 1237127)) (lf 103366442524836) (lf 8121147447) (lf 13825065014)) (node (lf 11879456909) (lf 113263121064070) (lf 3260711) (lf 1144027563506188366)) (node (lf 52228882915351) (lf 16644776136) (lf 3473789) (lf 7674566188674247294990)) (node (lf 12550774955) (lf 1941613) (lf 17046683676) (lf 10737680410))) (node (node (node (lf 1253521) (lf 14496284760) (lf 1253521) (lf 1253521)) (lf 136351858360472) (lf 136904768684216) (lf 126456320278586)) (node (lf 84023517438318590189256710) (lf 14564270277) (lf 3522875) (lf 972867686110003236)) (node (lf 87046200935750735069642768) (lf 53332689952801) (lf 12080685108) (lf 6789077440436839301140)) (node (lf 130304812916909) (lf 8523735143) (lf 136350046027806) (lf 6494001599448057430048))) (node (node (lf 9887652990688889487364) (lf 68723570860061) (lf 17114710206) (lf 131955220676686)) (node (lf 12416393367) (lf 52232104534087) (lf 3277145) (lf 9395453964)) (node (lf 125906229502117) (lf 108203214782563847118798886) (lf 17046741118) (lf 96766955749396)) (node (lf 97318524510351) (lf 62129454063665) (lf 95663954509870) (lf 6789149506826970382372)))) (node (node (node (node (lf 172037) (lf 108863462883376) (lf 172037) (lf 172037)) (lf 3959873587) (lf 8389599349) (lf 12080382004)) (node (lf 5435957263) (lf 140200551866527) (lf 3211543) (lf 136354877866086)) (node (lf 1302559) (lf 48934106488855) (lf 3539315) (lf 9396011020)) (node (lf 11879653543) (lf 9150666052579047833768) (lf 136347495350300) (lf 87970996813846))) (node (node (node (lf 204807) (lf 12617236540) (lf 204807) (lf 204807)) (lf 34638441930775) (lf 7986798679) (lf 16643981366)) (node (lf 1543675923) (lf 4899528773) (lf 3522863) (lf 8322285654)) (node (lf 52231030431767) (lf 136354006106264) (lf 3383707) (lf 91268994875406)) (node (lf 12550758563) (lf 7315693613) (lf 126450683002908) (lf 11811553306))) (node (node (lf 1646745) (lf 94905178124557991190806554) (lf 1711436586065756268) (lf 139650460008506)) (node (lf 1253401) (lf 15638143177) (lf 3342663) (lf 6493893502061884063756)) (node (lf 10805821584) (lf 827491) (lf 136348368306230) (lf 855765297221812244)) (node (lf 130304812884109) (lf 8523735087) (lf 95669054717996) (lf 96767761055776))) (node (node (lf 1171471) (lf 68723570745373) (lf 3416479) (lf 786518)) (node (lf 14563877013) (lf 130855844044998) (lf 3490145) (lf 7674566187574735667212)) (node (lf 1368103) (lf 130857454854342) (lf 1035953267547095140) (lf 7674701299961603538964)) (node (lf 105015105904783) (lf 132507192074417) (lf 113261375242286) (lf 101166076067876)))) (node (node (node (node (lf 1220741) (lf 127555160834096) (lf 1220741) (lf 1220741)) (lf 33538930286613) (lf 8389566565) (lf 136351522422836)) (node (lf 3288604689) (lf 139650795946142) (lf 3162395) (lf 16107143280)) (node (lf 18144022421519) (lf 12618104419557713690646) (lf 3424633) (lf 5903633721598635327502)) (node (lf 12416524453) (lf 909411) (lf 13825064988) (lf 108861718052886))) (node (node (node (lf 1106053) (lf 108864805060676) (lf 1106053) (lf 1106053)) (lf 1515577) (lf 66527500640313) (lf 113256140750902)) (node (lf 3557007381) (lf 5973286981) (lf 3424567) (lf 126452159529056)) (node (lf 105014166282383) (lf 69825498701903) (lf 3506559) (lf 104463134605326)) (node (lf 103915728511147) (lf 16175177901) (lf 95668115193886) (lf 972881979022753818))) (node (node (lf 1812045835) (lf 12617998506) (lf 1711436585663037500) (lf 1026922976333529146)) (node (lf 5972893719) (lf 15906513037) (lf 3391829) (lf 6493920523659648335884)) (node (lf 11208532131) (lf 128108474179749) (lf 1089622) (lf 7010483405318030360596)) (node (lf 8707709976289488486540) (lf 16175194287) (lf 11543429164) (lf 855771896439357472))) (node (node (lf 96217938927759) (lf 12685099188) (lf 3211529) (lf 1015894)) (node (lf 85231410240267290920763402) (lf 130855776862350) (lf 3457383) (lf 6789194529629104635916)) (node (lf 8486285992611741450374) (lf 62129454243941) (lf 1144039658604183652) (lf 107762072190996)) (node (lf 62125695688749) (lf 1085498367919587504) (lf 136351119769646) (lf 7231952430489609371686))))) (node (node (node (node (node (lf 286739) (lf 114360350015526) (lf 286739) (lf 286739)) (lf 797232803100295312) (lf 974965) (lf 1144009971320225838)) (node (lf 7600770206283894702214) (lf 34638576148527) (lf 3244301) (lf 16643981408)) (node (lf 15944730714125) (lf 16174948559) (lf 3408241) (lf 103363488743436)) (node (lf 2751782949) (lf 132506789404901) (lf 10603446300) (lf 720658405899059222))) (node (node (node (lf 319495) (lf 104466221613116) (lf 319495) (lf 319495)) (lf 103916265447573) (lf 8523817079) (lf 9372026952319524274228)) (node (lf 11879456911) (lf 1630279) (lf 3277089) (lf 1035941170838683726)) (node (lf 52231030448159) (lf 66526963769431) (lf 3391869) (lf 792711602964217870)) (node (lf 3959808043) (lf 1941675) (lf 16107044892) (lf 846764694902669338))) (node (node (node (lf 1253509) (lf 118761215164496) (lf 1253509) (lf 1253509)) (lf 101716906541208) (lf 16712007896) (lf 113262180548666)) (node (lf 1237015) (lf 14027399367) (lf 3391803) (lf 1035953266943115364)) (node (lf 104464276177038) (lf 69825364418591) (lf 11543814188) (lf 9530228750)) (node (lf 103915728511141) (lf 8523751535) (lf 10603905054) (lf 770074))) (node (node (lf 93468018966667) (lf 68723570860085) (lf 14093884496544365527102) (lf 13825130574)) (node (lf 5973155865) (lf 52232238784583) (lf 3424599) (lf 792710503452590092)) (node (lf 88255274414891845003001860) (lf 129757741613220) (lf 16107217008) (lf 7674593213570546450452)) (node (lf 91277957943850287122169894) (lf 17114718383) (lf 94566322274348) (lf 118757993938976)))) (node (node (node (node (lf 1335435) (lf 103365904662576) (lf 1335435) (lf 1335435)) (lf 1080961228892078224) (lf 974899) (lf 8855274923874838855732)) (node (lf 1140973581) (lf 69823216672799) (lf 3326223) (lf 136354743648356)) (node (lf 33537319477269) (lf 186924762071060) (lf 3391859) (lf 104463000387596)) (node (lf 3825606697) (lf 136905372803301) (lf 1035926877187244060) (lf 6789122477532624715798))) (node (node (node (lf 1368199) (lf 114361826410556) (lf 1368199) (lf 1368199)) (lf 103366442524820) (lf 8523800679) (lf 704566)) (node (lf 14026940557) (lf 126457260597382) (lf 3375405) (lf 113258019946574)) (node (lf 52228882915343) (lf 14564262040) (lf 3506557) (lf 720654012013346830)) (node (lf 11611234443) (lf 7584194661) (lf 1035941170838618140) (lf 936839987327189018))) (node (node (node (lf 1384593) (lf 127557845188696) (lf 1384593) (lf 1384593)) (lf 1116994424494424216) (lf 1024123) (lf 131953878499386)) (node (lf 86871620378758) (lf 15638012101) (lf 3350935) (lf 12348842040)) (node (lf 10625756950164884619280) (lf 53332287299617) (lf 1089590) (lf 720657306387431444)) (node (lf 130304007577741) (lf 7449927759) (lf 10604216350) (lf 7674593220167616217120))) (node (node (lf 11610988683) (lf 33538661785629) (lf 2089150) (lf 136353267253326)) (node (lf 14563877015) (lf 52232104501263) (lf 3375457) (lf 6493974566855176880140)) (node (lf 6641602578041397330052) (lf 108203214782563297027211302) (lf 125351037157383) (lf 101165002326036)) (node (lf 105015240155303) (lf 13577312605488510992464) (lf 1080959575597170734) (lf 7010510435711887654948)))) (node (node (node (node (lf 303109) (lf 114361021104176) (lf 303109) (lf 303109)) (lf 1482805) (lf 8121131109) (lf 125356405981236)) (node (lf 2214731789) (lf 140200551768223) (lf 3227927) (lf 15436054630)) (node (lf 18144022454295) (lf 52232641372183) (lf 3252619) (lf 127552744914956)) (node (lf 12416524455) (lf 909421) (lf 139646432886812) (lf 91269531746326))) (node (node (node (lf 335879) (lf 114361960628286) (lf 335879) (lf 335879)) (lf 31339772698647) (lf 7986798647) (lf 1015862)) (node (lf 1812111379) (lf 5436416071) (lf 3244337) (lf 1144046255204073558)) (node (lf 52231030431759) (lf 53332690001999) (lf 3408255) (lf 96766553096206)) (node (lf 12550758539) (lf 8389500973) (lf 1144046255204073500) (lf 12348489754))) (node (node (lf 1646761) (lf 105016045559979) (lf 14020088513050675347516) (lf 927843783591706682)) (node (lf 1677910037) (lf 1712325) (lf 3244369) (lf 78074720927756)) (node (lf 88521290481808) (lf 843875) (lf 12483338298) (lf 9932324884)) (node (lf 6936768500368374268044) (lf 16175194343) (lf 98967589650476) (lf 101165807632416))) (node (node (lf 43433863667727) (lf 103916399665325) (lf 3514795) (lf 15435874390)) (node (lf 12416458905) (lf 114363102445710) (lf 3514795) (lf 720652912501719052)) (node (lf 56628540203047) (lf 130857454854310) (lf 1117018060839911524) (lf 7969849205141493235732)) (node (lf 105015105872015) (lf 132507191877809) (lf 11677646894) (lf 103365099356196)))) (node (node (node (node (lf 1351813) (lf 103366441533496) (lf 1351813) (lf 1351813)) (lf 31339638464533) (lf 1024117) (lf 12080611380)) (node (lf 5436088337) (lf 4765294659) (lf 3277083) (lf 139654083887216)) (node (lf 34636831121431) (lf 12618104422856248573974) (lf 3449251) (lf 6124994650483552600078)) (node (lf 12416589993) (lf 909355) (lf 704540) (lf 114359276273686))) (node (node (node (lf 1187975) (lf 118760409858116) (lf 1187975) (lf 1187975)) (lf 66524279136309) (lf 13872496543863466164312) (lf 6443155510)) (node (lf 83417800140907063963435012) (lf 7047028805) (lf 3473719) (lf 131949717749856)) (node (lf 87971601760398) (lf 53332689936415) (lf 3539327) (lf 107761669537806)) (node (lf 97318390292621) (lf 1941733) (lf 98966650126366) (lf 104459913379866))) (node (node (lf 1812062219) (lf 12752216234) (lf 2089087) (lf 1080966172667281466)) (node (lf 2214797333) (lf 1613965) (lf 3424597) (lf 6936642381429482881036)) (node (lf 11476983971) (lf 129757943210180) (lf 1089632) (lf 720657310548230164)) (node (lf 8707709974640019669132) (lf 17114718439) (lf 11543511084) (lf 104464342564896))) (node (node (lf 96217938911371) (lf 12685099180) (lf 3227913) (lf 17046683734)) (node (lf 10404098780955983101962) (lf 1712209) (lf 3228009) (lf 7674638245168773726220)) (node (lf 1035920284480454790) (lf 66527500755045) (lf 1144039658738401380) (lf 114359142055956)) (node (lf 11215841098488869093392) (lf 8892402629997261095088) (lf 11677958190) (lf 8560118003799113007142))))))
set_option maxRecDepth 524288 in
private def p13541 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x134628b84fe8957145c25544978a2e125a260c4d1098112c626884b089c313dc27045098a16142226fc51f0a3912ee28f84ba89ab147c26f44cf899e1352209c51508251436289841288fb1434209403b88fa00ea129c45304a51156227845488d3114423447a7860e12ca23dc3bb08f501ce05680728ecb0f4c445417b805e05ea0bec02f02f9060e0178182855f00c415742b380620aca156c03105590ac601882b0830300bc0c04171803e05c2060c01d0181022601580888187007406140d1805a0342069c02d01a5022e015808a810b00ac04240878056021a067c02d019d031600e80c482df007c0b74173803e05ca152c02105491b8e22788548a670ee44574203877a080a293c08500ca0eaa27ec69d0bfe07f42f143cd8dc61d2c083878686db0f341b644bd86c211240ce84bc89f30e3c22343b5876a05940dd44c7898e0cf419c86aa898f1abc1a186b4898b1ed40818700897f03e40ac44bd888e112407d824689670f6c17d447b87b60c1c200445786ae0f4421b845688b72284293445782ee0db21b7c44f0f4d09ee20e83b303df113c22b403d8ad6113c01088af007a080c13d85630a9a151c1d9841d0a9e07bc2ab81a504d60dbc449856d098a118a1b7c2150406151c13581a5004222bc2b1841d0766113c14288b883df153c01088af0ac610741d9844f036207a4130845b0a4a14d4299825f0a0215b414885430aba218c1e681ef0ac909ee01e82030ad60084457801f042e158c2a3827102ca09ec01e836f0a0215b21b7c36f042e00f410181b111690dbe01e82910a8615ac01088af0ac6080c2a3854f04e20ecc210844f03de15941e6855d10c611ec29941ef87ba0e2c1bb81ef10f1031e3fb8773043e207a01ec56b004222bc00e803d001a007c02480c71186117c1b785630a96155c2a6835507aa069c145817b0a9e0a6c45f8433042a15940bb88050fde0d6c1b684f909fa14a428584c7097e118c11c8261047a08aa1b7c8c3089e00844578045007a003402485630a9615341aa83b3083a0f540f4817b0a9e098413b88bf08660a3410385470aca068c0bb845b0a5a14942858535096613f429981eb06de0db423482ef06f6156c14ec3db07f907a600e801f0465031e2b58021115e00f4006804902f622fc46181e9018e011c022815883d3117c02382170092091c01e800d02f6007400f829b0a96155c2a78565051605dc0f440c7808e085c0248247007a00340bd801d003e158c2a5854f0aca0a340bb80c703d31fec3b2821f0fdd031e2a7854b0aca05dc10883b308be00f4024800d02f6108400f829d018e151c0b287f0818f0a3421983d5089e006c00f81ad03b6077c0fd826108b614b4295850b0a3e12cc25e81e9047601d4063813e88b3113c22c48c3913215b2460c761020e1be245fc38b116122f60de83aa82eb21e40ba81fb03cd22ee3b086f9020e1eb243cc38b07ae0ff22aec3470ab91e9e22b840f90f2103a378c6e90de2041c3d346e98202043437448b984a6131623d84c4916f114c0d3828704a509ee13d87f6916b0a0c12c42038036007c10181a903b51ffe1d484008ffb21dc26547ed803e00843f687ff06b61ff2458c3d706ed22be1c7835e88ff145c23f803a89af135c01d4521916222bc22544eb89d6124e2908492915f03dc457450f8a52143c20948b3829a22cc24b4873816a0332242c8730909144628f8511082522ce28b84a4915b22b432945238a461212458c0f9115f02c402c48ad851218da2bfc4db061d135e23f851709ad15f62be857f00b122ae0548058915303ec02c450187ce1402236c3df08d9229e229828908ed139e28f84e6899b134426648a5897e21ee28584fc88c7114c144887a881f14cc262845108c6103c12948a390ba1492450c52909e121f61ab887c86d70aa41b542f9860e0be244fc2ff06f60fea44ec4a1093b148424e4481894e120401d44c38a2e130a44dc3c708c122661ec846a88eb11d4293447b88f6149422b489783620eaa44ac08305f50a4e0d8829304b1119e228846691270f6423844f587b621ba23bc43308c90cc623b84f4865b0c8c18d420b865a015419842098416013c104489187aa1144219828d08c5223e228842f079a118a446c35706dd117620f845c8a030a4c23643a388f614041d144fb89f614e2445c43106861182444c5270a52141a282c1550a09221e1e1886e910b0f1c441c45108c522061e0886e896b21e4299447988f212d227dc51f09f521fe0d381e690fb0aa41b7487b842a094a12ac1a7042a0952230c45108c121e629a852490ef142c25944818a06120243ac0b102b10656017819503de05ea039c01b039601ca248c49110e7148c2514871812e052a0d9c3dd00e60eec0d983aa90d70dc4165886a86e70dcc1d5486f835a0eaa436c3e1075521ae01782ae90d300bc0cb805890cf06a41e183aa8fd71fac1f687e4841f072c1074865803601ca254c523095105fe0c9802f02ba05fa431c45108660a3c234486190c2116c292847b098a143412983a1082521861cc839b0826094c288851f0991217e026832e86330c8c18c42fd87d20bf242ec535098907c60a081f1027d216e191835090b3125c28b848a90af058c0fd81ba90ab10841db827108ad214e29b824b8a52131a124c24b00a609220aac5350a65054e0a9804d02a9) (q (ReplayFast.packedGroup 6 0x3060298197018208c249dc87b111924661dd83db0f4e0bd439982c505c522561f48894917f06c4148825e914b0dec1f846e382d205820bac175117d13d60d483bd07550a3e0f784b5051d12c61de84f482e70f0c0ef817303b90ed613881a303fa1b8c1da84b10a611fbe3f78882886f10dc0bb88a506fa115a220c23f085a11021c8c3b1072121862198860892304a424848b3817222ca0a6c0d90299002604a8008881b0e74206431b88720c6a1cdc2150735120e1e38918866b025419a40e9877a03a2167c2cf0905244e1a0828e91c309c4470485f81f20cca217c0a310bd0dae1e7836a86db10bc1b644f781ae13da12ac45304a9083e0cf820e8e6701843994029804600a2162c2c5054912160518484855b0b1415648618512244c231439b834a0a24129439190c22462151c39105450e5e1cb839b11e124e616d84009153067c45440f381e6030242cc859054924de05981588973128c0a541d9874a0ea40ec44a78972129a49ac0b3097d23ce0ae88f292670f6c39ac3bb0755029e0f680a70a05124639a80b9092124261d88908926301bc47dc1af00cd131e26386c485770aec14f82e711f50abe15683e1055d00de029803690b30efc1b04385870a01aa39fc2c900b10cd602f873e829b040408b814c83c303e419a41d783ae0e9c0f0449190b2032a1acc359029502fe05f8491029521960558864925f0b34197492d80ba01aa459c0d9022e22cc066492b834201620abc0a502ad24a602d808f00f5248e1c783b907f923ee18b82aa90bf021c148848486670b441994749809a1d16028833487c30f841bb449d859e12720b7c19302dd1cfe174807a8e6b04a447447338146219238dc01b01560162179c2f3075507ce1f2847283db07b40f983aa8db3014c02a83710729061e07a80c082cf014442f415b830e056c0b344ff89fe1b6408286de8d2b192c346c2890c6115e606b80b5019515be1c0868c80d3017403444d180aa23ea25bc2cd054912160308088889b03ac09d8150887b0df434a4385890a05321acc4a10926032a0bfc23f0b21053e25b85ca81d308140d083fc818b03cc062403980aa014c1c94037809e0562014c0250e4600a401ac0ef01a100a60148731006703ac06840298e8a009c39a80290e8205fc1b483710e92248c0198035007200dc0768739087a0344069805501d2045438d814f0616129439f84d1070a0d6415240ed81da03420bfc745004e1cd4014874111ca1cfc226817f10d61ccc1b2874906b615bc1928578889b21ac06880ed0899249e07480d0924b0dc4223492386961d1a0b7c15d02dd2486056886483bf0f0c0ef4625816618921fcc3f907ee0eaa48fc02d0056051a48ec25f123706d40db8010923310cc4414917891a127a202c7ef08c1100e20283a508050dae1ab836a922b0e0c21f4913899a14fc441491191060e7c12948e391c6220a487c3b1120d0f060b683c103b124360aa8882921709b422e49098842099c0f748c78782231a483c41f08a921b6157886d055924161f488668013002400082e900f60aac247c4cf091d0b8617083aa920703c40604901899e126a47fc34f1099234602988d0800f032c003817891fb03dc0ac48f787d623da47dc05102b111c61f3829708e11e8618b87a091f30fb442848f781620834029815891eb02ac25f42dd85ba0eaa286c87b0a1923ce0c9817a893b0d74152448391ca0e24152441180ba01a407f849d0905021e03080a3010d1036206841111e3220c477c85304a505ce0cd817291db0e5c44148eb88fa1462474c05f00f5239e027804d0499239616282ae91c7137c29c426391c6098c132858891c7176c137859891c309cc2c448df81ea031246ec323017a0c3a46dc3d508d1088e05e822291b3105422c48d784ea235620f852691a70c8c1a948d1809a0832467c3d50bf516de05e85b6851f0a3c23b446787aa119a466c41f08b1130e0d481dc83f306a40fc44b78292169a120c4b709860902465c4dd0a6d23261db845486370324192831a918f05b41b048c589f6115a461c43702ee115c452c8a5047122e61ab84370a2122d6139842108b122be1cc84548ccb11f429244818902052a196c0c908720cb2312c0ab05c5183e307862504ca1992307c27304da183a450c1970301222e07b824c83a7074c1d5487982da21ce1e0836690c70fa41d544d7883e0c8c22c845b06a5086626a84df0a220c3c10c8442860b135c18248618a6e11d422a48558766107422a480580c621923fdc0f700b11fde20f8431064613be277835289e30f7c23544ef89e213bc23a81550fe311541cb84608fdf12d40f744e189c214ba374c1490fd114d623a84e485470efc151835e8a5311d428d425983620962293c3b703dd147e1f3846a8a3b0c9c426451788320ca421f451587ca11aa289c325087d142e22788608a0700ac29341b3803606ca1b5c43506d50db61ab836c89ff043c37444f7804a21ca123c0ed048d0956143825488ef114423b420f815a083a05fc015017d059e00b816680db004c0364069802601a2035c01300d5033601280cc819700940654079804601e203dc02300f505e60138178855700a4155446588a2119226ec52909b911f629a847c89c714d427144ad8a0612b2244c503091112e628184b8891b140c24644d98a061362269c50309a5) (ReplayFast.packedGroup 6 0x24f4327451786220c543d1451380621cfa0f3c3d103cd143e1ea836e89df0a24256436d911e13ec1b643cf886a0f3a1d0c4310741101e292845c86df0dbc203840b11dd101e441840706dd13a6144848289c70ec40f744bb886624420f3c287082e05dc3fe81e6895708cc117819d11150f3e1e7887c832f0e7c36183230d71064e024801f003a011c0cb40c18326030223ec8a304f501ce1d483bb00c601cc49c4463837e24821adc81306b61fca0d1c1a30c71116e145828d0c511066105884c873f0ca428c430f86460c3a186c26b073d01c603888f085430a84186440f877a0764200430d86460c3218fc4e9063d0d4622d8350881b0df41b543ff8602241c22d885a817f02dc06f80be87f710cc1cf43c587aa069c145826d081e0d7a1e0c3bb112d0e8e25a88cc86eb0e041be86c886af107c194842709dd0d4619d88d286370b4c495430b867210c444d42e5884e1182003c4970956001a111c8190eda0c2c40942058fc21f9c185876083471a942d682e50bca068c34f83b1082a115429584bb09be19fc11182050a250b960d1869f0762105413a81ef0a56135426f82e5077e138c33f42ed8362218a172c1a30d3e0ec420a827503de14ac26f85b70a2619fa102c2050c41068e18d82550caa068c4a085e483471a2c20a844f085a0edc464852d0a4a14bc43d833106ea19cc1a883c507ba0f5c3008699034605dc1ab83a3111a0bb417288a686a319cc3458415119214bc198852b09be0eec33f8327066e0d4444f843e86eb14ac26f83bb0d1610b418383db07f60dec28b431b882a113c21d82490636188413986cf08b22514295420586f6231c2db40e9840a03a21afc41f1219002615b800886ab0ee41ff43258862118a18ec3bb0dc9086620d8218863708fc31042f58e66239437242c5860e0bd212ac42d042a095421d83c104160ca4369841908a61994288852b121a11541d6859f06be168a12ac25508760f0410583290da509561aa8419085a0854229850f0a360c94221843f06f619f418d83c104aa0e0434e82c50d210c6e33e8453085a085420c850f0a360d54192843f06f6110c1bf83c104ab114c21682150832143c272831b0b561a5c2e78375054e0c742368235052e09542ff4325864a19f2162c3b905890d5645c835507761064206842d042a114c2d686a50cca243423e86929173103433f431b86760c6a162c3290832143c162447d8a56135426f84e286ab1064206842d08760854229867f0d3e0c941aa869304161b4c288850f08fa14ac28d84db0c4e0c3411f82a10c4221e42f288d50d490e1e1c3836285fb020c17e48b79146105a1e4c3c906020fba20bc215116d0b1623e851b09b60b1428b435586aa23ac20b45b78d260e0c34f4253834e094a206c419051210b410a840d0b6e19f2453c32906a1180e1f1886687ff0f5c1ff44a7894e052a220c41b0881105e20b89148b6f14641948419085a10ec10a84530672082c48c88a688d30a6c0a1446387a60d0c234439f842a0a241cb81ef073e118a2bfc10b0df114361ab850d08ad14661e0863089c710644a743c18cea15fc28c83c10d16145433482950b921a2427185b687831a242bf842d0a320a1420c85a107221a141dd86030a7214dc25d847504460f0430a46038c06225c2fc457f8d12192c28c82850b4209b4256867488c70e5c3f7439f8a4a0e7c42e84628447106411144c9834e22e212ac1a7042a10b420c85110992095412981090afd24ee1de83fc9173094c45181ee881b22e41cc839d081a115248cc5390da61442476c3b108a919961aa866510a9088e11f821104e6088a301c28d0c050d7e192841906bd21860d2886081d306740ec80e889d324ec274455f84da12b21c8c3c7072114662b0855f123a146434586310c960a244a948b9889e143c28885370a5623b228cc8b90c96157c2b0891c89c7138c28c84e508ea18c420c83c10c4e08fc30a48b98c620854344844f083211b434188b90a5624342d048f1860e24621afc47d09b614641af488182021e02340c28b07aa069c478457f88320c9423e857e828b020c0a243c18b42235c42a845508b2177c34083b104c206b444088c707820fd434248ed91da11524a9c43b041619d41928838921b09b422c48d584d62352228c0ab11f90e8622883a08c070f54441441387aa180a206c90d0a490e861d084130a22133429c891087430e84206460387a6180a44bc3dd112d01b6419882906161dca02dc05b011e01b227ac3dd09e924f614a893c87ff0e1c1ff4071860e01c2372c30705c5044e08986e491cf239c47e4745897e03e43a2437587be0dd24a8c021003e0d9a42bc3b907fe215c1b0494f864a0d7e28982c586be0c32038c3db07760bd43d382c505c601bc0388084895b085420f84ac8a170b0c23f435f86f60a841af44ad8872142a1bcc02f00620de20bcc179095a12624a6c05702f92516216821112890e1602e809702060e124a5c3bf06c525261ab89488a27106428946278832189a289c42b0a25252621a8510928f0dec463437787be0dda4a2c4190a211b8e0d586e29287007c00d81d68ebb014c02682068de71d7408386f28f9b08dc3e64941835a09dc12e493f92360972365c3830d9524f612f83a908e5096614882588c4f10ac19284428b6f0d1418d424d8b6e189a0cbc24d0461))) (q (ReplayFast.packedGroup 6 0x2cc028428f834a0a3a1d6c85d02aa085414484ba870f2314448400b8056002a1bfc0b9058201e61cf807886ef03e4197437380ee138445a436f82321b921b5c30b11960c3a1b4c7550f5204343754367850e165a1b2c7c3069a1eb21b1c72d0f9e07943e941e783fa079a1b0c91f028e05040528058833300bc0cc8058864b1e0c08087e8863723fc42442ab8f6a1f0c1f687c8853f18f414486b0851b0d341a588468027006400b80130df509ee13d86630c8a0a1c303427b84f617cc146862a84f70a2c14485ec84e3015c029832e82f3108413383fa81bb08fc216844281970a1c0bc4069811e01a203cc0dd065613ac00e4007867217da001c45b094e17aa000c189000e122c03c80010006032a129c0b906260122127c28b11b5092e11b817a84830e3c463422b852a224a110c36b09f61d920bec28d02f9002e0058664843b002c289421b801624fa108c00b1239080e00588a88403002c48d41e9801614820efc00b10d10046005801080b3002c02c417d82ee05f20c9c0db048208020bec3cf09f60c920bdc0b9053d05e6109821a82cb0ce43fb4137856a05e2092c1250b9d048e09187df0fd204dc39841258b8609ac2dd4123824a20ec0918746824b049c092873c810b02142e8833f0ce502161a0833d0b89011e023827504e6175a03bc42511b901be48784b506150146005831a80970c5c4594049822e0332023c8e10b19001624684d300f60014155404580a2013c1ca403d8016111c22581a10ff5008604b86d2803f0f0c0d7806f03b5007606e80cc80370ee41c78360801b08d42bc400b801a077c0b2800b003615b42a5854f042a0a1c00e823d086e13c42b2401d801605942a5817d0a9e15ac006801d003e08ac130847d082d006e0ef856d1132159a005c00b0aad0036005800d075e1562006c17d0042003443c8562801b007c010800d06ce158a006c547007a15ac13580770ad609ac0f48165001a01240bd80850a0e01140238287082e133429881ef082a006c2bb40478aa20ee42a9404583be011c022804900960fac1e581fd07e208741bd857d0aee0ddc1bf40858ad6092c23a841703de10542aa40778016007c010856306ca0ee41c483f30acd00f62b5801f00420eb41b383728037007c010836506f60d9c1dc856b08161054129869b09960e2443d855308ae1602005c1df0ada002c0be801d003e08cc0b2819304ee152c2a381fd007a159a005c17d02ca007400f823304ee1a440238045001624f404281510a2a152c2a085430ab601dc395801d00361b54086871882fb0594006804902fa0efc110837b040616141c3857b06fa13a42c142038406151c0b2854b0a9a08841bd838704220ed42b1422182fa159c0f4854d079615ac21083b10406151c13881fd0d45080e0b28045009205f4106836f0405086e2108267099108460be8566840709f44a1417d8a9a0124023803d049e05942b5844f0842152c2b4817d06f6086c2b182030aca153c21482110a19086e2b4817d06f6086c2a7827b0a5211020bec3630ac60594006804902fa15242b2417d82ca152c006804906d205f42a7823f04410d8e00f802106c515260bd88b0844305dc3f6421b843608821f9c1650a96151c0fe83f28a1f043408086e689d305ec1bb43f382ca152c2b285570a9e079e0d381e686ff0dfc2ba43bf83be15b21bfc38306fe16021c8c1070f69087600f802112a20d941d688a48437007400f821b043a1d8a110c01d003e1fd4110876e83bf077c2b54387803e00844a5430d84ce0c320efc41f03d2153c0ef828d07210dbe0b280450036007c02483c3035a08340ed430d85160c321acc43106721012186c1a70a1d0a3e135836e84070ee410141df8a9e159c0b281df0a95080e00f8021070d07a60b2854a83bf00f438e8891086600f42b4853909be107c11f839f088500f61dd803c82cb05940f48359040606a42a4854f0ace155c2b584e9096a0efc00d801f09c609840ef41e982ca15242a3854f077e15ac1db830d0aae07a413083f30aba0a3a1f9c8bf0a850c36219830c877f107c2b543af803e00841df4173878e0fc20b2c01f004215340b98165077e158a0b2c1650a8d05ce2a4801b001a007c0d482030ace1cbc2b183c302e6076c13081fb0ad60ebc1e3801b004209ec296850907e60bfc171472f803e0084439438b8716111a1dfc3bf06cd0d8e1dc836282cb059400e801f0a8202f43b1471d832615322bac3810ae911761d8845c8dcb04bc09487928dbf1cbc096871c8a93147c2b643b387620eca1ffc6df0eb6040c3a943b3866e0ffa1b9c3b3076e15221acc27703d10196044800f00ca0dcc4a682b0853f045c06c835882f30a7c15540cb82f2032a369c10312591b3e02081588d93245c07f433381ea0cca361c0f1126d055e09c81568d73074439944a7851217c20ffc0e3013a129c0ff46a387e2222427145e58bca1a7a349c0f710e9068e0d186a28cab195414386388d23012402282068bcb18040fe85e48cdb0b4418443fd874e0ea41fe466585a222aa2dbc5190d0d15ce3a182ef108115c6424884505d21d1a17cc3db006200ac17c452f8e221f0c083877e85cb0f4c17241f383e61a7c34283390cf107ce0f9852f052a193a297c5150b9619b41a2867883e7146c32781f30b960d142b88573123907ce0f9866c8a37) (q (ReplayFast.packedGroup 6 0xb3417181cb039212141198247027d06f639a8201037a09fc4028112837b06f40e7811283e305141da816704e208340f880ef065e0b540f880ed089105160a283b507ca0cbc077813f0b420f9419780f508f60bf41e4873309ea1212192c3250f8d05162d083b5008219d434586890d0a10c41d8841f08aa14940aa889b110a0514142821085fb19d434583430cd1051613881670cea1a2c34486850c9610c41a183c70762107c1e2826d0cd21fbc2fc828505fa102c0a243f381260fca14fc29f0cb60d0c32c429f853e0fec1a1863e82571b0435986bf0c8213bc32f411f8256047c3ee413582621ea409a87868317062c0c787f8811f0ebc047873083330b2c36c8198863b0c7422e8055864619f2026c055009a0c2218ec3230cf10a3618e828d09390c7614687e6853b0a7411682cf063912de3d6834b0f8d04ae08f812a893b1fa41a487e4826304b4098879088af115c33f83370ce5047e41d811f0f450cae18882b906550df635f86bd070e0df435d42dd815e201416e412b8f5604ac3c94491886210cc31f448f86460ca6194867a88fb1a242d082730c290f3620f840484d709141e64047808e16ac2f1826f0c3d09a613582690bb609d4329426b8b32162413585aa88af0cf419c8666886f1a242ef82750b410fc61f885b8885b1efc3bc81070e190ffe3e38715020e1e0a1e4c3c90ebe1bdc08387aa870f190c35e83870c090fc62cd82550b2d079639181e50f2d0f9616a82d108050a761dd829c879b090c02c43c9877e1f1a1c9c6950d150dbe3bd870f020e1f0207bc0f70ed90d763dd8709020e1dd2001c0030caa10da173c76702021eba08cc1190a890b163998146855f04540a942938a4612e2024c0b900910546450815084a70394129404981b20122131c3b1079108b61ed82c483a702cc184415f90da057c1574173909223e440d416b910a14140b9415191e608b2043c0870f5a1e5409687e8810f0ffc08b811b0f45007e0c38035003e0b6c28a801f010e054408c816b0b0e145400f808702a213c40e9816b0232098c2e2427988b61f52131c2e7094d054600f80ab01f205ac0a8412985ce15cc2b84001825200020b6c27f04fa0744118416b82d611c400f8515090a04fa0b5c8f5003d026604a80a10e6d00061e68000803f007c105403991760efc1b78756803f007c07d846b0a2a0fac4978098803f00e4117801e807305b41f5851f02d6082428a846b006a02641f881670cda022c01c416d82d611bc14a827e82d70fac28a846b003e026416683a9074a13c428f826303b608940b5816d0726112200fc515003e0fac2358099059a147c131c8d1065d079e24e8448803f09e423583a9074a007c0ee83eb0a2a0fc428f84f10226098c0f3427988d60ea41d2801f03ba0fac28a83f1022609e20f3c5890b32162c2d281e70b2109e623785150525007e1f5851508d602641f2816708de145428f842d08d60e9404484b706ba007c13c442d852a059c0454099874a026417143e585ae00d41f5851508d60fc401cc11900710d761ae84bc8133059c3364039806a0fac28a846b07e204fc166846b07520e94278851503a6147c1f582710b0e0cbc0c080e101f600e41ae809903b60f921f8c3a502ce10b41f84293852a0a4a1ffc78b02421f1a134c26904da178a1e6c79f100e08dc41043af8122025c36b43918202043c3dc40e188ae0aac24781010975026604c847d075e03841ff82e90fa10e0e08381090e0d0dbe08686ec83570f0c0d581da8003205c40388210f3e1d0c04980db000104ce1c1884a82531d0c3e181290f3d0476380871707da1c4208cc13302321ca408e878a81ff227407f411982320dba070c0e109220ffc1c887cd079912ee3b683ed0f09129e3f2877f02021f0a248c3ff075e1e3424887a4891f0aac22b81010efd097e12f827e88fb1ecc3b581010fa5116e3b681010f69115e3f587d485f71ccc17d443d8c1a182c12a861c87e7036c1f943ff887a143c08186dc85270a0c149858b0b0e0a0c2d5859d0b3e1624023834503fa2032021c1ab002101060218041065d0fce11b800087e319b417141cd839a22f2089c3ff07e20fcc089874e887b143c3a8431b8b0e170c13685ce82ff16a40bf858c84cb09941398652839f06fc0e783aa81c30c6c07041d385920ac20e0c1c103a50dd6180862c81370dd436586c68133026c04c40e181c21d2c06d875887070e0c2b7868e8137027404d40998136028404c86f487cb16f40fe85ba846b08d40bd4383870610f2043c0a300c2115c0434023804a008a17dc3e505f5110608b811f02421efa18dc0df0881008e01380230e3d0a36146831a81c3038406f80d70f1d026e04d8097013e1bfa04dc6ef01361f4a220c0e301b21d320b8c1710461067e01580a300b1066e0cd819f04610de61f183788297037c0a5402f805e110222bc47101111106008815d046510de0018600885b03e4497442985d20cd42478136831320040c4880a881703bc10e41918322142a1ffc3f1022213fa131c2630b190fce084810b0db50fc637883fe879f0efc379400183ca00021dfc10302021b821b7c11702361c821b2c3650f8d04ce099836f0dbd04ce392878702661eaa1dac167097d0ebe36a8719020e1c9a1c8c6fd0ed2041c3d842e78ae20bac173874081ef0e44380405181ee) (ReplayFast.packedGroup 6 0x5c16f835a802f202c0d08157057e06743f98017009e015c02981df0ff2009c01b87d50586205c04f8185027200ec254811502b6085c02a848085870b6c0ab42bf903a0b0c15f82d9902e0b644094157806e06f440581a1103a055c15f88130342067402b885882af04540c2880b009e015c02981df0ff2009c0ce87f3002e00dc3ea8701012e12043ea813981b2037c165879881ef0c4c40d407b81d6054c0ac89030eda1ed405b881b015602cc07b807b102d0266075815680f7045409c87370132017c17586c900f50b2e493876c8517099c2cc41319036046c3da41278e2a1be41a58712819f0a2c1b3404d809a033a04ac397075a101a002c09505d2001208fc11f024e04c2163c3bd10dd0ace0fe85f0856313c42d2417d8b3a167c0be85a4854709b4328402f805e1b8a09ac26d0c9d04c608f8131026a11043c44127824e04d2150c5a90b220a7e12a8598817f040405f4131823604c214ec33b0659099621a831e83ff063c0ff41db844a076a065c71301961e0212cc8f3046107e6247818a803b126400e40c5882a03120c5c1f90fcd06260c58188839716fc2e6823f0b81058e0e5826504b21d82082c10502c5044621388e30885006600a80190ef90416082857f0f59041608281110dd90a3e3eb87b702061c0a13dc40308020b2c1eb82b084df1a8430f823f0c6d09961c881090f59023e1d7808f0df1098e41d8839069220da12cc1050ead091e1a483ed109d0906120881684870d3c44087c48483205439b881308521ed2119c3a70ffd08b615c82bd107907e63e281030e2507560e281d50755066604a82eb11d105ae054816a808b06641b88044839b1ddc08487bc82d70bc40b5410d821a1f620ddc48508d106be1a7837e821b1dc40868704834b194411f862882d70b1c184415f81f60cba0a2c03f0d9d03763ae88748197041c3e240818c8e19bc12a862c80ab01540408612818b0e04476888904c5020602a861f0256032c19b805501ba18641548055018a020449e827d0c1a09b4159882a81bb0154062893d08da183430582850abd032e040861100ab015433e80c5127a11c444c86490bee19e41d880cb0c5d015606e8145018a24f413e826500aa226434e405582560cdc00f805510610516040867101bb0dcc09540c5818a184c062861f018a0204095862108ae18443b285390a6e14f426a84750662215430b83b30c36037430e8415064e05141a9810f061d0376299841f0541031606280810256115c0d180dd0cce19f433d816b0289037606281a3010204ac0af86710d421d9420d83270a72137c06e863682bf108445a852b0a4a137c0aa87650cde0c9c06e862c818b0204095845701860c941ff88f508a2112a021c1af008502f6193841b01b9020628a8081025602f414180470416123c41940bd818a0692040c0bd03760eec18382f9096608b4478808105460e3c0af8010837702f4062c1bb02560c1c44a84b1045a0a9c06285f70c920f1433e40c5867210c418c84e509ce137429c807708ca17a4145860c817b07340d286130bba09bc05e82830ee6237c062844a834b0f0c0e681bb0cfa19e430983b1116a14940aa81a50c920c3448285f6834b0bb40d241cd83f204ac0dd8339008e07320fcc12b03760ce4218890503f214940aa830b119e11820fcc339046609f441a81f90c1e243c30f4233835a0974061826107fe0c9418e88f510990836132860d04da187a101c81b03f72024411874707e61e8a0fcc339086202f403b842509b60dac0aa864f049e17ea0e6c283106906ee310812b0d4a0dcc33f41a58c5e22442fb416b84e6184a0b1c7db0e0e040c3dc414585ca12d446c412b8b42006e00d893d00360514344864b08e217e43188417099a14c41af401b8b421a2c00d8163128222fc0958491040605ac34485f90bbe0edc1ea83cc82d7158417e82011265058e095801b02d60a0c23e82590922058c17c821a82d7006c23e812b092212c427a816382c614dc23a88cd0d11058e20980d1110504ae33a8685003610c41018689078e0ec420f87ef01a30a14041c91f042101f6419879b062620d2020c3bb0f4e0bd4116401b8c96010403e86b50d8a10c42db8643051208540a28681075a0e841cb8605095e109421183dd0c461aec00d838f0482058c2f38861034a215c1e981bb05ba1abc0fd829c80fb1a2c136841f07f618c2020c68b00820a1403e865f0cb619841e38431110614dc23a890e80fb1a243428041050a09b41d883c709220342020c5b700821a2c0a28393104e20ec13f827d025601f426383e9010607340fc412b892204ac1e383b101a3107c3f7407d86fa251c1c340418082051412380d106f20f8c121844706f60e341c4826b00fa08340b58684841b1ad436286610c861aec4568215046505ae34583b109220f1c106841d0cba1a34147816b0bc207ec0fc4243828a09f41c9882681a3091c020827b104e09f41228243088e03441c68360848f0104225423388460e82106c3c709220ec43f784e3080a0a7c296850907de0bfc44a40418082082a101c47d128210da0f8c3bf1181073e21c82150a21072e3b987db02021ee20dec4c50fa90516344826d0c950106020801f11321a12020c5a104e2059c02081f1028a0ed40de41c9879e0da20dec3bb030e06f41fb83db07ba0fd422482070406)))) (q (q (ReplayFast.packedGroup 6 0x19f207bc67f0c5e0a2432440f58566176a071c0e30b21031e0a080c681cb191c2fa82870c59024e1438215034e11e426081eb10fe08e411d8093031e064a071c2890736214c23b40df8d52195c12a863a80db09a403640db8e1a1c241a4870a81af1ddc3ba83490ef1031e08f8040817701540bf40a7844a22840b0409787520e940ed81dc800f180405380070bee0d1c04b40a788ca10c42fb4085814e1642038c28d025501b613f805c808302ec2e885c90b9e161c02085c5010a171c024c41f02ca10c43b280c70a6e0c3c23a810f119901062e780bb0ba201242e485c700de172c1ed8307058e0f043d3807100da010205dc5c90b9e14542e285c70766035a024c0bb0092035e44c85ca8177173c20f85d10b860c6c1fd85c08093172402485d10b8e01bc2e740498b92171c191801f0b9e107c48783b30a56171426a830f01760124092858702a609fc08682db05f501262e783b30b8a0ec42e189050b7a161c02485c0818f136c26a81550a561fc205fc05502a502d61dd82e2814f16b40be858a812b0a2410a843301290036104800c813f08b441f82b51085022e04583db0a05027622981ce802f027400b409183aa08ba03ec80505c101e63e081090ef501b61dc80a706a901ae179848480bb0174419806b106a0d2441780e501bd01ae02e806d00fa024402e883300da1e6c0728773016a01e4036879b00d620d2048c05d10660b0415e882f05ae20a2035c12d0f710176036879b00ba01ac07a87da80d70abc02ec05d00da1e6c072877300d60b34164882d012213dc18b8834812320a4417806d0f36126426982bb106901ae1bb806a800b0adc002406b8f721f6c072877302020174417809f00da1e6c0af817b00da1e6c3ed80e50ee60404417809f103e08d44138237100602fc10b80db018d017602e89350fb5017607180910f7201b43cd811705b61c1c02e80e50ee6035c149806a81c71ee407280e30ee503d6090883481cb240c3ed883501ca0d2c0c3883281cb01b43cd87db106a048404bc12b0b9101b601987db106a03dc0368035106501b601987db01ca0c8407a88350a3216dc493806d01f220b415c832b09da136416b8097105d03e615688e5059e24941f04097813e0c0a048c09701221c1a07ac0f5025600cc3ed883501ef0d341a5882f10660b44077832e81eb249c019883501ea0cfc0b1858681eb00cc3ed88350b92046c3dc40e385b60e0a06fc2d700d9024604f809d012220bc407873b0e660f0c0df82f303da121206dc15d02de23cc0ca81b903c607fc00540af815e0162064c0c9068a0aa41324089828e0504052808881b30d4448740cd86821ba2050c0a106090146119805107f9030613a852680870854264402b8056010a028c02b00a102f6015826a807b00ac01e40b980560842054c02b0435028e015871a811b00ac100407b805607a2008c02b00210166015805880eb00ac1008734805b00dc268839480570514015802d023200b4015813e80cb213428b884480af08242f2800a80a716a415186a0809f18a41368590809722dc22c404984da22dc485403f878621b201dc58f0b2602f42da40318c2618bc11f867a804f03040c04025884a2522010c20d0b560834145820d0b1900563eb87b70236208a006c4fd001700343ea800b02a500360068819002a061c22d4017813e025c0248816802b04c40058586801b04c4005881b06961722005c7b500621f540058701001a148c010400b802a002c40c80310faa014c3cc81150f6a06bc16d8816802b014c3cc800b01ee2062006c49500162064029879900621f543da82531035002e01887d5001a009c01f8737002e002c07a876d00621f5408a87b504f20b6c38080970042148c027400d80a61e6401f8737002e045400a8817001603d407d876d101600940068579102208dc3fc81f7009613dc01d8814809702a40b582f107760192012c76d00621f5424984a1004a025c024c2db0e010096029879900621f540a687b4802b206c029879900921db400a80310faa027c06c80250f6a09e40a6804b094a2054164815f10160644125881d10d61fe2024c81b0f6a03d401887d500a61e6406c811500ae014c3cc803f0e6e00c43ea80170146067c10e82cd102a204c18b82bb12020122029c2cb00621f5406f80bb10361ed408a80531032088c1a582df00af0e143804053807e1cdc3da80310faa040440d801701de002c40b834d0b4100fe3da8075006204fc493803e809f128c0a5403f80621f543b68279012204540a5803104f2045402f876d016e03fa018c81b00f61e6400b811500a6206407c80310e6e00ac052800b043a016440b8815059a0c5c40982bb099e126c01f403180a6206403d879900620c5c40a82c906ed00c603a80531032045401882d1059a0b24120403180f61e643da8053103203e400b81150062016449a808d102e0bac474848b092e00fe27b89030ed900c603d87990f6a02e408a8031007e205417780570932013c47e880a80af12342698929066a04dc16c870080a71ed403d8799022a014c40b83210d860b5c111405386260d241bf40178f6a014c00b82db0256009e0138816802f005c08a8701006e1f540de80e30042148c251887080a700dc3ea404f80f61e6406d8115019a00ee18b881a804f0d3440d4017901606740d08157103a) (q (ReplayFast.packedGroup 6 0xfc04688bf1282001c00680dd01b2012c09b812501d2033c01881290d4e0dec356807f06d900fe036802b007e00c417b812901bd01be0358153010601b42688377006e00ac01f806f013200c407b804680df009402a8147126203ac008887501460312021c6570d5618ec02186ac80d7005c030804d004a145409584710602039433386710c8e157c1ba40658556042c08e40258b56167c0128065009601bc03585890b3a0edc064876480df01ac012845f00ca012c0918075010901ae03280610b5901962d5859f0b4201bc012804d0b5900c601880650f3a0c4c421404f809e12aa034c37b118e026a030c0fb08d5007600e802080bf01e402e4047802e031c04180251206011c41b82db06dd011e041812b004a031c0a380a505fe035c02383490f7a073408388fd104a05b406d40478106008401280c7028e029421688fd00c20b1411881690021007600a8046802f054c02080d3010d005600a80831282030c14289410492007403b80950b1a005449e82910182017c09e80170b5a0f2c3eb85a90836024c088401780d225041248115003a06b40dc80e3011601ac08d876f0fae1c0c00b80b70821022e4a08249003a1684045882080d32504124801d0f6d017e00a809500ee2504124801d0372045412887b70ede1ce405b805f01fa127c2468489013a01a441082db0e0500560208941049200740a98014812b250402a80410492007405f801480ef250400e8249104501d6074888680af0f0c02b809704ee219c14d40578152130c14d400d808201d403b800d012a03441d8828500ae002c05d800703fa176424180c98a6e11d448340bb81a203d4005409580820a44036400d80ee010400682910ca501de128806c80eb01340364031854e145c3d08064803b01d400e803080eb01dc064804d00e90076137843d003a069203bc1490176072c0d1861d04de18d43438077012905260d1826f0a3202ec0e5834106ae05240bf40c9809a03ea025c0c900950516115804a809b0fac026406380c6012a006c3eb00190026004804a80a3014402540b5816a012a09cc2c70095015e1f5805680eb01d4025402d87d600b209bc27b009504d6119804a82630fac0b5412f87d6074a096c38b009501161f5804480e701cc02541258e6a012a091c4f500950486499804a823f248c025411b87f2012a08cc4f90095045e299804a821f11ec025410d8366012a084c3eb041d04061f5839481ff0f7402540fb87b2012a074c3d70095038e1de804a81b30eec02540d187d60822067c403009501de139817e800f01dc11580cf0a4a05540688006819f17fc2c5805511ae25042ea40c987b601d2060c0c1127a1802060c0d10192162c2ff845f0bfa175420a80c1096a001a064c58b1282015203bc04d009618042ff812b00de17da026c501127a01342c580cf0192033c0268077127a012c02080d90bed033e02685f880ef17fc026c46f052a14542788041009a19a4341863100ee19d2026c46f052a1454020804b003e054c043804d051903260a48040818b05a40d54049867a012204ec12f033102561d189128097031404e82510d3a012c34f85a7026a0254319404b8b4e1a7404e84710bf6094420f8135009618ca04ec09d04c202a4327409d83e6032404e86850d3a053c26b85d28193146c0f9864f0d3a107c22c852502aa14ac26a80c9117e0312064c09d00820324041828508ce11dc2f740c98d3a1a1420f86b700ae0c3c4a0824c818b010404ec6790d0a04540a7868506460cec1a984f309ce0a74319409386961682045c823069a1f5a027c1c70461010e1368094804b167c01285ad00860ce42d040438b56107c2d580250b5a10c4021858b0b32093c29b8475009e1024457404f8086162c2cc80250b5a10c41278539013a1642021c0250b5a168419c804309ea16b42cc826901c61622021c043120a01b2021c5a7004a16b42d585990b3a1d9429b84751212163402188d50b11010e3b2853b10f6180c2d28221081a0312012c51f004a169c021858702a6013c049806d0e920ef404582990245013e0218587004a169c2d0833b0126013a012c0250b41013e28e85a8804b16ac0218587004a1642021c46f0b32164410a82850192169c00f804308e2162c2258447047a0dec46182b0808703242d58599019e0a1414b85a70b5216442c583b1082a013c02140cf819214542d080cf0d3616c419383370831033e2d585a10a2a033c1d985b2819f16ac1d885a108da145420a842b064e013c0f7852b09be10fc1c083b30b5d032604982a0818b251c2d1409380da22641de81b90b3203142c581a708760fac06785ab0b2216b4219889107aa05e429d853f10ee024c0ba81770b49031627a806c815f0314326404f853e013a03fc6a702ee18ea023c283008e017203bc17707a20322010c02104fa0172031c1d903ae103c074893b05a602ba01dc29b03ea07dc03f8161002100be007802e800b0c540024025921e14d414e401d8b6e10f41098267089e1094466852b09aa009403b801d007605e4256804b050a0fc423983e707be182201dc267119a14ac26a80770b29007621e842504ce233429584d5061e01dc2278213004a137c1058323085608643138399073a1b4410f83590d9a0fc401d828107be0702004c23300c6118a002c0050012007207cc64904da) (ReplayFast.packedGroup 5 0xce00e825b005f09a402e402980520ea4002802d00130b74004402d802600e2014c01d003e001400ac01502460184001401d800a0184009801d005212ac0b1402984ae0a6c0d4827e803f004c02f8013000a01cc1b74013802e03cc48181870896006c01e82db03f1003631686370c7201243174005805e004c00285b7001a007c026802102a6134401b827f0a2a11c4278812f11ee04040058173118e091c099400d805e001402685b70042004c006815311ce134401b81150a2a04f409d829700ba04bc27888f702a2040400581fb0002019447a8246801b0014026802f001a014c02e400d80ba001428a8029005e16dc0068671005a0cdc002804d01f100b6002804d004200bc2368069002600b4428400d800a01341368647000a11b40064029807e0012006c02f000a01342db826d015d001601785b7000a004c16d885f12060ffc065819706720ca2002c02f001a00a402a801300da239c002887501e2013a002c013005e1d140148013006604f4006829b005e010409d88e70b6e0454002803b0345010644a8028800b21243d18747109a080c0b98005008a211201dc339067a010a019c02f001a16dc014803300062254040830110920cf40d14033802600bc2db874504c500360148115005e005400680b88053054c009c02f0b6e00a40178013009a010406681a2805300bc0098015022a00340414013805e16dc0198017005e16dc01082d705b6041401c82290666089c009812703160a3c25b80e702061fa43f087cb057a063401481310fc60c441944029822a00a4398808f028611fc00684870372016a01ac313073e19ea017c017025601540178035044e00ec22888fd076a02cc065852f06920ffa01dc03905be0b6c08480e1094e11141218204806b005c02a844908960b540c3823106ee00e400b8115005e074435c800d028500be01a80f3005d00d60178187089500be0b1815300ba045401d8055005e058c2688037006a056405180a511f6004201ac055048a00d201fc04d04d100ee006825b04d100d60128017045e0152018c03105fe005c0388187006200940b1818705fe00c400b803d004a01540b38035059a02f40f38230806b005c17f806b006200f40128055025609c40b3818706ca00d401d844904620b5402c80ef027e1ae40f8403580aa045405c88bf1282081c01a800d021e04fc21780b4807703b41128141007604fa01ec5b70067082c146403189a20ddc0a9806b05fe00c401f8377007a00cc0528146807f00940a98055022a134401b844b007a01ec0558057001a046415280b4806313441bb802502a6015408a806b05fe01bc142813d0276))) (q (ReplayFast.packedGroup 4 0x40028122800f001c000801700aa250400480050242002c07f81bb003d002e00280090249001e00280608003004c003803909a20ddc00b8055002a09fc45f80050002002412f813d000e04b400580a700ce0042005c44b0001001e00b8013002a000400582db000a0154399800904fe051445f8007009600c4092801b01d2009c0068363015a0102006c01305ce00340bb866b0d3219dc02486968017001402a886508a20b7c0078117006e05c2000c0150012004c002801d0506097c01087330156219403e810d01b204842268041001e03a40c1802305b60b7c09b845111ea056400c809f0002002c0c4812901aa0282010c01504fe0a0c004825f003a004c00b88e709a222fc09d813d07fe096406e80070016079401a81e101950076009803905b600f200ac00904ba00ba004c01507520014004801d0059005600e83a9000a04e40918015038a018400fc0130536000c0e44015800a0ea409c8021003a00540098113037e070c048824500c500760158015002e0154009801f003a09fa00fc013002e015400f8693045d007e0028051045d00761d48005036a06c401b80dd023e01440b84015800a007400f8015006609fc0d881b70052007401d803e8083066c103403f800a005c0ac80dd01d6043c044403b8052001405880b30269) (q (ReplayFast.packedGroup 1 0x2504268800901c6018414d800306ee0034312800b02b10036000800702a601544a08009000a0184001829b0062004c16f82d706b9002e07580468013) (ReplayFast.packedGroup 0 0x25000a0004003815300aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13541 : (runProg 6 (evenMask 217) (s13541,get4 s13541 0) p13541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h42 h64 h77 h78 h91 h96 h102 h106 h109 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have u110 := (R (R (R u109 (R (R Z2345 u77 77) u101 101) 109) u111 111) u125 125)
  have u105 := (R (R (R u109 (R (R Z2347 u77 77) u101 101) 109) u111 111) u125 125)
  have u46 := (R u110 Z2348 110)
  have u112 := (R u110 (R u109 (R u102 Z2376 102) 109) 110)
  have u126 := (R u110 (R u109 (R u102 Z2382 102) 109) 110)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u41 := (R u105 Z2083 105)
  have u107 := (R u121 (R u109 (R u105 Z2121 105) 109) 121)
  have u97 := (R u121 (R u109 (R u105 Z2126 105) 109) 121)
  have u73 := (R u121 (R u109 (R u105 Z2128 105) 109) 121)
  have good : Claims4 f s13541 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7587 u64 64) u128 128),(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1208 u32 32),(R Z2909 u128 128),(R (R Z5246 u32 32) u96 96)⟩,⟨Z322,(R (R Z1551 u78 78) u126 126),Z3355,(R (R (R Z5632 u32 32) u96 96) u112 112)⟩,⟨Z653,Z2038,Z3801,(R (R Z6828 u64 64) u128 128)⟩,⟨(R Z968 u91 91),Z2671,Z4694,(R (R Z7166 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z7722 u64 64) u128 128),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1305,(R u57 Z2953 57),(R (R Z5351 u32 32) u96 96)⟩,⟨(R u4 Z353 4),Z1712,Z3469,(R (R (R Z5650 u32 32) u96 96) u126 126)⟩,⟨Z712,Z2242,Z3866,(R Z6914 u111 111)⟩,⟨(R u68 Z1016 68),(R u53 Z2732 53),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R (R Z7286 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z7822 u64 64) u128 128),(R u68 Z161 68),(R u68 Z161 68)⟩,(R Z1420 u32 32),(R Z3074 u64 64),(R (R Z5490 u91 91) u112 112)⟩,⟨(R (R (R Z488 u73 73) u78 78) u106 106),(R u4 Z1836 4),Z3579,(R Z5849 u112 112)⟩,⟨(R (R Z754 u77 77) u111 111),Z2411,(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z7021 u64 64) u128 128)⟩,⟨Z1107,(R u117 Z2786 117),(R (R (R Z4953 u32 32) u91 91) u96 96),(R (R (R Z7369 u64 64) u77 77) u128 128)⟩⟩,⟨⟨(R u65 Z202 65),Z1500,(R Z3232 u64 64),(R (R Z5570 u112 112) u126 126)⟩,⟨(R u4 Z560 4),(R u110 (R u102 Z1970 102) 110),Z3713,(R (R Z6747 u64 64) u128 128)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2608 u113 113) u122 122),(R (R (R Z4444 u32 32) u96 96) u112 112),(R (R Z7081 u64 64) u128 128)⟩,⟨Z1128,(R u117 Z2844 117),(R (R Z5121 u32 32) u96 96),(R (R Z7467 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z7631 u64 64) u111 111) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1230 u96 96),(R u57 Z2916 57),Z5304⟩,⟨Z330,Z1566,Z3376,(R (R (R (R Z5636 u32 32) u96 96) u112 112) u126 126)⟩,⟨Z658,(R Z2081 u112 112),Z3829,Z6850⟩,⟨(R u4 Z976 4),Z2694,(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z7179 u77 77)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z7747 u64 64) u128 128),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1331,(R u57 Z3001 57),(R (R (R Z5418 u32 32) u91 91) u96 96)⟩,⟨(R u68 Z367 68),Z1782,Z3489,(R Z5722 u107 107)⟩,⟨Z716,(R u42 Z2254 42),Z3875,(R (R (R Z6931 u64 64) u77 77) u128 128)⟩,⟨(R u117 Z1053 117),(R u117 Z2745 117),(R (R (R Z4835 u32 32) u78 78) u96 96),(R Z7298 u77 77)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u68 Z166 68),(R u68 Z166 68)⟩,(R (R Z1442 u91 91) u96 96),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z5512 u32 32) u96 96) u107 107)⟩,⟨Z512,(R u68 Z1853 68),Z3593,(R Z5860 u126 126)⟩,⟨Z762,Z2459,Z4166,(R (R Z7036 u64 64) u128 128)⟩,⟨Z1114,(R u53 Z2809 53),(R (R (R Z4984 u32 32) u96 96) u112 112),(R (R (R Z7397 u64 64) u77 77) u128 128)⟩⟩,⟨⟨Z249,Z1508,Z3237,(R (R (R Z5601 u32 32) u96 96) u112 112)⟩,⟨(R u68 Z574 68),Z1984,Z3721,(R Z6769 u77 77)⟩,⟨Z895,Z2613,(R (R Z4458 u32 32) u96 96),Z7107⟩,⟨Z1154,(R u117 Z2848 117),(R (R Z5195 u32 32) u96 96),(R (R (R Z7487 u64 64) u111 111) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u97 97),(R (R Z7659 u64 64) u128 128),(R (R (R u65 Z34 65) u73 73) u97 97),(R (R (R u65 Z34 65) u73 73) u97 97)⟩,(R u57 Z1239 57),(R u57 Z2927 57),(R (R Z5341 u32 32) u96 96)⟩,⟨(R u4 Z339 4),Z1593,Z3413,(R (R (R Z5641 u32 32) u96 96) u126 126)⟩,⟨Z666,Z2194,Z3837,(R (R Z6873 u64 64) u128 128)⟩,⟨(R u4 Z990 4),Z2704,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z7193⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7760 u111 111),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R (R Z1338 u89 89) u122 122),(R u57 Z3011 57),(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112)⟩,⟨(R u68 Z377 68),(R Z1816 u107 107),Z3534,(R Z5737 u112 112)⟩,⟨Z721,(R (R (R Z2291 u106 106) u107 107) u112 112),Z3879,(R (R Z6945 u64 64) u128 128)⟩,⟨(R u117 Z1064 117),(R u53 Z2755 53),(R Z4855 u78 78),(R Z7332 u77 77)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z7852 u64 64) u111 111) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1447,(R u57 (R u53 Z3116 53) 57),(R (R Z5518 u32 32) u96 96)⟩,⟨(R (R (R Z543 u73 73) u91 91) u107 107),(R u68 Z1862 68),Z3620,(R (R Z6565 u64 64) u128 128)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z2475 u46 46) u64 64),(R Z4346 u91 91),(R Z7056 u77 77)⟩,⟨Z1119,(R u53 Z2819 53),(R (R Z4990 u32 32) u96 96),Z7427⟩⟩,⟨⟨(R u102 Z270 102),Z1518,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z5606 u32 32) u96 96) u126 126)⟩,⟨(R u68 Z583 68),Z2010,Z3759,Z6783⟩,⟨Z913,Z2649,(R Z4606 u107 107),Z7132⟩,⟨Z1163,(R Z2881 u64 64),(R (R Z5222 u32 32) u96 96),(R (R Z7500 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z7681 u64 64) u128 128),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1291,(R u57 (R u42 Z2949 42) 57),(R (R Z5347 u32 32) u96 96)⟩,⟨(R u4 Z346 4),(R (R Z1600 u91 91) u96 96),Z3427,(R (R Z5646 u32 32) u96 96)⟩,⟨Z707,(R Z2210 u41 41),Z3858,Z6889⟩,⟨(R u68 Z1006 68),(R u53 Z2722 53),(R (R (R Z4813 u32 32) u78 78) u96 96),(R (R Z7237 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z7790 u64 64) u128 128),(R u4 Z147 4),(R u4 Z147 4)⟩,Z1363,(R u57 Z3015 57),(R (R (R Z5442 u32 32) u91 91) u96 96)⟩,⟨(R u1 Z398 1),(R u4 Z1827 4),Z3548,(R Z5815 u107 107)⟩,⟨Z736,Z2407,Z3883,(R (R Z6991 u64 64) u128 128)⟩,⟨Z1076,(R u117 Z2780 117),(R Z4902 u78 78),(R (R (R Z7361 u64 64) u77 77) u128 128)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z1495 u89 89) u125 125),(R (R Z3181 u46 46) u64 64),(R Z5535 u112 112)⟩,⟨(R u4 Z551 4),(R u102 Z1963 102),Z3692,(R Z6732 u77 77)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z2560,Z4398,Z7071⟩,⟨Z1124,(R u117 Z2834 117),(R (R (R Z5089 u32 32) u91 91) u96 96),Z7448⟩⟩,⟨⟨Z302,(R (R Z1547 u78 78) u96 96),Z3339,(R (R (R Z5621 u32 32) u96 96) u107 107)⟩,⟨(R u68 Z590 68),(R Z2026 u101 101),Z3786,(R (R Z6792 u64 64) u128 128)⟩,⟨Z938,(R (R Z2665 u113 113) u123 123),Z4683,(R Z7142 u111 111)⟩,⟨Z1179,Z2901,(R (R (R Z5240 u32 32) u96 96) u112 112),(R (R Z7577 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z7596 u64 64) u128 128),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1212,(R Z2910 u128 128),(R Z5261 u112 112)⟩,⟨Z327,(R (R (R Z1552 u78 78) u96 96) u126 126),Z3372,(R (R (R Z5633 u32 32) u96 96) u112 112)⟩,⟨Z654,(R Z2052 u38 38),Z3823,(R (R Z6838 u64 64) u128 128)⟩,⟨(R Z969 u91 91),Z2677,(R Z4702 u126 126),(R (R (R Z7171 u64 64) u111 111) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1311,(R u57 (R u42 Z2954 42) 57),(R (R Z5401 u112 112) u126 126)⟩,⟨(R u68 Z361 68),(R u102 Z1750 102),Z3470,(R (R Z5651 u32 32) u96 96)⟩,⟨Z713,(R u42 Z2243 42),Z3868,(R (R Z6916 u64 64) u128 128)⟩,⟨(R u53 Z1027 53),(R u53 Z2736 53),(R (R (R Z4832 u32 32) u78 78) u96 96),(R (R (R Z7291 u64 64) u111 111) u128 128)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z7826 u64 64) u128 128),(R u68 Z163 68),(R u68 Z163 68)⟩,Z1435,(R Z3075 u64 64),(R (R (R Z5492 u91 91) u112 112) u126 126)⟩,⟨(R (R (R Z491 u73 73) u78 78) u106 106),(R u4 Z1837 4),Z3583,(R Z5851 u112 112)⟩,⟨(R (R Z755 u77 77) u111 111),Z2418,(R (R Z4070 u32 32) u96 96),(R (R Z7026 u64 64) u128 128)⟩,⟨Z1108,(R u117 (R u102 Z2789 102) 117),(R (R Z4966 u32 32) u96 96),(R (R (R Z7387 u64 64) u77 77) u128 128)⟩⟩,⟨⟨(R u65 Z207 65),Z1505,(R Z3233 u64 64),(R Z5571 u112 112)⟩,⟨(R u4 Z563 4),(R u102 (R Z1973 u101 101) 102),Z3716,Z6749⟩,⟨Z864,(R Z2609 u113 113),(R (R Z4446 u32 32) u96 96),(R (R Z7094 u64 64) u128 128)⟩,⟨Z1129,(R u117 Z2845 117),(R (R (R Z5125 u32 32) u96 96) u126 126),(R (R Z7473 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7642 u64 64) u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1232 u96 96),(R u57 Z2918 57),(R (R (R Z5314 u32 32) u91 91) u96 96)⟩,⟨Z332,Z1568,Z3385,(R (R (R Z5637 u32 32) u96 96) u112 112)⟩,⟨Z660,(R u42 Z2151 42),Z3830,Z6851⟩,⟨(R u4 Z978 4),Z2697,(R (R (R Z4771 u32 32) u78 78) u96 96),(R (R (R Z7187 u64 64) u77 77) u128 128)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z7751 u111 111),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R Z1335 u89 89),(R u57 Z3002 57),(R (R Z5424 u91 91) u112 112)⟩,⟨(R u68 Z371 68),Z1787,Z3501,(R (R Z5723 u107 107) u126 126)⟩,⟨Z717,Z2267,Z3876,Z6934⟩,⟨(R u117 Z1056 117),(R (R u117 (R (R Z2752 u101 101) u113 113) 117) u125 125),(R (R (R (R Z4836 u32 32) u78 78) u96 96) u126 126),(R (R Z7304 u77 77) u111 111)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z7842 u64 64) u128 128),(R u68 Z167 68),(R u68 Z167 68)⟩,(R (R Z1443 u91 91) u96 96),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z5514 u32 32) u96 96) u112 112)⟩,⟨Z514,(R u68 Z1854 68),Z3594,(R Z5866 u126 126)⟩,⟨(R Z779 u32 32),Z2461,(R (R Z4202 u32 32) u96 96),Z7038⟩,⟨Z1116,(R u53 Z2810 53),(R (R Z4987 u32 32) u96 96),(R (R Z7410 u64 64) u128 128)⟩⟩,⟨⟨(R Z250 u38 38),Z1509,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R (R Z5603 u32 32) u96 96)⟩,⟨(R u68 Z577 68),Z1986,Z3725,(R Z6770 u77 77)⟩,⟨Z901,Z2634,(R (R (R Z4462 u32 32) u96 96) u126 126),Z7112⟩,⟨Z1155,Z2859,(R (R (R Z5209 u32 32) u91 91) u96 96),(R (R Z7488 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z7666 u64 64) u128 128),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,(R u57 Z1242 57),(R u57 (R Z2929 u41 41) 57),(R (R (R Z5343 u32 32) u96 96) u107 107)⟩,⟨(R u4 Z340 4),Z1594,Z3422,(R (R Z5642 u32 32) u96 96)⟩,⟨Z669,Z2196,Z3839,(R (R Z6877 u64 64) u128 128)⟩,⟨(R u68 Z999 68),Z2715,(R (R Z4808 u78 78) u91 91),(R Z7199 u111 111)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z7762 u64 64) u128 128),(R u4 Z144 4),(R u4 Z144 4)⟩,(R (R Z1339 u89 89) u122 122),(R u57 Z3012 57),(R (R (R Z5439 u32 32) u91 91) u96 96)⟩,⟨(R u68 Z378 68),(R (R Z1817 u97 97) u107 107),Z3540,(R (R Z5798 u107 107) u112 112)⟩,⟨Z723,(R (R Z2293 u107 107) u112 112),Z3880,(R (R Z6958 u64 64) u128 128)⟩,⟨(R u117 Z1065 117),(R u53 Z2758 53),(R Z4856 u78 78),(R Z7337 u77 77)⟩⟩,⟨⟨(R u68 Z171 68),Z1469,(R u57 (R u53 Z3123 53) 57),(R (R (R Z5519 u32 32) u96 96) u126 126)⟩,⟨(R (R (R Z545 u73 73) u91 91) u107 107),(R u68 Z1863 68),Z3647,(R (R Z6685 u64 64) u128 128)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R (R Z2477 u46 46) u64 64),(R Z4354 u91 91),(R Z7058 u77 77)⟩,⟨Z1120,(R u53 Z2820 53),(R Z5025 u107 107),Z7428⟩⟩,⟨⟨(R Z275 u78 78),Z1519,(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R Z5607 u32 32) u96 96)⟩,⟨(R u68 Z586 68),Z2013,Z3760,Z6784⟩,⟨Z914,Z2658,(R Z4608 u107 107),(R (R Z7136 u64 64) u128 128)⟩,⟨Z1165,(R Z2883 u64 64),(R Z5228 u112 112),(R (R Z7511 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1299,(R u57 Z2950 57),(R (R Z5348 u32 32) u96 96)⟩,⟨(R u4 Z347 4),(R (R Z1601 u91 91) u96 96),Z3430,(R (R Z5647 u32 32) u96 96)⟩,⟨Z709,(R Z2212 u41 41),Z3859,(R (R Z6900 u64 64) u128 128)⟩,⟨(R u68 Z1008 68),(R u53 Z2725 53),(R Z4825 u78 78),(R (R Z7256 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z7795 u64 64) u111 111) u128 128),(R u4 Z158 4),(R u4 Z158 4)⟩,Z1367,Z3052,(R (R Z5455 u91 91) u107 107)⟩,⟨Z440,(R u4 Z1831 4),Z3566,(R (R Z5841 u112 112) u126 126)⟩,⟨Z737,Z2408,Z3884,(R (R Z7000 u64 64) u128 128)⟩,⟨Z1098,(R u117 (R u102 Z2782 102) 117),(R (R Z4908 u32 32) u96 96),(R Z7364 u77 77)⟩⟩,⟨⟨(R u1 Z176 1),(R (R (R Z1496 u77 77) u89 89) u125 125),(R Z3183 u46 46),(R (R Z5552 u107 107) u112 112)⟩,⟨(R u4 Z554 4),(R u110 (R u102 Z1965 102) 110),Z3707,Z6733⟩,⟨(R u1 Z814 1),Z2576,(R (R Z4426 u32 32) u96 96),Z7072⟩,⟨Z1125,(R u117 Z2835 117),(R (R Z5102 u32 32) u96 96),(R (R Z7452 u64 64) u128 128)⟩⟩,⟨⟨Z303,(R (R Z1548 u96 96) u126 126),Z3341,(R (R (R Z5622 u32 32) u96 96) u107 107)⟩,⟨(R u68 Z592 68),(R (R Z2027 u101 101) u111 111),Z3787,Z6798⟩,⟨(R Z964 u91 91),Z2666,(R Z4686 u126 126),(R (R Z7144 u64 64) u128 128)⟩,⟨Z1182,(R Z2906 u128 128),(R (R Z5243 u32 32) u96 96),Z7579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z7597,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1221,(R Z2911 u128 128),(R (R Z5296 u112 112) u126 126)⟩,⟨Z328,Z1553,Z3373,(R (R (R Z5634 u32 32) u96 96) u112 112)⟩,⟨Z655,(R Z2053 u38 38),Z3826,Z6843⟩,⟨Z970,Z2690,(R Z4714 u126 126),(R (R Z7172 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z7736,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1325,(R u57 (R u42 Z2956 42) 57),(R Z5413 u126 126)⟩,⟨(R u68 Z365 68),(R (R Z1762 u97 97) u106 106),Z3471,(R (R (R Z5652 u32 32) u96 96) u126 126)⟩,⟨Z714,(R u42 Z2245 42),Z3873,(R Z6917 u77 77)⟩,⟨(R u53 Z1032 53),(R u117 Z2737 117),(R (R (R Z4833 u32 32) u78 78) u96 96),(R Z7295 u77 77)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u68 Z164 68),(R u68 Z164 68)⟩,Z1436,Z3098,(R (R Z5493 u91 91) u112 112)⟩,⟨(R (R Z492 u78 78) u106 106),(R u68 Z1848 68),Z3589,(R (R Z5852 u112 112) u126 126)⟩,⟨(R Z756 u111 111),Z2419,(R (R Z4072 u32 32) u96 96),(R (R Z7030 u64 64) u128 128)⟩,⟨Z1110,Z2806,(R (R Z4980 u32 32) u96 96),(R (R (R Z7391 u64 64) u77 77) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z1506,(R Z3234 u64 64),(R Z5582 u126 126)⟩,⟨(R u4 Z564 4),Z1978,Z3718,(R Z6764 u77 77)⟩,⟨Z882,(R (R Z2610 u113 113) u122 122),(R (R Z4450 u32 32) u96 96),Z7098⟩,⟨Z1135,(R u117 Z2846 117),(R (R Z5126 u32 32) u96 96),(R (R Z7478 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7649 u111 111),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1233 u96 96),(R u57 Z2920 57),(R (R Z5327 u32 32) u96 96)⟩,⟨Z334,Z1571,Z3386,(R (R Z5638 u32 32) u96 96)⟩,⟨Z663,(R (R u42 (R Z2157 u41 41) 42) u46 46),Z3833,(R Z6853 u111 111)⟩,⟨(R u4 Z984 4),Z2700,(R (R (R Z4786 u32 32) u78 78) u96 96),Z7190⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7753 u64 64) u128 128),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R (R Z1336 u89 89) u122 122),(R u57 Z3003 57),(R (R (R Z5432 u32 32) u91 91) u96 96)⟩,⟨(R u68 Z372 68),(R (R Z1813 u97 97) u107 107),Z3503,(R Z5724 u107 107)⟩,⟨Z718,(R (R (R Z2289 u106 106) u107 107) u112 112),Z3877,Z6940⟩,⟨(R u117 Z1058 117),Z2753,(R (R (R Z4837 u32 32) u78 78) u96 96),(R (R (R Z7306 u64 64) u77 77) u128 128)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,(R (R Z1445 u91 91) u96 96),(R (R Z3103 u123 123) u128 128),(R (R Z5516 u32 32) u96 96)⟩,⟨Z515,(R u68 Z1859 68),Z3596,Z6381⟩,⟨Z780,Z2463,(R (R Z4262 u32 32) u96 96),Z7042⟩,⟨Z1117,(R u53 Z2817 53),(R (R Z4988 u32 32) u96 96),Z7411⟩⟩,⟨⟨(R Z251 u38 38),Z1510,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z5604 u32 32) u96 96)⟩,⟨(R u68 Z580 68),Z1988,Z3729,(R (R (R Z6778 u64 64) u77 77) u128 128)⟩,⟨Z908,Z2635,(R (R Z4466 u32 32) u96 96),(R (R Z7117 u64 64) u128 128)⟩,⟨Z1158,Z2878,(R (R Z5215 u91 91) u112 112),Z7490⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z7672 u64 64) u128 128),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u57 Z1248 57),(R u57 Z2947 57),(R (R (R Z5345 u32 32) u96 96) u112 112)⟩,⟨(R u4 Z341 4),Z1595,Z3424,(R (R Z5644 u32 32) u96 96)⟩,⟨Z705,Z2198,Z3841,(R (R (R Z6882 u64 64) u111 111) u128 128)⟩,⟨(R u68 Z1002 68),Z2717,(R (R Z4810 u78 78) u91 91),(R (R Z7201 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z7767 u64 64) u111 111) u128 128),(R u4 Z145 4),(R u4 Z145 4)⟩,Z1347,(R u57 Z3013 57),(R (R (R Z5440 u32 32) u91 91) u96 96)⟩,⟨(R u1 Z389 1),(R u4 Z1822 4),Z3543,(R (R (R Z5800 u107 107) u112 112) u126 126)⟩,⟨Z724,(R (R Z2294 u106 106) u112 112),Z3881,(R (R Z6970 u64 64) u128 128)⟩,⟨(R u117 Z1067 117),(R u53 Z2760 53),(R (R Z4871 u78 78) u107 107),(R (R (R Z7342 u64 64) u77 77) u128 128)⟩⟩,⟨⟨(R u68 Z172 68),Z1473,(R (R Z3179 u46 46) u64 64),(R (R Z5520 u32 32) u96 96)⟩,⟨Z546,(R u68 Z1864 68),Z3651,Z6719⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R u57 (R u53 Z2512 53) 57),(R Z4358 u91 91),(R Z7059 u77 77)⟩,⟨Z1122,(R u53 Z2821 53),(R (R Z5060 u32 32) u96 96),(R (R Z7433 u64 64) u128 128)⟩⟩,⟨⟨Z281,Z1520,Z3331,(R (R (R (R Z5618 u32 32) u96 96) u107 107) u112 112)⟩,⟨(R u68 Z587 68),(R (R Z2024 u101 101) u111 111),Z3762,Z6787⟩,⟨Z917,(R (R Z2660 u113 113) u123 123),Z4674,Z7139⟩,⟨Z1169,Z2892,(R (R Z5236 u32 32) u96 96),(R (R Z7521 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z7687 u64 64) u128 128),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,Z1300,(R u57 Z2951 57),(R (R Z5349 u32 32) u96 96)⟩,⟨(R u4 Z351 4),(R (R Z1604 u91 91) u96 96),Z3441,(R (R (R Z5648 u32 32) u96 96) u126 126)⟩,⟨Z710,(R Z2213 u41 41),Z3860,Z6902⟩,⟨(R u68 Z1010 68),(R u53 Z2726 53),(R (R (R Z4827 u32 32) u78 78) u96 96),(R (R Z7277 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z7802 u64 64) u128 128),(R u68 Z159 68),(R u68 Z159 68)⟩,Z1394,Z3072,(R (R Z5457 u91 91) u112 112)⟩,⟨(R u42 Z459 42),(R u4 Z1833 4),Z3575,(R (R Z5845 u112 112) u126 126)⟩,⟨Z739,Z2409,Z3885,(R (R Z7008 u64 64) u128 128)⟩,⟨Z1104,(R u117 Z2783 117),(R (R Z4924 u32 32) u96 96),(R Z7365 u77 77)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z1498 u77 77) u89 89) u125 125),(R (R Z3184 u46 46) u64 64),(R Z5566 u112 112)⟩,⟨(R u4 Z555 4),(R u102 Z1966 102),Z3708,Z6736⟩,⟨(R u65 Z840 65),Z2602,(R (R (R Z4434 u32 32) u96 96) u107 107),Z7073⟩,⟨Z1126,(R u117 Z2836 117),(R (R (R Z5118 u32 32) u96 96) u107 107),(R Z7458 u111 111)⟩⟩,⟨⟨Z315,(R (R (R Z1549 u78 78) u96 96) u126 126),Z3352,(R (R (R (R Z5623 u32 32) u96 96) u107 107) u126 126)⟩,⟨Z620,(R (R Z2029 u101 101) u111 111),Z3789,Z6818⟩,⟨Z966,Z2667,Z4690,(R (R Z7151 u64 64) u128 128)⟩,⟨Z1186,(R Z2907 u128 128),(R (R Z5244 u32 32) u96 96),Z7580⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7622 u64 64) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1229 u96 96),(R u57 Z2914 57),(R Z5297 u112 112)⟩,⟨Z329,Z1564,Z3375,(R (R (R Z5635 u32 32) u96 96) u112 112)⟩,⟨Z657,(R u102 Z2059 102),Z3827,(R (R Z6847 u64 64) u128 128)⟩,⟨(R u4 Z973 4),Z2693,(R (R (R Z4738 u32 32) u78 78) u96 96),(R Z7173 u77 77)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z7740 u64 64) u128 128),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1326,(R u57 Z3000 57),Z5414⟩,⟨(R u68 Z366 68),Z1765,Z3472,(R Z5720 u107 107)⟩,⟨Z715,Z2248,Z3874,(R Z6920 u77 77)⟩,⟨(R u53 Z1038 53),(R u117 Z2741 117),(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z7297 u77 77)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z7836 u64 64) u128 128),(R u68 Z165 68),(R u68 Z165 68)⟩,(R (R Z1441 u91 91) u96 96),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R Z5510 u32 32) u96 96)⟩,⟨Z493,(R u68 Z1851 68),Z3591,(R Z5855 u126 126)⟩,⟨(R (R Z757 u77 77) u111 111),Z2420,(R (R Z4138 u32 32) u96 96),(R (R (R Z7035 u64 64) u111 111) u128 128)⟩,⟨Z1113,(R u53 Z2808 53),(R (R (R Z4982 u32 32) u96 96) u107 107),(R (R (R (R Z7396 u64 64) u77 77) u111 111) u128 128)⟩⟩,⟨⟨(R (R Z225 u77 77) u101 101),Z1507,(R Z3235 u64 64),(R (R (R Z5599 u32 32) u96 96) u107 107)⟩,⟨(R u4 Z566 4),Z1982,Z3719,(R Z6767 u77 77)⟩,⟨Z888,(R (R Z2611 u113 113) u122 122),(R (R Z4454 u32 32) u96 96),Z7101⟩,⟨Z1151,(R u117 Z2847 117),(R (R Z5176 u112 112) u126 126),(R (R Z7482 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z7651 u64 64) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1234 u96 96),(R u57 Z2922 57),Z5336⟩,⟨(R u4 Z335 4),Z1572,Z3390,(R (R Z5640 u32 32) u96 96)⟩,⟨Z664,(R (R u42 (R Z2159 u41 41) 42) u46 46),Z3835,(R (R Z6855 u64 64) u128 128)⟩,⟨(R u4 Z987 4),Z2703,(R Z4794 u78 78),Z7191⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z7758 u64 64) u128 128),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R (R Z1337 u89 89) u122 122),(R u57 Z3010 57),(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107)⟩,⟨(R u68 Z373 68),(R (R Z1815 u97 97) u107 107),Z3527,(R (R Z5736 u112 112) u126 126)⟩,⟨Z720,(R (R (R Z2290 u106 106) u107 107) u112 112),Z3878,(R Z6943 u111 111)⟩,⟨(R u117 Z1059 117),(R u53 Z2754 53),(R Z4854 u78 78),(R Z7326 u77 77)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z7848 u64 64) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,(R Z1446 u96 96),(R u57 (R u53 Z3110 53) 57),(R (R Z5517 u32 32) u96 96)⟩,⟨(R (R Z540 u73 73) u91 91),(R u68 Z1860 68),Z3613,(R (R Z6529 u64 64) u128 128)⟩,⟨(R Z783 u32 32),Z2472,(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z7053 u77 77)⟩,⟨Z1118,(R u53 Z2818 53),(R (R (R Z4989 u32 32) u96 96) u126 126),Z7417⟩⟩,⟨⟨(R u102 Z264 102),Z1517,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R (R Z5605 u32 32) u96 96)⟩,⟨(R u68 Z581 68),Z1995,Z3758,Z6781⟩,⟨Z911,Z2639,(R Z4599 u107 107),(R (R Z7127 u64 64) u128 128)⟩,⟨Z1160,(R Z2880 u64 64),(R Z5218 u91 91),Z7492⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z7677 u64 64) u128 128),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1288,(R u57 Z2948 57),(R (R Z5346 u32 32) u96 96)⟩,⟨(R u4 Z345 4),Z1599,Z3425,(R (R (R Z5645 u32 32) u96 96) u126 126)⟩,⟨Z706,Z2207,Z3854,(R (R Z6883 u64 64) u128 128)⟩,⟨(R u68 Z1004 68),(R u53 Z2721 53),(R (R Z4812 u78 78) u91 91),(R (R Z7226 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z7786 u64 64) u128 128),(R u4 Z146 4),(R u4 Z146 4)⟩,Z1349,(R u57 Z3014 57),(R (R (R (R Z5441 u32 32) u91 91) u96 96) u126 126)⟩,⟨(R u1 Z392 1),(R u4 Z1825 4),Z3547,(R Z5813 u107 107)⟩,⟨Z725,Z2406,Z3882,(R (R Z6981 u64 64) u128 128)⟩,⟨(R u117 Z1069 117),(R u53 Z2762 53),(R Z4900 u78 78),(R (R (R Z7352 u64 64) u77 77) u128 128)⟩⟩,⟨⟨(R u68 Z173 68),Z1475,(R Z3180 u64 64),(R Z5533 u107 107)⟩,⟨(R u4 Z548 4),(R u110 (R u102 Z1961 102) 110),Z3691,(R (R Z6730 u64 64) u128 128)⟩,⟨(R (R Z809 u96 96) u112 112),(R u57 (R u53 Z2518 53) 57),(R (R Z4370 u32 32) u96 96),(R (R (R Z7067 u64 64) u77 77) u128 128)⟩,⟨Z1123,(R u117 Z2833 117),(R (R Z5075 u32 32) u96 96),(R (R Z7443 u64 64) u128 128)⟩⟩,⟨⟨Z301,Z1531,Z3337,(R (R (R Z5620 u32 32) u96 96) u107 107)⟩,⟨(R u68 Z589 68),(R (R Z2025 u101 101) u111 111),Z3763,(R Z6790 u111 111)⟩,⟨Z935,(R (R Z2661 u113 113) u123 123),Z4682,Z7140⟩,⟨Z1172,Z2895,(R (R (R Z5238 u32 32) u96 96) u107 107),(R (R Z7530 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z7696 u64 64) u128 128),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1302,(R u57 (R u42 Z2952 42) 57),(R (R (R Z5350 u32 32) u96 96) u126 126)⟩,⟨(R u4 Z352 4),(R u1 Z1663 1),Z3446,(R (R Z5649 u32 32) u96 96)⟩,⟨Z711,(R Z2215 u41 41),Z3861,Z6904⟩,⟨(R u68 Z1013 68),(R u53 Z2729 53),(R (R (R (R Z4829 u32 32) u78 78) u96 96) u107 107),(R (R Z7282 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z7811 u64 64) u128 128),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1398,(R Z3073 u64 64),(R (R (R Z5474 u91 91) u107 107) u112 112)⟩,⟨Z461,(R u4 Z1834 4),Z3577,(R (R Z5848 u112 112) u126 126)⟩,⟨(R (R Z753 u77 77) u111 111),Z2410,Z3886,(R (R Z7015 u64 64) u128 128)⟩,⟨Z1105,(R u117 (R u102 Z2785 102) 117),(R (R Z4939 u32 32) u96 96),(R (R Z7367 u77 77) u111 111)⟩⟩,⟨⟨(R u1 Z186 1),(R (R (R Z1499 u77 77) u89 89) u125 125),Z3211,(R Z5568 u112 112)⟩,⟨(R u4 Z557 4),(R u110 (R u102 Z1968 102) 110),Z3710,Z6738⟩,⟨(R u65 Z849 65),(R (R Z2607 u113 113) u122 122),(R (R (R Z4442 u32 32) u96 96) u112 112),(R Z7079 u111 111)⟩,⟨Z1127,(R u117 Z2843 117),(R (R (R Z5120 u32 32) u96 96) u112 112),(R (R Z7460 u64 64) u128 128)⟩⟩,⟨⟨Z321,(R (R (R Z1550 u78 78) u96 96) u126 126),Z3353,(R (R (R Z5624 u32 32) u96 96) u107 107)⟩,⟨(R Z621 u45 45),Z2030,Z3795,Z6823⟩,⟨(R Z967 u91 91),Z2668,Z4692,(R (R Z7162 u64 64) u128 128)⟩,⟨(R Z1203 u32 32),Z2908,(R (R (R Z5245 u32 32) u96 96) u126 126),Z7586⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13541 ok13541)
