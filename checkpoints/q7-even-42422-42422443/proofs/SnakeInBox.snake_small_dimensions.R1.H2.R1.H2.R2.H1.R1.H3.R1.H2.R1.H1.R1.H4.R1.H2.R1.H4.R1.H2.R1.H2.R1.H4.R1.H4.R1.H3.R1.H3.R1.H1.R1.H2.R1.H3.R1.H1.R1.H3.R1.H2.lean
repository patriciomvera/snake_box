import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s25497 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 810734803405406238) (lf 548869) (lf 548869)) (node (lf 8412526040113556504708) (lf 1026919679140855860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 1022435875957178438) (lf 5436465223) (lf 5436465223)) (lf 2023651)) (node (node (lf 1384601) (lf 138547525812278) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 1080990361923141710) (lf 1433647) (lf 1433647)) (node (lf 5973401623) (lf 6124994650483552600078) (lf 5973401623) (lf 5973401623)) (lf 1720444884832141422)) (node (node (lf 1812127763) (lf 138547525812344) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 1022425976460066828) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 82466593570838) (lf 57731139018789) (lf 57731139018789)) (lf 3211569)) (node (node (lf 120409073868947) (lf 10604183582) (lf 120409073868947) (lf 120409073868947)) (node (lf 1035937878814244998) (lf 15234203680) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2056363) (lf 91263223595046) (lf 2056363) (lf 2056363)) (lf 3391845))) (node (node (node (lf 1204359) (lf 918828890909671468) (lf 1204359) (lf 1204359)) (node (lf 3825541159) (lf 983094) (lf 3825541159) (lf 3825541159)) (node (lf 1080978823225868432) (lf 666609712812425228) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 8389566549)) (node (node (lf 11476885643) (lf 1026932874152804428) (lf 11476885643) (lf 11476885643)) (node (lf 11216124826914795094032) (lf 9371972926716181774420) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 66526426865737) (lf 882783596853854222) (lf 66526426865737) (lf 66526426865737)) (lf 3514795)) (node (node (lf 83418980732527781374738436) (lf 12080021532) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723570810925) (lf 124809334865934) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407277777095) (lf 7305793441184017317910) (lf 131407277777095) (lf 131407277777095)) (lf 3391803)) (node (node (lf 33537319477261) (lf 117659287601196) (lf 33537319477261) (lf 33537319477261)) (node (lf 14564270279) (lf 124809335046180) (lf 14564270279) (lf 14564270279)) (node (lf 16175177933) (lf 127550328635440) (lf 16175177933) (lf 16175177933)) (lf 3408241))) (node (node (node (lf 1351813) (lf 981880385204600878) (lf 1351813) (lf 1351813)) (node (lf 3959808043) (lf 12483231802) (lf 3959808043) (lf 3959808043)) (node (lf 14698602707) (lf 990876589812301836) (lf 14698602707) (lf 14698602707)) (lf 8523800679)) (node (node (lf 918828891648401540) (lf 116557159006292) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339638579221) (lf 131956025983066) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733373595) (lf 693635708623208468) (lf 121510733373595) (lf 121510733373595)) (lf 3178773)) (node (node (lf 118207768879251) (lf 15435874332) (lf 118207768879251) (lf 118207768879251)) (node (lf 13624713411) (lf 1044959918052671508) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642281) (lf 91263223513120) (lf 66528037642281) (lf 66528037642281)) (lf 3162439)) (node (node (lf 10671579279) (lf 7822257252446690033710) (lf 10671579279) (lf 10671579279)) (node (lf 14698520779) (lf 124807723647024) (lf 14698520779) (lf 14698520779)) (lf 7449731119) (lf 3219847))) (node (node (node (lf 335897) (lf 12080021511) (lf 335897) (lf 335897)) (node (lf 26941055082509) (lf 1026932873280389196) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 1044912086343614476) (lf 119311307530437) (lf 119311307530437)) (lf 1007707)) (node (node (lf 5435957263) (lf 1089656) (lf 5435957263) (lf 5435957263)) (node (lf 1098977826827436180) (lf 139654083887216) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6107619359) (lf 747678906030800916) (lf 6107619359) (lf 6107619359)) (lf 3244321)) (node (node (lf 3825475609) (lf 954849988058726430) (lf 3825475609) (lf 3825475609)) (node (lf 117111747289283) (lf 1022407285701640218) (lf 117111747289283) (lf 117111747289283)) (node (lf 811083) (lf 1044943972181000224) (lf 811083) (lf 811083)) (lf 3490133)) (node (node (lf 55528357404707) (lf 9297996781644673400884) (lf 55528357404707) (lf 55528357404707)) (node (lf 114912724082829) (lf 15235514424) (lf 114912724082829) (lf 114912724082829)) (lf 1085498367919587536) (lf 95666437472284)))) (node (node (node (node (lf 548871) (lf 10604306462) (lf 548871) (lf 548871)) (node (lf 88858040197222780681601030) (lf 12482723894) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364581849158054887438) (lf 124809335406672) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 2056403)) (node (node (lf 1138699) (lf 981886982274367546) (lf 1138699) (lf 1138699)) (node (lf 11142328842871013457958) (lf 8486466160781729382484) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 119311441748167) (lf 7231799294908138962958) (lf 119311441748167) (lf 119311441748167)) (lf 2089213)) (node (node (lf 12013707411) (lf 810742494416699420) (lf 12013707411) (lf 12013707411)) (node (lf 94905178115550791936065562) (lf 1022399588314824718) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 130307766132933) (lf 936831191234117654) (lf 130307766132933) (lf 130307766132933)) (lf 3326257)) (node (node (lf 981886983952621714) (lf 95669054717996) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4899528773) (lf 124808529051680) (lf 4899528773) (lf 4899528773)) (node (lf 7584194661) (lf 1044926379994841126) (lf 7584194661) (lf 7584194661)) (lf 3359079))) (node (node (node (lf 1335435) (lf 11543085063) (lf 1335435) (lf 1335435)) (node (lf 7046766629) (lf 126451891093558) (lf 7046766629) (lf 7046766629)) (node (lf 5839167571) (lf 666609714691473420) (lf 5839167571) (lf 5839167571)) (lf 16980549861)) (node (node (lf 24740957921293) (lf 1105998) (lf 24740957921293) (lf 24740957921293)) (node (lf 3959857203) (lf 9371927891819419615318) (lf 3959857203) (lf 3959857203)) (node (lf 12691900403601495359512) (lf 1044913185855111182) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3227913)) (node (node (lf 117110136283283) (lf 1135006070465789980) (lf 117110136283283) (lf 117110136283283)) (node (lf 1532079) (lf 124804502126612) (lf 1532079) (lf 1532079)) (node (lf 131407143297191) (lf 747682204565684250) (lf 131407143297191) (lf 131407143297191)) (lf 3522875)) (node (node (lf 18144022454295) (lf 126455380754476) (lf 18144022454295) (lf 18144022454295)) (node (lf 15638012101) (lf 137999849848870) (lf 15638012101) (lf 15638012101)) (node (lf 15906676909) (lf 120959432949820) (lf 15906676909) (lf 15906676909)) (lf 3359091))) (node (node (node (lf 188423) (lf 1035923580733145134) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 1144026463994495052) (lf 11745468587) (lf 11745468587)) (node (lf 14698569875) (lf 936825693675978764) (lf 14698569875) (lf 14698569875)) (lf 17114783975)) (node (node (lf 81605370651179753903570950) (lf 14362402902) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 31339638464533) (lf 9372026973210245202010) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224362949183415074970) (lf 738671705165398036) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3293461)) (node (node (lf 7895918115861830975622) (lf 17046683676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8338874188302428700867) (lf 1022407285433204758) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080992019110461640) (lf 4026925088) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342663)) (node (node (lf 1297054836638023696) (lf 11677581358) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1679437) (lf 124809065988144) (lf 1679437) (lf 1679437)) (lf 16040911023) (lf 3441021))) (node (node (node (lf 1106053) (lf 1135006071070359604) (lf 1106053) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 1026937269984591950) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 134704738771141) (lf 882782497342455820) (lf 134704738771141) (lf 134704738771141)) (lf 2056411)) (node (node (lf 3288604689) (lf 17046741118) (lf 3288604689) (lf 3288604689)) (node (lf 31339772796951) (lf 1135032458745413732) (lf 31339772796951) (lf 31339772796951)) (node (lf 8523538511) (lf 936830091722686484) (lf 8523538511) (lf 8523538511)) (lf 3260709)) (node (node (lf 14563877015) (lf 10603839518) (lf 14563877015) (lf 14563877015)) (node (lf 7822338331541218279556) (lf 137999044542490) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958125) (lf 1044953867785797664) (lf 1958125) (lf 1958125)) (lf 3227993)) (node (node (lf 88255274414891845003001860) (lf 116560312827956) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724033677) (lf 124808529051708) (lf 114912724033677) (lf 114912724033677)) (lf 958515) (lf 102263507337244)))) (node (node (node (node (lf 286739) (lf 86870479274014) (lf 286739) (lf 286739)) (node (lf 783718705347707014) (lf 1026937269984591926) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 62127843418129) (lf 127558584336488) (lf 62127843418129) (lf 62127843418129)) (lf 1728691)) (node (node (lf 1812062219) (lf 12483354682) (lf 1812062219) (lf 1812062219)) (node (lf 11745419407) (lf 126458065109076) (lf 11745419407) (lf 11745419407)) (node (lf 1108004270019068102) (lf 693632410088325134) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3162371)) (node (node (lf 14161207443) (lf 1135001672419213340) (lf 14161207443) (lf 14161207443)) (node (lf 1126002723126591642) (lf 1022408384407977998) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9003074085041039229124) (lf 747680004737122326) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3522869)) (node (node (lf 18143888236565) (lf 9297969755648862617644) (lf 18143888236565) (lf 18143888236565)) (node (lf 5436416069) (lf 16846127136) (lf 5436416069) (lf 5436416069)) (node (lf 8389501029) (lf 4026990640) (lf 8389501029) (lf 8389501029)) (lf 3539303))) (node (node (node (lf 1597603) (lf 1135001673023848492) (lf 1597603) (lf 1597603)) (node (lf 11342766245) (lf 116560715481146) (lf 11342766245) (lf 11342766245)) (node (lf 5839151171) (lf 8559955859918876213260) (lf 5839151171) (lf 5839151171)) (lf 16443547829)) (node (node (lf 81000834017453136398098436) (lf 138547391594574) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12550840499) (lf 138552827412566) (lf 12550840499) (lf 12550840499)) (node (lf 119311374647496) (lf 7674593210272011567118) (lf 119311374647496) (lf 119311374647496)) (lf 3178765)) (node (node (lf 954862087049461892) (lf 13690830876) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2089135) (lf 124804502323220) (lf 2089135) (lf 2089135)) (node (lf 9076843046387410583718) (lf 972862187813437466) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309885)) (node (node (lf 2214846487) (lf 139649520484396) (lf 2214846487) (lf 2214846487)) (node (lf 8560262142083443769540) (lf 1022435873809694758) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584211047) (lf 120960775290940) (lf 7584211047) (lf 7584211047)) (lf 3506547))) (node (node (node (lf 1237127) (lf 1135002772669693998) (lf 1237127) (lf 1237127)) (node (lf 11745452195) (lf 9371927886321861476428) (lf 11745452195) (lf 11745452195)) (node (lf 46734814781461) (lf 738667308729532428) (lf 46734814781461) (lf 46734814781461)) (lf 66528440164409)) (node (node (lf 711647915559436422) (lf 15301910628) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 93091568025198314593337364) (lf 138553766936676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103053766861) (lf 936830091722489876) (lf 139103053766861) (lf 139103053766861)) (lf 3227927)) (node (node (lf 1253401) (lf 1080990361923141660) (lf 1253401) (lf 1253401)) (node (lf 46734412161093) (lf 1022424877619511318) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080992019110232232) (lf 107756703416352) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3457359)) (node (node (lf 11208532131) (lf 119858445107246) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 15234203704) (lf 44535388872717) (lf 44535388872717)) (lf 13577312605488510992464) (lf 3359103))) (node (node (node (lf 1646727) (lf 116557158711350) (lf 1646727) (lf 1646727)) (node (lf 95119232770189) (lf 14630469710) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406084) (lf 1044912086343712780) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 14020088513050675347516)) (node (node (lf 14026940559) (lf 125352379449349) (lf 14026940559) (lf 14026940559)) (node (lf 11437512780695877238806) (lf 1022401787203895308) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1859683) (lf 972858889278554132) (lf 1859683) (lf 1859683)) (lf 3227943)) (node (node (lf 32437673631771) (lf 9298113863140357341214) (lf 32437673631771) (lf 32437673631771)) (node (lf 1630279) (lf 1022435873004388378) (lf 1630279) (lf 1630279)) (node (lf 1941675) (lf 1044925280483147812) (lf 1941675) (lf 1941675)) (lf 3391835)) (node (node (lf 125905692565667) (lf 125356405981236) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306960629901) (lf 16846127164) (lf 130306960629901) (lf 130306960629901)) (lf 811059) (lf 229383)))) (node (node (node (node (lf 1204357) (lf 783720902088310828) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 14630469686) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132505178579145) (lf 6051171644292049518604) (lf 132505178579145) (lf 132505178579145)) (lf 8121131109)) (node (node (lf 13624254603) (lf 1135009369739460666) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 139652204838996) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108004270018969750) (lf 747675606019473422) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3293443)) (node (node (lf 1220629) (lf 918833285130780700) (lf 1220629) (lf 1220629)) (node (lf 33539064438813) (lf 1022425976594284558) (lf 33539064438813) (lf 33539064438813)) (node (lf 9003074083391570215076) (lf 82467399008278) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3227961)) (node (node (lf 33537051025429) (lf 112161729380396) (lf 33537051025429) (lf 33537051025429)) (node (lf 7047094345) (lf 124805576097828) (lf 7047094345) (lf 7047094345)) (node (lf 8389500973) (lf 108856349261872) (lf 8389500973) (lf 8389500973)) (lf 3457387))) (node (node (node (lf 303109) (lf 837765197128482862) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 119859250413626) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 7969669056758351577100) (lf 14430150867) (lf 14430150867)) (lf 8523817079)) (node (node (lf 774698310208405636) (lf 14227767303) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 1026938370838528086) (lf 12550824083) (lf 12550824083)) (node (lf 119311240331416) (lf 972855590743670798) (lf 119311240331416) (lf 119311240331416)) (lf 3293453)) (node (node (lf 84022336846697872777953286) (lf 1026937269984591900) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 1022425976996937748) (lf 4765294659) (lf 4765294659)) (node (lf 66527500755045) (lf 747687700647411744) (lf 66527500755045) (lf 66527500755045)) (lf 3178821)) (node (node (lf 2080595983) (lf 954858784151748654) (lf 2080595983) (lf 2080595983)) (node (lf 6107537483) (lf 6644269104) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 8560262135479863541828) (lf 8523735143) (lf 8523735143)) (lf 3408249))) (node (node (node (lf 139271) (lf 98964972617780) (lf 139271) (lf 139271)) (node (lf 6862972516324592599178) (lf 138552156323916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544308436063486623764) (lf 747674507984289804) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 13872496543863466164280)) (node (node (lf 1187857) (lf 16107044869) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 138553901154406) (lf 134702322458773) (lf 134702322458773)) (node (lf 138553297944780) (lf 7231862348601457147924) (lf 138553297944780) (lf 138553297944780)) (lf 3162395)) (node (node (lf 5972893719) (lf 94568603549726) (lf 5972893719) (lf 5972893719)) (node (lf 97926090784102505085681668) (lf 124809334931478) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893003) (lf 14764441632) (lf 893003) (lf 893003)) (lf 3342673)) (node (node (lf 12013854883) (lf 138550143057966) (lf 12013854883) (lf 12013854883)) (node (lf 12249124496039062568972) (lf 124808529051704) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16175194321) (lf 3473791))) (node (node (node (lf 1646725) (lf 1105974) (lf 1646725) (lf 1646725)) (node (lf 1062944631225090188) (lf 16107044942) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002017000365523092) (lf 666610812324053006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16980549853)) (node (node (lf 1543675923) (lf 126451891093509) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 124803965452300) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892579) (lf 693636808134836246) (lf 1892579) (lf 1892579)) (lf 3440941)) (node (node (lf 85232590957988797898440714) (lf 9371927861033094037534) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 98531217821732469624815622) (lf 124805575901216) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958059) (lf 1044925280483213348) (lf 1958059) (lf 1958059)) (lf 3539291)) (node (node (lf 125906229502117) (lf 138550545711156) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707854109071898132620) (lf 1022435875822960708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2056437) (lf 131950321729564))))) (node (node (node (node (node (lf 90119) (lf 86870478733342) (lf 90119) (lf 90119)) (node (lf 8412526040113757855876) (lf 8855473082258443518004) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535523106831) (lf 124809335324742) (lf 44535523106831) (lf 44535523106831)) (lf 2023635)) (node (node (lf 1646745) (lf 918836587491065914) (lf 1646745) (lf 1646745)) (node (lf 26941189349415) (lf 1144046255204073550) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106488855) (lf 675618012652552206) (lf 48934106488855) (lf 48934106488855)) (lf 2089207)) (node (node (lf 5570224147) (lf 139646903238776) (lf 5570224147) (lf 5570224147)) (node (lf 11585104750433446281258) (lf 1022435872064864268) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 107598678076773038304280644) (lf 82467130441750) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244337)) (node (node (lf 120409073868939) (lf 138549069316126) (lf 120409073868939) (lf 120409073868939)) (node (lf 8486466154191170060422) (lf 16844816416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1663147) (lf 91263492030502) (lf 1663147) (lf 1663147)) (lf 3424613))) (node (node (node (lf 1335431) (lf 954857687928700972) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 16912449590) (lf 7046766631) (lf 7046766631)) (node (lf 131955422757008) (lf 6051198665889813790732) (lf 131955422757008) (lf 131955422757008)) (lf 8389566517)) (node (node (lf 13624369291) (lf 1080976069681348684) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914660876304) (lf 1035944470581657684) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526426865689) (lf 936826793187606542) (lf 66526426865689) (lf 66526426865689)) (lf 3383707)) (node (node (lf 83418980840614172431630340) (lf 1026919677798285340) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570810909) (lf 1044959917650018318) (lf 68723570810909) (lf 68723570810909)) (node (lf 135805324288199) (lf 84666422132762) (lf 135805324288199) (lf 135805324288199)) (lf 3440955)) (node (node (lf 33537050976269) (lf 9298122878036193493036) (lf 33537050976269) (lf 33537050976269)) (node (lf 15638012103) (lf 1044959919126413348) (lf 15638012103) (lf 15638012103)) (node (lf 16175177901) (lf 114354578489400) (lf 16175177901) (lf 16175177901)) (lf 3441009))) (node (node (node (lf 1613957) (lf 11678031918) (lf 1613957) (lf 1613957)) (node (lf 3154468875) (lf 138550948364346) (lf 3154468875) (lf 3154468875)) (node (lf 14430134467) (lf 76969035431948) (lf 14430134467) (lf 14430134467)) (lf 8523800631)) (node (node (lf 43432789811215) (lf 1135023663256404052) (lf 43432789811215) (lf 43432789811215)) (node (lf 29140480991253) (lf 14630715482) (lf 29140480991253) (lf 29140480991253)) (node (lf 1126020867820241098) (lf 693635710502256660) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3195157)) (node (node (lf 118208171548823) (lf 16107044892) (lf 118208171548823) (lf 118208171548823)) (node (lf 14161584323) (lf 1022401787874983958) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404901) (lf 91263491948576) (lf 132506789404901) (lf 132506789404901)) (lf 3211591)) (node (node (lf 87421510402190) (lf 102266258800686) (lf 87421510402190) (lf 87421510402190)) (node (lf 13758980235) (lf 114355853721648) (lf 13758980235) (lf 13758980235)) (lf 16175194343) (lf 3375485))) (node (node (node (lf 598041) (lf 1026919680013271092) (lf 598041) (lf 598041)) (node (lf 33538393350157) (lf 1035940072535146572) (lf 33538393350157) (lf 33538393350157)) (node (lf 121510599237829) (lf 76969840934924) (lf 121510599237829) (lf 121510599237829)) (lf 1007675)) (node (node (lf 2214731789) (lf 16912449541) (lf 2214731789) (lf 2214731789)) (node (lf 1098977826827436180) (lf 16912449656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523571279) (lf 81367887380500) (lf 8523571279) (lf 8523571279)) (lf 3277089)) (node (node (lf 5972959257) (lf 10603642910) (lf 5972959257) (lf 5972959257)) (node (lf 125907840311491) (lf 124804904910874) (lf 125907840311491) (lf 125907840311491)) (node (lf 811051) (lf 972891874627551264) (lf 811051) (lf 811051)) (lf 3424599)) (node (node (lf 55528357437477) (lf 112162266251316) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713566560397) (lf 127558583386168) (lf 112713566560397) (lf 112713566560397)) (lf 974965) (lf 95666571690012)))) (node (node (node (node (lf 155659) (lf 1035914784774340638) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 13690830902) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 1044959922079203408) (lf 1712209) (lf 1712209)) (lf 2056371)) (node (node (lf 1006739467) (lf 12482723845) (lf 1006739467) (lf 1006739467)) (node (lf 11142328842871013457934) (lf 963886876543598676) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 135804250415303) (lf 7969669057857863204878) (lf 135804250415303) (lf 135804250415303)) (lf 2089201)) (node (node (lf 14161191059) (lf 837764092583575580) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 1022401787338113038) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 134705812644037) (lf 972859988789952534) (lf 134705812644037) (lf 134705812644037)) (lf 3375413)) (node (node (lf 981886983952621706) (lf 6862999537914772619308) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 5436416071) (lf 118753900298272) (lf 5436416071) (lf 5436416071)) (node (lf 8389533805) (lf 936839987327369254) (lf 8389533805) (lf 8389533805)) (lf 3408231))) (node (node (node (lf 1597579) (lf 11543830572) (lf 1597579) (lf 1597579)) (node (lf 3825606697) (lf 131949449314358) (lf 3825606697) (lf 3825606697)) (node (lf 6107603027) (lf 7231790286609372577804) (lf 6107603027) (lf 6107603027)) (lf 16980549845)) (node (node (lf 42334217805837) (lf 125353251864654) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959873587) (lf 125358687682646) (lf 3959873587) (lf 3959873587)) (node (lf 12691900403601361141784) (lf 738668408241160206) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3260681)) (node (node (lf 117110136316053) (lf 442396) (lf 117110136316053) (lf 117110136316053)) (node (lf 1532063) (lf 1022407285298987028) (lf 1532063) (lf 1532063)) (node (lf 9076870068535266394310) (lf 84666422263834) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195197)) (node (node (lf 18144022454287) (lf 131952938975276) (lf 18144022454287) (lf 18144022454287)) (node (lf 14564335817) (lf 1022424878693253158) (lf 14564335817) (lf 14564335817)) (node (lf 16980484301) (lf 1044942872669356092) (lf 16980484301) (lf 16980484301)) (lf 3391859))) (node (node (node (lf 319495) (lf 1080959577006932014) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 116561923440716) (lf 11611234467) (lf 11611234467)) (node (lf 1744981) (lf 120955674558476) (lf 1744981) (lf 1744981)) (lf 17114783959)) (node (node (lf 81605370723245044590043142) (lf 1035945571099918422) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 33538661720085) (lf 126459138850916) (lf 33538661720085) (lf 33538661720085)) (node (lf 1126020317460381850) (lf 81367081943060) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3326229)) (node (node (lf 963853893275631750) (lf 1035953265466703900) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1613893) (lf 124804636540950) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461608) (lf 114354578391072) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440973)) (node (node (lf 1297054836503805968) (lf 116559910174766) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 44535388921925) (lf 15235514416) (lf 44535388921925) (lf 44535388921925)) (lf 17114718383) (lf 3473789))) (node (node (node (lf 1187975) (lf 1144013270325116980) (lf 1187975) (lf 1187975)) (node (lf 90673421184014633310388236) (lf 1135023662652096590) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119311307415701) (lf 936825693676208140) (lf 119311307415701) (lf 119311307415701)) (lf 2056379)) (node (node (lf 5436088337) (lf 17046757502) (lf 5436088337) (lf 5436088337)) (node (lf 31339772698647) (lf 1144046255204139120) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839118367) (lf 972858889278521364) (lf 5839118367) (lf 5839118367)) (lf 3309861)) (node (node (lf 14563877013) (lf 1144001175227056158) (lf 14563877013) (lf 14563877013)) (node (lf 8412634141899923931268) (lf 1022424877887946778) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941731) (lf 90163711967268) (lf 1941731) (lf 1941731)) (lf 3277145)) (node (node (lf 95119098552483) (lf 117659824472116) (lf 95119098552483) (lf 95119098552483)) (node (lf 121510062301325) (lf 118753900298300) (lf 121510062301325) (lf 121510062301325)) (lf 974947) (lf 102258473926663)))) (node (node (node (node (lf 548899) (lf 1134993976576671774) (lf 548899) (lf 548899)) (node (lf 8486285992611741450374) (lf 1135023662652096566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12396576851988690042896) (lf 5460875833932270125068) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 9224480056518695862450)) (node (node (lf 9597722763) (lf 1026922978548154426) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 131955623329876) (lf 131403384938639) (lf 131403384938639)) (node (lf 972895731106496662) (lf 693632411967373326) (lf 972895731106496662) (lf 972895731106496662)) (lf 3195139)) (node (node (lf 12013756563) (lf 810743593928343580) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504365) (lf 124804099604494) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003074085041039229092) (lf 747680005542428694) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424567)) (node (node (lf 18143888236557) (lf 11543167020) (lf 18143888236557) (lf 18143888236557)) (node (lf 5973286981) (lf 127558583386144) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 107756703383600) (lf 7315693645) (lf 7315693645)) (lf 3359083))) (node (node (node (lf 7158066364012550996100) (lf 1144008872278605868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 8412670162993851039802) (lf 15637749927) (lf 15637749927)) (node (lf 6107586627) (lf 675616912067182604) (lf 6107586627) (lf 6107586627)) (lf 16443416757)) (node (node (lf 95117487743115) (lf 138547525812302) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148170915) (lf 139652339056726) (lf 12148170915) (lf 12148170915)) (node (lf 119311374647448) (lf 78069352497166) (lf 119311374647448) (lf 119311374647448)) (lf 3195149)) (node (node (lf 954862087250813060) (lf 1026932871938015260) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2089119) (lf 124804502355988) (lf 2089119) (lf 2089119)) (node (lf 9076870067985174806694) (lf 120956614311962) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3350935)) (node (node (lf 2214846479) (lf 8855473077860397006892) (lf 2214846479) (lf 2214846479)) (node (lf 1663051) (lf 124809335062566) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 8560181070686570725444) (lf 8523751535) (lf 8523751535)) (lf 3539315))) (node (node (node (lf 1368199) (lf 1144009971790233646) (lf 1368199) (lf 1368199)) (node (lf 12550791339) (lf 125358016593996) (lf 12550791339) (lf 12550791339)) (node (lf 48933972254741) (lf 7231862344203410636812) (lf 48933972254741) (lf 48933972254741)) (lf 66528305946681)) (node (node (lf 783705509597364358) (lf 15301640199) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568007182266614972436) (lf 139653278580836) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103053717709) (lf 972858889278324756) (lf 139103053717709) (lf 139103053717709)) (lf 3277079)) (node (node (lf 1677910037) (lf 126451891093532) (lf 1677910037) (lf 1677910037)) (node (lf 55530505183301) (lf 1022425977131155478) (lf 55530505183301) (lf 55530505183301)) (node (lf 1080992018976014504) (lf 108856349261856) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3178833)) (node (node (lf 11476967587) (lf 125356003328046) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531386436) (lf 16844816440) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 13577312605488510992432) (lf 3383707))) (node (node (node (lf 1187973) (lf 442373) (lf 1187973) (lf 1187973)) (node (lf 130303739076749) (lf 1144034160575987790) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117540287063797563540) (lf 990906276626694156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1711436586065756220)) (node (node (lf 14026940557) (lf 1135032459349426276) (lf 14026940557) (lf 14026940557)) (node (lf 31339772813353) (lf 124803965255692) (lf 31339772813353) (lf 31339772813353)) (node (lf 827491) (lf 120956211658772) (lf 827491) (lf 827491)) (lf 3260711)) (node (node (lf 50029859676187) (lf 117658348077086) (lf 50029859676187) (lf 50029859676187)) (node (lf 47834058006599) (lf 124809334964250) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958115) (lf 90163980468260) (lf 1958115) (lf 1958115)) (lf 3440987)) (node (node (lf 125906229436579) (lf 126455917625396) (lf 125906229436579) (lf 125906229436579)) (node (lf 8707854109071898132676) (lf 127558583386172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 679987) (lf 1105948)))) (node (node (node (node (lf 1335429) (lf 810742499852582956) (lf 1335429) (lf 1335429)) (node (lf 1384489) (lf 15301640246) (lf 1384489) (lf 1384489)) (node (lf 132505178579089) (lf 639588116121894924) (lf 132505178579089) (lf 132505178579089)) (lf 8121131093)) (node (node (lf 10403045515) (lf 112159112151116) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688745) (lf 8855464092651374805076) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108003719927611542) (lf 78068547059726) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326211)) (node (node (lf 46731190542357) (lf 98961281417244) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860077) (lf 936826794463068174) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892455) (lf 936831191234347030) (lf 1892455) (lf 1892455)) (lf 3277113)) (node (node (lf 33537051025421) (lf 918828890037256236) (lf 33537051025421) (lf 33537051025421)) (node (lf 7047159881) (lf 1022424878559035428) (lf 7047159881) (lf 7047159881)) (node (lf 7315497005) (lf 114354578489392) (lf 7315497005) (lf 7315497005)) (lf 3539307))) (node (node (node (lf 565253) (lf 918829990421299246) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 125356808634426) (lf 3154485291) (lf 3154485291)) (node (lf 14698586323) (lf 693631310576697356) (lf 14698586323) (lf 14698586323)) (lf 8121147495)) (node (node (lf 918813498284261508) (lf 1026937272199315540) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 837768498751226002) (lf 8855473100950141190230) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1794139) (lf 120955809005582) (lf 1794139) (lf 1794139)) (lf 3162383)) (node (node (lf 84023517438318590189256710) (lf 14362001436) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5570601027) (lf 1022431474555158548) (lf 5570601027) (lf 5570601027)) (node (lf 66528037642343) (lf 90163711868960) (lf 66528037642343) (lf 66528037642343)) (lf 3195205)) (node (node (lf 2080563215) (lf 11677384750) (lf 2080563215) (lf 2080563215)) (node (lf 5167996939) (lf 15234203696) (lf 5167996939) (lf 5167996939)) (node (lf 7449927727) (lf 8560262142076933308496) (lf 7449927727) (lf 7449927727)) (lf 3424633))) (node (node (node (lf 204807) (lf 954862085975212084) (lf 204807) (lf 204807)) (node (lf 1417261) (lf 139651667968076) (lf 1417261) (lf 1417261)) (node (lf 102762974708232082422267924) (lf 76969572433932) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 13872496543863466033208)) (node (node (lf 1140973581) (lf 16107217008) (lf 1140973581) (lf 1140973581)) (node (lf 99517749035156) (lf 139653412798566) (lf 99517749035156) (lf 99517749035156)) (node (lf 138553297895628) (lf 7674584206371291693076) (lf 138553297895628) (lf 138553297895628)) (lf 3490077)) (node (node (lf 2214797333) (lf 7822203200455068467230) (lf 2214797333) (lf 2214797333)) (node (lf 97926681079912863791333380) (lf 1044959918186889238) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892971) (lf 127550328635424) (lf 892971) (lf 892971)) (lf 3342675)) (node (node (lf 12013887651) (lf 139649654702126) (lf 12013887651) (lf 12013887651)) (node (lf 12249124497688531337228) (lf 118753900298296) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16175177961) (lf 3506559))) (node (node (node (lf 1253521) (lf 125353251864630) (lf 1253521) (lf 1253521)) (node (lf 129753983303820) (lf 983118) (lf 129753983303820) (lf 129753983303820)) (node (lf 9003002018649834291348) (lf 666610814203101198) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16980484317)) (node (node (lf 1812111379) (lf 1135039056419192944) (lf 1812111379) (lf 1812111379)) (node (lf 66524279119913) (lf 124803965485068) (lf 66524279119913) (lf 66524279119913)) (node (lf 1859779) (lf 693636810013884438) (lf 1859779) (lf 1859779)) (lf 3457325)) (node (node (lf 120407194820755) (lf 125354929586206) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217821735768226848774) (lf 124805710135328) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859787) (lf 936838887815741476) (lf 1859787) (lf 1859787)) (lf 3318163)) (node (node (lf 6641602578041397330052) (lf 139650057355316) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8707854107422429315212) (lf 124809335308356) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2007267) (lf 138547391594524))))) (node (node (node (node (node (lf 155655) (lf 837756401169678366) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 1035926878395613236) (lf 1368103) (lf 1368103)) (node (lf 5436465167) (lf 1044959921408114758) (lf 5436465167) (lf 5436465167)) (lf 2023603)) (node (node (lf 1646761) (lf 102263507501114) (lf 1646761) (lf 1646761)) (node (lf 26941189349391) (lf 117661971955796) (lf 26941189349391) (lf 26941189349391)) (node (lf 5839052823) (lf 675618013189423118) (lf 5839052823) (lf 5839052823)) (lf 2089199)) (node (node (lf 10134659219) (lf 1144052852877934716) (lf 10134659219) (lf 10134659219)) (node (lf 11585104750433446281242) (lf 124809334849548) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 107598678076773038304280612) (lf 82467398877206) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260721)) (node (node (lf 837756402512576650) (lf 139648580960286) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1035945575395639430) (lf 124807723647008) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023323630321834) (lf 1044926379994775590) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3457381))) (node (node (node (lf 1597575) (lf 11543085061) (lf 1597575) (lf 1597575)) (node (lf 3288670245) (lf 17046683702) (lf 3288670245) (lf 3288670245)) (node (lf 131955422724240) (lf 666609713886167052) (lf 131955422724240) (lf 131955422724240)) (lf 7852564565)) (node (node (lf 7453250302387237781643) (lf 112159112495180) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1080980466855444564) (lf 1466419) (lf 1466419)) (node (lf 12691760790363645214744) (lf 972855590743441422) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3178761)) (node (node (lf 83418980840616371656237060) (lf 1035926877187244060) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723570745373) (lf 1022399588717477908) (lf 68723570745373) (lf 68723570745373)) (node (lf 135805324288167) (lf 936833390257373210) (lf 135805324288167) (lf 135805324288167)) (lf 3473723)) (node (node (lf 10478020865789331144716) (lf 119858310889516) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 14027399365) (lf 124805710217254) (lf 14027399365) (lf 14027399365)) (node (lf 16980484325) (lf 118753161871416) (lf 16980484325) (lf 16980484325)) (lf 3457393))) (node (node (node (lf 1105927) (lf 11677319175) (lf 1105927) (lf 1105927)) (node (lf 3959775267) (lf 139650460008506) (lf 3959775267) (lf 3959775267)) (node (lf 14430134419) (lf 76969572302860) (lf 14430134419) (lf 14430134419)) (lf 7986798647)) (node (node (lf 43433863667727) (lf 14362001413) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538930286629) (lf 138553095848026) (lf 33538930286629) (lf 33538930286629)) (node (lf 1126020867820241050) (lf 7674539170375017906196) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3227925)) (node (node (lf 118208171532435) (lf 983068) (lf 118208171532435) (lf 118208171532435)) (node (lf 13624729795) (lf 1130488178931875862) (lf 13624729795) (lf 13624729795)) (node (lf 128108608659657) (lf 936839987327189024) (lf 128108608659657) (lf 128108608659657)) (lf 3227975)) (node (node (lf 10625473221738958618640) (lf 112161863598126) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14698504387) (lf 124808529051696) (lf 14698504387) (lf 14698504387)) (lf 16175194287) (lf 3391869))) (node (node (node (lf 598057) (lf 1080962875541815348) (lf 598057) (lf 598057)) (node (lf 33538124849165) (lf 963886874261880910) (lf 33538124849165) (lf 33538124849165)) (node (lf 134705007239381) (lf 882782497342423052) (lf 134705007239381) (lf 134705007239381)) (lf 2072827)) (node (node (lf 3288473613) (lf 16912523388) (lf 3288473613) (lf 3288473613)) (node (lf 134152566636692) (lf 17046683768) (lf 134152566636692) (lf 134152566636692)) (node (lf 6107553823) (lf 936830091722620948) (lf 6107553823) (lf 6107553823)) (lf 3326241)) (node (node (lf 5973155865) (lf 102265185058846) (lf 5973155865) (lf 5973155865)) (node (lf 117111747322053) (lf 124804904976410) (lf 117111747322053) (lf 117111747322053)) (node (lf 614443) (lf 120960238354464) (lf 614443) (lf 614443)) (lf 3178841)) (node (node (lf 55528894341157) (lf 12080234548) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793849485) (lf 124807723647036) (lf 121509793849485) (lf 121509793849485)) (lf 958563) (lf 98964972404764)))) (node (node (node (node (lf 286731) (lf 1080950780913909790) (lf 286731) (lf 286731)) (node (lf 88859811120682653817520134) (lf 639030) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 62127843434573) (lf 124809335472216) (lf 62127843434573) (lf 62127843434573)) (lf 1859795)) (node (node (lf 1812045835) (lf 12483338298) (lf 1812045835) (lf 1812045835)) (node (lf 11745452199) (lf 119860995244116) (lf 11745452199) (lf 11745452199)) (node (lf 119311441649815) (lf 990874390923231246) (lf 119311441649815) (lf 119311441649815)) (lf 2072817)) (node (node (lf 10403111059) (lf 918828887084204060) (lf 10403111059) (lf 10403111059)) (node (lf 12550824107) (lf 124804099473422) (lf 12550824107) (lf 12550824107)) (node (lf 134705812644005) (lf 120956345647126) (lf 134705812644005) (lf 134705812644005)) (lf 3424565)) (node (node (lf 981886983751221386) (lf 7896017206044386557996) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 5973286983) (lf 124809065988128) (lf 5973286983) (lf 5973286983)) (node (lf 7584194637) (lf 972868784883204134) (lf 7584194637) (lf 7584194637)) (lf 3424615))) (node (node (node (lf 1335443) (lf 1026915281966759980) (lf 1335443) (lf 1335443)) (node (lf 7046832169) (lf 112162668904506) (lf 7046832169) (lf 7046832169)) (node (lf 5704933395) (lf 7674512144379207122956) (lf 5704933395) (lf 5704933395)) (lf 16980549813)) (node (node (lf 80999653353768227677749252) (lf 131950321729614) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691405347) (lf 126458199326806) (lf 3691405347) (lf 3691405347)) (node (lf 119311441764553) (lf 7674584203072756809742) (lf 119311441764553) (lf 119311441764553)) (lf 3293449)) (node (node (lf 810731505810817156) (lf 12482723868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 2089147) (lf 1022408384810631188) (lf 2089147) (lf 2089147)) (node (lf 9076870068535266394278) (lf 84666422329370) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244349)) (node (node (lf 2214846491) (lf 11543707692) (lf 2214846491) (lf 2214846491)) (node (lf 15638077641) (lf 1022425978204897318) (lf 15638077641) (lf 15638077641)) (node (lf 16980484269) (lf 120959567183932) (lf 16980484269) (lf 16980484269)) (lf 3424627))) (node (node (node (lf 581639) (lf 95666438078510) (lf 581639) (lf 581639)) (node (lf 12550774955) (lf 117661435084876) (lf 12550774955) (lf 12550774955)) (node (lf 48933972369477) (lf 1044912086343483404) (lf 48933972369477) (lf 48933972369477)) (lf 16577781975)) (node (node (lf 96217938911371) (lf 14630821978) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987297813) (lf 131956697071716) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733455565) (lf 81367618813972) (lf 121510733455565) (lf 121510733455565)) (lf 3162391)) (node (node (lf 963857191877664902) (lf 1080989262411497500) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 55530505150531) (lf 124804636573718) (lf 55530505150531) (lf 55530505150531)) (node (lf 8855486620552901755048) (lf 4026990624) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457357)) (node (node (lf 2617548835) (lf 8412670156396781273134) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 127558583386160) (lf 44535388921869) (lf 44535388921869)) (lf 1974385) (lf 3506557))) (node (node (node (lf 1253511) (lf 102263507337270) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 14362001486) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510330671253) (lf 972854491232043020) (lf 121510330671253) (lf 121510330671253)) (lf 2072701)) (node (node (lf 5436219409) (lf 1035953267547095140) (lf 5436219409) (lf 5436219409)) (node (lf 11437512781245968695334) (lf 124807724097604) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 8523538463) (lf 882786895388966932) (lf 8523538463) (lf 8523538463)) (lf 3326245)) (node (node (lf 118757524684948) (lf 116558836432926) (lf 118757524684948) (lf 118757524684948)) (node (lf 8412670170696942895236) (lf 1022431474957811738) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056429) (lf 90163980402724) (lf 2056429) (lf 2056429)) (lf 3342681)) (node (node (lf 99517145063587) (lf 9298122882434240004148) (lf 99517145063587) (lf 99517145063587)) (node (lf 130306155323533) (lf 124809065988156) (lf 130306155323533) (lf 130306155323533)) (lf 974899) (lf 229381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144001175697211422) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035920284480454790) (lf 14362001462) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12396716465226540187664) (lf 5534662810227242549260) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 2007157)) (node (node (lf 10403029131) (lf 1080966174076698682) (lf 10403029131) (lf 10403029131)) (node (lf 16040452239) (lf 14228062292) (lf 16040452239) (lf 16040452239)) (node (lf 1108004270019068054) (lf 990876589946519566) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3227907)) (node (node (lf 14161240211) (lf 11677319196) (lf 14161240211) (lf 14161240211)) (node (lf 33539064504349) (lf 124804099702798) (lf 33539064504349) (lf 33539064504349)) (node (lf 8707908163813707907236) (lf 7305658333195195957270) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522871)) (node (node (lf 33537319477275) (lf 102266124582956) (lf 33537319477275) (lf 33537319477275)) (node (lf 7047028805) (lf 124805575999524) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 127550328602672) (lf 7315693613) (lf 7315693613)) (lf 3391851))) (node (node (node (lf 106501) (lf 810743599364210734) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 9298113878533520130106) (lf 15637749925) (lf 15637749925)) (node (lf 6107586579) (lf 6124994649384040972300) (lf 6107586579) (lf 6107586579)) (lf 1135041811574325428)) (node (node (lf 112711552835723) (lf 14227767301) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170899) (lf 8486529212276024311894) (lf 12148170899) (lf 12148170899)) (node (lf 977398781112287384) (lf 936826793187737614) (lf 977398781112287384) (lf 977398781112287384)) (lf 3244301)) (node (node (lf 1237015) (lf 639004) (lf 1237015) (lf 1237015)) (node (lf 17114292383) (lf 137998641889300) (lf 17114292383) (lf 17114292383)) (node (lf 1908841) (lf 8560181047596826542106) (lf 1908841) (lf 1908841)) (lf 3547567)) (node (node (lf 17044242358287) (lf 1035922480349102124) (lf 17044242358287) (lf 17044242358287)) (node (lf 5302231115) (lf 1044959919260631078) (lf 5302231115) (lf 5302231115)) (node (lf 7584211023) (lf 7969930296323065118788) (lf 7584211023) (lf 7584211023)) (lf 3252619))) (node (node (node (lf 1630343) (lf 98964972421172) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 131955086458956) (lf 12550758563) (lf 12550758563)) (node (lf 64327403610133) (lf 7674584201973245181964) (lf 64327403610133) (lf 64327403610133)) (lf 66527500640313)) (node (node (lf 783713206245908614) (lf 15301927012) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 93091568025196665124454420) (lf 131956831289446) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 121510666338508) (lf 120956211429396) (lf 121510666338508) (lf 121510666338508)) (lf 3293463)) (node (node (lf 2214797335) (lf 131949449314332) (lf 2214797335) (lf 2214797335)) (node (lf 55531042054213) (lf 972859989528608790) (lf 55531042054213) (lf 55531042054213)) (node (lf 909421) (lf 114354578489376) (lf 909421) (lf 909421)) (lf 3244369)) (node (node (lf 12013838499) (lf 131953073193006) (lf 12013838499) (lf 12013838499)) (node (lf 12248998395249496195084) (lf 124807723647032) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 13577312605488510795824) (lf 3408255))) (node (node (node (lf 1253509) (lf 1089590) (lf 1253509) (lf 1253509)) (node (lf 95119165653132) (lf 15301640270) (lf 95119165653132) (lf 95119165653132)) (node (lf 9003002018649834406036) (lf 5534689832924518449166) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1711436586065690684)) (node (node (lf 114358941237388) (lf 1144039658604183652) (lf 114358941237388) (lf 114358941237388)) (node (lf 66524279136309) (lf 1022407284762116108) (lf 66524279136309) (lf 66524279136309)) (node (lf 843875) (lf 1044916484390223892) (lf 843875) (lf 843875)) (lf 3309863)) (node (node (lf 50031738724379) (lf 9371909846634584522782) (lf 50031738724379) (lf 50031738724379)) (node (lf 98530627489893313900199942) (lf 138003474497562) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2056431) (lf 882795691481956388) (lf 2056431) (lf 2056431)) (lf 3473755)) (node (node (lf 99517413531813) (lf 131953475846196) (lf 99517413531813) (lf 99517413531813)) (node (lf 8117504253868195217548) (lf 1022425980218163268) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 111830139851395718072385586) (lf 125353251864604)))) (node (node (node (node (lf 1597573) (lf 94566925910060) (lf 1597573) (lf 1597573)) (node (lf 2751782949) (lf 15435874358) (lf 2751782949) (lf 2751782949)) (node (lf 131955422757064) (lf 639588116927201292) (lf 131955422757064) (lf 131955422757064)) (lf 8121131061)) (node (node (lf 11476787339) (lf 954875280114745420) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688721) (lf 1026937271326900308) (lf 62125695688721) (lf 62125695688721)) (node (lf 1777753) (lf 78069083930638) (lf 1777753) (lf 1777753)) (lf 3416479)) (node (node (lf 46732801187861) (lf 954862082686615580) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570860061) (lf 1022431474152505358) (lf 68723570860061) (lf 68723570860061)) (node (lf 57731273252903) (lf 972859988790181910) (lf 57731273252903) (lf 57731273252903)) (lf 3309881)) (node (node (lf 18143888187405) (lf 11543363628) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490512069) (lf 936838889090973732) (lf 13490512069) (lf 13490512069)) (node (lf 16175177957) (lf 118753161871408) (lf 16175177957) (lf 16175177957)) (lf 3285391))) (node (node (node (lf 1155205) (lf 95666437734446) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 126456320278586) (lf 3959791659) (lf 3959791659)) (node (lf 14295916739) (lf 693631312455745548) (lf 14295916739) (lf 14295916739)) (lf 8121147479)) (node (node (lf 7527046280383705464964) (lf 1035944471454072916) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 1035945570093285462) (lf 1482805) (lf 1482805)) (node (lf 12765696388194831515674) (lf 675621310113693716) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244303)) (node (node (lf 84023517546404981246148614) (lf 14630469660) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97322144410151951708749891) (lf 1022435872601735188) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66528037642341) (lf 90163980304416) (lf 66528037642341) (lf 66528037642341)) (lf 3260741)) (node (node (lf 87421577519247) (lf 1080959575597170734) (lf 87421577519247) (lf 87421577519247)) (node (lf 6107553867) (lf 8254881840) (lf 6107553867) (lf 6107553867)) (lf 8523735119) (lf 3449251))) (node (node (node (lf 335889) (lf 981883683739484212) (lf 335889) (lf 335889)) (node (lf 24741897609229) (lf 8486529206778466173004) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308434414017740820) (lf 76969840869388) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1024123)) (node (node (lf 2214731791) (lf 16107044871) (lf 2214731791) (lf 2214731791)) (node (lf 134152566751396) (lf 16107110512) (lf 134152566751396) (lf 134152566751396)) (node (lf 6107619407) (lf 990882087907393556) (lf 6107619407) (lf 6107619407)) (lf 3178785)) (node (node (lf 3825410069) (lf 95668115193886) (lf 3825410069) (lf 3825410069)) (node (lf 97926681115941660810297348) (lf 124804904779802) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909411) (lf 891820483057057824) (lf 909411) (lf 909411)) (lf 3375445)) (node (node (lf 8338730055520019054755) (lf 12080037940) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 124809065988152) (lf 114912724082885) (lf 114912724082885)) (lf 16175177937) (lf 3539327))) (node (node (node (lf 1384593) (lf 131950321729590) (lf 1384593) (lf 1384593)) (node (lf 1062944631225090188) (lf 16912449614) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 5682272792713718054926) (lf 1761367) (lf 1761367)) (lf 1139548161054703836)) (node (node (lf 3422724115) (lf 1144046255673950320) (lf 3422724115) (lf 3422724115)) (node (lf 11511025036863824265240) (lf 137998105018380) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1859747) (lf 990876590483390486) (lf 1859747) (lf 1859747)) (lf 3359023)) (node (node (lf 120407194820747) (lf 126454441230366) (lf 120407194820747) (lf 120407194820747)) (node (lf 127008023044291) (lf 15234105376) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859755) (lf 120957285400612) (lf 1859755) (lf 1859755)) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 8486529193584326639668) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8707854109071898083468) (lf 1044959921273897028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2007251) (lf 774706006386376734))))) (node (node (node (node (node (lf 286727) (lf 981871589245796382) (lf 286727) (lf 286727)) (node (lf 56628540203047) (lf 1080962874669400116) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302181903) (lf 1022435876628267088) (lf 5302181903) (lf 5302181903)) (lf 2056419)) (node (node (lf 7379454317793767374980) (lf 954865384510095418) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 8412679184486756958292) (lf 26941189316623) (lf 26941189316623)) (node (lf 103367511405016791359471638) (lf 675618013457858574) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 17114833137)) (node (node (lf 10403094675) (lf 10603446300) (lf 10403094675) (lf 10403094675)) (node (lf 11585104750433446215706) (lf 1044959917515800588) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 107598678076771388835266596) (lf 882787994900365334) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3309873)) (node (node (lf 981871590588432522) (lf 9372026940224896368670) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1646665) (lf 124807857881120) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 91263492096038) (lf 1941613) (lf 1941613)) (lf 3506533))) (node (node (node (lf 1204363) (lf 11543814188) (lf 1204363) (lf 1204363)) (node (lf 3825541157) (lf 125352379449398) (lf 3825541157) (lf 3825541157)) (node (lf 1080978823225868432) (lf 666609714423037964) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 7852564533)) (node (node (lf 1155085) (lf 1089614) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 119861129461846) (lf 3691421747) (lf 3691421747)) (node (lf 103972048106303450790821912) (lf 120955808776206) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3211529)) (node (node (lf 99516071190675) (lf 98964099989532) (lf 99516071190675) (lf 99516071190675)) (node (lf 11658900734476825231388) (lf 1022401787740766228) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 128108608413863) (lf 120956614082586) (lf 128108608413863) (lf 128108608413863)) (lf 3506491)) (node (node (lf 1302559) (lf 125355869110316) (lf 1302559) (lf 1302559)) (node (lf 14564270277) (lf 124805710315558) (lf 14564270277) (lf 14564270277)) (node (lf 15906676941) (lf 14764441656) (lf 15906676941) (lf 15906676941)) (lf 3482023))) (node (node (node (lf 122887) (lf 1026916381478387758) (lf 122887) (lf 122887)) (node (lf 3959775243) (lf 13690847308) (lf 3959775243) (lf 3959775243)) (node (lf 14698569923) (lf 76969840738316) (lf 14698569923) (lf 14698569923)) (lf 7986667575)) (node (node (lf 81604190059559036492267526) (lf 14362386518) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33538930286613) (lf 139652607492186) (lf 33538930286613) (lf 33538930286613)) (node (lf 1126020867820175514) (lf 990876590349172756) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3277077)) (node (node (lf 711652314142883974) (lf 16912449564) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14161600707) (lf 124804636344342) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404841) (lf 3758489632) (lf 132506789404841) (lf 132506789404841)) (lf 3260743)) (node (node (lf 10625473221738958618640) (lf 954858784151945262) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14698504331) (lf 114357464334384) (lf 14698504331) (lf 14698504331)) (lf 17114718439) (lf 3416479))) (node (node (node (lf 79791760605869320014184452) (lf 98964972961844) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 59926403915789) (lf 14227767374) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510599237781) (lf 936825693676175372) (lf 121510599237781) (lf 121510599237781)) (lf 2089211)) (node (node (lf 5435957261) (lf 16912449543) (lf 5435957261) (lf 5435957261)) (node (lf 31339772796967) (lf 139654889193596) (lf 31339772796967) (lf 31339772796967)) (node (lf 8523571231) (lf 81367887446036) (lf 8523571231) (lf 8523571231)) (lf 3195173)) (node (node (lf 10268893333) (lf 9371864810638310735902) (lf 10268893333) (lf 10268893333)) (node (lf 125908377247941) (lf 124804905009178) (lf 125908377247941) (lf 125908377247941)) (node (lf 109412288176133264657432618) (lf 1044949469739221024) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3211609)) (node (node (lf 88253503491431971867082756) (lf 7896161325630509187124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121510062301381) (lf 124807857881148) (lf 121510062301381) (lf 121510062301381)) (lf 958547) (lf 98965106622492)))) (node (node (node (node (lf 548875) (lf 1080950781048127518) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553286) (lf 14227767350) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62127843418185) (lf 1044959922616074328) (lf 62127843418185) (lf 62127843418185)) (lf 1859763)) (node (node (lf 5033271307) (lf 12482723847) (lf 5033271307) (lf 5033271307)) (node (lf 11745452175) (lf 125358553464916) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415255) (lf 8559964868217642598414) (lf 135804250415255) (lf 135804250415255)) (lf 17047716080)) (node (node (lf 12013723795) (lf 11543085084) (lf 12013723795) (lf 12013723795)) (node (lf 12550758555) (lf 1022407284896333838) (lf 12550758555) (lf 12550758555)) (node (lf 128108474179749) (lf 1044917583901622294) (lf 128108474179749) (lf 128108474179749)) (lf 3473717)) (node (node (lf 8043618172539877081226) (lf 98967589650476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7047028807) (lf 15235514400) (lf 7047028807) (lf 7047028807)) (node (lf 7584194605) (lf 120957419618342) (lf 7584194605) (lf 7584194605)) (lf 3457383))) (node (node (node (lf 1597587) (lf 1080958477495304236) (lf 1597587) (lf 1597587)) (node (lf 7046897705) (lf 12482887738) (lf 7046897705) (lf 7046897705)) (node (lf 6107619411) (lf 990873291277369356) (lf 6107619411) (lf 6107619411)) (lf 16443547861)) (node (node (lf 81000833945388945089052676) (lf 8926462030) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959840787) (lf 131955757547606) (lf 3959840787) (lf 3959840787)) (node (lf 119311441764505) (lf 747675607495917582) (lf 119311441764505) (lf 119311441764505)) (lf 3326217)) (node (node (lf 954846693886673028) (lf 1135009369000722460) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1433759) (lf 124804502257684) (lf 1433759) (lf 1433759)) (node (lf 8781695141208057757862) (lf 936833390257602586) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277117)) (node (node (lf 18144022421519) (lf 138550008840236) (lf 18144022421519) (lf 18144022421519)) (node (lf 15638143177) (lf 936839988602601510) (lf 15638143177) (lf 15638143177)) (node (lf 15906480301) (lf 120960238354492) (lf 15906480301) (lf 15906480301)) (lf 3473779))) (node (node (node (lf 1171591) (lf 1135002772535476270) (lf 1171591) (lf 1171591)) (node (lf 11611234443) (lf 119860458373196) (lf 11611234443) (lf 11611234443)) (node (lf 48933972369429) (lf 738667308461096972) (lf 48933972369429) (lf 48933972369429)) (lf 139654554501334)) (node (node (lf 6420178585566483398790) (lf 119855693889626) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93091568025198314593337380) (lf 15301804132) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053766869) (lf 81367887249428) (lf 139103053766869) (lf 139103053766869)) (lf 3211543)) (node (node (lf 963857191810515078) (lf 125352379449372) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55531042021443) (lf 137998776107030) (lf 55531042021443) (lf 55531042021443)) (node (lf 1049465172316979368) (lf 118753161838624) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490125)) (node (node (lf 3422855203) (lf 117659421818926) (lf 3422855203) (lf 3422855203)) (node (lf 42336231399437) (lf 6644269112) (lf 42336231399437) (lf 42336231399437)) (lf 62129454063665) (lf 3539325))) (node (node (node (lf 1384583) (lf 8926117942) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 1144031961552699470) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 134705007206549) (lf 120955674787852) (lf 134705007206549) (lf 134705007206549)) (lf 1711436586065756268)) (node (node (lf 9731956877) (lf 1080989263820882020) (lf 9731956877) (lf 9731956877)) (node (lf 11437512781245968695318) (lf 1022398488668962828) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 8523472927) (lf 936830091722719252) (lf 8523472927) (lf 8523472927)) (lf 3162407)) (node (node (lf 1269787) (lf 8412670147600688250910) (lf 1269787) (lf 1269787)) (node (lf 8412670172895966150788) (lf 972862188551864346) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941707) (lf 936838887815643172) (lf 1941707) (lf 1941707)) (lf 3359067)) (node (node (lf 99517413499043) (lf 119858847760436) (lf 99517413499043) (lf 99517413499043)) (node (lf 121509793800333) (lf 15235514428) (lf 121509793800333) (lf 121509793800333)) (lf 811091) (lf 1089564)))) (node (node (node (node (lf 1138821) (lf 1144001175831429150) (lf 1138821) (lf 1138821)) (node (lf 1035923583082487942) (lf 1035945568885194806) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12396716465226405969936) (lf 639588115048153100) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 8389599349)) (node (node (lf 11476770955) (lf 1135009369605242938) (lf 11476770955) (lf 11476770955)) (node (lf 1071952929991475342) (lf 138552693194836) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076770979996205891734) (lf 8559982882616152113166) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260675)) (node (node (lf 7748434236364146507923) (lf 837768490630152220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860085) (lf 1022424877082640398) (lf 68723570860085) (lf 68723570860085)) (node (lf 9003056068993060733092) (lf 8560036930209727168534) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211577)) (node (node (lf 15944730714125) (lf 9297996777246626889772) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973352521) (lf 124805576065060) (lf 5973352521) (lf 5973352521)) (node (lf 8389501005) (lf 107756703416368) (lf 8389501005) (lf 8389501005)) (lf 3441003))) (node (node (node (lf 172037) (lf 95666437537838) (lf 172037) (lf 172037)) (node (lf 127554691580068) (lf 117660227125306) (lf 127554691580068) (lf 127554691580068)) (node (lf 102157552558725185994768402) (lf 675616913140924428) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2023543)) (node (node (lf 112711552868493) (lf 14228168788) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550824099) (lf 8855464093750886432854) (lf 12550824099) (lf 12550824099)) (node (lf 119311374549144) (lf 936826793187835918) (lf 119311374549144) (lf 119311374549144)) (lf 3260685)) (node (node (lf 47832447049751) (lf 14227767324) (lf 47832447049751) (lf 47832447049751)) (node (lf 139650460401822) (lf 1022424877485293588) (lf 139650460401822) (lf 139650460401822)) (node (lf 62129454243941) (lf 8560226083593100328986) (lf 62129454243941) (lf 62129454243941)) (lf 3424579)) (node (node (lf 2080595991) (lf 98967723868206) (lf 2080595991) (lf 2080595991)) (node (lf 5167996995) (lf 15234170928) (lf 5167996995) (lf 5167996995)) (node (lf 7584210991) (lf 8560226106682844512324) (lf 7584210991) (lf 7584210991)) (lf 3375481))) (node (node (node (lf 57349) (lf 918833288956182580) (lf 57349) (lf 57349)) (node (lf 12550758539) (lf 13691191372) (lf 12550758539) (lf 12550758539)) (node (lf 12544308436063486623812) (lf 747674507178983436) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 13872496543863466164312)) (node (node (lf 783713206178758790) (lf 15435874311) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 99517816152213) (lf 15436021862) (lf 99517816152213) (lf 99517816152213)) (node (lf 138553297944788) (lf 1044916484389994516) (lf 138553297944788) (lf 138553297944788)) (lf 3326231)) (node (node (lf 3825410071) (lf 1144046255204073500) (lf 3825410071) (lf 3825410071)) (node (lf 55531042086981) (lf 1022435872735952918) (lf 55531042086981) (lf 55531042086981)) (node (lf 893027) (lf 118753161871392) (lf 893027) (lf 893027)) (lf 3260753)) (node (node (lf 11476983971) (lf 11677925422) (lf 11476983971) (lf 11476983971)) (node (lf 12249124497688531386380) (lf 124807857881144) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16175194345) (lf 3441023))) (node (node (node (lf 1384581) (lf 442375) (lf 1384581) (lf 1384581)) (node (lf 129753983303844) (lf 15435874382) (lf 129753983303844) (lf 129753983303844)) (node (lf 9002984002601856041108) (lf 5682263785514463297550) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14020088513050675347516)) (node (node (lf 1204243) (lf 1080990363332509798) (lf 1204243) (lf 1204243)) (node (lf 66524279136297) (lf 124803965386764) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876195) (lf 7305793440084505690132) (lf 1876195) (lf 1876195)) (lf 3375405)) (node (node (lf 50031738740763) (lf 119857371365406) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217785703672605851654) (lf 1044959918455324698) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958091) (lf 936838887815708708) (lf 1958091) (lf 1958091)) (lf 3490139)) (node (node (lf 125906229469349) (lf 12080578612) (lf 125906229469349) (lf 125906229469349)) (node (lf 8707800064226900869260) (lf 1022431477776384068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023669) (lf 126450682527751)))) (node (node (node (node (lf 1138823) (lf 837764097616855084) (lf 1138823) (lf 1138823)) (node (lf 3288670247) (lf 16107044918) (lf 3288670247) (lf 3288670247)) (node (lf 114912656949392) (lf 5682263784414951669772) (lf 114912656949392) (lf 114912656949392)) (lf 8389566565)) (node (node (lf 13624270987) (lf 13691297868) (lf 13624270987) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 9298185950421209350228) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526426882133) (lf 78069352366094) (lf 66526426882133) (lf 66526426882133)) (lf 3449251)) (node (node (lf 83417800140907063963435012) (lf 981883680853491740) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 33538661785629) (lf 1022435872199081998) (lf 33538661785629) (lf 33538661785629)) (node (lf 108203214782563847118798886) (lf 120956345876502) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035)) (node (node (lf 33537319477269) (lf 116559775957036) (lf 33537319477269) (lf 33537319477269)) (node (lf 14027399367) (lf 1022431475628900388) (lf 14027399367) (lf 14027399367)) (node (lf 16980517101) (lf 14764441648) (lf 16980517101) (lf 16980517101)) (lf 3375473))) (node (node (node (lf 1220741) (lf 954858787440328750) (lf 1220741) (lf 1220741)) (node (lf 3154468899) (lf 131953878499386) (lf 3154468899) (lf 3154468899)) (node (lf 14295916691) (lf 7674539165976971395084) (lf 14295916691) (lf 14295916691)) (lf 8121147447)) (node (node (lf 918828891447050372) (lf 1080980467727859796) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579237) (lf 125358956118106) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439131) (lf 675621311724306452) (lf 121510733439131) (lf 121510733439131)) (lf 3326223)) (node (node (lf 87421443301523) (lf 15301640220) (lf 87421443301523) (lf 87421443301523)) (node (lf 13356277955) (lf 124809334915092) (lf 13356277955) (lf 13356277955)) (node (lf 66527500738633) (lf 91262686642208) (lf 66527500738633) (lf 66527500738633)) (lf 3342661)) (node (node (lf 10671579287) (lf 837765193437495342) (lf 10671579287) (lf 10671579287)) (node (lf 13758980291) (lf 16844816432) (lf 13758980291) (lf 13758980291)) (lf 8523735087) (lf 3187075))) (node (node (node (lf 598033) (lf 12080685108) (lf 598033) (lf 598033)) (node (lf 33538393350181) (lf 8855464088253328293964) (lf 33538393350181) (lf 33538393350181)) (node (lf 12544308436063486509076) (lf 936825693676109836) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1040507)) (node (node (lf 3288473615) (lf 16107233392) (lf 3288473615) (lf 3288473615)) (node (lf 134152566751380) (lf 138554572243056) (lf 134152566751380) (lf 134152566751380)) (node (lf 8523571287) (lf 8560027921910960783380) (lf 8523571287) (lf 8523571287)) (lf 3211553)) (node (node (lf 5972893717) (lf 98966650126366) (lf 5972893717) (lf 5972893717)) (node (lf 97926681115943860034904068) (lf 137999044313114) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 909355) (lf 1044942872669356064) (lf 909355) (lf 909355)) (lf 3424597)) (node (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (node (lf 121510062301387) (lf 118755510911032) (lf 121510062301387) (lf 121510062301387)) (lf 16175145169) (lf 94566925828124))) (node (node (node (lf 1646737) (lf 138547391594550) (lf 1646737) (lf 1646737)) (node (lf 129753983254668) (lf 17046683726) (lf 129753983254668) (lf 129753983254668)) (node (lf 5973401671) (lf 675618011578810382) (lf 5973401671) (lf 5973401671)) (lf 2089087)) (node (node (lf 5570207763) (lf 138547391594616) (lf 5570207763) (lf 5570207763)) (node (lf 11511308765289616048152) (lf 1022424876948422668) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1876069) (lf 747680004065984534) (lf 1876069) (lf 1876069)) (lf 3457327)) (node (node (lf 120409073901723) (lf 131951999451166) (lf 120409073901723) (lf 120409073901723)) (node (lf 963880284776317062) (lf 15234170912) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2056395) (lf 8560172045895129923620) (lf 2056395) (lf 2056395)) (lf 3375461)) (node (node (lf 8412526037914533249156) (lf 8855464075059188760628) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465227) (lf 1022431477910601798) (lf 5436465227) (lf 5436465227)) (lf 2007219) (lf 783713205641134110))))))
set_option maxRecDepth 524288 in
private def p25497 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38426ffc2331bfd381e01f8e068423014c108421380a6084a10ac053042908660298218870701541c1438580aa0e121c0c05507010dfe02a837e842f014c10b41fd808207f2263c669098d131633484c4899719a426544c38cd2130a264c6690991152e334854a9bbf13446ef40bf807a02fa05dc03d0175077627e81dc869313ec1a44131807e04c2097c03f025d04b601f812c81a7013c06940d7809e035a299c4f90a6505260288148829701440a5414f80a2053a0a6c0510299035602780d4819f013c06740d1809e034205ec03d0179030601e80c0828f01440a34133807e04ca289c4f70a25145e27b85168a6313e4298452f89f214ba296c4f90a5914ae27c852a83f701040fd42038082080a0ffc04103fd0806020820086d7010c1b5436980860da21b7c04306dd0db6021836c862319ac1884dd98cba376228ac4f70a29146627b85188cfb199433e4e8b809e3a2a6e0c6691b81008e02080229c17010c70546918d220052747c0cf013a027c2c24347870613ec1a386128887110c22280329d1b360c6c882eb1a313a2e0788e8a868b0d141c04e8b813e0342744c04f00a60a5a743c3c109960c3c2c24e85887211da741ca7d09c62b12740c191033a3102011c06f004607fa0dacd271a1a06d46534e7f803e00840c34df18cba37c273dcdc50efd16ee27a85bb0c8a39ea73ec61f0482387273dc2070a3d38762df871f8cba3872351c6a30e3d39e630f85910ce319743384e77849a09e237dc7a70df519ce32e86729ba709046e94e1d8ce21a0670e86808ea31e9c3a84c47987a311c0cb8d22987b06440ce8c3c9be337c438f44898912184a3c2c66304820c0a387c2cf0f0a1e9c38746f98df217d2734ce6900cd39d60338e69016139ce2e1852c9ce31e9c3c2475783921d5c3ce86e28d531ed435480669cdf0aac51246ab80ce1aac0f34e6d8f061ef43e44e5d839239742544e6b8eca1b363df86cc8f571f1c3d585f49cb7071c72d86d08ecf1d9c361c7c10d8539a635986a69ccf1b840e54e6581f204ea731ce6314fe13745594e6389be138c5364e6194e213a45534e5f82d2051a389c7bd0e251eb63de87ad0be91da63da87688d771efc35d4e5d8ed2396e3da86e08d671f043594e598eba116272bc8d111aa021a355c6e70d4d11ee03386ab0ed5062e07880868313062c013818888e711cc2fe847a9ca3191c7284e25847a09140f347638f7a1d8a6f7c66302ea37ba394c7350e511e3e3d3878e8fa3198c71246818fa21c7c2f6c65f0d0217b41814e559bca1f0a729ce330b09394609b82f09c9f02ac1928c6e9b830f0421d84cd099136fe3358dbf0622370415b82b91c791b663df86d89c9b1b8c725c6ab00cd36fe335858304aa095c6df47198f6a1c6271cc2350aa11c763bd871c8def149c2a746a38d461bda3ccc7990acd1f163358611056e0ae471c84ca8d3b1a743e2476f8fa61dba724c66b04ae060c1884e29821a053a259c67f0d1d12c62588083096510f621e843f006512663358e288927126430184929c8f16fc722c65f0c861a02337c65f0cde390e7138e418cbe19042dc86809c7f08cc11885128f271a8c3c985668cef19dc3bbc5670f861f4c3c946a18d421dda3b8c7c70ee138f61e38e389c77028c0c08e39878a00ca1dfc3c3077e00ca71bc02f030d38d62d682769c6713ec27e80329c631f2c3a6c7a70e991e7e2e987c50f8e1e8237ecdc50f3d0a262c782890ba61bf43e9879e9c5f16bc7044e2d8b6638ae32f86809c5305fc6e54e279c3a1f423c6c7bd0f190a2611d829905111e563ca85669c4b0aac1814e2384820aac1854e218b16387e32e866e8a9710ec2a54e1d8fa61f0a37fc7a70dfd386e10885c904291aae3ce86aa9c330cfc1c042e5808208c40e881fe85b70b6c2ff82e49c2f1b0c3e086de9c2b11042624e1381c607126b4c10b0212184a6b3c6050c2212426b1cd671ad20e646b14d6787360e5c6b34dff8a4e0e8c6ff4e1183a207f2707c2df05b618c411a854e9c1b0b7c319850b06d9382e27b84fb06d5358611882769abf2e1c1c58b889abb35746b083891abd35761c783951ab93826335824d0b0934e610f82251a7137fe0298dfe9c0f041c0964e0584560bf2701c2490b5e38061e085849bff085401883829bfb0e7c2124dfb8bbe109a6fcc0550746021a6fbc43b030d37d605c80bb0b5e09da05cc03d01711b9e3e086e69be708c402981d104291d063df87409be31a8c3e186769bdf0c242f984bc9bdb093413b469f83ca0c7c34f4deb9bd619dc3e186a30e3e1ea418185630be937ae2ab855b0bea0c0c37cc7ad0f7a1c8a34fc3570c4a02ac27985070f061a7c37c874b1baa15941ec4de982f605f40194de7888219a426583c5070137963e9871e8847197c15586430616375c340441d883a01fc2114dbd9b7a132a6eac59b1ba9378e2d6827a9ba313cc31385951ba1378615882e28a2313dc2884ddf8cca16ac1e0867d0bfa13221b1c363006537760fc8ddb89ee0d9c28c4dd98c46166419086709baf1f54390c7c70e413756055826e9ba70aa41814dd183ca141a6e7c3a90aa1373635d87bf0ea5372e22084ca9b93159c3ea87958f8e1e526e3c6170b2e19c26e2c7d30fa1370e315867c9b83132430883109b7f13246dec447089200ca2a5c4cf098515262a480850a95) (q (ReplayFast.packedGroup 6 0xfd61fe856f07e90fc61f883e50b090ade15b825506213dce1c4833902423dcc1ac4f91834e3d0a7c7c0e3006a056c09286c70d6e392c00180ae9f1b00d4073869a9f17148c24583829f13038c01a804901f21a943618f87833a04827c2c0fb032204827c1c6310a313e063a486d69eff114c19c83589efb020425b4f7b87d6109a7bcc1390022082273ac3c11ce93dde2fb860308e93dd62b4857707f13be62d78ef89ee71cfc3654f71810a01f42124f6f821a397a3cfc58b0f3d3db61c786a89ed715bc2c182769ed316b41f6c62d0cf90f861f083ed0b0911a60af80f9090604f2230c46108d2184a7b3c50f06d93d9608986129ec700bc1bf4f6183aa07fa7afc48d096d0b6611a802d1ad20b647aec50d03fd3d6e11882109eb3143c2a946b988d604ba031c06300be01940f386eb0d921ae47abc11f001602b2787c06300be00340088f0e9eab12340a54f538a46153a7a8c107025d3c3e0568f0f02413d3e1c0854308493d3604a80ba9e9701ec20f4f4988ce04ba7a3c07b096d3d16285846906d93d0e04980ef01a117b63318f410f2e1c943ec85ec9e8317ac2f88f3f9c56375e6eb83029e7b025c79dc0f301751e7e3cf8e1e841b07340f4820d09fe146c2a74f398ef6196279bc5551c553cd606f80dd1a953cce04880c89e6303ac0708c9a923b114c48e4f2f872e302a796c44309291f4e1ce87d29e571dec3eb4f29839a079a793cb4105962e8a792c6790c5618a41b683f29e47010c01e83f69e430c9478fc5990ce93c760b5813285730ae41884f1b812a061a78cc70d05a13c5e08e82d09e2b185c3394f13864a3c463108e969def164c77b4f0f8d6e1b1a786c3b907b13c2e2cb86749e130a9c1774f0783be0d2c28c4f058c66184a781c1df0a093c060f286270a093bfe15387ac9dfb0c5c3ce4efb849209ea77cc2490b093bde1ab85069deb07e41714ef389fe0d6a778c6231c493a663188e989ddf19343094eed8c621442775c09300653ba62cc8e1e9d57188c7554aeb8c8618fc5754ee782ce051a772c1f90a2537763178ddc9dc70c8c3118672851703142e0828a9dc31abc3e14e4d9c9a071276fc6a90d793b76042808109713b6e2c1827a9db30aac1824ed782d2053276ac5350a25394e0c18181061e394a769c07f06d53b4621c84749d9f18cc16f4ecd82e20c12765c2b105bd3b260fc85a90a313b1e03d84b89d8b0ac43094ec38b22187c70f4ec1813a035a75fc09701710d0e1a183689d7b00a415d4ebb8faa3ae634e8e1e9d6b14ac29885690b9238fc75a82109d6f10ec2384e279c4e19c275ac1d10a253ace19f837e9d6319c472a83049d5f05c46fa4ead84660842755c3230ce13aa61ac873f00cd1d1e3a387b69d0f16947434ea78136033a752c69d0f7119de1da86769d471c1c3534ea185520c1274fc09b01ad3a76353870705413a6e29c8c3d8b2630f274cc1f905b93a5e2cc86709d2b10ec266836708e13a4e366869a9d1f18bc2884e878c52144273bc10d030939d62668e658876130a3c3c4570ec31d843c34e258b2e387a706c5a70c5e0d9c2884df584820c743388def9caa0c1a06ac0f101a919de32e8241063a19da6f5c4d306d9379e08681469ba71a9c38382a29b7b11042614c3d86ae140a3e9c33f07051f1e348869a8f83127c32b47bf8cd63a1a3dec0351ce91eee0218e0c8f6b19746f547b3809e3a3a3d8c3b91bdd0a2614c82888f5f19a46de47a9807a37d23d3c0551bcd1e960cf8c3c8f3b198c6e9479b809239923ccc5a304fd1e262d18e768f0300e471243078cc60c1a281c4f30a05047e01b811e83d300e40f441e78072079a1adc03b06b50d6601d835886bb00ec1ae40ad806a02b2057c035015d02c601a80b0827b012409e413b809204ea09cc0490271048e01b8122818f011c06340c9808e0322065c0470195082e025820a841b012c106420980960822092c03702490d7e01d835e841f012c1074121806e04821bbc04d06ed0de6026837886eb01341ba437b809a0dea28fc4f50a3d1df63e387808d5f1f4c35747478fa61e2234bc79d0d2d1cf63ce873c8de71e7437946e98f3a1ba235bc79d0d6d1c163ce87048e8b1e743a346958f6a1a52378c7b50de11b463da86d08d8b1ed436247358f6a1d1238ac7350e291c4639a87108ec31df43b0474f8efa1d3a36dc77d0db51e5e3d387988f071e9c3d2433d8f7a0cf23bdc7bd0f751c363de870c8ebf1ef43af47338f7a1e0a21bc733086d1cfe399873e8edb1ccc3b647598e661d623a4c7330e911cc63bd87308e0f1dec38346f58ef61bd2375c77b0dd51a4e3e086928e771f0439d472b8f821caa348c7bf0d211bbe3df86ee8beb1ecc2fa475b8f6217d239bc7af0be91abe3d485f48acf1e6c2b346ad8f2e159a21bc75b086d0cf639b833c80cf1abc03346a78d5a019a352c6a700cd1a6e3528066802b1a6c00a46978d2e005234cc69900291a5634a80148d271a4c00a4e9186ae164c31283d9014e09f40ef85068607198c181430b8cc60c2a182c66306090c2633183088ceb197433a4dc78cba371a25ec6610979141627985048a0f13cc283469f8b361a7a1a2c0550689397e0288e5e9ce713e47394e1b80a6386a6e1c6651b8538fe27b8e3e9c33015470c4e35849a38d2714c0511c51372e3348dca9c2b19a470a4e118462) (ReplayFast.packedGroup 6 0x5845b18b6b140f00ec544492589ee16b42fd867d140e2f9c6f5860f05be15f427e827b04ee40840ff807d010212e47e98f4d0c1e17ec16f8b7f17022e4c5ae8b2903320b1c4924deb82d6119c25c4be789ee16b42fd867d140e15f430784fd00fe020c0428be704f609dc05d81ff004e3d2416f4be7810a13dc2d685fb0afa183c27e8be705be358e0ff827697cf16b42fd867d140e134c25883a10c021834514849a940f16b42fd867d153a281a59ccdeb06d52cbe16f81fe953b15f430784f709fa13ec2fd827b04ee0fbc4f38e0b05be02140ff4a2b89f213dc2a482c717e62f9432a84531539289e5ee8bed058e2cf2503c4f909ee1a342a484fd16fe2e345c28b930caa2cbc5138a9d203a2ca45938a29042a281a514c167020a04ba513c4f909ee16b42fd868d0a922e4c5c28b7f171a19545978041045e0e4c01d81650c1a3f4c23b8a2916fa15f413d8ba7144d28a627b8ff905ca281a513c2bd02520bfc719871b01262c3402380df1c95281e5bd84f909ee15245c98b7f168e0bac5138a290a6e28aa502ca0714092cce59c8b33058a2caa59cc2c705922e62597cb8116fe183c27b85fb16f20b741629038964f02040fa8132964b13e427b868d0a91249e1f580ba924b13dc27c8925124d2bbe1cc839517ed2ae60e686aa956f2adc0cf8195164d2ade599819116cd2a8e0838f4d09a604ba545d03712892a1e35486a50d6a1b0c7ab49e788da0fbc1b7491d8c02183424b84f713ce247459c8b41164a2cdc59e8b2b090614045518ab90a762ada48ec60d0bf611dc30084970c1e0b8c48e8bf317ce2d345f28bed0906114c5438a8a923b18342fd8477033e252c5fe8c0f1e4e24724f3c60d0bf611dc30084970c1e0b8c5c08b29170e2de45a3901d171a120c16589e6956b252c25889371276251424f8c0e954b2a9457d819d16652a960cf8aee8e632af427c8abb156a1cc459c8b41165e14742e78ad48e63012c075803702b61cc44a58399033e2eec2e78dd28e63056c01b80eb180a2a941c587310d4d2e9e00f806b01752996300860d09222ca45c48b87171a40745324b2d82ea2afa55acba7176a2ad45964b118096011c5884ba58126034a577c1a115dd2cee6b18abb07320e5c6074abd957a2f3410f8bb4957b08b41118ba4954b2a945f948d381d62cf45a08b2f157a058c46985cf0e0623643544abd81d62d0459785cf05452aee5f48c0b16762ad60cf894a954b067c1934a8189f22d0459d8b2f165a173c59c84010a3a2a02551c4f709f22ad455e853d15751bf62c486fc929713dc27c894a94cb100423f8a64953b13dc27c8aa5153a14dc551494f827639ac252494d820e04c24a5c94f129a14ec29e894a940f14dc5034a038a72280a81cc50114013fe60b38ff8a06f13dc27c89410a7224fa81acbe10caa3032819d031159614f456a50318a7214ec566502f9bca1c2a816c027017524964928539124540ae2808b84a053055409d50278e7a1b4a812c04d00922d4a544c0e91ba52a1e27b84f9151214e454349518c02183427c84fb0702125a4a6c4f709f2254429c894c8167021c0598e32a047159425e502189ee13f480fc23503fd40765c2845317191f9e27b84fb08c60db23f2c7e50fce021a3f1c7e10fc6021a805c3e712ab0e941b54953807e402a4a7c4f709f2253c4aa853712a5406e033873f06bd235e582819d167d234e27b84f911a6235c29b88dc9ef703cc7bd4ff18d523fc2751cea3053d4066079841ea02f13a44b4501582fa05ec719501389de29b2808c6010c1a014402a849b119213a44544e618cfe398c730500f96fe2de41648b28a01b164c1a683b707b1402e0839009812a38ca803c4671e3940162648ac2a00718a433e50018b6618e471547918c621e427ffc4df146d1bde1d186f688f711ec2524ffd871a0ce42298379094e1d163a2876a83b3076415d4fef85ca3fbc7fdc5a90a213d560b48f549ff304140964ff782d212341d084b48def08cc37b4ff5867e0db27f9c6c3023d3fc637081c89fdf07440fd4fed8a663ab42954feb8a3208d42884fe98b5e09f27f3c16b1c0d3eae30c8faa9fcb2724277895c9fc73f8418847c58c221f127f0c58304aa095c3d74fdf89f219347824fdd88ee0fbc23a4f0588723c127edc7cb0f0617427ecc07b028d1f1626583c70f893f5e0f78fb29ccf1aa47334fd58a7a195a7e9c4d31b853f462678dc29f9f1ca43ee8e2a9f9b0f046e54ddb8c5e376a7e5c6b501593f2615a8d6905c53f1e715855f06053f16386877b0f5a0b44227865a9f8719643bd87a29f8319342954fbf8caa115a39bc7970e6d0d0e1a18369067e1242160c2c10d5d1f363e686749e0f1d3437d83d31e0e09a27dec23d06051bf62d986390a7a1bf47154ddd8b5e37727ddc3c1078a0daa7dcc7d91ce214140ef82dc9f6f181416e4fb58b1619d27cfcf9f0fb13ece15882dc9f6307e42d482769f5f1df43d04f399e721f5a7d6c53d0a0a3ea432c4fab8a7a140a7d4c77d0f713c0e7388f029f4f37147154fa588da0b6a7d1c27f04f607bc12780329f430c7433a4f9f8f06174a7cec623062e19c27cdc1df04ed3b961b384788f2316a477246fd8dfa174238ac5bb040e1e4438a82f09f3300b401381411e593e5e06e81ab03893e56088810f0c251afe3a486be9f27114c1fec0f90245))) (q (ReplayFast.packedGroup 6 0x41a45f38d970442360c2938d99067241ac292851b096236441178da1044e35b4016821b1eba017468c806500c203dc013802100322eec5df847d08860de4309874902261b5c695813b03523522835c02f1b22089c6b6822f1b4241a45f38d9719c608846c1805d1a320af415a82df1c1e17dc2fe85271b32417c6ce849b096141a68348ecf856a3b3a834c02d19c636441178da1044e35b41108d83043607fc7ae82151b22089c6b6822f1b42143c6cb84ff004200640168027087a112c1108d8300ca2eec5df85270a4a3664309833902260d74695873f0d9638146a4506784e20fc405d50658a1e153a831c3af097141862928214a0bf120c03280611f26114c54e505d98ba416e1f78d9ea0b3069c81f9044a0af149c10a505588fa0dfa829c1cb039206748048c5ca0a30fbc62e904f832e40e2826c3a906d9412e1d183829fe70ebc25b4f7383f63fec0ff450d87de02ea02ecd91020a338c0868d2b00c2086c07b802d005e2eec5df8221044e08bc6c18d6d1b42085429385251b323e54286863317ce365c7f9808302d236746a4845303223dcc1e4805c9fe708bc6d0821b005a08846c182150a4e366401782271ada2eec5df85251f2a14343198be71b2e0ce415e851b020a338c032806101ee3fcc6ce845302461b043a0847f06f13fce01782271ada08bc6d08bbb177e086c01682211b0608542928f950a1a18cc5f38d97020a338c0868d2b075e12d47f99049832235227f9c47d1b220414671806500c2086c07b802d17762efc1108227045e360c6b68da1042a149c292851b1b323e5419c850d06f20af47f98742a08f0a44659504581a232ca0e2c6df035a0712821c3c907a202ec62e5041842a360a02ec15f005e40f407b81210d861b7c02e81caa07f06bc0d58d19021a34aa81ec44b08a60da46cb503b867e0e741b45039811a02ba81bc38b06e9396e0aa81a91cb604ea80ec43b0991404636f81caa013069c0d78f979e8632ca7c2c09301de02ea40bc43b0989205640b8815010d3dee1d584b69edb02543d44f67820e298a7acc04d1ed93d5e00c8021010d3d260ea82ba9de7005c00f80869d6701240d48e4c9d530fbc23183689c2f013419c8ea89bf70eb46fd4e0b836240a2702c15b1f09358e08a843b0319025e04b80990b09358601b81cb0dbe1b8436186a9000a048260fc50f06d5032620281b301912f9e1d48f66972f100c064429f806e0a7a5b6c03702be0e5c14f4b67867214741bb46b9820e1ae25adc0ef01712d3621c849a884f0eac2134b3b87120ce41ba83590e761d0a599c38700fe1ce47bf83c901752c9e241813a95df03ec164811e95770ea47ac450d8a1a0b9255ac71d05f92a8e0908a9d8ece1292531c16b1e9128ae10e81cd03d1289e0748ff0940f109420f8a018b420fea4ffc1c71c2e04824fec39d1d6515361d684210a9a0f24779492580760e4c725491d874a0f9c23683688f4b1e9460f81951851234e316862903fd1cc639881a1032a2bc23f5c57d09ee13f473580bb00fa358a3c5c48316b51df63be878a8e5f026c719472d97e606545bb472b974e402238acb33172e2f441658b308e0b119c51445378a6e298a343c4f709f227f4500853b13fd0c9e5778bfd0722302a14fce4b0d8e0482059c5ad0afa096c3368925164a1c543438f5704ee02cc70581610e5a2f9c5e68b77045603a43f58b5b11a60c9c397872b0e0a1b7c14f8f97038a0a0459181a7019f03bc04980ce91a70af41638ff916811fae0b084f9020206a40e286dd0d9a04e41758df317691cb65f38bf2816716b42be827709f613dc2fd867d1672096c55b872d0fd607d40598a29123a06545f98be5169a234c1ca80491ef61734503491d96ee2dac5a18b63072a012450385cd0b9e3dec5b648d397e62eec5a68be915de173c0248a06816716b42be8b0b1fa604ac0948ba701651fae27b84fd0b5a07fc03e8081164e1fac096473196ce064c57d46878afa16b413d85ad0afa1a1c6b0821b010201f403784fb09ee17ec33e871516722c944928b0b0c0215cc30684f904b619b404a8f4d12a638cc26983eb021a12e42f08abb1676234c1c084970e622ad4513819f14562f42343c4fb09ee16b42fd867d0e2a2ce4592860f09fa2a74028805500d601b47ab8f4d1546134c16f84b903fe24743438e049eaf16b4735c57d04f5381680888ea953b16b454e4b2f97a2068457c4b0b808200f413e47158b5a01c40428715153b15f430784f709fa17ec13d827712a62cba38ac387010a020c03f8b25124a16b42fd867d0afa13dc27e825b0e2a2adc396816104f609dc54e81ff057a38140ca8b7716c62dac11780e9007639ac05d8027012604bc5858467008e1fdc5b84e6b89a60fac5148b6d1cd62d0a702c161070e01fc03c807117e62eec5f2822f01d200ec70280bb1c660fac0828be9169a39ae2e780491ba5381611783870106009c049812f162a119c0238bed0fef392c32a871b05fd1fae0138fd301751cb65e8819516c91c56307857d06220e1c0428b25124a16b42fd867d09ee13e427e825b0cda09dc54e81ff057a382c0b0868d12962fcc5fe8bcd007608ac07483270e5a1cbc38c86a90e0a0bfc70280490fd61fdc14f863b05561c52705cbe317cf1a344a54a07940e08ac5dd819516c5281e0b08be7032a2eec5038be497cf) (q (ReplayFast.packedGroup 6 0x99c12e8697076e0f4c783874b0e4a0cf42188433027a1f440bc435399c6018462e808f04fe0f2406180f700ba0a7c1c381210d821b340178d9d06a6365c1b484631b3d0d4e1c3802f17762efc1c48d991f163e546a487491a310bce1e4838709fe0d4c1b58d9684ff030c07b805d053e0e1c09086c70d6e009c0178bbb177e02bc007808d011634ac659810d022a044c68c861304fe36747c58d990716366c07881c101a109fe07b805d053e0e1c0908037005e09fc6cc82c38a460e02047c0c300c201946b68ce3006e017407b802f177a2ee45dd8bbf08960bcc6ce815f08a611542278d971b3e0ea41b683690a160f241f38d9b01ce0e5c72586a50d521ef436386b30eaa099c12e811f015e0b0c046808f1a56045408986130c6e1cdc20b85b508250bce225806100ca35b46718d9f075e0bcc68c816909710bce0a9803701ee352407182f3023e0b246c842f380920ebc02e802f0d821b1c3668e4b0f7636641c4838b1b2e366c08dc3e706d101860328ce305e6046c225803700ba03dc013802f1a9206440ce8d2b18ba367c08685251a3201240309009096a36747548d970e3a366c1c88e4b0da61b5c814471d81e60fac79e87a8896b114c81e83ef1b2d0bce0328d6d19c6009c179813f1a3235240c8819d1a5631746cf84b51b3a149438e83970726366c6cb83e71e751c760a98049006e017472586e320a5149606c80eb1e9a0fac6cd44b59a9240240a98049006e017407b8027005e3aa46cb84b51b320e2429280bb00f6036472586d3096e11f4814452587120f241f58e1701d6366a25ac15301ee1eec3678d910d860b24091427f871a1cfa13ac2750ae209fa179c0611a3204fe08690491a5501861d78d9d02be0ea46cb83a31b320ce41d68d9b070e01fc07b8027090601843a086cd206e2c9c201852480cb01946a440c3805a27fa032c0c300ca34640868d2b0222338c02e802d005e064409f8d9707522f9c2878c1f05e6112c0ff83c9057a18cc7c78fdd18b904fe67180651a320434695819102b6030c02e80f700420064016871d096a366c1d6808702d204fc6ce845313fe0a7c07180dd1f2e31724ffc04d0096366482b8d82896b1c7406180651a3204346958ce301d627fc6ce8169075e12d24ffc0eb0322056c02e80f7004e114c14f89ff008e149238ecce300ca34640868d2b0322056c06180f700fe01ec06c871d1b3612d46ce84530e7306b44ff44b599c6019468c810d1a5606440ad80c300ba03dc25a844b053e12dc026848d1b3112d60328d1917762efc061810f19c600dc02e802d1fee12d46cc847d091e01347ca869b1eba383c20087410a360dea38ec0d900f601fc0868d2b0322056c02e80f701e232cc023829f08960bee22984b91b39030e0328d19005e2eec5df838705f636640618d970726149e6ce8351891a0dfa032cce300ba03dc013802f17762efc09a815300ca36641d180c31b2e1c746a487390f761b5437a835119660e04069851b0a4e0a046c18e8d041d0d460a980f70722366c6a487390f761b3c5dd8bbf06a231741d1802d005e0e042908f4f083e07f413883e086a3022c1a8473983620e446cd805f02a603c40798cb318ba067404583510dbe071a1a8c19d00be1acc36180af06a23e1a38ec0651b32338c0a98049006e017438e80d90d361b343dd471d82a6012401b805d005a00bc6c887bb0daa1b4c38e8e4b0a9a1ce40ff82bd05f91eee6a4874981ee04d40d88e0b027211f46ff8e8c8e7335241d180eb1e9e366a061c3a3004e008400c802d005e2f9c287843d03fe0ad43198f530c2501966718153009200dc02e80f7004e008400c802d005e0bec0328d9d0186365c1d48be70a1e307c225843d03fe0af4319812308ea3f7436383e718ba392c1aec0e71b35030e2418153009200dc02e80f7004e00b419c84530e7e3e4c15e81ff09fe0d7439c873b0e821b3406186a48e7f120c024805d01ee009c36086c70e821b3472580c386ea2c9c06c80c30a4b069c822406585f601946718153009200dc02e802d075e0bcc6cb83390a9a1a6c292874103fe3b3c15a8e0f0a360de436bc47d0961153609a802d1d1a352410880dd208d149627f8339075e054c024803700ba00b434d80670e821cfc1ad835d0792112c25c83af026a01ec74682150422146c2a1829106ee32cc20184211b350bee1c683891b3a0bcc6cb406599c6054c01b80651b3a0bcc6cb848505f511a61f58d9e85f70ce4024805d01ee04f417d86cf0da6146c39d8e4b01b235240758d9b0bbe153217dc13d1f020de2179c3af005a00bc28781ff056a1eea032c15301ee00b401784690d9e1b0c0328d9717ce143c22581ff057a048a032c4690d9e1b0c0a982fb1f2613fc15e81fe80c3054c024805d004e0eb41d48d9b1b2e3e345998c5c80bb00b410d806500ba34646c88227045e35b46d0806107460ebc1d48d991b3a365c2928ce320be0af417981ff09fe0bea292cd91045e36841138d6d0442360c10d802d17762efc29240619b2208bc6d082271ada08846c1821b005a2eec5df80610a4b418416c40619b2208846c1821b005a018410a42fb88a60ce4234902706b901860178d91044e35b41178da120d22f9c6cb8ce30442360c02e8d1900c2146c2938d990a4a367482f848305f63ff2292c02f1b22089c6b6822f1b42) (ReplayFast.packedGroup 6 0x1740e2839d1b3208360268e66838b367c0868d2b032200bc81e84b50792317404680af0d66071209fc08f1b3a338c017813f08a6365c6cf8d4901d6038c6cd8c5d074a12d209fc20d1b32003c0308da1011e36741cd806519c603dc09f8d910caa11fc133435388fe3662106c08f1b3a338c017820d0527112c2298d971b3e0e7481d84b507ce0d7462e420d801e019467180f7041a04fc090420d80c236840478d9d07360194365876d1b2202c632a84aa801f01846d0808f1b3a019467180f71a3202c40078d9708a6120409086cb0eda0e6c252400f8162346402480611b42023c6ce839b00ca338c01b805d01ee0a4c6a4800f024208343608d9b0d9a032c3cd400f87360d6c1498049001e0d4a1adc049006e01741d28d9b01d6399a007cd9f073600dc02e802f207a12d41e483e718ba366c0718f8d1eb2392c3a086b50eaa1dac05784170952003c29d837886a7367c1cd8049006e01740178d99073a12d462e80e31ccd0a4e017847d090636641ce837e84ff0f9c6cf426782421d9c25340c38a36147482040b19a320124030808f1b3a019467180c31b32120c0588d4884bb0fa405d420f98ba03662868d9e816336846ce839b004e067410580b118ba367c1d8807f0a19030e68c80611b42023c6ce839b00ca338c02e80d9073e0e746cd8d9708a612040248037094a11ec3b280e701c21b34061420d81d611ea06ccd19009201846d0808f1b3a0e6c0328ce31ec611f46a480b1806e01740178191033a34ac62e8d9f0a4a12d423d408f80ca01846d08ce3006e017407b802f1a92023c6cc83a10162366c075839901b204fc0ce8d1918ba0124804869b02f31b3408dd055027503660308da10162366c1cc8d49011e36641d0806519c600dc02e802f06fe03ac2468d19009206c472640b1811e36641d08061004e00bc05880f106fe0e04069848b0b920a4429640b1811e366403280611b42352465980dd207e011c017802719c6082c1d0805d1b3e02c41ca8d9708c6046a058c0371c99023e6a4806500c23684671803700ba023c6cd83ab0162346408681691a563d5c06c80f11eb232cc35e903f080e3cca058c02719c635240478d9b041601940308da100ba03dc0168bbb177e032c05880d901c6153406e8c5d027232cc36a86cf1b221bd4361811f057a0b246b681fb04e22e94140820d052605e2106c3ab07c2107a058cd49011e366c065802719c6082c05840cb834e032a105c19d18ba367c0e6c0f3124d032e013903f196603c4068408f8196023a0bccd830a3a083a065c04d00ba01846d0838f00ca338c01b8d4901d6392c36380cb1a3204340a28d2b1c0a112c25840cb834e01340308da1071e338c01b806500ba3524075869b0d9a12143cd40b1809a01740308da1071e019467180371c9a3522047c04d00ba01846d0838f00ca338c01b8d4901d6392c3638f590d6a03dc01780cb010601ec6c881791b2e073414f80b10896023a0e6c19d039902c66a480eb00ca338c07b802d005e047c15e82c91ada07ec12d80b1039b31747548d9e82f3338c01b804d00c236841c7805d00ca03ac352873b004e05e2065cce3006e01340308da1071e01740328d4901d61a9439d802701963d5c1d38d9702f30ce4821835b009a01740308da1071e0194671803701d6392c363869b0e8203dc013802d17762efc27f85011ada07fc0fe82bd023e067462e8d9f1e86419c65984031c362d9c6c140cb80fe013402e80611b420e3c0328ce31a9203ac07b80cb1a3204fc0e6829e8197013402e80611b420e3c0328ce3006e3524075869b0d9a03dc2428e0a818731743cd8f911965023e1e4836880cb0974671406199c6097404780c300c201946b68ce3006e017407b8021003205e46ce83af1a92032c04384b701b203bc079847d1966366c81f820b0f363464086848d1a563664048838b1dbe2e5a105c6cf0d8604840e6c44b0971032e6a483af018600dc02e80f7005a05a468c8d910592047c36086c70d761b3437786e90e9236640e6820b0a9a08447258281052232cc81f80cb06e61e6a105c0f7023e1b043668d49201204e20e6cd831d1a08320bcc08f01860184671805d01ee00bc09e81210d821b1c377873d02f207341e4905b1b2e0e4c4928f7f06be0d646cc84ff00260e8c37b854f1b06146c10582811a9203745d28cb2839b338c03080c3011e00bc09e902d02f3017407b80d901e62db46cd413d8896114c6cb8d9f07520fbc1b4408f99c601840618c5d011e05e41338d9d02be09fc07b805d005e04f40e6829f071a0cf61bf8d9884ff017407b8387075a0d7414f413d88fa3174047806101ee338c0bc82671b3a057c09086c10d9a17f42fb827f1eae050468c813d092e00b482b8e8c84ff03dc0af81210d8e030c02e802f01b22db44928d9b1b2e142c2a9841b06d5099e07b802f075e3d146cb82671a32054c09086c10d9a054c02e87bb1a9236641c48f8884cf0ebc061805d01ee008400c8169010e036412e829f07123d7c6cc417999c605e412ec15d1b2105e662e8179039b038c6a4417998ba023c03080f719c6048436386b70d821b6436680c300ca35b401b805d004e008400c802d005e2ee45dd8bbf053e0e1c13f83c906a62db41c9838d1b2e36641b4836b087a14241618f950c2634640898d2b20ae02346c180ad039a)))) (q (q (ReplayFast.packedGroup 6 0x34640828ce3000203dc0098d9900be02446d08235011e35b46c88d9d0592017454e812280bb00040488da10466360c02580131b32023c6ce805f00ca003c68c810519c600dc0868d2b010a01740178293027a40f43528c5d07921acc82740918026366402f8065001e34640828ce3006e04346958001010a017407b802f0122367405e8d970216046c1188d911b0619540258267052640f435283c91b3e1acc828411b817a365c08580911b3a004c6cc8065001e34640828ce3021a34ac0008085005e35b408d8293207a0f246cf83ef18ba413c35a86c515de364208dc0bd1b2e042c0488d9d0026366402f8065001e34640828ce301ee2a8a088c59d0a25042e0078d19020a338c0868d2b000201f40138197041d02f60078d19012236740828ce308a6004c6cc805f00ca043469580f71b22195482482668123004c0478d9880c300bc1a8405f801e34640008085005e017c6d0839b0a4d017e017800f1a32044408780611b36017c032810519c60434695800100fa017407b8027046608d46c18d6d1b220b240478d9d0236048c36386b70dd23ca4515825b05e6413c1c98c5d1b2e0fa405e408f801e34640008081010a3d7a009c00f1a3200040408085005e2eec5df8013071a0e241c78d9d1b2e36847a284b7091e3e52009c00f1a320414671810d1a5641240078d19020a338c000808f1b0636441188d6d059208cc6d0804d00ca0434695810f0102021402e802f17762efc57786c10d8e1b2c3a086e90eda042c1bd837500260ce40f48d9709fe14e41b6844b0122129c0a68d9d091e1182085c04d000201f401384070215023e026800100fa009c047810b99660344048c065001e34640828ce3006e0434695805d034e35240c88d9f1c9a3524000807d004e03ac071810b1b35023e203800f1a320134032810519c600dc02e808f00260dd43a0869b01ba3522047c04d00ca003c68c810519c600dc0868d2b000201f402e802701220dec1ba851d067236846cb82351ada364409f8e4b0d4e1b1c3758aef011e065c62e413f800201f401380e101b604fa048c00f1a3204346958091009a01940828ce3006e000403e805d01ee009c3a187410d261a6c19c80e101b6365c09fcd9b04ba3172032c00f1a320414032400f801e0004042847d010204fc13fc4b71b39082e000802f010a0dfa08ac1151ec904fe007847d000202140178483067904260458108801f003c6a441218b4e376a08dc001010a00bc229903d04fe365a085c92718b9042606d80ae8197169c28940c384e21612047c2c91e52096c05c400f8092000403e805d004e00bc0aa800f1a560454089810719c600dc0478d9b01d6018472586d320b21e6a047c00f1a56041c671815501ee009c065820b20521b3c36181210896030c0478d968187112c0008081010a0bea047c001010a00bc13f8368801f003c6cd808f01c6030c62e40d987c202ea061c00100fa0214234841e811f003c6cd804902aa03dc0d490290da61b3c3618001010a0174017808f1b2e00ec7258389072a36646d083810a8e3dc2047cd9f0002021401783e7123a0da4671844b1c09003e024815501ee06a481486d3001e03ac72d400f800201f402e8027005e06440c98ce318ba367c084810b01b202ec6cb83eb0076366c07580611c95000602e80f7005e003c08381051a5634640248d49035205540008d9b027e32cc06e80c31b3a0d6c0798c5d006a046c6cc848520521b4c7258389011e365a08dcd49001e041c69580011b36030c6ce835b01e631740c9835d027e32cc0828d1901ee00bc82a80dd1cb5030e1ae8d49027e32cc06e80011b36003c0828d1902aa041c69581a90092017407b802f018636646cf891d1b2e2494369811a8187352409f8cb301ba003c0828d1902aa041c69581a90092017407b8b270da624940618d9686bb352409f8cb301ba00046cd800f020a34640aa81071a5606a4024805d01ee0e7c1d583a51b3236746cb8b27124a1b4a09fc0011b3603c409f8c5d08d23e1209fc00f020a34646a48155020e34ac0d480e3032604fc0e3435b804200640b583ab010d04fe0618d970076003c0828d191a920554024805d0dc21b8c3548925070e36740b58f56818700046cd800f005e023e48e8d9e8003352400781051a32041c695810b02120174013802f00c2023c62e835b0076365c00080ef01b100061ad8001027e3684017800f0212042c0308d4901d6041468c81071a5606a40168cb306ba36640bc84030d7a1cd4061837686bb0d6c01d8d97001e00bc1ce835d06d211b46cf435d86b600ec6cb805d001e041c69581051a323524017810902160184047905c86b700bc0078109021601846a480eb020a34640aa81071a5606a4024805d1fe107161d0808682f302445cb413f805e003c084810b00c2352407581051a3205540838d2b0352012402e80f702f21a6c366813f0276366423e8b271b3a05ac7f94179801e00b4017803b0072365c6b68be70a1e04a40ff413f874603dc00781071a56041468c8d49005e05540d4817880c30e1c1cc838b1b4201846cc408f832600d407581551d6501865dd8bbf07220e5c6cb8d9d1e8a3e2c309400f827e003c0868d2b00c236840478d9d07360194671805d1a9206440e28d9708a635820e2c10d1a56064407b8739021a34ac0c8839b006e) (q (ReplayFast.packedGroup 6 0xc41e287ae9e9f14d478146478852191a7a3c197189532a629a87b58696144233bc5970b8219da379c5c10f2d191e32387b48da7195c22686e28c77064422c453380a60154299420984121bcc36945b18c7e0a9c654451f8b6214ec31d851e9e8b159412183d9006a1f1a7a0c53b0c76196279ec5a70a2935a66b481309e7710341074f39822a061279ac3c7078a0bcc01981ef05b93cce22086128c7b186c31e4f318ee21c84795c4bd0aca0c1a6e6c61b1b993ca61ab86e29e4b02540c64ced9aa2067467647c18696046422e463d8c7a1f02787c11503193c1e30d83570dc61d8422e4f03881a174277fc5b50a7a16241ab840d0dc63ebc2e84efd9a1e3bd639184bd0ac21eb25f3c1f904ed14b62968be70a653bb60cb845c8dd740ec7f646998dd61a62773c5350f213b7e2e386490a593b3e24f84589d9308e43cb4d0f8cc61dcc3bc87ad0e52158c1854ca98c363f121f1cca90376343a1a0c249068216bc12484f70a9a07e41f1434189ee16a42a683411d513b16020803d04e90f361e685d486d33e0c1b485129d6700ac01781849d5315343c8836987520da20c7c02f031d3a563188ef49c0316847004e8d8c7e3bfa735c64d1ce509b6055859b04d9342e6798c6f033a3562683c59b0f2d328665081bb1a0d329668581bb1949396e64f81bb1a09394e0d18d589a1b329c0dd8d0c9c9b06c40d98c86990b321468181bb193932160d881b31909391661981a31c7b32f40dd8c789867305c0dd8c329c6f093415883108e8f081c3a34e2f9fc21f1418843638c620d8a713c42b1c31388e2c48fac9863067c0d08c309c37162429e85049c330ee425e4e17812e02ea613c19f0342309a1a0c3410b0929ce53983109c230d041b74e0f874e0db26ffc5b70ba50d8e2d3851106c6144a6f6c1f30065376e0158e369a5731740c98d2a9b9b18f424f865a9b9314d40ef85129b3301541be80329b2f03cc0324b6796ce130a6b6d03b0a220e8c6b64d838aa2144a6b6cfeb0aa214426b0c775010a0ea40fd85128e8f18ec2d8853b0a3e1d1c32c40cb805e032a3d8c66108561eaa1b1c1f306c51dd628c8feb03f5159e1dc85670f2e1ca43ba87b094e729cc60f4d19812a02fa659c53d0c32162480087d91e0609da60fc2b1183e041c16f4c1f85623ecc0fe8081025e0b7a5f3c3a30aa52efe2fb8fb6977b05fc7f14149820a05220a6c14d02ce0b7a5dcc3c10b421d9a308c5910c3e1412262c611056a38f42654449898a131c2248ba5878e00ca5cbc447078a130a5b6c3c11c5d2d9e306858496b719c472a87d09667168c6f642b794e60ada593c53d15df3ce48004abb8b661624800853d1f3d2ad629c85ba896b24943e1855f09692aa612485a30b092a8e313853d0f752a762d7827a94e700a4016818694df197c2df82410f2e1c943ba830b0be612f2515cfc30ba527fe125827692f31654313853d0f763ea4780497581560c7c628496b8a7a249e3dd8f2b200124967138e2a923b3e7472a8efc8fd70aa418a8ecc8fcf0aa41898fbc8f770bd431f86588f37056c6b047678cd6394a27ac65f09e9146e2c5851a8a2f162c28b4765844e2ad23a4c3891c2d1d162d58f24868f01541a345238c86148a1b9c39b06e51d0e7ff8a388e7f15ac3f5473d80ea3e6239cc1051dcd1cde2ae8f40851316dc144441385563ef21adc38d082502c61cd80b082f305741ad40e181c205e2064c0e101911cae01e872a8e6b056c7c3414b82d2052a227c235089d0dde11a83768e3b08d47ae405f8786017a35cc16b0d711bd611a8aba8ddf0ea460f46e9874e3aa2371c5891f551b662b58e6a8daf038479a46d581da3cc2365c62f1d291b060a9879a8d6f198c711469781262d6a349c39d1fe903be0778ba48c0b0e9c3f3454d8c623b22298c5ab1fa514be1cf83448a4f0e7470c452580823842291cfcf0fa113d627a8dc91c81146e75d8e4485e70ad417945179c4e3912287c19d19cd0f8e77c83e304f1142639487cf0ce512d66f283028933142454b858b152612d42848a97093228c4285850f0956190c507450f8556283a285c31d126d12662848a970b2e292c53384e909c613bc5428a8d12da0f0424c45098a122a3c2c386290cfa1a343448a931532163452584d1151a138c53345098b121644549868d152d13763468a92896b1a2c54c44ab8aaa156c79f44a785ea0bb2234c5c90a5d052e247814a81970da4065836c88c303cc06044558c5e145a227c3a920c910c623f84130e8a1292209c47f08020dd21d8c64d0a610dee0fd8eed03f90dde28781fe86e708bc0b286a886bf168c2f040b182ca02c21acc00906b10d7606d808b080a03246e6841280c73c3c031435b859204921a9c0f307d63d321a8c5690af209da19ec0f101a50bee05180a10b090bce159803283a307447ad4293883a134c347427fa05e0b42133c7af030200ca12ec66b1d89083e1da83d2841713ec27c860d0c02124409fc39f070104f609e897512d613744bc413d827a29bc2728aa8827b13ac2708a72823701fc7a3410b8b4a400a009c01307e502f618d892c814b1f2c7388506812313ec27b836c811f17dc30282de80cb025405c405f816a093c052405d8482108a009c5af01720fd2007ce4b0ed612a2000c001010a0204007847d04fe003c1a9800f08fa082a007c065001e) (ReplayFast.packedGroup 6 0x1d7c3b887211e6241ec18c82a50f82264a857d09914311cde18a8736a12f24f4777c4e312691a662718a788a57425c50a437d8a560acc262837d1bd117b62208eee876f40043ec8783141616342d98791055f14d42e8840d1419073e11e83190fce17b46ea826d06060edc1dd81cf044a07a41578698a15b17f4261440b88160f6a15fc53d0b12186c82e82bf054a2774855c62d1f711cde17a82ab0c72198c7e187370b612b565668a551d362b52209c319082542a68008e4115a9429e4fa90a113e140fe27c82ab0c9a110430982b3056a429c800905d0faa23544e98721207e09047e9830aa14f237c4ea903f048216fc7e98422a14b26ac85089a6a147250c49f90a1a0ba400284fc23d0a450bb610387230e260bb280bd0171361418e0168184945f10345174faf9f5e28e27a7c4f90cca112c22090730c9a28b47948a3b0c5216943098f4f1d6a359c24d816920c53d3e516858d207628bc7a78510a13b259484dc4ef145d42662718a0ca12f13a450650959f2a053a295c64d0882126c248852b0286418a849c2ab20a21f0c6f283050d6e0c7448a4e43944624ac5128a1d1c86413a848c16f211f372c70a83c109b5415618e9055209d42360b88972a0ff19a42c28fd320fd422e2e184f90cd20f0470082391fa6108c829c5bd14f93f4e0b78dca9ddb0c743234eb98e461ada2aac61b0aaa24ac512904f0c721f0c6e28e2b0b7a28322aac5c309f219a430d844b0c7e0aac2aa8949063a413c3e18de506060c1411c816f1c02136c70a455585563c4475c85550b7a387c49a87c3063a414a75cce2b1dda1f542ad8eb89ddb38ac29187d5062e0c7434e8921121e3bb47e95089946e29142748a2ea10f24b43478a45210a1f0c6e28e2b0b7a28ba842ca431e263b8c7c589951dda277a28dc5b30a35420e3318a7f13b6420612086f2a0ff08e4211507d84923ec283dc175204541e63458948a047408c185507794720aac50c46d38c3614f43694f11847a0c6c78890759caa0c0a839c3c109a236f2683c3b51a0d3b9e77385ba9d37186c74d451f840e147a838c65d0f561eb43ea87c91e6d3c3615581771a1d3a5617d818c995310a4786445f8ef61d7c30d845f1952195a3aec6af0eba1edc74a469f8d3e27d27fac5ab1fe941be18a8319131d116e24f84290c361d7c3bd906f08b53cfe2df82411e7d41be654863ca0db0bec0c24e598c3610a424f86af1cb141ae346868915c141a629e85890b661f6415f8783131e26dc833c2990ba50afe29e85890c72186c3ec87d720ba39c43bd8505057e1962832c29912b941863ec87d70f061d7c2e98ca908b9417e2c7858d1331417629e84f30c72197c30d87d90fae39c43bd86d30f59416e6f2877e8f272acc4c284eb14fd1bce2e083b50f250ef61de86f28ca310ac08e861b055205d418a8651097a15942b086f9061141662bc827aa0af16742884f379e6e387a5d2cb97174a130a82ac7c320a737146f28fc69f3b387c3398599131e0c8c4874e918b4609ea1d9c56f0766160c1e08e9114b5387618d823d0b3238726f7c4df12e512d618b82a9095612d47ce475b9bde19ca350c53d15951946154861b0ee61de4350875f0e1a1ca422c82d1061219442b1875aa0a3387c828858b147d414670f86730b160c744a1504f863a19ca824c3c11b79411e13a85a903fd3e7e29a8f9ea08b294c29e8a549e230c6c7884509862e14226c1c5890f2d35860fd8d611b053e4e7c98964a087296453e840d15bd410681e89e29ec702ec13a4dcd8f921d7c3e58e710c3628546e68a1b08523d8a3b0ca4d14a6295424f8760a07f160c1e283c7161600ca81ec9f5081a2792264c0bf1a320264264503782fe385279cc6690c9636f470a857b078e3ce2817c23d16b540b65739027930613bc53e4dcd8c36288c50a8dcd1c490da66f68368a02f296c56989490d3e27ea809c4410cd212540df8f5f9ebe372a804c19119e1400e22683d89fff11043348491092a01540df8dcb114e3d7a171c041007e0b8a0a4c16702913ff62df89249fef167c2d689ab134e400473d8f28954f13b45534ff589a219f27e2c65f1f893fc64ea853d13a53f8e2df8e2a9fc33f8427690169fc3404c4b94fb78b7e3eda7d3cfa70f853f4e4a38ec3127d3f3e33485c51c053f0e3918fc29f8b1cdc2fa87ad0e523f0e3eb8fc68e6f158c39b4fbf8f621f524b4c9691f7e13bc2738a709f7f2b1c7dec4e514fd3ede2de89c88a1314243ce4969930a25dc27189689f5f138c5174fad9d062b9a554c5c515513eae1d384b89f53233427188a69f3f0dc47c34f998cce172c7014f9792be3a344b14f93947213945174f918a861782791c079008600f40398a071e453e3e70f8ec31f1b165c5294f8b94863b0c51d4ed583be18a476a4f0f85f63c3a61dc1a318753e266cc8fec9f0f171c29547618c3614f42c482dd0ec20b7a6f6c043008214623b0c11903be11643b0850486d337b41b44f838c9612427bfc9a1076226a23c3c61b06ae1e1c7944ecf88523b3a7b2c5350c7937363e4877b1b993d8e61e83571f7d3c3624f8e958c7a32a422b47c183f23e0c3e08e948e231c443e74eed8a861e42713c7c30ede389c21587c90ebe1f2c3a68eed1e193d7e2628f5d8af6184a323c2ab0c42191a007c39b001d131615984c49eb70bcc3094f538056))) (q (q (ReplayFast.packedGroup 6 0x24c42d990010b1a1f643a687831dfb083c2e8840d1269083e2c68535126a1444206834b041d3ba62dc8a3f20021f641288e711dfa3ba47d74efd8c3616942d58a3b145a14f461e4ee98b7228fc80087d70ef61c3449682510c363ba44ef82f5054e2a8c3dd811d05a63b5451d4ee98b7228fc80087d70ef61d7c3ec87830f1e39c42d982510c3618b47fa8a2d1e5228ec84e832f1386147c51e8f4f195228da739c2ab13de26dc21581751dfa1ada46ac61b11aa0aac5b68bb905ea0c5408e82d10e1637943f58ed91c0705d44bb4bb993de139c4af4b6d927a139c48348d592ca139c51c48d183323b3a2dcc68d04a1155e4e189150e6e26da128c67f04a21a3a186d0bb1c550946186832b0652094433f861b0b72155c81645b98c7e1f0c6e28fb71c55155e7c78e250ce63ba44988999064609347d889e2861b0c3431f844b0aae290c4a38ac50556409c19789d9048216fc7f18f3f08461f5c0cc90910ebe3b3c558455784a218fc30d85b90f8637146f288d11fc6155c19789c320e224522abc2510aad234649e8a3920ee40ba2abc67f0c7e186c2dc87c31b8a38ac2de8e411fc2155c53b45b99c4a19cc498831d1459155e31f8555210d09461288557065616c625d867f12d1155e128830d897619fc31f861b1f5a10ac2ae84e7055625941978f630b710946128832b0cfe40b47018251065218fc30d830d13a224f455f8fe30faa1a747748ee3134a3d044f7430d9c060944739830d06563f82186c63f1fc61f5434e832b0c360c342ab8b6d09ee183c2be88d111aa2ee418845578c7e3f8c3ea869d0fae0cac30d85791c3e3ba42ab8f65120e25ec4ac85b11f62257a7b2c63f1fc61f643c787d71dce16c47b285bb09de14d453a89e50f2226727b2cacb13e626a47a0c1f916653b9e277893496db2db4774895909de2672186c66b09f2170c5b68e01061a17b47748f9d0c62269a739c25106560ca47f24e0384a20cac194867f205a18fc76187c31b8a3f8c7f243418faa1a74761425184a20d0431f8e0314722b1483b90a09c07168431f83c11c06290c4ec894721922b4415582410b7e3f8c79f89f908461f5c3188fd30332116c5584e038c7e186c2dc82ab20aa0aac788863f121e245449f82410b7e3f8c79f84230fae0c5c0b7877b1242372c3c88f65127516e649689c314763f8c3ec87d50f1e1a7477190851dd2277c51e8ee713290d06128832f068212d62258a39158a25dc26b893d03120c740b88d32868317142d083c10682290c8638ad1211613dc56c85b920fd0d0633f863f0c3642741558f11068213e42aa8fcf1342243c2148fc4868317141558f11096a19a42258e7321860d047a08171121d12d633484b513e2263c27b8e02a1870aac33485c5089639cc27b83411c02430c11c85b9084539ce49f8acb063a12ac33742518c7e186c1288e72a1630bd408e831505a142a612082ab0c7e186c21487ad0e461adc18181991cb139ce7b185f31ce628e456290a193a224f418e8f3e9ec7197c7b18fe31386276448a82ab1f8b0c747e24f6389fe13cc3eb87d50f5a1a741558f8a9ce70f0427f84f30cbe39cc6e58fb71c561f5c3ea869d1d863e2c55882ab08521eb2739c16f1f6e38ac3ea87210d3a3d8c35b8f8a84a30cbc27f84f30c7e186c8548e732142094486484b5125a16c43e490b0a193290c39b8946a1532594483898305560c742c889250abe37c2850c61b1ce609444ef89f912420a36155828c84a30cbc22582512142423c7f050a18b8a168430d8fe10cfe18fc7dc902d0b223b0c33787c3128228f46e28de520e30aac817c31d1f8d3ee633484f90bda0bec15a818484a30f042fe84cb065e0942739ca39158a41dc49e828d863a05c42c88eb084a317f42fd85f90bee171427f85a10896062475982fb1c023f3c0c28251051a043408382db03fa02140408235097239cc1c084971fc13a6e27f8a55208a16247dc4e8d8fae197c30d84f320d23a344fa477d956a1df474d5023a14e27ea786c2ab0cc205dc7868ef52045043e087814e9be337c41814fbf863640ba7c9c3331f253e9e4bf90a112f539ee4ea8fbf1599157683885570aba3e9c70f4ad595c22b5473d90a8a18f260c2768ab09dc30aac31f8b558b16197430d8e1f1dc21f2c3e48e710ef61b4a28bc5b30a2d1be6155816f1c521adc5aa86f8a18b1c341674f4192ca3d044ac4f238b423c8a861ca3d13523d061558f109d9f186c76747b193e627d428f89b68d433d0435086588ac3186c3ea905d157e1dc421584bd0ac21ec2860c11d05ea0c7c168497993c625e452943cd8b1a0a641e6826aa17f26ac0558942a17b2afc4f78ac112f22692770c4f31dc23b0a78bc2f5054e0c8c78b4fbf9fc613cc7df4f199fc640044ea4eab95ce2b4c4a489fb0b220bd41538323023a3c6475550bb8b6616f453c50b992fe25ec4ac897912bd42de30d8ae7129227ec17a82a71dc604741918f199e321f2285ac4b9092d129e31f8713094e42ce4f584ed12bd16c632e82f5064616c2858cee31d8627c27b1c9d91d86274a6e7c68914491d7624f861b0eb92f9e3c88be70a9a07e41278dcf00fa3d8a75ac51120763ad23c3cab314b610a424f8786a0b71a245694f318d122b1a3e0c23d1292296c18c8f2920b60c0a328c6630c7219444ee81750856186c80087d70faa) (ReplayFast.packedGroup 6 0x94630d826b0f7209443e587c31ce2379414e82ab063a424c18181710482257214ec63f0c36222c4478a3b138628fc29e86e30b6e2d543cf86570c220d54156829b05320a7425186aa85cf251c49689431dc224fa152c32b06660cbc522894913b62b4c57382ab063a09042c88df0851b0784145832d15a62b9c0f0832d0cba13cc19489db1d861f2c738874d0f1e2ad456d84f90b860a344d8879313b608ec27c844114fe170468387bf14b50a361d98e0885171a2c107426b8e421a741288983148627640b886b684a3413c7c5420f83c2186c522894915a62b9c146898483c3112c12881e10656083c13585710b3e16b42d2828b217a139c85c428b8c5a0ac4539426b841e09440f0832b065209ac314868d0a8a1f5c386877b05162db415282e917710a2e2a282b11d323b2c08c83bb082a16cc3ec86ff0c36163c145842b09ce4194830428b92ee274414c823b051629c2135c2e703c216e4107832b065215143eb826b0aad0b9e12881e10b72083c19583290c3618b4158854505ba1f640ef8e710776386c4bd84e7157d0a963eb826b8cbe186c2f985f1054e3e5c27389ee841f09440f08329041e167c2d685a50b560c3413582a51fee0b9c800869f15990b9e3eb870d05ce17cc1538e8d13e10b9e30d90c1214d0a9652a8979133109ae2cf85a5061a18b41588fb303be18b42d585a50b3e161c30d85450fb239c437d82a51fee3bdc0558acd13a608ec14c826a854b3a6c529420f84a2078419583290cca186c22585b9068618a47fa85450fb21f5c3a6878f0f061c343bd82a5041e11a417487b105ce42ca174c61b05ea04743dd8dc905a50b9e32690bb1d6a14d43dd84a713e9083e2a287d90f061bec3a687d70c7e112c15882dd1d963a640ef81191452116c22f849d041e0b9c2168d6d09250b9e55789cf149a268482f823b053202ac135420f92862454498890f0b66417c1079066854b15143eb877b0ebe1f643c782a5054e392417387b1085a42ca173c2a50be618fc30d844b05ba3b2c74c81d1023228a405f845d0696144429a865905ce0ba46888cff1a2630d422cc2630342243a1a1c5b9068611642abd0a704a20784186811d05ea0ca430d85450fae1c3416982d103be0c7c71a90a488b30d0c2dc825103c20ca4332867f0c5a0ac47fa85451d961f643eb81190f1e1d7c7678459085a2b5482e89d30a3e2b2a22ccaaf20ba2aaa1a1c5b903c20ca4153834313ea27c48009069049a32ca1a1c2a50be616e412881e10652199433f863f0c36112c3168ff50a8a3b2c16e87d7023228a40e8875f0ef611647678343085a2b542a486a10caa0b9c1748d16885b13e42f64343854a17cc5578aab1e0e1d82186c61b1286428c49f9001054a0a9c2c4853d215624820f0c2510b723ba40f0830d0cbe18fc30d844b06860cbc2a287d50e42425c39b84131ce618b433e84d5085a155c4c489a502ea1ada2abc1f90a9a0fbc13a442d8a8a0aac31f861b085a41745968560885b39ec56043438cfe0cdc46a8b6d068641f41dd90010faa1c842098415934a139c4ac43bb9582139c4bf4343855618fc7d384e702e22b042b0900083c30aac32f863f0c36161c2d685a50b5642948518319082608f439287291ce21d3437d87dd2002236446e8a55159a42fc6ea826d09e630f429f8357201a07842fa83db07b210b407683b507761a443a98414861b3ba415585b904a2199431f844b06860c3419785450aae1f643eb85bf04823cfc3a6878f0ebe1dec211816f1bbe11a418a8199032a429c3d88ecf09ee18a44f5864d083a41046b48cd088d3186c4a18921214624c43dd8629041d0c36155867f0c360cdc18687d90fae1f543c1877b0e4215943148ff51e9e1bac2d984690f76129e4f1858d207a1742234c2ab089614d429d851120761e3423485c9040a129a3c6c97d0fd627ca2e4c5c91f811bae4bf87eb13e9159633f8fa721461fac81143439dd216e412886650c5a3fd42b2832f0a8a0d0c3eb45458c7e3c621a1c2ab104a1dec3c6875f0c7e186c22587d50e42104c468863d0cae12744148941068626840fc854d17ce0d444ff8bbf0dd50d0e6f6882b03f21e442a68be7177e15141a1482b90562624809851f0c9a26a24a0cded11be26ac55790130c9a2f9a414c7d50e42104c15590a5105241744e98aab0a3e2502468c7d50e42104c155863f089614d453a87910a2614444d5898903a240ec29d8f3f0d6e23447bf4a758faa1c8420982ab0c7e42947f890311e7e1adc0cc8ecf105241745558941a07e2b2a414c67f15aa40fc55748258ef61e3431f861b1286245485189310b6640042c6851f0fb225043a68783041e18f432b85d112761274206864d1ffd15962dc830d0aca1f5a186c63f061915963bd82510b723ba4155862d1fea19fc19b8f4f050218fc30d87d90faa1d343c18721082629d432c865705f20bdc250856520fa26ac41488251332417c2d985d10ba6104475145658ef6186c32b87330cbe42947d3824902e2378c13b830b014e077c2ad85630aca14143d6900314a529d677482510b720aac3168ff50cfe0cdc7a787d50e42104c3ec874d0e66112c29a8a750f2226ac4ac853b09da26a44d08f638c9a3ad253acff50c3642947d39045049205c46f182770616029c0ef855b0aca0f5c77b8acd081a29d27a7c9432146)) (q (ReplayFast.packedGroup 6 0x73c26e42d18b4a18fc15582f50c3a0c547e1870d0ef60b3c76a87ba857f04ac04342af869611e2156ca6b09de25c2152c23d20a6148a14ec64d0a4d0a3624984950bee1934145c52708ed0a2631f8617040d09fe2f784bc841f343c25e4207855612ac3388207041d09b60e1832f01dd009600e80251d663d4a02ec5bf00b9073e0d2892b04fe06943448a250d1a287c1368a1b0b4a073c50c84e70ca2258c1958a08839f09fc0d281cf1b9d09b613f81a5057e40020e7c27f034a21cc43b868d143e16cc80087d90fae1f5415f86fb0ebe1dec3908a1b0c5216947fa892b141616341448a1504da28240e78993076e277418a87eb0f3a258c19789ba8513186c654426d834a0ca44dd827f0d1a287c80082bf143618a47fa8a0b125616943eb87d90df61d3431c828913ba047422f826d132609346f180a7051a1134145428d943e282c2c683d914160ed4506428b8b1a40043eb875f0fb21e0c2d981a50c3611741a582af0a2109b618f823b053209b2144c1a5065226ec13f868d143e400415f8a1b0c523fd4505858d09ee1f643c186fb0b66199415883b705ba17b44c981df143a08ec1e684f484ff0694511861b04fe0cc419683330d1626ec5048963143e162c757892a84ff069451290af034a289431c868f144609fc19489bb0b7e38ac3ea869d12563c4c7718ec3132627747a08a1a84ff069451286390d1e288c30d844b141209fc2588a150852127c1448a0b0b2e38946e6855d0cde1f242ce82a9143a1d7c4ee854308ae18c43da4289942a10a45048669144624ac721831d209e13e42e18d570f921f0c700875f1bca08e431d830684ff069450481a51446186c2aa8e4284d70bd478442518b3a18c41b4420f89562492103c7c30abe37943e841e18a76081c14441a5841e0cb40f081a5158e0cac7de8984841f06940f0863f0c36083c344861b0c7e06940f0820f06660944198868b096a10ac1358f0d02ea424c4c1426b8c3618fc0f081a51f26083a128c92d127a241c2158f0c841f29144a48ac70cc60aac21581751a1e3bd483d41a583c218fc225820f04a218a40d2832d065625244c28ff504d612c4559849f026e09fc4fd82f5054e04745ef8bdb1cb109fe52d89490562392474c814d017e26c40558c3884d707840d2832d04a2083c3148ff514b61a34835832913b625242d284f70cd2186c225826b13f60bd408e874715b619346b48a7f083a1034674426b8cd20ac4216828a834b0944344820f04a2169431481e10c7e112c52289490cc60aac1358ff509622acc52d8429093e06943ae832f17d62e2c4ed819f032a116c75c426b83c229141358ae10556252410782510b4a18a430d844b1fea296c2c681a5065e276c13f89fb05ea047418a82d1179e420c385427f888223ac6f68669051610b4326827f098a3ad40df852109350a2e5708adb17ce14ec1038289136109fe334837d0859069652282ab0c36261419b827f02e241f44d88319047a02ac3e887250e4e1bec36d8dd5034a077c08c82da84d71a34128c1e104a20cb44a48ae70652276c10786690c7e1a3c85b859d0c620ac476582dd1d3204640e889b11e260c943e587c90f1e116c22f8ab3085a2b6c10385bb0caa361a128c28b04a20ccc198820f0c7e186c22586850d060a341568663054a12c413582e713060a7455842e7863a424c323908c854b0aac30d844b211e05bc84989d915be1adc39287230f1e1c3428f8ad9054a42c44fc42ad8c7e186c2258a4312ca270c51f90510f961f243c7870d0ec61dec28f8a3d055a277c1528a370852127c09b863d1f3e121a152c2a5211d0ab630d8f16854b18c47dc8f390b4e136a146c4f70cd2251c49687f30fde24544a182ab0b163c4448e890f124207e47d88f6b049e092c3188fc9030a1eba145c68b04a109ae13589d884a3078430d844b148a2524573831d0c8e2acc8488ed90e521f3c827420f8cd20784128820f0b3e16b42d5828b065a0ca45698ae114b6405c4ed877d0c5a0ac4146428b84a2083c2d585ad0b3e1a24145429d82e210a424f8137053a42a2145c1e1148a2b4c57089b105561f02107c25103c2112c107832d0652276c56982a50b46168480b82b11c920a2a152cae70c362b8476185b70a7a1e7c3e582991ce226c479485af14b50a2e57389490b4616844d880bf09b6393c52d425183c218fc30d825105160cb456982a513f60bd43468ae1065a388c0ef81e51c6a26c2152c1e106520cb44ed86690c5a0ac47fa868d14b62b843be828d8f0e10b456d428b84a20784145828d06660cbc52289db15a6198c27990a9156641cc52d859321061dfc794868d15c10a36128828d0d120cda14ec6f916dd0a36145825103c2186c1988a4515a62614155828d04ff27ec17a811d04fd0a36198862d1fea1a3452d8ae11dfe29fa145c25103c21a244a4425183c2186c128820f065a3aaa107c61b03c20a94145820f05ce0bd4153811d051a260c521827f862a09fc3f5428d823a0a9c17a861b06460b4438687c920a10a2e30d81e1054a0a2a135c9c31dda273a128c61b03c20a9415e828d041e0cb419489db15a62b9c570853d0b6e3b0c3cf87cb053239c44d88611049a3e6a107c61b03c20a94107833105ce18fc30d826b0f72094456889831486276456f84f302e2198c15586b70e4a1c8c73886d30f59) (ReplayFast.packedGroup 6 0x13cc31985c90d3e16d42c987cb0f0617444e5824107fd164e2c9862c8d3f18cc53345c98d321722316c62d0c662a5a2b0c5611c6d1a6619682ac8b7316d42dc46918b863fb2340c3a3070119462d18efa8c7b198c840463b83a6096225ac591096a140a2aeca8309ca261a156c2ad0c66157454c463192ce18962728a488c4333b463443ff87fe1e5a2f6cdc51c8d0ab6156855d839e0d42156c2ad0bda0d4431986250aba0d4431c86210aa9189615685ed0aaa18cc312896112b60d061a08e468c4b0d4415685ed0c72155431984ef138e18861a08fe2855b0d4431686331426005451a832b055917d65188015141d17b61a883290b9200543198a0e8b9318cc51845b98a7a3c0a2cfc26f01ca09a22b2c757082d157619589c1002a26e2234c5bd0b7e26fa1a8c56515ca172430a8351135a2884321846906522904103c31b040d11a62cf85ec88bf0c744a243518aba0d442cf85fb14f6138c5618fcf0bd9102e4a284a713ad0d462aa85c90b2215743198615152a295c1ab85b90bea117c33885350f9639c43a6846903be1e641a880a708160d7a2fac59f0b92251418e8a41065217b64eb8e47144116e64d68633152a155452b83570b921644318862d0c2a17f44a284db064a3c4c0558c6f1b52389c68c8e112009167e3ea869d0b2617221dec24107791596345855d8aca19fc2ae456594f615944c0859f14820cb4572459f89ca16e42f685c90b3e2b944eb8a2105562b0c2fd8f991e2226b22f6c5c90aaa164430a8eaf1289167e2cf85c98c5a2b8a2cfc59f0b7318cc54a459f8aaa185456e859114ae29ec1ab8e251c623cea2c9cec30aa9117e22f8e6d0ce11596199855c8aab15543188ace8ac7190c1034555839e18cc3188a110aaa2a8400a8a330ac60cac4b745638c66073c3188555154213bc5344555865a18cc0e786310ac62734519824114221a2c54d85550b1618545ad831d1271158e3198631039e28441988aa1002a0ca4519452d8782132a0fac1d103ea14b22b0c30f0ece09dc0f78e3a894f16fc120831d0d02129a2aec62d0d1d155e2e285e08aab18c43168ae90c66073c54f454b813639da2a2c3a10705148604d81848a2718bc2894511805200b40c6421d843a2ae2283c6d10de23de2045c08b018d12fe3098115097e063227ac3c11e45137605f8d1904ae0c42262c02700f604b222ec31f08b910c61c684308977184425ace6d1d8512ae1dc8796894f188482744a3833a394a24fc6691c01121e036873c854b1674152442d8cd210b2234c6251ded117e3128c3c88bb165478081e50e1d116e2d68dc288af150c70642ed85560bb4178444d8aee130a21bc3ab083d10ae3248f8688531dcc3bc87ad0e52158c18444238b323efa20ac1d70431104e2e185e087b316946f643cd8a8614521e5c6a31ba90eee03f8ec68767346405f83c71b950d9672a82f086770aac76641698cce192c309849b1ace05a47ca814686070d2c29a8e8685e30aac3c242e98ade370a168c33f06d50afe3178ffa854b170c7c842898f721edc34e8dc51e6d0056168867f002a091e2e6868e848b05644a742058096012417841038c6611c423a8365057d005600a810305120c74777410386060054144831d0c2e18fc49e8103122a0cbc773890682073f8c02e87d502de1a746e08e251261005618182d115be005416884bb1d05005631f82d1054a26bc2d183b30fae1c343ec878f0556251c00a8ad102062764124907d04ee27e40ef82f50c3a0c54167410385563cfc18a89f90f2214d42a185bb15b1005631f82d1054a2b144d7843b0896186400a83c1099a130a00ac6630556168c1d987d709e61eb44a387d50e421c4c3ec8e7111ce238c52c859305d227642e2824904f609dc1978f8503be260c14b850702e2081419d830b05e239441238245020610dc00a42e985d20ed453e43b3a0a638aa152c2d1128e0c641524303839e0b4454b8937063a0a2217bcf6315210ba633185bf04821e5a173c61905560bd40f287e70626431439142d186060b441d990010fae1dec1738531089618fc3f887ed12620eec49f861915762c9c37e82e905f20bdc076840f09be11ea1ddc2e70a620c0c49883b30b1a40043ec87830e9a16cc31585a51df90c3630e87ba86070b441d990010faa1c843eb877b0fb239c42d982e7089618fc155866302ea104c02e8423060a156c2b1831506061864593853d0dfa0ba43d582f905ee14141cb842f0f0212943b686ec860705d418283150606139c271899d077626dc197895e8607274c19784e712f50b46186893d076640043ea872108261f6473885b305ce14c41868663134a293c2d6858d05a22afc27986fd06061b8a168c30d05a227bc1ddc10b076f07e47d2854c87670ecc346869887670c341bec68d15810b9e0e782e706fa24dc80087d50e420aac0ba841300ba0c1418589cb133e0c5411c85ad13d232cc83e8a8e86fb073c546830d861a0da626783439b8615bc2a5430d839e0b9c80087d70faa1dec390830d1fea377c316862902de27a476c8aa3062a24e2186c2e7039e0c3480087d50e421f643c185b3126e292c24c841305a2267c4f487910a6a17442068a66861b0b9c80087d50e42073c3318937082640043ec8e710b662a3c5258499133e13cc37e86e30b5a0c0e1e58ec919650ba630c8fd485cf))))) (q (q (q (ReplayFast.packedGroup 6 0x135207fcb8500222cdc07f815502c62d443828bf881ff2fdc07f8b6b035a03ac0088b3703921b7437086cd0ed2047c5fc8a6300222cdc07b810516a21514814411f97ee0e5c08f8167894a073c254411f89f213ec23e847f070a2fd207fc0eb00222cdc0838f6717f2058c1cb811f03921b8438c876902ce0af407f8bd482cf004459b8ff902622d4422585450949047e0088b37007e06c40d98b51162e014436940ff82c613e427e80ff0436088410a8baa81ff004459b810705fa0bfc32a8bfd0e9e2eac1758b5102ce06fc0a3401180222e140cf8be481fb13f427d803d0b2503e629e8a0280232e1400880e9178100465ea815d03962f5457684f10dc200445cd80fd057a03e207ecbd5178208ac0ae803709ee13e427e84fb204207fc5fe80851eb21d8a07ccbd509e22bb45e0822b0dc21c6436f86c302ba00dc08f812505fe0bf400280f901fe03f431f861b0d522d443d584a1071e1ee432b40118dc21c6436f86e70d86057401b8227059205e408f82ff05fa001400880ff01fa18fc30d86a903ce07a435785950efe0ffa3bbc22d1eb11dce0e08e9e8ec70e045fa4761870e1804307860709f217ec5fc838d12a21d822a2c47d09f213ec240848517f215145fa47278096088c352438f870e1c9c1c7838317e91d861a38bf48ebf03740748b128ebb14e41ab475789f213dc2a44753807e13f427d809b020e00ca3a7c4f909fa08cc10a474797a22dfc0cf8b2f12a62cc2397c72f170d1cf639e839b0732301a39ecf2f181d1cde1c7838d181d1cd627b84fb20151cbe5bd851d172502962c8861f014a3b0a393c39507362fe2391c4f909f60e02378c6f117251c865be825f17011c7e7ee836a87a32bec5f283d117d11c465798b7d04c22de2387cb6116c60984578470b875e129a37fc07f00fa129a37ecbcb17420984582448d869611da1f4c3e906d50e0e27c84fb091a0e0a37cc46b0dd51bc68158b788ddb0aa418b82ce8d0313e427d86808dd70e9c04846e3974214045fd46db80161cd2369c10d0e5d1b1616382c91af91aae1d584248d431a841ab46a3899a37041e085a107e60fec20d80648d43073c54c469f875612e20c5c3ab03151a660e788b68d2b1fec18f88688ceb0c8419287e48c93165c30b853b1fb63892322c64b08821902319c07100da12da299c5c70c9214ca224cb971bd2112230ac3231dc61c4416a4061874201847aa41f18b5207c44ff45ed8bda1854319464180a2015424d463392fe2b842778a788c2b0cac51f45ed865a28fa223ce330cd20ab430984471fae00ca2f4c1cf06ad172653c897f09d62aba2a6c0bb0182168c04b41c580aa0712272c5ad0cf9114e6d48cf308a636c222fc31b047a115e2df85e287ab1664192867086af0f54561830715c60d5c7fa83d515860d5c1e0830715c61344856435786ae2b74183854c86af295c2c684e515ca16cc1838ae3128a0f5456186150e9e172452085e9135a16b47e88a9506ae115c18a89f708be3cec53d435787aa2b0c1838ae30b5a3f4454a823904f629ec206835688af139457285c908ae29022f4c4e515ca16cc4a285c9148208f418c845689cb0c1c272440b873e0e0a183c40b060e0cc44eb430788160c1c1998980860f17b44a285c914820c740b885e9060d17b6205858b0d162b722b0c2ad0cd215ec1e38f5a8ab319a47ae84ca8aab0ab433484410c963d7a176c64505d915363468ae287ab0f542aa453f89e6360a272c68915c50f6e27985910eee39e21eac33309ca2602183c241060d0d5e30a874f014e0f241ea834b06ae2b3c1ed86150e9e029c1ea8357159e042c571859707ae0ed453d43db8896136c31485a51d0e14642a6853f03f20f6a2a6c0f31bf50f6e4a289f7023a17245208315089614fc2a680bb00f604cc67743d587b615641ea454d889625142e48a410056009c754813113ee0c5408e8cee8a7f25142e48a41135a030423080bf1a320c6403d8d55004e34bc097819119dd129e27c84f70a9d117e1a583570a9a2b3a22bc5231441102e4a28ae508be165c52b8591159e16644d6840b13ee13dc34a8add08ae275c7e7856088af172452083170552117c2c88acf0b2e295c34a8add15ca3cfc2538641152a115c56b440b8b9229046ee907d08162a5222fc5c91482117c29f455f8bda1f0a29fc5c9148214fc2af8a210fa217a639487cf0ce914fe57286330f86371429f8e2a8bc71c7c2f185e91bad178e71585e30e3d1a565728a210b66162c3218e2b0faa1a74319c9450b923e8452046158b9229043198ae308be185456e863315c6162c3e646338d122b9430a8add0fb614fc716462d8c863f1a30ac68d15c61a2c57287db0e4e17245208a210556190c22f8fc68c2308d40fe45cb878a0d2215cc131129a0ae2272c4e514f517261968ae5065626042778a7a8b730ac474c4593812a00ca2aac55515c91586561855589c629ea29fc6431441108e3348f3286a30d4433842e3855a0ac4171856086a33954184405b8d8a1a5402d811e855b0d440e782ac87ff0d5429f8502855b0ab431983ff0d162a4a1ffc62d0d3218cc30a8a3107fe267c2118a0e87ff15541a8853d0c5a3b0c3e58e710c22077c2c982ad07fe172c2fd85f91ed63be22c9c633149618b41a885550b223b0c3e587830b72299a1ffc62d06a2155429e85910cba) (q (ReplayFast.packedGroup 6 0x22c0668091008e1b4c58186cd163d019e045812300221a9403386c30eda02c459e8b031c0a134c5b841058022022c066809109ee13ec1b783ef16061b4c57c40cd819a040e116822f176d033610d84f909fa2f8c11082151769024609180e30d0e004404587350e7a02440668103089611b43cd8b408207048c0718035002213dc349820d180903360918011033a064c5a080cd16ed0246045812300220244545819d03262cc45b280cd88da041c1c740918246038c01a86870022022c27b84fb019a1b4c59e846d01220dbc3498083079230047a88f5916e21ad40c98404819b048c0ce8a8a8117022c091844f038e2c12054c8f90eba23c2045c3870116023627b84f90151022e091808b02c613dc27d8011070e0e941b583c90c1a17ec0488475038e13e427e86e7011a085410d8b05179603344a887d30d92409435d81670949033609181c7070e13dc27d8011074a0dac04585fb011a2c1427c8df3094213f410a821b0102086437381630792183404884750086041408f81470112033405786b1020502360e38b05157a048c0e386e70116058c27b84fb00220e1c1d2836b079218342fd809108ea010c27c84fd006a1b744a887d30d921abc35287bd0d66096c0578109011202343728e330252041c100870e8dcb013c59046dd8246038c01a81630022010c08f8089015e1acc6088bb307361c9a081c1031cd11aee01a84f70f7a1aa412d82610d6a149481c8b608d6313e402680470a4e2c62252c03509ee1aa43de86b504b609840848525161d102e116822b17c5040e00884f90a4e1b22045c4f709f600441c383a506d60f2430685fb012211d40e381231606038c20286b10d76040c5e484a5163e038c3a78bb1050e022c0d381af081512961c38011074a18342fd809108ea13dc27d836b0792071c581812301c6101435986df02ce2dc425286871c26048a252c1a70352102e39c8b56820718342fd8011070e0e94048847509ee13ec1b583c9038e2c0c09180e3080a1acc1c68035181e040c3648bb10d0e1c9a202c0af0212023458f816716e1040e1c381c716060e343648c0f1802013409180e3006a13dc27d8011074a0dac1e4860d0bf6024423a804300a6102c58f80f102ce2dc45e4808d045a02bc36e86b51ff21014081440b81c600d427c84fd02121ad410a840584361a1c7ac438d881600421c3cc0d0246302400884f709f615ac0e3857b07f20dac1c3836f0896058c1c684a50ed21b842028b05089f06845f7440581d6072a1c6c01109ee13ec2b581c70af60fe41b5839d08fe300a0e3c12300220fa40e380eb1811047e028811e838f071c1c18c10838f004427c85271806303427b84fb00220ea4826844b080a048c0e384a7071a01340b1806f043608d44a98b6316c200e4513847b034e11f424181491685071e6068123002210140e3819517dd071e1c6804d0246058c00883a907d2071c253821b046a1c445cf41c7871a0134091816309ee13ec00883a906d60f24826844b09f21d5c2e684170eaa1d643b486e50a9e113c25281c7043611f424181a70d52052401c8b488e2300e473346e781d2038c57b46dd8d8e1a9435980af16091b2639b8c0107363012363c16302aa2d5a357c04d00962eb22a2c54518051a1e0b1859382c22f72250c039006a2bd21ffca910a722a3a1eacc0f0f1630121c1d03506ad09165b88b770caa2d9207cc4f90d0e03e42c9421d82020912091c011094200441ff8b0d07aa1b741d484a716fe2df41158b8901da2ca40ae803709f613dc826844b07520dac02780430af615ac27e8233046a2dec5bc900f009608745c6860507f2024c01980f702461b1c3648e4b0eca357c1758383168d08760258b7d01da2ca401b849d072e1014357821c87ab13ec27b86dd07aa413236ecb8f17262dfc3028b8d0da719541ab46cd87de3e12357c4f709fa096c30887108b2713e45028686839307241ab43ff8022164c1ff461b8b2a0c6c73e459389f2149c2038b8687ff0ffc49a4545981a120c5ac450d8c1a13dc27d85fb06de0dac1d3847487ff00441ff8b5d0a062e3c27b84fb13ce2ca40cc8b808a072d74579819b17010fa627b84fb074a0fa225ac61f09691206281847f09022d4a281cc01090a2d5a1ffc3ff00222ca45c784d315e6068c5c044d389ee13ec04a83ef1da61432254c051021a03f2250c735171d102e1ce8722880b183427b84fb0bf60ea438f904c87ff0044083838f07ab11b45c7438f8122020c09742fd880a101c5ff427d87420e0a105c6010c1a014402a849683d3013c77541e382d63dea0e4c4f709f240ca08fc1051c6503fe23384d68153177c2a440a587d61182008cbfb01fe07245fc811f00222cdc300860d0c1e17ec052855902ce02a458b4167809e1d4a08fc47d08fe059c5fa40a989f213ec1058a6d070a101c5fa40a5839203fc054820b17f213dc0b38bf508fe24ec555811f156213641f581e31342079c0ef80a483cf15f42b5827c83c713dc55585910c3e13e455683d50f9639c43ae8502823f24ec05984d308c2047c57f416789f213ec205411f934202ac52640a983922fe407f8011166e180430684f709fa28a426b811f16a21d8424a80b315fe01242a2815902ce231449d8aab13421dac0548e4b0436078c0fe8b9a839303fc0088b3702f30eac6f5411f87d6) (ReplayFast.packedGroup 6 0x81e10382ad06ea00fc0208de1106e20e400a884c840f0dd400c884f040e1a34425420786ea20d400c884f0012211c32f807500e601dc03c85b30b12081c41f825103ca20642d687e305820dd4039807900ee01d43f185ad05a22104004884709e614c4585883b047209342b3883885830dd418a8b0b049a20e2128c3750032213c1288ec5103109461ba803d008214c441d89750fc1081e1ba883506ea00f4020820704ea2062103c3750032213c004884703ca0dd400c884f0012211c2c485cd0c4e13cc32f803f0082010c03b8079109a154c31c853d1c46141466f8d7f0efe114416040698082010c79e401d807a01041268fe8803300642e6866d0965006646d838f0b2e17a41ba845500320f3400e84ff071a14b4460883f10460c8431c8ffc803b00741ba8842803b115400c801d105a206c2278e790f863714723881c803b00642f4801d0a5a37643e18dc51c8e21ea00ec07500e601dc03c8675047616fc1c7865f00ea01cc03b80791cf20f6c3e58e71003a02ac1e78dd10fc9007673c87c31b8a391c3e586fb071e08ec2cb826f03ca215200cc455071e0f241ba80190a1a00741038818803b11541c783c9003214342cb85bf003a20b4449823b0ba5007628684a10c3e387400e83250fd1007630f8e1d1cf21f0c6e28e4710d900660348019002e00741c6825088ab00f40208798879b187c311852c874f10ec265438f8bd20e3c22a85a7074e215c410889d071a22842c88375107600f4020891d0f12220a1d3c4d306ea010402183a70b2213d441f88bb0a2a0f3429a88bd1c821f643c785bb10e113d603a807300ee01e41c68e56874f0e9c42d885909c6217426684f4874f188c1d38ebb0a310e9e31c83a68b4f11541c785e9008222fc4518865105e04842d788ef0b220dd4425891d112a12d61268b0a88ab0e3c250845488af090422b44a1807a01043cc84b5103911561c784b510f90e3e2f4837500820e3c22a88bf1096228c09088ef0c3e3874286889488ab11541c683750a1a1284103c847107220dc30f820689430e342cc825b0b7e08ec25085a70b7a174e18d85e28b7b221427188888b4f010c35144a19142186c4414455855a0dd441f889d094222ec30f850d1c3a221a1c7c5e9071e0dd402080430b4e0e9c42f8dd9054e0bd419087c90f861c343bd8dc5059e0c3472381e50a6a20fc22a8846874f23041d388a4871f17a4438889f10de13a44638fa9071e41222d3c6170c46219a296c85b071a218a28cc3751fc638ac2de883c8a1b00fc02082ad1bc10f3602080430799134e2d085a3104112d6156803f007a01041ab80151bc2207c3cc8894894b20c4004882c840f190c10344a18082010c2d3851888eb16cc2e9444f86461f7a0d2c1a51185101601e8041008635d463282611b250fa644b801510fd0f6623b843b09b10dd61ab837510ea0054194888c87ab18ac74243a98a7623b21d3c073007a010c03c88af09c6233c26683c1140e0fd21c7c4cd09c623321c6c041008618bc1c3c59d0a310b4621d803f008618ac1684375866223a21b7c1e512e90b462678478842b06dc63f420d9a760b2c6a6420999aa3d1c69341e99852333c0c98cc2839b058467541cb8d3223820d2c1a510fd071e132881a80b7224c004889680b321ec004887e80af21fc43482f511fd002631483d8800f0e74168400580ae002400380050006016416581a300b63f2a09fc5cf07323a72065c081010a04cc09782ad019504e626d852d09ad04961f583530c1e17ec300860d0ab21362082c0b100ce04940828b0d01be2df2092c12300ce02c401381cd171d048e0338b8901da2df2082c03d09fa13ec0f440cd8c0218340668496816302c4072806716f903361cf89508163019c57940af89f213ec09f40a986720dd2045c2090271019e07480eb0ebe1b9c5e28093039a2f2a008c1230116056c01b801100ce181437c850d07921bac22580a907d21b9c46b80b1071a033436f86e1015e2bdc3bb8b00819b048c00880670df2181405483e911ae1b9c045815b039502c6091801100ce1be430280a907d2235c373808b02b602c480881230022019c37c860511ae1b9c045815b0a1a0f24375844b0d8602bc0928af9057a0b248108af4815f1acc36186db015d02a62b9856b015217840e480b18022019c3028c10815313dc27c85490162048c045815b006e00440338605074e13dc27c85cd0a9e086c11985270d5e02a435480cd07163022066c01100ce181460140a98162004403386050df214341e487550152105c1c58c028163048c07580e9178902a600880670c0a3022045c01100ce1be43028b3e80cf004404580670752048c27b84fb06d60fbc826846d154a019c29a84f7015212d449f40a989f613dc008808b00ce0ea459c89468123064408440678022022c39a873d024613dc27d8687019a02440338c0f18162c1c07589e707de2d041b7836b006e112c1ce8c05009a11ec35283d50d8612a47028b7680cf004404580cd0122048c34387350e7a13dc27d8105089611b40338bdd17b22be459880eb07de00dc1b5839d17ae013423d86a509061b0c5a58e0509522d92033c01101161cd4082846d0152033404881230d0e1cf4058808b002211b4225873502461b4c60380eb00cd042607d829e815313dc27c8037167a195405440b18022))) (q (q (ReplayFast.packedGroup 6 0x29e3448357144a1a24108832b014e18c452840a785ea1874153868904220364314868d06520cac28385a5158e2b844ed89850772163415b8949027e05cc13f89b1049a38d46f181df014e3e141eb80190e961c34167819f05a5141e283855f86ea296a283c55d15910dd62068a7e853309346f1428385ea18fc32d42718346311206cc68915a60d5c6e780d904e2077c71a42718c7e0bd4141906a81b3416c6e780d90d121a341ab82a705ea2b84138894884ff163c330823b0b6e0a642ea87a10ee209fc3ca42718a7a0dd2108c369018d04fe71f821081b31a244d840c78d121a8204bcad313b60d5c4d88ae1144a0a6414180ab18ae0bac61b408b81e609c404b80d8801b08b409f400b843e141c35e80c70016003404543058be60c122adc175040d155631584768a5b0a646ff44ab8cc212aa28cc035007200ec01b8cdd18460fbc66c45158c461852286c1f31f75085e04a8184823f085c10c808500620e02004c009023d062e004818a8a1300242aa44478012111a27fc0090ac1071600481c48893002422444f580123e22269c0091c5d12d60048de8896700245d244a580123cd2250c0091b310d8e004836288bb00245de42f380120bca133c00904cd1156004901488a300247d1444f80121f12221c0091e5910f60048442885700243b34421801236fa204c0091c750efe00483be880b002421e43e980121eba1edc0091bf100ce0048032810f002404343cf8cd619a40c443cb8012168c7d143bd84c6374a1dac26304be30621d4c27b049e09340c242af8c1a0abc008436d8b22186433741f78c1a180c30485fd2129032e0658081010a04bc099802f03ee0db202bc23d00ad0e3e0e785f4871b19841de43758c4e1172054c38901510dc6158801a800b09940024309855a3b2a12ec2ad04b90b7e15682de860f0ab431a42e1855a1c7216ec55b1e890b561568c1e859b1874493414d855a0532142c6230a110a0e30c8e2284df19a45b3426980761d22109c58d1e75081e18e875a8397157c71241c7863a0cea0d5c1ab1919065e036805500a201c42fb85fd0c5642d203cc07911d5048644c8881002a2402084c0151005031600a880480f3202403bc4ef115101d60868fd91d4d01ce15682e080d317a44b6405b835204ea021c66b05623f7a020c391073236ca01fc43f1bed00f6189823d0552079431385950f961f243e18e710df61c346f28dd104d2167c13786ed05aa0c241ca822b032e0574084401d805600bc0c6401b855a0b7200ccc9d1a820a1c6a34009871a002200bc2f11caa371a004c20711b6002400b830711fd005e00b889f003200f400e8535040e0dd400d807700d2071c02d403d8012162c472401d802e227c42f861d007e01cc03c8207084a002401e804307ea23942da837500ea01cc020807700f2197470f879f0f96210c0e58299024213344138e57119a007427983bd111900fe103801710be002445888ad113622bc311858b1c3e1f243bd803f061a21ba01fc5350a7a01a44554017914e006401f8375040e005c425840d0b6a0024427859710be006c03b8ef10f961e0c2e88535038d00fe1ba8207002e212c20685b5109200241ba884f0c92213200bc213040e005c20688da802f01cc10380790792108442f803f0532005c13080c4807f166c11d8073040e17041da80790792108442f8009007e01045e38ce51ade2f0c16682cb0f2a341c3d087cb0baa19c447d42139d8a081c004882f042620c2062c03f007a01046168c550592319a00bc207001223ec2cb885f0c4601cc03c83c90842006400b837501a601045ce8cad018a203471287c30c7a0cd444a42138b1a217c32e86231c3e10342c685c1076a01cc03c82070792108400c801706ea034c00d80770f961f0c3a887830baa174429a828508122c6c1b886f308560a0c1098cb0850b10342c68375003601dc14282870de608445d742d18b060fda160c58b1239081e3458019803223a20e3c2111dbd016e02d83a880131a24004801911ea240c34688fd0a7a0dd4429807700f2154c1c6886b038e3b1441941c780820a640f28d7080b714f429c88f680b319842b34057863207941e587e680330d5c1c682c10012015c103803d00820064762805911de20b4431829905ea36446b5826518b5016602b82070c32016402d829912d6206a02dc03d0082219441781e505ea35cc1318c4e80b3015c1038e470fae1dec31c8abb10ca20bc17a82d080330b0402d80190b5a12d200cc2c10032081c2df838d0c7201dc02b80790012154c1c783cf00b200f402086190b1214f46b88a2b18c2368416281c6879f015c43e438f80ae21f476282070532207202dc07700ae01e416080090aa618e41c68207003200fc020838f00b60a6476284a5103e206c30c853d079a2bbc16282c719bd0e3e31c8057040e225443283cd062a1fe202dc2c1001218e41c6820700322aec02d8863079a0c543fa438d807e010416d42c1803223920d2c2cb0592318a02bc68d00320f3c1c78869058223fc02b81e511e60e340d2405780321a341e7838f0082015c6b943cf80321a34160803f008223fc1e78869055a37841f443cf80320af434a43cd85523cfa1c7c207058208ec2df80190a1a21fc291889685a3186402084051ad6140432c42c1803200f4020868d0f3220c2128c4c10319) (ReplayFast.packedGroup 6 0x16fc2078c250342338a2dfcd491886068c66545ad836606c46474157972e376a005c1570015103e0ce819f18b90b462b882d08337066c2078c6f032634ca207c1950b5908762de821d081d14f62df853c8bdb24a448b831b1211179e2b5857b07e50fee2b5857b07f5178e16f80d981b20b6a2eacd651b5e068463945d38332349a2e8c2f305bd002e175800a890b13e45bf8b87168e2dec397848505d6285a2e5c213009a1aa2268c13519f90ed61da84d11ad608a46ca45c19d02331c0c98c2e8b3f334410ec1a3189107a610e81e90b3e30ec66045bf986231c40ce8cf48b7b067c0d08c2c8b7702147be429f9aba2dfc14f8b288b5b0684620419b9ab2312c0cd8d268b5324844a383171259169e624819b1a49004e00980ba8b4b33bc0c88d2e8acf15bc76d45518ad24162251c551094633522a8cd0b0342067c61744a38946312a29ecd5b19ae068c62643038a7a14ec52e40e78606039a202c0951ac50b2e0e9820084e728244c985671445030e13980c2858b00cc2028348841b08346648ccd058a333a164c551059633bc1648d7a853f057414f455185960b1c1628cda8123056c04842cb9aee33a41658da28a830ebc71c4435806e00ec01a8c2a81cb3dcc7b0843481bb0374072450787160e4469040e781ce32f40ab8ccc895714f44da43b589a212aa06ec0e901b9039606e80ed01ca31220c7c02b031d0996008827515ee2eec5e6826517290be61da82f889ab185c758404187160102157c5fb055d06ee0dd8ca287af01241eb4411836631f2075c03b01d61042026c04900990bfe07482fe881f103c66842d785ae0bfa181c15b06050ed60d983b485af03b416b44d1845a089411584331af112ae219822688eb1354100843589fa184a219c21b1fde084a113c227045e35c2208c3911ccd103e66585cf19ad00e601c8501072a406a026c04d009634521ebc04b008e32021bec04906f9083610682c7059234f21dac1b119050df60238c7e815b08bc05641cd89060732073c15d02b6054c68140e3844234fa06ec0dd01c603ac62f40dd9886039c6a540db81ba326c06d8c4286b307b403941bb83763422181c16102aa32fa17fc6d70daa32d217ccc9b0376340206ec0e301ba306a17bc8511102017448242ef82ae141a16ec5cd07ae271216bc0df19450b362a88533010d098613083b4856f037c0728c16853700ec17f87170e361cec1ac8e4a815b0e6c3fb40038d66000c05640e18ad615ec1fb40a98806038435f80a884870ab416b8612847f012c0238c988427084c11f822d043e362211fc2131b02088c6ca4213844208bc1158d84840b010c08582050426134419585e9151a139c4b642138d1a0c0419585ed040a18a42d2804304260d5c2f489e9141e0b3429a853b05ed08760f481a10f49084e7f08042840b0ca410e82050a62042c267804306ae27bc5278a1913a2391c16687d90a6a1d34743834b042629c210ec2050216133c1be4205840a1a3453c84e3008508160218531040a138c5234205808616cc1ab83b9040a0c0c3ec9000840b010c27182b70b52010c1ab84e30b1a0adc10e8435086617cc2f785e70b661d343c184ab0b4e1044207858d0c72391c3eb87130ef60814177823f0a820a6c23a423f847e090c16e803b0f8d0bbe17c82ef02b2196a15bd09900850876021821d21310a9e19582b6843b14c434685ad208216b402183570a62112c30e82a705ea139c26f84e3148e103c2d386391fc61f5c3ea87130ef61dc4177865b043a38622d6c0430a62138c52380430b66138c1dc83030b531f6472385a7865227222cfc199033630820f4cc4703d1002e143800a8b3706b410ac59b037208522cdcc91037633e2200c47f080229b20b6c14302d90efe1df83f687a706342e58032860716343c1874d07a60c0c2e845998492165627b85a90b0916266f28dc5055618b22b3cdd906260aa411e90748a4716cc291445f8b32117a291c23d0636148a2b0c1071e35062e027818a8a0b074c0fd448382be058c0b28ccc86b700dc54341af89060d6c7c08e0a835314142c24135826a06d40d481af192915766518d45050e352a283c15d02c232f227fc2a909fd0fb60bb89071c0625920bbc177125a05cc51c417782e205dc49e413d87da04f2282c1db04b2009c15d44ff854e282226ec0530466021a26ac1d50401103608a86131d7a06321f6c3ed154e25da1f6c4e71bdd0f5e4ea840d1391099613283b58a02269a1baca3f145e28b2169c3b51956098460e405986320162167c03b007200d462942119cc608420a8c151010d09fe7798f57031908ee0e1832f01a508467308ac680b308f42cd805883c30a3c7458584827f13040c340d9856607f2063c1db0b09029e1e284fe812f184c238834b0021010e6e7832b0d12031c02189670c4a09fa021c27f0d1a1a242ae86890422031c13f8097027e0ca402183570b1a0ac41948ad313b614f42db80d90f460dd42e840438b7213541ab89db130a26c40f08adb008613845594097814e1a244fd810b04fe1a34063868906520ac41f68f690b0e0c2400d873903be074411d8aeb09ba025c4ab423b86ae0ac419483b90cc208ea13fc2111e6108ee56989db136214f427985b704760364356413f8d12029c4fd40d98c321ccc28281df0035031e29880c6814f1a2405385310d41)) (q (ReplayFast.packedGroup 6 0x81c032803d09461ae42d481e307ea02ac1ab82032111081e30485a3007a05bc258811b06ae081c04a84051e9a0fcc201836f065e0b5c11e8ae7148a27ec4ed8ad30c2e0aa4120859106a10fce0f186b902d6037c1f9436f855a12c4319847906c2174211ec11b1e9a12c41ab8e750cb5081e2d184a30aa205ac2fa84b68407005419785e91326117c4dd403d8962119c23184650c12046c31985bb06ae127410380650cc216a40b784d90cd21154260803d15ce291452d89b10c2e165c11e8e6f06a100f62d48639007a17a430b8f150f921dec32b853520ae178a01ec5a90412080c01e8a2d132a277c1b78a3a8413167482b83870bae082201ec2030cea18e40e786171e2a1a443e484570ef6195c19789b71312211401e89d2840f1824258811b06ae1984103465b8e86137e00a84df1431081e0b78f4d0ca23a4411c85e90ce2185c1038a450cb6270a330c4cd0421196e0e58a088c13182410846478d0e2b1a304c4b106d21a3a26fc4df1429170655b8b80815702ac68c8c6e8aef1ca43e78fb48a47183430085228a8728943238a9880bb017457343a79cea3d3405d8099074d148e30784550ab1037e7f984008017037c00543d382fe0842174c17d02f6112423183d283f3133c174410183f204046bc82251b2913b6563817514891236334856f0aee0f0470b41b79a4606dc682447f993e06e469142e183a60b82229c5fb0c1a12340084101845a0402070c01106960382121c6d9048609d2210c037006a30a204bc5fb0c1e183404b41a598520694628418f8612063c2e843bd84560ef2200c56f0aee17821f1c5a10b810a164738861111e0a1442243438aa20d7a0eec5710af2178208ec1eb03b901a603485fb0c0e183c3068601012e047409e826f86560e3a08ec0690afa15ec2b5857304dd01a608e8211068601a4210838e823b084408e84210d310c86336869306410dfe1268e90823b04741088699102e0b6429b819b145209b216cc4ed1291047608e8210856702541f1411d8d320b6408e838f055a02f4224843b1cca39d475b84c913fa0acc32d8db10802148a159c2b3055a19a421d80971cea3adc05e8b9706fe07cc08885430c9d0dfe4fe89550c11047616c80bd02de0dfc4a6866108a627f46d88cf31b5a11fc49d811d13d513b649d84e91269100620085d486ff39d416c8b97017a13b470380830c6a0dfc30444ed8876132433742d98d32112416c81ef856607bc00d42d98d320b6427646099b6236bc200c4011b5913b616b832f0c110b6616c868e80d30d5c3508069039e13b454246999fc21e4a16cce651cea0b6234ac5e906ad1a4e3368323064a263a05ec0bd0b5316a4192831d132916a64d7831914850b5e2d482d70b520c7419189de8d2316447c64687802a286233ac9af13f229641b78ad08a47251c4a4890f125a250c291892a8ce328b452d8015141519be251861b8c360d5a05ec947017a243a190c9210642243a336c9af128e0c7c4fc46619462267c11e849914622a5c4f486610c460aa41a84661952e28c418b89e88cbf0564330446181e6197c230466182ca340a32fcebf07c10aee15d8b9085d30ba480e4313925e24a418989108cbb020c03d84248cb70f0420e439f81e63d32056c16501590d261d2839f06911966192898a8c930c6c19089168c870a5c19b454d8ae20a5a16cc5a30cd215dc1e28f6b0ace1534045807b06be1bbc75b84730bee0ab416c812c8c7b1cfc04a86d8884305fc210455f8abe2b8220cc41b0832021a31ac0831e9518261ab81cf0d4212645188609152d17a62f48a428c0b17643024631883603d21acc2b306b118b65698a3b002a286a176ca4513f6289456d82ed13b517a62f48ae68c53290c5228a3d06da28ea055ca5b015626c2313c64d0d210b9e5708a3f002a287a02bc2e7002a282c4c989dd00ae286a312c01512c5186e4a4861592560054496460b94460bd44fc43f987f217642c2460988ae272a302c5dd0b090a9600382a50a4d0a0e57389fb1362289430b8dd91d4a0a0a2fac3af07561782173ca4513f626c451282e715a517ce008839507123012176c2f505d917a600a8a228ba715ec22a8dca80bb290c4ec805d144517067ba85e0871b39e42c8838d0f9516fe014906287870f0c069457f8b7e34322b6c56d0afe0fda208c01513750ff61ab81cf14950de63a08378842b0ff410a81b10821166e84784d68453118c7d54101845208bc10982e51ad5016e080805a8353182c0d4430d8ef60c322c7c10d1e3514b62f489368a13393472d41cd82b607321fec16f0b3509460518250844f163c296405b82aa016a0a9c15307f907e6115822680eb06f403a41f58c8a1422076c1f903e90036076800c89eb193427a44a5855a12922dfc1b103663232219c1ad036632521c7c357071e1a821dac433076916b684b8948880718bc77243038606100a29bc5370b5a33540ca8cc68b5b14dc0cf85d28a6f33cc6ac81911a650aee5f8819516e9076e7a482bb03b609da282c5e3040513460788ea6880714dc53043e3820e063217fc4d9074e136a16bca43062a27e206dc5ad07c5036606c80da856f0adc7228e5a856f39340d0819f0366304a104c5050b0903a669b8c97080634d206cc0e9056d017e06c805f05e506d617f82d683571704104413589a204d40d581b4881f) (ReplayFast.packedGroup 6 0x5c26b8027095a12bc23185cd08fa069c1a98f25036a008402685d71d5a02fc12d80b7010e086c11a85470a320e0416b83d70002011c1e640bf8a223ab404a84d900ca09cc12c807d094e0fc45a78bd317520bac06f404d86563c9408981c106a606d404a800b0d1a1364288832f037e135c013846508c612742d083c9089605bc2e68333002e069c70683b50bc215d42b985c3097e0acc10c8637009a096c16b8001079a0a8c020870901761d6420b404d809a06d407383c9034e08041398519007200041e68041144d02ee1ab847905da017430e82890479011e1518dd30e060e2c1c885070da21b0467b402f8b4210041fb4027802e002c34684d7087206fc146400b8016005c013833308be40dc1b4838e804f002c199868f099e09ba007c15f1aae333c6a68d5b006e08bc32a800f1cba011c64f40138bee17f424a400b80160ccc00b8013005e042c0cd80271e3a02fc347402781e63fe46fe865d025a009c22280b90176125a085c00b0a6e00be009802f002e0ccc00580130946365c05d80f30d560cac27440bb8bee1394347402f8cba381a009c00b0026128c2ea819b06661a3c4a68531065e0cac16e402d86ae073c45a88b90851004e0058333002614dc34780bf026204cc017802d004e020c040807b0176042c05c40bf8a62116c05f410b821613940ff82928027025400583330d1e042c0cb832b003a144425e845b09ca0eec76e8e0f0026234c7b5419780160ccc34780170592139419585f7032e110a164c00b06661a3c00b8d1900ca16ac035832b0cfa17dc22142b389161222149cf6b0e89002e005833305260656199826e80170acc22f83330656002c0ca832f086d002e19582b308be0ccc197800b200e10dc227400b8592002c236894c80170b2422f832b003a06fc00b8493073a2ce41a580110cca0cbc33c867b0a22031c0e082b30666113c2078357071e0b9c29883f30b9e193429e800b0dea09d2164c45f037e005c1958493003a0ccc164894d1c0e10e404184570451002e00b847d034e0c7c00542c987aa0e3a159c2b30656120c13682b3002e117c195801d0dd214441978f250226111419982c8897b025405c8d190a620eea164d0070cf219941c784790a623d3468c863d05ba01f430982c90c9a15047b94483865e401c22f833309050ace19584c5097a0acc13644bd898a09b400b84c50926015422f832b097a0ccc04a8511087a149c2aa838e898b117c197832b06663fe4241c1bf078610de21b82dc80531414100807d005202e221bc531071d003e32a800e839b07342798dbb072a36d220bc5cf082d0f0e21b84c4839b0e5c27a415d839a120c0ae43458a4e0f0c1fb807f068912f624980550c9a110c136440d897a355a1f9c4390c5e1032182cafd1706067459a427384e60fcc18244578c9a0e020a8c1630cbd04066ab84571a61002e1eb80f5089603741e6800b072e04043ba8d6108da086c073842108f5040602a82010a92001c1678101046e054423d42dd85ba4102063c2190c9a14a4063431f88f241bc18f43c387860fda221c095088505766a7815d02c2334a27ac391073236e2279c393073636da005c00b1b3913a604a818d0042110a22ac4551aad110e2888443028a063226fc049008e321a0afc4df199e057c6ab44e38096011c65744df82c6056c67844c58b4a355225ed0091a61121e4fd89e509c627ba23cc35713f6277400a89de88bf0ccc347445d96d22e0c0c98afc889f10bc2de859e879b368c68d8d9b089e32da16ec3570abe0dd431c8315079a005416e89bc84e309c4666400b9b4a347465c800b1b19115e0c98c6c863f0c7c4ca442f99de10bc6aa419588ae169c0ca81a1187d115e6358d2f03263552054cd23193e35440548d528073352469c8d511a7a00e46ad41fb846a07ea22accf1033a31b2227c00b1b1510de21b8195033e331221bcd2503323342217c19d18d50a2e21c828b1f05031e27c82fb022a12fc27a8251018d08a67fc90070929050e0a1806104520b12214c39708f510166968ce703223532201cc7b0322324a1fac13302623c7424342f18aee0bc2182c31d0cb1081e182820684e70fcc13989e087e70c7c18a8323132d0f4e0d381c1037e32ec68f8da71b3e002c6c740bf817e1314060436f98c6143c6a643198c2e3882182c323064a263216ccf1f1e2a3c2c4cd42a982fe113c22e420793da0c7c4d140598772016418c85e5040d09ce18a8319132108f630b8656840f17bc2f585f1040e12f2101c7d50d3a3c5208bc3051e55025e0948116802f0ccc16c832b071e422404b801704062acc2768ac7085e14c452d8e190ef21ca451286b704230cbc4ed42078cc610a2101c09709be0d5a04bc369002d00f63008096802f422434a831d04062acc2a18203007a0cbc1ab8617144a0aac18e89db0482005c2ad8671158e081c3658ad2840f090418e84f30b220d440b78dc114fe19dc52d420386ae005429541f98b6a29fa06fc27313b900f6199803d05b102662e1864e807b084419584b1007a18246e0811b086e037c29b846308ca07a40fc86690c12046c06085a30176093c13b81df013200a421b85bb06ae080c7d885e90c5a12ec29a853908262b6c55684e914ed080e7b981ff0bae165206fc16b08ce037c80e403d8c121a341e9803c81570f7c302403d8236)))) (q (q (ReplayFast.packedGroup 6 0x3fe421c81c3200e3fe411484930c9a0d12013c00f1ff200040119007004e002c346832b04e604040a8832f002e166c237846d0872112c1da802909b2372c02081c280530404014905708ba17341e485a1005e176420d83df019a030c30281a90c26193420a8039013a034a01cc2cf01b20f5c35480390e0634ac15182a105a60a1c62c81931a5100a61cd83931b55009e011800100161a3400b802709b2159c6e540278016008c00b868d0002166c007846d004e177c00585a30ace0fda013c00b001e005c34680010b3611b4011800b005e106c7fc8e91049e08ea011c001001e00767fc826c801f00040f480230002005c6e583c7078a3f34005800f0bb61a342cd8439003a009c1368ba708ca05140a580330ab207544ff4023800207a4005800f0bbe000400b868d09b2008c2cd84390bae176c231846507ca00a41d784af016e137419780b5065603bc25781c300a20514023808703b6092c08e402980161a3400b8697065e0cac1e182730b8206a40e185c108fa069c0a28061029602a43098b3503222da2011c00103d20076005800f0bb614d4000868d0666005c00e832b1b963f34013826d078a0f1c5d38145006627fc0f881df05ae10141ab860b097618b200ec00b001e175c000868d002e135c26c844b0872114c1f28fdd0bee17e41f882e10a32007419580b71552092c75680ef02ba005c0b6800b0bbe1a340da847d09220f6c10d82d7078610342718428803b002c3468333065609cc202835701be0bd4243400f800207a4000800b0d1a005c014800f0002007400585a30d1a005c26b84d9095e12b470683eb07ca02d405b81dd0aae034c3d48023010e07ac0e18047828a050a007c001001e07a2020c3c7067a1002007c00100161a3400b800f005311046e58139074e03cc200400f80020074195800b0b461a3426c83c907de0fac05a80b70aae034c1e181b5039a002c34685cd002e11f40d3815d05ae1594007401d800207a400e800100161a342e680170d2e009c26b84d90656118c1e483eb078609cc0da8405038611f40d38061015201040b08564803b00040f48001002e0074013cfcd0765007634b800100161a3400b84d709b2112c21c85a11c1a0fac7ee81dd0bc2155c0da85f70bfe170c1e1831104e610340af869708fa124408f82130052138c28c84288003002c3468333002e05bc000866908820cac260801d02322534703846f045239d42368083010201ec300864d074e009c2eb854f04120e1c2cc81df08f2017427f8514804f02040059057004e1e6474881d31ee5009e0b7800b0d1a0ccc139832f0099007600084c100161a34023801d09b6009c02b80bf08c6119400b84ad095e002c2ed85df02fa05ec195866902de1a342e683330f323a4436c865103b6074c15982c511220bdc18e80ba817f015c00580270bb6175c346801d09b6011c00084c1002e110433484530b0a092c05f83770f3102fe005847705c21e6202bc00b004e176c2ef85d70a6a1a3400e84db008e00042608017065605bc2e6827300ae118c25784ad01771884210840f01ba069c1b781bf03820bbc11580f509be137406383cd07223a745138287193d015e005868d065609cc334833308a6161411c835708f217a433884ff0c3a0b642cb83510f920c34504402780161a3400e84db008e000400b8057004e118c23282bf0b4605ec19584410cd21e6474886d903b6074c01182b305d1009e00580bf00ae1a3400e84db0002130400b84410cd2114c302824b004e02ec02a833f0969009e0138016817f015c00580470685015e197800b0d1a007426d80010982015c05f846502f6005c19586690216014c0ec85d3085a1054302410b8016000433480170882130402b868d003a136c02380bf08ca17742318e8f01860cac29e82730c420e54207822d0b9a031c0258421081e0dbc0df81c105de03646e98e9d050e0b4a063cc5919c206746a140c3859611d43008604817f002c2ee832b02fa19a42298605065e002c346827302de0ccc00b82590c76075c2898e6b0099015e197816f06560074005868d09b6011c22582730a7a103c11680dd017e1274232846320ae002c19983570d1a09cc23c805d0506187402b86910c7211a449240bf8842005c195800b0d1a11f422a815f07360a1423d4047802e002c3468353008e0fbc26d8463054a02ee0df8492808f0d4c00084c102fa05ec00b832b088219a40b7800b0d1a007439584db174e0ecc7a685a3155201fc03e804708ca02ec2eb85850186092c1c382e90942153a05dc00b002e0ecc2d1832b0d1a0ccc747841305ae013623c84ff06ae0174314862d0c321a4475840478882009e23b81bf002500760008e7503290006005868d002e135c21c80011ff2401c703808306560074249845709290006005868d09b2168426b816f0666005c013849d08c6119425784ad03820cbc19580010c6209fc02385350bae177c11a85470ada03843cc8f0f04e618dc05d404780161a3426b802708c613642d08465002e12b419584af03820004318827f1fd6086c06c8435081e14440df80e7065e173423e81a70a7a00bc2ec804704b61e6474886d9054607442c08f0f1d2a1c0c24580f70da2172c7ac813b072a3482023c20104e608dc18280c70c4e0862000c00b0d1a13640e0832b003a14440df80e7065e) (q (ReplayFast.packedGroup 6 0x17840e4402f80062e3c0338011007613dc27c85490dfe0ebc3858bcb0b9a137410d823517c22ecc0b0804b005e374c74e86fd050203bc09d402f800600441c48391180602bc604402d802613e427b80031dba1c2c05f8c108027004c00183828027004c0018c108027000c008834b002602342f34013811a181c001803d07fa13e427b84fb171e3034604806702c6004c82586f708fa2ecc098802c8027000c00884f70c0e00f41ab81cf151e0d345c78c0d02c610c46014005841602d402a805300a2000c27c8c111766300c2a280b68007000c02a80510c021834320863309022322001c0050d1a00140598003014a004c0e48bcd17262c1c22c8bf2800700bc00980030ae615ac2f081c917262fcc07580e30342254c583402f80061804306805d1bd60e84382849a80272c94002c005000600441a586010c1a15f4307860709ee15ac27c84fd0bf6013413d801306f614940428deb005e0ccc3458739092a0d1c2428f710afa15ac13d80eb0112034a017c0030026013427e856b00220d2c002857d04f60dec0428deb020213dc10082bd0436149405885730d1e1784031802f09b2135c1e4844b008100be2be85730af618342fd8523005d018e15e80110afa183c27b84fd06220b5407a844b09b20f24020c0af04d201046024013800a15f42b5827b009a13dc132811f00260cb405e4013800a15f42b5827b09ee099408f80fb09f2004c1ab404d800a000c2bd860d0afa15ac13d808d01c2136c26c84670996044c0b380f5017a0322017c4cb02ce190a002c0030c1e17ec306860112a6156407f81250ae615ac00285e10d1e0ccc19680a8800b000c4a986010c1a03f408580168007004401d857d09ee15ac017809104f6013405880df025a099408f80fb134e00141ca8103026614042e68af516560a8c0ad870100062a22002c0fb00222e8c5a08b071e4e0894002815b06b60d5403140918bf61804306802f09ee00441a586070c1e0b7c06080e5010a037c05985730ad613e427d81250bc21a3c199832d0702024431e818901ee133476e4091805e030406f80b3024a15ac2b985e109ee183c16f82e50bf6180430680110696181c072808509f213ec34783330662033c1c08a8116220c9c09183b501ba04e44a5844b01222dda060c02f0c1e0b7c09687150afa15ac13b8573014a178407c8bcd17e62e8c5a0825f033e243a017c08d09f213dc2a4857d0c1e15ac27e802f04f60134070861100e60474346860f09fa13dc3088073009a15ec30684d9099603d438a85ec805f0234300860d09ee13e427e802f0c2208d4059854f075e0e8c22984910272005c07b402f8dfe13e427b85490c0218342be860f0bf63db42ac80dd0d1a15f430786ff1eda0c442b5827701821a5c039857309e2181c27b802f075e129c38a8233121224a4491891f122e246c14b831b071a244a075c56b0ae61784008894b179a302c607840b02c61fc4075413389ee13e44d3875d095626ca020c01104d201045eb8655180104b62be856b04ee00441a584f70259038e0e4872c81bf183c27b84fd05be0802064c01106962e045f48afb07a20d7458a408989f613e43068601092a059c1c2801101be120481284fd020e00cc04480e3020a044c01d857309ee15ac2f087470266080429282bd0b9602b424286bd019104ce30781330036081a099c0e100220d2c27b84f907a204cc5f9830314bd032660580c91645050e2be84f70ad609e437e89a682772f2c5d98287164104ce0088b990a022fca07dc25f04c62bd2048c011069603ec048829e80830044134804105362f5a098c221043e2eda096cb790de21c844d3411f802213dc57d8b9904c22fca020c041002104760f38011069615ec2b583f709ee0f445cc89331232079448640e38d8e038a080c1010b262e32089c01107220e4c60340fd8c02183407e814902171a0424840fd8c02183427c84fb092a412c2408f43042a25ca06fc0df171903de3068601095212542298011069613dc53284811e862aac4648a8514da0d3c07e82fd01ee2c7458c8b09035e2c7a080c16502c62dfa07ac57b09fa13ec0c1826681c72e340ac8b4681bf2c0c0d08bec81bb170455b8b5d03322ca2069c7310a0503360868216818708ac07140bf86ae073c1ff40bb804201b409740b78a3a232a05ac07100de129a054c18906ae0fb412240618b3a149202ec4670961015e23683e709b501365528af31702068c59440478806327a020c3890726300201cc107042d00be26b845307e100a621c8b4d038a1252011c3670c5e11da00ec07b074d004e4d389b1135e0db44d4400b804608a2000c00b0d1a000401480170016007470a84a320923fe44a68e071fce18d42498013054a3ada014c0170002007470a8dbd0af6123403d8e07001641241cf8401174e112403e807f088213240bd856f206e076c0f8854f085a0c1c22581bf005d007601c801d002e000401484a280730cac199838f0656005c00e8f25028a0004014844b005f005c23e82d7065e069c6d38cf31a3e0f4c36081d10d9e1b14361815280533fe44a68fe7004f10e42498013092a0a74238401d8002066c00e8536801f0dbc613800e804710e41fa400f84e23532000c023001e401c7fc801700161a34000859b08720cbc01385df0bb600a426c8229092619341d187a68053) (ReplayFast.packedGroup 6 0x161c32983751bea410a003c33301ca39d421c868900260a0407c864b098638540538e9f000e0cb416b8f6f0a11004e19880130d162752009c01306620cb44e1401380261a2419889d880270ccc0098004804f28643e18de50675004e18e858b01f205c419889bb06ae0aac26a4005823e0ccc087892d023a24541208027000a250c07b892b00261ca43e7831906ad0476198811e81ef03dc08f811d021e05bc0fa83ec823f043c30d411d821e24b408e811f1229047619880271242188c087810105ae24b408e8948823f248401380050582250a08ec5631255043e4958357004e185c0028943065a146c4a44005a0f23b9c34585ad20f203e40878004822f29bc2f785e50bd617c4107411387b211ca07bc935127613ac07b40278202251a004ce490011001e21c80271ff2001a05fc0bf07ba0f8a078c689065625a2044c3151d41018e2bc857101e2022200fc01f00c500c600f8030821f007c154410b803e063a034c01f00d1042600f84188023007c00840e9803e0b12071c01f0795002600f8008814f007c05340c5803e0b8a043c01f09a501e600f84b280ef007c2524071803e0d8a037c01f05e501b600f843c80d7007c2154055803e1022029c01f07d100ce00f803280a3007c043404f803e11b409483be804305d43e1876f1bca045a00fc01f00f2045200fc0c500f201dc3f9806d00d60154010801f009e0144037807100a614cc32282cd01c606340e1880f1022202c40388050a7605d407488a881c7014c19a807901f1014e03c807700da01ac02a805300de01c4347810b021e204440a8109100a200c19490010ffe1f643c787830a3e202c1d885350aa6089c07187fc821301e4084410f80ee1a3c010801f009e0144195810f031a070a087c3690225042e03b88de818b01dc0358071084901e602a805100f2124c46484eb115101e60d3806d009e014403882151cfe12dc32281a700f101de00f8021018a01dc0c3806b00da01bc085407780ee043c06280f906ae21e40bf8015112101de03b810f8d1623aa085c071065609fa062c68b11d6013c028811d042a200c08787f3018a1ff41928f210f8637142c48e47100a0ca43ff40c5821e1fcc08587ff1c8e1f5434e8ee3100238dc0628810823b014402781c2822b005c07c411380da015402880710972124a087c68d0d16043c1958905102613bc459410f8d1a1a2c0908904821709242e28e88800f3ddc7688473092218bc0034105994206cc0d88c8882070d943394063855a0bcc031407f836631ea014c07f0106021401441018d1216b41b4852c81bb085439c80dc808f00bc6918739008d03ae075848f1dad011e0d9804681f70da407240f981f2241c07e89830202259418e80fb12ba0bc44b140fb920e03f44c1810112ca0c7407c80fb12b20cc44c285b3213e258a07dc33101fa260c081907d12f6187c483810112ca0c7407d80f88207241c07e89830202259418e80f912be188c19880fa820304041968984820303e407e867f048d03f6072868906d225a207cc0f9130a1a2c4bf40f981fa25fc1ab80f90c4a259207cc357120e03e42dc895f0c3a1a344c183230ce61f0c6e28329020103e64bd896301f20ca41a0895c81fb25fc4ac89070d1a260c19283570c2e3a5c3e18dc501fa0406080895c81fb03f419489648203391c4b140fd8c4a0d5a07dc9630a2e261207cc68d130503de00b890681eb1ce40a382b505bd03ce1cb81650d4d00a60a3802881df0ab4257812b0515035609b80d480b709cc02d40eb8126397a072c357039e037a070c093029d037e06f8a9901c20cb451840df81be25b4070832b1461038e2dc820481c30c041c780e304820382071c689152e283c24c83570c2e142c5ad40e18662272a06fc4ef14cd027e760809f01ad016e02d831281bb037463c81b9198103760d981ad18ed035631f826a813f027c03340bb8b6e14fa055c0d5052a02ea001c0030155034e00182b281a3000c23040c980061812060c00320d902fe00183f88177000c0f0408b8006022a05bc003084502d600181688167000c17d40b18006127a057c00304b902a60018114814b000c782409380063e52048c0031df1023600183e08113000c3d9406780061612031c0030c25017e15681f3070d01660ba8058806300ac01883c507d1011e0f48f85008d016e324890b062e2422026c0d10429012665281b30362322a022c1b3008d00f6217803d0a790106207853d0b9e0874217403d8b9e103a017c1b7035a06c467d402d821e0532009c2ab0615004602f82de80130ac422340058c2a0d5a001c003171e00243038003000a02ec01e863308fa02d402a85f300a2041402980450006004401d8b591766300c608815504460ce428e83790d350016004806d00e2000c15784b9000900260098003002200ec1a58b8f00ce00b422582af02d600bc608839500820f242f383fb0756078c079895308fa021c5b9821b00122d6402481551d26016a004c47d0006004413e80091806024c59d8407164101060098041075640640018b0500820044009802d055e05ac0178c11072a2e3c033803b179601345f0816100c601f411884271766173402583bd17dd018e00182af09ee15ac27e84fb03fe07f40948450809b000c008834b0dc6050a020c003002600b4157816b005e000c60885730ad6))) (q (q (ReplayFast.packedGroup 6 0xcfc082403d865638dc1848561016900be7f289da804f030401780f9007a00e40668f43008e009a01ec03d018200bc1e780050a42041c00683311d3d00f601e80c1005e16fc0c483cf000a03e402084a3098201b42848e770142016c0fd804f004f009c033405b8aa209d42ca901e8083030401785bf01f23fe470385090102016c82380a4807b01b404580c1005e001402085211e86041c01e84d106620182020c08b018200bc00280f90a123fe40668041018200bc07c850901ae379a045c0c1005e0f3c00280f901323fe40158e77019a028c05080bd0176022c02d80c70086013c23c40c781820cda04cc0c1005e00140368051879e03e428485210116041c006404580a20d4c226402f818203e4036802f1ff2031c00280991e860112063c00503d203047fc806d005e03e204cc005018203e4017847f1ff202267a181e8804f030407c8027000e02244fd84ef13c90226013800700da001406080f90112426c522408981f205c477187c31bca3a82013c0c1004e01b400280f90112277c4f589dd038e3bb439480df0f9e39d478589e2811301b400280c101f23b8c3e487130112026451b40c59cea039204cc0f9141203541ab40899dc61f0c6f28099067613ac506402780da022400280c101f228e44f780271dc5022600280c101f20224003806d09c227ac51b80999dc61f0c6f2833b1429022606080f909ce29144fd80c101f200140b980890e521f3c77140298b9a00a200bc099002d010e02180168007000c00b401b8036005a02fc05f002d02fe2008016817b032400b40bb9d22005a057cb33002d02ae0718016813f044400b409d8bbe005a04bc5d7002d02462d1801681171a2c00b4029865a00a203fc43f012d005e00b807f0b91005e00b807f800e00a2029c309066d011e0238508809f08340d2819d00fd011e64282c7014d00fe7a1802f03d202bc01f804f00e202ac023404f9e86159c2a8808b012216bc04f4047815e3d0c01f80470116159c03e4047807e02bc03e8f430ace15440f78091153a16bc023809d009e014c03440ab9e86021c158806900c60c44236857101560b42057cf43033600fe04d8107030a0ca43b9400d9e86128c014803f009600343b9404b898225a201fcf4301360d5c0e780df007e023c03880b500d900360e08f430842103c04d828105220ca414780c71cee006c064804b01ce14f4006842e811f042c047801e813302bc04c80c4816710cc69381b9194d02c615680ea812f0ad404b40019ece0002056c3a3058501760348fdd00c5002615880088003000402e408d8002044a045c00105fd016e000805a810b00042f4407d800202f2038c001064101b600082d680d7000484740698002135a033c00113f1018e00084d880c300041234059990a02b40244057879e0aea02ac07b1bcd0146046839e808717142f0835f00c2033a014c0010d1d0056031830f016604fc0334001800203ec078400186ae0004014801501ca14c4346867f143e19c42c68369000219fc1ab8671002a001450c83b902ea045c2d88025865e0092014c00101f63eba000c10101fa1a24072862b00862914331802900021a341b48ae1144a2b1c27683b900a213941db8ad3065e276c35b824101761c92028c9b103f20162014c68914b614c40724025938610444ed401b8bae176c033400b833e029a001c68b00060cac09e868b0016000c03485dd0bb2021c260806a80071a2c15880250622000c005866b06520cac6f385df0192006c0e88e6b0a5e124a012c32b049a0ac4001857104aa0154014807d00a20092014c24d0ae20954129830f008e160c084868d0562177c184801b0e7200a41bd8057098d015604283ad074a0dec00d40518af219ac12680d10656094c346830f008e160c00180510612177c39c81290196423c26b8a0100510096195830f04aa095c0368583000600cc1a48309025e00944b4402989b2022a012cdc1083d000e04082b10612006c09386350bba176433580290bbe0ab4012867d0532000a012c5dd0bb219ac01485df06fe00940fe837b00e2015c12b80be804b074c05882a68007000c1f3825506f5002e15882df06560ac4335816b02f200940c5869f03c6002c2bf80f8804b0ac40b582ad0cd600942c1825704aa015434f812908d603a202ac3ab01a612da012c2b10622041c195866b003603240f680a300aa061a00fc0af004a007a06bc5cd0cb9033e2b4854c8183000400240b5849a3a4419682990d1d029e71e81b3036231d202ec46700ba423c07f40a5820e00e41d4408b826a03e2031c3cf0181011e2c08062805706f42a5402981160342009c63904063f8a005c48f0149001e196864b00260a0419980070312039421c868901f2199c00582d7017a0ab405280b5056a00a402380ef0702051c01580d70429011e34585c701da0b6c13a8119019e0372005c281031203e40bb80051a4600bc0d987391926033c0f4400786660394196864b0d16001c73a83570d12004c05381f500160b5c02340a78666039419680250c961a2c73a843906ae1a2400982810cce3a7c05382d7017a0ab400f80a9016a0254014855104ea03b41c040a781f2011c39c8508808f0cb407c8667000a011c34280a6808f107402383c302e20dd2053c41d050203e4002816f1d3e142408680cd1ede03040078455085e) (ReplayFast.packedGroup 5 0xd40d082a306fa1c0c383837301e6036c04e81ba801703e40008003079e0c24006800a802f03e40018f43002e0c2400540178002025405c807b1a32158473a8f50802b03e419480010ee615fa009c00101f2128c2bf809500aa02e2005c0710a110006000832b000d00260148007801203e40038357010a185c0058a45144a0c740818210801700241ab800b01f20c7400980070049002e1ab80190012185c5168a09039603e419789c2801300640d3800b00121ce400380e5004e0ab40308001002a16fc759810d016239dc015843b00f2094404680a1003602f46f3808306d6027c02181a700a6009a004c019034e002c00380e5004e00040c48eb30876018400b8051007204a4055807c800f009c1568667000e0ccc08a80010012148434180a880130ccc0008007004e03940c4843b1c52199c34180090a12005c04a824300f900660728019066639d400a4019803229140628fae8033039473a8357010a0c7432380211e29002e334800a802f03e4002808f012a026c15b401583120002008cc33036206cc60a4009803e009a000c001005a01a40318005003a006400a80270012005c39c8089055a024c070814708723a14040802306c20042016c00500121ce407c81ab1e8602ca00ec0f9003a02cc00286030032005401382ad00121ce4000805d03d1007600487391e8607a40024019802a009c1568009002e03aa00ac32d0029005e3338015800225a2005c06300ad0026004800b000203e41f68b4503622d7a005c66b001303e400482148003002c00084cb088207da005c0f9042a19a4004c03f0009000633480f9000a000401f821480030004043802d004d000601883c7010e009c03782ad0002002c0fa80b700c202fc0568493002a05040044001878e006400080f902360132000c01700d612b470a8463003200041e380310cd201bc03f81f51fbe00cc0058061017e017c1ac854e803319a404380b1004d002e745800a802b00c41e380330e72053c0a38e5f00d6020c00a8017810e009a00ac3c1078e0ab403780730a1a0232005c3c10c6a03e410a8009810e03d40134003865a0cac4b4832900060cb419580b5003a093400b8061015e0744048866b1e8603e412d8181000a00bc34c800b088208fc00c8045018606d42ae800901ce029c17c857f006e374c00a8399012e036a004c00901c90076043832b065a25a200bc2b91c0e00742b0400b81f20394004800b0a1100266f3801d0b1d000e71b803d030200243018183065609341968329057a19ac184837103de01dc39c81d1006600a40488017000602ec00d8f4307ae06d407c815701b6298c02c84930076)) (q (ReplayFast.packedGroup 1 0x3dbc6f38075061201ec0098065001e012c00d853d00e21b4c22a400b800203e41948015002e002c7b387730012321417c850900220364024822b04c6) (ReplayFast.packedGroup 0 0x14003832d065600041e7800900060ca4187800b0e72))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25497 : (runProg 6 (evenMask 217) (s25497,get4 s25497 0) p25497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h46 h47 h48 h64 h78 h91 h95 h96 h103 h112 h124 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u95 Z1636 95) 96) 128)
  have u92 := (R u128 (R u96 (R u95 Z1639 95) 96) 128)
  have u88 := (R u128 (R u96 (R u95 Z1641 95) 96) 128)
  have u80 := (R u128 (R u96 (R u95 Z1642 95) 96) 128)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25497 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4060,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z915,(R Z5405 u124 124),Z915,Z915⟩,⟨(R u47 Z1982 47),Z6634,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z171 68),(R Z4364 u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,(R Z5743 u103 103),Z1129,Z1129⟩,⟨(R u47 Z2196 47),Z6904,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4724 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z6002,Z1447,Z1447⟩,⟨Z2576,(R (R Z7190 u80 80) u88 88),Z2576,Z2576⟩,Z3546⟩,⟨⟨Z644,(R (R (R Z5039 u48 48) u112 112) u124 124),Z644,Z644⟩,⟨(R Z1814 u103 103),(R (R Z6310 u80 80) u94 94),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2750 117),(R (R Z7567 u88 88) u92 92),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z978 4),(R (R (R (R Z5491 u48 48) u91 91) u112 112) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2079 u103 103),(R Z6733 u80 80),(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z218 65),Z4490,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1207 u32 32),Z5778,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2256,(R Z6938 u80 80),Z2256,Z2256⟩,Z3337⟩,⟨⟨Z462,(R (R (R Z4792 u48 48) u78 78) u112 112),Z462,Z462⟩,⟨Z1518,(R Z6086 u46 46),Z1518,Z1518⟩,⟨Z2645,Z7265,Z2645,Z2645⟩,Z3591⟩,⟨⟨Z666,(R (R Z5158 u48 48) u112 112),Z666,Z666⟩,⟨(R u68 Z1853 68),(R Z6386 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2782 117),(R (R Z7650 u88 88) u94 94),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4222,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z5569 u48 48) u112 112) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u121 Z2121 121),(R Z6775 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z280 u78 78),(R Z4578 u124 124),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1291,(R (R Z5819 u48 48) u112 112),Z1291,Z1291⟩,⟨Z2330,(R Z7053 u80 80),Z2330,Z2330⟩,Z3412⟩,⟨⟨Z523,(R (R (R Z4884 u48 48) u78 78) u112 112),Z523,Z523⟩,⟨(R u65 Z1692 65),Z6162,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2684,(R (R Z7412 u80 80) u92 92),Z2684,Z2684⟩,Z3642⟩,⟨⟨(R u95 Z745 95),Z5225,(R u95 Z745 95),(R u95 Z745 95)⟩,⟨(R u117 Z1905 117),(R Z6462 u88 88),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2822 53),Z3868⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4287 u48 48) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1088,(R Z5695 u124 124),Z1088,Z1088⟩,⟨Z2164,(R Z6827 u88 88),Z2164,Z2164⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4662 u48 48) u112 112) u124 124),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1338 u92 92),(R (R Z5849 u48 48) u112 112),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u47 Z2414 47),(R Z7097 u94 94),(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3471⟩,⟨⟨(R u4 Z563 4),(R Z4956 u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1743,Z6238,Z1743,Z1743⟩,⟨(R u53 Z2731 53),(R Z7472 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3713⟩,⟨⟨Z871,Z5338,Z871,Z871⟩,⟨Z1954,(R (R Z6518 u46 46) u92 92),Z1954,Z1954⟩,(R Z2908 u88 88),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4096 u48 48) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z938,(R (R (R Z5424 u48 48) u91 91) u112 112),Z938,Z938⟩,⟨Z2000,(R Z6658 u46 46),Z2000,Z2000⟩,(R u121 Z2940 121)⟩,⟨⟨Z175,Z4390,Z175,Z175⟩,⟨(R Z1151 u31 31),Z5756,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2217,Z6909,Z2217,Z2217⟩,(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨(R u65 Z421 65),(R Z4752 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1472,Z6034,Z1472,Z1472⟩,⟨Z2598,(R Z7196 u80 80),Z2598,Z2598⟩,Z3551⟩,⟨⟨(R Z648 u78 78),(R (R Z5066 u48 48) u112 112),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u4 Z1822 4),(R Z6326 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2754 53),(R Z7586 u92 92),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4163 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z986 4),(R (R Z5500 u91 91) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2086 57),(R Z6738 u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2977 121)⟩,⟨⟨Z242,(R (R (R Z4528 u48 48) u103 103) u112 112),Z242,Z242⟩,⟨(R u57 Z1242 57),Z5795,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2267 u48 48),(R Z6944 u80 80),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3353⟩,⟨⟨Z476,(R Z4797 u78 78),Z476,Z476⟩,⟨(R u96 (R u95 Z1581 95) 96),(R Z6110 u80 80),(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,⟨Z2658,(R Z7322 u94 94),Z2658,Z2658⟩,Z3596⟩,⟨⟨Z706,(R (R Z5173 u48 48) u112 112),Z706,Z706⟩,⟨(R u68 Z1860 68),(R Z6412 u94 94),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2786 117),(R (R Z7744 u46 46) u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4234,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R Z5662 u103 103),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2128 121),(R Z6787 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3036 121)⟩,⟨⟨Z303,(R (R Z4596 u48 48) u112 112),Z303,Z303⟩,⟨Z1302,Z5834,Z1302,Z1302⟩,⟨Z2346,(R Z7068 u80 80),Z2346,Z2346⟩,Z3418⟩,⟨⟨Z541,(R (R (R Z4888 u48 48) u78 78) u112 112),Z541,Z541⟩,⟨Z1706,Z6178,Z1706,Z1706⟩,⟨(R Z2713 u124 124),(R (R (R Z7424 u80 80) u88 88) u94 94),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3651⟩,⟨⟨(R (R Z783 u32 32) u48 48),(R (R (R Z5261 u48 48) u103 103) u112 112),(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨Z1924,(R Z6474 u88 88),Z1924,Z1924⟩,(R u117 Z2845 117),Z3876⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4306,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1098,(R Z5711 u103 103),Z1098,Z1098⟩,⟨Z2176,(R Z6840 u94 94),Z2176,Z2176⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u4 Z351 4),(R (R Z4670 u48 48) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1344,(R Z5860 u124 124),Z1344,Z1344⟩,⟨(R u47 Z2418 47),(R Z7122 u92 92),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3493⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5005 u48 48) u103 103) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1760,(R Z6256 u94 94),Z1760,Z1760⟩,⟨(R u117 Z2737 117),(R Z7481 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3727⟩,⟨⟨Z888,(R (R Z5375 u48 48) u112 112),Z888,Z888⟩,⟨Z1963,(R Z6546 u94 94),Z1963,Z1963⟩,(R u57 Z2918 57),(R Z3994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4112 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z964 u91 91),(R Z5467 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2046,(R Z6694 u46 46),Z2046,Z2046⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z186 1),(R (R Z4396 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u95 Z1172 95),(R (R Z5769 u48 48) u112 112),(R u95 Z1172 95),(R u95 Z1172 95)⟩,⟨(R Z2236 u111 111),(R Z6917 u80 80),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3317⟩,⟨⟨(R u65 Z428 65),(R Z4766 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1498 u94 94),Z6050,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2607,(R Z7215 u88 88),Z2607,Z2607⟩,Z3570⟩,⟨⟨Z653,Z5086,Z653,Z653⟩,⟨(R u4 Z1831 4),(R (R Z6336 u46 46) u80 80),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2758 53),(R (R (R Z7633 u88 88) u92 92) u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4182,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z999 68),(R (R Z5544 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u57 Z2097 57),Z6746,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2981 121)⟩,⟨⟨Z254,(R Z4546 u103 103),Z254,Z254⟩,⟨(R u121 Z1268 121),(R (R Z5800 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2289 u112 112) u124 124),Z6965,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,Z3372⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4842 u48 48) u78 78) u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z6126 u92 92),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,⟨Z2663,(R Z7357 u94 94),Z2663,Z2663⟩,Z3603⟩,⟨⟨(R u47 Z712 47),(R (R Z5177 u48 48) u112 112),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1865,Z6430,Z1865,Z1865⟩,⟨(R u53 Z2807 53),(R (R Z7759 u46 46) u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4248,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1062 117),Z5686,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2145,(R Z6796 u94 94),Z2145,Z2145⟩,Z3062⟩,⟨⟨(R Z329 u103 103),(R (R Z4650 u48 48) u112 112),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1311,(R (R Z5841 u48 48) u112 112),Z1311,Z1311⟩,⟨Z2382,(R Z7076 u80 80),Z2382,Z2382⟩,Z3425⟩,⟨⟨Z546,(R Z4894 u78 78),Z546,Z546⟩,⟨Z1723,Z6202,Z1723,Z1723⟩,⟨(R Z2717 u124 124),(R (R Z7445 u80 80) u94 94),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3684⟩,⟨⟨(R u65 Z840 65),(R (R Z5285 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R (R Z6494 u92 92) u94 94),Z1937,Z1937⟩,(R Z2880 u64 64),Z3880⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4330 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1108,(R (R (R Z5725 u48 48) u103 103) u112 112),Z1108,Z1108⟩,⟨Z2183,(R Z6846 u94 94),Z2183,Z2183⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z367 68),(R Z4681 u124 124),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1367 u31 31),Z5966,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2507,(R Z7132 u94 94),Z2507,Z2507⟩,Z3501⟩,⟨⟨Z602,Z5019,Z602,Z602⟩,⟨Z1765,Z6274,Z1765,Z1765⟩,⟨(R u117 Z2741 117),(R Z7510 u88 88),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3735⟩,⟨⟨Z897,(R (R Z5397 u48 48) u112 112),Z897,Z897⟩,⟨Z1970,(R (R Z6556 u46 46) u94 94),Z1970,Z1970⟩,(R u57 Z2927 57),(R (R (R Z4023 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4122,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u91 91),(R (R (R Z5481 u48 48) u91 91) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2068,Z6717,Z2068,Z2068⟩,(R u57 Z2948 57)⟩,⟨⟨(R u65 Z208 65),Z4416,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1186,(R (R Z5773 u48 48) u112 112),Z1186,Z1186⟩,⟨(R Z2240 u111 111),(R Z6933 u80 80),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3325⟩,⟨⟨Z440,(R Z4787 u78 78),Z440,Z440⟩,⟨Z1508,Z6074,Z1508,Z1508⟩,⟨Z2611,(R (R Z7228 u88 88) u94 94),Z2611,Z2611⟩,Z3583⟩,⟨⟨Z658,(R (R Z5131 u48 48) u112 112),Z658,Z658⟩,⟨(R u4 Z1837 4),(R Z6362 u94 94),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2762 53),(R (R Z7645 u88 88) u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4198,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R (R Z5559 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u121 Z2112 121),Z6759,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z275 u78 78),(R (R Z4563 u48 48) u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u121 Z1280 121),(R Z5804 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z6996 u94 94),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3378⟩,⟨⟨Z514,(R Z4862 u78 78),Z514,Z514⟩,⟨(R u1 Z1663 1),Z6142,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2668,(R Z7398 u80 80),Z2668,Z2668⟩,Z3632⟩,⟨⟨(R u47 Z720 47),(R Z5212 u91 91),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R u53 Z1879 53),(R (R Z6453 u88 88) u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),Z7810,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4270 u103 103),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1070,(R (R Z5691 u48 48) u112 112),Z1070,Z1070⟩,⟨(R Z2159 u46 46),(R Z6808 u94 94),(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R Z3074 u64 64)⟩,⟨⟨Z334,(R (R Z4657 u48 48) u112 112),Z334,Z334⟩,⟨Z1334,(R (R Z5845 u48 48) u112 112),Z1334,Z1334⟩,⟨(R (R Z2398 u78 78) u112 112),Z7087,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3441⟩,⟨⟨(R u4 Z555 4),(R (R Z4914 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1734,(R Z6218 u46 46),Z1734,Z1734⟩,⟨(R u53 Z2724 53),(R (R (R Z7449 u46 46) u80 80) u94 94),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3696⟩,⟨⟨(R u65 Z851 65),(R (R Z5296 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1949 u46 46),(R Z6510 u92 92),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u128 Z2893 128),Z3884⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4344 u48 48) u91 91) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1125 u88 88),(R (R (R Z5734 u48 48) u103 103) u112 112),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2187,(R Z6886 u80 80),Z2187,Z2187⟩,(R u128 Z3196 128)⟩,⟨⟨(R u1 Z389 1),(R Z4697 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1404,(R Z5986 u92 92),Z1404,Z1404⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7173 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3530⟩,⟨⟨Z624,Z5035,Z624,Z624⟩,⟨Z1789,(R Z6294 u80 80),Z1789,Z1789⟩,⟨(R u117 Z2745 117),(R Z7520 u92 92),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3741⟩,⟨⟨Z908,(R (R Z5401 u48 48) u112 112),Z908,Z908⟩,⟨Z1974,Z6610,Z1974,Z1974⟩,(R u121 Z2931 121),(R Z4034 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4064 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z916,Z5408,Z916,Z916⟩,⟨Z1984,(R Z6638 u46 46),Z1984,Z1984⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z172 68),Z4374,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1130,(R Z5749 u103 103),Z1130,Z1130⟩,⟨Z2198,(R Z6905 u88 88),Z2198,Z2198⟩,(R u128 (R u95 Z3244 95) 128)⟩,⟨⟨(R u1 Z402 1),(R Z4726 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1469 u31 31),Z6010,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2581,(R (R Z7191 u80 80) u92 92),Z2581,Z2581⟩,Z3547⟩,⟨⟨Z645,(R (R Z5040 u48 48) u112 112),Z645,Z645⟩,⟨Z1815,(R (R Z6312 u80 80) u94 94),Z1815,Z1815⟩,⟨(R u117 Z2751 117),(R (R Z7568 u88 88) u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4150,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z980 4),(R (R (R Z5492 u48 48) u91 91) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z2080 u103 103) u112 112),Z6734,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z219 65),Z4498,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1208 u32 32),(R Z5780 u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2258,(R Z6940 u80 80),Z2258,Z2258⟩,Z3341⟩,⟨⟨Z464,(R Z4793 u78 78),Z464,Z464⟩,⟨Z1519,Z6094,Z1519,Z1519⟩,⟨Z2647,(R (R Z7297 u80 80) u94 94),Z2647,Z2647⟩,Z3593⟩,⟨⟨Z669,Z5163,Z669,Z669⟩,⟨(R u68 Z1854 68),Z6394,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2783 117),(R (R Z7691 u92 92) u94 94),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4226 u48 48) u112 112),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1039 53),(R (R Z5570 u48 48) u112 112),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u121 Z2123 121),(R (R Z6781 u80 80) u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3012 57)⟩,⟨⟨Z290,Z4582,Z290,Z290⟩,⟨Z1296,(R (R (R Z5820 u48 48) u112 112) u124 124),Z1296,Z1296⟩,⟨(R Z2342 u111 111),(R Z7058 u94 94),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3413⟩,⟨⟨Z526,(R (R (R Z4885 u48 48) u78 78) u112 112),Z526,Z526⟩,⟨(R u65 Z1694 65),Z6170,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2693,(R (R Z7413 u80 80) u94 94),Z2693,Z2693⟩,Z3644⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R (R Z5228 u48 48) u112 112),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u117 Z1907 117),(R Z6469 u88 88),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2833 117),Z3873⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4290,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1090,(R Z5699 u124 124),Z1090,Z1090⟩,⟨Z2173,(R (R Z6829 u92 92) u94 94),Z2173,Z2173⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z345 4),(R (R Z4665 u48 48) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1339 u94 94),(R (R (R Z5850 u48 48) u112 112) u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u47 Z2415 47),(R (R Z7108 u88 88) u94 94),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3472⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4959 u48 48) u91 91) u112 112),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1744,(R Z6246 u88 88),Z1744,Z1744⟩,⟨(R u53 Z2732 53),(R Z7474 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3719⟩,⟨⟨Z877,(R (R Z5356 u48 48) u112 112),Z877,Z877⟩,⟨Z1957,(R Z6526 u92 92),Z1957,Z1957⟩,(R u57 Z2914 57),(R Z3984 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4104,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R (R (R Z5447 u48 48) u91 91) u112 112),Z940,Z940⟩,⟨Z2030,Z6666,Z2030,Z2030⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z176 1),(R (R Z4393 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1153 u31 31),(R Z5758 u124 124),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2223,Z6912,Z2223,Z2223⟩,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R u65 Z422 65),(R Z4754 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1473 u31 31),Z6038,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2600,(R Z7197 u80 80),Z2600,Z2600⟩,Z3563⟩,⟨⟨(R Z649 u78 78),Z5074,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u4 Z1825 4),(R Z6329 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2755 53),(R Z7591 u94 94),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4164 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z987 4),(R (R Z5503 u91 91) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2089 57),Z6740,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2978 121)⟩,⟨⟨Z248,(R Z4530 u103 103),Z248,Z248⟩,⟨(R u57 Z1248 57),(R (R Z5796 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2268 u48 48),(R Z6949 u94 94),(R Z2268 u48 48),(R Z2268 u48 48)⟩,Z3355⟩,⟨⟨Z482,(R (R (R (R Z4806 u48 48) u78 78) u91 91) u112 112),Z482,Z482⟩,⟨(R u96 (R u95 Z1582 95) 96),Z6114,(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,⟨Z2660,(R (R Z7333 u88 88) u94 94),Z2660,Z2660⟩,Z3599⟩,⟨⟨Z707,(R (R Z5174 u48 48) u112 112),Z707,Z707⟩,⟨(R u68 Z1862 68),Z6418,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2787 117),(R Z7746 u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4238,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5665 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2136,(R (R Z6789 u46 46) u80 80),Z2136,Z2136⟩,(R u121 Z3037 121)⟩,⟨⟨Z306,Z4604,Z306,Z306⟩,⟨Z1305,(R (R Z5838 u48 48) u112 112),Z1305,Z1305⟩,⟨(R Z2347 u111 111),(R (R Z7070 u80 80) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3420⟩,⟨⟨(R Z543 u91 91),(R Z4889 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1712,(R Z6190 u92 92),Z1712,Z1712⟩,⟨(R Z2714 u124 124),(R (R Z7428 u80 80) u88 88),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3674⟩,⟨⟨(R (R Z784 u32 32) u48 48),(R (R Z5270 u48 48) u112 112),(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,⟨Z1925,(R (R Z6478 u46 46) u88 88),Z1925,Z1925⟩,(R u117 Z2847 117),Z3877⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4310,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1099,(R Z5715 u103 103),Z1099,Z1099⟩,⟨Z2177,(R Z6842 u94 94),Z2177,Z2177⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z352 4),(R (R Z4672 u48 48) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1349,(R Z5870 u124 124),Z1349,Z1349⟩,⟨(R u47 Z2419 47),(R Z7123 u92 92),(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3495⟩,⟨⟨(R u68 Z587 68),(R Z5011 u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1761,Z6262,Z1761,Z1761⟩,⟨(R u117 Z2738 117),(R (R Z7501 u88 88) u92 92),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3729⟩,⟨⟨Z891,(R (R Z5383 u48 48) u112 112),Z891,Z891⟩,⟨Z1965,(R Z6549 u94 94),Z1965,Z1965⟩,(R u57 Z2920 57),(R Z3995 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4116,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z966,(R Z5471 u91 91),Z966,Z966⟩,⟨(R Z2052 u48 48),Z6713,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z202 65),Z4398,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1174,(R (R Z5770 u48 48) u112 112),Z1174,Z1174⟩,⟨(R Z2237 u111 111),(R Z6922 u94 94),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3319⟩,⟨⟨(R u65 Z430 65),(R Z4768 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1505,(R Z6054 u88 88),Z1505,Z1505⟩,⟨Z2608,(R Z7217 u94 94),Z2608,Z2608⟩,Z3575⟩,⟨⟨Z654,(R (R (R Z5095 u48 48) u91 91) u112 112),Z654,Z654⟩,⟨(R u4 Z1833 4),(R Z6342 u80 80),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2759 53),(R (R Z7635 u88 88) u92 92),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4186,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z5545,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2100 57),(R Z6749 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 Z2982 121)⟩,⟨⟨Z257,(R Z4548 u103 103),Z257,Z257⟩,⟨(R u121 Z1270 121),(R (R Z5801 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2291 u112 112) u124 124),(R (R Z6972 u88 88) u94 94),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,Z3373⟩,⟨⟨(R Z492 u78 78),(R Z4843 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u96 (R u95 Z1589 95) 96),(R Z6130 u94 94),(R u96 (R u95 Z1589 95) 96),(R u96 (R u95 Z1589 95) 96)⟩,⟨Z2665,(R (R Z7358 u46 46) u94 94),Z2665,Z2665⟩,Z3613⟩,⟨⟨(R u47 Z714 47),Z5183,(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1871,(R Z6434 u46 46),Z1871,Z1871⟩,⟨(R u53 Z2808 53),Z7801,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3841⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4250,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5687 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2151,Z6798,Z2151,Z2151⟩,Z3068⟩,⟨⟨(R Z330 u103 103),(R (R Z4651 u48 48) u112 112),(R Z330 u103 103),(R Z330 u103 103)⟩,⟨Z1312,(R (R Z5842 u48 48) u112 112),Z1312,Z1312⟩,⟨Z2391,(R Z7077 u80 80),Z2391,Z2391⟩,Z3427⟩,⟨⟨(R u4 Z548 4),(R (R Z4895 u78 78) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1724,Z6206,Z1724,Z1724⟩,⟨(R Z2718 u124 124),(R (R Z7446 u80 80) u94 94),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3689⟩,⟨⟨(R u65 Z843 65),(R (R Z5292 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1945 u46 46),(R (R Z6496 u92 92) u94 94),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R Z2881 u64 64),Z3881⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4341 u48 48) u91 91) u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1121,(R Z5731 u103 103),Z1121,Z1121⟩,⟨Z2184,(R Z6870 u46 46),Z2184,Z2184⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u68 Z373 68),Z4686,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1396,(R Z5970 u80 80),Z1396,Z1396⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7133 u46 46) u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3503⟩,⟨⟨Z603,(R (R Z5022 u48 48) u112 112),Z603,Z603⟩,⟨Z1770,(R Z6278 u46 46),Z1770,Z1770⟩,⟨(R u117 Z2742 117),(R (R Z7512 u92 92) u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3737⟩,⟨⟨Z899,(R (R Z5398 u48 48) u112 112),Z899,Z899⟩,⟨Z1971,(R Z6562 u94 94),Z1971,Z1971⟩,(R u57 Z2928 57),(R (R (R Z4024 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4126,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,(R (R (R Z5488 u48 48) u91 91) u112 112),Z970,Z970⟩,⟨Z2072,(R Z6719 u88 88),Z2072,Z2072⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z212 65),(R Z4470 u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1189,Z5775,Z1189,Z1189⟩,⟨(R Z2241 u111 111),(R (R Z6934 u80 80) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3327⟩,⟨⟨Z453,(R (R Z4788 u78 78) u103 103),Z453,Z453⟩,⟨Z1509,Z6077,Z1509,Z1509⟩,⟨Z2613,(R Z7251 u94 94),Z2613,Z2613⟩,Z3585⟩,⟨⟨Z660,(R Z5135 u124 124),Z660,Z660⟩,⟨(R u4 Z1838 4),Z6370,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2763 53),(R (R Z7646 u88 88) u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4206,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5566 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u121 Z2115 121),(R Z6764 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z276 u78 78),Z4566,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1282 u91 91),Z5807,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2295,(R (R Z6997 u46 46) u94 94),Z2295,Z2295⟩,Z3382⟩,⟨⟨Z515,(R (R (R Z4869 u48 48) u78 78) u112 112),Z515,Z515⟩,⟨(R u1 Z1668 1),Z6146,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2671,(R (R Z7400 u80 80) u92 92),Z2671,Z2671⟩,Z3633⟩,⟨⟨(R u47 Z723 47),(R (R (R Z5215 u48 48) u91 91) u112 112),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u53 Z1881 53),(R (R Z6454 u88 88) u94 94),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2819 53),Z7835,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4274,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1076,(R (R Z5692 u48 48) u112 112),Z1076,Z1076⟩,⟨Z2160,(R (R Z6818 u88 88) u92 92),Z2160,Z2160⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z335 4),(R (R Z4658 u48 48) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1335 u92 92) u94 94),(R (R Z5846 u48 48) u112 112),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨(R (R Z2400 u78 78) u112 112),Z7089,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,Z3456⟩,⟨⟨(R u4 Z557 4),Z4927,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1735,Z6226,Z1735,Z1735⟩,⟨(R u53 Z2725 53),(R (R Z7451 u80 80) u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3706⟩,⟨⟨(R u65 Z854 65),(R (R Z5297 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1950 u46 46),(R Z6513 u92 92),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u128 Z2896 128),Z3885⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4346 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R (R Z5735 u48 48) u103 103) u112 112) u124 124),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2188,(R Z6891 u94 94),Z2188,Z2188⟩,(R u128 Z3198 128)⟩,⟨⟨(R u1 Z392 1),Z4714,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1409,(R Z5990 u94 94),Z1409,Z1409⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7178 u94 94),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3531⟩,⟨⟨Z638,(R (R Z5036 u48 48) u112 112),Z638,Z638⟩,⟨Z1790,(R Z6298 u80 80),Z1790,Z1790⟩,⟨(R u117 Z2747 117),(R Z7525 u94 94),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3756⟩,⟨⟨Z911,(R (R Z5402 u48 48) u112 112),Z911,Z911⟩,⟨Z1975,(R Z6614 u46 46),Z1975,Z1975⟩,(R u121 Z2932 121),(R Z4042 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4068,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R Z5409 u124 124),Z917,Z917⟩,⟨(R u47 Z1986 47),Z6646,(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z173 68),(R Z4378 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1132,(R (R Z5754 u48 48) u112 112),Z1132,Z1132⟩,⟨(R u47 Z2207 47),(R Z6906 u92 92),(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R u128 (R u95 Z3246 95) 128)⟩,⟨⟨(R u65 Z415 65),Z4732,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1470 u31 31),(R Z6014 u46 46),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2582,(R (R Z7192 u80 80) u94 94),Z2582,Z2582⟩,Z3548⟩,⟨⟨(R Z646 u78 78),(R (R Z5041 u48 48) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1817 u103 103),(R Z6318 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2752 117),(R Z7576 u88 88),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4161 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z982 4),(R (R (R Z5493 u48 48) u91 91) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6736 u88 88),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,(R u57 Z2954 57)⟩,⟨⟨Z225,(R Z4502 u124 124),Z225,Z225⟩,⟨Z1235,(R Z5783 u124 124),Z1235,Z1235⟩,⟨(R Z2264 u48 48),(R Z6941 u80 80),(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3351⟩,⟨⟨Z466,(R Z4794 u78 78),Z466,Z466⟩,⟨Z1520,Z6102,Z1520,Z1520⟩,⟨Z2648,(R Z7301 u80 80),Z2648,Z2648⟩,Z3594⟩,⟨⟨(R Z677 u46 46),(R (R Z5165 u48 48) u112 112),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u68 Z1857 68),(R Z6402 u88 88),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2784 117),(R (R Z7692 u92 92) u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3829⟩⟩,⟨⟨⟨Z88,(R (R Z4227 u48 48) u112 112),Z88,Z88⟩,⟨(R u53 Z1041 53),(R (R Z5571 u48 48) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u121 Z2125 121),(R (R Z6782 u80 80) u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3014 57)⟩,⟨⟨Z301,(R (R Z4593 u48 48) u112 112),Z301,Z301⟩,⟨Z1299,(R (R Z5821 u48 48) u112 112),Z1299,Z1299⟩,⟨(R Z2344 u111 111),Z7062,(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3415⟩,⟨⟨Z532,(R (R (R (R Z4886 u48 48) u78 78) u112 112) u124 124),Z532,Z532⟩,⟨(R u65 Z1698 65),Z6172,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2695,(R Z7417 u80 80),Z2695,Z2695⟩,Z3645⟩,⟨⟨(R Z779 u32 32),(R (R Z5251 u48 48) u112 112),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u117 Z1914 117),(R Z6470 u88 88),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2836 117),Z3874⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4298,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1093,(R Z5708 u103 103),Z1093,Z1093⟩,⟨Z2174,(R Z6831 u92 92),Z2174,Z2174⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z4666 u48 48) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R (R Z5851 u48 48) u112 112) u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u47 Z2416 47),(R Z7112 u88 88),(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3475⟩,⟨⟨(R u4 Z566 4),(R (R Z4972 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1749,(R Z6250 u92 92),Z1749,Z1749⟩,⟨(R u53 Z2735 53),(R (R Z7475 u46 46) u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3725⟩,⟨⟨Z882,(R (R (R Z5366 u48 48) u103 103) u112 112),Z882,Z882⟩,⟨Z1959,(R Z6538 u94 94),Z1959,Z1959⟩,(R u57 Z2916 57),(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4106,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z941,(R (R (R (R Z5457 u48 48) u91 91) u103 103) u112 112),Z941,Z941⟩,⟨Z2033,(R Z6674 u46 46),Z2033,Z2033⟩,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z180 1),(R (R Z4394 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u95 Z1166 95),(R (R Z5761 u48 48) u112 112),(R u95 Z1166 95),(R u95 Z1166 95)⟩,⟨Z2224,(R Z6913 u46 46),Z2224,Z2224⟩,(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R u65 Z424 65),(R Z4756 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u95 Z1484 95),(R Z6042 u80 80),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2601,(R (R Z7198 u46 46) u80 80),Z2601,Z2601⟩,Z3566⟩,⟨⟨(R Z650 u78 78),Z5079,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u4 Z1827 4),(R Z6330 u80 80),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2756 53),(R Z7592 u94 94),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4166,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z989 4),(R (R Z5525 u48 48) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2093 57),Z6742,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2979 121)⟩,⟨⟨Z249,(R Z4538 u103 103),Z249,Z249⟩,⟨(R u57 Z1250 57),(R (R Z5797 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2270,Z6953,Z2270,Z2270⟩,Z3357⟩,⟨⟨(R Z487 u78 78),(R (R (R Z4819 u48 48) u78 78) u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u95 Z1583 95) 96),Z6118,(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,⟨Z2661,(R (R Z7343 u92 92) u94 94),Z2661,Z2661⟩,Z3601⟩,⟨⟨(R u47 Z709 47),(R (R (R Z5175 u48 48) u112 112) u124 124),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u68 Z1863 68),Z6422,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2788 117),(R (R Z7750 u46 46) u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4242 u124 124),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1058 117),(R (R Z5673 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2138,(R Z6791 u80 80),Z2138,Z2138⟩,(R u121 Z3039 121)⟩,⟨⟨Z321,(R (R Z4622 u48 48) u112 112),Z321,Z321⟩,⟨Z1308,(R (R Z5839 u48 48) u112 112),Z1308,Z1308⟩,⟨Z2379,(R (R Z7071 u80 80) u92 92),Z2379,Z2379⟩,Z3422⟩,⟨⟨(R Z544 u91 91),(R Z4890 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1718,(R Z6194 u94 94),Z1718,Z1718⟩,⟨Z2715,(R (R (R Z7434 u80 80) u92 92) u94 94),Z2715,Z2715⟩,Z3675⟩,⟨⟨(R u1 Z814 1),Z5271,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,(R Z6486 u88 88),Z1928,Z1928⟩,Z2859,Z3878⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4314 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1100,(R (R (R Z5718 u48 48) u103 103) u112 112),Z1100,Z1100⟩,⟨Z2180,(R Z6843 u94 94),Z2180,Z2180⟩,Z3158⟩,⟨⟨(R u4 Z353 4),Z4674,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1363 u31 31),Z5923,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u47 Z2420 47),(R Z7129 u94 94),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3496⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z5014 u48 48) u112 112),(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1762,Z6270,Z1762,Z1762⟩,⟨(R u117 Z2739 117),(R (R Z7502 u88 88) u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3732⟩,⟨⟨Z892,Z5388,Z892,Z892⟩,⟨Z1966,(R Z6550 u94 94),Z1966,Z1966⟩,(R u57 Z2922 57),(R (R (R Z4021 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4118,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u91 91),(R (R (R Z5474 u48 48) u91 91) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2055 u48 48),Z6714,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z2946⟩,⟨⟨(R u65 Z206 65),Z4406,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u95 Z1175 95),(R (R (R Z5771 u48 48) u112 112) u124 124),(R u95 Z1175 95),(R u95 Z1175 95)⟩,⟨(R Z2238 u111 111),(R Z6928 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3321⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4777 u48 48) u78 78) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1506,(R Z6062 u94 94),Z1506,Z1506⟩,⟨Z2609,Z7220,Z2609,Z2609⟩,Z3579⟩,⟨⟨Z655,(R (R Z5108 u48 48) u112 112),Z655,Z655⟩,⟨(R u4 Z1834 4),(R Z6354 u88 88),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2760 53),(R (R Z7641 u88 88) u92 92),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4190,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z5549,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2102 57),Z6751,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z2998 u124 124)⟩,⟨⟨Z264,(R (R Z4561 u48 48) u112 112),Z264,Z264⟩,⟨(R u121 Z1271 121),Z5802,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2292 u124 124),(R Z6976 u88 88),(R Z2292 u124 124),(R Z2292 u124 124)⟩,Z3375⟩,⟨⟨Z493,(R (R (R (R Z4852 u48 48) u78 78) u103 103) u112 112),Z493,Z493⟩,⟨(R u95 Z1595 95),(R Z6132 u94 94),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨Z2666,Z7381,Z2666,Z2666⟩,Z3620⟩,⟨⟨Z716,(R Z5184 u124 124),Z716,Z716⟩,⟨(R u53 Z1874 53),Z6442,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2809 53),Z7803,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4254 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5689 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2152,Z6800,Z2152,Z2152⟩,Z3072⟩,⟨⟨(R Z332 u103 103),(R (R Z4652 u48 48) u112 112),(R Z332 u103 103),(R Z332 u103 103)⟩,⟨Z1313,(R (R Z5843 u48 48) u112 112),Z1313,Z1313⟩,⟨(R (R Z2396 u78 78) u112 112),(R (R Z7078 u46 46) u80 80),(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,Z3428⟩,⟨⟨(R u4 Z551 4),(R (R Z4898 u78 78) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1726,Z6213,Z1726,Z1726⟩,⟨(R u53 Z2721 53),(R (R Z7447 u80 80) u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3691⟩,⟨⟨(R u65 Z845 65),(R (R Z5294 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1946 u46 46),(R Z6502 u92 92),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R Z2883 u64 64),Z3882⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4342 u48 48) u91 91) u112 112),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R (R Z5732 u48 48) u103 103) u112 112),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2185,Z6884,Z2185,Z2185⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z4690,(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨Z1398,Z5974,Z1398,Z1398⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7135 u94 94),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3505⟩,⟨⟨Z609,Z5028,Z609,Z609⟩,⟨Z1787,(R Z6280 u46 46),Z1787,Z1787⟩,⟨(R u117 Z2743 117),(R Z7514 u92 92),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3738⟩,⟨⟨Z901,(R (R Z5399 u48 48) u112 112),Z901,Z901⟩,⟨Z1972,Z6602,Z1972,Z1972⟩,(R u57 Z2929 57),(R Z4026 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4130 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z973 4),(R (R (R Z5489 u48 48) u91 91) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6721 u94 94),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z213 65),Z4474,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1192,(R Z5776 u124 124),Z1192,Z1192⟩,⟨Z2242,(R (R Z6935 u80 80) u92 92),Z2242,Z2242⟩,Z3331⟩,⟨⟨Z459,(R Z4789 u78 78),Z459,Z459⟩,⟨Z1510,Z6078,Z1510,Z1510⟩,⟨Z2623,(R Z7252 u94 94),Z2623,Z2623⟩,Z3586⟩,⟨⟨Z663,(R (R (R Z5141 u48 48) u103 103) u112 112),Z663,Z663⟩,⟨(R u68 Z1848 68),Z6377,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2780 117),(R (R Z7647 u88 88) u94 94),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4210 u103 103),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z5567 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2117 121),(R Z6769 u94 94),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3002 57)⟩,⟨⟨Z277,Z4570,Z277,Z277⟩,⟨Z1288,(R Z5808 u124 124),Z1288,Z1288⟩,⟨(R Z2320 u46 46),(R Z7038 u80 80),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3385⟩,⟨⟨Z517,(R (R (R Z4876 u48 48) u78 78) u112 112),Z517,Z517⟩,⟨Z1680,Z6150,Z1680,Z1680⟩,⟨Z2677,(R (R Z7401 u80 80) u94 94),Z2677,Z2677⟩,Z3637⟩,⟨⟨Z742,(R Z5218 u91 91),Z742,Z742⟩,⟨(R u53 Z1885 53),(R (R Z6455 u88 88) u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2820 53),Z3861⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4282,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1082,Z5693,Z1082,Z1082⟩,⟨(R Z2161 u46 46),(R (R Z6819 u88 88) u94 94),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z339 4),(R (R Z4659 u48 48) u112 112),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5847 u48 48) u112 112) u124 124),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u47 Z2412 47),(R Z7091 u46 46),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3469⟩,⟨⟨(R u4 Z560 4),(R (R Z4930 u48 48) u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1736,(R Z6234 u80 80),Z1736,Z1736⟩,⟨(R u53 Z2726 53),(R Z7461 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3707⟩,⟨⟨Z859,(R (R (R Z5320 u48 48) u91 91) u112 112),Z859,Z859⟩,⟨Z1951,(R Z6514 u92 92),Z1951,Z1951⟩,(R u128 Z2899 128),Z3886⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4354 u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1127 u94 94),(R (R (R Z5736 u48 48) u103 103) u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2189,Z6901,Z2189,Z2189⟩,(R Z3209 u94 94)⟩,⟨⟨(R u1 Z395 1),Z4718,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1415 u32 32),(R Z5992 u94 94),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7184 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3536⟩,⟨⟨Z640,(R (R Z5037 u48 48) u112 112),Z640,Z640⟩,⟨Z1805,(R (R Z6302 u80 80) u88 88),Z1805,Z1805⟩,⟨(R u117 Z2748 117),(R (R Z7527 u46 46) u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3763⟩,⟨⟨Z913,Z5403,Z913,Z913⟩,⟨Z1976,Z6622,Z1976,Z1976⟩,(R u121 Z2933 121),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4092,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z935,(R Z5412 u124 124),Z935,Z935⟩,⟨(R u47 Z1995 47),Z6654,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z174 68),Z4382,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,Z5755,Z1135,Z1135⟩,⟨Z2213,(R Z6907 u94 94),Z2213,Z2213⟩,(R u128 Z3292 128)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4744 u48 48) u78 78) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1471 u31 31),Z6022,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2585,(R Z7194 u80 80),Z2585,Z2585⟩,Z3550⟩,⟨⟨(R Z647 u78 78),Z5053,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1818,(R Z6322 u80 80),Z1818,Z1818⟩,⟨Z2753,(R (R Z7578 u92 92) u94 94),Z2753,Z2753⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4162 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z984 4),(R (R Z5496 u91 91) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2082 u112 112),(R Z6737 u92 92),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u57 Z2955 57)⟩,⟨⟨Z228,(R (R (R Z4526 u48 48) u103 103) u112 112),Z228,Z228⟩,⟨(R u57 Z1239 57),(R (R Z5789 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2266,(R (R Z6942 u46 46) u80 80),Z2266,Z2266⟩,Z3352⟩,⟨⟨Z469,(R (R Z4796 u78 78) u124 124),Z469,Z469⟩,⟨(R Z1526 u32 32),Z6106,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2649,(R (R Z7303 u46 46) u80 80),Z2649,Z2649⟩,Z3595⟩,⟨⟨Z705,(R (R Z5172 u48 48) u112 112),Z705,Z705⟩,⟨(R u68 Z1859 68),(R Z6410 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2785 117),(R (R (R Z7693 u46 46) u92 92) u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4230,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z5656 u48 48) u103 103) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u121 Z2126 121),(R (R Z6783 u80 80) u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3015 57)⟩,⟨⟨Z302,(R (R Z4594 u48 48) u112 112),Z302,Z302⟩,⟨Z1300,(R (R Z5822 u48 48) u112 112),Z1300,Z1300⟩,⟨(R Z2345 u111 111),(R Z7064 u46 46),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3417⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4887 u48 48) u78 78) u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u65 Z1700 65),(R Z6174 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2699,(R (R (R Z7423 u80 80) u88 88) u92 92),Z2699,Z2699⟩,Z3647⟩,⟨⟨(R Z780 u48 48),(R Z5258 u103 103),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u117 Z1917 117),(R Z6471 u88 88),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2843 117),Z3875⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4302 u124 124),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1095,(R (R (R Z5710 u48 48) u103 103) u112 112),Z1095,Z1095⟩,⟨Z2175,(R Z6833 u92 92),Z2175,Z2175⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u4 Z347 4),(R (R Z4667 u48 48) u112 112),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1343,(R (R Z5852 u48 48) u112 112),Z1343,Z1343⟩,⟨(R u47 Z2417 47),(R (R Z7118 u92 92) u94 94),(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3489⟩,⟨⟨(R u68 Z574 68),Z5001,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1755,(R Z6254 u94 94),Z1755,Z1755⟩,⟨(R u53 Z2736 53),(R Z7477 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3726⟩,⟨⟨Z885,Z5373,Z885,Z885⟩,⟨Z1961,(R Z6542 u94 94),Z1961,Z1961⟩,(R u57 Z2917 57),(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4108,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z942,(R (R (R Z5466 u48 48) u91 91) u112 112),Z942,Z942⟩,⟨Z2042,Z6682,Z2042,Z2042⟩,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z182 1),(R (R Z4395 u48 48) u112 112),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u95 Z1169 95),(R (R Z5768 u48 48) u112 112),(R u95 Z1169 95),(R u95 Z1169 95)⟩,⟨Z2225,Z6915,Z2225,Z2225⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4761 u48 48) u78 78) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u95 Z1487 95),Z6046,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2602,(R Z7200 u80 80),Z2602,Z2602⟩,Z3568⟩,⟨⟨Z651,(R (R Z5081 u48 48) u112 112),Z651,Z651⟩,⟨(R u4 Z1828 4),(R (R Z6334 u46 46) u80 80),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2757 53),(R (R Z7593 u46 46) u94 94),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4174,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z990 4),(R (R (R Z5535 u48 48) u103 103) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u57 Z2095 57),(R Z6744 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2980 121)⟩,⟨⟨Z250,(R (R Z4542 u103 103) u124 124),Z250,Z250⟩,⟨(R u57 Z1254 57),(R (R Z5798 u48 48) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2272,(R Z6961 u94 94),Z2272,Z2272⟩,Z3359⟩,⟨⟨(R Z488 u78 78),(R Z4824 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u96 (R u95 Z1587 95) 96),(R Z6122 u88 88),(R u96 (R u95 Z1587 95) 96),(R u96 (R u95 Z1587 95) 96)⟩,⟨Z2662,(R Z7356 u94 94),Z2662,Z2662⟩,Z3602⟩,⟨⟨Z710,(R (R Z5176 u48 48) u112 112),Z710,Z710⟩,⟨(R u68 Z1864 68),Z6425,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2789 117),(R (R Z7755 u46 46) u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4246,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5680 u48 48) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2140,(R Z6795 u92 92),Z2140,Z2140⟩,(R (R Z3050 u91 91) u124 124)⟩,⟨⟨Z328,(R Z4638 u124 124),Z328,Z328⟩,⟨Z1310,(R (R (R Z5840 u48 48) u112 112) u124 124),Z1310,Z1310⟩,⟨Z2380,(R (R Z7072 u80 80) u94 94),Z2380,Z2380⟩,Z3424⟩,⟨⟨(R Z545 u91 91),(R (R Z4891 u78 78) u124 124),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1720,(R Z6196 u94 94),Z1720,Z1720⟩,⟨(R Z2716 u124 124),(R (R Z7439 u80 80) u92 92),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3677⟩,⟨⟨(R u1 Z819 1),(R (R Z5278 u48 48) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1931,(R (R Z6493 u92 92) u94 94),Z1931,Z1931⟩,Z2878,Z3879⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4326 u91 91) u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,(R Z5724 u103 103),Z1101,Z1101⟩,⟨Z2181,(R (R Z6844 u46 46) u94 94),Z2181,Z2181⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u68 Z361 68),Z4678,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1364 u31 31),Z5958,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u47 Z2421 47),(R Z7131 u94 94),(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3498⟩,⟨⟨Z599,Z5015,Z599,Z599⟩,⟨Z1763,Z6273,Z1763,Z1763⟩,⟨(R u117 Z2740 117),(R Z7506 u88 88),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3733⟩,⟨⟨Z895,(R (R Z5390 u48 48) u112 112),Z895,Z895⟩,⟨Z1968,(R (R Z6554 u46 46) u94 94),Z1968,Z1968⟩,(R u57 Z2926 57),(R (R (R Z4022 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4120,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z968 u91 91),(R Z5476 u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z2056 u48 48),(R Z6716 u80 80),(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z207 65),Z4414,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1178 u88 88),(R (R Z5772 u48 48) u112 112),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2239,Z6930,Z2239,Z2239⟩,Z3323⟩,⟨⟨Z436,(R Z4785 u78 78),Z436,Z436⟩,⟨Z1507,Z6070,Z1507,Z1507⟩,⟨Z2610,Z7225,Z2610,Z2610⟩,Z3582⟩,⟨⟨Z657,Z5113,Z657,Z657⟩,⟨(R u4 Z1836 4),(R Z6358 u92 92),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2761 53),(R (R Z7644 u88 88) u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3805⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4194 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z5552 u48 48) u112 112),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2105,(R Z6752 u88 88),Z2105,Z2105⟩,Z2999⟩,⟨⟨Z270,(R (R Z4562 u48 48) u112 112),Z270,Z270⟩,⟨(R u121 Z1279 121),Z5803,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6995 u94 94),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3376⟩,⟨⟨Z512,(R (R (R Z4861 u48 48) u78 78) u112 112),Z512,Z512⟩,⟨(R u95 (R Z1605 u91 91) 95),Z6138,(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,⟨Z2667,Z7386,Z2667,Z2667⟩,Z3625⟩,⟨⟨(R u47 Z718 47),(R (R Z5201 u48 48) u112 112),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R u53 Z1877 53),(R (R Z6450 u88 88) u92 92),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2810 53),Z7806,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z143 4),Z4266,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5690 u48 48) u112 112) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2157 u46 46),(R Z6806 u88 88),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z333 u103 103),(R (R Z4655 u48 48) u112 112),(R Z333 u103 103),(R Z333 u103 103)⟩,⟨Z1322,(R (R (R Z5844 u48 48) u112 112) u124 124),Z1322,Z1322⟩,⟨(R (R Z2397 u78 78) u112 112),(R Z7080 u80 80),(R (R Z2397 u78 78) u112 112),(R (R Z2397 u78 78) u112 112)⟩,Z3430⟩,⟨⟨(R u4 Z554 4),(R Z4900 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1729,Z6214,Z1729,Z1729⟩,⟨(R u53 Z2722 53),(R (R Z7448 u80 80) u94 94),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3692⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5295 u48 48) u112 112) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1948 u46 46),(R Z6506 u92 92),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u128 Z2890 128),Z3883⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4343 u48 48) u91 91) u112 112),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1124 u88 88) u94 94),(R (R (R Z5733 u48 48) u103 103) u112 112),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2186,Z6885,Z2186,Z2186⟩,(R Z3183 u46 46)⟩,⟨⟨Z387,Z4694,Z387,Z387⟩,⟨Z1403,(R Z5982 u88 88),Z1403,Z1403⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7145,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3527⟩,⟨⟨Z615,(R (R Z5029 u48 48) u112 112),Z615,Z615⟩,⟨Z1788,Z6286,Z1788,Z1788⟩,⟨(R u117 Z2744 117),(R Z7516 u92 92),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3739⟩,⟨⟨Z905,(R (R (R Z5400 u48 48) u112 112) u124 124),Z905,Z905⟩,⟨Z1973,Z6606,Z1973,Z1973⟩,(R u121 Z2930 121),(R Z4031 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4134,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z976 4),(R (R (R Z5490 u48 48) u91 91) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6732,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z214 65),(R (R Z4486 u48 48) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1203 u32 32),Z5777,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2245,(R (R Z6936 u80 80) u94 94),Z2245,Z2245⟩,Z3333⟩,⟨⟨Z461,(R Z4791 u78 78),Z461,Z461⟩,⟨Z1517,Z6082,Z1517,Z1517⟩,⟨Z2635,(R (R Z7253 u46 46) u94 94),Z2635,Z2635⟩,Z3589⟩,⟨⟨Z664,(R (R Z5150 u48 48) u112 112),Z664,Z664⟩,⟨(R u68 Z1851 68),Z6378,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2781 117),(R (R (R Z7648 u46 46) u88 88) u94 94),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4214,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1036 53),(R (R Z5568 u48 48) u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 Z2119 121),Z6773,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3003 57)⟩,⟨⟨(R Z279 u78 78),Z4574,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1290,(R (R Z5817 u48 48) u112 112),Z1290,Z1290⟩,⟨Z2328,(R Z7042 u92 92),Z2328,Z2328⟩,Z3390⟩,⟨⟨Z520,(R (R (R Z4883 u48 48) u78 78) u112 112),Z520,Z520⟩,⟨(R u65 Z1689 65),(R Z6154 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2680,(R (R Z7411 u80 80) u88 88),Z2680,Z2680⟩,Z3641⟩,⟨⟨(R u95 Z743 95),(R Z5224 u103 103),(R u95 Z743 95),(R u95 Z743 95)⟩,⟨(R u117 Z1903 117),(R (R Z6456 u88 88) u94 94),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2821 53),Z3866⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4286 u48 48) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1087,Z5694,Z1087,Z1087⟩,⟨(R Z2162 u46 46),(R Z6823 u88 88),(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z4660 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5848 u48 48) u112 112),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u47 Z2413 47),Z7093,(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3470⟩,⟨⟨(R u4 Z561 4),(R (R Z4945 u48 48) u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1738,(R Z6236 u80 80),Z1738,Z1738⟩,⟨(R u53 Z2729 53),(R Z7466 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3710⟩,⟨⟨Z864,(R (R Z5333 u48 48) u112 112),Z864,Z864⟩,⟨Z1952,(R Z6515 u92 92),Z1952,Z1952⟩,(R u128 Z2902 128),(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4362 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R (R Z5737 u48 48) u103 103) u112 112),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u47 Z2194 47),(R Z6902 u80 80),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3211⟩,⟨⟨(R u1 Z396 1),(R Z4722 u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1420 u32 32),Z5998,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2560,(R Z7189 u80 80),Z2560,Z2560⟩,Z3540⟩,⟨⟨Z641,(R (R Z5038 u48 48) u112 112),Z641,Z641⟩,⟨(R Z1813 u103 103),(R (R Z6306 u80 80) u92 92),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2749 117),Z7544,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3775⟩,⟨⟨Z914,Z5404,Z914,Z914⟩,⟨(R u47 Z1979 47),Z6630,(R u47 Z1979 47),(R u47 Z1979 47)⟩,(R u121 Z2934 121),Z4056⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25497 ok25497)
