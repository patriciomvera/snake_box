import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36581 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 6936804518712649908250) (lf 90117)) (node (lf 123705863954577) (lf 113258623828046) (lf 123705863954577) (lf 123705863954577)) (node (lf 105015844126878) (lf 1008905279020384308) (lf 105015844126878) (lf 105015844126878)) (node (lf 13208400242012188368934) (lf 1135024762163740756) (lf 13208400242012188368934) (lf 13208400242012188368934))) (node (node (lf 1812062219) (lf 3490135) (lf 127554355527716) (lf 1812062219)) (node (lf 12416589993) (lf 102260219002908) (lf 12416589993) (lf 12416589993)) (node (lf 15638077641) (lf 15435874358) (lf 15638077641) (lf 15638077641)) (node (lf 16175177957) (lf 5903624713299868942348) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422740499) (lf 3441023) (lf 127556100358206) (lf 3422740499)) (node (lf 8781442908838841073806) (lf 86867056181278) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843418185) (lf 7896134307331279798330) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023635) (lf 82472901722126) (lf 2023635) (lf 2023635))) (node (node (lf 50031738724379) (lf 1035926879268028468) (lf 50031738724379) (lf 50031738724379)) (node (lf 30239992635415) (lf 963865983540707374) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 139652339056726) (lf 66526426882133) (lf 66526426882133)) (node (lf 1711436585663037500) (lf 7674674278363839266836) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1204363) (lf 3522869) (lf 127553684439066) (lf 1204363)) (node (lf 801734203301724323) (lf 1080981567239487574) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 46734412161093) (lf 139650057355316) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 1144052852273938516) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9887797112474236461060) (lf 3391845) (lf 114360350015526) (lf 9887797112474236461060)) (node (lf 12550758563) (lf 16912449564) (lf 12550758563) (lf 12550758563)) (node (lf 927853687049044106) (lf 6040485942) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449927759) (lf 6936669403027247153164) (lf 7449927759) (lf 7449927759))) (node (node (lf 83417800140907063963435012) (lf 113258757996572) (lf 118760544075846) (lf 83417800140907063963435012)) (node (lf 1080961229026295952) (lf 125354929586206) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178579145) (lf 9371909862027747311674) (lf 132505178579145) (lf 132505178579145)) (node (lf 16712114405) (lf 7674638246268285353998) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537051025429) (lf 12482723845) (lf 33537051025429) (lf 33537051025429)) (node (lf 136351858458776) (lf 11677679662) (lf 136351858458776) (lf 136351858458776)) (node (lf 136904298930377) (lf 136354743648356) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204243271870) (lf 118757188632596) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 122887) (lf 3350935) (lf 7674674284960909033504) (lf 122887)) (node (lf 1368103) (lf 1008893184392282140) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 1144013269855010868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388457) (lf 9372062999808240975958) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 6420178585566483398790) (lf 3285391) (lf 1441840) (lf 6420178585566483398790)) (node (lf 846773498378748044) (lf 126450682986524) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14027432077) (lf 139646433181750) (lf 14027432077) (lf 14027432077)) (node (lf 1974385) (lf 7010510422517748121612) (lf 1974385) (lf 1974385))) (node (node (lf 118208171548823) (lf 10603446277) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482805) (lf 1116979577060229150) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 123158993305676) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 127552879132686) (lf 7986667575) (lf 7986667575))) (node (node (lf 17044242358287) (lf 688135) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015911276699) (lf 8855364992568851546158) (lf 105015911276699) (lf 105015911276699)) (node (lf 2064608) (lf 1080976068271882316) (lf 2064608) (lf 2064608)) (node (lf 3244301) (lf 7305658333195195957270) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646727) (lf 3490127) (lf 118757993938976) (lf 1646727)) (node (lf 3288670247) (lf 1144013269854748700) (lf 3288670247) (lf 3288670247)) (node (lf 5973286983) (lf 12482723894) (lf 5973286983) (lf 5973286983)) (node (lf 614443) (lf 9372026976508780085344) (lf 614443) (lf 614443))) (node (node (lf 9731956877) (lf 3424633) (lf 127555697705016) (lf 9731956877)) (node (lf 91277957943850287122169870) (lf 1144039658134208540) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858267791) (lf 117660227125306) (lf 114912858267791) (lf 114912858267791)) (node (lf 1085498367919587536) (lf 8560172032700990390284) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5972959257) (lf 1035923580733145134) (lf 5972959257) (lf 5972959257)) (node (lf 103916265447573) (lf 8855473070163815612446) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788950) (lf 14362001492) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905775456441) (lf 6936696429023057936404) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 720663361889681550) (lf 16107217008) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 138551150198964) (lf 1116988373153300526) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731139018789) (lf 1008919572671840334) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326231) (lf 114359276273686) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286731) (lf 3408175) (lf 103364428267546) (lf 286731)) (node (lf 123156108132496) (lf 1035941172919189582) (lf 123156108132496) (lf 123156108132496)) (node (lf 139650795946142) (lf 9371783757939645825076) (lf 139650795946142) (lf 139650795946142)) (node (lf 131407143297191) (lf 131948912263252) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624254603) (lf 3359067) (lf 7010591501604692099110) (lf 13624254603)) (node (lf 3154468899) (lf 1135009369000722460) (lf 3154468899) (lf 3154468899)) (node (lf 5302231115) (lf 17046683702) (lf 5302231115) (lf 5302231115)) (node (lf 16980484325) (lf 6936642381429482881036) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161191059) (lf 98964972404743) (lf 108864805060676) (lf 14161191059)) (node (lf 1450033) (lf 1144001175226859550) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 9371873833230728282170) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007157) (lf 7010456380421731205134) (lf 2007157) (lf 2007157))) (node (node (lf 102815008776339) (lf 1144013270325116980) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104730988573316399126) (lf 1116988373153005614) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769429) (lf 16107044954) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104597409980) (lf 103364025614356) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1597587) (lf 3522871) (lf 6789140497428692369440) (lf 1597587)) (node (lf 10773348921001831055364) (lf 1080990363332509798) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 97926090784102505085681668) (lf 927840484922605620) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66528037642281) (lf 1135024762163773526) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1171471) (lf 3359079) (lf 101166881374256) (lf 1171471)) (node (lf 11879669901) (lf 1117004865827602460) (lf 11879669901) (lf 11879669901)) (node (lf 12249124497688531386436) (lf 139646433132598) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449731119) (lf 84671790792716) (lf 7449731119) (lf 7449731119))) (node (node (lf 83572884127876) (lf 9060433948) (lf 118761215164496) (lf 83572884127876)) (node (lf 3959873587) (lf 138549069316126) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353737) (lf 1135009369000984634) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443547829) (lf 101164599672846) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477261) (lf 918836583665713157) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 131953073193006) (lf 1531963) (lf 1531963)) (node (lf 1117015867454570648) (lf 136354877866086) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3482023) (lf 5903651740395191353366) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1171591) (lf 3342661) (lf 103364830920736) (lf 1171591)) (node (lf 88859811084653856798556166) (lf 1134993975837704220) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151171) (lf 1008905279020679220) (lf 118211393151171) (lf 118211393151171)) (node (lf 136905372803241) (lf 1135030259721961562) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7600842271574514024582) (lf 3457393) (lf 7969840217733447778360) (lf 7600842271574514024582)) (node (lf 1062952877562298508) (lf 139646433132572) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 15906480269) (lf 1117018059967332406) (lf 15906480269) (lf 15906480269)) (node (lf 13577312605488510992464) (lf 96766418878476) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963853893275631750) (lf 1080950781048127518) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 29140480991253) (lf 8855401012569777553438) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 138552156323916) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 82473304375316) (lf 17114783975) (lf 17114783975))) (node (node (lf 10551816850933027127318) (lf 14362402902) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 855787295844155546) (lf 95663552102446) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1843297) (lf 9372062994310682837068) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 6936804516513626652694) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646725) (lf 3293521) (lf 6789149506826970382372) (lf 1646725)) (node (lf 3825541157) (lf 113254932594716) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 963872580610506806) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 9372026979807314968678) (lf 1941675) (lf 1941675))) (node (node (lf 10805715085) (lf 3187075) (lf 114361826410556) (lf 10805715085)) (node (lf 97318524510351) (lf 1144040757645852700) (lf 97318524510351) (lf 97318524510351)) (node (lf 1071971074416656582) (lf 126456320278586) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1085498367650955440) (lf 118756651761676) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12416393367) (lf 1144009971319816197) (lf 12416393367) (lf 12416393367)) (node (lf 103915996881045) (lf 9298239963929923944478) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 15435874388) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641107641) (lf 87970862596116) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 855771350710796430) (lf 16912449541) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823216705591) (lf 9150611976940543574062) (lf 69823216705591) (lf 69823216705591)) (node (lf 13134604257418382180388) (lf 1135020364117262414) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3490077) (lf 127553416003606) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 107762474844186) (lf 1138821)) (node (lf 2617548835) (lf 117656670355540) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 117659824472116) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720617126) (lf 1080987063388209236) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11476885643) (lf 3490139) (lf 7231979452087373643814) (lf 11476885643)) (node (lf 3959775243) (lf 688156) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 963883575726948406) (lf 6107553867) (lf 6107553867)) (node (lf 2072813) (lf 8559955859918876213260) (lf 2072813) (lf 2072813))) (node (node (lf 12013756563) (lf 95666437472284) (lf 8560226106682844512324) (lf 12013756563)) (node (lf 1369155862660448272) (lf 9297996769550045495326) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 132505178595533) (lf 1080966172667183162) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121131061) (lf 7010483402019495477262) (lf 8121131061) (lf 8121131061))) (node (node (lf 102265185853586) (lf 442375) (lf 102265185853586) (lf 102265185853586)) (node (lf 11511025036863824265240) (lf 837765193840148526) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103971162662587912732344344) (lf 125359358771296) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 210015244697662) (lf 104463537258516) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 106501) (lf 3277113) (lf 7305658338692754096160) (lf 106501)) (node (lf 12148056227) (lf 783713199668314140) (lf 12148056227) (lf 12148056227)) (node (lf 918844288368394372) (lf 9298086853637220974644) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 136904835916005) (lf 9298167937122211463254) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81605370651179753903570950) (lf 3506535) (lf 7674728336952530599984) (lf 81605370651179753903570950)) (node (lf 12685025445) (lf 113255738097692) (lf 12685025445) (lf 12685025445)) (node (lf 12249124497688531337228) (lf 1080981565829988406) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175194287) (lf 6789122472035066576908) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237015) (lf 131950321729564) (lf 127557845188696) (lf 1237015)) (node (lf 3959840787) (lf 8265069173412979130398) (lf 3959840787) (lf 3959840787)) (node (lf 8855378520966094717072) (lf 9371972912422530613306) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121147495) (lf 8560172033800502018062) (lf 8121147495) (lf 8121147495))) (node (node (lf 10478020865789331144716) (lf 1144016568860000314) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11584825526706189451290) (lf 918829987132964910) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 190221619183690) (lf 138554572243056) (lf 190221619183690) (lf 190221619183690)) (node (lf 3178761) (lf 6051252714582900473878) (lf 3178761) (lf 3178761)))) (node (node (node (lf 204817) (lf 3342663) (lf 104464342564896) (lf 204817)) (node (lf 127005338427555) (lf 927837185984806940) (lf 127005338427555) (lf 127005338427555)) (node (lf 7896134315035445444742) (lf 9298167918430513791028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150634525732254580904) (lf 1144040757645852762) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 3288473615) (lf 3391859) (lf 104465953177656) (lf 3288473615)) (node (lf 26941189349391) (lf 1135024762163740700) (lf 26941189349391) (lf 26941189349391)) (node (lf 43435743043599) (lf 1117024657037197366) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577312604388730732592) (lf 101164465455116) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1677910037) (lf 11677319173) (lf 1677910037) (lf 1677910037)) (node (lf 33538661720085) (lf 1035914782559649822) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308434414017740820) (lf 13825163342) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 66528440164409) (lf 6789095454835348815892) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 105014166282395) (lf 15033171973) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504349) (lf 1144009971320127534) (lf 33539064504349) (lf 33539064504349)) (node (lf 193520556703776) (lf 1117005965339295822) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227925) (lf 101165136543766) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1384601) (lf 3424597) (lf 101166076067876) (lf 1384601)) (node (lf 7046897705) (lf 125351036895260) (lf 7046897705) (lf 7046897705)) (node (lf 13490512069) (lf 1135009369000722486) (lf 13490512069) (lf 13490512069)) (node (lf 130857723052202) (lf 5903597691702104670220) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 14027071633) (lf 3416479) (lf 127555966140476) (lf 14027071633)) (node (lf 131403519221903) (lf 1144052852273938460) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074416623758) (lf 139650460008506) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 958515) (lf 7010429358823966933006) (lf 958515) (lf 958515))) (node (node (lf 14563877013) (lf 12080685108) (lf 14563877013) (lf 14563877013)) (node (lf 9002839869819446395028) (lf 9372080983420424912926) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108004270019068102) (lf 17046683732) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1121531563521802424) (lf 7674584206371291693076) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 53328528793625) (lf 17046683653) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638307647519) (lf 9371981913024715604014) (lf 34638307647519) (lf 34638307647519)) (node (lf 1099008067021611204) (lf 9298194954321929224270) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178785) (lf 7010483408616565243930) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 108861986488346) (lf 1138823)) (node (lf 11476967587) (lf 136348368306260) (lf 11476967587) (lf 11476967587)) (node (lf 945866985711370435) (lf 126455917625396) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 66528037642343) (lf 1144040757645852756) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42333143965709) (lf 3408225) (lf 8560172046994641551398) (lf 42333143965709)) (node (lf 1400971) (lf 15301640220) (lf 1400971) (lf 1400971)) (node (lf 13758980291) (lf 1117005965339246646) (lf 13758980291) (lf 13758980291)) (node (lf 8523751535) (lf 82472767504396) (lf 8523751535) (lf 8523751535))) (node (node (lf 29139004465171) (lf 229381) (lf 127556503011396) (lf 29139004465171)) (node (lf 132503030849705) (lf 10603888670) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353743) (lf 8412679170193105797178) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852564565) (lf 7305658328797149446158) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236565) (lf 131950321729590) (lf 18143888236565) (lf 18143888236565)) (node (lf 136901614280873) (lf 112161863598126) (lf 136901614280873) (lf 136901614280873)) (node (lf 136904298930391) (lf 138553498501216) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114775790) (lf 108861583835156) (lf 17114775790) (lf 17114775790)))) (node (node (node (lf 1155205) (lf 3440955) (lf 7305703374689027883040) (lf 1155205)) (node (lf 15369314469) (lf 927828389891653660) (lf 15369314469) (lf 15369314469)) (node (lf 1630279) (lf 1026919677798547508) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 9371981935014948159574) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113810124972175) (lf 3391851) (lf 108863462883376) (lf 113810124972175)) (node (lf 15906250893) (lf 1135020364117164060) (lf 15906250893) (lf 15906250893)) (node (lf 112713566560397) (lf 126450683035702) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718415) (lf 87970325725196) (lf 17114718415) (lf 17114718415))) (node (node (lf 84022336846697872777953286) (lf 139646432673799) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 9298086841542593069086) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 113263388508236) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 114358739402766) (lf 8523800663) (lf 8523800663))) (node (node (lf 34636831121435) (lf 13825515598) (lf 34636831121435) (lf 34636831121435)) (node (lf 105016045559963) (lf 927837186387722286) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558295504352788506) (lf 139654889193596) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 7969714098252183502870) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1106053) (lf 3539277) (lf 7674737335355692335136) (lf 1106053)) (node (lf 1035923583082487942) (lf 1135002771930857500) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 8486466157489704943750) (lf 9371981916323250487348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893003) (lf 1144050653250650202) (lf 893003) (lf 893003))) (node (node (lf 5435957261) (lf 3539315) (lf 114361557975096) (lf 5435957261)) (node (lf 25841409253391) (lf 139646433181724) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920480632667160590) (lf 1144052852273938486) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057856721) (lf 103363488743436) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2214797333) (lf 95663149137925) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447603) (lf 1144001175227154462) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106587159) (lf 131955220676686) (lf 48934106587159) (lf 48934106587159)) (node (lf 13872496543863466033208) (lf 84672327663636) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 87421577519247) (lf 15301910628) (lf 87421577519247) (lf 87421577519247)) (node (lf 12685107381) (lf 9371909855430677545006) (lf 12685107381) (lf 12685107381)) (node (lf 123709622460577) (lf 8486466157483194499150) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211543) (lf 107762206408726) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1138699) (lf 3359063) (lf 108862657576996) (lf 1138699)) (node (lf 15637749927) (lf 139646432886812) (lf 15637749927) (lf 15637749927)) (node (lf 14027399365) (lf 14362001462) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 7674485122781442850828) (lf 7584194637) (lf 7584194637))) (node (node (lf 1543675923) (lf 3539325) (lf 114361960628286) (lf 1543675923)) (node (lf 131404458746023) (lf 98966650126366) (lf 131404458746023) (lf 131404458746023)) (node (lf 62127843434573) (lf 918836584605384762) (lf 62127843434573) (lf 62127843434573)) (node (lf 1666396741098422322) (lf 5903633721598635327502) (lf 1666396741098422322) (lf 1666396741098422322))) (node (node (lf 1269787) (lf 927840488210939956) (lf 1269787) (lf 1269787)) (node (lf 31339772796951) (lf 9371756733043346669614) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108004270018969750) (lf 126458199326806) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 208915598835820) (lf 91269397528596) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 87046200935750735069642768) (lf 1035940073407561804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911243935) (lf 12080037940) (lf 105015911243935) (lf 105015911243935)) (node (lf 1099008066820014244) (lf 9372081009808703979598) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3178789) (lf 90170288537626) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 90119) (lf 3227943) (lf 101165404979226) (lf 90119)) (node (lf 88521290481808) (lf 113258758045774) (lf 88521290481808) (lf 88521290481808)) (node (lf 139650796044462) (lf 102266661453876) (lf 139650796044462) (lf 139650796044462)) (node (lf 13208400242012120989734) (lf 1144031961552699476) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 9597722763) (lf 3178841) (lf 6789194543922755797030) (lf 9597722763)) (node (lf 15637815465) (lf 963872580610506780) (lf 15637815465) (lf 15637815465)) (node (lf 15638143177) (lf 16107044918) (lf 15638143177) (lf 15638143177)) (node (lf 16980517101) (lf 6051198665889813790732) (lf 16980517101) (lf 16980517101))) (node (node (lf 10134659219) (lf 3473791) (lf 1556542) (lf 10134659219)) (node (lf 8781505959783715651726) (lf 963857187447685150) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 927843783860142138) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 82472901722126) (lf 2023603) (lf 2023603))) (node (node (lf 50029859659787) (lf 1080962875541815348) (lf 50029859659787) (lf 50029859659787)) (node (lf 34638307581975) (lf 95663551856686) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 15033172058) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436585663037500) (lf 101165002326036) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1335435) (lf 3408183) (lf 1261594) (lf 1335435)) (node (lf 1351717) (lf 1135024762902249558) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 918833285667848244) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 1008923970718351446) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13758472331) (lf 3424613) (lf 118758396592166) (lf 13758472331)) (node (lf 12550758539) (lf 17046683676) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 123151745450038) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 7674539165976971395084) (lf 7449927727) (lf 7449927727))) (node (node (lf 83418980732527781374738436) (lf 9060384796) (lf 118760544075846) (lf 83418980732527781374738436)) (node (lf 1466419) (lf 126454441230366) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 1026922976333479994) (lf 132506252353741) (lf 132506252353741)) (node (lf 16712114357) (lf 96766553096206) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025421) (lf 12483338298) (lf 33537051025421) (lf 33537051025421)) (node (lf 1116994424494424216) (lf 123156980039726) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136904298930329) (lf 138553766936676) (lf 136904298930329) (lf 136904298930329)) (node (lf 3162371) (lf 118757188632596) (lf 3162371) (lf 3162371)))) (node (node (node (lf 188423) (lf 3547567) (lf 101165807632416) (lf 188423)) (node (lf 56628003282983) (lf 1035914782559158300) (lf 56628003282983) (lf 56628003282983)) (node (lf 118210990497987) (lf 8265105214304626065460) (lf 118210990497987) (lf 118210990497987)) (node (lf 136904835899593) (lf 9372081014206750490710) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7600770206283894702214) (lf 3375473) (lf 127555160834096) (lf 7600770206283894702214)) (node (lf 1062952877965000868) (lf 131948912214044) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 130306155323533) (lf 1035951066443415606) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856913489) (lf 7231916387398939181068) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118208171532435) (lf 10603446279) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286643) (lf 1134993975838146590) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430134419) (lf 126457528238156) (lf 14430134419) (lf 14430134419)) (node (lf 17114800375) (lf 5903633724897170210836) (lf 17114800375) (lf 17114800375))) (node (node (lf 34636696870935) (lf 1106004) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911211163) (lf 9150512897748741242926) (lf 105015911211163) (lf 105015911211163)) (node (lf 16913268940) (lf 1144026463994593356) (lf 16913268940) (lf 16913268940)) (node (lf 3260685) (lf 91269531746326) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1187973) (lf 3211601) (lf 118757993938976) (lf 1187973)) (node (lf 3825541159) (lf 102258474139676) (lf 3825541159) (lf 3825541159)) (node (lf 7047028807) (lf 918836583665713206) (lf 7047028807) (lf 7047028807)) (node (lf 1630363545496010794) (lf 9372081019704308629600) (lf 1630363545496010794) (lf 1630363545496010794))) (node (node (lf 10805715087) (lf 3449251) (lf 104466221613116) (lf 10805715087)) (node (lf 91277957943850287122137102) (lf 1080990361923141660) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405666967695) (lf 12482986042) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367919587504) (lf 107761535320076) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5973155865) (lf 1080959577006932014) (lf 5973155865) (lf 5973155865)) (node (lf 101716973625493) (lf 9150620975343705309214) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511405016791359471638) (lf 737364) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775325369) (lf 7010483405318030360596) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 855771900802187414) (lf 16643981317) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1564735) (lf 1135002771931217966) (lf 1564735) (lf 1564735)) (node (lf 13134604257418583777348) (lf 1026933971449757774) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3162395) (lf 118757322850326) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 548875) (lf 3457327) (lf 104463939911706) (lf 548875)) (node (lf 1008894837821472912) (lf 1135020364855738446) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4765294659) (lf 112162266251316) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365787996358) (lf 136347495645268) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 10403045515) (lf 3391835) (lf 7231952430489609371686) (lf 10403045515)) (node (lf 3959808043) (lf 1144016568389681180) (lf 3959808043) (lf 3959808043)) (node (lf 5167996995) (lf 1117004865827602486) (lf 5167996995) (lf 5167996995)) (node (lf 15906676941) (lf 7010429357724455305228) (lf 15906676941) (lf 15906676941))) (node (node (lf 10403111059) (lf 1105925) (lf 8560181070686570725444) (lf 10403111059)) (node (lf 62125695688745) (lf 102265185058846) (lf 62125695688745) (lf 62125695688745)) (node (lf 101553901283135817486237712) (lf 963872580610719802) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389599349) (lf 84671925010446) (lf 8389599349) (lf 8389599349))) (node (node (lf 102815008776331) (lf 1144013269854748679) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515577) (lf 1135002771930923054) (lf 1515577) (lf 1515577)) (node (lf 66526426865737) (lf 16643981402) (lf 66526426865737) (lf 66526426865737)) (node (lf 2089087) (lf 8560136008302017871892) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597603) (lf 3178809) (lf 7674584212968361459744) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 1117019160351539302) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 7896134304032744914996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487591464) (lf 1144031961552732246) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 43433863553039) (lf 3408231) (lf 103365904662576) (lf 43433863553039)) (node (lf 12684976293) (lf 1144026463994478620) (lf 12684976293) (lf 12684976293)) (node (lf 12248998395249496195084) (lf 117653784674358) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175194343) (lf 6051252709085342334988) (lf 16175194343) (lf 16175194343))) (node (node (lf 810731505810817156) (lf 125353386082332) (lf 1704016) (lf 810731505810817156)) (node (lf 3691405347) (lf 139648580960286) (lf 3691405347) (lf 3691405347)) (node (lf 132506252353681) (lf 1144016568389943354) (lf 132506252353681) (lf 132506252353681)) (node (lf 1135043461982748852) (lf 104463134605326) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 33537050976269) (lf 1026922976333217797) (lf 33537050976269) (lf 33537050976269)) (node (lf 11584834534455804051498) (lf 136351119769646) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1117012018962432152) (lf 138553901154406) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3514795) (lf 7010456384819777716246) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1237127) (lf 3162439) (lf 8560136014899087638560) (lf 1237127)) (node (lf 96218610196643) (lf 1144001175226662940) (lf 96218610196643) (lf 96218610196643)) (node (lf 127007486173379) (lf 1080962874132348980) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150666052579048063176) (lf 1080989262411497562) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187857) (lf 3482023) (lf 103366441533496) (lf 1187857)) (node (lf 1062952877964951692) (lf 117653784674332) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8707800064226900869260) (lf 1144039658134208566) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13577312605488510992432) (lf 96766418878476) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963857191877664902) (lf 1134993976576671774) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33538930286629) (lf 9298122870339612098590) (lf 33538930286629) (lf 33538930286629)) (node (lf 48933972254741) (lf 139651667968076) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783959) (lf 82473304375316) (lf 17114783959) (lf 17114783959))) (node (node (lf 10551816850382935736334) (lf 737285) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 846779546229620890) (lf 1035923578652622894) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332287299617) (lf 963883575726997582) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260687) (lf 7674674279463350894614) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1253521) (lf 3342673) (lf 7010510435711887654948) (lf 1253521)) (node (lf 7046766629) (lf 5637586972) (lf 7046766629) (lf 7046766629)) (node (lf 5973352521) (lf 102260621656118) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 9372081023002843512934) (lf 1958091) (lf 1958091))) (node (node (lf 11879456909) (lf 3219847) (lf 118759872987196) (lf 11879456909)) (node (lf 105015240155303) (lf 1117024657037197340) (lf 105015240155303) (lf 105015240155303)) (node (lf 936862535504150670) (lf 131953878499386) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1085497268139327664) (lf 1146892) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14563877015) (lf 1144009971790233646) (lf 14563877015) (lf 14563877015)) (node (lf 6936804533563976614036) (lf 9372026940224896368670) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 16107044948) (lf 135804250415303) (lf 135804250415303)) (node (lf 136904835801273) (lf 8560009907512451268628) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1318945) (lf 16912523388) (lf 1318945) (lf 1318945)) (node (lf 34638576082975) (lf 9371972905825460846638) (lf 34638576082975) (lf 34638576082975)) (node (lf 134705812644005) (lf 1144027563506221134) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522845) (lf 6493974574551758274586) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 8560172040397571784730) (lf 1204357)) (node (lf 2885984291) (lf 8926216276) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 12080332852) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 1144037459110920276) (lf 1908841) (lf 1908841))) (node (node (lf 13624369291) (lf 3539291) (lf 104464745218086) (lf 13624369291)) (node (lf 1433771) (lf 14362001436) (lf 1433771) (lf 1433771)) (node (lf 6107521091) (lf 113255738097718) (lf 6107521091) (lf 6107521091)) (node (lf 1941709) (lf 81373255860236) (lf 1941709) (lf 1941709))) (node (node (lf 14161240211) (lf 95666571690012) (lf 114362363281476) (lf 14161240211)) (node (lf 11879702697) (lf 9371783745845017919518) (lf 11879702697) (lf 11879702697)) (node (lf 114912858316945) (lf 1116994970223018042) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389566565) (lf 7674566188674247294990) (lf 8389566565) (lf 8389566565))) (node (node (lf 102265185853578) (lf 1105974) (lf 102265185853578) (lf 102265185853578)) (node (lf 94300641405253634983526424) (lf 8855274920576303972398) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048106303450790821912) (lf 126458870415456) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 210015244632126) (lf 7969876226739257507860) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 172037) (lf 3309881) (lf 91270202834976) (lf 172037)) (node (lf 15369281699) (lf 86865042718748) (lf 15369281699) (lf 15369281699)) (node (lf 1026930679425286276) (lf 9371873829932193398836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803303) (lf 9371972927815693402198) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81605370723237347941498886) (lf 3539303) (lf 8560172052492199690288) (lf 81605370723237347941498886)) (node (lf 11879620749) (lf 1035941170838618140) (lf 11879620749) (lf 11879620749)) (node (lf 14027432139) (lf 1117010363385823286) (lf 14027432139) (lf 14027432139)) (node (lf 17114718439) (lf 6936696424625011425292) (lf 17114718439) (lf 17114718439))) (node (node (lf 47832447000599) (lf 136348368306204) (lf 1900648) (lf 47832447000599)) (node (lf 92484965266054652776169490) (lf 8486430102297896402974) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8855446076609906966672) (lf 9372026955618059157562) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121147479) (lf 107761669537806) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302559) (lf 13690830853) (lf 1302559) (lf 1302559)) (node (lf 11584834533905444192282) (lf 7896125293534955274286) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 190221619183642) (lf 139654083887216) (lf 190221619183642) (lf 190221619183642)) (node (lf 3211529) (lf 6125039690877872898070) (lf 3211529) (lf 3211529)))) (node (node (node (lf 598033) (lf 3375437) (lf 7305793446681575456800) (lf 598033)) (node (lf 783718705347707014) (lf 963865983540641820) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8486430125394151096454) (lf 8486529193584326639668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579047833768) (lf 1135039055815114842) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5435957263) (lf 3424627) (lf 107764488110136) (lf 5435957263)) (node (lf 34637904994343) (lf 131948912263196) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551622) (lf 1135039055815114806) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507192074449) (lf 7010609501709550452748) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214797335) (lf 11678031918) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337380) (lf 1080950779504443422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063486509076) (lf 123159127523406) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 66527500640313) (lf 6936669407425293664276) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88521357582479) (lf 15033475168) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 963865983809404974) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101272273) (lf 1135020364117213262) (lf 15101272273) (lf 15101272273)) (node (lf 3293461) (lf 103364159832086) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1646745) (lf 3473749) (lf 7674692301558441803812) (lf 1646745)) (node (lf 11342766245) (lf 126450682740764) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 13690830902) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 6124958620587021942796) (lf 1941613) (lf 1941613))) (node (node (lf 14027202705) (lf 3441021) (lf 107764890763326) (lf 14027202705)) (node (lf 96218744414351) (lf 95668115193886) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071970524325265550) (lf 7600977394952135344186) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974931) (lf 81373390077966) (lf 974931) (lf 974931))) (node (node (lf 12416458905) (lf 12080021511) (lf 12416458905) (lf 12416458905)) (node (lf 9002857884217955877012) (lf 810743594062610478) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 972895731106496662) (lf 14362034262) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1121531562716496056) (lf 90169885884436) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 53328528777241) (lf 17046741118) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823216672815) (lf 9298239972726016966702) (lf 69823216672815) (lf 69823216672815)) (node (lf 1099008067021611172) (lf 9371981930616901648462) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3211553) (lf 7674566195271317061658) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1204359) (lf 3375413) (lf 114359544709146) (lf 1204359)) (node (lf 12013838499) (lf 139646903238740) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 131953475846196) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 1117024657037197396) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887580933094851559428) (lf 3490145) (lf 108862791794726) (lf 9887580933094851559428)) (node (lf 11745452195) (lf 15435874332) (lf 11745452195) (lf 11745452195)) (node (lf 13758980235) (lf 1135020364117164086) (lf 13758980235) (lf 13758980235)) (node (lf 7584211023) (lf 5903651734897633214476) (lf 7584211023) (lf 7584211023))) (node (node (lf 46731190509587) (lf 1089564) (lf 114362497499206) (lf 46731190509587)) (node (lf 132503030849681) (lf 117658348077086) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085573265) (lf 8855401027962940342330) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852564533) (lf 7674593210272011567118) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143888236557) (lf 136348368306230) (lf 18143888236557) (lf 18143888236557)) (node (lf 136901614280857) (lf 113261375242286) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709622509721) (lf 139653010145376) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204243271870) (lf 108861583835156) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1220741) (lf 3473723) (lf 7674638256163890004000) (lf 1220741)) (node (lf 125906229469349) (lf 86867055984668) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630687948871) (lf 1080962874132299828) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915945) (lf 9298239994716249522262) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113811198713999) (lf 3457387) (lf 114361021104176) (lf 113811198713999)) (node (lf 12684927117) (lf 1144027563506122780) (lf 12684927117) (lf 12684927117)) (node (lf 13758980237) (lf 131948912263222) (lf 13758980237) (lf 13758980237)) (node (lf 17114718383) (lf 8560009903114404757516) (lf 17114718383) (lf 17114718383))) (node (node (lf 84023517438318590189256710) (lf 139647037456412) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 963857187447930910) (lf 12550824099) (lf 12550824099)) (node (lf 5839167571) (lf 13690896460) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 118756785979406) (lf 8523800631) (lf 8523800631))) (node (node (lf 18144022421519) (lf 13825531982) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399648923) (lf 7896134300734210031662) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980385997) (lf 9371873843126332932172) (lf 16980385997) (lf 16980385997)) (node (lf 3326217) (lf 87970996813846) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1187975) (lf 3408207) (lf 108862389141536) (lf 1187975)) (node (lf 1035923583015338118) (lf 12080021532) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646665) (lf 9372026952319524274228) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 1144052852273938522) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 3252619) (lf 118759604551736) (lf 3288604689)) (node (lf 34637770711055) (lf 1035953265466703900) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858300615) (lf 112162668904506) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057856689) (lf 104463000387596) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825410069) (lf 95666437783598) (lf 3825410069) (lf 3825410069)) (node (lf 101716973740197) (lf 8486529181489698734110) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 136353267253326) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643491687329514818043960) (lf 84672327663636) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 105014032031895) (lf 15435874309) (lf 105014032031895) (lf 105014032031895)) (node (lf 139100906021045) (lf 1008901980485795886) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709555343520) (lf 8855401038958056620110) (lf 123709555343520) (lf 123709555343520)) (node (lf 3227927) (lf 108861718052886) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1006739467) (lf 3408215) (lf 114360215797796) (lf 1006739467)) (node (lf 11879653541) (lf 12482723868) (lf 11879653541) (lf 11879653541)) (node (lf 14564270277) (lf 737334) (lf 14564270277) (lf 14564270277)) (node (lf 8389501029) (lf 78074720927756) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812111379) (lf 3359103) (lf 114361960628286) (lf 1812111379)) (node (lf 131404458745999) (lf 9371756724247253647390) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843434569) (lf 8855355991966666555450) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023669) (lf 6124994650483552600078) (lf 2023669) (lf 2023669))) (node (node (lf 32437673631771) (lf 98964972666932) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638441930791) (lf 11677384750) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108003719927611542) (lf 131955757547606) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1711436585663037500) (lf 96766955749396) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10625756950164884619280) (lf 1117004866700378188) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551866543) (lf 98961684086836) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892455) (lf 117653784674388) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 7010510430214329516058) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548871) (lf 3260711) (lf 101165404979226) (lf 548871)) (node (lf 1008894837821472912) (lf 963883579015348302) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 139650796044446) (lf 7527109350565335220276) (lf 139650796044446) (lf 139650796044446)) (node (lf 131407277777095) (lf 125351037190228) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403029131) (lf 3227993) (lf 8560081975002093977638) (lf 10403029131)) (node (lf 15637881001) (lf 102260621656092) (lf 15637881001) (lf 15637881001)) (node (lf 8560262142083443769540) (lf 16643981366) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175177933) (lf 6493920523659648335884) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 3506559) (lf 127556100358206) (lf 10403094675)) (node (lf 8781505959783715618958) (lf 86867458834462) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192777) (lf 8855364999165921312826) (lf 62128917192777) (lf 62128917192777)) (node (lf 1728691) (lf 5903651735997144842254) (lf 1728691) (lf 1728691))) (node (node (lf 50031738740763) (lf 1116991672560844852) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730989123407855654) (lf 1035923578652377134) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 15301640282) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549821) (lf 7010609506107596963860) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1597579) (lf 3424567) (lf 127553684439066) (lf 1597579)) (node (lf 55528894308389) (lf 139646903238746) (lf 55528894308389) (lf 55528894308389)) (node (lf 55531042054213) (lf 8855355988668131672116) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738601) (lf 1080981565830021206) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13758505101) (lf 3457381) (lf 1359910) (lf 13758505101)) (node (lf 11879669925) (lf 112156226453532) (lf 11879669925) (lf 11879669925)) (node (lf 44535388921869) (lf 131948912214070) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 84671790792716) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980840614172431630340) (lf 117656804573212) (lf 1622086) (lf 83418980840614172431630340)) (node (lf 3691421747) (lf 131951999451166) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 1080966172667232314) (lf 123709085556881) (lf 123709085556881)) (node (lf 16980549861) (lf 96766553096206) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143888187405) (lf 12482723847) (lf 18143888187405) (lf 18143888187405)) (node (lf 136351858360472) (lf 125356003328046) (lf 136351858360472) (lf 136351858360472)) (node (lf 1117015867454570696) (lf 139653278580836) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3293443) (lf 1212436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 319495) (lf 3195205) (lf 101165807632416) (lf 319495)) (node (lf 56628540203047) (lf 1080950779503951900) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393167559) (lf 9150548929844295155764) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835899561) (lf 1035951066443415642) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 7231970454783723536440) (lf 7600842263877932630150)) (node (lf 1062946280492531852) (lf 136347495596060) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 15906480325) (lf 1080987063388209206) (lf 15906480325) (lf 15906480325)) (node (lf 62129722695761) (lf 7305703363693911605260) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 711652314142883974) (lf 10604306462) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339638579221) (lf 1144001175227105310) (lf 31339638579221) (lf 31339638579221)) (node (lf 117661905731730) (lf 131955086458956) (lf 117661905731730) (lf 117661905731730)) (node (lf 16712130791) (lf 6789077440436839301140) (lf 16712130791) (lf 16712130791))) (node (node (lf 34636696870927) (lf 14362001413) (lf 34636696870927) (lf 34636696870927)) (node (lf 855787295844221098) (lf 9371873826633658515502) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 2064588) (lf 9371972922318135263308) (lf 2064588) (lf 2064588)) (node (lf 3162383) (lf 6789194535126662774806) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1253509) (lf 3244369) (lf 1310752) (lf 1253509)) (node (lf 7046766631) (lf 442396) (lf 7046766631) (lf 7046766631)) (node (lf 5436416069) (lf 927843783054671926) (lf 5436416069) (lf 5436416069)) (node (lf 1958125) (lf 9150621013826612281444) (lf 1958125) (lf 1958125))) (node (node (lf 11879456911) (lf 3473785) (lf 107764756545596) (lf 11879456911)) (node (lf 91277957943849737030778894) (lf 1117019159478976540) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 113813078204559) (lf 123157785346106) (lf 113813078204559) (lf 113813078204559)) (node (lf 8892402629997261095088) (lf 108861046964236) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10268893333) (lf 1116988374025961518) (lf 10268893333) (lf 10268893333)) (node (lf 134702591025317) (lf 9298194927933650157598) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419007622332438) (lf 15033172052) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136905641238745) (lf 7674566191972782178324) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 855771900802187406) (lf 16644087928) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 34638576148527) (lf 1144009971320176686) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134604257418583777316) (lf 1080977167783510094) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3375389) (lf 127553416003606) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286739) (lf 3506479) (lf 104463939911706) (lf 286739)) (node (lf 123156108083344) (lf 1144027563976278094) (lf 123156108083344) (lf 123156108083344)) (node (lf 13356277955) (lf 113261777895476) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365787996326) (lf 139646433181780) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 11476787339) (lf 3440987) (lf 8560118003799113007142) (lf 11476787339)) (node (lf 3154468875) (lf 13690830876) (lf 3154468875) (lf 3154468875)) (node (lf 6107537483) (lf 1144026463994478646) (lf 6107537483) (lf 6107537483)) (node (lf 1941733) (lf 7231790286609372577804) (lf 1941733) (lf 1941733))) (node (node (lf 12013723795) (lf 86863432089607) (lf 108864805060676) (lf 12013723795)) (node (lf 62125695688721) (lf 8855274911780210950174) (lf 62125695688721) (lf 62125695688721)) (node (lf 101553901350691461164236816) (lf 102260621869114) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121131109) (lf 84671925010446) (lf 8121131109) (lf 8121131109))) (node (node (lf 837756402512576650) (lf 442373) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 31339772813353) (lf 102266258800686) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426865689) (lf 16912449626) (lf 66526426865689) (lf 66526426865689)) (node (lf 210015244697710) (lf 103364025614356) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 90170691190816) (lf 7158066364012550996100)) (node (lf 10773348927599102173188) (lf 1135033558995271782) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 125907840311491) (lf 8265069185507607035956) (lf 125907840311491) (lf 125907840311491)) (node (lf 108807751488355205353373736) (lf 8486511197877514797142) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 43433863667727) (lf 3424615) (lf 104465416306736) (lf 43433863667727)) (node (lf 11476967565) (lf 113255335444508) (lf 11476967565) (lf 11476967565)) (node (lf 12249124497688531386380) (lf 1008923970718318646) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17114734831) (lf 6125039685380314759180) (lf 17114734831) (lf 17114734831))) (node (node (lf 98966046916740) (lf 126452763508764) (lf 127557308317776) (lf 98966046916740)) (node (lf 3691405331) (lf 9371864810638310735902) (lf 3691405331) (lf 3691405331)) (node (lf 8855446076609906966728) (lf 8855446063959214129210) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2023543) (lf 104463134605326) (lf 2023543) (lf 2023543))) (node (node (lf 10478020867438799962132) (lf 1080966172666970117) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 11584834534455804051482) (lf 138550143057966) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9150593986187843141784) (lf 139653412798566) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3547567) (lf 84672461881366) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1368199) (lf 3211591) (lf 103364830920736) (lf 1368199)) (node (lf 127004935774371) (lf 95661135872028) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023044291) (lf 1144013269855060020) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052579048063144) (lf 1144039658134208602) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1140973581) (lf 3539313) (lf 103366441533496) (lf 1140973581)) (node (lf 1433647) (lf 1080981565829988380) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1117019159478976566) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 6936804511016068513804) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 963857191810515078) (lf 1144001175697211422) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538930286613) (lf 9371909846634584522782) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308436063486623812) (lf 13825114190) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16577781975) (lf 5903651739295679725588) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521357615255) (lf 1089626) (lf 88521357615255) (lf 88521357615255)) (node (lf 855786745484361882) (lf 1080959575597416494) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556769360) (lf 113255738146894) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326223) (lf 101165136543766) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384593) (lf 3375445) (lf 96768029491236) (lf 1384593)) (node (lf 3825606697) (lf 117653515976732) (lf 3825606697) (lf 3825606697)) (node (lf 7047094345) (lf 1080966172666970166) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 9372081032898448162936) (lf 1958059) (lf 1958059))) (node (node (lf 14026940557) (lf 3375485) (lf 118759872987196) (lf 14026940557)) (node (lf 105015240155279) (lf 1144046255204073500) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781587041621250719886) (lf 136351925076026) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974965) (lf 127552744914956) (lf 974965) (lf 974965))) (node (node (lf 10805780629) (lf 837768490630152197) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759972) (lf 9298275992726942973982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 16643981396) (lf 119311441649815) (lf 119311441649815)) (node (lf 1121531563521933528) (lf 87970862596116) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 18144022470673) (lf 16912449543) (lf 18144022470673) (lf 18144022470673)) (node (lf 69823216705583) (lf 8855473078959908634670) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 8486511193479468286030) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490079) (lf 6789122479731647971354) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3260721) (lf 107762474844186) (lf 1335429)) (node (lf 3422855203) (lf 126452763508820) (lf 3422855203) (lf 3422855203)) (node (lf 14161600707) (lf 123157382692916) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 1117018059967332436) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 104464745218086) (lf 7453250302387237781643)) (node (lf 1400995) (lf 737308) (lf 1400995) (lf 1400995)) (node (lf 6107521035) (lf 1008919572671742006) (lf 6107521035) (lf 6107521035)) (node (lf 1957999) (lf 5903633720499123699724) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 98959536390149) (lf 118760409858116) (lf 7748434236364146507923)) (node (lf 11879702673) (lf 112160789856286) (lf 11879702673) (lf 11879702673)) (node (lf 123709085573321) (lf 1144016568389894202) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389566549) (lf 87970459942926) (lf 8389566549) (lf 8389566549))) (node (node (lf 102264984453258) (lf 113258757996598) (lf 102264984453258) (lf 102264984453258)) (node (lf 11511308765289750265880) (lf 9150422825756193669166) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297584074776) (lf 131956428636256) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1720444884563640382) (lf 8560172037099036901396) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 303109) (lf 3359035) (lf 6789194540624220913696) (lf 303109)) (node (lf 125906229436579) (lf 10603446300) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 98962086985780) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404873) (lf 8855473100950141190230) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113809185431691) (lf 3309929) (lf 107763951239216) (lf 113809185431691)) (node (lf 12685025421) (lf 1080977167783411740) (lf 12685025421) (lf 12685025421)) (node (lf 114912724082829) (lf 1135024762163740726) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040911055) (lf 7010483400919983849484) (lf 16040911055) (lf 16040911055))) (node (node (lf 47832446984211) (lf 138547525812252) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550840499) (lf 8855364983772758523934) (lf 12550840499) (lf 12550840499)) (node (lf 8855446076609906933904) (lf 9372062984415078187066) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8121147447) (lf 108861181181966) (lf 8121147447) (lf 8121147447))) (node (node (lf 18144022454295) (lf 13691297868) (lf 18144022454295) (lf 18144022454295)) (node (lf 105016045559987) (lf 918829987535618094) (lf 105016045559987) (lf 105016045559987)) (node (lf 190221619118106) (lf 138555109113976) (lf 190221619118106) (lf 190221619118106)) (node (lf 3227913) (lf 6789122477532624715798) (lf 3227913) (lf 3227913)))) (node (node (node (lf 598041) (lf 3457357) (lf 7674728328156437577760) (lf 598041)) (node (lf 8486285992611741450374) (lf 1035923578652311580) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 8855464075059188760628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052578913616040) (lf 1144046255204073562) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2214731789) (lf 3473779) (lf 108863999754296) (lf 2214731789)) (node (lf 26941189316623) (lf 136347495645212) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364581849158054887438) (lf 1144046255204073526) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507192074417) (lf 103363488743436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3825410071) (lf 11678048302) (lf 3825410071) (lf 3825410071)) (node (lf 93091568025198314593337364) (lf 1116979577060278302) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 125358150811726) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164312) (lf 7010456383720266088468) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014166282391) (lf 15033491552) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860061) (lf 8855401021365870575662) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101272225) (lf 1144027563506171982) (lf 15101272225) (lf 15101272225)) (node (lf 3326229) (lf 104463671476246) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646761) (lf 3490133) (lf 103365099356196) (lf 1646761)) (node (lf 11879653543) (lf 136347495350300) (lf 11879653543) (lf 11879653543)) (node (lf 14564270279) (lf 13825065014) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 6493893502061884063756) (lf 7584194661) (lf 7584194661))) (node (node (lf 7674638256168252850316) (lf 3473789) (lf 107764890763326) (lf 7674638256168252850316)) (node (lf 105015105904783) (lf 8855220868584682405918) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712209) (lf 918836584202731578) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 81373390077966) (lf 974899) (lf 974899))) (node (node (lf 14563942553) (lf 12080701492) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424645268) (lf 98967723868206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108004270019068054) (lf 123159664394326) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1121530463204868280) (lf 6789149498030877360148) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 53328528777233) (lf 17046757502) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216672799) (lf 9372062977818008420398) (lf 69823216672799) (lf 69823216672799)) (node (lf 1062977070777794724) (lf 9298239990318203011150) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3244321) (lf 87971265249306) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 118757591285786) (lf 1335431)) (node (lf 11476983971) (lf 139646433132551) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 136351522422836) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454243881) (lf 1144046255204073556) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 108862791794726) (lf 81000833945388945089052676)) (node (lf 12550791339) (lf 16107044892) (lf 12550791339) (lf 12550791339)) (node (lf 13893198019) (lf 1144027563506122806) (lf 13893198019) (lf 13893198019)) (node (lf 7584210991) (lf 6493947545257412608012) (lf 7584210991) (lf 7584210991))) (node (node (lf 29139004497941) (lf 229383) (lf 8560226107782356140102) (lf 29139004497941)) (node (lf 16174686377) (lf 10603937822) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595473) (lf 9150548933142830039098) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852433461) (lf 91268994875406) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537319477275) (lf 136347495350279) (lf 33537319477275) (lf 33537319477275)) (node (lf 101716906541208) (lf 11677630510) (lf 101716906541208) (lf 101716906541208)) (node (lf 136903762043081) (lf 126459138850916) (lf 136903762043081) (lf 136903762043081)) (node (lf 17114775742) (lf 114359142055956) (lf 17114775742) (lf 17114775742)))) (node (node (node (lf 1351813) (lf 3506491) (lf 96767761055776) (lf 1351813)) (node (lf 15369412773) (lf 963857187447488540) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 1116991671688134708) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803301) (lf 9372026971011221946454) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113810124955787) (lf 3506539) (lf 8560226095687728234544) (lf 113810124955787)) (node (lf 15906349221) (lf 117653516222492) (lf 15906349221) (lf 15906349221)) (node (lf 14027432133) (lf 136347495645238) (lf 14027432133) (lf 14027432133)) (node (lf 16040714415) (lf 87970325725196) (lf 16040714415) (lf 16040714415))) (node (node (lf 84023517546404981246148614) (lf 783713205641134110) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 1035914782559600670) (lf 12550824083) (lf 12550824083)) (node (lf 6107603027) (lf 117661435084876) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 118756785979406) (lf 7986798679) (lf 7986798679))) (node (node (lf 34636831121431) (lf 688133) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399583387) (lf 927837186790375470) (lf 103916399583387) (lf 103916399583387)) (node (lf 16913268940) (lf 1144026463994544204) (lf 16913268940) (lf 16913268940)) (node (lf 3178765) (lf 87970996813846) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1253511) (lf 3440975) (lf 114359947362336) (lf 1253511)) (node (lf 1384489) (lf 927840484519739420) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 9372062981116543303732) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 9298194964217533874272) (lf 909387) (lf 909387))) (node (node (lf 5436088337) (lf 3375481) (lf 118759604551736) (lf 5436088337)) (node (lf 91276186993368266130636814) (lf 1080989262411497500) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 114912858300559) (lf 113262180548666) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057660081) (lf 104463000387596) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972893717) (lf 963865986695086126) (lf 5972893717) (lf 5972893717)) (node (lf 103915996995749) (lf 9150611968144450551838) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 138552290541646) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496542763149099064) (lf 6493974571253223391252) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 105014032031887) (lf 15436128358) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980091067) (lf 1026916379263713326) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 9150548944137946316878) (lf 1876069) (lf 1876069)) (node (lf 3277079) (lf 108861718052886) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1812045835) (lf 3424599) (lf 118758262374436) (lf 1812045835)) (node (lf 12416524453) (lf 918836583665713180) (lf 12416524453) (lf 12416524453)) (node (lf 15638012101) (lf 15033172022) (lf 15638012101) (lf 15638012101)) (node (lf 7315693645) (lf 78074720927756) (lf 7315693645) (lf 7315693645))) (node (node (lf 3422724115) (lf 3383707) (lf 118760007204926) (lf 3422724115)) (node (lf 7010555477762724118670) (lf 10603642910) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192783) (lf 9371864826031473524794) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007251) (lf 7010438366023221690382) (lf 2007251) (lf 2007251))) (node (node (lf 50029859676187) (lf 98964972716084) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638441930775) (lf 927837185984872494) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777753) (lf 136353804124246) (lf 1777753) (lf 1777753)) (node (lf 208915598835772) (lf 96766955749396) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 10625756950164750401552) (lf 1144026464464650316) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 140200551866527) (lf 963869282075590708) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273252903) (lf 1080981565829988436) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227941) (lf 91269800181786) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155659) (lf 3309863) (lf 103364428267546) (lf 155659)) (node (lf 123156108132504) (lf 113258758094926) (lf 123156108132504) (lf 123156108132504)) (node (lf 1144019321196232862) (lf 8855274923874838855732) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108608413863) (lf 126450683035732) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476770955) (lf 3277145) (lf 96768163708966) (lf 11476770955)) (node (lf 1400875) (lf 1116994970222805020) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 16912449590) (lf 1663051) (lf 1663051)) (node (lf 1974509) (lf 6789068428839538032652) (lf 1974509) (lf 1974509))) (node (node (lf 12013707411) (lf 3539327) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 8781505959233624260750) (lf 1134993975837900830) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192721) (lf 9150512904345811009594) (lf 62128917192721) (lf 62128917192721)) (node (lf 135256306499762) (lf 6125012664882062114830) (lf 135256306499762) (lf 135256306499762))) (node (node (lf 85231410240267290920763402) (lf 1144013269854748677) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93696104730989123407855638) (lf 1080959575597170734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 15435874394) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980484285) (lf 7674692292762348781588) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1335443) (lf 3473719) (lf 6493992592248802672672) (lf 1335443)) (node (lf 10773132748219717271556) (lf 1035953267547095140) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 55531042086981) (lf 9371864822732938641460) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 1117010363385856086) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 918813498284261508) (lf 3506533) (lf 8560118009296671146032) (lf 918813498284261508)) (node (lf 12685025451) (lf 1080976068271767580) (lf 12685025451) (lf 12685025451)) (node (lf 44535388872717) (lf 136347495596086) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523735087) (lf 8559982881516640485388) (lf 8523735087) (lf 8523735087))) (node (node (lf 810731505810817156) (lf 8926216220) (lf 127556637229126) (lf 810731505810817156)) (node (lf 3959857203) (lf 136350046027806) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 1116994970223067194) (lf 132505178579089) (lf 132505178579089)) (node (lf 16980549813) (lf 101164599672846) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537319477269) (lf 12483354682) (lf 33537319477269) (lf 33537319477269)) (node (lf 1116994424494424216) (lf 126455514972206) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1008925627905540248) (lf 131956831289446) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3416479) (lf 127553281785876) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 3227973) (lf 7010609512704666730528) (lf 581639)) (node (lf 88858040197222780681601030) (lf 1116979577059786780) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007486189767) (lf 9371909858729212428340) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803273) (lf 1080987063388209242) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7600842271574581174406) (lf 3441009) (lf 7674692312553558081592) (lf 7600842271574581174406)) (node (lf 1062952877965000844) (lf 138546787287068) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 13758931085) (lf 1135030259721961526) (lf 13758931085) (lf 13758931085)) (node (lf 62129454063665) (lf 7674638245168773726220) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7895918115861830975622) (lf 927828393717252126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661834773) (lf 963857187716382750) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972369429) (lf 136353133035596) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130775) (lf 7969669061156398088212) (lf 16712130775) (lf 16712130775))) (node (node (lf 34636696838159) (lf 14362001415) (lf 34636696838159) (lf 34636696838159)) (node (lf 855787295844221082) (lf 963865983540953134) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 16913268940) (lf 9298194953222417596492) (lf 16913268940) (lf 16913268940)) (node (lf 3211535) (lf 96767089967126) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1384581) (lf 3260753) (lf 127554087092256) (lf 1384581)) (node (lf 3288670245) (lf 112155286749212) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 102260219002934) (lf 5973286981) (lf 5973286981)) (node (lf 1941707) (lf 9298194966416557129828) (lf 1941707) (lf 1941707))) (node (node (lf 14026940559) (lf 3506553) (lf 108864268189756) (lf 14026940559)) (node (lf 105015240155307) (lf 1135033558256893980) (lf 105015240155307) (lf 105015240155307)) (node (lf 131405532684431) (lf 125356808634426) (lf 131405532684431) (lf 131405532684431)) (node (lf 1085498367919390896) (lf 114358605185036) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10805780631) (lf 1135002772669693998) (lf 10805780631) (lf 10805780631)) (node (lf 134702591025301) (lf 9371981904228622581790) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 15301640276) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641238713) (lf 7969714097152671875092) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 855771900802154638) (lf 16644104312) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 34638576148511) (lf 8855446057362144362542) (lf 34638576148511) (lf 34638576148511)) (node (lf 13134568226422339960868) (lf 1117005965339344974) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3440925) (lf 1228822) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522863) (lf 7674728324857902694426) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1144027564110495822) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 12080283700) (lf 13624713411) (lf 13624713411)) (node (lf 1108013067185733798) (lf 1026943867054456916) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 13624270987) (lf 3473755) (lf 101166210285606) (lf 13624270987)) (node (lf 3959775267) (lf 13825064988) (lf 3959775267) (lf 3959775267)) (node (lf 5167996939) (lf 113255335444534) (lf 5167996939) (lf 5167996939)) (node (lf 16980484301) (lf 7674512144379207122956) (lf 16980484301) (lf 16980484301))) (node (node (lf 14161207443) (lf 86870478536732) (lf 114362363281476) (lf 14161207443)) (node (lf 1369121227842846736) (lf 9150422816960100646942) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 123709085573325) (lf 1008908577555513402) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121131093) (lf 6493974567954688507918) (lf 8121131093) (lf 8121131093))) (node (node (lf 86871821664394) (lf 1089590) (lf 86871821664394) (lf 86871821664394)) (node (lf 66524279136309) (lf 7600896323561772761134) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769417) (lf 17046683738) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884563640382) (lf 104463537258516) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1089541) (lf 3227961) (lf 6789149504627947126816) (lf 1089541)) (node (lf 11342749859) (lf 1144050653720461432) (lf 11342749859) (lf 11342749859)) (node (lf 125907840344261) (lf 9150512901047276126260) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789404901) (lf 8855446079352376918102) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81604190059559036492267526) (lf 3457383) (lf 104465416306736) (lf 81604190059559036492267526)) (node (lf 12684976269) (lf 963883575726948380) (lf 12684976269) (lf 12684976269)) (node (lf 12249124496039062568972) (lf 1035945568885194806) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194319) (lf 6493974566855176880140) (lf 16175194319) (lf 16175194319))) (node (node (lf 98966248267908) (lf 126452897726492) (lf 1769560) (lf 98966248267908)) (node (lf 3959840803) (lf 7896134291938117009438) (lf 3959840803) (lf 3959840803)) (node (lf 8265082710607389065360) (lf 9298167921729048674362) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523817079) (lf 107761669537806) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478020867438799962124) (lf 1080966174076698682) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11584834534455803985946) (lf 139649654702126) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1117015867454455960) (lf 136355548954736) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3383707) (lf 84672461881366) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1630343) (lf 3260743) (lf 104464342564896) (lf 1630343)) (node (lf 127005338443943) (lf 11677319196) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023109831) (lf 8855446060660679245876) (lf 127008023109831) (lf 127008023109831)) (node (lf 8855486620552901755048) (lf 1080990361923141722) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2214731791) (lf 3359091) (lf 104465953177656) (lf 2214731791)) (node (lf 26941189349415) (lf 1117010363385823260) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535523106831) (lf 1135033558256894006) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488242360368) (lf 7674674273965792755724) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1253401) (lf 1144001175831429150) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 1026907583170691102) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623764) (lf 117661569302606) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2039929) (lf 6493947549655459119124) (lf 2039929) (lf 2039929))) (node (node (lf 88521357615247) (lf 1106010) (lf 88521357615247) (lf 88521357615247)) (node (lf 1548349) (lf 1135002771931168814) (lf 1548349) (lf 1548349)) (node (lf 193520556769312) (lf 1035941170838667342) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195157) (lf 8560117995003019984918) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1646737) (lf 3391829) (lf 7674674287159932289060) (lf 1646737)) (node (lf 7046832169) (lf 6040240156) (lf 7046832169) (lf 7046832169)) (node (lf 7047159881) (lf 1116994970222805046) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 5534662810227242549260) (lf 1663147) (lf 1663147))) (node (node (lf 11879587985) (lf 3391869) (lf 1540156) (lf 11879587985)) (node (lf 131404458762415) (lf 1144050653250650140) (lf 131404458762415) (lf 131404458762415)) (node (lf 1071971074416656526) (lf 138550948364346) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 958547) (lf 6124985643284297842702) (lf 958547) (lf 958547))) (node (node (lf 12416393365) (lf 12080021509) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759956) (lf 9372062969021915398174) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 16912449620) (lf 135804250415255) (lf 135804250415255)) (node (lf 1121531563521933496) (lf 7231862348601457147924) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 53328528793629) (lf 16912539772) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216705567) (lf 9298194936729743179822) (lf 69823216705567) (lf 69823216705567)) (node (lf 134705543946405) (lf 9371972923417646891086) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522847) (lf 6936696432321592819738) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 108861986488346) (lf 1597573)) (node (lf 11208532131) (lf 131950321729620) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 125356405981236) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 1135033558256894036) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1155085) (lf 3375457) (lf 107763280150566) (lf 1155085)) (node (lf 1532075) (lf 15033171996) (lf 1532075) (lf 1532075)) (node (lf 13893214411) (lf 1035941170838618166) (lf 13893214411) (lf 13893214411)) (node (lf 7584211047) (lf 7305586270103599759372) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 102258473926661) (lf 1605700) (lf 1220629)) (node (lf 16174686383) (lf 113260301500446) (lf 16174686383) (lf 16174686383)) (node (lf 132505178595529) (lf 963872580879171642) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389566517) (lf 87970459942926) (lf 8389566517) (lf 8389566517))) (node (node (lf 837756402512576650) (lf 117653515976709) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511308765289616048152) (lf 9371783754641110941742) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509769) (lf 136354475212896) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310388927) (lf 107762072190996) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 565253) (lf 3391803) (lf 7231916398394055458848) (lf 565253)) (node (lf 12148088997) (lf 918821190502694940) (lf 12148088997) (lf 12148088997)) (node (lf 1026932878649892996) (lf 1008905279020630068) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 132506789404841) (lf 9298194958719975735382) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 96217938927759) (lf 3359083) (lf 108863462883376) (lf 96217938927759)) (node (lf 15906349233) (lf 1117005965339246620) (lf 15906349233) (lf 15906349233)) (node (lf 13758980293) (lf 1144031961552699446) (lf 13758980293) (lf 13758980293)) (node (lf 16040911023) (lf 7674566187574735667212) (lf 16040911023) (lf 16040911023))) (node (node (lf 47832447049751) (lf 139646903238684) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 9150512888952648220702) (lf 12148170915) (lf 12148170915)) (node (lf 8855446076609772716176) (lf 9372080998813587701818) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8523800679) (lf 108861181181966) (lf 8523800679) (lf 8523800679))) (node (node (lf 18144022454287) (lf 13691314252) (lf 18144022454287) (lf 18144022454287)) (node (lf 105016045559979) (lf 9371864819434403758126) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558295504352788506) (lf 139654620758136) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260681) (lf 7010483406417541988374) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79791760605869320014184452) (lf 3490125) (lf 107762877497376) (lf 79791760605869320014184452)) (node (lf 1035920284480454790) (lf 1080959575597105180) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466157489772093574) (lf 9150611980239078457396) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909421) (lf 1135043453861691482) (lf 909421) (lf 909421))) (node (node (lf 3288473613) (lf 3506547) (lf 114361557975096) (lf 3288473613)) (node (lf 34637904994319) (lf 138546787336220) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551566) (lf 1135043453861691446) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507191877809) (lf 8560136003903971360780) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5972893719) (lf 918829990421299246) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025196665124454420) (lf 1134993975838195742) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106587207) (lf 126457662455886) (lf 48934106587207) (lf 48934106587207)) (node (lf 13872496543863466164280) (lf 7674539170375017906196) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 105014166282383) (lf 15301640197) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570810909) (lf 9150548926545760272430) (lf 68723570810909) (lf 68723570810909)) (node (lf 15101206689) (lf 963883575995449422) (lf 15101206689) (lf 15101206689)) (node (lf 3162391) (lf 104463671476246) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7379454317793767374980) (lf 3539285) (lf 104464611000356) (lf 7379454317793767374980)) (node (lf 12416524455) (lf 138546787041308) (lf 12416524455) (lf 12416524455)) (node (lf 15638012103) (lf 688182) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 7010402336126691033100) (lf 8389533805) (lf 8389533805))) (node (node (lf 1204243) (lf 3506557) (lf 108864402407486) (lf 1204243)) (node (lf 105015105872015) (lf 9297942726354516951070) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412365) (lf 7896125300132025040954) (lf 53331750412365) (lf 53331750412365)) (node (lf 679987) (lf 5682272792713718054926) (lf 679987) (lf 679987))) (node (node (lf 14564139161) (lf 918833288956182580) (lf 14564139161) (lf 14564139161)) (node (lf 31339772796967) (lf 9297969756748374245422) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076770979996205891734) (lf 125358687682646) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072701) (lf 7010510426915794632724) (lf 2072701) (lf 2072701))) (node (node (lf 10625473221738958618640) (lf 112159112200268) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 69823216607263) (lf 9372080992216517935150) (lf 69823216607263) (lf 69823216607263)) (node (lf 1099005867796758692) (lf 9372062995410194464846) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3277089) (lf 87971265249306) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1597575) (lf 3506485) (lf 118757591285786) (lf 1597575)) (node (lf 12013854883) (lf 117656670388310) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 138550545711156) (lf 55531042021443) (lf 55531042021443)) (node (lf 66528037642341) (lf 1144050653250650196) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887797105876965343236) (lf 3375461) (lf 114360350015526) (lf 9887797105876965343236)) (node (lf 11745452171) (lf 16643981340) (lf 11745452171) (lf 11745452171)) (node (lf 13893197963) (lf 117653516222518) (lf 13893197963) (lf 13893197963)) (node (lf 8523735143) (lf 6789095450437302304780) (lf 8523735143) (lf 8523735143))) (node (node (lf 46732801187861) (lf 1105948) (lf 114362497499206) (lf 46732801187861)) (node (lf 16174686353) (lf 123155906297886) (lf 16174686353) (lf 16174686353)) (node (lf 123709085556937) (lf 9298122885732774887482) (lf 123709085556937) (lf 123709085556937)) (node (lf 16980582645) (lf 91268994875406) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944730714125) (lf 139646903238710) (lf 15944730714125) (lf 15944730714125)) (node (lf 136351858458792) (lf 117659421818926) (lf 136351858458792) (lf 136351858458792)) (node (lf 136903762043033) (lf 131956697071716) (lf 136903762043033) (lf 136903762043033)) (node (lf 17114710206) (lf 114359142055956) (lf 17114710206) (lf 17114710206)))) (node (node (node (lf 1613957) (lf 3522875) (lf 6936804522011184791584) (lf 1613957)) (node (lf 8412526037914533249156) (lf 86867458637852) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 1135006070466052148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388489) (lf 9298276023513268551766) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 113811198828687) (lf 3539307) (lf 114361021104176) (lf 113811198828687)) (node (lf 15906349197) (lf 6040485916) (lf 15906349197) (lf 15906349197)) (node (lf 15906513101) (lf 138546787336246) (lf 15906513101) (lf 15906513101)) (node (lf 9372026984762097385646) (lf 7674584201973245181964) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 118207768879251) (lf 837756401169678366) (lf 118207768879251) (lf 118207768879251)) (node (lf 837768498751226002) (lf 1080950779504394270) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6107619411) (lf 13690945612) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 1163278) (lf 7986798647) (lf 7986798647))) (node (node (lf 34636831121423) (lf 1089620) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015911276715) (lf 8486430111093989425198) (lf 105015911276715) (lf 105015911276715)) (node (lf 1835212) (lf 1035940071327088716) (lf 1835212) (lf 1835212)) (node (lf 3195149) (lf 6789149499130388987926) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384583) (lf 3457359) (lf 114359947362336) (lf 1384583)) (node (lf 2751782949) (lf 1026919677798285340) (lf 2751782949) (lf 2751782949)) (node (lf 5436416071) (lf 9372080995515052818484) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 9298240000213807661152) (lf 909355) (lf 909355))) (node (node (lf 5436219409) (lf 3408249) (lf 1507384) (lf 5436219409)) (node (lf 91277957943850287122169894) (lf 1117018059967332380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 12482936890) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789224625) (lf 7674728317161321299980) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825475609) (lf 95666437832750) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447589) (lf 9371972897029367824414) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419557713788998) (lf 139651802185806) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905775456473) (lf 6789122476433113088020) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 105014031999119) (lf 16107044869) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091061) (lf 1080959575597465646) (lf 16980091061) (lf 16980091061)) (node (lf 59930430971941) (lf 9371909873022863589454) (lf 59930430971941) (lf 59930430971941)) (node (lf 3293463) (lf 114359276273686) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2885787659) (lf 3473751) (lf 1343524) (lf 2885787659)) (node (lf 15637749925) (lf 927843783054671900) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 15301640246) (lf 14564335817) (lf 14564335817)) (node (lf 8389501005) (lf 5682263784414951669772) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812127763) (lf 3408255) (lf 118760007204926) (lf 1812127763)) (node (lf 8781505959783715651750) (lf 927828389891850270) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843434513) (lf 927843783457488954) (lf 62127843434513) (lf 62127843434513)) (node (lf 2007219) (lf 7305586271203111387150) (lf 2007219) (lf 2007219))) (node (node (lf 50029725442067) (lf 1026919680013271092) (lf 50029725442067) (lf 50029725442067)) (node (lf 31339772698647) (lf 95663149203502) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 138552827412566) (lf 53332287348821) (lf 53332287348821)) (node (lf 208915598770236) (lf 6936804515414115024916) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 123705863954585) (lf 113255335444485) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200551768223) (lf 98962086740020) (lf 140200551768223) (lf 140200551768223)) (node (lf 13208400242012188368966) (lf 1117010363385823316) (lf 13208400242012188368966) (lf 13208400242012188368966)) (node (lf 3260709) (lf 96767358402586) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p36581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7f63fa81fca56b03e409d51c582d605123dfd1c50f7d4aae295807697172e2c9558bf6904b238c41252b38e36234e47188d30df14ac63f887c591d21f12442c885255f236c3fa52a1a54233ba956d27510754aae1f28cd8a5531cf42af91e70bfd218e43192a791d61efa952c175254703bc03b52a187d2321a5c5c3e907da2e2a94fc7bf11d61f6294ec86d0a9d4a6e3fd87b28f6f015c3db888690cb21943da5299910a219646d88648ffb236c3fe529781ce01da94ac17700ed224639c853f0b66224444e883d120a0ebc0c9c65f0f2906460c9802103214a4e18b86b106054a460aa81630ac14a3e89d8715251b19643bc528b875e4a1c2dc5289867a0cec906521d8d764872943c83f1086224a942c7490d661e6a941c3e924654a062e8916ba2d6222292fc74124bd082e077820a90fb238c43e485b8d3613e4331885b09a549fe44e8860a4fb05dc140927b81e601da8c4c181231149e6421883ea4ef209c93ac8cb115d47861f491e0a4e7113c305527191f620d4937c78f24db1bd41d5526b9132173a934d16f11d9499e29f85b0a4cb1e2437f83c4a4c723c444c52618e6e1a7c3c6525f826e0e2292ec43b0bfd480e44d9202a4b71444276525988fa01da3f1c8e90fc5495e3fb92558f6e015a45cc7f5105f236c417485b917223c442d4833912a20ca929c53f0ac149461fd879ea49f1a14370524d8d3248ea3d7c7af0f19492e34c878ca4931ac437348bb9176198a923c6ad0f31491621d8f34a4871d2c3cc47a78f4e23ba3d7c8fb11fe1ebc3d388ed1116478e8f192418cb21dfa8fbc48d0cfe47da91fc29d0ce148f605f84eea477226c91d9202a45748ac43e523b91121e343d786ed11da1de291cc8fd1111480e2da85b30cba480a91bc6a50f2548d6356879ea4671cec3c8489b91f623fc3d787a711da222c91947ab8f56226a919c5b50b6619643778778a463042c0a6522f8d321cec3c645a98afe15822d2c5a500e616a22bcc3fd0f4115ce2bc87010ae548b6353873b07e61e3a915c8e3120148a624f849d0059489e3bc87a9244b1cdc34f878ea4471ad4227874d0c21488624b91fa8f071c543c1521f8f521dfa90ec3fb0f35486e13c82730be522de3d788b70cc548663c0866311da23f445b52178f56224290ad2130ef2456e47687af111223ec8ad521389221a9437686ef0f1a484629985b0a41f23c4445520d89361264016520b8f1a14ce299888aa41300a40c744178126105c089802ca40f0f7434882c2a40b22b448052038de61e32900c7390f1921564658854a3ff1b2c8fec8ef11e22312461d135118547ee34991b6a3f312348fbc8ff0f4e222c47d87af11da1de437785b0a3eb1a643c751f38e4a1a242f951f1a0a23e440d28edca3df02fc14e83f9060547b614e8302901f1a348db47a9a3aa23ea268c83710761e9c3d48809115622ec172860309a2198a3d6c7ad101d22b647188aca3d70a2c16f43a18742198a8f4c43b0c05479e45788cb10fd474e3ca91d305bd4796331888f119622ea8b2d1650f29478e2d886ef0ef9478619483aaa3bf196c33086cd05a2135a8eec4fd05ca198426b51db85160ca41d951d98a76157a256c5b1095a222447e8852a3af22248eac8fd11d9202e465880aa3a7202c4658902a3a3094c35b8256a39f013412986b72325049e01c8109024d47361ca805710621ede46087b6a39710342294375807a09cc10b823e86d70dac37f8374a39303bc10651c78f9e471647587f2a38703540fb41098212041c38351c1866a0f128dfc03b0e4604ba8dec47309be14c28ddc03b02de01da304c6090ce141660278413092e114282ac27504e60b0a829d05308be117482a5053a0b2119482951b98d161a1432751b7852e19c28dac6b52367125c33851a38526468a8d3c04d234d46c6026827700ed46be0828126a35b100435d8404a35709b41c851a9820a05bc093481190220c3a8d3c257005611528d2c1730405468e35b8300a343013c23b8076a33f419c363905ea33b1d24383519b86be0e728ccc0a70d260b0a8cbc0e90405204640887fb91d61fea8c9c273232546560b9820aa327013410b8256a3230bac005c04d04ea0962000c00b0006000402b843d0f62212e474884aa31f462c2da83ad11121bc48c6c7af11da1e028c5c835107a1ebc3d588ed112216cc2da86ef0cb21e028c4c3b1230f1bdc2db51858d121c943c451838e760fd43ca5181890201da8bfd17b0f0245f647688cf8f5e233c37c517b8cb61be41d5917991a6238c41c5177820604b28bac06b0b4d22f642b86630f5622f28b9c53b0afe157a8b8c6bd09e545be47e8834a2db453c3c75155a2aa17328b5c8fd112d14ce3d388fe8a5b14b40378532a2d311240165167847a0b128b2d14f075d458e34785bea2c30cd41b9515f83c60bb40f0515d8afe17328adc6a509221e3437985b0a2b311ec3b65157830a0eca8aad135112d454e3bf865b075545461d6914f91fe45364788836a2970c9c1d5514988fa194a8a3c88911161ebc3d388ed11fe45163bc86570f19450e0c2828b0b661bdc1d951418b121d621d0c8f111710e7e1d08071073d44fe385867f0ef544f619d8256a27714f42d85139881a11c43908432a26f06141d7513591fa23ea104c7ab1209081e103806b04111936244843b09a5192e32580750c99) (ReplayFast.packedGroup 6 0x12348c4412782da049a46cc0392331235e39e925c91ab19dc8fc464d8d421932465c701212123260d38ea09183010c95a48bf85024a8a45dc169073922a61f291da914309f48cd412180660482114c035045108ae01a822a844f00d4113442b806e10aa214c0370851027e018809e813700c404d409d80620272050c031014104f6021813c8277010c09d4139808604e2092c033024902be02080ae8167010405940b1808202c2124c0450491091e0228246845b00d411641238066048a21fc047087d11060238440887b011c21e486f91e221ba44ec8f1114121e647e88a890cf23f443c4805918220123ffc8c10ffd1f0e46087c2902b230440a47cb91821f2a427c8c110cd211e460884e9087236c423480391b6200a3edc8db0fb51f4646d87d09053210c4144821908620823f7c8430fdd1fae42187ea910322744404875913a21d242bc89d10ad1fb644e87ec8fd322743f448b5919622ea451c8cb1191225647188e0903b238c40e487191c621c2424c8e311452106420884890d72104435485190822142199c8950665211644a88b4902f225440b4807912a201a400c8951001206647588448f4723a43d146f991b21be23ddc8d70df11ee646a86f88cc722fc331433390320cca02bc7bb00ad1ece3dc80568f631ecc02b47a58f62015a007c7a5001d4d16213867d0e3212bc04b82c9044617a28b2c3ed0d4e0604145916491170fbc0c283ad0dee0ebc33086f50cbe1e5447f88f1111616e2997c04f265d4cc60279330a65b0124996451d8d0e14728e2c04b23894c262889308a5c31a14970529385264a4a928c6bb24a1473e13991cea3a301348e851cb809e472a903c297240d47be35e91eea463012c91853438d4a48028d4c03b235146be01d91ae84a701341294255809a095212bc04d04ad096e026825a88ab013c22a4459809e1162229c04f08a51146027845088af013c22b4259809a096289ec04d2279029e01c80a6825b00ec0964129807604a2062c0490189032602480c8a2ef00ec8bb41478096051a0a4c04b02910536025814c8297012c0a540c78092031a060c0490181030e02480c2825700ec095414580960512097c03b025d08fe01e823e886300fc2184435807e10d2219c03f086510de01f8436a6670124999401d807a0072965c68125954b7634392dca27300fc89c47a38f46003a8e6c0df2399410606d80df20814d06060808d267f023c338533d9e8206dc812533b9d2a3d0c0cf8fa8a6730a8c1508707266f15042a1802ca66b00a401084a090c31a7c30042098d4a135c3ca820910c14cce07384dd26594cc626d932f8826114a996c08f01854cae024804d06014ca639085f30ede09f498653278e4218f43b65325878619c2991c7470d5e18cc93947758eea4c8602785728a3b0c7c28e531f83ae176a98ecf2d05aa425298dc72122b217c298cc7470aea1bf43b853158282167c98a53178d4e1a7c5f747758e8e15cc3ba8574a62b1d1c2b9857508e61dd620a84528ee71dcc37d8774a62705d410652bf8b424afa988c16b02d21dc2987c7030dfe4c363b6876f02ee0e72985c5a30bb54c26357849709dd4c1e2cf85729f3336ac21d8d7e803b017c00e823e9de73e7477984cf1f314c1679590f9099e43da73dcf0b1de6067c73d52fd8032006c0c752e18d5e1444373451d8d5e147437345178d5e191c28b86e0907f20fc42192e0a4c744d444f518d8d461cfc8c648efa4c623ba8c6c2450c01424637e85690ee14226389867b0ef541ae14b82c480b34b7402c48fb8e861e6a457d18d11f520de248913a80b327ac01f92cb0076016400a803d00ce422497e878b260a27644a989a312e21a9c14583ed04a6263c20192f70e760ca44ee8245212241ac2f08601115622bc47888cb106e209c8f08385079e0e2c1b55305a5fa00fc96589d912a625c433d87130d4e4c0c4c783cf0e760fcc3c05303807600f43919160a6033fac7ae819f1d5d42264f5803f2596016400a806704a64bdc97e908913b24c0c4c7895307e61cec9805303807200f41e7829705914c0633d89530e2e1a9c3c0c78111da23f447d8794a5ff1abc28c84f0a1131e2c032834100ce0e7402c801504a600ec01e840312a6268c4c789dd07da09148448f77069e41aa8a5c28b22954bf64f992fb8e86491a97ccf6d033e3af297bc6330e8a4b3a97ac2a70ce14bce975824106120b7a978cf6d25df3af40cf8ff6a5db1abc28c86e6a5d718cc35586e2a4e314fc2d951d58ef63fbe8ea927090bf232c42f4eb39d423acc0cf8fee9d4306640d28ea0a5d30eac41ad18d10694b9e2b38706a5cb0cfc38352e385160f941d552e1920e489296fc74308094b7601c803d062e0a4c16252db8cda1b9a96cc80b107545e68bc86f8a56f4adc02b52d7807e446296ac6af0a321b823cdc6ad0f354b4e01c803d0dc64b4633682c4a0d300f401f9069211a178484552cf8d561832444c88911fa225c2e652cd8e8e16643b652cb8e4218f42f848a591962292964c3f518c14b1e34f85fe8f6b236c3da805690cb219402b529b80ae4a6c11352c59146238c47952c382d201da960c56d03cd22160fd88850b29220e44187d791d21f5a95fc5a300ed4af693a888ea54705cc95148d191e2234437c52bb83f24abe95787da8f9f23ac3e752b980ae026c95bd2a70f65)) (q (ReplayFast.packedGroup 6 0x2f9aa89d2390fc954463978790aa1f044c2a28025031d164e4438592aa1b1c7c3b6550b8d220f743c455098e721e42a83c0d90a1a218c04f55058cfe1dfaa81c10b028d540648288f70f261e4432b94ff8dda1de2a7ec66d079953ee1f78ceaa9f31a443c454038afa500aa7ac17d113653d2a7bc73b1905538e449921724f22414a7154f5a9da320aa79c3d11115474e35391d2a9e3088c2f252738d6a1d3493954ef89061952a76c3f5246553ae19288d2a9d319841d954e782fa16caa72c3f70f21538e1f7879329c31e4432f86f50765537e1e9914aa9bb48dc68254db8e2a1df2a6cc7270f11535e38f8770a9ab1cc446954d387d60a2c8ab54d187d60a2c449927922ad533e32d877aa99b0a4c16354cb85260c0aa64c2930ce1531e0c283b0a98b05f4a61c53d0b65530621385e8a97f08f41b954bd866a4ce48e054bb89221aa426c54b987761c1aa5bc1ef1539522e19483e7291552d691486709027204c4178396a72b1ca49ca54b38ef21ea43c854b190de23faa57c3d50302517aa56d339079551563ce879f0e065152a55c50f2953125ca0dc6b52835529e34587290be1183e390860ea94b02b479f939b2045528e309918ca94321bc43d549f8e861e72a4ec7450c21526e38b871518752fb63538bec9123060444853df8e2e4f7aa4cc137292f16042b0546d865251b2a4ac5810a99524e09b843b0ac938d639f87411c69524638b948fa28e480aa46c1650289522e449921724f224148ab865f2305522611e85f2a90f1d3430654858e7e09148c69277a4ee0e12a41c73b2811520639f88d2a8ff0f9c699547d91361e42a3dc6130c1913162628670a8f30f5ca3bc7170ef951d644a8758a8e71c2c38a8e1aa4af495c0fb547180ea01c42d7546f826e1d042d4c53b0b5151b61928c06a8d704dc92954698cde0b1aa33c1370e82494aa32c491015a1aa426b546386520eb2a30c1ef1fed517e8c583aca8bb05ac0a5545b81d2132aa2cc8210df1515e13b8258a8ab19b41e25453a3ae16d2a28c1730749513e0358536a89b05ec1d6544b866a0dbaa24c3b90321511e3a587a0a88b3f8c0dd8f3a857b0af4338544382ce05129edc53b27b551063e787b0a87f08f4a1ec68d0bf150ee19383b0a8731af433854378a761532a1ac297078950ce19a8706a8630a74204542f90e22254469854f068a1d62432c46d04e22194285542da42e24143c8542b8e5e1c2ca08542991fe509e3d38778a84b19ec3898778a84702340645421852e4702a0fc2310585502629e9408a83b05cc03b460f8e8a183aa0dc44f09d150668a285cea82f104421854158e92504e3598798a823451c2d886590cba1de43d4878ca81f1c7446954098e2a4a3c8a385b111fe5022915d22b0ac1451644c88970f4e44d48a2540d8b121c3c3aa88df11ba483ca05d1350b62502632e878ca80f081c82854058eda182c2be84390abd500e309876ca803008c19f53ff8c2610e4305460f8c62183a9fed2170b654fd60568f2c8c1f182c30786650d6e486c9fa8252a7f71adc30553f98ef64fde43a88f6a7eb085c2f953d5864e0f4c9ea53f3881a11429eac77b24d20eb29d2c85510e544ee3858733274a160489d8439111a4f5430553f18e1a14fc2c093c8a7df19ec90a53eda50e222a9f5c27904a54fa647b8778a7cf087c12953e58a963e929f1c2030bb54f8621c84e8a7bf0f5c3bd53dd83de41929edc5810abd4f6646b875527af21e446e53d5912a184c3aa53d38f4e21ea98dc643263510be345842f0be14f4646888fea79f0a7418353cd87160db29e5d2170f754e263449388a793109c9cb53c7811603029e2c71f26aa120c3b853c38f4e237a9e0c27d07494efe2449218a77b042c9ddc16902894ee628d85daa76f4d049dac02908a54ece0bb85aea7630a1432753af8e1a185c3ab53ad850a194a935c57f251e49aa9d5c28107394ea6248853f115622c4907927f110216e426c81c10ac94e9e907913aa74b14fc2c0913b2747157c9d0c87d1119205e40b87b2a73f0a741e2539d87de45b4445539b811603229ccc617256b19f495a5397a69e23c29cac23d06d94e4e47f920f11e14e468eb877aa6f707bc0be937aa51f483c3d3928ea71f109c2bf853b0e3215329c6c6890be104f609e938b8fae1e929c4c7250be14c563a380710b3e1dcc98a8770a70f022c06153858a1e125c27453838d764e063a18798a6ff1aec921537d8d761e7a9bdc5b322d6173a9bcc5e30a9a21d445353778cfe1de29bad1d70ef9193627b864ca6db0a2c9b653738e164dc633f935b26df475c3bc536d87aa1dec9b5d269075d4da607380c6a6cf217c44753658d1e1e229b1c6b924854d862c2912ea6bf16242e6420581e208129aec1b70ba14d6e29f9359891a16c290cc28b07aa48629abcf17037a3c0a9aac71f0edd4d4e141864ea6a312442d8534f8a9a4d36438888ca697114c0148144a693042c0a253478e1e16243aa53418ae615c42a18144a62b1c8432752b5884e178a951c5850ea9497614583b2a3f30a0c32951df8e86476e35c8798a33721748ccc87d0abd462607280c689d719ac2755143a1be1d4c8975091881a11521d0c3a111553a863d187a491fb16043aa48f1891a44ea268c6a909a1216e244885a91d71aa48ef48e987d6450a471c0492681238602e931491b7) (q (ReplayFast.packedGroup 6 0x2b6ab50c09b0f7f1efc0fc569f8fe21f5c09c569d871e2992b4dc38f18f95a6601080a6ad2f054c09d569595c6185c56e5693817213baa5bd4b716495a461d8968f8cc216dab46d34d0a9d4de633e842726f15a2e18f86e6908b21143d94913a54e026a488c911122601dab44c31d050a1b8a575cadf15d61854572568782de04bab42d14d075920fe1f6883f2295570607695c0acc31ed4b305683902e0c3ab40c17700ee0a0413e82c4acff0774279567d862e1b8ab3dc285073959e603980710c9d59de036820caceb224c93c83acace712442da567181e614d2b37c6990e5e1e3aa44c72929111ede3db8590a3571ecc41991aaacdb19943348302acd7087c19f56698d1a17c2ac8c16b2b21599e23a85aaaccb103421956638f9e0482b30c7f503f5597e08181650291559e29f9566acbb0cec15083c4a7d718449f5860aacb717e413f85f0acb31a4c16455fd8e1a57f2a2dc0f128b5595e07193c68dbb1b7436b8670acab012c02481e8aca703bc9895475a8ea2402b28c73b0f1d593e24b85112835593638f950aac971aac31986e0ac931a0cb23c3db29b1591646e8758ac871ce429f9410ac83485cb1cc905268522be457878c8dd714fcb1c46e98dd61994374563f8d0a148c370563d82ce051ab1dd1d70b6d58e63bc91d726a158de35c8578a6bf22249a8516ba2d64d7ab1ac7330b0a58ce3bc9631a7861d52b17c3250e82233a9aec4fd09221a6c33b877911ea23b447b885f24721eac26b935d0b694fa690b867727d1471622792732c5215ec30891c504f2009c129561bac361b229ecc69b0c324f62b16c169029521e643c88ecac5723d445186c8ac53113c3a6857083fb1ed40fe56278c3e1d52b12d11727ca44bab11d13524c157eeafd8754ac431d549eb85feac3f1e3c32f83aa8a8f207444a88d306aa151c3ac561d8eae586e44a88c6ac3318bc35586e0ac2f07fc2cd85daac2b1ab492147b9916a1ee29dcc2012771584ea0b8431081a15c2b08c8a5111d583e257885790ae229a8acc43708fa4562b06c47d086d582e19288ceac13485c47b877eac0f0e2c2be8770ac0b184c18486ca91871a64397861f11861e3a9e6c9031202229444a85e50eae088c9e655f7abee240ab01c33522c20db40b78128ac031c0c1e555ff913a2312ab5d56b120157f630f85e2abf7227446f54f1914a53c2102c175040957e61ea877eabef228c36555f587aa293aaf9c71707a61deaa44c68d2911230e46186c8abe31c543bc53e78c764f9c30855ef8c92016403b55ed8a5a14dc07384f2abd7043408795e98eca1d7c383413f804e008409f954aabcf0d3c11355e58292578e087810d0e0d578604180e1014e55f40608841892e1af442047cd90a21f32aefc2512bbb1adc17f55db8a96049607c8124abb3199433584caa93b193ca4e8654abaf132425d8670abab0cec15083caaba705b409455d18c0a139c22955cf804e008c0ca55cd834a0282ae5c6810ca146e62e986e6a36711dc30391b92366114a3f0c8510fc113c62a5840b085113ae27584f0ab93172c897558b80f6562c05755c7890211fc03a8073074a0e74391876cab8b03cc29b55c380d616b2ae0c4c10a6d54660389518ab7f04e40068246ab7b0c8414082830ee556ee0b9820cab7311dc22b55b783a21e72ad8c1752b6256d6037820cab671aec1ff879e90831a4ca6447d590821f52ad8c1750b5956be3639132ab5b01d40368534ab57228416255a98c2a10aaad3c10b23895696077832100e20832ad1c0e9262555ce33b9572ab4303cc29a959f80ea0c82750c46d0d8e0b7c1718289051a034c75044c38cce19bc16144b5896a130c338559d850a120c3b58654ab37044404283bb0329566693a87b8ab2f0444383412381f2048aacac5eb047d564e1398252ab2315b40a4558f8aaa169aac6c1050251562e3e3809eab13021405355878e9a15d23e9c8010fa5561603d80b1013a1f1e95387c6ab071a3433882ad0be55606090952b027555fe22785110ca502ce03d80b2aafb020c07080c2a4df44d48b7926eaaf722d441d890324dd55e63c79577a29e0eaa8b4d3372a9615c40a19168aaeb09ec11f5573a3fe1de2ab8c1bb02a6020407f87c90fb604ea92cc03f24b155be2f68436aadb100c05f8404aad722543ab55699102239a61ec7190e361c3461e55678e6616142af55658cae1e3aab1d1792295558646788dcaabf4b142f1555d81a2033c81d4081810202c2aadc0dd01a63c3aaacc033006e00d47b755578d5e13ba434c84510d155560b78372aaa7039417688e2aaa301cc03a83a4aa8b01b4aa2554f8a7e14ec706554d82d20e9262ed54d18ba1c7470f554d8e1e1c44620554ba66e15d2aa4c737244a481496355478e061c142ba554580d60e92170c28b05c142462389090aa87225448055418422089aa9fc5f1085e424227bcd4509ee3562a18c3cb28620f1aa9ed4b307ea320aa9bc2972a6e542aa9dc171025d54e614b83c8aa6f1bfc1e55535867a0f2aa99c57f023e54c629d854eaa5f059c0a5552d81c6031aa95c7cf0fb154a6042818eaa4f1a9c3ca4f1183823c42a92c81d06a9548e39383db066a1e2433483caaa43047c1aa551f864a5202a8ec26b24a9546e385877ca98319f4a60551980d60c82a8bc48d095d545608f85508b2749542c94be78d4e) (ReplayFast.packedGroup 6 0x1c0c9f353d98e7a4f62abfc4772afd52663a0949890b719e442d44ad891a12b2beac73b2fa95f3639497ccafc301acac654378e2a50da95dc0ff25755ba60a996e8aec71cbcbb156a183365a8209fc065027d5236081948caa7f1a2ca9f53978a7a4e5a9e4c71927914c560399314afa71accbe956518d325942b77c15b2ddd1b6624086d8ad131a1cb445585819a5612278c46109e1576e0ab95daabcf09a4af353af8e624ebabefc47b0b555ed60b597b4ae9309fcba4579188ee5e42acac27f2b295d8624d9760ae3f0384b8f570384fa5c0aba2c2792e895c1e23d9706afbb1d2c90e554184be5502afec6752bf95b1e0cd96c6aba311dcae848d78d42235ab0cc6812c3154de1ee953681670334059555d81a65572aadc0df2ab5218639b88609183054446052c78e6e4b1abd7c0e12f5d5f6e0b6958cafb3010479f566588e25992b57c0e12d5d50fe394943ea7e711c49f9533188e64cc28e7c217239d472e23891caafaf1af405f8306afab0fa48b691e0afa71d249f557d183763c9abc7d4292ca10ce619c978eaf9f06947bf57cd847a50fc2639658a99b0c5ca6657cba4f223e43be57c9a2de0eaabe3c63f085d5f160c085b4af870f7ca6c57c18a7e4a2abdfd28707615ef62998794af77195c32d9578af73120c2d7529585024a52bdbc2830ca95ed62b7814890472344411838486cf05bc09783672e255d66218975908655ece23580df0f495ec623f85aaae9311f4ba457af810655f435e80c0af5b010c0ab87b4af571c842f957a98d5e0c82b6ec0e5018a5b7499f46e58d5e1b94bd3c66709dd55be23e956eaf4b0a04a8c83a4af471a1c37257a18cda19bc279579f81da1304ac4579d8fe607dabcdc2f50ce15e66332866d0585103e2078430902b20543fb579781e24c4abcac0e70189460614191808123024c0488670af27128cb9b57918c0a137c229422b869e08aabc7c3370059564e10b9592af1b039c297578b8d5e125c3428670af1319fc24684a8ad7b1aecb5e5787866e0ce491457858d0a125c984978385d25e0607288e2aeff1224254577da3fa1b32bbdd3df064a45f2bbcc6fd0e021dc2465c5730e8e232c2b857778d7619c2bbac16d0405570e3e287d70162001c09c430580de570a17ec3050cda0bf25dfc6b90d761acc5df57738d2e22dabb8c8ff229a518abb7c0ad1e023cec2ae8f34aedb08cc110576b91ea22942f4576981c64e1abb3c3d107595d9639e858127b15d8e38588aeaec3028c894c2990129448679d9129099e4482bafc6ab0c155d7689a9342aeb710ec30b92a8824705440914887a4aa221c2ca505989d64244b9b90590d6a13baacbc4312e6e103c27441138226565ab3bc0712ced5d6634585f2aeaf01c40368202aeab11a492a44b5896a029aba9c03708ca49523dfc7bf01395c360cd803101ba054cb8657518366080ab99d2550fee07e2b5cc0ed2d714ade0cf807d01b24adcb99574f869e0e5aba6c5d502ea16ba165c74f073d0b06160866905955d2e0ba96f8ae9317b43285747839e5782ba2c60704ad5d0e0bb83a4ae834abc0fd573f833e5cc2b9ec47d08655cee23b8454ae7359a411f569fad3e07dab31c0e9014d2136b31884ca38f04848e381f6ae6f10342388430ae6b11ec2d3573381b2129c04e573180fa0272b97c74b2ded5cb622f843ca577054c0da92bb02755cae1428076906720cc3ef57298cce13cab93c07b019a02c2b92c63d0d021b8a45cd5e3028d0e560fb88b907295c8e0858148ae43020c07080a6ae3f55f41fc96ae929f09fc8d0494d929e253403b571d8d721e7a46cc08511b15c6e08296e2ae33004c00d8076ae2f086c19f57158022006403b51bfa37e04a2b89c10902510d961b2835b0e0d5c46035806f0b5d5c3e035806d06b20e72b86c043036a495ab85c00701395c2609591bfa37e0422b83c4c708615c161499518ae070d6c11f5701850a1942b7fc6b50c19021e04380890ce15bf60e08080adf707749e3568b8d0e5a2aa81c16b2a055be601c80e900ed137626e84e30ce110a622e840b087a10a440c884cadef1ae43d056f587fe094ab79c70b0ef55bc634092d4acff1ae4b3f879e89cb1394273867085d30ba41788670addf03ec1a781208bd717ac1ba47b38f6620cc1c856ed80de01b421996eb805608fab74c26906fa0e42b73c45708b201bcb72c02501895b8e0b88128a2eb01bc8ba56e180460302115c25f042208aab6fc28504fa17cab30c0db2cc11b6625f86d90a615b7604682e90189460607991809193232473f819d1d115b6e3938725047d5b6616182c901d6029a44ec5e5113a22aaae6c0d52b9955c60679570a6bf14f49af56d78092016c1838320adab0fbc57e56d399ca5b461f48c7c8143129c06c80a0ad9f054407c8138ad9b18646ce400d801a089ab65c0e101060302b64c03d00720b22b63c0d52d8b01f404d56c382e216baadac0732b695b0623d8432ad7f05940818128ad7b0ffc3d056bb80e208dc09756b98982029aaaac39f2aaa0e9294dc21125355ade0b7958cad6b03941768320ad67006402d80a6ad635a6409456af81060312b50c0d500fa5a82b56c8b510760ec2b55c06d00d60e9ab54c07300ea0e9a461c67511855a9e0b381d50405220e0b6812e8b2304ec4418590ad4b041409656a38c2a36a256dc6190c3e)))) (q (q (ReplayFast.packedGroup 6 0x498cc4c43318c5e49ca197c331065e1e8c3fc822688f3583421b84790dc164b634c86770f0164ae2999350b253481430159279072649a37cc6f911a649e4c93c9012c3d61fe912987f11fd649605482e4b24714cca6158b1830a538cc58592183ce078c04580c4af975f2c8a5591f8d6248fac8ed0ed21ca152c7c6591b80f6033404f57ef8d625fbac8cc4770ae5645e2ba85730a82114ac8ad6af03c15e16bc292e0853f15d42b985430a82013c14f4c01864e3002c55c0913155644e3a5879cab3f01bcacf59118a96434ac87d36f106d64360c0928ab2170a5c1e65909815a3cea14fc29f0ce1525620d9494b20f1d2496759058a22125c2655903830a6172c80c4b70ce163fe9c5813aadef0ffcb7b58fd8122623274dc1ab1d3563ee20d943eb1f35514add58f787ba50d28b5c4fd22d620dac44d7b909066222c7ac3fb273d582e39a960a8c171acc30558f38e66558447e54c98d225322bbfc47b086d22f645e977eb1e31d2cb5e58ef8e4a63b634485f8b1d700fc01e85f8b1d31d2c2b853c98a7a4f229d9d6a92765639ea75888cb1cb569cbe8587b8a7661eac71c6a1092222d2c70c58131bf23f4c68d8d10a9963763588408a2ff0ca438a917eb1b706042db58d98e2a14ecc40517f8a7645fac6bc18502f62b62b02c2512c0910ae2f0842ab1ab109cbbf4989823e2622c69c6bd09dd6346309841b0be1633e2049420b08f143cc2343c9853a0fe41e458cd8e8a182ac65c15b0a9d632624488b4a77f19fc35493beb18f1aa445a517f8e8245fac62c18130cd630e026804f0c21201633782c4848f091c40287dcb0c71a5cc3158c18872180a2a3c735064a151a431c8630a1162fe34b86190e621802c5ec50f09d162ee34685f4a5634ac40fc47bf80fa03540cd87beb1731a2c2f858b7806600dc2a858b58c321cc43ab58b388361a2c2fa58b1830a619ac57c10902594b96014802b25c9207e43a881e853f0a7c14d802cb15b13e4bbf58ab82260632361c4270e32123433c88a510aa22d495a86c3095162a693a88d6816f02dc07a58a790ae545ac52c54d314721d43dd58a1a50e0ebac4fd23930b923f638788fcb13b16dc33083aeb0731c3cc1c589b8a765252c3fc70f30fd626621395fcb12f02140ca589583026172b48d23922de5a42c49c7eb035962460e88202b11f1af427448fd8e6623f2c46c1130329622e039988980e21952a89d85d2a2606c2affc69b0c3e19d421384f92bfa57fc3645887af7e6172c18c181306162160c08b58b0634f2cc2e582d852660c4c1691cf0585620eb5296bf03c5620639e88d2a8f7202c45182df0d960904a3d587f8e626072bfdc3372ff561b634e828b0cf261b2c3ec6b30e921832c3dc5810a9d61e614388b4b0ef1ae4c3045478e1e151a218c47b08614ea621d93a911ad61b6246986caff70a54bfd5861892e6182bcdc4972f366182c3ac03d00720b0256bc17b030a2b5ac39c2410c19065e0128196b0df1044c3754978e66525ac38d43f291261be23e8430832f00a40cb54bf8e5252faa75c73529d55aaeb5591a4b0db4794c2e57d1a0865f447e6586b83423fb2c34c297066a0f641e5542187b25082c33c53d30cb12442dc5821848a6082c31c6190d95618628784eeb0bf4694036945090471cfc1228822b0931c64213984930bb14f4c29585b8e8e15d2c2cd5193069615e4528855268961560d381a91d21614e24685b6b0a3021c053584f834e06a4743584dadb20214164584b919e227ac24d6110bd1611e24b923cb08b1c6433a861f0a7a109c24685e32c2216dac21c63130831d143065209804a4822c1fc3f9301121ae02b886b0a1160f62f985f708e210343458430b07701bc0398202b0731ccc2c08758b06f184c11185f2889b013c226802cb06b03bc10158338226063ac18c2c72e420bf2c17c53d0b6d60b61639721299560ae025804903cd60a603580c499ab0c9466a582786765fa41e658258862608eb2d86530be1608639886970c3218049eb8756b03f00942a2581d8a7a23428a4c5f3229217e2bb2c70f2ec9606e05f81e4b03349d43015817862e47bac0ac72f0e7237fa91ec6bd2479236e14e83f90799198e2468663116a49e444788daa423480429f9210b027485c2da54f18c3e1c3433a95f72cde0c2448194f10585604623b8654b01f1a1c373580d9016209aa0fc295283d602e65483e71689581635b82ff2c0a1832c04c29d2381601e05c84eab00b4e6c064808d0795051e0818146b00758b40a5816506dd329e397873b194d600633d87130bc95fe618b97f8afff08c49065453891a514ca1257fdaaaa0db2bfdc23104415fe614b86872fee0b1c11185e50c265e8c291852b2b11480e0be9202afef1a1cbfac29705855fcebf495d4aad7187cab5966ead5b0a2c35196acabef1a6433a966f0c3e57da704cd111586060470457f18c2e4632be4c8ed0cbe5f22979d2f325ed5fbe14986870ce15fb60c287930f22197c32e86f325155fae23b8450aaeb1a4cb2c9575058d5fa60118027031d5876b0e86caa4cb1a4414b9264984730d42468c22913b19d430a889d2fcd57ce3b985d90dd14aae29492aaa4ef1cfc12292772fcd537eaf9926929bd5f9e30a918cafcb0c9c1e8944cafc70e3c39a8756abdf191caf751b384f246cabc7c6772f1d5b5e02f96d6a7cf) (q (ReplayFast.packedGroup 6 0x5acaf18144b1a3106c3099388ac37586c9a357e38e1e629430f8d44af870e3c5ba55818e6a1d641c78c1b2c4e305aab2c61933214b8e19492e2aac3233c46f886d31a24d1a941d5612c4d298607c95808a8f674c53043878e9a6712108d283070e151c34882110e121e22108c3870d225f0c10889010e6a0ca4cd499c284230e1c3488a9104225f0c60742119202225441283e90e6a0ca41c78210870f0e1cce583d50e160fa439a83291522559454a438787d21cd41948aa11ade53a46c64211afc60e1c1c28265042157ee8a6920f2bf559f634386b12cf902e605c80f4b3cf13f436659e58d321b22a5ac81503ed1f7e35794b48b23055c2c8455989fe134a108c901112a1d6447f914d103a0f44bf2957906a61be41aa82110ab21f7c460576783025d9ac64c67f3191678e33e99e18d4e0a2c45a59df8e225f8ab13c70d2c4d677606d9256a9d31c3ca7459dbae420782cecc40303c94e4e9c98794b25764accdf59d78096050495559d38d225f0a403c6bd100d08a6ce98aa08423084411459d58b0a1732bf6c88b229e5fb2ce9c1811b19674614986b1062e0bface7d279120e20f490b853f0f2a19742dc59cd8d620c02ce5c7350e1666c2ce0c61911ad201e05f830090030c5c124c68325d908a6403880104924ebc1144547879e1cd42a399cb0cbe67048f059cb87d21e3c47f914d28c62a440c08d62b3930604c2959c1a4f2241c94145478a8e0f3c38799c10e6a0ca41f486f90a7a36322a3c3df0e1e0f3c1f4873506521be42a3853d182566a638787350652207446999a90a7a2a52ce3ca9333523042ce2c44f0af5670e609853d11a5670639a99b0b37f1a943ca59a98e1e0ca4cd459b186520fa4bdd877b336266cacdecf8d1eda06740d48f5b2b123a4acddc293060166e63a686b70c1966de0d18ebcaf671b2c36497b30ea966d629186e8b32356648c658a5884e6292ca6c43909a5639e99b920d329a00b2c70d10118f9458e38798e0a2034404cda916307fa2c7c2e0874f1b06639c6c88689230a591c1dc8c15073e2a5c1c7817d2009639e6c19101336a458c1fe8b1f31ce35d4cdc8a96b1cf360c8b193630e96354cc738d412bfe491c6ca58e78a7a66d42e0870f0d1e591c60a98e7106d458e6c1853d1b361704cda873522021c3ccdb8b1f07f22e8ccc8890129d630548b19646b37314f439a8581274166de29e873522020f8c3c888ff241e539c54b59b599ca0ca439a910107c61c3c54b8d8329d314f4a7459b3af761e02ab2c53d2ac966c6476865f22de4782ccbc70f332d66be14592e8b35b1af4a6459ab8f525092cd4c38f334f047c1e88354a53b0a2c19487350e1e14ec469883911520eac0d0929caf0b1abcbc259a5821a0532cd1c6870dc561ce359874930e5668639498deb33f1aac9ff599d889a1842c91c17d32461e32c3dc70f30f5666e33b8778ac070cd41b981052c0566668be9424b32f0e3c19283d72a4166562248418b32723cca3c5525aa4a23cacc8c3f32a4d637e2c0870f31bd649e1f397e48a8f0e3c1f483290e5e151cc93598f84fa5e64b44598d848a20e44128384b317009c0c6572d90965cb2c0cc16b2f715816af1814c90ff606443f429b85365812cc4c1412f71661e30c98f2b303186445492ad23195a3e1ea917ea84f509c46f55fd8d325e3aa74c18129d157eeb4783b2a92f187cafd95fca20344042e08c7d0e1e360c29e9447182a0e3c1928a97023e582c40d8355079e4992a23c3db238219a4b2353a1826e05f492993a10b6544066c18ce5220214f463e8d9b07d20ca439a870f330253a29ccc70f273144066728c7d292e1d2ca2392850f362e8c6c98d9507ca091430c91012126661613c8258b3070914c5f598183022a5aa4bc74f0b4a525c6ba597f87ce0ca429e818532f616e4cbec66122f2455aab2c8d111a623fc4799564a92f31f419485810a761cd438790fd0f76233c44088dd292e0df43ac597b86524f2acbcc72f249565de93899758a664802cb9c72707b652f2cb8c699240165be0488194a7a34f443c658f38e1e14ecc79596d9f1a5a9480458e18a766382b31c0852cc5637e467886d11ba637acb4c6a532d165ae399929caaf30fb4353828b2af165a60bd83ef22a345443c7529d8e1e14ec2c088cf2539659e3539262909f213c418596591a6658e44685b0b2c3153c9a685b0b2bf240493054e9a796234c2dc883929d1657627a86e8ae83036cba048b78d52122445b5137830a44dc41e9279242e23e4cad58c78922631acadc77b0cb260bac9fc53d023e1c3c193818107a264fc2db866122f20ec2cacc0bf03cd46668cc8900b2af19b4163595589ea135aca9c6810be1654634382c4aacb55943bc594fad5e0792ca6c44d329710b420c59498d4a1e32ca3c61710c1651634382c68c071a7c301528da41e1e9c946982eb28723dca3c536ba6d61df2ca0c28b076146ae13691aab27f0c9c387888d242e21c440e854f06aa1d443dd593d87aa1df29ffc7330b0214ec43e88950abe4ffc47e57cb87a65f2ac9dd1d7298564e633a88b4a98f45bca6359378e965af4c9a582d862e60b2c9ad913235a490a1aec35d0e0d64ce01e803b06e564c61a0839ea88f1aeca23414782ca051ac97c44f0e9a1ad49f558798f4e4dda9a2c855114a19f4c3c9344a4c7482c47847f9acde) (ReplayFast.packedGroup 6 0x68860398071343f193c3b948458e42211293ec63d0dd12116356874324f918ae422862ab43b23c4b0894c0a8331c542c4872f2831540635c84e8a6df11d422a53598cfe1bcc376936f26b14c9e8fb95010f22485c3799358a4fb1a0431e9725264e4c6c370927d0edd5cae240972ab4373cfc0dd8fe6b4331a949085a178d324842d0ac4fd0cee17344778778b4271cbc3c65a11884e3e5ab46c837023e14f4b465a0f8e3a4f42d06c3250e3a2342947c793251e23fad05c47f09d556fe3d3877e98d311142754c6598ca49cc634529b8e1e19dca1388fc9007217c26c425f84be4a6a3edc7db100656fabd4c07b015d5e0607297812f52031ad04c14b028a1d1caf15a038ed215a438351af82da46bacf9c33d07994e3695a8427314d45062138e4c919f160446f88e7241e21bc3d594c330f606642e7480f919e35c4551880f1b7266846788735271a045c08f8c21066a1c9c1b9836f04460e2c8c28da522825304d045141913e22944729140a71b35c46c7853d0e1e203c6dc99a119e21cd4d01886d10ea239c9c691412c1630828a0d2391b1e35c48a08d4b30ba05e4a9151418e1e16ec8a08d9aa71b233c4078db9334233c41c5938d066a1c9c1b6822333e668266a5868f2c8d67ce43988a51ae25304cf95a039ae214f4467870f101e36e42a785510b12366c2dd8d4b084e67ce8c28da4919f35c43878aa3101e36e4cd08cf10e6a0f3c1ed938d18420c94a90881b1b1e14f446759e980d604aac24c40923815ffe34288db2512647a407c80f1545516628886af249d203e38599a119e2203c6d9867728b20a5c34987792ffe23d46af9275236a36b4cc18841175d5ffe385880f1b6619dc3bc8d7111da48e4479881d334233c4ccb8c2130d205e4c338d8ea8730a74a1c54598eee1712407d9a119e251644078d4b0cfe0f64c348687052e05e4c268223047a36946c798491ae15fe629f9350af9b1a14c8f480f8d0a67a42919459334233c44fa89f307b25084c3482971b1e203c6af84912f9a1b9c18b84090312575c33897ff05915f36cd08cf130d2363c0bc829707b21ac43558baf1b5a5f346d28d712fe24af4c17480fb34233c414b86850e161abc24b91b5101e36b46d2867b284a670c47a8baf114a5fe2cf4d459334233c4cf48d4b07b261a414b9a090d5e125ccf9880f340568266c781791abe12442da92172f9a23dcd01d4251b4967ce47988950d0a366c39a85110d5e1b8430993471ae167a625187770b855166610938d0e161cd46c783251ae20f5ca90853d28b1671e18b82c4b37f0604b3959a1842208d46b852838d0a4a0acc7d9ef0ef5663624688b4afdb0fbcbf65987863a663ac9ec715327910ae234842ab04f0a84c13413f80ba04fac83c739337d530638c94c08c071cdc30159058e2a4ddab81c68532094ad638c92b4a4cb0f74932421b84365c0ac6fd1a100ee01242754ea18d3a3a829e6c70d279950be388942eaef71c5cbbd58a580da1952c1ec6850dc55bd697192ad33055606194998d25c553a61e88c2133a636e2a4cc6fb248d4e361c78c20a53b11fc297460b8e92182a941c5230dcd134612284d0a35b144427451018f3246b43ce507d80e667ca62ad593307908d6a7482350a7614f46b9423598aa08d43878735065245f4c9e877d07a6296a62ac23529d21cd4194870f3332234c479993d0ef219cc54999a1153108ee0d29584846b1c3c39a832911a2233c46f881b2dea1d641c79581047608d460f9a03182d08d611d958106521cd411a907d33a6315211ac23b2b020ca43878735119e21b4cf4881b2dea153420d88d111be1d543099987220208d46d151018e4e4e34a0a8d9ca0fb36c46cf872731bd08d611a8daa8477560439a83290e1e234446f99e9119e206cb7a87550c261d641c7886d0a9a53a43a785dd2506185c2f094992202169494e907d314a08ec60c8375320d6296cf483290e1e1cd4467881b2dea234446f87550eb2184cac0861733a64a72bf1c6ad2c7d526630b870f314a184ca4c86ad2c7e50546a154999b6216ecbf1529d8e6a0ca438788d110f652645508dab16521d2430584390ac64a141be83ff253a2eb2ac0c3290e1e1cd4467881b29d25602b7ad4e90b0256066bf99d3338d5586ad98b9e98ab368c34099a08bef186430b8c5484771c3c39a832911a2237cab09580846b1ca4cf487490d661c3c39a832911a2233cc79887b10da184c2a6860b0c1a106c21c85f70ac608d411d8137250a5bd45945a07a41e499aab0c7250d125582d02c72522c555862c4870f11a25582d01c72531bf1a24c6f5a01808e010c2b159ff8e4a1a248b159fd8a7a14ec71559c5b38a5092c75c68931d567ee033803d007601941d2836ab3f318bc2fa59c58c2e6712cfbc6192c5567d605f9170917b122445e59f380d614c2cf8c1ef20a1586e34b86192c3553a6cf4961529d167be93492e2a9d353a46c494e933d267bc9bf8ba0b3df2a54387832907ca0a2ccf78d8d07aa19dc97459ef8e1e50546c39821071e5596ce98c12a9d367a4b0a99e90a7a1d2c387873506524dfca0a879d07c653a454e8a4f2aca2a6acf6c32907ce5132cf5c69b09fa1b22cf4c2111b1e1c3c108873506522a8ccf599e91b7167ae29e917d327967a61088aa30e6a64fcce5d9d3184167169e19346b387509443c97f0b353))) (q (ReplayFast.packedGroup 6 0x62649629904a3ef48b463d514587e63182651d1352459213e68782111945142e35784e886670b849058ba50e5e0ccc35299ab0f190cce19982e124162e9433d91f70e5e1c242858211284a52cc47683f3226a65e46a68cdf1ad62e7424b97cc8a1731dc199c2e124162e9433d91f709461cbc1a08709281a5b54cbc878d0d4a0cccc7084c32be2506447991450b9a225406e87590eaa057c31186250722213c285433385c21cbc90596d50f1a1a9c352940d281247dc1998c93308e2e0ab6acba53356482aa06c2e10422482c39794090e122e9433d96d4a81748e4a05520b8e4e0b848fb8d6f241635fc29d8ba50b02550c6d88d8d281a0ccc37d975b1aba611cbc58bad052e1a9c677822932ed5d6e2c095431b6214ec39786a532925d6cc588900a81b1cbc6cc97a31aba5164309940ca62f1694897520b8e4e35bc8fb833305c21cbc5d286ff1b1a321c1088cef34964c5c6ae86a533c6236c0bc920b30cd678e6ae8c871b1a14f439799e332554c5e39798472956678c5d68dab262e1e5490297f0b4971c9c1708c87042233bc6c68d6f23ee1cbc5d284c32a8636c4bd18d5d34730a5cbc557a3906e514e2999948a3ef1c9c8fb8c8705c247dc3979453281231eaa29cc7723ef0b8410897a319be68e4bd18333174a1bfc69d8d6328a647dc0bc922d11b62e72d1cd9b12f470b843978ba50e4e1bf437d97a31a9236349e493f124c615f46bf869f0d4a15c46d5844f1ab9678e1f98bacaf470b845d287090e5e502433d82112dab52cc1f1942119c546ae1088c9e89871624c70433389865b54bd191ab11fe483ca61817930d1003e199800ea35746ac3938b2929da321a261d1ab09861c9c67758b1b33e36aab6ad1ab2c1f1c9c6c651ab974a66ac8d555f78f4e5092ab5c3f707e628ca8d5d7a305c21cbca048c7b29da2c725c2c3f51709162e35286a7171d130e170872f174a0844261858b211223b489a96d50f21162e1d4878b0e4e162c8abc405220527b624499e28b170fbc59444c385c25e8c5d2872706821c24d1c84c304221cbc59489e913da36c41f795432bee55ac461858b0b1a037c8d544c38e4e68e41e782e12f461cbc5d28aa122ae35242618bad32ce3632261c4270cfa1a1cbf783170526121c26182c70446025cb0794c0a2af2ca48ab88411b1a62c46ae515796520fbc5d6828b22ae3632d1cc2e10e5e2e94384867b07aa52cc1f78a34b38f0c2494157a38e4e35bcbd18b18979b1a643538bccb3631c9c6b757a385c21cbc5d287090cf652cc1fa8c76aa871cbccbc95432c4d0b8617085c90e4e1702a98c67b2be14db62bf9530a68b0fac1d74ca7916e214a170c723349636dc1708723194e356c5d29a390cf648546c54ca78e462e94d1c867b194e1c24357884124422a7c5d58ced07da4db40c08d8a85c31c8c6cb87231ada2e94d1c82e1336112be0c89589052e0b1a170c7231a8e68e46538ba50e460b8445294c10446109c42a867b1ab61a942448687319212bc9a28287012e671c5d542e1914a2e9495a86133472202c33d8ca70e461abc28c86872f460c2418b8bab268a121c17053458d4e69549a242e18d4e46dc2778ced01520fb41705a5587b267846765a5381d65622d28c179090e60ba936c7930f22197c9365a4f884e22f2d26c28b318d692ea4c8ca6b4934e4441b518f87aa463a44cc86f113165fe3a0997eb14f194437454e58836629a8abc17b2986224c90b9279120a455c37a94e4b14f14ecc535a478a7a109c2a85a378dfa1bec2bd58a78afe153270dc6a5091255ea315c48d0a7a19f42139a1d11e24f24447888d114a215445a8871256a12bc254869f0aa209ac23680d902ba18aa418c427314e53023ffc7ff106121fe43f8564994f329c3918d8a96c718545b14cd18c9644ca653da370e4668e46538e1b28121cec6684ca7b48e68dc3919a39174a50944769135194e492ad23da39346e1c8ca049a458e763212d21c739281168fe34c8792b46f68fc3918d5b346e690637d91dab47f68e45d2867b0e461c246b6990f1b15457627e95f111de4572d1cc7230e4e36d29d4c73d2751082ea8c820aa9030ca4a405a378e4636dac9dd93b2be168be95a92c50ef568b6c6399b191ea50928e3c0fb02b2471a9f5c44b27d52e963918729174a3682cc4c73b336123a691c916f11d12e965d287291acd2e96d168ba50e5e68dab14c6772be1332e939962933120e1a5d2cccb282a2e92665c7291995471635a91c4974b68e45d24fef8d4e0a2c1f683d51fde64f25d2cba50e523692b96c6a30e6214f433b8619346268cc3bc957325360114121858d11ea23cc16792751146631c45a8871112a17fc3648493316e5cb4bd94553806600dc2a94ba5974a68b439487090dfa367439886a3347e1ab435c8d9f1aaa1864bb28d77345e63a42be9a32b45f19dc21c9a2f0bfd68fe37d8798b47b173c2e6815f01ba1ecad1ad3c332092e963949a35174968ee2408650b46b68d4d1c872919961bec35d87a0b46b1ca4d1c9a3507f63692d1ada3519cd68e63948d850e5e5024d164ccb901e332ad1bd4090e523612d1ac23518fd68ce39886770c3258cad18c677317e68be43c8778a8cb13f4a325a2d8e521c9c6d157bdaf7a49c2d15c491343168a61fe879cb44f1a6c34e8bc4b44b362c30f8d84b447339c66f93c919b5) (q (ReplayFast.packedGroup 6 0x127c05e84f299470f4462ac18128752f56d2688f4974b23b43bf4835906a0ec2258c28b268912ae25886590955239665188ec90cf475443386f12aed219e3c786ed23a921361f496508fc319dc3bd47a18e76587a393c67d0e261dea16fc3e525c6091496c82de84ef003cac9825304ee0db2391c36d04ee55522f1c00f06e60dbc13e94508b1b48e489a85b50b66197437987948af31a848f445538e3a047c1ab443f825a5a94a9a4425a26a47d220fc3d930d20cd4a5f96b727290de6a1685b486671bdc37983ed22da4972170d7bb33665f243bd422783c6022c0f342158a265a4a0f8c23515f90406007836d06ce0dca07ec7490d66182c62a860c801f0d0437d8709174a0ccc17082270f4215e4399853b0b02154c007867b284a666447a88f311da2294438887d112a48e4212854d0a9e1d643aa9627083e03f40ad86170202491c59241838abe494c21f83790fc204e2080c8370a76157ca61843f02fa2132007c2e1174a1c9c5ea800f0c3e36c2007cbd50aa60b843d082270af20ccc5d287270e120d0429d85810e661d5446e88673402239445292b511be483cc7989e9165235246d8946b0cea525c0f892530abe179420f98e1020210e410a800f30ce16e46ae84870d7262f2007c183030a003a2a9c5e30bf62e9417087a1044e1604b0794190b1a154c6a8867b0e661c24a1387090eaa589c30994591b11189639987590eaa0de4bad45e38e4e361c6c68ba50cf61c2417082270e661e842c086172c65154e17087a1044e160429d873306662e9438483412c1e154cc7092a32832178c43e88950abe1d54b1384390c26182c2c697e31c9d178e5d2960f0cf61c2447987788af32e9417087a1044e15e419986fb248e178c1fe8d1f0c3e4a6a2f1c2e1044e1ccc3d0858106662e9438492850e5258c4a1245798df61c9c17083330f4218941138581174a1c242f186230d6615e2312d6370c45178e6d592a31ab9154e29d87330b0219eca98999911ea23cc47b88a510e221f444a87ab084a154cd00856111fa60e4312837934790cb667482351901089e19982e1174a1e8411398e10e4654c4479889509860cb439a9627338a1bec92394408b1b58846df432d974a0b843d082270e460cccc7099c5282a3202146c49723590a2682a8258844f32c43d082e10e4e188c1448cb1258a0cccb0a82270f420b843848d1f051a08d4674972d19c50a3617087a119624b1419996151a3e0a24113870919025cb463d428999620ccc9629615044e1e841708ba50e4e1c2468f86750d3a188c90593af2c420c2ca55828918c231ec2f18c7485131a7430f86750e6a08d44d289a119c6337429e9425345a557cccc88f511e60a24146841f065a228c43888950f461634bd953af8cea187c36595f7118932c63918709174a0b84a1288f5114a0ccc9629615044e1bec3cc94150d2a1ca4c008223196255cc18493ae9963320cce18da68e53187c30b8da68e470ccc962961519620b8419992c50e5258543918ba50c3e3342962c6fb0666491c96287a1177e0b82962d2c5044e1e8419982e1174a1c246bd920b1a7a35cca12972d11da35e491c86b33355347e68f8c82a75f0f64bcc4cb18e4e36c25dfcbbf19c12f56a4c8332844f0ccc37d9247044e1e8419982e10df64ebc5ea8cb1243a08d468d53af97520ccc37d921d326d347e11a8cea977f08d463c481183de2a5227fc4ff1969089e3d0833305c21c9c1138bad0c465f746bf462399de08d464344ff846a347a113c22705c21e8419986fb18f62e8411a921d19c5089e3848ba50cea0b8430f942511ea22942f288a30682188c34d84912ae61b2445a826709fe2044113462386661bec17087a123b62e94a1288f30a7a1c243cc88950d762efc5be94d534620ddc9d7425f808a097a2f1c28b3459109621286230bc551066bd96d51b4d493e356924ea43333fcbfc8d0a91cf14fc0c285b88f4351045d299b10cf648643848cdf1ac61e845ce88e715211e8690c8cdf1ac61bec19996bd163206145d299b128821aec248867b0f420f8c8c78a90a8833534d2083328397072c2dc540da4d24222668d41519a1461e0c28491349a20ec447918729a54a8e399843b0d42503290cd21906661bec9238d6a8397224c3f781caa4331c9c6b7921905c21a745d2861f0e461c24a12957311ea0c244529801052e61a41ec822305822364aa297e106d548665ce83330df64872473c6a909224862437c73325451d7634394cc8a0f199427441f18a7a4dec33a88e511be239c45288a3241e21bc3d585e30bca16c42d9854f0b9a173c212865d01f6141c0f886cb0242099ca20422784ce084e10982268b1b1634c65875cb38b1cc4ce2555f8cf6557ca125a5189661b82d25c3d51545678e11a8c9c8a5f1b8437180f30a5d66aec349a5123f54f6e39993dab28f34dc11a8cd8aed3073cbb4433386660b84c58c80f19115bce9e196f2991b08d46465899846a31cab10cd3b2c420b84639823519b558863938d490666352c69d82e1174a4a141fe96d51a7a2c5463981370a761ccc2c0942511ea23cc452887d112a5884badc5630c2610e430556d58d66490a0f6c1ed013206bab10d2b511fa34f28a2c3ed228952ce47a88f324ea2254ca3837b275d50de64982111a055066213990527ee50daa06c6172c414b163938d7ea417) (ReplayFast.packedGroup 6 0x9544bc802f0e6e274c4fc92b5142900be51383ed0d4e0a2cabd926f113e00bca93957912061bc4193927512ee24244bf8981091e122c2f2860104860cba4bdca2705160fb403486830e3e136cac783cf0d4e00e401f82a70c121abcb81867112f2121cabd4979802a019c3658255144e25e419395790e6e274c33e89f892f325dc33e897e8c13289c1f686a70f2623fc907914d229625ec4bc883712f914bed28852e89b71aac31992eb0e8a4bdcaaa964b054e1db430485d309b612cc29754d98d065362d24c6cb00c6019c1ef832130e967e638a95fcb20b1b2c0318039007a019c349829706420b12bc7c11f30f5219e1f68866ad935b2414b89a2a6071aacaaa48678516219a4e6c9cd34e54b7638a9a489f3b1a047ce49cd939a263a7cec03d007e67e2513c6cb12a5274e01f92cb25ee289a4cfc3252565260e34c83f52f1d24b6496811f130121467b48f9d0b963e82365c8510d96274c98192dd052669cc4cf898f13c2268c4f5884d0f52260a428c9d307be21424c1c983007200f43f09905079e59644da49cd8e7650244e649838e321c544ec958f13d524c64c1811f1261274e4b89a730d96267c031803b0072004c0088015007a01a414992dd13c269ec4ec9a87136a1a4caba82c5079e0c24d4489eb34e216ec48d89a3032a21044e689d3023e26e429a818109fa3d5ad44c6750d3200e401f908911ea228c36684f50996125c4dc9215139969ee01e803f34f56a1ed39803b007e109c48d811f1f2d6a160328067074917d634085f48d974b744f08293133e6a144f2870b007200f401f86990cee6a1c16296c906120f3c3f088f511461b2c309861f0bea2762d43da73350a2794349868d13b2482c4da5a8593ca267c39789eb00ca018c0338069350a25c44df9a71139a246cc9f89a2b50b27ac1ef99fab507563c4ec5a81871e0c941a9413d808604f2b79c70b06a20d3cb795a7f8d0217e2adfc67f2b7d69f633b877e9f6f07047dd4f119fe23c447db499f933e4e0c4f95675acea16ca8aec7432d7926c633b915c926f26c449b803b002600440c081951eb569ee390943c9ec31a4c1624f539d123d840cd8f52b4f302fcbd097d6b4ef10ec891499f933e27928ecc43b23b1267e4cf9a73134608d44c75a758e6218649a35a7380ca018c0338069137d267e928899eb4e30f7442856358e1658d24cfc99f101e28ba981c3d926051f1e03d80cd0f8e5ea2d37c71926f169b6229857ab46b68d447e5a33898668cac75c677244d563e39298ea90a30a4c34896c8887b0134024866f0cd60c1a02bc40b00ae2144ac7843cb4d709e423b86070c9d205640a81faadcb062419e88daabcf039c23984e12dca114a3e9d5e70fa65bba187c2d5061d69a65d79a6787de2e32d32d1db282a115ad30c0d32ea55a7ea9d800f2e254abe0da81532d3d443e95781f6a2131cfccc84053a21e133c884405180a2014cd3052d98e760ca496c5a61b4c204ead31c40b0879091e1238138b4c31f74423843cb4bf117c92a5a5d88c64952b7dc0e52df5696e3d892a72e63066cb984815902a0c3ad2cc0ff0b2146ee14291ba94c305445305a578a761542d2ac05d04195e5e2ec97968f8f1f1c04d45778096013c2bb5a4b88fe5b0ad20c8df0ea968f63f987fb0f9e056c134834f001a0482b7dc2ed2df568be0749a2d82e66242d00c0e32349673e0b99834b38b0fa45c654b581b652d418759b381c65dd2c6bc3b907c16216c6b9885149566c60ba85d5239166ae13c82569a6f66ac1eb83d11a6d66ae57883d31515651eca38e20b2ab01cc03a839cb26f05cc1ce806d2b755dae33d87132ed65092c99c55d110d32a668a8ca93342387ac79c3612d0d634ec588db6b19733c4d258db8b0871c64c2158bd899617128cac1d72329619667883e51911573695395ccb08719ecd1756f3ade61d5ac06c27904a955060b382029be71a5c34d8df28fff01bc036864e87270e4c3ff9540b003175410357edae225f8623f85349c27384c6cb54d38d62534a4c4c989126d54362cc950cafbb19a433686e2a97b003cc9994bcae835d0446057c981aa05640d281f69c27638470957b39f223df416b8ef4a52f11fc94b57a78cee4852a6dd1d729b55e6633297a6aecf11a49c5575b8d1a18c4bd5572d88fa565ab22c72f0e1e130ca059644aa4b54943bd57298a7e50aab6ac6470c9201dab49c5d309d559ae3329728ac67143c27556278e1668cab11d12b224a133c79f56218d72587e24b84f2ac1f017403095fba5f616ba930d26119d1496e357804f0092125c92d55f78c6233a2ac0c6a534254cf699e9066aaef1244908555f88ea11fc27455558c666332a9ac3d70fc1534e343831725261b9c0549954929f00f44a754cdb0861a3431895932f5552fe2ae8fe6937f26fc4e18076a92f029c3438086a37b11cc8de853109b619c2a35d25f301a0b92a20c3272ecd499e2489267257b4af42bc542d87a25fb2171c48d0b690b76171865f05b90b7e35182de90cf1a9c43354278e72673aa0cc3e922fd503eb1188eca75f1244bfc936709b13b4e0d28ed2a68b06dc79552d98a7e673cafd83b311fe064a962c53f30c94a8e24b98d2a4bb48949028860a3d31ce43ca51d586120bf22bcc73d0af146b639f9580a0ab14f4a074dbf8e9a113c35a83870e0e1844af1966a9963))))) (q (q (q (ReplayFast.packedGroup 6 0x50c2bd495b8e161c54705495781aa5cc24a9c46508da442a49bc03300623a02499c1712d3d24c657e8b0b046a2c62493c895104a1cd41c799df070a184cc39491189121a6c269490981e25dd245ec011251248fa45bc02500520652365c00f07b20db2337c6930532028c162465582d26824007839c8b6f22ecaa6800f341115260ed93bc89ab00d4a8e42d19232495a164c83d24f2485c47c92410b6d086634882c1058e086411f4069802201dc94a82830edd019e00880f323024a543b740658d0218f4bd5406388265cea02cc01100964b0a01fc56d2b2200a422a403d833e5bba01dc37d2d9d00be38a9391305d005e31a86e08027199433682c88023004c00886cb12a6268c01d9a85002e00bc365803f00b227cc4a9898f06520f9401e838b24ee50544ee403d807e1b2c4a980110077263c32a8017007600f41b583cf281a4b8a02cc02f13e64bec4f0403f8026268a01cc70b2ae5005e008803f287e276200ad2e324d244fa009c011001e00ec01e83d922c1004600889b50d96018c03380590642004cc828064802300e44dc8a270a92195433c89710e2e1de427c86790d521224031806900b200e42518531002e004436580c5002a019c47a88ed10be228c36686c90c260b4426a8439116e182c16782551e350b4633c82d1116d17d633784ca894b1c5cccd4039805e27cc01c91df13c900e632a8549117a1294184867712e21c4401c803d058217d41e7868d0ef62764479861f112a677c4c748bd8a9225c400986cb13d6254c4d1898f0cee18261f294de8a9301644f044a580b227848ef865512e21b2c4f289530cee1c5c365801500ce1a74129898f071e1cd4c10961d13ba184cc3e43a38e226082032c3e130e901664b8802f13e6019c0328059074e1b2c031801500d2195438b895313ca0e8c30984a513b23e744df825513ba263c398803b007e0c941c79991048a422c2a48f74894b12944f245f5807200f483544a58746184c252898f21124f0ccef43a38bea276445e86cb002a019c1d1860913b90e8e3658953002a019c2fd8255074522f63658953002a019c3a4825513ba0e8e4c7838f074517d601e803f0be9195600989ea8c13094c967405980261a1c02c43a3848a41a2009c0130c020e8c009803b007a18241b589708c13004c032806733f60e9a1d1c01300ca00f403383410c12195445e9075069e0e8c86648bd8c120d0403280671211195630483410026019401d806712123e32304c0130c031c7ca7c44a58c121802009c3df002512860d281991d39004e00980172b1e1b2c00a806700d2094c250874930fa491c32a44a187ba019c00983cf002e563c034865109421a0c35686e306121b2c4a989dd1346263c16fc28b05bd12861ee8013079e1b2c25089e512a627744d196f5131d12864d78daf133208d450b4013802e1d0c38f806700ca0e743b8930d0026563c03484a12bf6193a250d415002f00bc4f94013805e1b2c0088017094a16ecd4180130d06249c4b589fd12f619f448892d5141a1284354893109ea22f414386dd25a524c6b25893092236a0c2dd802f124e27f451289110e32184c95a88a710ea674c4c49a46926300bc36580630022005c01f8069018a28342298052925b09142bc405380a63cba493c4a525f6004a488c4a5002600bc97d8a1a80276a0c25285bb2b1e00bc031801700ce01a40098a1b13ee285c3a191db282a28042988a1508a6193c27c86152a1a447421d8a10802700bc0098a25094a6924b268989126d004e252958f0026005c03380690e865054327950d0a8a1d0c9aa871f0f3219943c4870706b24c3a252da832b1e1b2c032806300ce01a425289651222249c32a892d0b76255a496c6cb124e258c4af895b0c3e19d401d803f308a4e34213819f1f29249e365802f12d6257c38685bb2c2a255c4ad895d248e14f42c0874926f2185c4b044a5805e1b2c00a803f00ce129451789270b7627ec50c8427248e1d2412a8a2b1336091484b4927894a24cc01d803f143269244c2811f0b7668444fd44a5b4e600bc4f999d32b1e004400b806700d22604251867d084e129434186ad124e123492387490ca24b5437186e1139a128427a86dd0c2e12a41438ca71411249e4be8926894b109c33e84a30d96018c01d80390022005401f806700d219544bf9363018a14c4a0a825513a64ad47ca8ee11e62444484c889f126224b425282d92ee5274e30f8617145125fe03380690caa109c032803b007e16ac4e6861f126225fc51049cd884e4b5a4c0c5bb136925f65098065007600fc034961512fa16ac50f811f12ff16047c9497b805e27f42138a1a92f312448f2883689170fb4145990c805f289c017848b0d96018c03383210d4e00e401e869130ea481c16283cf13460a1cbea898e92ef067c7ff491b801e4582484c60907461802304c03b007a0d2c1a68f728c0300ec01e907106a23e0a2f2c3272af100be4e6802f13d61a0cb648a27005e27342f289eb29b225c44f283270e5e55e41e8891a8bcb00bc4e689eb09b71a0c247c71f0f1100be4e6802f13d5122e4e689ea805f0f7c01783dd079e268c4b88a27064e55e439789e4865f0d3c7be402f87ba268c03486830e3e136c1ef958f079e00e401e803f12f60b14bee8613005e5c0c304402f944e0fb4353828b24de227c00a80670d96) (ReplayFast.packedGroup 6 0x2414a889225107a49b491b879124661ce44ef8ce9133a341a2c6c5c90b8216344de83dd13ad277e2e489db87ba17024ebc9052a2248946749a3f246e1e44919873918da2746637899d8c6631922c6c9bd120a54444e8858d10da14f4a889a3f246e1e443c992330dda1ce432b98b732760cc4638862b98da136c63743318d4e197c2e485c113ae0a7464184db0d063264659899d236a0cc4645862b1991275e5c384db1711274648292250b9227443c986991b4e136c2e049d1920a272e9129233199926f6482883d29c224143c94193acea0ebc37a8192936721b440d871d023e27e4b03854e935f0d441a3984b0bd126b6c5098668eaf1a7447a88f3114651ec44a86c906160c343ab875508d61ece0b187b2935706044d749a9891a58ec9bb496fa6b60604bdf496d8932106248cc37f22c1242e0188035006e00cc74184c71edd216601880371db2131c87247e7902e1c743f348578cee487ccb847e78a76628a2f3c23913b6278c42b89e91396179c4ef87e709b5179e4e5885713d227442f387e7879e24644de87e72c9a26822f3c71f230a1e244eb868f0bce26ca42bc9cb10b2215c4ef485993964bec4f88737281226f242bc9151379179e2f38857006200dc9e144ab891a484211cc4ab13c6272c018803312324fd44eb896d047226cc33f89a910b221543f588f503624f7c0bc818112de61a44d04239a7ea275c4b68239137a1c549fc93a084731c844858031006619dc4ef80650c7a5f1c11c99b528960acc158807714323a224d4c67f279d25b648c83d707aa25bc20f89a0922f1d0c3b849158e2a4e849fb999a90e718f4a44483184fa0e7240fc3fd246912ae4f489e30e3e16ec4de869133a659343c489cb079e00d401984ab122e207c48a44ab879e00c401a80370fce26a44b688310e3a26ac9d293a10cf221cc4d6885500ca18f425582b132b91f9e018803303024ea43f381b0a89714ac18f86e88a3b1a1c28e937925a9179e33a85e6a74b00c401b9517274a4e82a19c1ff040201da902c8d7240a4d0a954c69f08764aa2915c1372456460aa0ec5ed2059503631e96f0870321f429d98d907021592409c3f310254fd601a80372ed54f3e01880372a2d4f361ea84b0903f0c9c40f45e7806a00dc30a85e6a787140c255481f8a7a1c74c5b881f06ad4ef601a80370e3617a23f3c7e70a7a21c4c5b53a98de21bbc0188033030206c4b4887e4a74314f4c5b53918e7264aa9c6c77f23ae5fe294bc25904b601d40158452a3371cf421d86a1092214fc8cd84d28023004494b537980225b52422c01110894dd600897fea6d70044c6f47df80221f7a9b3c01131cd4d5e00899d6a6730044cce5337802265ca14fc011053d1136008844ca5570044955530b80225e1a19cc01106714a560089294a30300448c052df80225a028b4c01122d14b5e00894aca5a70044aa552cf80224cda961c0112671105e0088416a57f004495f52a580224a9245fc011117d48a60089228a41b004490651b1802246c28d0c011234100b6008802c80ef004403b510b8d4e442a944d7db03a24a2407180ef25861d0c3a292af080a10241e183b91236464c18052c383a24b0c1dc924708094b0e94480e903a24b0c3ae8408a58707449578798a5134bec0e89289080a68b45135289801e07448d283b9040e080c2d192df0ee1204e122928886230554409831080af117402b52af8d5a63724f5d9df13d62372946c67b0e1a5094a599226a51315e49029906a4f70964a2b82790ee549de9ba85b2a4df1c0437e9604a48b07fc98542558d761acc12a5241adb61e2291fc01108fe49ea8e2d357038e06fc7de51ad8b9259128c7c181231d46563a39a029373011c4dc49819302564a8b0c0ff255d44fe19a94bc84bf00d412f51378cfa6352427d8e1109d442e39c97bca1331c54c87509787aa53a2845c713333128463a08a10922313e4488506b80826982834c3f734cd3f7e07191949f3b1c5ca9a43338d4e0cca7cac70f3135085624b82149f271c64d234f758d424ea2798c67d271920c633e88309e5f1c2cd184f1b87ca46b24fcc71d13f1382e38a928c82430544090496b81ce25aa658c45d34c51b2e19a86ca807f11d401f4ca78e8668a2517c541332928ae34c9a2694530334bd44a27801e512a512c00f28650db6007836c86e7003c1b9436f801e0dba395c00f0e5528860218fe6943f073cb2b4a1b801e565250cc16f02e21dca50bc00f2799285635e979a94271cc4b0d4a118a7e4e82506c715226d2826007980294031d348e245598d3615624fec00f2c0527ee1fb93f493f30c9ccd349f78e3a54824f9c7172f9527ae388960a93cb1c44a7549e1809a5b5a4eec67931592766008848305064a924e9c26d2cc1048607c8120939b17b44dfc4112e7917ae00785ea93730374d2f49b5a0ca440c0df8f3e935f0f549b549a38cc214f482a9962902f1c74a9944b182f612c2187c261102e0c3a4cdc16102be1d624cccfdb099e3f7a4c7c0ad248926264789611256919369ad93670c992616cd08b269303464c319967c86e3003c1b8497f80225caa4bec321059a562a4bdc03134b525c601880cd0f4925ae27080c292cb4cc436e49638876559a4b0c0110e021db4bbc82852839257e05f86bd07f24f3a4aec0110d7a1d34227861133ea32c41289229266e)) (q (ReplayFast.packedGroup 6 0x3a0474a8eb11d5605441bf8263069e0e4a115cf431f623ed41158fb29d2f45d49894e6f9d2e133c7374fbf84c209b47df52d1b0de1c1a04ac7430e3e025496881ff0baa1dc43b699d32cf54b4604a85bb0e861c7c2ea9247270250543b8876d0cca05cc8d2878900de5c3c3ff8707282e22842fc4095a78a05cc3a180950f321994335930d0419025610393c5012a4f140b9820d01d21d0c38f876d282a491c23e92d1276102568ef87432d7a05ccadb871f08f6581cc899313270250547ef81d500da016c07486650cda19ac8e5839d28ae1e2404a857b06b20d7cb6bc221259d4f163a1871f0ee24f14b6b9607262603bc07496150e3e1d0c3b79381282a199433687ff2db717b416255b78e8656dc10356d78e3e1d0c3b893810cca19ac989930da8b616fa4bbc9771d954b468c286890e861c7c96885ed26aa5b7c1af930ca5a31d0c10396bd0d120194ad292d1270122262c288892ff15b5611a8aac94a32acc8c68a50ad9f31c49e856c98d061e22401c2450876200ab4fc2451e5d5a4653283e5149d5a3632584772396608ab40ca9f2cc308d4548565787ce29e2b22c33514f54e8e29f93a32ff158f63a4879aac77586c481561d8b32176a9c5d38b0271586e33c88a310aa12a4c6886c8aa2b1c74a8a561199de22a464349d18e8a27428fdd20d23f5532635c9220a8d705cc078897ea4bf1a3433847a1a2de44d419483e90f410d76007835c904f1adca644803815a1aa492f946b104e1984401401180920042208c47b0ec61da410d84110e0d582e23782710ea6221ab04c2a7056e1392431c4c72b111efe2f6821b137e1c1a02ac0d50f7e255c02a8862abc7578cb1e560782ea169a7dbc1b71f6d297652e8ab314a229a438e910893471ce419389a32bf55816cb894b126d945562bf915532e1453ebf2914f23d152b6a9d94acab1f563c3dd54938a761d04a4956038e321c7452f55fb83020ec4ae4d28724e1565630998a8ab1f21d440b558b843e095aabcc3e514f155ce0c09674aaab06647d2554d891a064aaa5d885162554d67f3837d21bd25be145896e995f1cec39b8739195d54ce5598a511e3629a2a93d80726d554860728076aa3b3e0c7b68f5b1d263de47a5819b123154460899400aa1359540f481e301c601daa7fc28b2fa953ae44b85cea9d30c9439d93d0a9c3453cd1f54dd809a09e403b54d99f4a066483254c583de53140be9893112544261929108a9ab0c9c29e81812d2226caa5ec7450ee1274e0af89d2a96714ecc519a569d6b3ad498c419383020f44c098192a95b62bcb43812f0e8a6882a2ac1130e0e5006a008194a08f4d942df4f63835606a47b4451b8a36145403b4ed38cce1994024804f09e53ad63a3857327ea1db422793b09d173a2c75a904703563d8a745ced3034e3a2aa27d5c9225541261f98a4e9dab3b547c481a52091512e213888f111a2154438951703563e4aa02c7030789500e7ff901b0d8e40929fec43b275d4fe634c9a0ea7eb1d1cc8c876c8017002c11053cf830265da8bcc53d22f14a762e9929ca7875c54b8c81949f43056c0b18fa0a75301d403885a6a74b1a943ca9907244a1cec6574c6398c60c9460253a185ea4ccc33853778e2e0f4ccc4535b87a217927c2c71d2d193b4e7698f84a6470324063802300da094a959c71532b54ac628c85da91df0a2c1f683ae8ba31744477877e839704dc0e552818e3e4d92426d771109949de080800f00e209f4b89836ea4db01ac1ce45578e6622b444a94d50bfe155c3aa5233834e3af21e3c33d03120f1a8a2c17d03de4a042da4e8b9ec606a47454735871e1cd43ac4f6f83563ac270ac073289d335e13f828506e1333e1e78cc98cfe58249ad4c57864e4aca317c62f32a530f661e8c570e3a38525f6c69f0d322fb265ac2952ed910462088432896b1a0c35686e0855b03b41568087810e12d2652c03101ae4952645c0d92e7d216e21d885a9337074c2b9486581ba1d643aa899b10c931c632e996498cb4514ce28b7a97131c8438347dba7fa0cc2376c6ed0de649da123c98928064f22004c2610fb61f2405780070012091a4f8c3fd28a9278e06692b11451277e0f1956d03c1275e1f69526939709ec1b645b18e760cc490b853d0b6219743ca9a0d11fd26f63a286310e421dba315c47309c25e322c6c85f29a50ece19481810765064e0c081928663163431589bd0f0e272c19887450d562742198c331120a48946b449d18e3e18cc975964b31864d543b6847f02ee019a4e5c9050662272a4dec62b0b1a2414d1f84db1379272ed1f92331949064e482883d075a1bdc0c947938dee0eb2315c9052a2248cc642458d920a54442c688f70f221e4c91986ed0cae1de466b458d920a68fc47b862b1396274491b87910f261bb432b87790b1a334a4e8c9052a11272e4829232933b1d14a02462b920a48cc4828793120a23dc32b862b29fe1e42315c905244a333a198c5c9066217022c6ccb52646326a198c53d120a1e4437687930cba16c44468871316e1ce4919923713a226742c69a3f2a22136c198951113950cc6198862b030229d24e8c905347e26f69198c82933b267426683cf120a5444912883d24da1e443c992330e7226f44eb89d119d1275e2e485bf0d2a48824deda3f13be31b24cec3cf120a68fc41e899d13be49b4a6e499d879e) (q (ReplayFast.packedGroup 6 0x3f6278acf0d1d52244c7d741b7836e3c52c22c0e500d1604e48c905eb0073df43638fa692333f8480d90a1123243628e2d1c51ffd5ffe82f8f9f0332406abead403233e06647cf57cb9efa06647ff519fa33e40f2be3c2f311c52d76bf492fd031e48a45ae57bfa4d257e2b66cc03181e2fe411a8c1caa07290c51e8a3b14725d945234f4f82aa5b3276bc1db2a0517d633485f486070c0cb3685f49d7705240f44e859dae3aea250cf4f0942066c7424ea7834a3a9a51bca3909f228da9eccaa1153e2a3c54993d915353a8e0cc81a51d455ef654d8a95151e466c54946238c4635baac1c11331fa0ff40c744b9acd212e4ac157ab86720dba196c32d1ad1497eb03925eaf531ccc3988d78ae47597401653d98e164f62b8aca9f1542589c54d56cd86fe00224f9ca7b149e296c4f98aa085a3247416856a38a0a13ec6a941f183e22c9a77fc0431dfd3c663fa8f192e65581e23d840e9ef701d47bd52f580de01ac2d54edf806e00c476f4f818906194c7bdc0710b553d36acf95190b553b3e7c081a51d9d3ace7bd81a51d91095610b82549d375f842654b31856e4bd2464c4fb0a0a2cc20d1c8c91d66068c74d8f4c9e9f12847a74e9f9d3e06947a85501946a51a658583d516513e2e58581ef19c93b5ec2a8ed7034a3e2a748c19903363a421aec6650cda0d7416252c98d1a608a883cf87220d447614190b0a2232a7cb4e8a5aa20f2a8453d8a5b29be293a30acb230c2a2c82815c3d107ae33ba7b8c113077265ba75fcf712056069475f50c785520ae4338504b8cce51a2814c66532ad3ed638888d134813dae1fe81e69d77412c7b581ab1d7511d6360847495d740a47da4adb82d6579223acadb15d50af623a845685570aac15e4eb7833e3ada839c0f52e2917de2fb8c2ea0df5c8c0f3500f87de4b226f9c6991be5201633388049f0f19dc33a8da298a733a430a8ce68bef1b042fb861f18a53c662348463220d0d2e1a58f191f0e0d3c8394fcf82d65c8a1a5cf19069a0d2c7b84fcb8cee58ac38b87e0872b057c1ca4f19a0de3e041a890c68083011c02280411e313b1e9c484832f0d3a36019803700623a32310cec72d45186e30d86211f8b447422e91109dff011c77f4fb59f6a3d0c0aa8f5e9dfb581cb668da0811f039485883130182031c012808f08aa5402732cfc51f95015677e861b08ca13ec2808e651dbe01548074fc582a6057c7e286c71f9d3b7e76f8ec29d8f036c76356a39d8e037c06b8eb6a04300cc01a80311d053f960de8f8e9df3185430f8ccc9ccb40840da8fe496c713ac23a8fc096bb022c2774b5b89fa140c69c495396c62d7430c8b5a8c43117c4a9461b8c42189c30d8e649def3bdc77c4b638c3e2d8a7e5c15302be3f2a817c26d04c240bab03c61f2d45404e07080832c0e55f277dc0431df5403e80986c7201d5e1e329864b04fe63b27e0c6b91f5313bc790c4eb093a11523fac0dd03f21fd43fb87b51372254a4b8c03701ba25c2788c0431f813c1606d8f209df33c4477c8f05038e3ea2770cee11e415cc60da81bd201540a60ac978684bf117c12f426784ce09b48144ee181be5cc2489c07b0376470c48987f29dbf3b843638edea16701ec01892b89dfb42cc77e579b819614dc76350b388ca11b4859497188ca07f2059c9710f8a02ca7e0c047008a3f0277dc04500823beaaadc04d04ea01daa90d03d1e4a06ec7e351c5a07a06d47e3511fa38a3cb482881bb1fad033606c80cd1e7142f606e955a9f6b056c0ac81511f6942c602495209dfb42f423490b093c7278c27e85032b093bde77c8efd037e06f477b503ba08a415c4158ff720be056c4194f139e2644b4231911e9e2711b422f91269d8f3c4c06a80dd1d8d3c4e75780d9207539e691491709ceb39d478780cd1d5d39c673c8f1301b2034c7384f139d6e03347894e7981aa03740678e78af1b3ce40dd8fe0af0f057c0a98f44aef30ffc0f3555d8092038403b555b819e3ce2790d55d2ab63c82bb9cb0b07d22caabb8c27b05020dc273ac0d5019e39d2368cb270c3e2c82367c6d10cae1b3abb6cd5d1b563dd46c6576b995e1e52ba7c0bb01e95cee80d905f036a3f827dcc1591f715cd627c8d52ae630344789572b809e11c403b5719ab16464c1b956f58e9a464ab77c15903ed3bfe0208efeadd3034406b8e70ac0f5af406255b78616495a9e2cfe903763d027dcc15d02a23ee27a3c15302c23d1a989c04734b93bbe16982d71ddd1036206802ca61b0f8c1bd82fd16f54ade6328baea14f1c842f8508d808600cc3d287d70b4e15544604123918254ac091508582ea5cd2841c0e3041940c61f483ed170520ce23292b6905b076ca46482b808e01148184391872220ac1378261211920ae1c8908304ca429a1c8c26304e209b4842413984d25d3a028c40b00a10036134837d2dd220ac41687d70ff6003409c403b82a20df401d88330721474e363866123a548ae35f8670a35b1ce49154fb78b0a519a7d9c53d23593eae29e87da91933acc0d488c89ea7373c6478dd133062ee2167c2cf30c53a0627c963a834706840d18e809d673acc7a94efd9f563fc40dd8f089df33bf40e281b903863be277ecf11036e06d477e400985aa00227d8c19b03323a4a78ac1b51e013ab653d8a35030a2a52755cff51f6e3c5274acaf9182a07bc52d43939d5a) (ReplayFast.packedGroup 6 0x39be05085a494a307e4a2e941501421b047c0941516c61b3c0fc80a1146f08b49e295028ffb2ce459b962716651f3e97a820283f302842d285d3282a56cc0508f7b04b21b047c08f4d2e860e4436785a50b924bd47538eab0c42467c116803102b207e47e787cf2e3a07745b147cf83660af4c908f1107fa1fd445b843083f317240d9815903f21fcc95396c728051b3e050822a8b5b16b40bb836e8b5b0dbc9e0837288232d8c12fc47f0ba616b2116d521233d08ae2ea95b0821f0ff4d14810d8f3e1c0ca7e40a1814208ac9c0810d0cda477c360810f2022596411e841084570434050800f06d61b043a1876f282a120c13f823d0c9d048629e9674821b1b048ef93810e86527c050800f15b6043c808847b1d36128c1e783410cda1994a0a9383057a0f8c3a783d9021a0c2415895190b4e464420085c91d4606cc51b80cb0a4a03940bc8113032a22dc03c96c12eb21774ad586130ed60c8c1169645075a20ec93a88a304be1b3c1168aeb1e22408411581f90fe64a9c3e7809f09f639bcb9981211d0e09a4741425f94a229a2116c25f1d7e41747678269045a1ff43e0809f1dcd097e575822b04be3de60d28eea84bf3dcc7bc825f1f350e4e74c81a51e9508ae5758393013e1f043de87fd0456588c78b98d92b85043e05099d30b89043600782c506be08dc11e864f0edd028608786c123be4e0405090110cda19949c18743021a596413d832125ca5bb2086d1df021e527c05086c12702404423d93832a32169c2dd83e107fa61bcc6b810d08363a6c2be98d525e34bc4842cfb131523d6a2a2c1dd2735043e9c0866d0cca0b1c36091df27020284808810f2706477ca4f8545210a45d42dd83e0a10b477c9c193810cca1d0c06280252d824b9433745458e860ed41fe80c9004a00842a296c0a02319ac33284cb0ba64042087c0a1097a043436091df2702028474d810f210a06da73ad6e91ce94b962f69328a02345d4bf0410f821a4214808410d8e8605ac0a48029021e0434c825085a93e1d0c1dc83e10e3e544445b95ab2d81404636091df2702028474d81e108f619b43329415210a0f842dd9010a10b1b048ef938101423a6c0f0841b0cda1994a4f857d076a42142dd934f2faa0b144e695e8a10b078423d93810cda1994a0a86c1202328d42d397d52db659e274dc66b0cca17548ba90851d353fce23d94172efe10c439092e481431b0405090112706567ca8c85a7282a527c36093832a324eac9c086650e86171438f878926aa3fcca8892d0ad43069c74955e58ba614b2808d49f01424e043368665282a1d0c360901109061d9408985c50f120ee4162827f0c9e08cc19f95ab82262e24c0f988caa3b05640a98f4aa38b11a4231910ca0234e0433686650e86404438f878926aa05dcad55011a93e02849c0866d0cca635c1634fbf82b23d960af8f828143028438f85c49d933c443fa40a1a702199405087890b893ade0db8a34946f168c9c187432a3a039475140a18b7e17542d1938323be1d0ca0a857d0d823d940508ea301ca5474a2e8971836e28da48ec4f9151d02869c185bf1eca174c2ea94150e9e08e42e491df0afa1884050945d146e5cec0db91c50ed603240128023123a5ef4218980d1f7d02862df85d50ba618849c18f65149e50543a782390b4617249c0866d0cca477c15e87430366579416288a1239e1dbcab798131e222bac75b81f90fe64a9c4b896a1014240424b8cec9061625c47714f658b8a16fc2ea85a32706527c3a186c11eca3a8ca9b80e52a3a100274fce9f03360664743551d8e8640beaf281e09ecb16fc2e985d50b464e043a195e51ec93efe575951d205e3efc802901504da25c27f9c5a327560ac4751876f0bf21ffa7b2c66d0cca5f5431082c50ed6473c9774eb7a05e3db2751c5a30b4261d2747ce8f1eae3a8c7f94e8f9d6e3a8c0cd8e8e9d6f3adc7b2551187825442c8ccfe121420dfc86c590f9d56069cc6e98df0d8e42aac86ceed20ce06947d355219d4e069475553c5a33e4f14a9086c72f1964165c496c0b1db51248c2435d8cda1994162835d2e2d002681e8f1731b23ef40049032b1cf0cec016480387e2200abc6d78d20bd637e87481a71f3d637687881a71f4d19363268cda9f8b417c78ccee7034a3e7a3fac7f52e663c647e258d9a08a3ef41bf9032b1ab06dc9a7ca49147e28ec51c8715106e14f49a7421d843a094a040c7f10fe61f14953808112ae39f2c56caf916322c74a6a8b0ab00706640d39008a60341347fb81a11ed90abe34982af0ce112862509300afab467ca0197d50332600a817d0571d7a40f47fb902f106515162a28b88a07740ec75e56e981b65ba2977d51d315a4bbac68c19f03423b62c5bc693058d62b6a8e81993153069475458a187c20ac4ba18370a17f1b1c8824f058d260a541624ee19e0a3b8279cd0bf214243647f08f3901a20554004589b87060dfc86858939fae3f0c1bd8fd0ae6b5cd46a0587580d2017c19058739e72406c0e08fe0b0df0bb48c4586381d601a2b9dd19f280606d4b9d91c50d8e3fa2753cecb1dda1b1c7734e91a5e23bf47488ea71eb5615638181149d573aac7be45ad9c2a16b2755cfa70d8e3e7a51bca39146e28fc51e919b14850d8600783610edd06de75581b71e1a06ec7d7584b88fe14da7dfce8d036a3efc7a58e991066)))) (q (q (ReplayFast.packedGroup 6 0x55f4b659721092e66b2208c805058a19b42744391af6a078219bc315062601da10fc6bd2f4239e410f830084bf564c12d833706d908ae5ad973480ab127c894403f807e05c4115805523be169401f81710d72599c9c285c483f3022483240cf81ce4f1a044d023036a3f9a02ac03f00aa05c40fc971b2f62597c36094150112033c4b881b7057a15f43fe822bb3a604ba0fcc05501121b04067803f02e21f3a067d5b31e99023e0db80ce81130154a0a82bd007e05c42be86c10b4a3e04bd881f9011e563404485bb2d7e5cec115957d0ff908aead9991483f3015497a803f02e25ac40474147ad32574a047c055007e05c42d5847b0b4a1724bd886c1282a3e047bd82bd1d4e3b7c044919f0c425c6ca01819b011e051cb9d9502811f467ca0a81b32b660964b2f8f11074a39941c887f4811308ac02ac03f0e8624ca01fd4150d82022402a91df2e3a517401f81df2c42104202ac08904be1b0425c8f4d01125174360941509723e0402a808903f2023c0d9886b0d8225f412f96af1dc212e476b94031d56467c48c9931238d2466044825f00aa5abca0a82bd02d607e40a4802704b601040d9886b0d8225f477084b900525c1c755919f072200cc0ac87f50b921692435c4b9011201540fc808f1dae1b044be94151f025f5225cc08928ba015404481f9011e1d0c56d87690e3e003c0b581492bd63b5c013802100525c1c1f1825f2d5e1b044be9415057a0ff412d8041097203ac15a82b30642556412e93a90b92029c25189f31e264c0452898031ec912e6044825f00aa5abca0a82bd02d607e40478149004e096c02081b30e862b6c3b495eb00525c1c76b86c112fa3aac770919f2faa0e4401981590fea17242d3845b24ad097ead9945c811f4df4a2e8fcf329d022651b86c100aa097c04484c909762464a0a84c1011e5b2c5b182bd094603ac25c82b30642242c12e828305022bac9d485c91dfe5e34789886a94a321acbff4a3780aa0224264825f09762464a0a84c1011e5b2c5b18a368697120c8fc408980aa097c1a586c101d6029c15c82a901125ddc7a6434b811e097c360805501d656241a593810cca015412f82b5091e171a48cd37d05ce5dda1a5c0eb056a0d2a12fc4b9011e0154360891914a2097ca0a86c11d0655f4bd780e12d965c7417a95d72b123e04b9d4e83a82a1b047c093c494a324640478055282a1b0452895e116c6097e260825e94a31b0402a897d011e55f4a0a8a37857a186a3fed6230ff924668ef80550e86404c25c808f0d8225f448c8a51278a28da737d623147129460428765306528de02a808f0d82477c4be941523be0af43a190130c3525f626095e49233477c02a8743202612e4a0a82bd011e06dc30dd623162d12e602a80e902ea023c101434b8e864e0c9c08ea30cda1bfc1e59100845b61cc0fe408f8d8256cc116834b1e9a023a1a5c177045a3dec1d2408f869612e430d822d123201540fc808f12fa505424b967f116e4dba4bec6c10c3650541168f8103f201542be93d90982643c8cf44b980aa07e404786c10c3650541168f812b6607840f196af07c6476c35c86fb0e060dbc9b284b91dfa441cc6e90668697015430d822d0696566c0fc808f06d624662dd85a486d70f8415d8370811f56cc1fe808f1ed50d2e0fc861b2b6601540f096af0d72125c157422d83f2186cad98055282a1b043a791df057a08b415a80eb05660c84140828304ba4ea42e482392d5e128c2608aeb06d63bfc789886b06964174c6f8a5a90d7588c43580dd01a63c5a116c0550c36130411646cf846617e2116c74303f256cc02a91df2d5e078411687650226527c1fe9896845b01540fc95b323be5abc0f08085293e0ff43a1822d2702199430d8055098e429c0fc95b323be5abc0f08085293e0ff41f18743032a044c00798d7233e643c88340df81a6037c792461b80aa5c840fc80551ed60784042958925ea1d0c2e2822d8e3e62320fed9191e7107e602a80a18baa568a047d71d2d5d015602a822d28b9015611686c1014250540fc857d0d9e01542d28f7b1e9a174c2dd925126fa023c0c891010e06628474140cf8d82254c8338f411dda033c4be40558d9e08b436080a1282a07e47c085a51ef64bd42e481fd0ba618848cf8ea70c3628dc8ed86b9092e4e1437d955f26de469c848953f2e8648241c884751232500c7f480552e1928dea8193872e75186e05085a50ba608b4360941503f23e04c3b8a36845b56cc36080a11e9a08b473780a1282a07e42be85bb2e2908b636786c1014250547c085a503fb174c11641f983f25174360941503f207f430d971d011e028412f408f96c60bb4acf9519011d186e360941501423e040fe8f4d0d764df4173925103f2440437d8a5112e21b3c2be81910c353a0e0d193d894a3497cb344971b0de4df48c4461b9d2225c20fec6c10142097c0fe45f1ac4e0cb2218d3a111c507f60fc945d014250543608f8103f21b3c5288e6f08620284a0a8f7b25ea07f49b7802500520304928822d031a5cec51a41fdae86467c75581591d4e00c411691db0df61ae4b8e85c90c42505427486672c0e238c2f882f70c360e4478881fc88630284a0a86c11f02505415e81f90d9e294473785c90c4202848cf8ea71d5608b401881591ef64bd49c380c3018e5cec012937d05ee10c4ba183911d91) (q (ReplayFast.packedGroup 6 0x141c0ac86c12fda06cc23f97110a6e12f425f85af02d649cc266974d2d8657042aa84e309c268dcc5c809f043613741de996f01ee02241c9809d2d2e1f744238fa519620694771408981123ef210dd08501124cea04fc475013d056628386c108fe000cb888537097a128c2d7816b2fda49cc266974d2d8657040ac823b0b824e24a24911f043508ee360850708fe5704001974d2d865c44bf685af02d6056429b84bd094649cc26685c1271206dc10dc9530436419a0acc47f0a6e02c627184bf1082238a040ce75010221aa04fd0c31fd2419c7d380db15b5015e98597c88007000cbcb85068007000c8324047af9257343f94005808e015a001c6c10b3a141cae080030ada1d1c1b08555000a612c29680cb01ce133404f807b03663d949aa85c680f705640588ecb217242d403d8f2482b33bb4893911900f63d02058ce8d238a09bc11d800102b23a4c7cb8ef500f732c403d87cd01610006bec87b500021e943e4884b016232c4799423bafb23e6c772809d1e6e0564859421b9dda3e9c11d8f40813f4d8c2b487472efe1c845c4876f06b23d9476094b91fe50016360859d0a0e5704001856d0e8e0d842aa84a3097a00140d99125043644cc86091c5013d086e7b28fbe813f09bc06d80471d1a1e943d8884b1032027c88b40058d82167428395c1000643043a38361097a3a342b6859f000a3bb47d39127223205640d2804708ba677412e830b00221f1c7a0405192ae001e95387f32f91001606d84bf097a429c3a383611d1a128c2b68555238a09bc0028051000e027402387a50f62212c40c809f1dc606947cb409f881656a4220409d9f3606947724051821615a43a380511f7d001e137800680a31da48ca94b906b25002003c0db05a10016746856d210a00140ac8fbf1eb63a4c7cb8f9b232a255c205821b0f823dcc421842a800b09bc2b691c501b6167c00391c520323b94886895712f61f0402280052fb2210c84e8011085609cc83c4007808e495a001c74706c21674360855500a2000c8cf8fbd2b8216fc25e8007011324dc0218ebd1eda419c81e905702a2230413780d72ecd000e02887470d82141c2df8003000f06cc8c884bf1d06138c04584dd12d60ef42bd86fd3155000e28386c10b7e12fc25e90a70b3a57043a383610b3e1554001800702a6010c7be8ecb218642d446080d5034a11a43ee8a6109aa42341a0906d04ca0dd484340078b3a1d1c1b0859f0aaa036c0a984a30d8257040038eed1f4e0694986400781b6054c02186c12b8212f474684a304de022404e8e931f2e11a43d887a5254e1f5c09d8007013d02760a98043118206943ee97551dc5022606d81530d82570425184bd01124c34749408984de036c0a988c1211a1f5c23487f123863b8a001c3612a3a3a647e380d506c21b047f4839304de000c3fb91c2800700c43e593131fba000c296862b099a5c9c78140038f8600c425184bd013a3f64001975480a31d1c1b0859f0b3a15540288fbd03f21b048cf95c101123abc7f58f5d11821f643ee92a70f96211c74e80cb1cea5e6cbf084bd099a138481b8cb120713a76b9f84a3309614b407384cd2dfa3c3a044cff71d7a035c49b8ebd1eda419c460815104de1f643ee908d26264a9c234905b2e7e5e4c82b405181121b042ce85072b82155492f80cb01aa036c73a97e10a6e3a6474e84cd09c212f407f8ec500a23b0a92fc74706c21b042ce85072b8242142aa92e524be128c980525fa53e497c0a9930d83ee4c2e3f887f30fae4a9cb85813aa603612c07381e086c30d84a9d52e5a10a28d292fcfaf2a3a497a94fce99221e3aa292fc957254e5e72887c15301fe443c09d51f991824a7cb9f51c7a58213aa8d3c50124ad4646d0d9064a27341fc1a78fa4a253042ca9451079b2e63846b2425fa8ae097a09cc15b027142fe3a785e693a31a0c4e850698cee67aa092c1510249051e07481469e8f05647a3505d8932652a146c6af051940d63808932a04f1d1ca86425584e60952517c49d145d060e37b8182a0271a74a3d46258dee1892187c045061d019e23f806692f703544bd50118e1e68ca7e7c7172a493f0e3a69338837740cc7e181bb1e3d3b7e1f78ede9f0342fc87d4f658ed23c427a6d00f19113ce6a5c819096c713ac5b184ef009e4c2a78ac0770672335a197d06d14c20cbc8544f13b4d241a41f58cf09e23167cd044edfa9c20eb276bc1e73056042c0164ec183ca07842b4856d02863b02767c4fb24ad3a6e74d81e09d933e7c86c907b347a5bba760c04b03be087e38383b5043e6762748c53d34dd28a639086450edd26fe3a38a290ede19144df8e909d7f0b14402866d09dd3aaeb6096650a8215ea753d4172e6e15ea751c4dd076e100a74dc1410ada682c2d74e91acca15ea427cd97109e384a743c18b077a0eecb6b95e894531d1c37e91390af51f160fb94b50fe209b43e28ed114523ca2530cfc714c23df2741c0e72fc139961ee988c96c74b9c2754b5b8ade079a528ca5111812b6e46087d70fe25bba528c7d9146f4a9cc8d49e39ee21adc201497da07a3c5c0688008872b09b41ca491985aa3b02040cf15010207da435cf172b0a3af23fec1130feb02141ee81948a0f44acad790c08823104440285068f9f437c79f90c12206429416b930c84cf099c8138269206912e60ac89e288f7) (ReplayFast.packedGroup 6 0x411475e8fbd25f223041368043000e1f742518ca51c2a140405840478b7e0004001848303665b0c028400580066064000c0030e8e1d94023856900020014a5c80b880133194c3292b6800b1b0400184830002570400480470ada5afc2b487650ed6167c3a3874f0e0e0aec2df84c7121602dc8298267000a55740ef8279105640f47b6904520a2417c819815b06f64732002cee11eda416c8229623000a415a05bc2bb0d82120cae081430ada5afc2b4804b03661dac2cf84c70976106405b955d01060974016820f01f6036c1688139aaaa408a07dcfff1efa42a4be587d320d902de191856d079e079427583e3076a588c5478d4d19ba354429e9572813b353466e8d511aa6357c020c1811f5500062df80030ed60024023800103b607640a185690eca167c3a38483008203d4a6e87ce811319bc7324041a97212fcc7e835d0e0d00060048047028615b4b5f85690366000c3b2876b0e8e1d3c3608139000202740208ebd01f6417c25380892ade415a04ec0472d7e000449b81390012050c2b685690096000c3b2876b0b3e120c36081e50276579407a94dd00ee0974322960d20763db2000c1390012011c2b696bf009606cc001876b0b3e1d3c24186c10002077c02090c10c42027413f80772a4e02dc0ac822b2b26436487d90a106f60e5204ec621036602247478ec881131044115404181ce612a000c1390012011c0a1856d2d7e15a402581b300061d943b5859f09061b042aa8e7503ca04ecaf280f529ba01dc020825d0c8a09fcb0690211f7e588c0448f19013a117c00040899f7e408473a8ec9234e022209dc74726c6087a044cfbf2182022418587c481133a34bec81f724ae1fcc953813b08ba3ccc0448ee28273128c004804702865afc2b481b300061d943b587470e9e0d8407dcff7207a3db48228ebd25f201f407d815b04da035cb9f87070f821ef441787e3072e04e40c38341205a0ea4b8b43618012011cb5f81b300a3128c02842d19f7e2a5c16885051d9104ee80c8f9b2e7e3b9205cc0853119011e023813b00061d943a387fd0b81011e02385be811328dc3f940478d82000c004813b01720d84251971b03661554023808886c33a0c241859f0a26537425f87650e8e012400884e304fe3a1cc7e40b9817216fa197c1a51da105660ac822b20bd05661158f188173000c241859f0ed6002409d971b0172188457581b30aaa011c49b905f207a3db48228fbd118209b402187dd2d464952023c13b2e36011c00440b9892e02e49b589bf0d26132a09dc00902b2676c0ac8009097604ec2e041598b7e1d1c49980090d8217043c3815903c607847419363017e3a8a0acc4a3036615543108159008f128c0d980468277078c0f082af07ba0becb5793632ad9001e57581b30aaa001c81e8ebd01ae0562003c0071f8e3b2c7ff80d5221d001e06d8007027607da003c0db1e963ebc74c80072e7d04ee3f887d7118204ec98580ff1cfd08ee31080b102b207dc3f887f30fae4a9c11d8f4b26163a4a11dc8c11f5e322c74c412196162be45958b23107e2bca004c0090b7d02c63108fe120be443c80d4009801202062e0807ba89249940c8400980061d9478881f90012000c03d87471266155425186c1090657042cf80111cea05640408e7b07263bac5288fa480f71d1c001876504fe01ec337983280f7002436095ad0006133413c806d0e8e1d9449984832b82128c3b58f11016239d457592ef00f502062cf801103f21dac5758e750aaa02040ac400582b60012004c0030eca167c3a384830012048400187650b3e68240fc823a8013000c3b28f1100061d1c3b28009065e015c0db823a865f0214c19423b80061d943a385c1146a0f3cce983dd3159015e23d85c080131d1c001876512661dac13f890b04f2097402b84a304760024c198eab0126132c3c385c08013188457592ef001108ee02b806d043608b63a385c11d561e1c265421b892e4cb20accf6d1d7a3fdc8fc8fbc80133bec0db8621045a0024767807a824360cc042821a813f0614090405780061d9402b868b098e0aec2fc405780061d9478880030c8a167c02b80112322000c322859f00ae004473a868b0eca12f42fc84f5090618c404f81590ed61d1c2be823b065e60cc01185c131da66ac3e7432fa3264bba11dca3b148228e49af8a3e80af000c2418631013e056432284a30eca1dac2cf87470aaa086c0fc805682b31d1cb719035005269b202bc05702b200f210dd833011641ca0acc393008618c4bff84a11d3e232485f89d309fa2c5a02bcaeb0c42290451c84fd20be3e7c77380571fc1027e00186450b3e120c04f80110a2601dc05ad1911289027e00186450ed6167c3a38483016a24cc0fc84a3007a125c34584cb0bda242c31886450aaa056404f40b58eca167c3a3848326d6044c07a80b5031d056631092ef29ba5d3c782980c813f2bac310890d121e29041978ec900ee1414ba795b7146102267b68ebd1f7a294478b40819cea3bac7f389131e7d01467d28eeb00a2408a01ecaeb126e417c81e8f6d208a3af47fb8fbd191609b402187c110661f4482b803d2839011e7d280471dd501ee0db80808007000c283847f2d861b04ae085552e225fb4ba685af0a6e13340b584bf097a05640d9809f1d3639d40f383b9011217043c2807b0ad6137cc7e409f8006))) (q (ReplayFast.packedGroup 6 0x1a0c9758d930e6e33942df8d8325c214f46a996d13255001e02085c1067e16fc9708007151e337404e834b87d231d2003c7470e3e1a0c2cf859d079e15f41ef834b06ba273c00386e92fba1dbc260852725bd001e341863d26f2149c05280072d150d7635288370922223c90b885f06620f8c1f694d3149e53545ba434b980629ec7c28ce2867f33c42e0871f1ae22a8c3a383cf1b1e53541ef8c20865f012c0f04313a426456c3be4041845a170400083cf062601041ed83239ad6362454e8d95164a048460d4041800235ac6758d89153a365459283ef00810c4e11685c1000215f417583db1ad6362454e8d951836320c7c285b11ab20fcc8f78ba885d700041754303a816225a175cd6b19d6362454e8d9519060fa402042e99ad633ac6c48a9d29aa306a133d4b720c908ee38a9988845b00046d941f78e2a14f4a7b9410830f33ac1f68ba882b70ca41938bfe82b319ec96e4121823e5312059d83d0dce149c9bc40678046662a003d5d90cda5bb41624001800e4d8c00380010d82019c191808f908216fa033c7470b8216742cf87850002019c173800709d61e1c04783dd07be113c2b69653079e02cc0c881b7024102ce00096530e8e17042cf80670b3a1e1417380070f0e023c1ee8403238d023e2df849705d24a8a023c32f1f05001e00086c1000e0c8c9bf80070b821b0400083df276654ec15882b50f0e1e14b298067008e023c8f9977f0456444c82f8f9f21b241ec89685e11e320d3c52f408f89065ee41a597b702d61d3475385f8808f001c360800106460c4c16685c107be4ecca9d82b107ba0ad4b8887870f0a594c03384a3045a47cc02380b30322023c0ac932d05d105664da815a811f61bc17582673372023a023c74d109e0c0c27e804702b23db4822902d20ce0d3c2fb40b38d8200042e087850f0e001c19183df276654ec1ee82b52ca602ccc15818705e263f40f1814325e207da059c5c10f0a0b3400082b50f0e594c03382ed05d60bbc7b897d903c244ac11d804b028607dc27e80b286475464acf85ae845b0a0c241834b2f6e0c842fc84b7104d001e2e099d3000d056e978822c800f1704000859f0e8e001c9d59354800f16fc2e099d3000d02ce28281591d7a3db481990451e2e098c0ad80b2843f5b4c6cd4007800216742e08007282a4dfc15a8067248657648e5859f0f0a1d1c17383dd06120f3cb11821e800f1dac00385c10002594c3c287470b3e1674173818712660ac483290df22723a520c3c1e703ca15a4a5c9454800f17043c280010b3e16743a382e70f0e594c3608187000e4d4c191813b096e0ac4a1e432385621afc2fc82a73201061e000859f0b3a17043c2874705ce24ccb2980670aaa5124133902322563f9c7d290651e7e55c485e819909fa4aea003c0070ad215b43838187076a100a003c00703c10c0e8968ee720be3e7c0d2847485cf0124c2242d1889200b2133c56f335108ee0f0856d2c46354a119c2f1231108b6832912b1e7e3bac25c8fa4843f31d46ab8cdd05be2e6a107c67710cd07de81182b1166248341078fa521be1f4c83f418785de0bac30841599ef23e9209cc67723fe69f2044c6772499019e00086c108fe5714b38849700ce138c59840678d82000423f96712b8a125c2e0813901e6056423f808900ce16ba0acc05f009e45c4190413b85ce0bbc3384139b35a546207dc7470b3e1c7c089806900320652033c7470b3e019a05cc6772efa69f2044c71f0b5d015e1a7906c80074c7416982d71e3d00062df8057000600040ba97b90e8e1d941068113040e0744071805b0ed617043c380b90e0e02244e6945b241a085c3e740b9840e07440e680e300da1d1c38283bb0af665bc30280b8810342a47e38f7d007642ba02bc001040e16fc000800302ea5ee410680e30102015c036876b090654242b495e90173562c3e740818002170400181752f72015c360820d0ffe038c02d95a32f2e1e1c3a381d5017202042bd40b981c6120c05c945b092e4cba05cd1cb0bda3afa040d761259e08cc78240578b7e000400181752f72081c31d848300ae542402b85c1000600040ba97b9041a038c02d95a32f2e025431d876b137a120c360822d0cd6126c0408567259e527410b880481031d1caf4857b076a181c8d1840280af1704001800102ea5ee4103820d01c6568cbcb876b137a15a42b6814303aa57a402b96c10056020205bcf911dba067c80640b192ee3df2040d53733a60cfa02bd5d906064f9a028c005007b00f40e181c51e0500f678681c71f5d00167968fd703824032000c005010216fc00086c10006120cbdc80710ca650543a6816b00ba6224b8880050d1617043c28113000e1a2c113819526ce0ef48da95df3241001e3a683b913c500162df86c10006000424197b900e2194c003800502d6015cae081b709760abc30286b50c35001e0018001000e16fc36084832f7205ac0bb814f31125b0c251803d03f2155409c823a800f1b04001800109065ee4038865331125c4400297ed3096488c35a868b000e5f1c8da400780021b04bf697113096000c24197b900e2194c35a957f2c3d001600180010d82001c002404795762adc53f821114d1001e24197b90b7e01c40b584bb0ca60abc35b86b532290016002800309060004b6197b9008e05dc0a781b30d8215547fb903d1eda) (q (ReplayFast.packedGroup 6 0x136c88347af8b862f9c10f87b517b61ebc6cc4bdb8d0e0a5c1fc86b1062e4cac45e990b02f230da3d7cd750e722f6c476877f28f2195c3d74bdb8e7244d43c686a717b614fca054be7843e170473183db001e4d9410f8e630b820f6cc1f8be69cef41544804e639aea398c6ca4e75892e50e2731cc150d3239166c1853f1aca31f438e94e89c83360c29f85b9090e1244a1c8d529b231c5cb214bd591fe1e9c6c894251b31087e6cd821f220e39045ea84da9c474b8c63e4e0fa55a15e26f0c53f1a1f4f2c938465f830257ec32f997698030c9c38893ca939b388c72299c11bc1213e0c092c4907f14fcce4437ba4ea528a10fcce5043e398c66383e9107d087e10f8d9a85c309042bc421f87aa273410f884f1a1e21cc707421f8fa60f5410f837b331230041704d0fb31231f2212c42511d9290629d9598939b366c696821f107e1f4c4e686990cee29043c088ff0de21c548a687a722a6343a739c7150a7645f4c9e437b8e2a0dea707c7150e26383a61fce9f187d2b6e38596312a3512e625c86e690d32b6c2d2462d9f624be2286c1ab246511b6236862d10d21432736c6b1062e603a730cf8d209a06648044e419b2a1a646c18d75279e33925f3cbe71a8138461ee95389a83360c6ba84ab1a81347e05f8d1e97cf1a645f347af8f5e312269bc3d50cee1e0a697c31d278534b66cc83d519c9347e35e833729952b6e56d803f25f63652197c31d064642c41974cb18e3e02fc91e902f0e8a3c82652c0eb2b12496c19148bb91760782645d4d9204530fe7af8eb1033e3fb256dca970b821c7c2df9365079e1c7ca858ada94bf297c76a4c379aea366c6c18d99182a1ce4a484bd5879e2b6a5dfceb320792b6e6ba8d9b1b06339410f889094c33e940d3906494bf3d8cb508eb8948347d4b288739195928fe83781e4946f3cac86790ad1faa424c518c0d11e9d285e333866b0dc1278e9a187a93279276eb369248807709c401d49cd9cc238bc72f8e11198a5064696490b9f0242ba419c8331216413a4e1d2fb270656f22c4cdcb0b1237724dfc6912aa513de7a38fb91ecd098e131826d210d08ae11584f68e533bf46cf87291b5d26f601980311d1126b66e885851b9526166b7857f1afd25ee039806b0a6925de6bf8ce107a630424abd44f20c90016789800492a7190431f8076909757541df82a3022a00b2372c95310961b924a9c6af09de1b943198f209067242c41949379e263194595447d88fa537248cc15702ba058c7a2491387de336a487c90f03724d12487d00b037e3c2a485c90b2e623eb2486cff71e2e0714828490b837206d47ea48c9852a5574a6e822f0441226657c8b2907a62c2a435d103037a3f9a425c47709d5211e30f8a168c731c4cafe44478c721d1422393fa90871dcc3b887212c1920fe7248e311a5e331c0c092d88d9f1a343674435886e10d403a96ea90673fd40e18fba905f03748b047d7949e55ac3eb47e38e721cec53647c38f861f8a415cd3718120f5462f481981da56223f9c06f31491fc6657878c8fc7320ca3f8b6a8fb3380c65b82351c811f5e52583f114f11f4e39c873b19591f462469a168f9b1a64cbb47cb8f7a35842c48d7c8f8f0f4460647c5913217323e1cceb07de2c923e0cd7d177e35823dec5850afe35b23dacd99152e0f5c60a404187360102290c5270a4201da3c2cb8d2bea2eb235bd4251aed040611881008c8b0624c2682310fbd18ae90996428c434a8496c8c868c0f1cec63c45fdb486303a2fbc3e917f116c66cc8ce507a630521a7cf8f219e0d3c83b44a189422bba116c6af0a2208b4970449b893636ba2d7ccc1334234aa2cfcfa51dd60694832457bb0de4da4373456d99d606046c44505a0463bac0cf8fa48a032bf44c28b0a89db634c6718c7b0422362a26ac4d509da0b4c16b8e7289db246473b44d589aa067c27682d305ae3c1a276cf0905aa3fea26aceef1eee0b5477844b98d5612e2250c4a1159112e621598a689432a2c11a8a788937347c6b544698a7a5b3a22fd125226617f485244419fca3d22215c48308fe1ba2125c24b06011046397871129da0e3ca3a431b98ea0e3c60642e9b28e39b2173c7110e1e30fa059c685016508b6bc184ec81f7012402784ea800f14f4cb0400193b6001c97d800080d306044d640018b8200043a3871f079e0f7c174400781f6001c11685c133621c7c0c88f1100d21c7c788859f0e8e16741738411036e0c6a208c2e7163a273c208431b946a060481140698b3e1d1c2ce82e7134e01a418d84071dee2c2a208c0691dee0c6c20340fb8b3a167c003822d0646012c2e0871f063e66c43a382e701f607821dac319063601da191c31d063e01da175c3e9190508b6175822c800f001c3a39247000e10441da841907b600041e7832288330ff4c894411800e1d1c9238411000235aa208c0070e8e491c003800108221d1c8804411a6c60f3cc788ceb1b1235645d48c83106e4a1c97143b5800e000497d8d6b000e00041e792fb1b623624a6d883726c635621cbc811072b047c7b44393ab7e23fa1bdc717186d001e4ed800686c3547c53c435d83ce0ee40f0433f89661b9a059d5d90dcd0276844867b17a901061cc8076800f01042cf83cf067e1704341800719be4bac6b487371522270c2df8d6322ca2e7435880b2800f01042e0833f000e) (ReplayFast.packedGroup 6 0x604449927911523362132c2651afe1ce46ae884f242e24144eb8bac84cb38a45f18739198a275a055c0ab04ca11b46958d211a1234d4c6589e288db338c2368d1d0e5e5024685446d8b165ca4abb8d0685b315e416d94ba84cb099416c8d8107aa14fc6af97f9111a485c43888f7211236dc399870b17b630846d2943f292a35c216ccd4104cb0f54132831305b237745dd870b05160fb44d542d987aa1ce4b949165178509966a883d50f52362a055c2eb0d821d3c27d8557172e34ac6908d090d521244bfc888f242e217c93a88f73196422469892cb27e64c0c674843b11ae15e4a5d84d304ca0b6405598c908d9155e27d8ce109f6162c65644fb89f636041ea86070aae0604427918b242e23dc8448baf030265046d2832710e630822abc3d50aae3302303cdeb178a060430388a91939181e0c083d5107a49e490b88f92566375227dc3d509f6353c3528bd30c0e0f548b28b9e97a72f4ca7f8caa89f7334c81884fa99a70f546328890998f0ca41f4945e891735cc5cf8d61092214f42454cc3a6b645946094c959a7e45945cc4c8d8e7235448b28b9a98d70c9c38e95629887610c7194bf398f208446be49f79b9232346de47a9ab021ea4a8d49e9871627da434c32710d1264638593be931b37dccf18dd48703610c6f742eb85d60e04677898d1bea38ec729884f112649e44c895b317e526460c088a919a526364c883ff250a35fc0d989e9131930060c09980932335fc6618229175a224c93c9610931b36346d580af1ab921e63118db487030bac1c08ce12b6650546bd83d50cee35cc6bc8d4f173e31e40c0849106525ab21c0c2eb070256cca0a87c999d2318466e8b8d18861d5e12292bc8d8b52246734565b382361a1c0c21f05d60e0424d83810aca1d5c2b283290e820f5443c82350f921b1243cce731ad9156611a855889a3356c5d58da905160f9426892e28eaf0f5463a8c810eae32123e4cd691ada1d5e38599c110f21f82362cd571ab6353430ec5812c4d15961ea8749250a5af41f184d92d1e15666b68c011739136694283e30e925af43598677190a26445bd898d0e661c2c14594df0fc22fe43ab800f0c26187c07e8c7e870306cca4f83e30702320c19494af1b110e06a4f83e30e9e505411c838109b202bc27dcc7b2d1e358a26ccd692d1e32021c0cd4d2d1e31d2175c2eb192902be21d86a10e7a14fc248884f111e223442f927510fa1364269855911ae157c2b286c509f61874bd69a4d31c61f2414880ae85d70bac1c08db893c75fe490b88f72a350e064f182eb19e236b439e8d711ce60ca464442eb85d60e046d84c4fb2ea213a1c0c9e305d60e02299c53332f127ae1938fb4870333bc6f98739198d0bae4f182eb19d21a7c39c92011206240447f9275241e27ac21d97f90af231ac1c08d0c915f522460142eb93c60f544578d8905d62242457c3d50e7237cc33b93cf1c5a22bc38a8713189e381c70292050c265222716d3cf1aa1376e6418d6b07d25a3a4f1c9e3192b36046bf8c951c4a346c6ed83d50625325633b8c951a2e48546804c9587aa32541898dfb19560fa4cfc4c9587aa32446eb83e90e76060464a4ded91da1e8463c4d2da35637fa4f1c9e31a5a36e26a0c5af1cb134b6c658db31abe19dc9c68d8e93c7278c67782290c4318846c64cc78f1a331647f920f198735744278d8c93c7278c6758699195b480447f920f18873374bfc8ce293c7310c6568d6b13c63562656c3d50cee1a649e797631b15325633b869923ea1e0447f86f12d09310e62783d50e72310c6288d890cee1a643c087150e2632547024c4387aa0fa463a934311fe1e9c621871518ed325611e975a98a31ce40c0947c989f313c1ea8c373311313e1ea8c75268623fc3d38c37188764f43f08d6a986f1c5438b8c0e98531c5438b8c28985b19fc9744c018cee1c2ccc74be791e614fc4694bdb8a7e300442749eb99fe690c6814869823e65aa2abce0d185a2f9210fca97220e155cb269107043e27ac2ab88690e3e1d0c8ae876d122e184c672838b293e0f8c63e8ba31b260ca4a4249eba82a087a4f2d70321220a32493c325124d1e4e3c9989c8aaf155c10f89cda5f6441a2abc21f18860ff45ed8d970aae38bc72f8e47139a508462749cd8a7e33144f299928fa714fc3e993508aaf2f6c10f8c4307fa32542ab8e5d2842365c30c8e491c6214fc62889eb198d155e64a8bdb1b2e087c62183fd2e3a27321bbd8b506ee155a4e6c6770e162734a108be6939b3e7447a88f324ea22544e68c370c32677a64ac21f18860ff49424bdb9b2a3664621821f07fa2f6ca1087b497b72f6c6214c49a3f6170a5edc677043e1d0cb1b8bda9887441c10f8d2d1b3233948ae8ba318fa4b8c93c88f9327a359241ac77b11da48e40c085b50b66198437b8834939b19dc38589cd1c5a1bac6f64c37995a3254ce08cc2985b0f948bf4be7988631243758c2c97b735d46c1938d1aa52f563818770843f087c54b47d3a42e650a3d7d9550ee5087e10f8d9a887b12448f297f8843f2f9c10f843d0f5e10f410f87d32842107c1f18bd50f211ebe1ed8bda887b2f9c10f87af0d0630dc6a0829d07f25f34bc5843d26ea05e46ba8d532c823902722c3dd09b5350660a8ba31aea1a9c7224c3797ce1ebc341821f07ba30dc1fc982c986f2e8c3538d4097b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15b419987c70a290cce6e58c2b1bba0ccc6eb456d8b761c7c2b68d61182235cc69e871d07a20c9c29e98950be353542dcc72d279515b62ac871f29f20f3c2b68c130bee22422b6c71f29f20f3c34c856d0af31c7429d83270e72234446988ff111a1e5442782648adb358c2b1c89107d231da2acc7c71a9a30346a889a31a9d08461088cba8a2b1a646ad9437030214fc90088ff241e45342dc8c0d0cc250ea268c4f92c35122e397873b196500ee01d8baf17361a94268403b807616ec6b8828b212e352c6c78181310e0c9cce5403b8b7600ea199c72f327d00ee28a8333079e0f448c2848b00761564ce98c108ab30fb439c853b320e64ac4818d3f13da361201dcd6b09b600ea245d9d318190cce2ac848b07da0a2c39c990711224d6c47f914d23c2674c5ff403b87da605401d85f103020cccc95403b87da373401d8dca8a2b16ec2b185150ada2f645db8bf517ca2f44399870f0b0264fc9f8939716f263ec5f5456d945615e42b685ff091a6254447921710aa241430384f9226e65e4b0d8be88c0f65c45dd45ff97c22ef4aff848909f25604b1d8bdc8adb2ee45e48bc70912484228aca2b051615b44fb86791abe363c6b88515091213e4c62961b111d15b6515856d0c0e18741f68d8b1aa217fcb3784891d01181e33c83ed302a35348fa84890c0d18760c0986c8bff19e41f685ff0912181cb3799071c4d181ecf089028bff379c3fc8de28be3674c61a456d87da34ec69f8d391a7a14f49c84563945606cc38f8563212e15b45e28bd9176e25a45f28bd12a9e6254057923917e21d14ce989b316f115b61458d4b0cf2198c6c745638366158c2b64579976a4f3c5d9456d8e3e2e845cc895117362e7c5ce853d312a02bc91c8ba70e8a26ccce98b748ac71c7c2b183cf29f1158e1f6828b0ab2122c39c8c950cf2386a2accc8d1a9d14566a58d5f1ae2369427c9a4e89a32e845cd8c4f173d02ae3998bda802b00540558cee87271ce49c940ab872602ac8ef84d08a1b413476c819b201113fe71f84ff1c01061e35e87453186061a27dd9bd0a1a3b5226cc00f0af1111eb5f92f0830f1af42238187286508a65c582291b71134600a8878872700541c94229845235fc5d6910b1b190ebe4a782c4872708a46dc86211afd09363a2863b049a5bfa127d1933375061e127863b308100ee0c0910a802b087c05581870d72005428c94150076171207ec06325fd00ee14684972f164b8484890c70be900568ef80150076611c28a8ceb19c233b466f856d33364a6c67488f30c26187c438987d19ce3e54ac998b2807700548ef803b002a477c28a8ceb19c231842b68ced19b6337cccd8ce9241668d44798ce70c26207407e9997001e300a01dc3ff2d7a4a143968ce919d633b466d83af0e16134200ad1df0f82005435c93850872611c8ef839307aa06cc24d855918ee31ec5bd853b00750056ad983d523be00548ef839307aa126c2ac849b18ee13642c085f0887b626469d43939ada2eac64283e52d1d0bae6a3883f1b1500566be8c79173e005469e4187830e33c40c384fa80770a2c2c0839303021ccc1ea82eb2a36382c479887b11be21c42b1983911fa00ecc3d41878156087c0c385ff0a3203ec303843d19c117fe055821f030e264430e88ef1a5a17fc5c0823517ad26463e48bf311df13b4b948c5107d232123e4c519017e5e6407d92450dca145c1da461d8a3203ec303d2450a3917fe7f78d608b171abc10a86850a3203ec92295ef28b1061e0c38cf1030e13ee055821f09f636022bcc0410ee113eec658c8909f62ebcc238d4b2a0a23b491c8d71312a363a27dc3e52d1e35c20c3c18719d6376c6bd42c9821606520c3c0ab043e061c670867732e223fc3d384fa830f1a640c383d51bda19dcafc41878e72061c9e7984704ca0b222b6cce119da187466f45578e5e1ce468e45158e2a1c2c68944fb8ef21c5466f443d99c65ca467643af8d2e1864c5f85ff048210e4d3c43938e161ccc1938be728f1061e1ea8393175215b46c48187284e23ba1c9c3d50cee1a6443393cf17410c1e05f8d1f05261454beb84eb04826302164c3d5060e363c6a5853f030226a416486f107590c1e1ea8c511b1234fc1c991f485d70f5429f818105920eba055c21f05d602ac97d8879248e1cb4a0a95b325f61ab41838ce107aa2e7c63c8d790aae0f546a78b9f087a264469e4307a46a0f8ca0a95b325f61ab427d87c90a7e0f540c083070922463c32d928a860f0f545cd8c751aae0c1c2abd9c705bd13ee67183d51aa211b65d08c7b08da361a268d879115511b61228e0f25c510f66428d470cfe1342183c3d5173631d46ad8d3905160ca43858c2c81570bac10f80ab08da36e427d8cee85c310ec29f9351275e10f444780a9050e49d4170830689f736346bf8d5d2c82213a236c6b108da13ec6958d211a125fe4447921710aa23dcc65908913c634c469a86810c7a4b2cb1f86e1083633f427a978889f7338c6709a2b19b911b623685571b02634c1ea8d5f2ff2485c47b908909f636922abcd8f08db0f5423681810aae331c63c455787aa0604448927107c60fa4447885f18ea1a9424894d289f718f4b3e446d9aa235cc23684ed04ca641c47f87a707aa42244398d8488db0f541f090ee84cb0fa463d40ab815633bc055826517ee390c6fc8e5b109e) (ReplayFast.packedGroup 6 0x1e7c1f195b323be674c6708ce30a7e33b46308b8d19be300c387838f064a208a057c21f002a00ec05380ae8593047c00340af99c202bc67882e10d220b2428c92d50b761abca4b972d22563bac66d84a7222d0b263488ceb19da337ccbc85811202550c4388895340a339a057c6910b76674c0578ce3072666b4243849f09a214cc2b182c907c633c439c88f105d6155a164d9590592606a2b1cd15342e3442299c53f19fa33ec6028cf518c61ce49fc4393b3a60e4c66d8cf10e7223c42998557911a301c636946d20a914ce39c869918ca4e4a1c9ccf5091a34545e69210815f02bc12442eb8d320e4a053c21f0076005405391df05d61f0221eccab1bf608d471342eb8d7216ec3cf83e323be674cb66815b288220f490b883f087a0baa0adcc7b0bfe358a053c15b1b02056c10f8015007614cc05399d31842155c2dd8d4a8aaf14fcc4a856d0e823222299cd7102b7087c00a803b014e056c2998683049202bc5f982490a7a060439c9271242e15b448289d733a60c5c5ba453382b6087c00a803b014e14ccce985570e5e64fc60845578a7a35f4608871f0b760f44a6a8d3d0e5a15b4c4a4533814e14f40c0873924e2485c2b6890513ae674c5ba98471836302c34c85f70725056e10f80150076056c3418249015e35b4255d9a118ed056e10f80150076056c05384ab0e9e2fca255c5bb0955145e5ce935b181d12ae6b587d11a75056e10f8015007635b46b08691091e0f3c2b180a6815f146407d8517248a0c8a053cd8f014e0924ce98317095635ca053cd8933a635cc6b180a70a7602ba053cd8f0e721a642dd871f29f20f3c0ad84ab017e66b424f84d103c2597c05344d1817e17542eb81871e4213ac23b87ae814f4bc405396b900de01ac65844ab8e7205fa0adc17902b609948a84463ad4a562427d42e1a5ea4ee20bfcc1326b62e82057cd8b33421ccc2d78bff07a20c9c38882650df100ee00a821f007602bcad9941519d205fc67182e125f612ac6858cff1722319c3ab921885c3341468d8b9318da0914933417fa82a33a4ad986c1007e0b840bf846309573374670873d08765fe49d1888f0b0249d45ca892d18dd118e6858cff1a266704455840ba41e5fe20bfd41519d2340c68b8d272eca3432057c03b002a087c057817f1a1234cc6908d150a7634ac41b888d10e221f42058d3530f63e549ed811f083610ec6048ce9001e16ec3178cfd27e234c2205c5bb09b633f42058d312596106ca8a99d31811102e213951507be3022199c8370307485c482958082ff087c00a803b19c633842dd84ab34323372057c03b19e2087c00a803b015e06cc199817f1a02342c68e8533106d05fe2ab8699240223fc907817f106e337a0bfc699240223fc9078901112a21f4438853f19fe341c387858130724f6c47e92711f2a4f449488463081618640bf8182895712442468cf2866700ec67140af8b7602bc6848cfd1a42345427c8d2b106e223c42a885f13ba44dc488841b095634c2057c333015d12ae21d95f727110cce34c85bb0e3e0ccc24892111a1633dc41b9263111e1cb426882471a310cce68b86990b764d0c48188551a1a33e424484f909a244dc69140af8d3216ec6808cf30956340a01dc015043e00ecad980af066616342f881810a7a631444992790c0e126c3419247246a1bec39683e30f1215b41e7806928c60a2cce98b728c0f6314449927903024beca4f938107c6199424783cf00d2518c1458b868be3362497d85ff18f516366b181811ad61a0c92392350df60f8c3c483cf0b1a518c41e9217109e35822c6c49116fe327c14597c0866702bc6a6858d25f63562057d4152b6606cc360803f05c20ccc05785f10302631444992790c0e08d44548baa8c0f63144479275190a5ea4c9f99d3190267045fe45f18be217fe11a8d8a8be332f465c9765195502be6b1818118ee35a42f89981178e256405745f1847202bc6ff43338d820b84a0a95b30666163663a82351ab5145611a8c9286672ee46e68dd1191e30046e742e1a82a1c7c3a18095270216ec48b876d0bb61994ae38531091e4ec4035970f11424b442fc403b802a087cce9803b0a2a0b8419985fe8ab31d444fc4333807614541708559066635846b9853d318a485c482858d2b0231122c6c48b0adb0c9c38e93ca8ab300ec28a82e12d9a00ec28a82e1064e156438e84ed0e7206046f045598e7235346b18bdb1ad90b8638f85bb05c215646ef8e031c5615e4623455985c215646208c5b1866313435889d1318a316444795952cf91566170954f212e1c7c19385590ada047c38e85b91caa370c35889d11ca20c5c39e9725228252ca2acd54f212e38346ea8e1d109e060424886b113a2223cb3a8e1910be0f8c35094d285c30b842ac8c110e3e353c6b9857987a214f42dc455985c21ce429d85790ab21a9460d8c13318a1244c95888f07c616322bcc2e10ab21a942bc42e19ac2303c1e883271a9a1a946b58d630d62274444895fb1ad20f8c32d82e08a2b14542f885ff8fb217fc61088691b6d17fe6208e1f1c1a02ac6ea45f18e3e16ec84b85f11bbe380c7158c4733fa16e22f8cd7118421c7c84b954f0ada363c2dcc71d064e17c4c62456d9bd630cc6dd94d5064e1c742dc883e8a2b15b428a85ff1ac235ccc629217120a65e46be45ff8ada1a649e784ec8a2b)) (q (ReplayFast.packedGroup 6 0x3ca85401d843e088c00e801481fb3b34be7903e803b007412885190d5e1a0c37092652a6e46dc0ee80fc84a300741ee82972c9a4994a9b85bb230a10fc0e882e10c961ca4ac48e84849b09d46098d8918f6362c1d18d86803b1ad4b26801d0a321a0c12480fb0dc20b841418635052e50cc03b978b0bb605c4c2883dd09f50076b2686b507ba0a5c348950b2a6e16ec8c286710df606240c5984d003a0dd424e802d2dfe18441179810844700541678063014f0ff4b8e4063843e00541678063049a087c00a80630446029ca10841f30d20f8c0e8827709ea36e46d88db51186368a053c21f002a0b3c03182232842029c1fc8db917da32bca1083e3083e1e3c48192751b62321c6d18dab2fce2eb2111c063043e0b3c00a8223060e0934128821f002a508420f986907c605e40e8827709ea51f46c48d851186362a13bc2770bb50c1e11198d284ef61a41ec971b1236289c11b974284470054031821f059e088c12682cf002a0c1c10f422380c6087c16780150446093628c80fb04ed088e00a824d043e00541ec841f30d2029c6448db3175e36946d68713113a088c4fe4307a842107cc3483e307f205e40538caf17da0c1c3c788ff32ee1e9c35b40a7a8420fe40534307a8420fe41f1841f18f62e846c48d852ca2240c05392752fce361a13bc6af052e0f64c34868724421912126c3f92841029e35a874531865084c3492210312062c0ee80a70c225fec22540a787b20a5c35a874531860cd4ac982770d965b64126839b0a365e62031c063014e0e7c60f8db5190e061e1c790de814f018c10f82cf1b72061c6bf8c1f1b621f2441f80a6830f087c00a82cf00c636e434c8d7f183e0c1c05398471a9236342468186814f36ac39c8c870c76363429f80a724490c1e60f8c870e721ad42b2863b1b1a14fc3ca890110fa267c6d187210c6226720c3d2111b19029e47f9a0d1add018e031821f059e00540538187060e605c3fc4307843e005416781870fa2188410f82cf002a061c3e88c11043e0054167818728f223cc44a881d11ea228c38b9643073e1fe46bd8c791afa27144e380bf23de19dc34c832533be1cd41c799971e520c2436683550c52189c0ae80d30f6d061e268818684eb304c63d838f1b15061e0c38c1284a31ce424541879ae6362439c87170aae19dc34c8f9d325a23d447683e3114644d48fb8ba1053a5b948f7895f0d7a0c244f086cd09ea48f491482510fc1029ec698063843e0b3c1c98307014e1e042c5821f059e005434c8187053a0fe405f91ef12be1af418489e104ea44f49cf83cf166202e418a84f5257e491427593ab00c61dca2c5c2cf002a087c2b281870f01159635a8745318615920c3c7d10ef21d5c5fe40a7860e061c3ec8c131ae63e74476913511ea228c38b86990cee087c00a8557059e029c1f187af053a47bc35e830913c21b3427a87e12479061e6c4821f002a0b3c1838c130aae1c5c7ce88f511da228c89a8d730d3219dc05383e323ee2e8405f91ef030e0c2451f884f0d990c1e10f8015059e181c1c983070b16316c71e8e690e2e51e429f87d28b171f1c6c043938b161712183c6f91b66163414e83f923de611c35e830913c20e4c7288e2b11ea1cf434b927501720c1c427c4f52489181e10f82cf002a1ad43a298c30aca181a225c44b0059181e10f82cf0c0e20fe28c88238d0e592a303c2cf0b1a30846c0853f28f223cc35a94cd0c0d16366108baf1b663e7447691350b191fe63bc8c1d2e5230423bcc71728f2590c3bc44d18aae605cd1c84d08fc332bc34c8677308e02fc1c988f524ea228c36684f51e4201cc1838d868fb336243c0c7811af51f4e4798cd531011d5e3ab88ff0f4e3e7460847d1986e590a3e3cc890a7e19dc3a0977b18411ebe3e3922d1741134626887af0f8f47dc5c147af9742362c472951a8f03526cb214565adca0fe405f895f030e09442b281e48ef323b489a8c790eaf48b45cf47518e82267a303cc890e82181a37cc3d71841181e610899f1b4916368fb8d8e8acb062c76b844b1cf10b3e00a858d07fa50842c695b3059e163400a83fd250a329c91a8d8d1afe36d429f8c1f175a36c46d58c870e22186488442cf8b1a56cc2c6801507fa508400a858d0aca0ff49428ca713e268a491a83cf0e5a181c1678d7a8c0f181c6d789e31ab1181e33b86f9271a181a37cc6770a7e4e34617977b19310b3e6be8d4f0e16666c47a88a30cee2e7c6bc8f2f059e638a303c6770e161de447a92751736355ccc18c748acb35cc1fe9285194e35444f89235079e36246c5870b0fc223d493a85648b1b16346dc858d1afe181c2c69a2b1ab9198e643899f1b4518ee5d683f3190d17de385999a8b5f19dc6d9458d8c0e00542c685af0bee005230ed4532ce51636303858d0c0e18746a783130c430f5c608461db45630a4b2142d988760b62303cd8d1b1e00543038d511ae64d0c47f87a7083e50946c246079b1e35cc6a88c13268623fc3d394788bff0c5c35892828bef357c6c097f9242e23dca12841f1b4916bea10986907c60fe40bc85af0be3226c91b45af9a9e442c5cd45638ac616366af8c210fa636022b1c313181a36446a7455787ae304a299d47934fa312a268c8ff0f4e541469f4393b4fa54146e040af804260a2053c7390f01005600a803b014e02bc35c941519d2) (q (ReplayFast.packedGroup 6 0x11b63a18ce31b12358c01f88170ee221dc1c5882113f10c1e3a196bd11f6164c1f183072ff22234449887124f2205ca208cde84571c7ca8587432d7a1c7c2e4846d0456163429f97f9111e2234449927524f2179c2be876d0c26235c2e892850c620f8ca208c610ea2339a2f3d19b282a17466748d43174e0f44193896e8b1b1d0c6718d891a7e2e841e8869b007e1224145876d10b6361c31892851b0a0f8cc9c883b229511b63a196bd11f6136c2c983e3079e0c1cbfc889324f251042e88ce8860f11b467140ab893a088c29987bd060e1ccc05583fd0bce1634bfc8f85247235ac44b860b89fa67522c6cd891ac613f42c645e7ac7a179c7c293a3087635a22f3cd870bce358a055c7bd01560c1e6b68f851b1502ae3998711060e0c943f38d630156337a24ec533093a30843529577182517f627e91548ba3193467145938d562742255cd6d0956337a24ec2230a6612742c285932ff23e1490b96391ae1164e2c287331b1e358c9a1853b026512761118533093a5fe4446921710e2241440b93431ae112762998223093a36dc2c98d6c893b088c2998d8f1ac61ce438e811f093a581421c843b1b124c0c6c345938bfa4d0a2adc57f135914ce00e8c0d0446353463a87410a6507ce2c093db2ad21d6a09ac1f3026a30421c9c619333647f4834413583e604d460f42cf89fa222209ac01d059e156c0f9839318321cf421d8c13026a4e8a1c9c01d059e156c0f9839318265fe4447921710be23dc24887490d66509460b8593183a44ec607459392ea21143188c1b0c161a6c27e994c8ab700740f98c0c84df21bcb1a88df0cb2681a0fac181337e4a1cca041f3803a156c6a782cf03e635cc248817e83e7156c6bf83d7003a0b3c4e389c513920e4c6a7874f1ae607cc6bd88fb108a0ff41ff8d7719c202745cf41f387ae1c5c34d867709fa685484c80b91f961744237826f03ea07cc2c946078e66235c9eb875a8b1b15fc2c64603851631522adc607003a0b3c30183930ab60f8481586211b624bec6da8c87073e0e3c8654621859e00fc4c290ea8ab73634bfc888f111a48e442f887d112a225c2ad8db50e2222244b1956710de13f46d584390c2636c43a4975e8ab73634248853f07fa23ec6d8869b09fa134c2e684391f32156c30786628c0f180c00e82cf28f223cc438881711da48e4bfc8d628c0700746ae801d059e51e44798871102e35321c9c39318220e4c60f8393003a0b3c6108c0d2686240447f890510e21e9c3d59425182e180c60d8607183a1c2c2c287a9181e173c0d3936c8c0f4b2c6078c3729c9180e4d88c0e8bfb52c440b45e7887612722c6c7c5102d158e6da8cef3342321a24ec817294245ca1c9c01d072612746b98d7f0c42158a24ec49d1aba68ac6c6449d8e2e51e4b2188ed2eba35421c9cd8f05c2158c6dc41878c7636e200ec01d030e304460983932b662dd21c9cbf9014e300c1f2828b030257241d94187803a0e4c0c38d7d2ac231e424e80a719c112761c783d125c60f9478d8839124e35e20c3c01d0726061c2c6424d849a2e820c3c01d093a162c388873307260e7c0c383068b4b369c1228ba8860f31ec1838c608b1b10bc64283250e821f9c6b6458b87fa58dc38198f6893b1274608801d0726127460e8c1f17f21ccc385858b0e06163460183d50652546c5f38c128b1b0ff4a6494351826333c605458b97f258dcb7b8c0316ea15961ea92e324d2546a299c3250fcd12761c9849d0f8212741c9801d085e40ac1f0839f0b9216943e58879219251e42b282768a2f1c4439a449d814e0072217c0a700290e4e8ef801c8423084469243078a7e0c9c0c08d0e82ff35f438887cb05923582099d42f12010076099801d0b9216943e5912e826712740998307071a68e40bf8d73182233846bf897703021bb4a48438d8d5e125c26d822996624b820bfc17f1826300c60f83d50cbe1bc4b21417fa05605fa099c133060e35ec6b9869918223584128871d29d231e209ac57f181d04ce00e8307093a08a424b99ad0e721d3c0998393085e304c60d87390a7e502c4368497335a1a649e78c03102e0e4a099c497335a1a4c14b91b7236a1a542f387f112062404482880b24ea21c441287ab026635ac40b8c1a82671ce40998c1316ea30645fc8c0f242209141f9918d23a64552099c739102e358c4e08b9d18ee35a49088325048a0fcc8c68389070a04d4099838d0926180c750855d0b9908a600e83070e7208a428b8d8d1b6214fc3e6940b033a225c4c285ce8a2f0f5c2fe8c12845300741838739093a162c42085170a7e502c4768533045233ba2c5c6930e72125c14b9439236a2fb43c6890111fe21c43d38533183e205c6b7453390ae1e042994565a7ee205a2abc3f318f5145e6718cc3174113ee8158c0307aa307a0bfc17f1b1a33bc193865e82ff1ce4a3c871711da590c89a8ce30f2205fc1f180bf2525134686090a521be3cfc5188fe6893b0074245c5c90b7d112e46a9359249510be39c811f102e1c744369605226a33ac4eb8ba88727145c66f43558e42190c217405780ae42a2183c01d184236046448741064a363c29f8d710e3a563a170c6f91b71094629f853d1ac1088e111801504a2087a13bcc0f1ada0e3c63b425187ba0a5c21f964d24ca54dc2dd81d114be562440c92f50bb500761118015003a) (ReplayFast.packedGroup 6 0x19dcb79405781b600741f085c102be015c2cf4047808e411202bc01d0b82036c1f0835d083208bcc6b8465077606240c5815f052e0aec15f972101c22bac00e982b02f217240d9979f10c6575cb0b85db0b2e557412e80570992139c51794a9346e00b4b2d88c90e5244148708fa72102419c7f4864500191326c6987c70c3a5abc8229041059a2052232c0db003a08bcc6b84c90b8260ac23281412f3e176c37487af0b8a1cac05289528993036c1f085c106ba230c232c8690b8908be00e85c101b60f84645815fad4a180c38188db0d7d036e00e85c101b65874402889b03c5036e06d85c10b9206cc0af8a5f11525e7c2e284c7045e3e3482690cd2156439487488590c8a11944b989d2845f007406d84190b82057c52f88a92f3e176c2e284c70992165cb0b8189031605e4c6987c7052e029416188d10c3a03ec5178077045e00b2468d045034e3e0a454c0db0b82322c0afc01d2d4a0f2435f40db803a170406d87470b325874437880511961dcc3b8872102be69ac0f1979f03b60764745991305fa00220f1c8890345057e324935681b700742e081e32d4a13ec2e48555036622a482690cd2156297c7c6815f01b607ec136979f00660bd43fb85db21d207644dc92c121cd22a600e85c103c65a9427d85c90aaa06cc0ed8aeb05eb41348558fd32e823e320f1c8a909f6170400e8e6122ee180ca9d81e303c21d2c2ed84032ada039c17d91770c0654ec2ed857308e60bd425f8530915322a446881d903b60074b0a98d322ee13ec8718a5f18ca5e7c4ed48d1915245dc27d8e609153170445481e303ce5a944618a5e915306cc00e85550b82172427d88a902f25a94575904d21563f4cba0996c91530074b0a81e1118622a40d148c3ae4217fc97096ae915302a41f186032a761cb42ed98d32ada13d43ab84ed0413124410448a187c2227627d90ee91375e7c52f406987a20a2c03447e1919646843b9478fad4a1e3a113c8b73056089c0f385730d9a138423987e0912f600c0d08ff68f1f45dc8af86bfa2ee04bc3c7953b0c06585c35f8572912306947d14155833a3d6a09ec15502791f46b3687d0911313042e246bf8e9a579a26fc4df0d7d221637e8701315d21de7c88edd0356438a16dc003215e421c16d8f2490d34a0c29186ab10d121be2cc931890d321a4040c66925b5015e04080571ef921a6374868701665d24162446788c2119c886485ba03e066c7744857809215cc05e9916909f0a5c40bd601102d20fe0f085732c125b72413d15f03c6078441097213472100a412cc6531a5208618b96ae903303aca4b47f9b1a61f1c3fc408781da021a40bc5750fb21c1496b48058e8e180a331cd972d36305207ec0fd309e198a3e5d8d30c3a1cbc39d87ca85eb1d3499784530ce2009401482f533d203123fcc2750c3a1fc60c0863b1805197e32f81a730d5198e331903e8fcf647413b40af825a02bc09747e18e9a114a27bcf4709ed1e3e8bb96a503c10b4607d82d109d511262b9804f25a502f622480bd09ca0a543c7464383a2073432185748fb31bec37e857484972fb49128737325101562b98449088a013c0f4805508061e3c35e8293066e092a3e9cb7b2f862eaa3e8c2930f2a0b123e5c73719991f26c69861d0f8f1cbcd22461d84ea634c30e831a8c871c142a186428f8b089c73247bd82820e7209ec37d02791ede2b592e68f5f050cbda85692972625a27bcfb909ee055c7a147a98286625a209d82b05fa088476b9169089a104c9154795a996473c17e440d900a1a4c3378f05081a132a3c8c5c50cde3c14967478fa59e45a4c2a802c8f0300ac013845300e604aa3bcd4a9104e03123adc98d1a111d5e66e8d5b334231d239ac0eb05de614237cd8d30e5255246d48d9d29e2369a376d9552361002e00582c48b2b564c8e791ec8a1311ac28492990b291b36ae792d302860652365c1893056597476b92cf089a25b235bcc1507a23392331cf6f1ebd05860b088848cbf3d440ce8f5e8c9b30846068c1317f2303c39d97a28c8b047c13b4643810a0f140ca463b99da0e3c63043a3973a31dc6b68d69074635aa31acd47071e31ca318c46b0f6d18863948e8486370c6c6ad460ba0023dfc0cc903e8c0704bc096953b027d16562358594861f034418745e7852e1a44814904b0ce1174615495d68b1b1becd144533821e0052296d17702da420c0f4422b84564022269c06d24d912760b69708845763447c6422380b669520fac403220505fe1158cf4826b1cf48ec40aba81653aa00ec135015605fc6be871f003a353c6b98c1104461d0cb5e8b9f2a1653e467083cf064e07d2111c0ab003a353c6b9813502fe35f438f8c111b0235841288f85106e5e8c2be888d0e5a21c4a8a841b315e58920bfc2230e9e00740558d4f1ae612440bf8c1088db1cc4c9f43078a5a44aa0cfc19f203d08ae6de935b176102ae1118533026a12740558c1309225fe4447888d2472217c93a882510fa225c115871f0e865af45ba86a9060e306c27e803f09a61dc421c843b0716306435992850c220f8c1fe8bf90482300c3a0832907090c1e3a196bd16ea164c60c892d17f108ae60e896318321d243058c1b0f360ff4b6640ab893a088c2998135003a02ac38f822b25020f3ca8587432d7a1c7c183846d2ff22234449887124f2205c5ce860319bd)))) (q (q (ReplayFast.packedGroup 6 0x5cdc68f81e921bd02f6034800b00aa078c0478883003a59540ff824d0d22172493299130aaa16ec2eb85d5017a074cbec84eb088a5cdca198d1f04ba07a47c18f2921a6436486e803302ba034c09e41e984ee20947c890ff0a9643d205ed65503d202f42b941e380d2002c00e824d00aa644c93281e283f700248f8408f801601549328069310607ec00e859f0f52023c0f341fb83ca4bc4047c5bb2e4101a600e800b0d2206740fd805500d2023a0fdc01d00aa002c348819d3106023e93282f080d346bc2964055801601a40e8953703ae0754348801d011e07fc100812f03f64d8c2018a150d7a61442ea85d70ae6015407d844500ed07ee0478069003a075c0ea81b303f61d2cc7894152c2a17542b99917252e567c26841fd806600dc7cb41fb8016023c03481ff025e08040eb81d103aa06cc282953708061a442dd873530a20be4268406980161a4400e85550366023c2e4824d00d216ec1ee95370316542c14b83f9230a03e421f84632db2076c0ee96b9346e5994d2980cb2b262bac0fe82f512fa07ec46881a70fee098c77a906b1f2d09363a3859929ad01a604783e3003a01a49b184030016200400e936331a613b4b66849b0f8e47d447f914d2882269c6308ced19be2574192987f065901a61f1801d04d263c4a0a96150e96180cb66824d05a25b3418d82770fa601a431d426987c6634c3ab84ed092209a2047c3e300161a4400e819d011e10641ee95372a160a5c8c2843f03b61bf4d1b85bf08720a9c665978b0df10a9e153864c833b1d1c38f848f00021dc2047c01d033a4d8c047840284d31f1c86f87f106f1067600e800b033a09a43a5860305e30a9cb6642d19f06047c1d142a7a1be19147d24269803a002c0ce81e38ff2437a0d2c383211d06763a3871f0ee20004823415f983a0f4467640f9ad4a297a06fc0df336e3fda06fc19d03523aa2057c6351815015e822900503363b42005c01d00ae002c02581410b8202bc2cc88cb0ee60a0c8c0847728665872057c00b22ee015c05781cd01be0ad428240df9142002c05781d5039a54e2057c057015e0ad400591770b3d036e2ed850f0b8902be00588a1003a10642e0917700ae297c07580af02f2062c0ed81d92b125e7c43185db238e1b2c1d740af801645dc645400b803a170406d805701be0ac41f080af03fe0adc15382b50baa175c2b9804f0a0a07440e783bb0312062c07c8445089e347c00582d081f3037c1f08057015e036c15a801d0b8221bc20c8505039e05e42aa81b30b8a128c3e48f831fa23b445288f2881bf02bc07c8057003a227406f85d5052e069206fd5a52ca60fe41e4965d273e062c0af40db910602be02b80af01be007405780570aaa06cc5308aeb01b6297c15980eb14be39848268fd31f1a41d4bcf88630086230413490e921ca1f7406e9752815f015c00e878f003a015c0f183e106ba02bc17883f932b10bc6024953b0c0602bc2b9874d05e25b943c08c4883c7007407c81e326c622141c3953b0c0615cc877870309f61ed4a1a89570b860fe426f922083c7007407c80572a76180c38190ef09f61ed4a1a895707f2568207cc05701f20adc18e801d03c60ad407785c103fe17542eb85732e56468450b98bc81f300742e081e30baa15cc027844d03a2103422d844308e203e41e3818b2e4503e600e85c1065e21bc2e48555036613ec23290c91f923dfc86280f90a961642232c4fb0fcd103600e85c103c617542b9804f081a015a226c01d0b820cbc0f185d50ae6013c02b85c90aaa06cc226845b08e2213c27d90ed1f1a3f4c87290090a966962226c5d50ae6013c206c1ff06450cbe44181e380ae078c197818b081a0d7418b831f018a68e42e2440d803a170402b878f14be1704197801d00ae1e3c2e2852310de176c2cb961702f2585465285d10d560ebe3e580da865f00742e080570f1e585441392f083c717042e2852307c2007402b85c10f1e078cb0b85db0b2e297c0758d2e83c70f8400e878f03c2078c0d188210b8a585c1468445065d037e15a859e815f54ec2b99609015d036e4688047056a433202bc01d0b82015c0ff820101b61d1c2cc886f0fc2232c3b98771039a074c0ea8a290c9269ac37f991305fa642c1f084fb0012438a06dc0db07c200742e0805701be0ebc0e681d1039e06242eb85d50ae6013c0d985c5081a165426843af81be14144418056857f0fcc5ce413d8a9618c206fc5c100ae220c2ea90df0b8a09dc263962481b7015c06d81d5039a54e444e40db81be170402b801d0baa175c2b9813d01b607440e7818b03125974168844d0892472c38185c50bea0f1206dc01d0b82015c06f85d5052e036a09ec29701b60744a02864281bf13ec02b801d0b8215542ea85d7057e220c4de822b03a2073c86690ab1fa621dc8768f8d21d2037c13680f908d604f215fd0cd0baa220c13b85c5098e6472117cdb5183e0e3c64341a581b607440c5965d078a057e381844881b715cc027881680af00742e080db07c20a5c11780570b32587443788cb0ee617140a0979f0a4a1a4c1d7405781b608bcc6b801d0b820f840af846500ae076415f8bbf23e2011c3e887d32f660b5c78b81a51cf90afe15d81d907c21064c6987c731ae06240bc979f0bb61ebcac891c70b8a1cacb11861d098e62ec6ad8d591aba30347c190710c26) (q (ReplayFast.packedGroup 6 0x1cd65498a95151a4dcc54f472b8e5e1cec53a46f98cd219b437046ed96662cdc597837715fd1b6e5a38b0516a22d4c1bb8b548aaf155c5d046d98dee0f22366d76d1afd1b2e178821984322c2a35fca9f14f66684532466f8e5e1c2c8a392028cbf1604c8444e789ce2c62326cbaf096233c2322d231223d13162628b708423084472a4643aaa24eb231ac1810f250dde385999b11e6225434b861906ee3cba318d1d724e118960be93e92ce518760be954a8c1717240318ca70029180ea2290608ba318644f54591846a29922c4c80f14f113e657d8b4516122dc427c83d7023e0c9433b8fce8ae335b408f8c1c8ab757f453245438e2a2a422a0c3d519d508ee58c8b0b04762bf2297d99b0e2a2c62272ca3b1492292c519871509ca57f20aac155056a4bc21b3c76106cd14b65a48c8316d22cfcb478b0c8a130f8400e44f995f62dbc1c78b0889ef666c38a870b158911062208f68837306e4487904e85730ae439a44f1953e2a44532823514f5139e59385811635139651a83f514c9138627c8b1689bf595c54544d18dfe2f52264cb2907ae2be2262cb3916962bdc583881316c911c6596847116891276527847387da29ea238cb5f30862dc2232c4b7098900360a9800c88c76694504419d849a0672226c5d334950b9e38582e6840b176410244438de21892214c7d91d69104e1e894d4881b1c6c4d741bd8cce14ba006c1bd00190f2639e887e878f1c9476343bd8cfa512a1ddc3ef229d0ede554842715bd0ebe079847f25290e8e0b9967a800316640004393807e2a721c1d00f14690b5654a8a9b146a2a4c7ba8a8e83770b540dd437dad6e1dc21aec06100b614da19fd05103523b72197c01b00ba04a217fc0eb0ba2525a0cfcee9033e3e8a17cc6ad03b10bd6a4692f085e305f40bd8ce285a32c9c2618b18856f576c3ea84f083374034828819b1db90aae63a84fd19050496a958124854f1c2c1c941a5b1260df40d242a18d5a0a7e342833f0ce109a642d906284c7156c2c441bf8e5264320dcc90d037e06e4786422b87e62bf2113caf9164e0e3c57e421983022c720f4c6870d5a6144076968a83cb4254c4d8fd683c71b5436d809082ab398444b81551ed906668288f91033240320ecc6e92b961b9a0d1c6e70dd21aac32841438a9610a20a0ceed20ce066c8124055ae06125c848822c803b037c286400b803a002c02a817303d205040a1967b204d050600e81e90e8e002c02a81730282050c2cc8201010607540e6967b259a1bfcc8581e28287002cc9b80548283007400581e9100a1d1c02a817301d256ec2cc808303aa07349d5967b259a1bf437f87210ae2642cb3284fb07c2175c37490ab21d243c4804991d0d8e3822041c7470ae61f642ba804f27ea258202ac00b00aa00740418599073d020e00e800b00aa020c1cf80010ed2411a041c01d03d201542cc85c080ab002c00e805505021ef43ec8573009e020c2ed80f308e601dc0a085bb073e1d1c3b686910dbe5c148de4141803a002c02a82810f7a15cc02780830bb603cc23980770fb207a43a3876d0aea1b7c2e285412a3212fc2599791053d020e00e800b00aa0a043de85730fb2020c2e081e90e8e1db42ba86910a82123cae8814103ba1f120a0d15f107d020e00e800b00aa0a043de85730fb2020c2aa88bb235213dc0a0839f0e9e1d1c9fa876d0aea150482382b706ba63f42df97910c0a128c4ab8e710eea13347e285091dd2224483141418016015414088bb235200743de81e7010608aa02ac00b003a07a402a85db0286012407381410b76409c142848112fe1ef498384e111c214c436c92ea8283050c02a85db003a07a43a380830282077404581d90892089c0f2965c8283050c02a85db003a002c0f488050106068c1f0829703ca05040ef967b079a1bfc96641e580921d1c3ec85730aea4b342e285410f2212ccae882aa828701542ed801d001607a43a381430e3e409c14287bd117615cc2ba85412f2207941ae84d3230a1e2426d8eb50db1079634898fc828701542ed801d001607a440287470106079413181430282076c269967b10621bb4c8992cd0dfa1bfc2b882190316171429184bf08260ef452f42638bb61d1c3ec85730aea079c96685c50a825e4425f84b3264a63f20f2c0550bb6007400581e9100a020c0d181e511760f8413e83b7058a12fc2e24055803a002c0f4874704c601242e0871f0eda0a143de85730aea1504823805503ba022c22486cd09a60a84ae887870b7e13948d982ff3241015600e81e90e8e020c02a4263803a07a43a380830016098c2e0871f0eda0a143de85730aea079c2a08543208e0ee40ca86910b7e19bcc7e87bf2f225762131c01d0e8e09a4005422bb1ae297a041c00b0106134cac4822b0982176a115c01d0106002c1cf85c10e8e1c7c3fe94f88107002c00e839f0106176c260972111760a1413140838016007411582a7073e5c8434980830e8e655426984c10976170438f87790eda215c0a0967a854f0074005839f0e8e09a645d82850eda1c7c2e04263a04e2222115d687001508661f08a5e83d30e7c00541e387c213ec24e822a827b461410c40bd8d620ed48dc408f8f8e634a034c65f0c15015600e860325e1002e005801d00aa01a4047888303c602f40e781ff049a4994c8985bb0bae175407d84eb088a) (ReplayFast.packedGroup 6 0x236350828b0cfe12241d0892c803b03e4046801d0bb60034a0a84f500ae037c5248a43148a291c34b86770c3258ac27b40df85ea015c17d948d282a64d4b16814b029a037c039807120fa008432984bd01864cf48a1811685f7143c9b1873515122b5c81142f5a82a13d417a81f9149254045218a45148e546c34b867733ed0bd68ef938326d23ada134ca692daa29fa0a0ca5914ae294c52a8377149903e6046801d0bb60034a0a9251149e03e4294961525f6146422b93691d6e04c40a08a3b148628f45238a390b0269da0a0c141151e2a4432f8a9282832b9453a8ac5159e2adc3508245087614ec1e440f9803a00349288a4f282a03e406d4117ac4a2b1207cc5db001a00740469415146a07e43a191df0c5a171428f80f9268205a446540f988a620d401493ba819f2b3c5368abd046a2a0a046c191003a176c0069251019e0234b0a923101e7464451a408d801a00749288a4f282a023406dcaa114ca2a6c54e969f153d02362ed800d2702527c1dc979f008e40a202bc7432201011e07989c2803b036c00685db003a03e428680470b8a149425984bf0982023459482f5036d011ea0a979f2412142459485fb00e641f42299191097a12fc918874b32265124310401d81b6176c006941501f2011c0c885c5097a14942598523097e1304046864f28d200746d78b3716aa2d04587867709220604017401d87e609a400e805707c21d4ca1f864b028102369b480c3011a5dda023c0f901b6176c006941524a24da42e284bd0966147c29184bf09820bec3278047282a1b6c37687f709224bc438a811709ce001a327c447036d0bee928941505f6644c3ee87f90db50beea0a920908a651241e186710f2e1884a8782fb144a0e7c11396a501f91886a0a9917268263a4b5f80710dfa194cc11862081f3176c006949f25f61d0ca0a85c50a4a147c26084d90c9e03e2337cb2315fa091457940f981f24bc2327d8af025e1c84038864f143118b6937962d029666943b98b892cf103e6a2480f8808f1d2c2239916801b00340238d8c8b5f4f1c8c843f3a5e263cc00e42fba462464214dca8f1526204c54d4211a6d20bec9d040478bb6143400685db0b5e171428784c10536011c5698ad915622b5427b872f11da44d4ca440478bb600342d785c509820a6c25e8211073e09d402396a500ad084628784f512b618b410888f51146362433b99e50c26529cd124211b3360fcc108462d9caa37ac72c86770d36666c47a88a30d92184c30f87c485372a54292851f109e002c40287470a1e363c9788a5f0a120644a2489b5053517ee2849349232116be00685db0b92171428785af15a62b2c55f8ad9156219dc38a9429268516be03187911b1d14be34c87e30f191096212852e8a13039c9c3400d801a2a842ed85090a1b148c2e24509801a176c2e2850f104e2a8a1b4caad34862aba0c1c3e9325500362ed85c9001a1714292851f03060da40058063109e21e21b4c1910a1a408a0c1c5db0b8a1304291851f0a4a143c00685c90306002c8328eeb03520f648774183898216bc6dc83690a12060a2d7c7b51b7114360be8181162114260be902320ca167c9c3948d3435092e9128df081bf01ac073814b2321003600685db0b8a1304291851f0a4a143c25e84f50b9214240d9800b00c6213c12580df011e17ec0bc870b291d092e18987fd11ea228c1258313001e19dccf28613317217ec30f8d548a1314243378b27162e0ccc58c450989821e3c1b4c84f100a167a006c5db0b8a1304291851f0a4a143c27a85c90fe2632c006800b00c6213c3de877d11ea228c1b48179030218b428682691a1234cc69a98f30d3619dc02b87530d910da63de877d11da48e465498670eb50036c6581910c3a16bc3de85090efa14347fb92f1068223b41b496bf31e648e48b78ff903f23ebc02b800d0f262c4a2d7c61d0322632c2d7885787c2401a2d7c84f0b5d1fc63f8800b00c6634c427c74709b11fc66b887f1165520fe0be9672906b4c549a5483187aa33b2413ca9d2f4e2a3a412d04914c92086d218a92902f690c536481582b6338a407d49323ce235a3fec77d34fa51ca3fcc7f70e2a1bb441b888f242e49d447b999b15ea320c5b0892d16911bb63768b348fef2cec5a08b3f16020ddc59e47f18e2a05f4a61921711ee5094a3c999b18361f9e20f8d9e8fc32e3c5e18b7d046a2ee23eec1b324624e6c88f418396da1f740c18b388fbb2d0c41b8b388fab107c6aa45fb9ada1f1ca044211842236ba1f9d99b284a51e4725841f18950a6e58e8d631b1231ec00587150cee1a64cfc8335144a155cccd83e311b623d40c588a3259e0a6ca078d8684972c946b587d51ab21c542fd869f308e320c5d485a507e648b41259227120610e432d880b324a58ca06ac1b1035a03540b047d59ab252ac6d347cb8d0a592a3e4c3d5106919be33787831b5d1f16a538e4c8f7f36bcb948b488f7b1c2c38a8e1e8f6b36c403187b516511e463c78d890cee35cc6b199710e2a50a23c7c7a929ea2c923c1c17d011118c60be86310f1d16be5958791242e23dc2d787831ae11ed60be87cd1afd1e460be87908f5f1cecc9147a981121da4d21817d16311e46a6192711c051e3eaf88d708f0339dc8c1477987ce5a3a3b4c6770d3248ec3b4817d16051da633b869924761ceca04817d1675))) (q (ReplayFast.packedGroup 6 0x477ca0a8e351af60eec1b08b52877704dc7f3439386f23624a41839315850e8629d9467235a21ec32e93a687272cfc5088dfc86f338f45b58aed142239521b0cb3505d62d821accb0534862c0a19fd971195508ee142800d0b321ddc19f94150476182c1ac435faaf22a2a11dc00d067e50543bb823b282a455a19fc285001a16643bb833f0c160e4c1acca9d15462a4438a835933350cfe02b82850eee0cfc8ab87c30706137c272433f801a1ddc19f823b8476632c8079500847710142cc945d06be403c11d433f850a00342cc8361080a51741d08caf06f2109488f95e1067d0e8600684050b3251741afc35f16550de633b8699243e5daa1b0c40528ba1ddc3e1852d06bf0644419435991da44d42974285850a00342e9882285f71abc7d44285801a168c2d0832305090bd63eb910285d710ec9d14285801a168c3bb851d0b46174c374875f237e16643b293790c264bec2be85c5050a0b5417580a514bd0bae15f80a525e10afea878f38850b182c54a8a9115262a6c5518a8f0a7a4aa213dc6a10f71099665f8e57046a34a20d8c00f2ff9066e1968da883271a1c8db41898e6e659a0c1c3f5163105fe15f8c7682c3099467141499cda5fbc9999292827f2e345bd82351755045e227941b268213ac333806b11c5043e08788f0805f061438a832707a61dec01788ed0cc2531a087d217120a68fa07cc747259e289206ac699251d033e54a8059b3a6002a006c00d01f22a5200ed18506be63ba006c01d001a03e402c94150bb613d406a961525f648d495883fd019e043c08b8a90821f2a045438ce914fe16048cd40d58bb616ec08785db01aa13c208bca9f046a1604134919b14e5043ea0a85bb0e3e1d0c8ef891727021db4ae3907d0cca4ec4b3d848f06be0584c7740d5ab660ff420c810f2e3a062408b907d02923daa02cc00d0b7603e40bf805901aa4ac4548853d027d03565558ac9094203542a3405982fe03e435f819302fe03e400e800d0b762a4429e819b2c3a09343a395c72c26016409fca7b14ca2a3c39d818280b30934b0e87472b8e409c14293b90a3628bc02c9307027e10a44ef97910d1265ba0cdca8d153a29ec5328a9307d20baa0c9c0f9154505fe07c800d0b7605fc546848d04f61cac932953707c605e41bc417fac9a00320afc3db13e103e600e800b33a6003200ec00d003a03e40af8ce300ae056a0afc15f152229ec02b8591153d05863a1876d122e0d64968415f8b76674c0af8d3b18161c7458a8cdb326a31cccbf8d3c82bf674cc9a825102be2be457e8b0b16322c6c38e83270e8260c20afc25102fa614c446889310e249e40af816100ae5b343e0871d2f1e65fc64241619806318467083250e8241520afcc0f18ee649c66f4099a82a2a6a00ec00d003a03e404c8a95001a007407c809933a628d453d818515462a4429e94c3112649e444583cf09b6461452d9603064e1cac9e5409981322c7404c81911b1e338c6b183ef02f6674c609811f07a20c9cbf2883d24f21fa448381b1012e057c6c5872f033665a420388011aa1057e2c992251b0d02662dd815f16562c645858b1533a61724c4a88930fd6223443881810a7a2be408f871d07a215b4a8a95130a9e06b43978739084202640b0415f8b7605f40af817f2986224c93c99d30326244c66d97e51815064e0be94c3112649e424682f507de064c44583cf077a461460b42f582fa530c90b8905111a21c429e8c03023e54547c9841b19ce1c94317926082ff05f42dd99d305ea539c2da86f3090e123461197ef02fd0bd64499279181e53cc66f415f8b76352cce98d710a7a05f4c2e888d10e2207417a8c5d1842047c2a78cf102be36da17acd7102fa6174449927933a614f438f84db079e33c43268c21100216e46af415f8ab215b206ac59315d21c7429e88f106c2223200ec00d01f20bd400e8383001a16ec51a8a9d152a2a345488a7b0d324e4c37a872f013e2a7c023c3cf0c01007617a85bb0b9200745858b1d16322c540c098950a7a223444999d310e21fac57c951507a2047c38e856d0842153c397873901a9007600e8ce31b12358c1f780471b1659bc47f914d2fca5592023c69919c60fbcce98c1307a20c9cbf283bb107235cc40e89e90499007617885bb008e34ec00e8cda808f0bc424685b51126485c93c890505f6057c0238cea82bf65e4676888b33a6057a17dc2f1091a16d417d8ceb2916320a17dc48d05e216d438f9217120a224c93c8699230653e41e7888b18c10bd655185bb1a962cac6b88d8f19e2425cc81889324f267b4644427b8b122bba0dfd58d144d050690b890529da320ccbc8c84811b0f7404640f9801a037e1ee85bb011b5fcc34882972a6e6134920806d04f612ba023c18129c50076a7194c2801b17242ed800d282a0074ad980df008e585428c8523002a293c5508a65151e29ec54d8a8d011a2a4a023c00d003a56cca0a814101f2176c006801d01be1d0c9c080470cda1714292851f098213641f098b68283176c0069415003a037c0a085c9002a1d2cc8985c50a3e1304c8b81db088d0506ad985c923be4d8c2178a9f01b6050208bc08b2f29037ead99415194e0ff420c810f34525c7491a979f03161becbca8f6b147e597c039807120fa194c25e98b901be03e606d8a4e81bf01cc0388653037d00762ed850d0039) (q (ReplayFast.packedGroup 6 0x1924319859928664ac42ed88e1255501e62cc848e803f148c03c86490c8e027400f85992c3a123ca19401f813a4bec00f80790c8e192430985230f9616ec30582330afa168c3af876502fe02cca19986325061ac407542338a4605fc05994330bb502ce497892112764814492409d803e01e497d809d0ec2148c3e580b282ff125c35790c725c102ceaf08523097639b4059998508121f3a04ec09d0a46176c0bf809d00f2191c32485230f965e140a2417f813a4bec00f80790a461f2c34284bb2bc2176c074817f2fd2064497e99ab323e02cc9bc840902e61f3a0bfc09d0a464bec2ed952f003e03a425d80790c8e1f2c8cb805d02e61364af08e6d016666142048285000a002451b40b38daa431a04ec01f00f2192432385a30eca166497d86130a461f2c2dd809d2e96618c94192e10d62022436684c4813b4bec00f80790c92191c2d1955d0b3215f4291925b013a283c4ca8a07140628141d08946813b013cb11401f80f2191c324863d0a461f2c04e85ff25f608cc00f94332f0a10240a280b302fe0bd2059c16d2ba660d4014973d016505163ba865502ce05149da88ca82ff1024323863d02fe5cf490480b7001261a4142d90b074613420bfd52f2f0a1f2c22b952d0812128c2fa80b3117e13441428191078a0ac40bf8f8f1faa43f4879834f056e43da0bfd6232c4a05fc6ea4285879a002405b401f80f218f42dd8523013a4bec11985c9003e017492d848f2e7a02cc142806330690a16197804f0092248c02989208467148c2ed409d80f2191c29187cb0d0a16ec2be85990b461d7c3b285d51266491c4f2823301d602f404e8aa08467182c52f82bf25e103ae2dd80790c7a184c29187cb149e08cc14280eb124a24bc490893b0dee4aa2119ca7715e22b4455c881315cd061e978944914bd03ae49a8925125e24ac49189210e261092062cf351fb6070480b405380a63bcc2a5912080f303ac3b9807900ba05cc006407981d61dcccda8079259a003c9d54079b36a03ac291831f249e16ec2e480791542018c9f1409d924a24ec4919a43125101e6cda80eb0a460c7c3b986850dc21ac450b9459249e1f2c2dd86c10b92176c8d2860b030e0c8c03c877321221164b7384cb00520ad41598129013a246c9d5409db12e100c75d407986aa116c5278773234a0a042518485098e027411980c503ae01e4219845f06bf11cc1af445fa1f2541c76d4433a8424c3cc85409db45a0274a1093aa813b10ccc658abb15b22b8404e8a8a886711cc8814233836608cc3b943ed87da55e2119d3ab30d200242018edb260a56147954187809a013c11940eb8b42168c2cc857d0a461a1437086b1336a516492787cb0b7617240c380eb2ab610cc55080630646288c4a589671416139451644338baa166415e85c904760cbc119806325fa322a0c3c5d528b2148c3e58599057a168434286e1336a57640c3823b003e0134197843300ca0ac452f823388be24ba0c3c5d50b32148c34286e10d6266d4a2c924f0f9616ec2e48aa100c608cc0c3971b291a06dc26241878a46493c2cc85bb0b921a1437086b11542018c2ea8a5f25e251240c391f08a3b5dcc286c3f507ce33c227cc567000216642748667092e1e242de44f7801617242ea8573002a14cca918062842f464c10b91d131990dfe78f837f1e05139626680ad0876462479d82bd1e6912f69b184bc89bf25ec0a544bd807e0032257c599007d128698888b8824b0494460448f80964c82244d3e1258d121e1ed800a88cb31c43c044478e5e211cb37442b83a261a2064d423267e0322214d7bb0f422e92212c73d1482235a1f9c6191ee90f265728a73046a2b021dec7310ba10e4e90b87ab110249c42e785cd105e494a1bcc6770dd50d6639c92010a7e466219fc42f00c504fe09f8b9c85ff157486a421bb10a2a2c30e8d2a820f020418040fd8906285caaf4089801a022401f823b020e2c9411d800d01121ab42e98f7b282a0be417f92470df648d408387770b8a1a14bc2924f0792554c15e84830ca205c473787770b8a3decba1821b052e119420f943d044e0ac407e421b83224bc2083c03f25ea517408383bd24a2126a083c6ad0ba63deca0a82f9246a51743bb85c50d0a554c8c840898476041c006857d28ba086c3bb85c506f20fcc19f8088843715f4a2e81f923225c6caf0859f06b20e4a083c7770476086c0068f7b2e86171421281712a765b8c2d583c9020e10ac15a82b30361109628090df044e10861ec8a268437003411d92f528ba1ddc2e281f923220ef40c8821b2f990de63bb8b4506f22d345258b6f0f7a666c94d84f911e6187c0078871112a2d7c345916287e71efc5a9437986f2320a1e4c5d32fbe16acaec84832c7d0ef62d781f885f310ac17c436995462a544108a9086c32a8c4138a94847700342cc823b007e0d843bb860b0b8a2a8c1de8a952f4e0da4c2390490a8657f21deca6b102e29ba1b0c00d0b3208ec01f857d28ba0d661ac833f16560eec6c0433f8eee0cfc27287a916390cfe4c183610e2a0cfa1acc677011229e45848cb70c62330219fcabd0ed237ea044c08919422c043c18a6a81131c541ac999b03f223b40bc913501120cfa1b0c69913061bbc8d6423b84760a1400685990eee0d84653860b07272bb45668ac334862b4a1b0c59928ba320c2cc857d0726) (ReplayFast.packedGroup 6 0x124025832d836e2512195c32f25e10c86025804903c10abe024805b00ba017c09580612786012c0f0891f00ba016c027804b09ee0832095c91f00ba006c02f812b00160f6c26d83a50252289a095d64925fa3844b26805f00ba0e9c00d891f0256016c101804900964abc97e81b7044e30fc03496b309760aba181c3030b990c3689794bf22490bce7f181c11e750b7e02d805f00c21b5c29b83210a6906ee026804900963cfc86081bb1289041e358810685333c74267909e833b017402d820282131a6ccf340e58222639c0c640bb8e9a1ad49119273318609e424181090b3602ec28d807725fe13a40728667237104260ce838702d649ccbdc874d0d6a630c9398483244609e40ce838702d601dc319876502120a6428991592bda28bc24f95eb2bd2090c016833b1b7d0a66c039a08833b49cc241922304f21d3435a98c305be5ee403b876b0532144c008966b033a16f216fc56905be52a42df42dfa60e0874b2785be843b1bf493992230d6a622c70a84970d1613cc33882f304390a6637e84f8817749cc241922304f21d3435a98c30b324e142cd94ef0a36549c03b84e909d65cb433380bb1402564c37e85f8827f3c8c26790ba81b756cc18580a725f6036c35c813f055233b45d58da905be4b8c184883b06f6668a09fc0db25f60c2c05395b305321ae43cc870326c604fc195830d0c461494a8d88f524ea1c2c14a8ce9231a5fc430986c4861b0a641e7830d272a1e141968ce919ce670c677432d846a0f546b7432b81b6029c0af430dad125144ba192b10b850a66005839f07c20a641d990cc8617036c97d82f50b16674ca0a95b3079e002c527829914f63c6c54d42a9953e20c46da4299953e0e3c52d413fa82a04fa0afd66114f503ee06d86b90b9210bc3cf8a9107fa29ec11a8a9e81b756cc14c830b055203ec14391df190a31cc63b867901b650540af850314260cb2185c0fb19050aa607d8c8301f60a1c9b185bb043e50548ef8c8518f2320463b8a6534ea233c63d42998016299209fc4970d724b849b190c713c903ee97d92470e5a1d2c07d82f50d721e7c1f183fd079e318409f8c7918ee14ec63583df17f1077e29e8c6a81f703ecad98b7a81fb31841ea8a6481f703ec2ee81df26c60a1c91a941525f61ae428c80fd263e4c242e240fd8a323dec07e86510d0e4b520efd363282a077c14340fb850e50549b180fb03bf171c0bf89e481f7476c38087030df64d8c91a9415059a17242178a710a3203ec34096f125da190431f998528660bec00681dd03be44740b88cb5022a1f7c91482a9054a142c4f2973734fd0a56cf7877c850f00e405391df093503de24b80f68487003c19c8706842b012402780fb2c420d7201cd1df00710426227860e81ef1a4c338403980721ae407b8a9f24860cfa07bc6b92486042407b8235007210bc54841098072036e9b1842f14c900e607b971d07fe50549b180db190e2dec64280391901036e9b1803f282a5c741ff80db175a36d46bf8dab048a18642c290a3330a44c206dd3632e3a0ffc1f180f7065250540848da9174e116c06d4109821235f4b4f8b9e821319dca0a8377175618241228c1d02121ca46684109a912661485240f7814e03dca0a936319de31846768ce906ee338207bc0a704865c741ff8b8d0d3a33bc33b8c61134e26844d2874307c61ae42528cdb092e1a4c338828705320a5408494cd325e5f4c9f58ce719c6338421c802d0a7e1d0407b9425211623d4479832b202622d443e830b061a124c24a855f0f46161c2c187a48213029c5c68cef18c233a40848ce70e265f9c45587a73335042635c8693092e19c414a8299042a029c4d38743008a0d54390943f008208f4216802d067204241b844a5814e090cb8e83ff171a1a74677867718c20f8c281852f19d21294364861318a6522400589f2894b231c46288ad0f4e5f9c8c684a519ce184c457452f8a062e3434e86770d725334673942511ea23cc45188710d92184c9398ce1271e337a121d1df0a5e090c0538cdf014e33b42998ce90e925af46728a7b067e64bca55802b19b661c49058ce68a67029c53d80a718c20cfcc788f2f048a2e32297c0a719dd090e0538045801629ea01cc6190d3a19dc3858f2f333600e4b13804505a6090c479830d0b0a163ca6f8895132e1eccc5a452d982231e41c78d7c8a4b2eac5cf8b9926e62e8222ad83b08a9147e27d83b3954213ec1d9850d89f6296a272c2bd2b721db2262c3cf0c0216c2242c9131a9511961cf9042864b05ec76f42f185e23fc42868f4c83531c7429e873b064a11920d3cff5200e069c0d48f591d4a5234af081b688bf66a42b7945c88b719dc38583d5335d0c86420832088671d8cba144258682002a1e2c5571b1d0ed600a8063288e002a0e6c10b039a510a1d9c3d314f50e8e79390d7099e435217fc2ff21b50e864cc8f0086eb172c86d416382c6582a1a7c00b14b50bd6a4c96c8843b1ad491186712436087215bc3e90e760cc490b97c50cc219748b683b2850b1ac495583b50dcd08ce295968a8167002c551409d91e222344389a1d06a23e4a03cc59900f24b3404e877302e6003c9d585d70dd102762cc874700f24b3437e8577001901e604e864700f21924319859901d6093400688bf016505161ba99ba81d7007c2e240b38492051204ec0790c8e))))) (q (q (q (ReplayFast.packedGroup 6 0x7b491c88f083db45bc91c8dbd1556328c330827082330b8c3308119247207b46de8aab04e314f4c6d41ed8232084cd0e811da2de48e4564800b07a2602c31a411985c60a3c148865b04260c9c1c7871b113e1f9440d83970bd24ef4a608423083a2b2450e800b03020f445a2835706a6047408c82710f4607b43d242e384260e5429e8d3b15920604651883d242e0b8a1cac3950426227c1cb94c1159267249438ca2872f206c1938dbd15560f442a94395842645bc6518aab042645bc6519a1d15910e3e6b88d4b04264ad44538875084e14f4a8a8aa28427084c613426b8a7a109c7c9815d0a99084e33e8c41084e12344c3898b11e226249e49a1d111e223490b861304d611bc42a887111ee12a4a8b8f9309ea03640ae87b10ff6084ccc686c30d2a316c034942518bd01a634186e080970f7402591851acd012e2ee99d32c9a0f7413b839f052e10fc548800b2fe602342dd95751aca081c26095e100d22c64c72804a870f002c548437b9f4a06ac77543778e1e1c443868c3886eb54ec441800c864b05f41714077877e01da073c683137e039c37342f182fa49c210ec11f1eb1045e359874d089e02ec5009341043a045a0c1c61315b501360c18c890b7601340c18219001610141038d9b0a3a67c210cc00b1655060e026800b03062c2c57e8af907d20f4410c884c8307002c02684050b76081c80781830e7647d447f914d05e267b47c5905085e3002c20282070d6e07bc0c882f083072fe463083d1064e0c92026c3770d320f740058375052e10fc2dd837b1aca358c58c8c7729da05f40f78183120a1f343ed87ab0fda358429c85cf03921d1c2be804c86f7002c103837b1b062c741cb8c1286f7002c29e83870e3a0e541bd992303de1cec63e438780162be43d78bf886f753a457e437787ba0a5c21f85bb0016081c6cd8c21165635c40f7839486eb634c1ba99d300161a6425587c70a02648c27643758d320dd46b6950b001e002c3e38b273246362a1bad50b0dfe63dc007800b081221041f1872507ba0a5c348966f29e223fc6b3920f1aaa20dc6c24371880e24dc8054361a98616d42468d3a8097012c821435d962a2c8458e8f3116310d566b3875118ed0cfe2cc80950019039e0738430802f1aac294801680ab1ac4c048335001e0a743438193062e1d74bfa941f00aa0184b8f87072dea0c0219dc3a903660fbc0bd819120190ce61b08aa08177113c05d43378cda19a407388e2865f1024708426f865266ba072c70b04dd006600c80e484870064121432b803212f2142c019050903e600c80f8817b006405e408980320222006c019001908ee00c823a864700641d743218032213a18fc01909b10c7600c946a8083006402042df80321482157c01906450a8600c833684ff006478a425f803247ea111c0191179085600c923e841b00644ec41bd80324de20ddc0191089067600c9336831b0064955417f80320ce2098c0192df104ae00c913e8173006492c40b580324b5a048c019259d01de00c92c280c3006420b405f80324afa02ec0192549016e00c88be80ab0064914402d803200b2027c01900ed0136098857480970dd486b404987b20124b0a923500321ab497086850dc61b9c240852725f60cd400783fd08c6012c8ce95b9009a46ecb80905d05420f0c425404d89020cd41b6827f2e9250fc328404b8e02491a024d2fb30d248d400786850d5a024402487492b05012600c86ad0d0a0f0c33884992f16024419a98f504be107cbfd91fb063a0c7c08297ab2aa25d0cd168651001a06f200dc17f00a9006600d8049009e006427589ba8037006402780492c45006602e805b009a0834025801b003260ac02f404d8256013202fc18f065501360ce8945009a012c48f805d00b606ec00585c9288e0052026c321009a012c2eb982a809b067405a805d00b6017c030818d009a25249e180b8809b016c026804b00ba06ee106982a8173012cb2a404d816a016c0308535031a06ec02584f5033a247c02e804d0092017c4a5894d127e19dc34c83d510ce02e48ea893c837702d410a418d8096508405a805b00c214d448f822306ba0674005884124420b7c0dd893c8097012c2e0805b00be02d402580610a6a0634157805d123e4f0c769964700150abe97e818c80970c842e4832f031a02d448f805d00b6017c03093c3055e0ee402585310b76018c095c5d3091d012e48f800b001e1724027804b1da6174c3c4812a865f063402e805b312106360c685d704460632195c91f00325ae41954321928a0676190805d00b65d42095c57300c502d60ce805d00b6080c19785c9033a02d40958777123e013c024804b00c615cc97f97972c4626ea197c22303390cb6499836e833b04ac00d8019031a06740c7832d24b660ac1f189cf264e26da196c18d0032006c0c7982b031a0f8c0ce81790256273c2f889ba864301240259190833b02d44fa418d8092012c190832c816b247c0278049009606342e4961525fe48d401d80b5123e06342e49615009e012497f9235033a00ee1fe803a831b017402d820d03190abe02e805b00360064024804b00be01840c78f6b278506360c68945123e04ac97d804900965de47b589e7134e264c2b28954831b012497d960f091e012c30189e713aa16144e4412b93de006c0958019055e063402d805d0406) (ReplayFast.packedGroup 6 0x31628e8afc8027003403c80130a32031407780e30dc90316357851902e606f407a4013801a004c0b981bd0bae1ba402d80eb33a66552029c0790b92182c07084da80270034077820101c6004c03c800d0bae1ba431995b90c35004e062800d01de038c2eb8053020e1ba43b3820100f21d84250874f0c6608e4adc80cb25f6004c08e8eff0c26172489083a11de6055c0a3816f049204fc0a882610531092685b911b21360984235888682df1a8421d88d71e6a22b40e3890123d1051e6c0898f175d047600680ef0bae1ba43b3820100f21d8425086332b720c346a740c5801a03bc07185d700a6041c3748767040201e43b084a10c6656e497d811d018a0c346ec40c5818a2fc4bb78e38818b102498289fb1709014e00685d701de1ba43b3820100f21d8425086332b72184c93e80e300da01bc97d81730026007c120958b25a259ec93d971913b60a141e783e3251219cc3c38053018a0476b118b32818b49742384053823a014c7108e6b1c8637e44078cd880a7051c0b780c500a638620b7cdd5070236ea0a3cd3d1886380a062c43b0189047608e925d0efe23b489a93a51aad04760a38903244a047471b4147914a49d44308e671c2e4ad46e34013801a05bc00f81472d0e0d9cc798363330e004c0c680f483132a8c14d8a4e823b641c12540f58d0e1b82032c2af334500162d085a3003e01e407586830b2602f403280051a7a35846bc8d7303122e7a070c487002900162d185a101d61a0c05e859309b61c7c97d85d30baa15f400f80790b9201941fa927d04921ba4373875f037a1a5400282bf02261fd407a8545076a2a6454a8a8d27922a42002c5a30ebe46fc39c811d01c2593404b875f0c260f3c38f99d3000a002c1a78a4f0bca29ea002c407094200141ae411d81ea4bc40548a95151e04749d743f58b4616841574065a5f615f400f806507d336946c78d712792352a1efc00903e9019607584db0ba60194158927c84471ab4111439391e6225447b87330b0a145c1c943d187d20ca439d842886b315fc39c917306b221ec32e9a0681b7476c3a480da80371a1400d43bf8e96490c3ce912b1e7e1994108438d871a16fa09ac4cd0aaa4bec1e881350a7615fc1df930308724fcc96583df16ae2d645a787390abe4f4ca9843df8afe20dc9d192170e7223dc5b8942516bd0f6e352843b06b104d639e843b07a215fc09a93a310fa657c5ac43d19686358c3158b44877f2d9c5a8862b16c90ebe30897eb0c190e9e3c58cdb1a7e34ec58a8485273a1bd404f433b880a0cea1cbc1cf040d0e56233911508ba448a1c7c0c70d5e238a106c17304190dfe00f8868827b674c09e41f38e6607ca1bbc6cb1d590a8637e82a086af1c44d4042738f1624da01dc42f0075085e139821686a7002c264426b84d6087a01cc6c100710cde1bb8c3c85ef174c08c4279a4e6488c13c844f01761ad427982f704a61d349a0806b2dc10c1e0078b6283e71c3c0f942e982d216da121c37f1e5108360ba9a2083cb54d488141a5834a07920d5c4d10dfe1c0c106876e834308d453e417fa01a06847c841539dba06ac7c84101a5420ba2048c17f0486040404840dd82a60372171c4e327420cdc26e42e18e8e00043b842bb8b32020a150c7012e250a4624194dc8507038c0e99540836b134c10140ffa08e170206ec0ff008606d406e938a81730a0c05c415182a200cc021846132650a3e6cd83f518f909c6883827104d62c7c54b85c126c60a3c6c1829133a613146a9967319ca224c93c84b0852359342e0428f84d62c7c54b817d1b0509c68839383174509ae13589cd1b2909aec788ba3152e002c1358ce507fa5082135ca9700b2366454b867707aa09ac93c88f90efd09ae54b83d51c45088ec7a8685044508ee15082930d2662dc16180a5046e013a114c00b181e50b458c4219900604dc21d86d883db086448e84a30d8207b48954225812a061a10cc4a3123a1b041834213a45e29920f6d5e50231061e257800c82b3542c2c680de821313f4084865909ad0476547843b153504662eb800c8137125c3578228809b0c5c14999508033026c551800b009a00d414b978b02320c5c0ac8207023a0f74197843f14be48240428019081263da0acc04d006a0a5cbc5800b01be047608e8d708233013401a82972f16002c6b8811901be0476170811c825b5fcc11f411d9b7205646af41198232481c2e041198016081c2ee8119047e009cbf99827025a0aec0c341198016081c01a8d712d7617041ee964d0bce384ca3884c11842047c428404d9ae230840268db3023219d4c698aa31b72002c08f83d727be2cac47b817d0fd206b40f5823a82331704026c0351b660134551409b813633c206cc1eb0019026e04d82191545026e1d481b3032206146b880351546026c41588568137308408f83d1298a16ec6cd40359ae2352c213853d006a084c04d8a8b0016545410d989f10d9026e6a58427091a14f4109871b052e0364447888d242e229443888f7298201fc2a883510e4e026c57840d991e2352a04dc3dd0d22615a01ac38f042604642f0811d10da00d46de8aab00ff14f4a8a4035823a21b4429838f0232178410982250bbe00d4193871b091a35c429e95172a2a3e4c135854d095203641a8846f12721ec495396c5013601fcc43411d83da047410941ed8426)) (q (ReplayFast.packedGroup 6 0x9342cc8747263626ccb09801d15f104d606280df163d04be446808d946a02ac58a8b19163a14f4ce4808d16150386392950a81932c640648b2709ce2c6c0558b15163a23c49e4888d164221c444a99fe81932c640558b15163a032439687450e862c8c5958afd0d3e4e4c046851c8193031458f8a350e3e03242be800d0ee205ccce980a2819344bc0628b1f01562c5451a8b1d0e3e2c6458d853b000a17544998b25030e19e4595873911e24f244468b2110fa46142af82bf08724bc404b9721095a5a4c27040c5891602ae06480c516320384055812f026a4d8c58b41359632031406480e1015604bc58e8837242e23dc09a8b292c522c9402481bb15f22c8433d93df146904d6064964d015504be3a38b1d163e2cac0978b17106e1244446921710e20cc41f181351652067451a880515f21c7403f93e5059104be595853d025e2ca409ac135281104be595812f026b1cec57e412f8d1e39d47228b251656492c47f920f0b6605e419740ab81c22c6458e853d018a2c7c06484a31286250459382d10e1e04bc595942b0e5e02ac181940b16525e8c43688dd0a9a21949a3841b0c264e24368412f963e2c9c0979615164904be8b5813481c32c640628b1f01922c6c2bf80e1262e2c9458f8b1d163615fc29e812f162e125c09c8b2b0d320d64cbb873928120c0c21c8179165213d4c47832e827304bc09ad4c9162d04be58f8b1b0afe2c7427e85fd23362cac59186b32701038658c80c5163e2c6c2bf8b1d01920384d1c8b17026a4bec2c98b2b07b62c8a070c0c516362c640648b2701c22c5c0978049092e1a1411694590872184c11381f281c32c6c3998b1f163a15fc41b82eb111a485c59189052b022cac3a4999e819303840648b2516162c6497d81f0825f2c6c5958b1f163a0d64d158439051a2c5a064c0c901c3031458e8b2b16162c7c51a82b715f903260628b190192038458e8b292c5223b491c88f30e2a2c2c29e9351162e125cb9782791646520457e40e196322c2c0f88b19018a032451a8b1d0e962c2c38f841333a62be2064cb1f163615fc01f837703224072062c12f018a2cac2dd8b1915fa03245858057046a2c9a064d41516461cfc58b8b2924a219bc0648b250cee04e43a184af001a2c7451a983b0a7a5dec57c800f063e1db420f80e082732ca47978b2681931a1400f852300921ab4b0a924f044e0e7c06495b9074504be0628b2b1632477c5938afd046a2c2c06294c91655031658c85bb16521c5458e9643163604bc34580c502722c5ca558e7516462bccbc28b25045663aa09cd7a7066604e2062cb290e2a590c58d80c5162e0c4cbd3833311322c944398b26818b1e2c594871529562c8c09e8b25018a63aa09ec78b003e1402097c5bb16522c7458c87152c862c6c590867b284a4fbc47a8b17295649d424b850f1646489c09782730d7a122430a861702732c9400f8b26825f2c642dd8b29163a2c8433d871527de2c5cb218b1b29562c8c91383e328422c642dd8b1d028e2ca4590867b079e422496e88f511da2c5c93a91352442210434a86af0d6a2bcc5928b230c2a489443082d30271004e0098772824b175c2654123824a109409140cbad6a0bb434397808163002cc1a983b2eae04c4058813d016204bc005983b2eae04c4282807b801601ea058c12f0016080cc1d97570262049cc1a90df0a0a430407197d901e2032c005826d1dd600c479f9801225e02c48958fa108d6635c0b79102816302c4877416f85ae5a0a0abc1c11e7d04b6a0a93631f81028e0058203024e028cc0089170ee61c84070d2fb282a1ffa051c12f025a002c101983b2eae04c4093983501461dcc87780b10e3e461426d87710e8a1ffa058c15109f5028e093812d0ee6134400598353076081cbab82030262038c07880a307c20a5c05886fb0e42038420483cd039a06d4204816f02ad06d614b8f61304e286a0b7c8432c49055e0f28c7681c30f8414b80f101c639b43ff91a30bd63d842e240b187c268241708771052e02c493e8e6d32a208fc204982681631d143b987ff0d1a0b142f685c501c256e40ab40a38016028c28294490fa1028e38f87710e8a0964058964d014502c60058409016202dc26a83c5175e2dec5ce8b7503522bca096c00b3001049e00581b48147002c0c840a182a202840a7829707961bfca7c82970146053cc34800b07961bfc0a88703024e171426396251521028e14b814f07960cf438287030dfe61a4aea823902a203a48d29757040660ec0ba877102de1a4c051825f098e0b0c01692af2e7204b482e8605259105be0a795370b89053e0a880e9047207441018175029e68bcbed8a2730765a9c14b88d92e8e598c04295d704860954a6486b30f2e645cd3290ef2182063c09681130bde07f41ca816f061e42920abd62302ad090e14b81512cc603a4aeb88d9239e05440749663047268bc0e896a72fb61a4c2048e752e8e468c1018175144e60ec877920908a615cc86f8fa5061a0d34608423982a203a414b9539284250d4042974711b20cf43ca8595031e002c0dec2db149d05be7998f291e7a090c77a854b069a2fea0abd625061a372a096d7570259054614b98b70bce17120a3ca3506a643ba09fd83f2b25047623a96951b5d041e00685c681eb07b454640eb8e5244ca070d86120b2576201ac0351b89) (q (ReplayFast.packedGroup 6 0x5f4192888d11261fac0d680df181e0d546b040df9312062201ac00b006a34ec0558c0b035231ca067c03d33a6002c2dd871f00f60384006857d07d2037c06740e18162175407040cf832202ac36581a7079e688c051c88b250e0d8201ec03d00f6033cce9871f026a028c00680df03221014055845f1065028e2ea80e101462a5201ec5bb019e037c0c899d305ee01ec1ba8135152a362408782930a0a11ec01e8155001a5f54325988b0fe60a4420295dc82ab033cce983751ac601ec2ea983b086e589201ec2b5062a0ae40aa90ef040602ac0bf8167007904d617b8e6d021f674c1ba8d63019e037c0c88a95080e304c3658937023e3d5207ac0f5153903860b994bd041903260c886cb204501eece980c9036601ec1ba85bb230a0f740c880e1021e06cc3658cdf043a300a087c1b315022a2c5428a7d0706043a070d18501920f3c0708a5b064e2a8c1f78a95013e2a42070d18507ba032403d83cf0b7603846a581b30d320e9a070c0c9036646141ee833b019205ec0d9918507ba06441ba83cf05ee35c46c78c210a7a625408f888d1eae544c43884a72a29032606485bb146a2a3403d91850e4a16ec17b81ed01c2293c34e867907ba0f3c5518a7b152a11cc145848d2af5038614980bf09d65cdcb34943d0d9e0ac4ba2880680f7076c070807b230a0f3c2dd8a9d019204d46128c07189630ec9f69894826b0324a7d8ceb1a8a55346c4407b81c2076c8c283cf05ee58640f1807b14b604d45278473152a077c397871114f62a4419391792295077e5728a87158a1cdc0ef407ba30a01ec00580e1026a0ddc1b841dba30a076c0f283dd03c1079670e8e1f03c718f4002801283c31c940ed8aa31b1e30846d98db719e215e4a068d5e83b70bdc6b88aa31b1e30846d9800b2c32037c6d6846d19e106f644a881d33be60dc1ab4019803236920a0c0ab0a7a0504a7341b7836e02aa0ddc005001906d61db8ac48363024c2be8ab515c62b340d0c73d05d5052e0a5814d00e200a40138253075d0636c1d97570ca5062608f8c16830f3ff49918f0a82ef002c35f417190d641920b7ca6703422aa20b4c1cd2b4e00320b2c59930b5051e19483e70a7e65f4473853f32f504fe6b08d4f213235ca09ec00b222104ce549810785fe3f32081c3fd015503ce0db80f281ff169464140f383c228d2076c72f0a7a04ccd0940b5961a02b46824093954a07b4569406189fa012605683be802300440498060802301240498335002202041e586e92e360dbc66b97428127004402483350dd2024c3af876b0659024e00880490126592400686e70d0a171a049c01100921ba43198647066a02041e591c10d5e024c95781db0eea051a049c011066a1994374864924fa1dac09e40498092024c19a8011016a0f2c37c82a506ce0db205ac049012602d400881052e36563450c81e3028e063a05ac335001e1d1c38380b5206a0df2049c049030e0186008800d12ae441a024c33506de0674008800f00921ab4c3480932aa2107c34380610dc246743284093a5f60126c349421009200444ab800d066a0dcc54b82b314bd0126024833506de0674008800f2e86587407f405588661c1a024c049066a0dbc2a496fb06e60acc52f80f280930124b7d833506e60dbc0ce8011307e04fc159974325ee297c3b58a172aae05ba024c33506de00440068957043e255c00685492df6464458f4011ac92004419a8049052e47041e581d12f3e00342e184bf09661b74163404981560124b24809300aa0cd4a188463232205c4284409381e246944848a268093024c024800f2d920044083409382060cd44f889090bc50156b0a805480c30cd4007819300c208c439197fa80ab0cd414b83cb02ca015436e97f7328a08dc07682df2b11015620f8335052e0f2c8e0816502060044335809302d2289c1b68105046e015420481db02ee08c4ac98fc3347505a6b4483a482cb0a5c19a83cb23825924008816503a200342e04165b0920cd41e5807102060044358983f036206240c6816902ca06d20b4c18d0d620dbc0b481b5836a0c044b28572836b022c4b58572831b1ac491199b90a121b7c1804189866a0f2c00791930e9a044c02a4177ab26521c998857282e3144428c85c68207040c1cd8a2714321a1c081839b066a0db436986df055a0542081c01102060e64324877282df06245324103831a0b7c0da4011866a040c0b7836f06e605dc191827d002205c43b597dd130247049578301270210220b8c3350b5a05be19a8171037605bc22641bb833a08520b7c933066a1d8c1b689810e8e1d7c3a1942102e2040c23f97dd07964abc20483010a1214642d34103a84211fc19a8103030e0dbc0b795450a4e06d626d85c2830f5c6cc344103866a11fc295816f0a321764c1f89330206061a0cec2811395040e15183c32f2a0e4408181e0830f0cd423f852b02de5c6c1e5416f86de0dcc13e80412e85051e0068957043d04f6374832d0ebe12e209cd9d3059504d617b8e6c825f2094551412785fa06f2064c00b015503166c78d9b015630841e781211ae102ae05585c5003b02ac58a8b19018a2c7c064812f1092007459092b50c26409c59386d127322c9459186830d560bdc370401d826a0072046c173024d007604692390e4a1a2406480c5163e02ac58c8a3516162c7429e8931164e) (ReplayFast.packedGroup 6 0x2ac009819106ee51840028341001602ac6728d83051e0c9c04f8d64806b00640028341001602ac0238d83003a00f401a804a808f006400280458682002c10393dd015500f68c280050682002c00980c4803b593400e4035835231f200ec01d09b60f3c2c980050682006400580ab002600d46cd8d9319ca1cdc1939969071a354a01ac3410032002c00e84db079e02ac01a8cdf0242338a01ac341001602ac0f78013006a0c9c0bd944d107a1fa40d78097007a101c358804d062e039c0a2403d800a02ac0f79406806b0f8c0a48936803b18041a0871f295a00141a080190016081c055859f000a0d040058207003a0644a2491290096047c220401d800a0d0400582071915006600285bf00322a3c54a871f26ca026c548853d0e3a004c5518a9d0d3253a45324019952a00f4002801315462a5c447921724ea241419893431526006454d859304262a7200cc74707c6004c551871f0e6e492c54e84db00021db4309886104826744b26849c8027004c00c801d14f62a54193803523be45745478a4f0516011c022888f1126217c93a927907560f8c942991315360b645494045a3be2a3c01ec837152100d600e8a9500260ddc01a883d242e49c4b398a9326c62a3a01ac019003a004c1bb949f07c629ec19380470759007600c83410026002c02b40198026001c1a080051b2e2a7c00586cb0156081c0c894608027001400380132c9a365a009c0050026081c055800706820064b268a9f03de05f4a3096a50ae23da200cd64d1b15004e00383410016593454f400786820014009800b000e006400e826b153a29ec0538a95151e45ac025401d8026001cb0a8341001600d400e8a92806b0c2c547401d800a1d3c00991070b0a0074399834100160bac54a401d800e0d04009800b003a0ff4b1e8a9a803b0d04009804500330d04009838700161642003c0190682004c0058005152e2a540038a9080330d0405980138e9e00148838035003a0014408801300b21d2c3a7803d0d8200643888341073e44445328069243a293cc1083f11536045c4938a8f10ba5192034c19106ee400a00ec01d06821d3c002820708c9016600e803d002600fc3a7801906820e7c549858521b500f600c8a9d002600d400c961515222a4c399853b14ca683443d946e806b28d400cc0ab03de00141038341003207bc00282070e9e0e7c13b9042802762c4009801d8156001410393dd2d3900661a0811f09863da4a9d9060802702ac3a78341000a081c00981ef08c9004e05580051522130c2088a64800f1cbc3888fb3098611a41a280ed0cba001a002c01d000a16eca0a8019012a477c19f801325f606c40064019800a16ec00e80192c2a4d8c07a4019800a50542dd801d003201cc01e8035307600342be97df007e0f1c5618aa715a62b7408e8e90806b00f400294150b76007401a807b0126056453d8a9f15260f2439882690b020baa01ec01900ea01cc037801d000a1ab491a852900d2120c8d0800d04065a9cce9809c8033001400c86b92e3a00d401e80e70a3204b201ec019000a476c37d86b9282a16ec00e82f72b2e5e1c9c4811d226500d607d800480330014a0a85bb003a115c02c8689230a1c941e7803500f6024cc1298230a7a00f4ad98a4f33a6056453d8a9f14b604f40b783272a660a2cb4883c90e621c3c246917b003100f6012801d241200f400697df25ea05ac06180f2807b007451a80050e4a1a24a0a85d52eae452411e80a2806b0014a0a85bb0d5a48d403f80cf01ce00d401e4059800a032491a80cf00b205642004059800a505406482f5246a033ca2486ad01ce1a0c02c85bb003a0c6409d8651266a12d40a685d701e5033e00286830d5a0164a0a84570b760074ad9881f2dba2a7c13499d3027a0e7c1d18233253a0462064c005282a16ec00e807b0126047429e80c9146a56ccce9815914f62a7c19b813d14ba2a4c1e485810c0d032600e8005282a04740d982d4814706cc00e800d2d562a4c888952f020d027609e839f026501fe0f4800480f72b0c0f68d3a80b31b9c8dc8118807b10040268317049d00d60ac8004803b00140ac80590191004e11280058b76004c00299d3007a01ec03f80a3003a30746b685711b42351c04e8f88803b00d439780a3006a674c01e801d009608a466f401d807a00d4ce980a30016007403f801305ee001403d992302821a5434184790dce2064b1285d514bd028e03f801300f6674c0028337006a00f452d8a91151a2a6454f853d0cfa109c397813921de028c206834331463e4a051d0ef14b60cdc067835120e210d486981b50e5e028a067cf832d5204e421b81b51f2d028e1a38351303a41c446f843532221d6203fc3dd079e00d4ce9803d00fe2a3466d800b014501fe01e99d3006a033c29e807b01be300c6738a7b084e002c3659853269a01fa06fc03d33a600d4002817701470ddc05140cf99be2a440c0800b0147028c00e4035800a634a00cc73104f5004ece98374800b16ec00980051519004e0028a9100f6001454c803d00f6674c00c80050e3e542c01e871f33a6004c055834f0a7a1c7c4788247111a1cb44cf8c5714c5004e38c853d11e2091cd0e888d242e1cb43a28871120a1eec8078f93244a0d2460c40058b76674c01e807b019e001403c84db001a004c1e781eb0c2600d400580ab04a2)))) (q (q (ReplayFast.packedGroup 6 0x24454e8003152e007404c409180ca024454b800301fb299435d8a7b27025a0204cd361153d024606f8065146a29940488a9080d3052c781406580d21d0c3ce8a7b14ca0ca41f1855502062a7401f80690e865af45278065001e245c3b6838b0c26521404c40698206037c53d806907c60ffc54e8a9f14ca293c33b870b01fa09ba034c1030aaa014454b80691b5e161498b406981be014454b8069020e2adc4d88ac4820f037c33b8051152e4a14034870b0e66161407e877b11e622543aa8619156626c45604103803a13c2054c0510b32009200ed2fb0d0e29ec0548a4f05161d3c36083ed01be2994551873b245a1a9c9bb8903120e202c00e92f3048a2a6a054c6b10d0e0c5c7368293009a13d44c099bb33a202a426e83e325f6050207ec15f01f9031e028874b004a49dcba1832c81132a7c06380ab1756022464283f10206020c083965111fe1e9c7ce98cf1839041e6db81038106022400d8297018e0c24081800f30d20f6420f8a2502f2044c6d08539031e1c4c6c58085135262dc6a341038112006c06380ab183a3e74476923923b6356c41f8d8a81132eac0638083011233b2076c0ad23b9022633b80890155000e2008002818f2eac04180c7018619dc0928ced190a0f9419499af0e2a35b2063c00b018e107ca1083e3190a634c04186391b41031e67681251b6e083c04140b5801e117a044d7bf2799019e90787a723c501469be8002808f04846b14003b226011c3ce8003246a01442e480151539011e91a806700a24a14c89971d008e320a033c06700361e72033c051250a644cb8e806715ea2d8459a8b49081622ac4968c8280cf5c740288067178234141f5910280cf01445d4971d32264a1402886a9015a019c1f581851e5a4e6c8064067971a33a405a8d0527fa346a023c04716a50146c89803f0b920144a4f879d000600545498a7b153e5a4487f8581152101460559913007e5c740d98087250a644c17b800d0f3a527c0288003032e1164c2c80672c46096c16d87e0810f54b400640479c4a2f7c6f281331c9d0096035800c8037055400d80250ba6003200dc00307fa1d2c0aa8025001a00fc04480b30e92000c1fe874b008e006c049404780060ff40aa874b004a0224006945d07f61d243a182bd008e021c1cf812d2fa20e8c076408780060ff43a58155004a0034a2e8011077206da023c971018e01b417c402580060ff41fd879702aa021c3a487430e961c0ca9780252eae60ec023945102060ee450f811503b20bec07784572eea588c08385e3063504562eb8154808f009400183fd0e960fec3cb81550e921d0c38087030df6175cbab983b04b254bc0ec9835052e064c343816d0796285c08a82b10ca2088412f80468207176402e81d8804b000c1fd802507720ff4c2c814e804b00940818002804b000c1fe874b2a5e0fec043874902ae00fc7f39023061a070479f80e30182009422a41578776320a086cc831752369c0998d5881d719140dc4003a4a21d2c0868157246202acb8e939b223e03ac1c58749246a5d5cc2c8259218206940018b7a82af03ac3a19421027903ae08681552e3a021c3a487430e961bec9288157103e1e7c075800d0afa00fc6d38d5903423622075d0df0cca514432196df01d5055e918939b0156447cc2f90d11e52071c7e84051837254bc02841558e86441c04381550b0a1d0c3a5931682ab1d0c54f80c3040e4f7459340c387fa50840054087810e1d2c3a18d7d0e9235e463c86fb052e49445cf82452d3e35ec34380c305124292061c3cf07b23044549947911e6670c0de8d76810f1d2c061404d8d621a1c1498e6d010e0132011c3d9004504ce12286a304310256099809521dd05362159420828b408c0ab8fe6817302e423e82fc828329945478a9515461cec104413b8ee20c743b6413984020aea002c005067100e60028038826b00142864133800a147a096c005045d049600282a882430014132411f800a182a08ec0050ac5018e00280628233001427f4117800a21e2087c00505cd04060028f8681f700146d140f9800a2fba07ac005175903ce0028b7681db001459c40e7800a30c2070c005158d037e0028aa081b7001455c40d7800a2f3a068c0051935033e0028cee819300146f840c5800a3572061c0051afd02ce0028db0814f00146f440a3800a385a04fc0051c0102760028dd2813700142e1409781ae4ae204ac00507c1024e00285c4810700146da406b81061754a0a93630e9660ec049991700d64edca214093b0765a9cc8b4083800a1754921866b0cca50549b1874b03aa0ff410081ff0ae61f64aa3991701065c4c8e5955100ca178c2e2836b02490246b1493d328dd01feccd88f51146217c33b84fd11d6631a03dc005020101ce2cb8445133631a2034c00501b60a1a032c00500160f841d990ee808b00142e0400785c60842002d9d3000e674c022800480b30ddc8114005800a081c8324057afd2063c085844880970ff4a1a4007800e0d3a015d869031603e2011c02b00460242023c5f30bf218fc2074045800a001c74a403d82c2363a01ac6ab009e18dc032401d87ca0ca414587ad10520b948f583850712034413683108033061447488ed33361bbc37894d10b65004e3508978800f001c00980051b2e011454f4013806a00748c283cf000a0d0400c800b040e) (q (ReplayFast.packedGroup 6 0x289a056c3d9014201c2044c06901e901c61ec8011015a430420f8297238261a404483f902a202acaf0919100e202fa056c3d900220cd414b91c130d20674b7d80bf07f202b405d81be817f02ac8c882e9105a289a044c02b07c60cd404498d30202111c63f80eb01f500d652f95e12321005e0348017006901c60389348811f440c0e28f3e809731846788ce32906337a024c0bf0d7a13ac2b58306805f04f41138275011e00bc024804a811f089c0478275005e00ac04c402f84ee04b4b66802f0c75023ec698277025a09d4047940880076734001402b8d8200aa081c81f000503fe0dd8002809b01340014035806a000a07ec6c130b103d60d1800280a7014c00140118022000a00bc0170005007e00f800280f301e400140f18292000a05ec0bd000503be17c800281db555c00140058d820012074ce6d0005036614f80028103020400140c786fe000a062c6c12d19030e4c08002818357cc00140bb8d825e92057c6c12e0902b6360951881531e6c0014099ac2a000a043d293000501de358800280d31a1c00140678d0a000a032c317000501863748002809704f4296812d00961c5c03b805b8056006c923404b825a14b4113804b0cc633240578c1d0e66016c13b802b2fc616040c1404b80ce21ec0258c1d1f6e2fe2025c53f0e2e51dc476923905e20e4cb178c84809314b40258c1d17f204f411380490cc61614508911080930f3c096852d0092012c60e870b00c202bc043802b04461f4c34286ad00362fe409e8227026e0144bf180650af6184c18d8f75015a01a460c4087825a14b40258c1d0e1601deb2198d280c34dc4096404b825a0f5c8884049825a04d41e9863a80574944032804900562e84001867700562e6c84c8b9c809303d4015c02b0092477ca4f83fd009631d405491df1a9e02ac09b8003151e12bca4f83e31aa20bc40be88930fde03640e4404b8056527c1fe804923be0b3400184af010e02a400d9415001a026409d84e52c450126015949f07fa477ca0a80ab0092012c6a98d9318fa04cc6ba404b859a00aca4f804907fa02ac8ef804a809300aca4f83fd0156006c3cc866523be0f8c001827100c20124060824501764634bf386130186000c34e82dd101220343d687a724fe23340848076809302ac63a82ab00910186055941500c2355a060d49f07fa02ac00d87990cca477c1f1824501764634bf386130d8e0304061c0ad0faa4ca46aa40c1a3be0efa05dc69d115622c445987a724fe1eb40768077818a58a46a6402b80d600ac03280c101760b34055804b800600fc00d879d0096081c0fc84df12ad012e918854500ed00ae01580c1073e198c86f402b866a030405d82cd07b261a40259231015600ac35c9221013500aec02802b2321030605d801b00d60304512950f30d103061668003017600fc035801b23b6003406090c1010e60ec1cf91db0006175ca0a9a6522560634b1186c706364382060c003007e01acc2c800c8177000c166801b26c6106402280510082009405580bb03f215148c840bb8ad2117c5128709073e437c13a831b025a18948884025804a0142059c1b3024500ee01d806281230da406f40039ad6000c04883a9016602ec6d98a9d0a820f4464140bb953a02cc04895b317520ea438a8541052a320a048cd89016602440fb8db2812333ac04880ab01862a72048c1b30007000c2e4820704cd000e05d8d7b000602440608db301661c5439c8a9d2a7a000c6d980b30cae19ec3c68d9f11fe107c3d394791835030664180bb003a33ac05d809101661de46bd4003818202ec71280c70006030404880b319061de469240c78122019400d925128260432060cd9500a20f8c048853d018e030492880651ab22a746418ba9092202b40be81ca818302440638d9500a20f8c059800305e2485c47b8ceb0e2a0f5406040c7817635ea060d4cf141900be0c2802f07a60c9c32d865907624a1cc1740bb8166320c05d87151b1236cc29e873b282102ee04881b31b2a02cc38a805100824dfc9b19415015200342be8ba91ab2126c07f8d89153a02b40be8491030e0b24a2483c1018e306a048cd9501562a740488db300a20ff401d80a90935024654e80ab001602cc3c580631b1214f40488d59285636bc0118541062502466ca80ab153a1e2c031800b0166320c0608daf0936024405d8da7251a1f9a048ca9d0182126c048800a8183002c039c5990e8e003c0378201027601cc18f4077840e4642037c599001901b607181d328860084060406b803668a202dd8d3025a09d413b9a430a5901568818f3f038e3f9a020c06b00a100062ea817500aa3a5cc7c876300021674877993700b6644c1cc8041025604c407187d105820024ac9836302a6049a02ac05531f243bc00091752b750156add9937001e0f3c0ba806f00da081c0e880e9066a01541e5870100ee169a074c0fd01d203bc0789937079e3f7c1609029209608f4b4584ef2b3a64dc1e780ef01d20b041ad902900de003c7ef954508061d8ccdd821706ca10543db845081fb03a407783cf2a8a40a49c040eb8e1657f204cc721001e0034106975730760e74d0f4091829a0032032c01b23b500ae10580a0804700ac3a38022803b2a4c001c00301be15541b4400381fa024454e8065146a15540018207013200741828687071e1004075409980ca) (ReplayFast.packedGroup 6 0x585c012802b005e012c067402d806200b4003402b8062001c02280f5004600ac01c802d8156000490497e9020a00b404597db232100e62e4806302725872018d6bf000d00963a597128047172402c8015248a00c2003c0450b92001c04a8059002a008c2ea8041004a075420181392a8e178c04983cf308e02ea012c045000e01642e480150046010401c8049004a024c255803d00f6611c33b95f111da48e402598c506961d6a024c039008a001c02c85c9002a008c10085d501ea585c2aa8095001e04e41908073259a07341418093017211dc2519623009201340c08cdc809b01140208d8f007a029c6b199f91925012680f90191eb6050c80a4039808a001c02c85c9002a008c02080338012440a012c0450046175487f80f521f611ac7c8803302ba001c02c85c9002a010410096170aaa06cc04984ab0a96046c87a84c7016e3b740e681cf019a15cc7eb97d92e560974c7f4023808a001c02c85c9002a01bc006857d004a01242cb809301ea585c04a80390046002201cc09501ea06648f888b7312e02140528111009e09fcbb8890a804b0caca0a8039004a33a4b1380ce809301140038059006b02542e48015001a165c049806f01ea585c20180238092007611d83cf0175001e0228007003a02ac000816900460ee401a4023803a011400081690156001c0b8401d808a001c006801d005d001e0038021829a002a003c001000e287cbb488410125001e00081cd0156001ca248054800f001c058808d00020284877802f01fa06ac057804d015a0dec17795d6800f00040e680ab004201541dc8a27345e001a010da01084100762cc811e803301a404091670111001606f8a95000a2994a418a90800b0014551801380b60112002c005003a00ac048400581be004c54a8293003263c4551800508961af407b8a8c8033016400c801300ba1d1c022859900461af4037800100ae175c0108b5c804700ac0024019802600ac0228093308e0012009c019002600ac02e80df025e008c52d871701be156c5514013949e29ec145801306be07d2009ca9501be19dc9b19415151e2a6c0098a908033293c06f80ab00be29ec00c8a9480bf01840558a4f07ee017c06f405d80ba2a5406f872b01d5017602e806180562a8a02ec6bf14f6037c9b1805c80bf2a4406a8a94809b50d404a4047aee2335c030400780aa0ee41bd90ee800701a4149804d00ca03a4078800700061014061802e807f064405f4025a82a00ac012803f00e2017c055804700ba00e40368079013e0fcc0514079804a0174015803900f2160408c4079807e44ba038c05d004a441c023803900560464167806d813a08d40684047808e0176012805d00da00e46b18235005610f4bb28cb90e921acc9ff88f31a6e0072036c03900ba14546b1405d80721c2c012803f00560174036805f015601c46e58733028e323a038c1850cee08d4af888ed247249c4648406da20e098c0368235192224542fb88f70f5623b491c88f310fa039439992710b5249ac314862701ba1732036c5f711ee1eac476923911e6225443e96270e1627fc6e58dcf01ca1ccc29f927117ce158431486270b9a173c22180dc80bb00e4012805d0e1619dcad980ab213204fc63b8733028d017601f802b00ba02ac036805f220d01b6385837900fe45ac5e3405f8b920054038800c80bb1c2c33b918721322f1c399814716fd009601c802b00be00940d9818500da01449bf9243008200341f186b300ba15f405a810f00f219dc9ea96cc80f3061403e8083013a032403c80e6810706cca52407d81ae03e407980798a7a0ef2036c02500be00e4883806d00f2441c01c916b092213f48a280e080f3441c036809d0a7a130c9bd80da80db061433b870b26ba64ec3e48aac804b017c01c80ab282a63c4012910700da01e4385916b054e01fc5e540798bee23d493a8f53046a404464b406d8056045a012d415007200ac012857d022e589c0cd405f8072358c11a8c7a808f00ac023405d836646449cd81f8807300e401580588073362c01c80831ab619dc84c8d6c80b7016c08180990b92014401d801c80b7016c02cc191000100c61508164800302fc0008167291a60ecbab81310a0a02fc01883e3008a01c406f8aa3152a016406a8a9080b3011405f800100b254bc03c802e80630004a46803100ba5784282405da046023c0554031a206011402880bf0002408c055803100da023a018c0ab14f60fbc10d4001800202ac8118fe70386440a000c001028a02aa000c0bf2bc266cc28280bf2eae032c81180bf2bc23bac03e8001340266cc48c8a21008a0bdc86090df04da00c4895846b012d000607780bf2eae60ec02280ab225e0814000805f0b32017407180c10ebe1d94af181448183141c06040ef81f602fcbab983b008a0104a0a80712a5e0404102805d007e03ba080d023017e02ac0808fe3033e0704cd98f3a81f703ec8974101aeae60ec05581312bc2059c17940fb817e05d410180e3204602ac047802f080901c602d8041003901b6036829d00e102fe022800d017e025405580b503f102fe02282f7017e0114b0e802e817f02fc022945d001903d617b804481d7502454840bf83f202aa05dc757102a634c189811c80e30734cf99442805f01c4017839f21bd02b68d7966306f501c61ec8071029a02b4ce7983502da))) (q (ReplayFast.packedGroup 4 0x1c7c890ff1fae02cc2a590f505ee024c25b80ed2395003e000800d000e0e5c10381d1010e00ca006c007001e00341ef807700ca0a4c06c809a802b0034022400f800e004a001c0070006000405589b502e2022c085818e801b003401f800701fe00ba006c001000e002c006800f07720042007c035001b00b40498007001e019c17b9617001a165c05e800b00025c6c5ad81e7021615a4512989703f5003e003802d01260bdcb0b800d0b2e002c000971b03ba022ca1081950222011caae90b1018d000e001840880030114003805b000261a417b80e907bd00060058000800f00c4003804501ea172401583a9012a016400a8023001e585c012958d004e0034049859707be277c00e4027808a001c01583a900b2172400a80f52c2e00c415085d52b0e0114018802b075201642e48015000e025400780f52c2e0094011958d07be056c0c08093308e1a4c7d7804309ee175409480290aaa009c8e58453018a075caa8901f20363c348029015204a034c01b8162804f001c022802b0752016407a85c9002a585c0188023012a003c0128129004e15cc01480932b1a0f7cc23845300ea095caa891cb287e1a4c0629103034a00f463f81811df24092016c5c9007100ae02285c9005a00ac01cc06300760142015c02d0016003c00380f5008a) (q (ReplayFast.packedGroup 2 0x6c0068001000e00441dc80a8801b00240068021040d0036004802f000e007c0494009808a001c004800100a60642004c0070026003404a8007001205d4bcb800f2b6a59dc8e495a30031003e00685d50013000400697db000200340e68007001e01640e881ff0402073c00b80870012172403185550ae6) (ReplayFast.packedGroup 1 0xa001c00680010016004c001400180020034004806b0029000600680030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36581 : (runProg 6 (evenMask 217) (s36581,get4 s36581 0) p36581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h86 h91 h96 h106 h109 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R (R (R (R Z6705 u47 47) u64 64) u111 111) u128 128)
  have u113 := (R (R (R (R Z6706 u47 47) u64 64) u111 111) u128 128)
  have u61 := (R (R (R (R Z6707 u47 47) u64 64) u111 111) u128 128)
  have u125 := (R (R (R (R Z6708 u47 47) u64 64) u111 111) u128 128)
  have u110 := (R (R (R (R (R Z7850 u46 46) u47 47) u64 64) u111 111) u128 128)
  have good : Claims4 f s36581 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,Z7343,(R u1 Z4 1)⟩,⟨Z793,(R Z4514 u106 106),Z793,Z793⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5320 u91 91),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R Z2635 u49 49),(R Z5759 u106 106),(R Z2635 u49 49),(R Z2635 u49 49)⟩⟩,⟨⟨(R u1 Z186 1),Z3722,(R (R Z7566 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u68 Z1013 68),(R (R Z4816 u78 78) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1863 68),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2780 117),Z6733,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3883,(R (R Z7794 u47 47) u111 111),(R u1 Z401 1)⟩,⟨Z1178,(R (R Z4956 u91 91) u106 106),Z1178,Z1178⟩,⟨Z2042,Z5533,Z2042,Z2042⟩,⟨(R u121 Z2937 121),(R (R Z6914 u47 47) u111 111),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z609,Z4294,Z609,Z609⟩,⟨Z1355,(R Z5213 u91 91),Z1355,Z1355⟩,⟨Z2245,(R (R Z5624 u32 32) u96 96),Z2245,Z2245⟩,⟨(R (R Z3183 u46 46) u61 61),Z7122,(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3570,(R (R Z7395 u47 47) u111 111),(R u65 Z28 65)⟩,⟨(R Z859 u113 113),Z4606,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1723,(R (R Z5351 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2678,(R Z5788 u106 106),Z2678,Z2678⟩⟩,⟨⟨(R Z254 u22 22),Z3776,(R (R Z7622 u64 64) u128 128),(R Z254 u22 22)⟩,⟨(R u117 Z1067 117),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1919 u109 109),(R (R (R Z5465 u91 91) u106 106) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2818 53),Z6769,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z461,(R Z4008 u78 78),(R (R Z7824 u47 47) u111 111),Z461⟩,⟨(R Z1233 u96 96),(R (R Z4985 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2068,Z5558,Z2068,Z2068⟩,⟨(R u121 Z2974 121),Z6976,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z658,(R (R Z4369 u32 32) u96 96),Z658,Z658⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R (R Z5239 u32 32) u96 96) u109 109),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2285,(R (R Z5640 u32 32) u96 96),Z2285,Z2285⟩,⟨(R (R Z3263 u111 111) u125 125),(R (R Z7164 u47 47) u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3613,Z7438,(R u4 (R u1 Z89 1) 4)⟩,⟨Z917,(R Z4744 u78 78),Z917,Z917⟩,⟨Z1789,(R Z5381 u106 106),Z1789,Z1789⟩,⟨Z2705,Z5815,Z2705,Z2705⟩⟩,⟨⟨Z328,Z3823,(R (R (R (R Z7686 u47 47) u64 64) u111 111) u128 128),Z328⟩,⟨(R u86 Z1123 86),(R (R Z4863 u78 78) u106 106),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u110 Z1965 110),(R (R Z5487 u91 91) u109 109),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2859,Z6809,Z2859,Z2859⟩⟩,⟨⟨Z526,(R (R Z4069 u32 32) u96 96),Z526,Z526⟩,⟨Z1288,(R Z5018 u106 106),Z1288,Z1288⟩,⟨(R u121 Z2123 121),(R (R Z5591 u32 32) u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3015 57),(R (R Z7036 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z716,(R (R (R Z4431 u32 32) u96 96) u106 106),Z716,Z716⟩,⟨Z1485,Z5264,Z1485,Z1485⟩,⟨(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110),(R Z5683 u109 109),(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2397 u78 78) u106 106) u109 109) 110)⟩,⟨Z3375,Z7220,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3686,(R (R Z7480 u47 47) u111 111),(R u68 Z163 68)⟩,⟨(R u4 Z976 4),(R Z4798 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1827 4),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2735 53),Z5849,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3860,(R (R Z7732 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1153,(R Z4893 u78 78),Z1153,Z1153⟩,⟨Z2010,(R (R Z5512 u32 32) u96 96),Z2010,Z2010⟩,⟨(R Z2906 u128 128),Z6861,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4234,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1326,Z5047,Z1326,Z1326⟩,⟨(R Z2212 u47 47),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3087,Z7072,Z3087,Z3087⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4454 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5289 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2576,(R Z5725 u109 109),Z2576,Z2576⟩,⟨Z3430,(R (R Z7282 u64 64) u128 128),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3538,(R (R Z7361 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R (R Z808 u78 78) u96 96),Z4534,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5339,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2658,(R (R Z5764 u106 106) u109 109),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z208 65),Z3733,Z7579,(R u65 Z208 65)⟩,⟨(R u53 Z1036 53),(R Z4824 u78 78),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1874 53),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2784 117),Z6738,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3911,(R (R Z7800 u47 47) u111 111),(R u65 Z422 65)⟩,⟨Z1182,(R Z4965 u91 91),Z1182,Z1182⟩,⟨Z2052,Z5541,Z2052,Z2052⟩,⟨Z2946,Z6923,Z2946,Z2946⟩⟩,⟨⟨Z637,Z4310,Z637,Z637⟩,⟨Z1367,(R Z5219 u91 91),Z1367,Z1367⟩,⟨Z2254,(R (R (R Z5628 u32 32) u96 96) u109 109),Z2254,Z2254⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z7134 u47 47) u111 111),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z7400,(R u65 Z32 65)⟩,⟨(R Z887 u22 22),Z4694,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1734,(R Z5363 u106 106),Z1734,Z1734⟩,⟨Z2684,(R Z5794 u109 109),Z2684,Z2684⟩⟩,⟨⟨Z281,Z3784,(R (R Z7642 u64 64) u128 128),Z281⟩,⟨(R u86 Z1105 86),(R Z4846 u78 78),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z1945 u46 46),(R (R Z5472 u91 91) u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2822 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4020 u78 78) u109 109),(R (R Z7834 u47 47) u111 111),(R (R Z488 u78 78) u106 106)⟩,⟨(R u57 Z1248 57),(R (R Z4989 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2073,(R Z5564 u109 109),Z2073,Z2073⟩,⟨(R u121 Z2981 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z666,Z4373,Z666,Z666⟩,⟨Z1447,(R (R Z5243 u32 32) u96 96),Z1447,Z1447⟩,⟨(R Z2291 u106 106),(R (R Z5644 u32 32) u96 96),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3335,Z7173,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3641,(R (R Z7450 u47 47) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z940,(R Z4749 u78 78),Z940,Z940⟩,⟨Z1802,(R Z5390 u109 109),Z1802,Z1802⟩,⟨Z2710,(R Z5821 u109 109),Z2710,Z2710⟩⟩,⟨⟨Z333,Z3829,Z7692,Z333⟩,⟨(R u86 Z1127 86),(R (R Z4867 u78 78) u106 106),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u110 Z1970 110),(R Z5496 u91 91),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R Z2880 u64 64),(R (R Z6826 u47 47) u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R Z543 u91 91),Z4108,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1296,Z5025,Z1296,Z1296⟩,⟨Z2145,(R (R Z5596 u32 32) u96 96),Z2145,Z2145⟩,⟨(R u121 Z3036 121),(R (R Z7050 u47 47) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4436 u32 32) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R Z1497 u125 125),(R (R Z5269 u106 106) u109 109),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2454,Z5706,Z2454,Z2454⟩,⟨Z3385,Z7238,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3694,Z7490,(R u68 Z167 68)⟩,⟨(R u4 Z984 4),(R (R Z4802 u78 78) u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),(R Z5422 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z5865,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3866,(R (R Z7758 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1158,(R Z4897 u78 78),Z1158,Z1158⟩,⟨(R Z2024 u111 111),(R (R Z5516 u32 32) u96 96),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R Z2910 u128 128),(R (R Z6877 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4249,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1331,Z5052,Z1331,Z1331⟩,⟨Z2219,(R (R (R Z5612 u32 32) u96 96) u106 106),Z2219,Z2219⟩,⟨Z3094,(R (R Z7079 u47 47) u111 111),Z3094,Z3094⟩⟩,⟨⟨(R Z757 u111 111),(R (R Z4461 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1566,Z5300,Z1566,Z1566⟩,⟨(R Z2585 u49 49),(R Z5730 u109 109),(R Z2585 u49 49),(R Z2585 u49 49)⟩,⟨Z3456,(R (R Z7292 u64 64) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R (R Z7374 u47 47) u111 111),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z4554 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),(R (R Z5343 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2665 u113 113),(R Z5770 u106 106),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u65 Z218 65),Z3739,Z7597,(R u65 Z218 65)⟩,⟨(R u53 Z1043 53),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),(R Z5455 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6746,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3982 u78 78),Z7806,(R u65 Z430 65)⟩,⟨(R (R Z1208 u22 22) u32 32),Z4977,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2059,(R Z5547 u106 106),Z2059,Z2059⟩,⟨(R u57 Z2950 57),Z6937,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R (R Z4319 u32 32) u91 91) u96 96),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1415 u32 32),(R Z5225 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2264,(R (R Z5632 u32 32) u96 96),Z2264,Z2264⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z7144 u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3585,Z7416,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z895 86),(R Z4734 u78 78),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1760 u106 106),Z5371,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2694,Z5800,Z2694,Z2694⟩⟩,⟨⟨Z303,Z3791,Z7661,Z303⟩,⟨(R u86 Z1113 86),(R (R Z4851 u78 78) u109 109),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z1950 u46 46),(R Z5477 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2836 117),Z6782,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z493,(R Z4034 u78 78),(R (R Z7848 u64 64) u128 128),Z493⟩,⟨(R u57 Z1254 57),Z5005,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2079,Z5576,Z2079,Z2079⟩,⟨(R u57 Z3001 57),Z7014,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z677 u46 46),Z4418,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1472 u61 61),(R Z5248 u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R Z5648 u32 32) u96 96),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3351,Z7188,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,(R (R Z7460 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z956,(R Z4773 u78 78),Z956,Z956⟩,⟨Z1813,Z5401,Z1813,Z1813⟩,⟨Z2716,(R Z5831 u109 109),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z340 4),Z3835,(R (R Z7704 u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1132,(R Z4874 u78 78),Z1132,Z1132⟩,⟨Z1990,(R Z5503 u91 91),Z1990,Z1990⟩,⟨(R Z2885 u64 64),(R (R Z6838 u64 64) u128 128),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4201 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1305,(R Z5031 u109 109),Z1305,Z1305⟩,⟨(R Z2161 u46 46),(R (R (R Z5600 u32 32) u96 96) u109 109),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3062,Z7057,Z3062,Z3062⟩⟩,⟨⟨Z734,(R (R Z4441 u32 32) u96 96),Z734,Z734⟩,⟨Z1506,(R Z5276 u106 106),Z1506,Z1506⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5714 u106 106),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3415,(R (R Z7247 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3710,(R (R Z7521 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u4 Z990 4),(R (R Z4807 u78 78) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1848 68),(R Z5429 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z6716,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u68 Z378 68),Z3875,(R (R Z7768 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1165,(R Z4903 u78 78),Z1165,Z1165⟩,⟨(R Z2028 u111 111),(R (R Z5520 u32 32) u96 96),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2918 57),Z6892,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4262 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1338,Z5056,Z1338,Z1338⟩,⟨(R Z2236 u111 111),(R (R (R Z5616 u32 32) u96 96) u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3101 u128 128),Z7089,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z765,(R (R Z4465 u32 32) u96 96),Z765,Z765⟩,⟨Z1570,Z5306,Z1570,Z1570⟩,⟨(R Z2607 u113 113),Z5745,(R Z2607 u113 113),(R Z2607 u113 113)⟩,⟨Z3469,Z7298,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R (R Z7382 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u65 Z843 65),(R Z4578 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1706 u113 113),(R (R Z5347 u32 32) u96 96),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2671,(R Z5782 u106 106),Z2671,Z2671⟩⟩,⟨⟨Z243,Z3759,Z7610,Z243⟩,⟨(R u117 (R u86 Z1059 86) 117),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1903 117),(R Z5461 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2808 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z446,(R (R (R Z3997 u32 32) u78 78) u96 96),(R (R Z7817 u64 64) u128 128),Z446⟩,⟨Z1215,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1215,Z1215⟩,⟨Z2064,Z5553,Z2064,Z2064⟩,⟨(R u57 Z2954 57),Z6964,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z653,(R Z4354 u91 91),Z653,Z653⟩,⟨Z1435,(R (R Z5235 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2274,(R (R Z5636 u32 32) u96 96),Z2274,Z2274⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z7155 u47 47) u111 111),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3593,Z7427,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z903 86),(R Z4740 u78 78),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1765,(R Z5376 u106 106),Z1765,Z1765⟩,⟨Z2700,Z5810,Z2700,Z2700⟩⟩,⟨⟨Z316,Z3803,(R (R Z7672 u64 64) u128 128),Z316⟩,⟨(R u86 Z1118 86),(R Z4857 u78 78),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1957,(R (R Z5483 u91 91) u109 109),Z1957,Z1957⟩,⟨(R u117 Z2846 117),(R (R Z6790 u47 47) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z514,(R Z4047 u78 78),Z514,Z514⟩,⟨(R u121 Z1271 121),Z5010,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,(R (R Z5587 u32 32) u96 96),Z2083,Z2083⟩,⟨(R u57 Z3011 57),(R (R Z7026 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z708,(R (R Z4426 u32 32) u96 96),Z708,Z708⟩,⟨Z1476,(R Z5258 u106 106),Z1476,Z1476⟩,⟨(R (R Z2321 u47 47) u61 61),(R (R Z5652 u32 32) u96 96),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3357,Z7197,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3679,Z7468,(R u68 Z159 68)⟩,⟨(R Z968 u91 91),(R Z4782 u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1817,Z5411,Z1817,Z1817⟩,⟨(R u53 Z2724 53),(R Z5836 u109 109),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3841,(R (R Z7722 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1141,(R (R Z4882 u78 78) u109 109),Z1141,Z1141⟩,⟨(R Z2003 u47 47),(R Z5508 u91 91),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2897,(R (R Z6847 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z557 4),(R Z4213 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1315,(R Z5035 u109 109),Z1315,Z1315⟩,⟨Z2193,(R (R Z5604 u32 32) u96 96),Z2193,Z2193⟩,⟨(R Z3075 u64 64),(R (R Z7065 u47 47) u111 111),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z742,(R (R Z4446 u32 32) u96 96),Z742,Z742⟩,⟨(R u86 Z1531 86),Z5284,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2498,Z5720,Z2498,Z2498⟩,⟨Z3424,(R (R Z7271 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z175,Z3716,(R (R Z7551 u64 64) u128 128),Z175⟩,⟨(R u68 Z1006 68),(R (R Z4812 u78 78) u91 91),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1857 68),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),Z6725,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3879,(R (R Z7784 u47 47) u111 111),(R u1 Z389 1)⟩,⟨Z1173,(R (R Z4939 u32 32) u96 96),Z1173,Z1173⟩,⟨Z2033,(R Z5524 u109 109),Z2033,Z2033⟩,⟨(R (R u57 (R Z2929 u49 49) 57) u61 61),Z6902,(R (R u57 (R Z2929 u49 49) 57) u61 61),(R (R u57 (R Z2929 u49 49) 57) u61 61)⟩⟩,⟨⟨Z599,Z4270,Z599,Z599⟩,⟨Z1344,Z5207,Z1344,Z1344⟩,⟨(R Z2240 u111 111),(R (R Z5620 u32 32) u96 96),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7106 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z780,Z4494,Z780,Z780⟩,⟨Z1593,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1593,Z1593⟩,⟨(R Z2611 u113 113),Z5752,(R Z2611 u113 113),(R Z2611 u113 113)⟩,⟨Z3488,(R (R Z7319 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3501,(R (R Z7350 u47 47) u111 111),(R u1 Z8 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4516 u106 106),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5327 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2639 u49 49),(R Z5760 u106 106),(R Z2639 u49 49),(R Z2639 u49 49)⟩⟩,⟨⟨(R u65 Z202 65),Z3725,Z7567,(R u65 Z202 65)⟩,⟨(R u68 Z1015 68),(R Z4817 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1864 68),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2781 117),Z6734,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3884,(R (R (R (R Z7795 u47 47) u64 64) u111 111) u128 128),(R u65 Z415 65)⟩,⟨Z1179,(R Z4957 u91 91),Z1179,Z1179⟩,⟨Z2044,(R Z5534 u109 109),Z2044,Z2044⟩,⟨(R u121 Z2938 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z614,Z4298,Z614,Z614⟩,⟨Z1358,(R (R Z5214 u91 91) u109 109),Z1358,Z1358⟩,⟨Z2247,(R (R (R Z5625 u32 32) u96 96) u109 109),Z2247,Z2247⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7127 u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R (R (R (R Z7396 u47 47) u64 64) u111 111) u128 128),(R u65 Z29 65)⟩,⟨Z864,Z4616,Z864,Z864⟩,⟨Z1724,(R Z5353 u106 106),Z1724,Z1724⟩,⟨Z2680,(R Z5789 u109 109),Z2680,Z2680⟩⟩,⟨⟨(R u86 Z264 86),Z3778,(R (R Z7626 u64 64) u128 128),(R u86 Z264 86)⟩,⟨(R u117 Z1069 117),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,(R (R Z5466 u91 91) u106 106),Z1924,Z1924⟩,⟨(R u53 Z2819 53),Z6773,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z462,(R (R Z4012 u78 78) u106 106),(R (R Z7826 u64 64) u128 128),Z462⟩,⟨Z1235,(R (R Z4986 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2070,(R Z5560 u109 109),Z2070,Z2070⟩,⟨(R u121 Z2976 121),(R (R Z6979 u47 47) u111 111),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z660,(R (R Z4370 u32 32) u96 96),Z660,Z660⟩,⟨(R Z1444 u91 91),(R (R Z5240 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2287,(R (R Z5641 u32 32) u96 96),Z2287,Z2287⟩,⟨Z3317,(R (R Z7166 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3620,(R (R Z7441 u47 47) u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z924,(R Z4746 u78 78),Z924,Z924⟩,⟨Z1793,Z5383,Z1793,Z1793⟩,⟨Z2706,Z5816,Z2706,Z2706⟩⟩,⟨⟨Z329,Z3826,(R (R Z7687 u64 64) u128 128),Z329⟩,⟨(R u86 Z1124 86),(R (R Z4864 u78 78) u106 106),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1966,(R Z5489 u91 91),Z1966,Z1966⟩,⟨Z2865,Z6821,Z2865,Z2865⟩⟩,⟨⟨Z532,(R (R Z4071 u32 32) u96 96),Z532,Z532⟩,⟨Z1289,(R Z5019 u106 106),Z1289,Z1289⟩,⟨(R u121 Z2125 121),(R (R Z5593 u32 32) u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3026 121),Z7038,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z717,(R (R (R Z4432 u32 32) u96 96) u106 106),Z717,Z717⟩,⟨Z1487,Z5265,Z1487,Z1487⟩,⟨(R u110 (R (R Z2398 u78 78) u109 109) 110),(R Z5686 u109 109),(R u110 (R (R Z2398 u78 78) u109 109) 110),(R u110 (R (R Z2398 u78 78) u109 109) 110)⟩,⟨Z3376,(R (R Z7226 u64 64) u128 128),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3690,(R (R Z7482 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u4 Z978 4),(R (R Z4799 u78 78) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1828 4),(R Z5419 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R u53 (R Z2736 u49 49) 53) u61 61),Z5852,(R (R u53 (R Z2736 u49 49) 53) u61 61),(R (R u53 (R Z2736 u49 49) 53) u61 61)⟩⟩,⟨⟨(R u68 Z365 68),Z3861,(R (R Z7740 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1154,(R Z4894 u78 78),Z1154,Z1154⟩,⟨Z2013,(R (R (R Z5513 u32 32) u96 96) u109 109),Z2013,Z2013⟩,⟨(R Z2907 u128 128),(R (R Z6862 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4238,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1328,Z5048,Z1328,Z1328⟩,⟨Z2213,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z2213,Z2213⟩,⟨Z3088,Z7073,Z3088,Z3088⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4457 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1553,(R Z5290 u109 109),Z1553,Z1553⟩,⟨(R Z2581 u49 49),(R Z5726 u109 109),(R Z2581 u49 49),(R Z2581 u49 49)⟩,⟨Z3441,(R (R Z7284 u47 47) u111 111),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3540,(R (R Z7367 u47 47) u111 111),(R u1 Z14 1)⟩,⟨(R Z809 u96 96),Z4548,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u1 Z1663 1),(R (R Z5340 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u113 113),(R (R Z5765 u106 106) u109 109),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u65 Z212 65),Z3735,Z7580,(R u65 Z212 65)⟩,⟨(R u53 Z1038 53),(R Z4825 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1877 53),(R Z5451 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2785 117),Z6739,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3922 u32 32) u96 96),Z7801,(R u65 Z424 65)⟩,⟨Z1189,(R (R Z4966 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2053,(R Z5542 u106 106),Z2053,Z2053⟩,⟨(R u57 Z2947 57),(R (R Z6929 u47 47) u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z639,Z4311,Z639,Z639⟩,⟨Z1394,(R Z5220 u91 91),Z1394,Z1394⟩,⟨Z2256,(R (R (R Z5629 u32 32) u96 96) u109 109),Z2256,Z2256⟩,⟨Z3211,Z7135,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3581,Z7405,(R u65 Z33 65)⟩,⟨Z888,Z4698,Z888,Z888⟩,⟨Z1735,Z5364,Z1735,Z1735⟩,⟨Z2691,(R Z5795 u109 109),Z2691,Z2691⟩⟩,⟨⟨Z291,Z3786,(R (R Z7651 u64 64) u128 128),Z291⟩,⟨(R u86 Z1107 86),(R Z4848 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z1946 u46 46),(R (R Z5473 u91 91) u109 109),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2833 117),Z6779,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4028 u78 78),(R (R (R (R Z7841 u47 47) u64 64) u111 111) u128 128),(R Z490 u106 106)⟩,⟨(R u57 Z1250 57),(R (R Z4990 u32 32) u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2076,(R Z5565 u109 109),Z2076,Z2076⟩,⟨(R Z2998 u106 106),(R (R Z7006 u47 47) u111 111),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z669,Z4397,Z669,Z669⟩,⟨(R Z1469 u61 61),(R (R Z5244 u32 32) u96 96),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2292 u106 106),(R (R Z5645 u32 32) u96 96),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3337,Z7179,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3642,Z7451,(R u68 (R u65 Z116 65) 68)⟩,⟨Z944,(R Z4750 u78 78),Z944,Z944⟩,⟨Z1803,(R Z5393 u109 109),Z1803,Z1803⟩,⟨Z2713,(R Z5824 u109 109),Z2713,Z2713⟩⟩,⟨⟨Z334,Z3830,(R (R Z7694 u47 47) u111 111),Z334⟩,⟨(R u86 Z1128 86),(R (R Z4868 u78 78) u109 109),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1973,(R Z5498 u91 91),Z1973,Z1973⟩,⟨(R Z2881 u64 64),(R (R Z6828 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),Z4116,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1299,Z5027,Z1299,Z1299⟩,⟨Z2151,(R (R Z5597 u32 32) u96 96),Z2151,Z2151⟩,⟨(R u121 Z3037 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z731 u47 47),(R (R (R Z4437 u32 32) u96 96) u109 109),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R Z1498 u125 125),(R Z5272 u106 106),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2472,(R Z5708 u106 106),Z2472,Z2472⟩,⟨Z3386,Z7242,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3696,Z7492,(R u68 Z168 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4803 u78 78) u91 91) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1836 4),(R (R Z5423 u91 91) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),Z5868,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3868,(R (R Z7760 u47 47) u111 111),(R u68 Z372 68)⟩,⟨Z1160,(R Z4898 u78 78),Z1160,Z1160⟩,⟨(R Z2025 u111 111),(R (R Z5517 u32 32) u96 96),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R Z2911 u128 128),(R (R (R (R Z6882 u47 47) u64 64) u111 111) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4250,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1335,Z5053,Z1335,Z1335⟩,⟨Z2223,(R (R (R Z5613 u32 32) u96 96) u106 106),Z2223,Z2223⟩,⟨Z3098,Z7080,Z3098,Z3098⟩⟩,⟨⟨Z758,(R (R Z4462 u32 32) u96 96),Z758,Z758⟩,⟨Z1567,Z5302,Z1567,Z1567⟩,⟨Z2601,(R Z5731 u109 109),Z2601,Z2601⟩,⟨Z3458,Z7295,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,Z7375,(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R (R Z4558 u106 106) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,(R Z5773 u106 106),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z219 65),Z3741,(R (R Z7602 u47 47) u111 111),(R u65 Z219 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u53 Z1888 53),(R (R Z5456 u91 91) u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R (R Z6747 u64 64) u128 128),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3984 u78 78),(R (R Z7807 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R u86 Z1209 86),Z4978,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2060,(R Z5548 u106 106),Z2060,Z2060⟩,⟨(R u57 Z2951 57),Z6940,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z4320 u32 32) u91 91) u96 96),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1418,Z5231,Z1418,Z1418⟩,⟨Z2266,(R (R Z5633 u32 32) u96 96),Z2266,Z2266⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7147,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3586,(R (R Z7422 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z897 86),(R (R Z4736 u78 78) u91 91),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1762 u106 106),Z5372,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2697,Z5806,Z2697,Z2697⟩⟩,⟨⟨Z304,Z3792,Z7665,Z304⟩,⟨(R u86 Z1114 86),(R Z4854 u78 78),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u110 Z1952 110),(R Z5478 u91 91),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 Z2843 117),Z6783,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z503,(R Z4038 u78 78),(R (R (R (R Z7852 u47 47) u64 64) u111 111) u128 128),Z503⟩,⟨Z1256,Z5007,Z1256,Z1256⟩,⟨Z2080,Z5583,Z2080,Z2080⟩,⟨(R u57 Z3002 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z705,(R (R Z4421 u32 32) u96 96),Z705,Z705⟩,⟨(R Z1473 u61 61),Z5249,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R Z5649 u32 32) u96 96),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3352,Z7189,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3671,Z7461,(R u4 Z154 4)⟩,⟨(R Z964 u91 91),(R Z4775 u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1814,Z5403,Z1814,Z1814⟩,⟨Z2717,(R Z5833 u109 109),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z341 4),Z3837,(R (R Z7711 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1134,(R (R Z4879 u78 78) u109 109),Z1134,Z1134⟩,⟨(R Z1998 u47 47),(R Z5504 u91 91),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2891,Z6839,Z2891,Z2891⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4202 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1310,(R Z5032 u109 109),Z1310,Z1310⟩,⟨(R Z2162 u46 46),(R (R Z5601 u32 32) u96 96),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3072,Z7058,Z3072,Z3072⟩⟩,⟨⟨Z736,(R (R Z4442 u32 32) u96 96),Z736,Z736⟩,⟨Z1507,(R Z5277 u109 109),Z1507,Z1507⟩,⟨(R u110 Z2491 110),(R Z5715 u106 106),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3418,(R (R Z7256 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3712,Z7525,(R u68 Z172 68)⟩,⟨(R u68 Z999 68),(R (R Z4808 u78 78) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1851 68),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,Z6718,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z379 68),Z3876,(R (R Z7773 u47 47) u111 111),(R u68 Z379 68)⟩,⟨Z1167,(R (R Z4924 u32 32) u96 96),Z1167,Z1167⟩,⟨(R Z2029 u111 111),Z5521,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2921 57),(R (R Z6898 u47 47) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4263 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1339,(R Z5193 u91 91),Z1339,Z1339⟩,⟨(R Z2237 u111 111),(R (R (R Z5617 u32 32) u96 96) u109 109),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3103 u128 128),(R (R Z7094 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z771,(R (R Z4466 u32 32) u96 96),Z771,Z771⟩,⟨Z1571,Z5308,Z1571,Z1571⟩,⟨(R Z2608 u113 113),Z5746,(R Z2608 u113 113),(R Z2608 u113 113)⟩,⟨Z3470,Z7301,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3563,(R (R Z7387 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z4586 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R (R Z5348 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2672,(R Z5783 u106 106),Z2672,Z2672⟩⟩,⟨⟨(R Z249 u22 22),Z3762,(R (R Z7615 u47 47) u111 111),(R Z249 u22 22)⟩,⟨(R u117 Z1062 117),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1907 117),(R Z5462 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2809 53),Z6764,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z447,(R (R (R Z3998 u32 32) u78 78) u96 96),(R (R Z7820 u47 47) u111 111),Z447⟩,⟨Z1218,(R (R Z4982 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2065,Z5555,Z2065,Z2065⟩,⟨(R u57 Z2955 57),Z6965,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z654,(R Z4358 u91 91),Z654,Z654⟩,⟨Z1436,(R (R Z5236 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2275,(R (R Z5637 u32 32) u96 96),Z2275,Z2275⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7157 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3594,Z7428,(R u68 (R u65 Z63 65) 68)⟩,⟨Z905,(R (R Z4741 u78 78) u106 106),Z905,Z905⟩,⟨Z1782,(R Z5378 u106 106),Z1782,Z1782⟩,⟨Z2701,Z5812,Z2701,Z2701⟩⟩,⟨⟨Z317,Z3806,(R (R Z7675 u47 47) u111 111),Z317⟩,⟨(R u86 Z1119 86),(R Z4858 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u110 Z1959 110),(R (R Z5484 u91 91) u109 109),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2847 117),Z6791,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z515,(R Z4048 u78 78),Z515,Z515⟩,⟨(R u121 Z1279 121),(R Z5012 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2086 57),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3012 57),(R (R Z7028 u47 47) u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z710,(R (R Z4428 u32 32) u96 96),Z710,Z710⟩,⟨Z1479,Z5259,Z1479,Z1479⟩,⟨(R u110 Z2388 110),Z5662,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3359,(R (R Z7199 u47 47) u111 111),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3682,(R (R Z7473 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R Z969 u91 91),(R (R (R Z4786 u32 32) u78 78) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1818,Z5414,Z1818,Z1818⟩,⟨(R u53 Z2725 53),(R Z5837 u109 109),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3854,(R (R Z7724 u47 47) u111 111),(R u4 Z351 4)⟩,⟨Z1146,(R Z4889 u78 78),Z1146,Z1146⟩,⟨Z2004,(R (R Z5509 u32 32) u96 96),Z2004,Z2004⟩,⟨Z2898,(R (R Z6853 u47 47) u111 111),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z560 4),(R Z4214 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1316,Z5042,Z1316,Z1316⟩,⟨Z2197,(R (R Z5605 u32 32) u96 96),Z2197,Z2197⟩,⟨Z3076,(R (R Z7067 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z743,(R (R Z4449 u32 32) u96 96),Z743,Z743⟩,⟨Z1533,(R Z5285 u109 109),Z1533,Z1533⟩,⟨(R (R Z2505 u111 111) u128 128),Z5721,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3425,(R (R Z7275 u47 47) u111 111),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3718,(R (R Z7556 u64 64) u128 128),(R u1 Z176 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1859 68),(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2758 53),(R (R Z6728 u47 47) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3880,(R (R Z7786 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1175,Z4951,Z1175,Z1175⟩,⟨Z2036,Z5528,Z2036,Z2036⟩,⟨(R u121 Z2930 121),Z6904,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z602,(R Z4274 u106 106),Z602,Z602⟩,⟨Z1346,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1346,Z1346⟩,⟨(R Z2241 u111 111),(R (R Z5621 u32 32) u96 96),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7115 u47 47) u111 111),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z783 u32 32),Z4502,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1594,(R (R Z5317 u91 91) u106 106),Z1594,Z1594⟩,⟨Z2613,(R (R Z5753 u106 106) u109 109),Z2613,Z2613⟩,⟨Z3489,Z7323,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3503,(R (R Z7352 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R Z806 u78 78),Z4520,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5328,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2645,(R (R Z5762 u106 106) u109 109),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z206 65),Z3727,Z7576,(R u65 Z206 65)⟩,⟨(R u68 Z1016 68),(R (R Z4818 u78 78) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1865,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1865,Z1865⟩,⟨(R u117 Z2782 117),Z6736,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3885,(R (R Z7796 u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1180,(R (R Z4958 u91 91) u109 109),Z1180,Z1180⟩,⟨Z2047,Z5538,Z2047,Z2047⟩,⟨(R u121 Z2944 121),Z6917,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z615,Z4302,Z615,Z615⟩,⟨Z1363,(R Z5217 u91 91),Z1363,Z1363⟩,⟨Z2248,(R (R (R Z5626 u32 32) u96 96) u109 109),Z2248,Z2248⟩,⟨(R u110 Z3203 110),Z7128,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R (R Z7397 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z879,(R Z4646 u109 109),Z879,Z879⟩,⟨Z1726,Z5359,Z1726,Z1726⟩,⟨Z2681,(R Z5792 u109 109),Z2681,Z2681⟩⟩,⟨⟨(R u86 Z270 86),Z3780,(R (R (R (R Z7631 u47 47) u64 64) u111 111) u128 128),(R u86 Z270 86)⟩,⟨(R u86 Z1103 86),(R (R Z4841 u78 78) u109 109),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1928,(R (R Z5469 u91 91) u106 106),Z1928,Z1928⟩,⟨(R u53 Z2820 53),(R (R Z6776 u47 47) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z464,(R Z4016 u78 78),(R (R (R (R Z7831 u47 47) u64 64) u111 111) u128 128),Z464⟩,⟨(R u57 Z1239 57),(R (R Z4987 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2071,(R Z5562 u109 109),Z2071,Z2071⟩,⟨(R u121 Z2977 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z663,(R (R Z4371 u32 32) u96 96),Z663,Z663⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5241 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R Z2289 u106 106),(R (R Z5642 u32 32) u96 96),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3325,(R (R (R (R Z7171 u47 47) u64 64) u111 111) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3633,(R (R Z7443 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨Z935,(R Z4747 u78 78),Z935,Z935⟩,⟨Z1796,Z5387,Z1796,Z1796⟩,⟨Z2707,(R Z5818 u109 109),Z2707,Z2707⟩⟩,⟨⟨Z330,Z3827,Z7689,Z330⟩,⟨(R u86 Z1125 86),(R (R Z4865 u78 78) u106 106),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u110 Z1967 110),(R Z5490 u91 91),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨Z2871,Z6822,Z2871,Z2871⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4072 u32 32) u96 96),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1291,(R Z5020 u106 106),Z1291,Z1291⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z5594 u32 32) u96 96),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z3027 121),Z7042,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z719,(R (R Z4433 u32 32) u96 96),Z719,Z719⟩,⟨(R Z1495 u125 125),Z5267,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),Z5697,(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2399 u78 78) u106 106) u109 109) 110)⟩,⟨Z3382,Z7227,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3691,(R (R (R (R Z7487 u47 47) u64 64) u111 111) u128 128),(R u68 Z165 68)⟩,⟨(R u4 Z980 4),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1831 4),(R Z5420 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2737 117),Z5854,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3862,(R (R Z7747 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1155,(R Z4895 u78 78),Z1155,Z1155⟩,⟨Z2016,(R (R Z5514 u32 32) u96 96),Z2016,Z2016⟩,⟨Z2908,(R (R Z6868 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z574 68),Z4242,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1329,Z5049,Z1329,Z1329⟩,⟨(R Z2215 u47 47),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3092,Z7076,Z3092,Z3092⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4458 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1564,(R Z5291 u109 109),Z1564,Z1564⟩,⟨(R Z2582 u49 49),(R Z5728 u109 109),(R Z2582 u49 49),(R Z2582 u49 49)⟩,⟨Z3451,(R (R Z7290 u47 47) u111 111),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3542,(R (R Z7369 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R (R Z810 u78 78) u96 96),Z4550,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u65 Z1689 65),(R (R Z5341 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u113 113),(R (R Z5767 u106 106) u109 109),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u65 Z213 65),Z3737,Z7586,(R u65 Z213 65)⟩,⟨(R u53 Z1039 53),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1879 53),(R Z5453 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6740,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z3975 u78 78),(R (R Z7802 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1192,Z4975,Z1192,Z1192⟩,⟨Z2056,(R (R Z5543 u106 106) u109 109),Z2056,Z2056⟩,⟨(R u57 Z2948 57),(R (R Z6931 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4317 u32 32) u91 91) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1396,(R (R Z5222 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2258,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2258,Z2258⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z7136 u64 64) u128 128),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,(R (R Z7410 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z890 u22 22),Z4704,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1744,Z5366,Z1744,Z1744⟩,⟨Z2692,Z5797,Z2692,Z2692⟩⟩,⟨⟨Z301,Z3787,(R (R Z7657 u47 47) u111 111),Z301⟩,⟨(R u86 Z1108 86),(R (R Z4849 u78 78) u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z1948 u46 46),(R Z5474 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2834 117),Z6780,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4030 u78 78),(R (R Z7842 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨(R u57 Z1251 57),Z5001,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2077,Z5568,Z2077,Z2077⟩,⟨Z2999,(R (R Z7008 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z675 u46 46),Z4405,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1470 u61 61),(R (R Z5245 u32 32) u96 96),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2293,(R (R Z5646 u32 32) u96 96),Z2293,Z2293⟩,⟨Z3339,(R (R Z7185 u47 47) u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3644,(R (R Z7452 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z947,(R (R Z4769 u78 78) u91 91),Z947,Z947⟩,⟨Z1805,(R Z5396 u109 109),Z1805,Z1805⟩,⟨Z2714,(R Z5827 u109 109),Z2714,Z2714⟩⟩,⟨⟨(R u4 Z335 4),Z3832,(R (R Z7696 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1129,(R Z4872 u78 78),Z1129,Z1129⟩,⟨Z1977,(R Z5500 u91 91),Z1977,Z1977⟩,⟨(R Z2883 u64 64),Z6829,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z545 u91 91),Z4118,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1300,Z5028,Z1300,Z1300⟩,⟨(R Z2157 u46 46),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z3039 121),Z7053,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z732,(R (R (R Z4438 u32 32) u96 96) u109 109),Z732,Z732⟩,⟨(R Z1499 u125 125),(R Z5273 u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z5709 u106 106) u109 109),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3390,(R (R Z7245 u47 47) u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3707,(R (R Z7511 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u4 Z987 4),(R (R Z4804 u78 78) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1837 4),(R Z5427 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z5872,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3873,(R (R Z7762 u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1163,(R Z4900 u78 78),Z1163,Z1163⟩,⟨Z2026,(R (R Z5518 u32 32) u96 96),Z2026,Z2026⟩,⟨(R u57 Z2914 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4257,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1336,Z5054,Z1336,Z1336⟩,⟨Z2224,(R (R (R Z5614 u32 32) u96 96) u106 106),Z2224,Z2224⟩,⟨(R Z3099 u128 128),(R (R Z7081 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z760,(R (R Z4463 u32 32) u96 96),Z760,Z760⟩,⟨Z1568,Z5303,Z1568,Z1568⟩,⟨Z2602,Z5733,Z2602,Z2602⟩,⟨Z3465,Z7296,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3548,(R (R Z7376 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u1 Z819 1),(R Z4570 u106 106),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),(R (R Z5345 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R Z5776 u106 106),Z2667,Z2667⟩⟩,⟨⟨Z225,Z3756,(R (R Z7604 u64 64) u128 128),Z225⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u53 Z1891 53),(R Z5457 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2806,Z6749,Z2806,Z2806⟩⟩,⟨⟨Z436,(R Z3985 u78 78),(R (R Z7811 u64 64) u128 128),Z436⟩,⟨(R u86 Z1211 86),(R (R Z4979 u32 32) u96 96),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2061,(R Z5550 u106 106),Z2061,Z2061⟩,⟨(R u57 Z2952 57),(R (R Z6943 u47 47) u111 111),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4328 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R Z1419 u32 32),Z5232,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2267,(R (R Z5634 u32 32) u96 96),Z2267,Z2267⟩,⟨(R (R Z3237 u47 47) u61 61),Z7150,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3589,Z7423,(R u4 (R u1 Z38 1) 4)⟩,⟨Z899,(R (R (R Z4738 u32 32) u78 78) u96 96),Z899,Z899⟩,⟨(R Z1763 u106 106),(R (R Z5374 u106 106) u109 109),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2698,Z5807,Z2698,Z2698⟩⟩,⟨⟨Z311,Z3799,(R (R Z7666 u64 64) u128 128),Z311⟩,⟨(R u86 Z1116 86),(R Z4855 u78 78),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1954,(R Z5479 u91 91),Z1954,Z1954⟩,⟨(R u117 Z2844 117),Z6784,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z509,(R Z4044 u78 78),Z509,Z509⟩,⟨(R u121 Z1268 121),Z5008,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2081,Z5585,Z2081,Z2081⟩,⟨(R u57 Z3003 57),(R (R Z7019 u47 47) u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z706,(R (R Z4422 u32 32) u96 96),Z706,Z706⟩,⟨Z1474,(R Z5250 u109 109),Z1474,Z1474⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R Z5650 u32 32) u96 96),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3353,Z7191,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3675,Z7462,(R u4 Z156 4)⟩,⟨Z966,(R Z4779 u78 78),Z966,Z966⟩,⟨Z1815,Z5404,Z1815,Z1815⟩,⟨Z2718,(R Z5834 u109 109),Z2718,Z2718⟩⟩,⟨⟨(R u4 Z345 4),Z3839,(R (R Z7715 u47 47) u111 111),(R u4 Z345 4)⟩,⟨Z1135,(R (R Z4880 u78 78) u109 109),Z1135,Z1135⟩,⟨Z2000,(R Z5505 u91 91),Z2000,Z2000⟩,⟨Z2892,(R (R Z6845 u47 47) u111 111),Z2892,Z2892⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4204 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1311,(R Z5033 u109 109),Z1311,Z1311⟩,⟨Z2189,(R (R Z5602 u32 32) u96 96),Z2189,Z2189⟩,⟨(R Z3073 u64 64),Z7059,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z737,(R (R Z4444 u32 32) u96 96),Z737,Z737⟩,⟨Z1510,Z5281,Z1510,Z1510⟩,⟨(R u110 Z2493 110),(R Z5716 u106 106),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3420,(R (R Z7262 u47 47) u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3713,(R (R Z7530 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u68 Z1002 68),(R (R Z4810 u78 78) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1853 68),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),Z6719,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z384,Z3877,(R (R Z7775 u64 64) u128 128),Z384⟩,⟨Z1169,Z4933,Z1169,Z1169⟩,⟨Z2030,(R Z5522 u106 106),Z2030,Z2030⟩,⟨(R u57 Z2922 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4264 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1340,(R (R Z5195 u32 32) u96 96),Z1340,Z1340⟩,⟨(R Z2238 u111 111),(R (R Z5618 u32 32) u96 96),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3104 u128 128),Z7096,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z773,(R (R Z4468 u32 32) u96 96),Z773,Z773⟩,⟨Z1572,Z5311,Z1572,Z1572⟩,⟨(R Z2609 u113 113),Z5748,(R Z2609 u113 113),(R Z2609 u113 113)⟩,⟨Z3471,(R (R Z7304 u47 47) u111 111),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R (R Z7389 u47 47) u111 111),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R Z4587 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,(R (R Z5349 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2673,(R Z5785 u106 106),Z2673,Z2673⟩⟩,⟨⟨Z250,Z3763,(R (R Z7617 u64 64) u128 128),Z250⟩,⟨(R u117 Z1064 117),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1909 117),(R Z5463 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2810 53),Z6767,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z452,(R (R (R Z3999 u32 32) u78 78) u96 96),Z7821,Z452⟩,⟨(R u86 Z1221 86),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2066,Z5556,Z2066,Z2066⟩,⟨(R u57 Z2956 57),(R (R Z6968 u47 47) u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z655,(R Z4359 u91 91),Z655,Z655⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5237 u32 32) u96 96) u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2276,(R (R Z5638 u32 32) u96 96),Z2276,Z2276⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R Z7160 u47 47) u111 111),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3595,(R (R Z7433 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z908 86),(R Z4742 u78 78),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1787,(R Z5379 u106 106),Z1787,Z1787⟩,⟨Z2703,Z5813,Z2703,Z2703⟩⟩,⟨⟨Z322,Z3808,Z7676,Z322⟩,⟨(R u86 Z1120 86),(R (R Z4859 u78 78) u106 106),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u110 Z1961 110),(R (R Z5485 u91 91) u109 109),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2848 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z517,Z4056,Z517,Z517⟩,⟨(R u121 Z1280 121),(R Z5016 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2089 57),(R (R Z5589 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3013 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z711,(R (R (R Z4429 u32 32) u96 96) u106 106),Z711,Z711⟩,⟨Z1481,(R Z5260 u109 109),Z1481,Z1481⟩,⟨(R u110 (R (R Z2395 u106 106) u109 109) 110),(R Z5671 u106 106),(R u110 (R (R Z2395 u106 106) u109 109) 110),(R u110 (R (R Z2395 u106 106) u109 109) 110)⟩,⟨Z3372,(R (R Z7201 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3683,(R (R Z7476 u47 47) u111 111),(R u68 Z161 68)⟩,⟨Z970,(R Z4788 u78 78),Z970,Z970⟩,⟨(R u4 Z1822 4),Z5416,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),Z5845,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3858,(R (R Z7726 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1150,(R Z4890 u78 78),Z1150,Z1150⟩,⟨Z2007,(R (R Z5510 u32 32) u96 96),Z2007,Z2007⟩,⟨Z2901,(R (R Z6855 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z561 4),Z4218,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1319,Z5044,Z1319,Z1319⟩,⟨Z2198,(R (R Z5606 u32 32) u96 96),Z2198,Z2198⟩,⟨(R Z3078 u64 64),Z7070,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z745,(R (R Z4450 u32 32) u96 96),Z745,Z745⟩,⟨(R u86 Z1535 86),(R Z5286 u109 109),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2560,Z5722,Z2560,Z2560⟩,⟨Z3427,(R (R Z7277 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3719,(R (R Z7560 u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u68 Z1010 68),(R Z4814 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2759 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z395 1),Z3881,(R (R Z7788 u47 47) u111 111),(R u1 Z395 1)⟩,⟨Z1176,(R (R (R Z4953 u32 32) u91 91) u96 96),Z1176,Z1176⟩,⟨Z2038,Z5531,Z2038,Z2038⟩,⟨(R u121 Z2933 121),Z6908,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z603,(R Z4282 u109 109),Z603,Z603⟩,⟨Z1347,(R Z5211 u91 91),Z1347,Z1347⟩,⟨Z2242,(R (R Z5622 u32 32) u96 96),Z2242,Z2242⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7117 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z784 u32 32),Z4510,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1595,(R Z5318 u91 91),Z1595,Z1595⟩,⟨Z2623,(R Z5757 u106 106),Z2623,Z2623⟩,⟨Z3491,(R (R Z7329 u47 47) u111 111),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3505,(R (R Z7359 u47 47) u111 111),(R u1 Z12 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z4524 u109 109),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R Z1603 u96 96),Z5336,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2649,(R (R Z5763 u106 106) u109 109),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z207 65),Z3729,(R (R Z7577 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1023,(R Z4823 u78 78),Z1023,Z1023⟩,⟨Z1871,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1871,Z1871⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6737,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3886,Z7797,(R u65 Z421 65)⟩,⟨Z1181,(R Z4964 u91 91),Z1181,Z1181⟩,⟨Z2050,Z5539,Z2050,Z2050⟩,⟨(R (R u121 (R Z2945 u113 113) 121) u125 125),Z6919,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R u121 (R Z2945 u113 113) 121) u125 125)⟩⟩,⟨⟨Z620,Z4309,Z620,Z620⟩,⟨Z1364,(R Z5218 u91 91),Z1364,Z1364⟩,⟨Z2249,(R (R (R Z5627 u32 32) u96 96) u109 109),Z2249,Z2249⟩,⟨(R u110 Z3204 110),Z7131,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3577,Z7399,(R u65 Z31 65)⟩,⟨(R Z885 u22 22),Z4674,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1729,Z5362,Z1729,Z1729⟩,⟨Z2683,(R Z5793 u109 109),Z2683,Z2683⟩⟩,⟨⟨(R Z276 u78 78),Z3782,Z7641,(R Z276 u78 78)⟩,⟨(R u86 Z1104 86),(R Z4845 u78 78),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1937,(R (R Z5470 u91 91) u106 106),Z1937,Z1937⟩,⟨(R u53 Z2821 53),Z6777,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4018 u78 78) u109 109),(R (R Z7832 u64 64) u128 128),(R Z487 u78 78)⟩,⟨(R u57 Z1242 57),(R (R Z4988 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,(R Z5563 u109 109),Z2072,Z2072⟩,⟨(R u121 Z2979 121),(R (R Z6989 u47 47) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z664,(R (R Z4372 u32 32) u96 96),Z664,Z664⟩,⟨(R Z1446 u96 96),(R (R Z5242 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2290 u106 106),(R (R Z5643 u32 32) u96 96),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3331,(R (R Z7172 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3635,Z7444,(R u4 (R u1 Z92 1) 4)⟩,⟨Z938,(R Z4748 u78 78),Z938,Z938⟩,⟨Z1797,Z5389,Z1797,Z1797⟩,⟨Z2709,(R Z5819 u109 109),Z2709,Z2709⟩⟩,⟨⟨Z332,Z3828,Z7691,Z332⟩,⟨(R u86 Z1126 86),(R (R Z4866 u78 78) u106 106),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u110 Z1968 110),(R Z5492 u91 91),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2878,Z6823,Z2878,Z2878⟩⟩,⟨⟨Z541,Z4080,Z541,Z541⟩,⟨Z1294,(R Z5021 u109 109),Z1294,Z1294⟩,⟨Z2140,(R (R Z5595 u32 32) u96 96),Z2140,Z2140⟩,⟨(R u121 Z3028 121),Z7048,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z722,(R (R Z4435 u32 32) u96 96),Z722,Z722⟩,⟨(R Z1496 u125 125),(R Z5268 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u110 (R (R Z2400 u78 78) u106 106) 110),Z5700,(R u110 (R (R Z2400 u78 78) u106 106) 110),(R u110 (R (R Z2400 u78 78) u106 106) 110)⟩,⟨Z3384,(R (R Z7237 u64 64) u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3692,(R (R Z7488 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u4 Z982 4),(R (R Z4801 u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R (R Z5421 u91 91) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2740 117),Z5855,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3863,(R (R Z7753 u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1157,(R Z4896 u78 78),Z1157,Z1157⟩,⟨Z2022,(R (R Z5515 u32 32) u96 96),Z2022,Z2022⟩,⟨(R Z2909 u128 128),(R (R Z6873 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4248,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1330,Z5050,Z1330,Z1330⟩,⟨Z2217,(R (R (R Z5611 u32 32) u96 96) u106 106),Z2217,Z2217⟩,⟨Z3093,Z7077,Z3093,Z3093⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4460 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1565,Z5294,Z1565,Z1565⟩,⟨(R Z2583 u49 49),(R Z5729 u109 109),(R Z2583 u49 49),(R Z2583 u49 49)⟩,⟨Z3454,(R (R (R (R Z7291 u47 47) u64 64) u111 111) u128 128),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3543,Z7371,(R u1 Z18 1)⟩,⟨Z811,Z4552,Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u113 113),(R Z5768 u106 106),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u65 Z214 65),Z3738,(R (R Z7587 u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R u53 Z1041 53),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1881 53),(R (R Z5454 u91 91) u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2787 117),Z6742,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z3976 u78 78),(R (R Z7805 u47 47) u111 111),(R u65 Z428 65)⟩,⟨(R (R Z1203 u22 22) u32 32),Z4976,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2058,(R Z5544 u106 106),Z2058,Z2058⟩,⟨(R u57 Z2949 57),Z6934,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z4318 u32 32) u91 91) u96 96),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1398,Z5224,Z1398,Z1398⟩,⟨Z2259,(R (R (R Z5631 u32 32) u96 96) u109 109),Z2259,Z2259⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7142 u47 47) u111 111),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3583,Z7412,Z35⟩,⟨(R u86 Z891 86),Z4726,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1750,Z5370,Z1750,Z1750⟩,⟨Z2693,Z5798,Z2693,Z2693⟩⟩,⟨⟨Z302,Z3789,(R (R Z7659 u64 64) u128 128),Z302⟩,⟨(R u86 Z1110 86),(R Z4850 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z1949 u46 46),(R Z5476 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2835 117),Z6781,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4032 u78 78),(R (R (R (R Z7847 u47 47) u64 64) u111 111) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨(R u57 Z1253 57),Z5003,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2078,Z5570,Z2078,Z2078⟩,⟨(R u57 Z3000 57),(R (R Z7013 u47 47) u111 111),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z676 u46 46),Z4406,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1471 u61 61),(R (R Z5246 u32 32) u96 96),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2294 u106 106),(R (R Z5647 u32 32) u96 96),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3341,(R (R Z7187 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3647,(R (R Z7458 u47 47) u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨Z950,(R (R (R Z4771 u32 32) u78 78) u96 96),Z950,Z950⟩,⟨Z1808,Z5399,Z1808,Z1808⟩,⟨Z2715,(R Z5828 u109 109),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z339 4),Z3833,(R (R Z7702 u47 47) u111 111),(R u4 Z339 4)⟩,⟨Z1130,(R Z4873 u78 78),Z1130,Z1130⟩,⟨Z1984,(R Z5501 u91 91),Z1984,Z1984⟩,⟨(R Z2884 u64 64),Z6833,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z546,Z4120,Z546,Z546⟩,⟨Z1302,(R Z5030 u109 109),Z1302,Z1302⟩,⟨(R Z2159 u46 46),(R (R Z5599 u32 32) u96 96),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3052,Z7056,Z3052,Z3052⟩⟩,⟨⟨Z733,(R (R (R Z4440 u32 32) u96 96) u109 109),Z733,Z733⟩,⟨Z1500,(R Z5275 u106 106),Z1500,Z1500⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z5712 u106 106),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3413,Z7246,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3708,Z7516,(R u68 Z170 68)⟩,⟨(R u4 Z989 4),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1838 4),(R Z5428 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),Z6714,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3874,(R (R (R (R Z7767 u47 47) u64 64) u111 111) u128 128),(R u68 Z377 68)⟩,⟨Z1164,(R Z4902 u78 78),Z1164,Z1164⟩,⟨(R Z2027 u111 111),(R (R Z5519 u32 32) u96 96),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2917 57),Z6888,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4261 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1337,Z5055,Z1337,Z1337⟩,⟨Z2225,(R (R (R Z5615 u32 32) u96 96) u106 106),Z2225,Z2225⟩,⟨(R Z3100 u128 128),Z7087,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z762,(R (R Z4464 u32 32) u96 96),Z762,Z762⟩,⟨Z1569,Z5305,Z1569,Z1569⟩,⟨Z2606,Z5742,Z2606,Z2606⟩,⟨Z3467,Z7297,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R (R Z7380 u47 47) u111 111),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4574 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),(R (R Z5346 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,(R Z5781 u106 106),Z2668,Z2668⟩⟩,⟨⟨Z228,Z3758,(R (R Z7609 u47 47) u111 111),Z228⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1900 117),(R Z5459 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2807 53),Z6757,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z440,(R Z3993 u78 78),(R (R (R (R Z7816 u47 47) u64 64) u111 111) u128 128),Z440⟩,⟨(R u86 Z1212 86),(R (R Z4980 u32 32) u96 96),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2062,(R Z5551 u109 109),Z2062,Z2062⟩,⟨(R u57 Z2953 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4333 u91 91),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1420 u32 32),Z5234,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2273,(R (R Z5635 u32 32) u96 96),Z2273,Z2273⟩,⟨Z3255,(R (R Z7151 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3591,Z7426,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z901 86),(R Z4739 u78 78),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1764 u106 106),(R Z5375 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2699,Z5809,Z2699,Z2699⟩⟩,⟨⟨Z315,Z3801,(R (R Z7670 u47 47) u111 111),Z315⟩,⟨(R u86 Z1117 86),(R Z4856 u78 78),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u110 Z1955 110),(R Z5480 u91 91),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2845 117),Z6787,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z512,(R Z4046 u78 78),Z512,Z512⟩,⟨(R u121 Z1270 121),Z5009,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2082,Z5586,Z2082,Z2082⟩,⟨(R u57 Z3010 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z707,(R (R Z4424 u32 32) u96 96),Z707,Z707⟩,⟨Z1475,Z5257,Z1475,Z1475⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5651 u32 32) u96 96),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3355,Z7193,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3677,(R (R Z7467 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R Z967 u91 91),(R Z4780 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1816,Z5405,Z1816,Z1816⟩,⟨(R u53 Z2721 53),(R Z5835 u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3840,(R (R Z7720 u47 47) u111 111),(R u4 Z346 4)⟩,⟨Z1137,(R (R Z4881 u78 78) u109 109),Z1137,Z1137⟩,⟨(R Z2001 u47 47),(R Z5506 u91 91),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2895,Z6846,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z555 4),Z4206,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1313,(R Z5034 u109 109),Z1313,Z1313⟩,⟨Z2191,(R (R Z5603 u32 32) u96 96),Z2191,Z2191⟩,⟨(R Z3074 u64 64),Z7062,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z739,(R (R Z4445 u32 32) u96 96),Z739,Z739⟩,⟨Z1519,Z5282,Z1519,Z1519⟩,⟨(R u110 Z2495 110),(R Z5717 u109 109),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3422,(R (R Z7264 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3715,(R (R Z7536 u47 47) u111 111),(R u68 Z174 68)⟩,⟨(R u68 Z1004 68),(R (R Z4811 u78 78) u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1854 68),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),Z6722,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z387,Z3878,(R (R Z7779 u47 47) u111 111),Z387⟩,⟨Z1172,Z4935,Z1172,Z1172⟩,⟨Z2032,Z5523,Z2032,Z2032⟩,⟨(R u57 Z2928 57),Z6901,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4266,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1343,Z5206,Z1343,Z1343⟩,⟨Z2239,(R (R Z5619 u32 32) u96 96),Z2239,Z2239⟩,⟨Z3158,Z7098,Z3158,Z3158⟩⟩,⟨⟨(R Z779 u32 32),(R Z4474 u106 106),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1573,Z5312,Z1573,Z1573⟩,⟨(R Z2610 u113 113),Z5751,(R Z2610 u113 113),(R Z2610 u113 113)⟩,⟨Z3472,(R (R Z7306 u64 64) u128 128),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3569,(R (R Z7391 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4590 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,(R (R Z5350 u32 32) u96 96),Z1720,Z1720⟩,⟨Z2677,(R Z5787 u106 106),Z2677,Z2677⟩⟩,⟨⟨(R Z251 u22 22),Z3775,(R (R Z7620 u47 47) u111 111),(R Z251 u22 22)⟩,⟨(R u117 Z1065 117),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1913 117),(R (R Z5464 u91 91) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2817 53),Z6768,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z459,(R (R (R Z4000 u32 32) u78 78) u96 96),(R (R Z7822 u64 64) u128 128),Z459⟩,⟨(R u86 Z1224 86),(R (R Z4984 u32 32) u96 96),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2067,Z5557,Z2067,Z2067⟩,⟨(R u121 Z2973 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z657,(R Z4366 u91 91),Z657,Z657⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5238 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2278,(R (R Z5639 u32 32) u96 96),Z2278,Z2278⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R Z7162 u64 64) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3596,Z7434,(R u68 (R u65 Z65 65) 68)⟩,⟨Z914,(R (R Z4743 u78 78) u109 109),Z914,Z914⟩,⟨Z1788,(R Z5380 u106 106),Z1788,Z1788⟩,⟨Z2704,Z5814,Z2704,Z2704⟩⟩,⟨⟨Z327,Z3809,(R (R Z7677 u64 64) u128 128),Z327⟩,⟨(R u86 Z1122 86),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u110 Z1964 110),(R (R Z5486 u91 91) u109 109),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨Z2857,Z6800,Z2857,Z2857⟩⟩,⟨⟨Z523,Z4068,Z523,Z523⟩,⟨(R Z1282 u91 91),(R Z5017 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u57 Z2095 57),(R (R (R Z5590 u32 32) u96 96) u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3014 57),(R (R (R (R Z7035 u47 47) u64 64) u111 111) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z713,(R (R (R Z4430 u32 32) u96 96) u106 106),Z713,Z713⟩,⟨Z1484,Z5263,Z1484,Z1484⟩,⟨(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),(R Z5682 u109 109),(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110),(R u110 (R (R (R Z2396 u78 78) u106 106) u109 109) 110)⟩,⟨Z3373,Z7216,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3684,(R (R Z7478 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u4 Z973 4),(R Z4793 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1825 4),Z5417,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z5848,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3859,(R (R (R (R Z7731 u47 47) u64 64) u111 111) u128 128),(R u4 Z353 4)⟩,⟨Z1151,(R Z4891 u78 78),Z1151,Z1151⟩,⟨Z2009,(R (R (R Z5511 u32 32) u96 96) u106 106),Z2009,Z2009⟩,⟨Z2904,Z6857,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z563 4),(R Z4222 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1325,Z5046,Z1325,Z1325⟩,⟨(R Z2210 u47 47),(R (R Z5607 u32 32) u96 96),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3086,Z7071,Z3086,Z3086⟩⟩,⟨⟨Z748,(R (R Z4453 u32 32) u96 96),Z748,Z748⟩,⟨(R u86 Z1544 86),(R Z5288 u109 109),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2573,Z5724,Z2573,Z2573⟩,⟨Z3428,(R (R Z7280 u47 47) u111 111),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3721,(R (R (R (R Z7565 u47 47) u64 64) u111 111) u128 128),(R u1 Z181 1)⟩,⟨(R u68 Z1012 68),(R Z4815 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2761 53),Z6732,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3882,(R (R Z7790 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1177,(R Z4955 u91 91),Z1177,Z1177⟩,⟨Z2040,(R Z5532 u106 106),Z2040,Z2040⟩,⟨(R u121 Z2934 121),Z6910,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z606,Z4290,Z606,Z606⟩,⟨Z1349,(R (R Z5212 u91 91) u106 106),Z1349,Z1349⟩,⟨Z2243,(R (R Z5623 u32 32) u96 96),Z2243,Z2243⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7118,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨Z791,(R Z4513 u106 106),Z791,Z791⟩,⟨Z1599,(R (R Z5319 u91 91) u109 109),Z1599,Z1599⟩,⟨(R Z2634 u49 49),(R Z5758 u106 106),(R Z2634 u49 49),(R Z2634 u49 49)⟩,⟨Z3493,(R (R Z7342 u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36581 ok36581)
