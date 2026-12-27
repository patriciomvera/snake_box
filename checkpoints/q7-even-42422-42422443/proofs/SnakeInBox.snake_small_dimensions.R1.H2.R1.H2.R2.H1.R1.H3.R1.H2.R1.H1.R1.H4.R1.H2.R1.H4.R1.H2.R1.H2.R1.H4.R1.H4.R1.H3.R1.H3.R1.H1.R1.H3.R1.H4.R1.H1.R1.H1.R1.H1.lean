import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s23304 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 113258624057422) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 136353804124246) (lf 11879653543) (lf 11879653543)) (node (lf 1071971074416656582) (lf 1153035863346249742) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 9445854497302812360888)) (node (node (lf 10403029131) (lf 139646432870428) (lf 10403029131) (lf 10403029131)) (node (lf 11215841098488869093392) (lf 1144052852273938544) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885001) (lf 936838893184614436) (lf 16711885001) (lf 16711885001)) (lf 3227925)) (node (node (lf 12013756563) (lf 10603986974) (lf 12013756563) (lf 12013756563)) (node (lf 33539064504349) (lf 124809335013468) (lf 33539064504349) (lf 33539064504349)) (node (lf 1908841) (lf 8560118009296671146032) (lf 1908841) (lf 1908841)) (lf 3359079)) (node (node (lf 34636696838159) (lf 1026916379263762478) (lf 34636696838159) (lf 34636696838159)) (node (lf 5973286983) (lf 6936642381429482881036) (lf 5973286983) (lf 5973286983)) (lf 62129454063665) (lf 11543814188))) (node (node (node (lf 1597579) (lf 125353386082400) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 139653412798566) (lf 11745452171) (lf 11745452171)) (node (lf 114912791199944) (lf 87970863104020) (lf 114912791199944) (lf 114912791199944)) (lf 141304224522429)) (node (node (lf 95117487743115) (lf 1117004865827602460) (lf 95117487743115) (lf 95117487743115)) (node (lf 33538930286629) (lf 124803965763596) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332690001999) (lf 855787294031331388) (lf 53332690001999) (lf 53332690001999)) (lf 3162407)) (node (node (lf 118208171532435) (lf 963857189192777758) (lf 118208171532435) (lf 118208171532435)) (node (lf 69823216705583) (lf 936839988602601510) (lf 69823216705583) (lf 69823216705583)) (node (lf 892971) (lf 1153042462697816112) (lf 892971) (lf 892971)) (lf 3252619)) (node (node (lf 855771900802187406) (lf 917556) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 15638077641) (lf 7674584201973245181964) (lf 15638077641) (lf 15638077641)) (lf 1859763) (lf 1089588))) (node (node (node (lf 319495) (lf 1144039658604183652) (lf 319495) (lf 319495)) (node (lf 130304812884133) (lf 8486466157483194499150) (lf 130304812884133) (lf 130304812884133)) (node (lf 120960776175764) (lf 828750302433181718) (lf 120960776175764) (lf 120960776175764)) (lf 140754603065534)) (node (node (lf 113811198828687) (lf 1035953265466703900) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819161239) (lf 140752723230734) (lf 12819161239) (lf 12819161239)) (node (lf 1585320401457348688) (lf 108862389338182) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3350935)) (node (node (lf 12416393365) (lf 11543150636) (lf 12416393365) (lf 12416393365)) (node (lf 13624729795) (lf 936852083230507068) (lf 13624729795) (lf 13624729795)) (node (lf 7584194661) (lf 140750105591868) (lf 7584194661) (lf 7584194661)) (lf 3441023)) (node (node (lf 88253503491431971867082756) (lf 12483166266) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 675618015739559950) (lf 44535388872717) (lf 44535388872717)) (lf 8523817079) (lf 1026922978682372154))) (node (node (node (lf 1187973) (lf 86868935032860) (lf 1187973) (lf 1187973)) (node (lf 34637770711055) (lf 1035953265466703968) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804116066455) (lf 1153035863883120662) (lf 135804116066455) (lf 135804116066455)) (lf 3227913)) (node (node (lf 14026940559) (lf 8412499010814847860766) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 124804636852246) (lf 1531963) (lf 1531963)) (node (lf 9003074085041039229092) (lf 6789194542823244169252) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490127)) (node (node (lf 51129237069845) (lf 112161863598126) (lf 51129237069845) (lf 51129237069845)) (node (lf 98531217785703672605851654) (lf 140752723689542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584211047) (lf 1153042464845299792) (lf 7584211047) (lf 7584211047)) (lf 927828393717252126)) (node (node (lf 127005338427555) (lf 13690994764) (lf 127005338427555) (lf 127005338427555)) (node (lf 8707800064226900869260) (lf 1153012773601722382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2039929) (lf 927853682350473292)))) (node (node (node (node (lf 286739) (lf 117654187327493) (lf 286739) (lf 286739)) (node (lf 12416524453) (lf 15435874400) (lf 12416524453) (lf 12416524453)) (node (lf 1071971074416623758) (lf 1153049057485979662) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 9445854496202495295672)) (node (node (lf 11476787339) (lf 14362001436) (lf 11476787339) (lf 11476787339)) (node (lf 97318524526737) (lf 1022399588180606988) (lf 97318524526737) (lf 97318524526737)) (node (lf 1802442) (lf 936839992696242214) (lf 1802442) (lf 1802442)) (lf 3211543)) (node (node (lf 10182728842672787832836) (lf 136350046027806) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 68723570860061) (lf 1022408385884373028) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642341) (lf 8560136023695180660784) (lf 66528037642341) (lf 66528037642341)) (lf 3359083)) (node (node (lf 88521357615255) (lf 1144009971320225838) (lf 88521357615255) (lf 88521357615255)) (node (lf 7047028805) (lf 720658413146783756) (lf 7047028805) (lf 7047028805)) (lf 974965) (lf 1026915281966759980))) (node (node (node (lf 7158066364012550996100) (lf 138547391594592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 138555109113976) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912791167120) (lf 1153018271562596372) (lf 114912791167120) (lf 114912791167120)) (lf 1139544861982818492)) (node (node (lf 918813498284261508) (lf 1035941170838618140) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93091568025196665124454420) (lf 1022399588314824718) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 53332689936415) (lf 990895282852692028) (lf 53332689936415) (lf 53332689936415)) (lf 3309863)) (node (node (lf 1253401) (lf 1144001175227203614) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 1022418282294476848) (lf 12819325087) (lf 12819325087)) (node (lf 1958125) (lf 1153049060304551992) (lf 1958125) (lf 1958125)) (lf 3187075)) (node (node (lf 10805821592) (lf 927853678659469364) (lf 10805821592) (lf 10805821592)) (node (lf 13893214411) (lf 7674674273965792755724) (lf 13893214411) (lf 13893214411)) (lf 8121131109) (lf 125353251864628))) (node (node (node (lf 1368199) (lf 1135033558995271782) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 113257214640206) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1761367) (lf 990879889018814486) (lf 1761367) (lf 1761367)) (lf 141304291885304)) (node (node (lf 7600842271574581174406) (lf 126451354222620) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1107989974287270054) (lf 1022420479438716948) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 843875) (lf 114359947477072) (lf 843875) (lf 843875)) (lf 3342661)) (node (node (lf 14564139161) (lf 11543511084) (lf 14564139161) (lf 14564139161)) (node (lf 11953940559313576148996) (lf 1022424880303865918) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693645) (lf 1153035866970128452) (lf 7315693645) (lf 7315693645)) (lf 94567060045852)) (node (node (lf 125905692598437) (lf 7600977394952135344186) (lf 125905692598437) (lf 125905692598437)) (node (lf 100344827885064449117683724) (lf 792721504877281294) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 8523800663) (lf 1144016568994218042))) (node (node (node (lf 1253521) (lf 94565516541980) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 1135033558256894048) (lf 97318524477583) (lf 97318524477583)) (node (lf 1108004270018969750) (lf 936836693758705690) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3178765)) (node (node (lf 11879587985) (lf 9371729702649489375262) (lf 11879587985) (lf 11879587985)) (node (lf 94905178115550791936065562) (lf 140752723329050) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1892455) (lf 1153024869706203172) (lf 1892455) (lf 1892455)) (lf 3211609)) (node (node (lf 33537050976269) (lf 11677859886) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393151171) (lf 140751447810128) (lf 118211393151171) (lf 118211393151171)) (lf 8523735143) (lf 86870479077406)) (node (node (lf 1384489) (lf 138552156323916) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 7674674275065304383502) (lf 1695823) (lf 1695823)) (lf 141303956299993) (lf 1026932874152804428)))) (node (node (node (node (lf 1335429) (lf 1026938371710943318) (lf 1335429) (lf 1335429)) (node (lf 15637881001) (lf 17046683744) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434573) (lf 738678309751390228) (lf 62127843434573) (lf 62127843434573)) (lf 2072701)) (node (node (lf 7453250302387237781643) (lf 917532) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318323159184) (lf 1022408384273760268) (lf 97318323159184) (lf 97318323159184)) (node (lf 1810525) (lf 846773497706807344) (lf 1810525) (lf 1810525)) (lf 3326231)) (node (node (lf 83572884127876) (lf 918821191845249054) (lf 83572884127876) (lf 83572884127876)) (node (lf 68723570745373) (lf 1022424878559035428) (lf 68723570745373) (lf 68723570745373)) (node (lf 1117020816129425608) (lf 8560172052492199690288) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375473)) (node (node (lf 105014166282391) (lf 12482723892) (lf 105014166282391) (lf 105014166282391)) (node (lf 13490512069) (lf 828750301762093068) (lf 13490512069) (lf 13490512069)) (lf 974899) (lf 1135001673023848492))) (node (node (node (lf 303109) (lf 139646433230855) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651620) (lf 9150512914241415659596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832836757) (lf 7674728321559367811092) (lf 14832836757) (lf 14832836757)) (lf 14093884496544902398014)) (node (node (lf 43433863553039) (lf 1144027563506122780) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819308711) (lf 1022413881966198798) (lf 12819308711) (lf 12819308711)) (node (lf 69825364418591) (lf 936853186835775550) (lf 69825364418591) (lf 69825364418591)) (lf 3391797)) (node (node (lf 3825410069) (lf 9298185920734395400222) (lf 3825410069) (lf 3825410069)) (node (lf 140200551866527) (lf 936845486160740400) (lf 140200551866527) (lf 140200551866527)) (node (lf 1958115) (lf 891816086621175868) (lf 1958115) (lf 1958115)) (lf 3416479)) (node (node (lf 2617548835) (lf 7516979252) (lf 2617548835) (lf 2617548835)) (node (lf 13893198019) (lf 8117504218126684389388) (lf 13893198019) (lf 13893198019)) (lf 7852564533) (lf 136347495333895))) (node (node (node (lf 335889) (lf 139647037456496) (lf 335889) (lf 335889)) (node (lf 26941189349415) (lf 1135020364117442638) (lf 26941189349415) (lf 26941189349415)) (node (lf 65427317923927) (lf 7674638250666331865110) (lf 65427317923927) (lf 65427317923927)) (lf 17249042680)) (node (node (lf 3288473615) (lf 136347495825436) (lf 3288473615) (lf 3288473615)) (node (lf 1107989973884518550) (lf 124805308399638) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1859747) (lf 118757993988184) (lf 1859747) (lf 1859747)) (lf 3293511)) (node (node (lf 10671579283) (lf 139649520484396) (lf 10671579283) (lf 10671579283)) (node (lf 13758963909) (lf 1022435875822960708) (lf 13758963909) (lf 13758963909)) (node (lf 7315497005) (lf 936857580453101638) (lf 7315497005) (lf 7315497005)) (lf 125353386082332)) (node (node (lf 1026915284114751620) (lf 927843785336537146) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510062301381) (lf 990879888481943566) (lf 121510062301381) (lf 121510062301381)) (lf 16712130775) (lf 14362386518))) (node (node (node (lf 1646745) (lf 927837185984806940) (lf 1646745) (lf 1646745)) (node (lf 8781442908838841073806) (lf 1144052852273938528) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526963769431) (lf 1153024869035114522) (lf 66526963769431) (lf 66526963769431)) (lf 3162383)) (node (node (lf 1543675923) (lf 86868935213086) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276699) (lf 124806919094328) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214782563297027211302) (lf 6936768496512700645414) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3318163)) (node (node (lf 10478020865789331144716) (lf 7600977388355065577518) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 7896134315035445444742) (lf 140752723837016) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449731119) (lf 86870344990750)) (node (node (lf 7046766631) (lf 126457662455886) (lf 7046766631) (lf 7046766631)) (node (lf 52232104501263) (lf 846754801579950094) (lf 52232104501263) (lf 52232104501263)) (lf 141303956283577) (lf 1135019265209892940)))) (node (node (node (node (lf 1335431) (lf 117656804786262) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 139653278580836) (lf 11745468587) (lf 11745468587)) (node (lf 62127843418129) (lf 855771900063236116) (lf 62127843418129) (lf 62127843418129)) (lf 14020088513050138345532)) (node (node (lf 81000833945388945089052676) (lf 927853678659469340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466531) (lf 1022424876948422668) (lf 1466531) (lf 1466531)) (node (lf 68725718491165) (lf 936849888300892216) (lf 68725718491165) (lf 68725718491165)) (lf 3391773)) (node (node (lf 10256777031044749778950) (lf 927828391100006430) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 138551150198956) (lf 140752723410980) (lf 138551150198956) (lf 138551150198956)) (node (lf 1117020816129196200) (lf 936845485825196080) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3482023)) (node (node (lf 105014031999119) (lf 14362001460) (lf 105014031999119) (lf 105014031999119)) (node (lf 14027399365) (lf 990879888347725836) (lf 14027399365) (lf 14027399365)) (lf 2007267) (lf 95663954444293))) (node (node (node (lf 1351813) (lf 125353251962980) (lf 1351813) (lf 1351813)) (node (lf 97318390243469) (lf 1144026463994642508) (lf 97318390243469) (lf 97318390243469)) (node (lf 16443482309) (lf 1153049057888632852) (lf 16443482309) (lf 16443482309)) (lf 141304358887615)) (node (node (lf 81605370723237347941498886) (lf 125351037239324) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16577405079) (lf 1022431474152505358) (lf 16577405079) (lf 16577405079)) (node (lf 53332690018385) (lf 936856485370658884) (lf 53332690018385) (lf 53332690018385)) (lf 3359035)) (node (node (lf 10805780631) (lf 1134993975838375966) (lf 10805780631) (lf 10805780631)) (node (lf 140200551768223) (lf 1022420481854636088) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859755) (lf 8560226102284798001212) (lf 1859755) (lf 1859755)) (lf 3539325)) (node (node (lf 12013854883) (lf 113262180548666) (lf 12013854883) (lf 12013854883)) (node (lf 1663115) (lf 720657313769357326) (lf 1663115) (lf 1663115)) (lf 16980549861) (lf 918836587625283642))) (node (node (node (lf 1187975) (lf 10603446300) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 1135024762163822678) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232641372183) (lf 1153024868766679062) (lf 52232641372183) (lf 52232641372183)) (lf 3514795)) (node (node (lf 5436219409) (lf 7527055295275178770462) (lf 5436219409) (lf 5436219409)) (node (lf 11511308765289616048152) (lf 1022424877619511318) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 107598678076773038304280612) (lf 140752253616220) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359055)) (node (node (lf 12550627467) (lf 963865983540690990) (lf 12550627467) (lf 12550627467)) (node (lf 47834058006599) (lf 1022431477910601798) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484301) (lf 8117540284307098763344) (lf 16980484301) (lf 16980484301)) (lf 86870478716958)) (node (node (lf 88859811084653856798556166) (lf 1135009369001033786) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 1153011674090078222) (lf 121509793800333) (lf 121509793800333)) (lf 2089207) (lf 1089648))) (node (node (node (lf 1006739467) (lf 125351036878876) (lf 1006739467) (lf 1006739467)) (node (lf 1450033) (lf 9372063007504822370404) (lf 1450033) (lf 1450033)) (node (lf 12691900407449987383320) (lf 747687708834709540) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3293455)) (node (node (lf 10403094675) (lf 837756399626174494) (lf 10403094675) (lf 10403094675)) (node (lf 846779546229620890) (lf 124807858618438) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9076870068535266394310) (lf 1153022670817132582) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490145)) (node (node (lf 52228882915351) (lf 927837187193028654) (lf 52228882915351) (lf 52228882915351)) (node (lf 8486466157489704943750) (lf 140753059471464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17114718415) (lf 1134993976576671774)) (node (node (lf 3825606697) (lf 139651802185806) (lf 3825606697) (lf 3825606697)) (node (lf 100949364644900102929432590) (lf 1153029266276384782) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 141303956185273) (lf 963883579015348302))))) (node (node (node (node (node (lf 155659) (lf 113258758275150) (lf 155659) (lf 155659)) (node (lf 12416524455) (lf 138552827412566) (lf 12416524455) (lf 12416524455)) (node (lf 936862535504150670) (lf 972855591146553358) (lf 936862535504150670) (lf 936862535504150670)) (lf 9445854497302812229816)) (node (node (lf 11476770955) (lf 12482723868) (lf 11476770955) (lf 11476770955)) (node (lf 91882494582086001678942224) (lf 9372081032898448162936) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16711884953) (lf 1044925284241702948) (lf 16711884953) (lf 16711884953)) (lf 3277077)) (node (node (lf 801725406134829203) (lf 125354929586206) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 68723570860085) (lf 15235022942) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454243941) (lf 1153022671488221232) (lf 62129454243941) (lf 62129454243941)) (lf 3424615)) (node (node (lf 52228882882575) (lf 1035923578652721198) (lf 52228882882575) (lf 52228882882575)) (node (lf 7047028807) (lf 7231790286609372577804) (lf 7047028807) (lf 7047028807)) (lf 13577312605488510992464) (lf 918828890909671468))) (node (node (node (lf 1335443) (lf 126452763508832) (lf 1335443) (lf 1335443)) (node (lf 12550758563) (lf 16643981424) (lf 12550758563) (lf 12550758563)) (node (lf 941365585509941392) (lf 1044923084413141012) (lf 941365585509941392) (lf 941365585509941392)) (lf 1153060609204256988)) (node (node (lf 112711552835723) (lf 963883575726948380) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538930286613) (lf 1044959917515800588) (lf 33538930286613) (lf 33538930286613)) (node (lf 69825498701911) (lf 882808891795603516) (lf 69825498701911) (lf 69825498701911)) (lf 3211559)) (node (node (lf 14429642899) (lf 9371909846634584522782) (lf 14429642899) (lf 14429642899)) (node (lf 69823216705567) (lf 1022431475763118118) (lf 69823216705567) (lf 69823216705567)) (node (lf 909355) (lf 140749300285488) (lf 909355) (lf 909355)) (lf 3408249)) (node (node (lf 855771900802154638) (lf 16643981364) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 15638143177) (lf 1153011673955860492) (lf 15638143177) (lf 15638143177)) (lf 135256306630834) (lf 112159112134708))) (node (node (node (lf 581639) (lf 126452763590758) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 963883577471844430) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 134155184308372) (lf 846764700942696470) (lf 134155184308372) (lf 134155184308372)) (lf 140204243271870)) (node (node (lf 6420178585566483398790) (lf 125351842578460) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16577454231) (lf 124805308383252) (lf 16577454231) (lf 16577454231)) (node (lf 1585320401457315920) (lf 1044943975939375174) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3547567)) (node (node (lf 14563877013) (lf 102266124582956) (lf 14563877013) (lf 14563877013)) (node (lf 1017924579749298371) (lf 103360737558588) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 8389533805) (lf 1153049060572987452) (lf 8389533805) (lf 8389533805)) (lf 3473791)) (node (node (lf 88255274378863047984037892) (lf 136351925076026) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 51132727140365) (lf 1153003977508569102) (lf 51132727140365) (lf 51132727140365)) (lf 8121147495) (lf 102263507779642))) (node (node (node (lf 1253509) (lf 1144001175226662940) (lf 1253509) (lf 1253509)) (node (lf 91277957943849737030778894) (lf 125351842578528) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 135254427492550) (lf 1153049058022850582) (lf 135254427492550) (lf 135254427492550)) (lf 3260681)) (node (node (lf 10805715085) (lf 8486285987109820284958) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550665770) (lf 1044959918186889238) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8707908163813707907236) (lf 8560081973902582349860) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178833)) (node (node (lf 33537051025421) (lf 113261375242286) (lf 33537051025421) (lf 33537051025421)) (node (lf 98531217821732469624815622) (lf 1022438075651555408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523751535) (lf 140751447769168) (lf 8523751535) (lf 8523751535)) (lf 963857190602063902)) (node (node (lf 15503515811) (lf 126457528238156) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132620) (lf 6936768483318561112078) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 66527500640313) (lf 927853682484691020)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656670437462) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 917600) (lf 15637749925) (lf 15637749925)) (node (lf 1071970524325265550) (lf 720658413683654676) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1024123)) (node (node (lf 13624270987) (lf 786460) (lf 13624270987) (lf 13624270987)) (node (lf 97318457409704) (lf 1022401787203895308) (lf 97318457409704) (lf 97318457409704)) (node (lf 1802394) (lf 91270203293734) (lf 1802394) (lf 1802394)) (lf 3227927)) (node (node (lf 10182836929063844724740) (lf 138549069316126) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661785629) (lf 1022413883442593828) (lf 33538661785629) (lf 33538661785629)) (node (lf 108807751488355205487591464) (lf 1153024870511509552) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3391851)) (node (node (lf 88521357615247) (lf 9371981913024715604014) (lf 88521357615247) (lf 88521357615247)) (node (lf 5973352521) (lf 7674521151578461880332) (lf 5973352521) (lf 5973352521)) (lf 958563) (lf 94566926385196))) (node (node (node (lf 1089541) (lf 138547525812320) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 139654620758136) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912656949392) (lf 7674674278363839266836) (lf 114912656949392) (lf 114912656949392)) (lf 2089087)) (node (node (lf 918828891447050372) (lf 113257214492700) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819308723) (lf 1022401787338113038) (lf 12819308723) (lf 12819308723)) (node (lf 69825498701855) (lf 103364831199292) (lf 69825498701855) (lf 69825498701855)) (lf 3522861)) (node (node (lf 1677910037) (lf 8486529181489698734110) (lf 1677910037) (lf 1677910037)) (node (lf 17114325179) (lf 1022420481317765168) (lf 17114325179) (lf 17114325179)) (node (lf 1941731) (lf 1153025970828460092) (lf 1941731) (lf 1941731)) (lf 3219847)) (node (node (lf 10805821584) (lf 112156629106740) (lf 10805821584) (lf 10805821584)) (node (lf 13758980291) (lf 7674692288364302270476) (lf 13758980291) (lf 13758980291)) (lf 8121131061) (lf 125351036878855))) (node (node (node (lf 1630343) (lf 1144040758115811430) (lf 1630343) (lf 1630343)) (node (lf 8707709974640019669132) (lf 1135020364117311566) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232775721043) (lf 87970997321750) (lf 52232775721043) (lf 52232775721043)) (lf 141304291885304)) (node (node (lf 7600842271574514024582) (lf 1117019159478976540) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1107989974287270038) (lf 1022424877485293588) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1876195) (lf 1044949473497514064) (lf 1876195) (lf 1876195)) (lf 3162439)) (node (node (lf 1269787) (lf 125355869110316) (lf 1269787) (lf 1269787)) (node (lf 11953940561512800755716) (lf 936853182742134846) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7315693613) (lf 1153042464039993412) (lf 7315693613) (lf 7315693613)) (lf 3489890311)) (node (node (lf 774711505958748292) (lf 918836585008037946) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 100344827939109294114947084) (lf 828750301896310798) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986798679) (lf 13691297868))) (node (node (node (lf 1384593) (lf 1144008871808172060) (lf 1384593) (lf 1384593)) (node (lf 105015240155279) (lf 1144040757645852768) (lf 105015240155279) (lf 105015240155279)) (node (lf 135254360244374) (lf 87971265757210) (lf 135254360244374) (lf 135254360244374)) (lf 3195149)) (node (node (lf 14027071633) (lf 837756396002246686) (lf 14027071633) (lf 14027071633)) (node (lf 105016045559987) (lf 124805576917028) (lf 105016045559987) (lf 105016045559987)) (node (lf 57731273252903) (lf 7674728330355460833316) (lf 57731273252903) (lf 57731273252903)) (lf 3227993)) (node (node (lf 51129237020685) (lf 136351119769646) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486173379) (lf 140752723771472) (lf 127007486173379) (lf 127007486173379)) (lf 7449927759) (lf 1026907585385365534)) (node (node (lf 2751782949) (lf 139651667968076) (lf 2751782949) (lf 2751782949)) (node (lf 52232238784583) (lf 1153022669206519822) (lf 52232238784583) (lf 52232238784583)) (lf 141303956299961) (lf 1035940073407561804)))) (node (node (node (node (lf 1597573) (lf 1035945570965700694) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 126459138850916) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192783) (lf 792721505279934484) (lf 62128917192783) (lf 62128917192783)) (lf 14020088513050675347548)) (node (node (lf 1155085) (lf 16643981340) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1022413881831981068) (lf 1466419) (lf 1466419)) (node (lf 68725987057741) (lf 936845490254381104) (lf 68725987057741) (lf 68725987057741)) (lf 3162395)) (node (node (lf 10256524826167014998022) (lf 918821192918990878) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 139100906021037) (lf 1022425978070679588) (lf 139100906021037) (lf 139100906021037)) (node (lf 1117020816129425576) (lf 1153029268558086192) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408241)) (node (node (lf 105014166282383) (lf 102261024309300) (lf 105014166282383) (lf 105014166282383)) (node (lf 14027399367) (lf 846764700271607820) (lf 14027399367) (lf 14027399367)) (lf 811059) (lf 11678031918))) (node (node (node (lf 565253) (lf 139647037456480) (lf 565253) (lf 565253)) (node (lf 103915728511147) (lf 9371873843126332932172) (lf 103915728511147) (lf 103915728511147)) (node (lf 16443449541) (lf 1153035863748902932) (lf 16443449541) (lf 16443449541)) (lf 14093884496544365527102)) (node (node (lf 43433863667727) (lf 117654187327516) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819308695) (lf 1022424877082640398) (lf 12819308695) (lf 12819308695)) (node (lf 69825364353055) (lf 104464342827070) (lf 69825364353055) (lf 69825364353055)) (lf 3211577)) (node (node (lf 5972893717) (lf 1035914783230836766) (lf 5972893717) (lf 5972893717)) (node (lf 12819226783) (lf 1022431476434206768) (lf 12819226783) (lf 12819226783)) (node (lf 1958091) (lf 1153030368875036732) (lf 1958091) (lf 1958091)) (lf 3441021)) (node (node (lf 11208532131) (lf 138546787385396) (lf 11208532131) (lf 11208532131)) (node (lf 1695947) (lf 1153035863212032012) (lf 1695947) (lf 1695947)) (lf 16980582645) (lf 139646903238708))) (node (node (node (lf 598033) (lf 1144050653720461432) (lf 598033) (lf 598033)) (node (lf 34637904994347) (lf 9372062995410194464846) (lf 34637904994347) (lf 34637904994347)) (node (lf 52232775720983) (lf 1153018271696814102) (lf 52232775720983) (lf 52232775720983)) (lf 3195139)) (node (node (lf 5435957263) (lf 1144052852273938460) (lf 5435957263) (lf 5435957263)) (node (lf 1515577) (lf 1022407285433204758) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 140751985180760) (lf 1876069) (lf 1876069)) (lf 3342663)) (node (node (lf 10671579275) (lf 1144008871808598060) (lf 10671579275) (lf 10671579275)) (node (lf 15369609413) (lf 124807723860036) (lf 15369609413) (lf 15369609413)) (node (lf 16980484325) (lf 1153035867104346182) (lf 16980484325) (lf 16980484325)) (lf 126452897726492)) (node (node (lf 1026915284316102788) (lf 963872581281824826) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912724033677) (lf 87970460450830) (lf 114912724033677) (lf 114912724033677)) (lf 2040055) (lf 14362402902))) (node (node (node (lf 1646761) (lf 426012) (lf 1646761) (lf 1646761)) (node (lf 8781505959783715651726) (lf 9298194966416557129828) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287348761) (lf 1153035864151556122) (lf 53332287348761) (lf 53332287348761)) (lf 3211535)) (node (node (lf 1812111379) (lf 1144001175226843166) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844221098) (lf 124807187529788) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 131407277777095) (lf 8560081975002093977638) (lf 131407277777095) (lf 131407277777095)) (lf 3375457)) (node (node (lf 1302559) (lf 918829987938271278) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 140752723869788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 17114718439) (lf 86870479208478)) (node (node (lf 3288670245) (lf 13825343566) (lf 3288670245) (lf 3288670245)) (node (lf 100949364644900102929465414) (lf 1153024868229808142) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 136905641238745) (lf 1144026464464650316)))) (node (node (node (node (lf 1597575) (lf 1144031962022789206) (lf 1597575) (lf 1597575)) (node (lf 12550774955) (lf 15435956326) (lf 12550774955) (lf 12550774955)) (node (lf 101553310987325458780586000) (lf 936836693356052500) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 114852565098911132447113276)) (node (node (lf 81000834017446539126980612) (lf 112156629106716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1466515) (lf 1022425976460066828) (lf 1466515) (lf 1466515)) (node (lf 1810637) (lf 990893083829436472) (lf 1810637) (lf 1810637)) (lf 3195173)) (node (node (lf 10256777031044682629126) (lf 927828392173748254) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16912982188) (lf 1022413883576811558) (lf 16912982188) (lf 16912982188)) (node (lf 1117020815994978472) (lf 8560226095687728234544) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3506545)) (node (node (lf 7010483411371519295630) (lf 786484) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14564270277) (lf 87970326233100) (lf 14564270277) (lf 14564270277)) (lf 2007219) (lf 95666572099630))) (node (node (node (lf 1613957) (lf 125351842578439) (lf 1613957) (lf 1613957)) (node (lf 103915728511117) (lf 9372062994310682837068) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832672917) (lf 720660612841160726) (lf 14832672917) (lf 14832672917)) (lf 140754603131118)) (node (node (lf 81605370723245044590043142) (lf 126450683084828) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12819259559) (lf 1022438071222370318) (lf 12819259559) (lf 12819259559)) (node (lf 53332555800657) (lf 1044942876427747396) (lf 53332555800657) (lf 53332555800657)) (lf 3391803)) (node (node (lf 12416393367) (lf 1144001175227334686) (lf 12416393367) (lf 12416393367)) (node (lf 1144019321196232862) (lf 1022424879901212728) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1663147) (lf 1153035866433257532) (lf 1663147) (lf 1663147)) (lf 3359103)) (node (node (lf 8338730055520019054755) (lf 117660227125306) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 1153002877996924942) (lf 1679437) (lf 1679437)) (lf 2072821) (lf 927843786880041018))) (node (node (node (lf 1253511) (lf 927828389891653660) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 1144031961552781398) (lf 34637904994319) (lf 34637904994319)) (node (lf 135804250415303) (lf 891795195900248086) (lf 135804250415303) (lf 135804250415303)) (lf 3383707)) (node (node (lf 9731956877) (lf 7600842271570151194654) (lf 9731956877) (lf 9731956877)) (node (lf 1405189058262794264) (lf 1022425977131155478) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 134705812644005) (lf 127554087092318) (lf 134705812644005) (lf 134705812644005)) (lf 3408207)) (node (node (lf 837756402512576650) (lf 95663954493486) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 56630687899719) (lf 1022435875957178438) (lf 56630687899719) (lf 56630687899719)) (node (lf 16980484269) (lf 972891875030270032) (lf 16980484269) (lf 16980484269)) (lf 918821194328277022)) (node (node (lf 10847144904496058220550) (lf 1144016568389992506) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960629901) (lf 6936723447322287325198) (lf 130306960629901) (lf 130306960629901)) (lf 16577781975) (lf 16912523388))) (node (node (node (lf 1812045835) (lf 126450682724380) (lf 1812045835) (lf 1812045835)) (node (lf 62125695688749) (lf 1135033558256975974) (lf 62125695688749) (lf 62125695688749)) (node (lf 14564384969) (lf 792723705108496420) (lf 14564384969) (lf 14564384969)) (lf 3326223)) (node (node (lf 12013707411) (lf 112160789856286) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 114359947518032) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076870068535266394278) (lf 7010609516003201613862) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795)) (node (node (lf 34636696870927) (lf 9371873826633658515502) (lf 34636696870927) (lf 34636696870927)) (node (lf 1646665) (lf 720654015100207116) (lf 1646665) (lf 1646665)) (lf 17114718383) (lf 1144001175697211422)) (node (node (lf 7046832169) (lf 14362083414) (lf 7046832169) (lf 7046832169)) (node (lf 114912858300559) (lf 891790797853736974) (lf 114912858300559) (lf 114912858300559)) (lf 141303956054201) (lf 113258623926350))))) (node (node (node (node (node (lf 286731) (lf 1144027563976278094) (lf 286731) (lf 286731)) (node (lf 15637749927) (lf 139652339056726) (lf 15637749927) (lf 15637749927)) (node (lf 8781587041621250719886) (lf 1153040261392826382) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 9187586568371679461560)) (node (node (lf 13624254603) (lf 13690830876) (lf 13624254603) (lf 13624254603)) (node (lf 11216124826914660876304) (lf 1022395190134030348) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1117012018962432152) (lf 828753601639153702) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3293461)) (node (node (lf 1220629) (lf 126454441230366) (lf 1220629) (lf 1220629)) (node (lf 33539064438813) (lf 127558583844968) (lf 33539064438813) (lf 33539064438813)) (node (lf 66527500755045) (lf 7010609521500759752752) (lf 66527500755045) (lf 66527500755045)) (lf 3457383)) (node (node (lf 52231030431767) (lf 95665028595758) (lf 52231030431767) (lf 52231030431767)) (node (lf 5436416069) (lf 7674512144379207122956) (lf 5436416069) (lf 5436416069)) (lf 13577312605488510992432) (lf 963864887183458348))) (node (node (node (lf 1597587) (lf 8926396512) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 16912449648) (lf 1417261) (lf 1417261)) (node (lf 941365585509941392) (lf 140748226986004) (lf 941365585509941392) (lf 941365585509941392)) (lf 1153060609204256956)) (node (node (lf 112711552868493) (lf 113256140750876) (lf 112711552868493) (lf 112711552868493)) (node (lf 31339638464533) (lf 140752723214348) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332690001951) (lf 936852087324147772) (lf 53332690001951) (lf 53332690001951)) (lf 3227943)) (node (node (lf 14429708439) (lf 1035914782559698974) (lf 14429708439) (lf 14429708439)) (node (lf 69823216607263) (lf 1044959919260631078) (lf 69823216607263) (lf 69823216607263)) (node (lf 614443) (lf 1153024871048380472) (lf 614443) (lf 614443)) (lf 3424633)) (node (node (lf 88521290481808) (lf 16912449588) (lf 88521290481808) (lf 88521290481808)) (node (lf 1663051) (lf 7674638245168773726220) (lf 1663051) (lf 1663051)) (lf 2007157) (lf 117656670355508))) (node (node (node (lf 1171591) (lf 126451354222599) (lf 1171591) (lf 1171591)) (node (lf 8707709976289488486564) (lf 9298122896727891165262) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134154915709076) (lf 855771900197453846) (lf 134154915709076) (lf 134154915709076)) (lf 141304359002361)) (node (node (lf 7600770206283894702214) (lf 1117018059967332380) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16577257623) (lf 1022407285298987028) (lf 16577257623) (lf 16577257623)) (node (lf 1585320401323098192) (lf 972891879459455056) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3195205)) (node (node (lf 12416458905) (lf 112161729380396) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 140750105632828) (lf 1613893) (lf 1613893)) (node (lf 7584194637) (lf 1153035866567475262) (lf 7584194637) (lf 7584194637)) (lf 3506559)) (node (node (lf 88255274414891845003001860) (lf 138550948364346) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 51132458639373) (lf 720660612304289806) (lf 51132458639373) (lf 51132458639373)) (lf 8121147479) (lf 102263641997370))) (node (node (node (lf 1384581) (lf 11543085084) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 1144039658134208608) (lf 97318524510351) (lf 97318524510351)) (node (lf 118761685827734) (lf 846764701211131930) (lf 118761685827734) (lf 118761685827734)) (lf 3293449)) (node (node (lf 11879456909) (lf 783713204097630238) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665754) (lf 124805308432410) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003056068993060733092) (lf 1153018272636338212) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3244369)) (node (node (lf 51129237069837) (lf 117659421818926) (lf 51129237069837) (lf 51129237069837)) (node (lf 98531217821735768226848774) (lf 124808529166416) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584211023) (lf 1153049061915164752) (lf 7584211023) (lf 7584211023)) (lf 963857190736281630)) (node (node (lf 15503581351) (lf 13691125836) (lf 15503581351) (lf 15503581351)) (node (lf 8707854107422429315212) (lf 7674638246268285353998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13872496543863466164312) (lf 963882479369502796)))) (node (node (node (node (lf 1138821) (lf 117654187327495) (lf 1138821) (lf 1138821)) (node (lf 12416589993) (lf 16643981408) (lf 12416589993) (lf 12416589993)) (node (lf 1712209) (lf 720660612706942996) (lf 1712209) (lf 1712209)) (lf 1040507)) (node (node (lf 11476885643) (lf 15301640220) (lf 11476885643) (lf 11476885643)) (node (lf 97318457409680) (lf 124805308317708) (lf 97318457409680) (lf 97318457409680)) (node (lf 14765605018) (lf 1044926383753330726) (lf 14765605018) (lf 14765605018)) (lf 3277079)) (node (node (lf 10182836931263069331460) (lf 139648580960286) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 68723570810925) (lf 1022418281489170468) (lf 68723570810925) (lf 68723570810925)) (node (lf 136904835916005) (lf 1153025970023153712) (lf 136904835916005) (lf 136904835916005)) (lf 3457387)) (node (node (lf 105014166282395) (lf 9372062977818008420398) (lf 105014166282395) (lf 105014166282395)) (node (lf 7047094345) (lf 720660612170072076) (lf 7047094345) (lf 7047094345)) (lf 958515) (lf 94565516541959))) (node (node (node (lf 106501) (lf 139646433230853) (lf 106501) (lf 106501)) (node (lf 33538393350157) (lf 139654889193596) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832836805) (lf 7674692292762348781588) (lf 14832836805) (lf 14832836805)) (lf 14093884496544902529118)) (node (node (lf 918828891648401540) (lf 1117005965339246620) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416606375) (lf 124805308334094) (lf 12416606375) (lf 12416606375)) (node (lf 69825364418639) (lf 1044938478381236284) (lf 69825364418639) (lf 69825364418639)) (lf 3457327)) (node (node (lf 3825410071) (lf 1026907583976079390) (lf 3825410071) (lf 3825410071)) (node (lf 105015911243935) (lf 1022424879364341808) (lf 105015911243935) (lf 105015911243935)) (node (lf 1941707) (lf 1153029269363392572) (lf 1941707) (lf 1941707)) (lf 3375485)) (node (node (lf 88521290481808) (lf 113256140750900) (lf 88521290481808) (lf 88521290481808)) (node (lf 1679563) (lf 1153024868095590412) (lf 1679563) (lf 1679563)) (lf 8389566565) (lf 8926396468))) (node (node (node (lf 139271) (lf 138547391594608) (lf 139271) (lf 139271)) (node (lf 8707709976289488437388) (lf 1144027563506270286) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106587207) (lf 1044923084547358742) (lf 48934106587207) (lf 48934106587207)) (lf 17249059068)) (node (node (lf 1187857) (lf 1135033558256893980) (lf 1187857) (lf 1187857)) (node (lf 1107986675349635222) (lf 936830092997951508) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1892579) (lf 140751448309840) (lf 1892579) (lf 1892579)) (lf 3211591)) (node (node (lf 32437673631771) (lf 11543642156) (lf 32437673631771) (lf 32437673631771)) (node (lf 13758931139) (lf 1022425980218163268) (lf 13758931139) (lf 13758931139)) (node (lf 8389501005) (lf 1153049061109858372) (lf 8389501005) (lf 8389501005)) (lf 1105948)) (node (node (lf 8412490009117514285188) (lf 918836586081779770) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912724082829) (lf 846764700405825550) (lf 114912724082829) (lf 114912724082829)) (lf 17114800375) (lf 13825515598))) (node (node (node (lf 1646737) (lf 95661001654300) (lf 1646737) (lf 1646737)) (node (lf 7010555477762724118670) (lf 138546787516512) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777753) (lf 140748227035162) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 14027202705) (lf 10603626526) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559963) (lf 124805711134758) (lf 105016045559963) (lf 105016045559963)) (node (lf 108203214782563847118798918) (lf 1153035864822644772) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277145)) (node (node (lf 51131384569877) (lf 138550143057966) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023044291) (lf 124809066037336) (lf 127008023044291) (lf 127008023044291)) (lf 8523735119) (lf 1035914784640122910)) (node (node (lf 3288670247) (lf 117661569302606) (lf 3288670247) (lf 3288670247)) (node (lf 44535523106831) (lf 7010609502809062080526) (lf 44535523106831) (lf 44535523106831)) (lf 136905775456473) (lf 112159112429644)))) (node (node (node (node (lf 1138823) (lf 1035945571099918422) (lf 1138823) (lf 1138823)) (node (lf 3959791659) (lf 15301738596) (lf 3959791659) (lf 3959791659)) (node (lf 62127843418185) (lf 828750302298963988) (lf 62127843418185) (lf 62127843418185)) (lf 14020088513050675347516)) (node (node (lf 42334217805837) (lf 16912449564) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 1022418279878557708) (lf 3959857203) (lf 3959857203)) (node (lf 53332555702301) (lf 140749300826160) (lf 53332555702301) (lf 53332555702301)) (lf 3244315)) (node (node (lf 84023517438318590189256710) (lf 9150503881753393463326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685099180) (lf 936838889090973732) (lf 12685099180) (lf 12685099180)) (node (lf 1049465172316979368) (lf 7674737344151785357360) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3441009)) (node (node (lf 87421577519247) (lf 13690830900) (lf 87421577519247) (lf 87421577519247)) (node (lf 14564270279) (lf 855771899526365196) (lf 14564270279) (lf 14564270279)) (lf 111830139851395718072385586) (lf 918829990421299246))) (node (node (node (lf 1155205) (lf 1035953267547095140) (lf 1155205) (lf 1155205)) (node (lf 103915460059301) (lf 112157703012428) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564237461) (lf 1153042460818767892) (lf 14564237461) (lf 14564237461)) (lf 115457101795695841518534718)) (node (node (lf 81604190059559036492267526) (lf 1117010363385823260) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16577454265) (lf 1022425976594284558) (lf 16577454265) (lf 16577454265)) (node (lf 53332690051161) (lf 140750240350270) (lf 53332690051161) (lf 53332690051161)) (lf 3277113)) (node (node (lf 5973155865) (lf 9150620975343705309214) (lf 5973155865) (lf 5973155865)) (node (lf 17114325167) (lf 1044959919931719728) (lf 17114325167) (lf 17114325167)) (node (lf 1958059) (lf 7969930291925018607676) (lf 1958059) (lf 1958059)) (lf 3473789)) (node (node (lf 11476967587) (lf 139646433230900) (lf 11476967587) (lf 11476967587)) (node (lf 13893197963) (lf 1153042460281896972) (lf 13893197963) (lf 13893197963)) (lf 16712114405) (lf 12483338298))) (node (node (node (lf 598057) (lf 1144052852743716988) (lf 598057) (lf 598057)) (node (lf 26941189349391) (lf 1035945568885276758) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426915254343) (lf 7674674279463350894614) (lf 65426915254343) (lf 65426915254343)) (lf 3326211)) (node (node (lf 3288473613) (lf 94568603549726) (lf 3288473613) (lf 3288473613)) (node (lf 66524279119913) (lf 1022408384944848918) (lf 66524279119913) (lf 66524279119913)) (node (lf 57731139018789) (lf 120957017243740) (lf 57731139018789) (lf 57731139018789)) (lf 3391821)) (node (node (lf 12550660251) (lf 11677368366) (lf 12550660251) (lf 12550660251)) (node (lf 8412634141899923931268) (lf 1044959921273897028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676941) (lf 972886377472131142) (lf 15906676941) (lf 15906676941)) (lf 138547525812252)) (node (node (lf 1368103) (lf 963872582355566650) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 1044923084010487822) (lf 121510062301325) (lf 121510062301325)) (lf 17114783975) (lf 1089632))) (node (node (node (lf 7379454317793767374980) (lf 112155286732828) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715618958) (lf 1135032458745348196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12691792317210438467608) (lf 1153042461221421082) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3244303)) (node (node (lf 1812127763) (lf 102265185058846) (lf 1812127763) (lf 1812127763)) (node (lf 855787295844221082) (lf 124807321747518) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 128108608413863) (lf 1153018272770555942) (lf 128108608413863) (lf 128108608413863)) (lf 3408225)) (node (node (lf 17044242358287) (lf 9371864819434403758126) (lf 17044242358287) (lf 17044242358287)) (node (lf 8486466154191170060422) (lf 127558583386206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16040911055) (lf 1116979577932939294)) (node (node (lf 3825541157) (lf 136353267253326) (lf 3825541157) (lf 3825541157)) (node (lf 100949364581849158054887438) (lf 7674701296663068655630) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 136905641238713) (lf 1144026464598868044)))) (node (node (node (node (lf 1204363) (lf 1144031962157006934) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 136354877866086) (lf 11745452195) (lf 11745452195)) (node (lf 101553901350691461164236816) (lf 972865490375082004) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 141304224719037)) (node (node (lf 81000834017453136196747268) (lf 1035940071326973980) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12550824099) (lf 1022431474018287628) (lf 12550824099) (lf 12550824099)) (node (lf 2072797) (lf 1044936279357980728) (lf 2072797) (lf 2072797)) (lf 3260709)) (node (node (lf 118207768879251) (lf 9371873817837565493278) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 1022424878693253158) (lf 1564735) (lf 1564735)) (node (lf 909421) (lf 1153035865627951152) (lf 909421) (lf 909421)) (lf 3359091)) (node (node (lf 720663361889681550) (lf 15301640244) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 15638012101) (lf 1044923083876270092) (lf 15638012101) (lf 15638012101)) (lf 2023651) (lf 1026916381478387758))) (node (node (node (lf 122887) (lf 1117018060839911524) (lf 122887) (lf 122887)) (node (lf 130304812916909) (lf 963883576398102606) (lf 130304812916909) (lf 130304812916909)) (node (lf 16443285653) (lf 7674539171474529533974) (lf 16443285653) (lf 16443285653)) (lf 1153061708850118846)) (node (node (lf 81605370723245044522893318) (lf 7516979228) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12819259543) (lf 124804099981326) (lf 12819259543) (lf 12819259543)) (node (lf 12986944728738600517712) (lf 936857584882286662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3473723)) (node (node (lf 14563877015) (lf 9372062969021915398174) (lf 14563877015) (lf 14563877015)) (node (lf 4765294659) (lf 936849884207251512) (lf 4765294659) (lf 4765294659)) (node (lf 1071986468854513834) (lf 1153040264479834172) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3383707)) (node (node (lf 1351717) (lf 12483035194) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 720658413281001486) (lf 42336231399437) (lf 42336231399437)) (lf 2007269) (lf 963872583899070522))) (node (node (node (lf 1384583) (lf 86867861291036) (lf 1384583) (lf 1384583)) (node (lf 25841409253391) (lf 8486529212276024311894) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441649815) (lf 8117504223624242528278) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 10805715087) (lf 7895990176750040891422) (lf 10805715087) (lf 10805715087)) (node (lf 16711622809) (lf 1022431474689376278) (lf 16711622809) (lf 16711622809)) (node (lf 128108474179749) (lf 17181179998) (lf 128108474179749) (lf 128108474179749)) (lf 3440975)) (node (node (lf 15944730714125) (lf 1026916379263402030) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 124807858077766) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906480301) (lf 1153040265822011472) (lf 15906480301) (lf 15906480301)) (lf 918821194462494750)) (node (node (lf 10847144907794660253702) (lf 113263388508236) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 8707854109071898132676) (lf 7305658328797149446158) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2023655) (lf 17046741118))) (node (node (node (lf 1812062219) (lf 7516618780) (lf 1812062219) (lf 1812062219)) (node (lf 62125695672361) (lf 9298276032309361573990) (lf 62125695672361) (lf 62125695672361)) (node (lf 16711885015) (lf 828752502127525924) (lf 16711885015) (lf 16711885015)) (lf 3178773)) (node (node (lf 10403111059) (lf 113260301500446) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 124808529707088) (lf 1548349) (lf 1548349)) (node (lf 9076843046387410583718) (lf 846767995719483430) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424613)) (node (node (lf 52228882915343) (lf 963865984212058158) (lf 52228882915343) (lf 52228882915343)) (node (lf 4899528773) (lf 7674485122781442850828) (lf 4899528773) (lf 4899528773)) (lf 16040714415) (lf 1144001175831429150)) (node (node (lf 7046897705) (lf 126458199326806) (lf 7046897705) (lf 7046897705)) (node (lf 114912858267791) (lf 1153030365788028942) (lf 114912858267791) (lf 114912858267791)) (lf 136904835801273) (lf 113258758144078))))) (node (node (node (node (node (lf 548875) (lf 1144027564110495822) (lf 548875) (lf 548875)) (node (lf 11879653541) (lf 15301640288) (lf 11879653541) (lf 11879653541)) (node (lf 1071971074416656526) (lf 140747018584078) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 9445854497302006923448)) (node (node (lf 10403045515) (lf 13825064988) (lf 10403045515) (lf 10403045515)) (node (lf 97318524526761) (lf 1022398488668962828) (lf 97318524526761) (lf 97318524526761)) (node (lf 14832722075) (lf 846768000148668454) (lf 14832722075) (lf 14832722075)) (lf 3162391)) (node (node (lf 83417800140907063963435012) (lf 10604118046) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860077) (lf 17181728928) (lf 68723570860077) (lf 68723570860077)) (node (lf 66528037642343) (lf 846773493277622320) (lf 66528037642343) (lf 66528037642343)) (lf 3309929)) (node (node (lf 52231030431759) (lf 1135002771931267118) (lf 52231030431759) (lf 52231030431759)) (node (lf 5973286981) (lf 1153002877862707212) (lf 5973286981) (lf 5973286981)) (lf 13577312605488510795824) (lf 94566926254124))) (node (node (node (lf 1597603) (lf 9060614240) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 17046683760) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912791199888) (lf 7674638249566820237332) (lf 114912791199888) (lf 114912791199888)) (lf 1153060609204125884)) (node (node (lf 774698310208405636) (lf 1026933971449659420) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661720085) (lf 1022398488803180558) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825498701903) (lf 972880884343177276) (lf 69825498701903) (lf 69825498701903)) (lf 3260711)) (node (node (lf 7895918115861830975622) (lf 86868935573534) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325103) (lf 140752723427366) (lf 12819325103) (lf 12819325103)) (node (lf 109412288176133264657432618) (lf 1153035866164822072) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3449251)) (node (node (lf 88521290481808) (lf 17046683700) (lf 88521290481808) (lf 88521290481808)) (node (lf 5302231115) (lf 1153018271025725452) (lf 5302231115) (lf 5302231115)) (lf 8389599349) (lf 9060483124))) (node (node (node (lf 1237127) (lf 126452897808486) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 9371909873022863589454) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134155184144532) (lf 936836693490270230) (lf 134155184144532) (lf 134155184144532)) (lf 141304291885304)) (node (node (lf 7600842263877932630150) (lf 1144039658134208540) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 855785096216887446) (lf 1022418280415428628) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 827491) (lf 990906277968969808) (lf 827491) (lf 827491)) (lf 3293509)) (node (node (lf 14563942553) (lf 113261241024556) (lf 14563942553) (lf 14563942553)) (node (lf 11953832472922519257092) (lf 140752723607612) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8389501029) (lf 1153049060707205182) (lf 8389501029) (lf 8389501029)) (lf 8926265351)) (node (node (lf 125905692565667) (lf 139650460008506) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939109294114947140) (lf 747685508603494414) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523800679) (lf 1135009369739460666))) (node (node (node (lf 1646725) (lf 1035922479140667420) (lf 1646725) (lf 1646725)) (node (lf 105015240155303) (lf 126451354222688) (lf 105015240155303) (lf 105015240155303)) (node (lf 135254427492502) (lf 855771900465889306) (lf 135254427492502) (lf 135254427492502)) (lf 3326217)) (node (node (lf 14026940557) (lf 9297942726354516951070) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550600218) (lf 1022424877887946778) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003074083391570215076) (lf 8560118002699601379364) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178841)) (node (node (lf 51131384569883) (lf 11677728814) (lf 51131384569883) (lf 51131384569883)) (node (lf 118211393167559) (lf 1044959922079203408) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584210991) (lf 140753058463838) (lf 7584210991) (lf 7584210991)) (lf 86870344859678)) (node (node (lf 8486285992611741450374) (lf 136353133035596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707854109071898083468) (lf 1153018271159943182) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13872496543863466164280) (lf 112159112298572)))) (node (node (node (node (lf 1204357) (lf 117656804655190) (lf 1204357) (lf 1204357)) (node (lf 15637815465) (lf 16912449632) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412365) (lf 1153006176934510612) (lf 53331750412365) (lf 53331750412365)) (lf 1007675)) (node (node (lf 13624369291) (lf 15435874332) (lf 13624369291) (lf 13624369291)) (node (lf 97318457376912) (lf 1022407284762116108) (lf 97318457376912) (lf 97318457376912)) (node (lf 1654938) (lf 828759099197292592) (lf 1654938) (lf 1654938)) (lf 3293463)) (node (node (lf 10268876947) (lf 7600977379558972555294) (lf 10268876947) (lf 10268876947)) (node (lf 68723570810909) (lf 1022420480512458788) (lf 68723570810909) (lf 68723570810909)) (node (lf 128108608659657) (lf 7674728336952530599984) (lf 128108608659657) (lf 128108608659657)) (lf 3285391)) (node (node (lf 88521357582479) (lf 9372080992216517935150) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047159881) (lf 792721504743063564) (lf 7047159881) (lf 7047159881)) (lf 974947) (lf 1116987274514333740))) (node (node (node (lf 172037) (lf 139646903238752) (lf 172037) (lf 172037)) (node (lf 33538124849165) (lf 8412643151291691417676) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443482329) (lf 1153024868632461332) (lf 16443482329) (lf 16443482329)) (lf 14093884496544902529086)) (node (node (lf 1171471) (lf 1135020364117164060) (lf 1171471) (lf 1171471)) (node (lf 12416606359) (lf 1022408384407977998) (lf 12416606359) (lf 12416606359)) (node (lf 52232641437727) (lf 140750106132540) (lf 52232641437727) (lf 52232641437727)) (lf 3309873)) (node (node (lf 5972893719) (lf 9150611968144450551838) (lf 5972893719) (lf 5972893719)) (node (lf 140200551866543) (lf 1022425978875985968) (lf 140200551866543) (lf 140200551866543)) (node (lf 1941675) (lf 7674737350748855124028) (lf 1941675) (lf 1941675)) (lf 3391869)) (node (node (lf 10805772432) (lf 1026938369496236084) (lf 10805772432) (lf 10805772432)) (node (lf 13758980235) (lf 1153029266142167052) (lf 13758980235) (lf 13758980235)) (lf 8389566517) (lf 136348368306228))) (node (node (node (lf 204817) (lf 139646903238768) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 9371981930616901648462) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 140748227002390) (lf 52232775721031) (lf 52232775721031)) (lf 17249059064)) (node (node (lf 1140973581) (lf 1144040757645852700) (lf 1140973581) (lf 1140973581)) (node (lf 1107989974287171734) (lf 1044959918052671508) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1859779) (lf 990910676015480920) (lf 1859779) (lf 1859779)) (lf 3260743)) (node (node (lf 10404098780955983101962) (lf 138550008840236) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 15369543875) (lf 1022431477776384068) (lf 15369543875) (lf 15369543875)) (node (lf 8389500973) (lf 8117504250012521594950) (lf 8389500973) (lf 8389500973)) (lf 113258757996572)) (node (node (lf 1026913085091496068) (lf 927843784262795322) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121509793849485) (lf 936836692953399310) (lf 121509793849485) (lf 121509793849485)) (lf 16712130791) (lf 13825531982))) (node (node (node (lf 1384601) (lf 11677319196) (lf 1384601) (lf 1384601)) (node (lf 8781505959783715651750) (lf 139646433362016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348809) (lf 1153018271965249562) (lf 53332287348809) (lf 53332287348809)) (lf 3260685)) (node (node (lf 1204243) (lf 918821190502875166) (lf 1204243) (lf 1204243)) (node (lf 103916399648923) (lf 124806382223408) (lf 103916399648923) (lf 103916399648923)) (node (lf 108203214782563847118798886) (lf 6789194543922755797030) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342681)) (node (node (lf 51131384569869) (lf 139649654702126) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023109831) (lf 1044959922616074328) (lf 127008023109831) (lf 127008023109831)) (lf 8523735087) (lf 1035914784774340638)) (node (node (lf 3825541159) (lf 13825212494) (lf 3825541159) (lf 3825541159)) (node (lf 52232238784527) (lf 7674692289463813898254) (lf 52232238784527) (lf 52232238784527)) (lf 141303956283609) (lf 1117004866700378188)))) (node (node (node (node (lf 1204359) (lf 117656670568534) (lf 1204359) (lf 1204359)) (node (lf 3959808043) (lf 136354743648356) (lf 3959808043) (lf 3959808043)) (node (lf 62128917192781) (lf 846764700808478740) (lf 62128917192781) (lf 62128917192781)) (lf 14020088513050675216444)) (node (node (lf 80999653353768227677749252) (lf 17046683676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1532083) (lf 1022421578413490188) (lf 1532083) (lf 1532083)) (node (lf 68725987057693) (lf 846777895753318456) (lf 68725987057693) (lf 68725987057693)) (lf 3277083)) (node (node (lf 10256777027746147745798) (lf 7896134291938117009438) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 16912982202) (lf 1044959919126413348) (lf 16912982202) (lf 16912982202)) (node (lf 9150634525732254580904) (lf 1153030368069730352) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457393)) (node (node (lf 105014032031887) (lf 13825065012) (lf 105014032031887) (lf 105014032031887)) (node (lf 15638012103) (lf 936836692819181580) (lf 15638012103) (lf 15638012103)) (lf 2023669) (lf 963865986829303854))) (node (node (node (lf 1220741) (lf 1035953267681312868) (lf 1220741) (lf 1220741)) (node (lf 103915728511141) (lf 1135019264605683788) (lf 103915728511141) (lf 103915728511141)) (node (lf 16443449493) (lf 140747421237268) (lf 16443449493) (lf 16443449493)) (lf 141304358953151)) (node (node (lf 81605370651179753903570950) (lf 1144031961552699420) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12416508055) (lf 936826794463068174) (lf 12416508055) (lf 12416508055)) (node (lf 53332690051153) (lf 891820489096872004) (lf 53332690051153) (lf 53332690051153)) (lf 3309881)) (node (node (lf 10268893333) (lf 1116979577060458526) (lf 10268893333) (lf 10268893333)) (node (lf 17114325151) (lf 140752723509296) (lf 17114325151) (lf 17114325151)) (node (lf 1859787) (lf 936852082894962748) (lf 1859787) (lf 1859787)) (lf 3506557)) (node (node (lf 12013838499) (lf 112162668904506) (lf 12013838499) (lf 12013838499)) (node (lf 1663171) (lf 1153049057351761932) (lf 1663171) (lf 1663171)) (lf 2040053) (lf 918836587491065914))) (node (node (node (lf 79791760605869320014184452) (lf 1144052852877934716) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 117655261151318) (lf 34637904994343) (lf 34637904994343)) (node (lf 48934106488855) (lf 7674692293861860409366) (lf 48934106488855) (lf 48934106488855)) (lf 3416479)) (node (node (lf 5435957261) (lf 95668115193886) (lf 5435957261) (lf 5435957261)) (node (lf 1405154423310975000) (lf 1022413882503069718) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 107598678076773038304280644) (lf 1044956070567280732) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457357)) (node (node (lf 12550627475) (lf 918829986595897390) (lf 12550627475) (lf 12550627475)) (node (lf 1630279) (lf 140752723673156) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 140750776680518) (lf 15906676909) (lf 15906676909)) (lf 139647037456412)) (node (node (lf 10846892702916925472774) (lf 102262098362426) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130306155323533) (lf 140748226936846) (lf 130306155323533) (lf 130306155323533)) (lf 17114783959) (lf 15301910628))) (node (node (node (lf 1138699) (lf 6442876956) (lf 1138699) (lf 1138699)) (node (lf 8781505959233624260750) (lf 9298276031209849946212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12691900403601495359512) (lf 1153049058291286042) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3260687)) (node (node (lf 10134659219) (lf 8412553054010376405022) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844155546) (lf 124807724400708) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 135805189808295) (lf 8560118003799113007142) (lf 135805189808295) (lf 135805189808295)) (lf 3473761)) (node (node (lf 34636696870935) (lf 7896134300734210031662) (lf 34636696870935) (lf 34636696870935)) (node (lf 8486466157489772093574) (lf 17181728862) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16040911023) (lf 1134993976442454046)) (node (node (lf 7046766629) (lf 138552290541646) (lf 7046766629) (lf 7046766629)) (node (lf 100949364644900102929465358) (lf 7674728318260832927758) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 141303956185305) (lf 963883578881130574)))) (node (node (node (node (lf 1335435) (lf 125353251864672) (lf 1335435) (lf 1335435)) (node (lf 12550791339) (lf 138553901154406) (lf 12550791339) (lf 12550791339)) (node (lf 114912858316945) (lf 990879888884596756) (lf 114912858316945) (lf 114912858316945)) (lf 141304224653533)) (node (node (lf 81000834017453136398098436) (lf 112157702848540) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12550824083) (lf 1022435872064864268) (lf 12550824083) (lf 12550824083)) (node (lf 16980353229) (lf 140749837697080) (lf 16980353229) (lf 16980353229)) (lf 3309861)) (node (node (lf 10671546515) (lf 963857188119035934) (lf 10671546515) (lf 10671546515)) (node (lf 34638576082975) (lf 1022425978204897318) (lf 34638576082975) (lf 34638576082975)) (node (lf 893003) (lf 1153040263674527792) (lf 893003) (lf 893003)) (lf 3424627)) (node (node (lf 855771900802187414) (lf 15435874356) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14564335817) (lf 140748226920460) (lf 14564335817) (lf 14564335817)) (lf 2023603) (lf 95666572230702))) (node (node (node (lf 188423) (lf 1117018059967332359) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 8412679181188222074958) (lf 103915460010125) (lf 103915460010125)) (node (lf 134155184308420) (lf 738678309885607958) (lf 134155184308420) (lf 134155184308420)) (lf 140754603131070)) (node (node (lf 113810124955787) (lf 139646433230876) (lf 113810124955787) (lf 113810124955787)) (node (lf 12013854871) (lf 1044959917650018318) (lf 12013854871) (lf 12013854871)) (node (lf 1585320401457348696) (lf 990900780410830918) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522875)) (node (node (lf 10805780629) (lf 95669054717996) (lf 10805780629) (lf 10805780629)) (node (lf 13356277955) (lf 1022424880169648188) (lf 13356277955) (lf 13356277955)) (node (lf 1941613) (lf 1153042463503122492) (lf 1941613) (lf 1941613)) (lf 3408255)) (node (node (lf 55528894341157) (lf 126456320278586) (lf 55528894341157) (lf 55528894341157)) (node (lf 51132727140421) (lf 6124994650483552600078) (lf 51132727140421) (lf 51132727140421)) (lf 2023543) (lf 102263641866298))) (node (node (node (lf 1646727) (lf 1026907583170199580) (lf 1646727) (lf 1646727)) (node (lf 34637770743823) (lf 1144031961552912470) (lf 34637770743823) (lf 34637770743823)) (node (lf 135804250415255) (lf 936831192174034966) (lf 135804250415255) (lf 135804250415255)) (lf 3211529)) (node (node (lf 11879456911) (lf 783713203023888414) (lf 11879456911) (lf 11879456911)) (node (lf 136351858360472) (lf 1022435872735952918) (lf 136351858360472) (lf 136351858360472)) (node (lf 9003074085041039229124) (lf 140753058922600) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3457359)) (node (node (lf 33537051025429) (lf 102266258800686) (lf 33537051025429) (lf 33537051025429)) (node (lf 98530627489893313900199942) (lf 1044959921408114758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1957999) (lf 990906273539784784) (lf 1957999) (lf 1957999)) (lf 927828393583034398)) (node (node (lf 11745419427) (lf 117661435084876) (lf 11745419427) (lf 11745419427)) (node (lf 8117504253868195217548) (lf 7674593210272011567118) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023639) (lf 17046757502))) (node (node (node (lf 9597722763) (lf 138546787024924) (lf 9597722763) (lf 9597722763)) (node (lf 62125695672337) (lf 9372063008604333998182) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564384921) (lf 846766900637040676) (lf 14564384921) (lf 14564384921)) (lf 3195157)) (node (node (lf 12013723795) (lf 117658348077086) (lf 12013723795) (lf 12013723795)) (node (lf 33539064504365) (lf 124809066578008) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076870067985174806694) (lf 1153024869840420902) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)) (node (node (lf 52231030431771) (lf 9371909855430677545006) (lf 52231030431771) (lf 52231030431771)) (node (lf 5436416071) (lf 720657313635139596) (lf 5436416071) (lf 5436416071)) (lf 1144045712428351662) (lf 94566925893676)) (node (node (lf 11342766245) (lf 14362214486) (lf 11342766245) (lf 11342766245)) (node (lf 131405666967695) (lf 8117504219226196017166) (lf 131405666967695) (lf 131405666967695)) (lf 9445854497302812360920) (lf 1035941173053407310))))))
set_option maxRecDepth 524288 in
private def p23304 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8446d54db1810236c20f3c04903cd0dd6025837486f3012c1bc437380960dca1b8c04b06e10dde02583769adf012c6b741cd80720732055c035015502a601a80a8837713440dd4343899e0d0a088c0370221031e02280c68197011406544ff899a13fa093c047024d032602280c88187011406140c5808a0312056c0350159138626584e089cb132c27244fd899a13f227dc4cd09f513e626684f8839700e40e541d38072074a0e7c039039d074601c81d086ab00ec1aa4d858c163612271c4cb09c5139e26584e687f701141fd4e438072390a703c0491c0d2e8e116822917453aae045853c9d5328944b6827b129d3a9e1ba84cf0b453a962d181031d4714e429b80911bf53a862b484ee87f703841fd8e9c9d3f16642ce85fe9d3b022c06242318a9606fc1184e9b8096119274cc3a7081e0fda74bce97094e128c5224e97949612b452c4e958ba216dc23e86028c13174423346078c0e165c3044e93828e06ba721c05d0032073a32dc60b0cb51316262872f9c861cba39dc60b0e753a462d685470c2b182c30a4e8f99d230bc1528d249d1b12442234e8b95862a34744c15d15c9185e30586169af7085c6bd4e87984a05745cf4233846614f26e9cc25173e0574636473b8c2a374c39d46df8e321b7a742cb9302ba319235cc5b70c01196e32d86b89d07174c14b8e818b6e168a73fce7f052e0c5a73fc5d30b4539f615585a29cf713545bc4e7983d62c92734ce6900ad1c0e02b8e69013d1b7638187270db939de23e84628dff1c6437f4e758ad213b2330c7210cc2015a739c8d7064223d272dc0571cb60702738c6fd0e4e1cca133c26703cd39be37386878e521a1a736c35d13c539860a28e609cd7115c3fc46e98dd219fe395867e9cd319ac32f4e6781e20452732c04700920b42731c5b10e3f1c9c38f85948d631cc435846eb8e421baa338c7290ce119ae395866a9cc303a403a4e5f808e01241664e5d81d601d2410c81f104201d272dc69b0cbd198e02b86630dd939660a281ae9caf038403a4e55829201d2729c47d08cd394616882c901fa04ec093429f853e0a741d54e0b8af6382a727c49d1bb1393607481ac8df7352426a8cec8dc31bec37046bf8d861afa382c7190e091cee39d86b90c5f1834317859105c5392e6cf872c9c93161413c826e9c8f0cdc6b64e4580e60a42721c7310de91b6639e86d89c83171c2b4862c9c7f037c0624e3d8a6e123271dc35d09d938e61ce80749c6f0eb424d848c8d271ca43494e358cc6015a719c53b091938c60aa82f48d6f1bc435b470d8ac618b2293c70d0a4d38be2eb863a9c5b14ec2474e2b85f6380614e829f1c02123a714c3ad0911195e32b872e9c4f10442c3465b8cb61cb430a4e25843e14f2711c0c1080d378610d8de09c43156c6b846338c1a18ca70fc06d00e2069a70ec6f50981386e1b781aa9c3315b431946f983523372213c4270db1196632c86f89bcb0ed4194853b1bc937e61948df89c2f16ec2214de1852e378217ac29706520bd270ac5df08d50a3629a8e1285170a34035828a9c270cac6b643b582aa123a1d8c3b5076200a2708c60d0c26379c707c60d0b8e15a431744f1899213c2706c4cd0aea0dbc2ed84fe9c170cbc31e4e09866a18f2703c4cd09a2079a384c65b0e12149a702c61b0a4e1cb439e87089c030ee47004e03811e055c700c3b700510eae1d783ab005137fe189855b048937f66f187409bf7133c26880289bf30a5c17d4df78b9212b431646d78e321b5a6fac5851be71cbc39887129be335cc3884dc18aba37026f7c5631bdb18343174deb899616e42a984e09bd3132c2ab8dc09bcf374c39d4de5852e37526f1c7270e051c2e38585269bc30ca41794ddf8a4214942c3825507ed37762ef812508d5376e2998d6a8c5b18343164dd98b76188a6ebc14905bd37560aa82fa9ba71cf439646ad8e321ab216dc2db00ae1ad4331c70f0cc5374614d85a29b9f0cfc1b94dcd807207fc0d981ce9b9703a40d740a7806a08ec0534dc981f6168a6e3c5df024d371601b829b022106ae2ee81aa9b870e3c1c58cca998700dc0a080749977370c65d8385199532de65b8cc306fa32ea65bc383071232da6e1c38d071232e26e0c21b0a7931e663c8c8d03d6320a63cc1f103ee31e263dc1fb03ee31ea6dfc049040601d26dec0f9028204426ddc2190aba0eb429e4db980960e5c03a4db799be16046664db584760a426d9c4cd0baa168a6d8c23f1b5136be07c81109b5b038c0d24dab874217e428c4da9806a029a34dc72b0d35369e0a281ac8d971ca43654da5874201d26d1c57d081536860a881530051367e39e86b89b3b363425e44278e7a1bca210c42100da109a6cdc40f074e0f2a6ccc3690051365e1d98d6a9b2b103c2604d938c1a0c842b782170c6635f41734d91824a119a26fc4cb09bd363e2ef85a29b1b35cc3794d8b852e168a6c4c3b30911361e265835309cd36162d7854f061a18526c1c29705e53606310864c9aff183431886330b12147430a4d7d8e7e1aee39886ba9af70a541714d79852e087c1794d77881e12f2371c6710e521b8a6bac3b3091d1c2e398870a9ae71cf439d4d718b7618a20d5c4cd0aee079427f41a9835201a40d54d6f86820de26b6c5d90c8535ae24e84889ad312841d3835d07e5144e034806f0521144628880730a25) (q (ReplayFast.packedGroup 6 0x1b1a7dec4eb03b13eee2ab84e09f731a1c332811303ae05cc12780c29f6f008c00f818902b53ed61d0842a9f6719ac333809b0696089426981d288131b143484403880610227d8c5730c850a0e32f86a905053ebe704828e9f5b14647d5c06f09093ea62ec83370c7d3e9e076842a9f4b01a42424fa387aa10aa7d0c0e708513c9e0378f269f3f044c00481d69f3b38241454f9b8bb218fa7ccc1471f1e3e5e03681ae8c8315ec19c86409f2b14a429983e29f2712e468e4f918bb21caa789c55d1e253e3e0a384849f1b01c40d74f8b99ba333425b8cd89f13038c7494f87866e06a26fac5431be90f362ee857703ca13ea167c3cd07ae14f2163c2cf0b3e0b1a7c2c13301e2115c08b44338866168a7c1c1010b453e0607881089eff0424799870e9efb06dc0e74f7b836e168a26dc4db039d3de626e851a9eef041c00180969eeb01ac28a42b985720abc2d14f73857e168a7b8c4dd039d3dbe079815d02113db604080a89ed701e405b80991ed319ac3394f6780d2108a7b2c29b00513d4e03c80b88d7b3d4c33a469581ea053c08a868b0d29031603f80db018918be2d0859d0599164e30785930a4e1af43a1862e8b27163c2c98f639bda3d866be82e29b33119c23181211b313d7e10381ce9beb37d43094f5d841207327adc0e91b4d38e601d8e389eb31bbc2f345918b220b8a7abc0d119253d5603e80b69793034c5e44f538d16044a7a8c1ed03b93d3e2ee84fe9e9b2c1457684eb15f13d2e2e38e0f1bfa1c1a393c3910e4d3d260d881c09e8f08e40e64f45860a21ca7a1cf4305fe0c044324f4392860c2c4414f41861e219279fc2971b1d3cf62cd82f89e77379c30c4f25852e3c9279cc5d31d0135a66b482729e6f038c0564f358aea078c27f4f338cfe1a22798c0db01593cbe2b786349e5b086c18d4f2b83ee38d2794c66f0d053c9e034828e9e4b0c9c10f82fa8c4b156c18986249e4707941684f2181fa049a4e6c9d1081e273231ec5d9065618f278fc32313813c362e08f0c9e3b15d42ed836f09f116c61d1851a837f06fc2d884d89e330c9478c4f1b86061c5a78cc56f0c6538262ec857b1c111c7e2e1871e9e2f0a640f34f15843209ca789c2190a793c462bd832f0c853c3e17785a29e1b184c6f386309dc315d47704f038b5e153c7814a358a9a28d2785c5cd0c7d3c2603f80289e0f153c3094f058b9e13fa766c5af1d993c0e186861a9e030c3c2d786168b2b16543964eff8cc219d277ec5a71d413bee29d82489df301ac03781a69def01b41aa4ef5869a10fa779c36b00513bc6034842a9ddf05341724241848214f2776c4ab1b293bae33f865c9dd3363425f4ee784360bca772c5470b5a184a771c08901953b861b784008deb35ac2968e4e8c7717542b9863a8a3b1bd437986571ae6184c28e862c9dbf14041ab84f89dbb11b42f24edb9bce185276cc2931d013b5e2bb84f89dab06dc0e54ed381c209ca768c33f06e1398624d8ebb1cc20d4c1d184850286111a6efc4931d42103c6ef87369d9f185472582e49b8f03f46e34ecd861e186a360c3470d82015a765c5530b72188a75bc5531d6d3b2604380c29d8f16dc24086029d8b195c3914db5874e36d2761c2110a293b060a081109d7f021c0654e618aaa398275ecdc902213aee24d8353087d3ae62de84de9d6f16e426f4eb5810e38fa759c08701893ac607e815a9d5f173431d4ead875a126c2444ea1892639d62a686129ccf15542de8e6186a6137a38ec40f0e3939462bc8e2e9c77156424f86229c0b03ac0d34ddf8cb212f26dac60b042e0c247024d7b841e1452142c65f0d520a126b4c0dd00e91cf610785188e631734395c5790c751ca606f80c8880714cc2014727867e0dd2381c02d0e051c962b88dde8e43399472845cb8b9638ea38ec56b1ad11c662648ea08e2f183c6bd470f807e399a383c4c91ce9099e02482668e03083473046fd81ca36d2173c60f05cd135e26384d6820f00bc08344ed899213b20e1c0310385071601881c4838300c40e0434780660d1a1a4c0330691026e016809a813b00b404e4097805a025a04cc02d0131027e016809e822f00fc08b4115807e045208dc03f0235046601f8118822700fc089410b805e042a05ac03d016902e601e80b8816f00f405b40bd807a02f205dc03d0175076602081d883b701040ed41d78082075a086c02f02190d2e019834a83bb01040ee4109805e04221b0c04306c10d8e021836286bf010c1af436580860d92318c60d0c6113be26484ee8d331cc434c46d58e621b522cac73d0b291b3e39e87008d4f1c3c353469d8e1e1a72337c70f0cdd19de38786768d871c3c36746a58e421a92345c7210d151a0639086808d571b0c35545278e32149a378c7190e2d1bbe39387248d931c9c37e46c18d821b22369c6c10ddd1b1636086d28d5f1bc438346a98de21aba350c6f10d511a7e378869e8ca71cac32946678e561b12332c7290d41165638e859480af199c02b465f8cca015a32ec65f00ad195632e80568017195400546538ca6002a70cc60d1c310b8e30782e285cb183c17242e98c1e0ba2309c60b0c25186e305861a8c33182c30c46358c1a18d226cc4c709b13a760228e9c9c7f011471f4dc7808e371a053c0e5014d373e0258dce9bff086c6ff4df78ada37da6dec0371b7936be01b8dae9b57) (ReplayFast.packedGroup 6 0x21429e44dd89ba0d5280cc1ff203142be1f680b6a15b05d412c80b4a15705d47aa5081805e4202854c18f1f85429e19e84eb06c142960cb8ec8a14708f4145409b80f20f0404d50a18b76189a84fc13d1e41427606d8da8a13700d40718074a1330e7c215434786fa0cf41af83470cce1b3284bc5790c85425622b8114a12703cc15281069ef30e747bc50918d6e0b5a32fc041070613ac32f81db8d42076a374c13302121ba423a508f88fa42362db84449eff04ac078817902c23dfa132cf33021102260448265018d36960768da4a117091412580e501513e8e45988bb114a0d7459c4f4b810e37ea59cc8bf117222ec7d18f4a961b14e48454ac7864623b2562cac5161a2ce41538ac6a117092c7af8248a113160457e50878b320d142225085854604c40835083825641be0788112a0db16742d08193031e0b42509c507142539e68368b55070a2d9a58bd06f1cf22c5a7a4c2a71e91420671a8683021141fe01c8035049541f629c84cb09a2073c122507b80f6025a7afc4cb09a23d7a7cbc0711f2d41e624f8354a0ef16842ce82c8961f04fc0d74ac9827218ba562cb0f15920a845624b0f85460a9458750758d6a0b62839caf115e60a8c561507187aa02a2837c1f703e22c22836c38d07122d3a72dc1b11cb53dde33f8f76a0d740a47b9839f088941a600a805901512c9603f80c6850716041414b1b96362cd40f68b24963707ec0f88b1aa0cf2bfc58184b915f941963468114a0c723445bc506180d601a416f505f80e201cc16f48d189961334468505d8272416e0c881a4a0b306340c482caa0af04547378474a087140c50e48d191a2410c82ac5070a122302829c0cf1c6941466d7805b107d407e09b901ea09f17848234a67899613445ec4a6394c629842848a6694c714142838a62a09b166421f504b89aa2bda824cdcd0c5d411e26584cd0a2141162ce8466a087132c26688c90a0a230a820c49d204d40fe26584d10416073a81ec4eb0b022322357c6af0cbd0a0e12c8282a0770f441cc8354a07314dc247503781f2111a72fc59d0b42397a81ac48d107f00dc41f50338b3a168426684d105960b3419981e691a3132c26688c5918a234428188caa06300ec01b8446a05f12dc581502d96da40ae26584cd10fa21ec2818878a0530e6407383d30855409e29b8488a0431cfc35d82e4a03b2c04546816502d62b948088ac29f4722ec28188bc9ee7039c7d14c09829201d41068c089d8f37341374c098412091a602c0e708452fe60f382cc97d712b448c4bc382a62f0a5f0c4b314792f6610481ce978705446fd4b6d95e22bac1528ac295c32d745b6845715c12eee2cc8442907f03e40408dfa8f63132c266807100de14523d5c06b035d198e310848889ef16e431444618ac617046f642bf807e0afc5e1443d8cc611d2162c5290a5e09ca15fc04117c22b040218bfd057e13dc7b9804317fa01045f082bf09ea302427b8ac10b3616f415b8dcd17d62f6421e8c05086610dc5fc901d17750afe0208be100862ff40238ac1058a0afc15b8beb0f5611742308e95180a16f46e687b117b210f460447ab97d601045f0804317fa1c9c5fc883f0b6e16f46e68bd90f62302421e84d5180a1eac21b90208f6308143d8483f80862ff43938beb00822f847538073072a0e5c7638c05107e40966e690192047155c26f483f98122fe45ec84e5107d1ec61cb8516887b16f42db883f0bc62fe43d8843d20430a945dd501f81ee044241fc5e309aa20fa80ec2a509aa1eaa80dc3b3080d118623085a2a03306cc0e54e3b8b7638ea80bc0e51b5133c61308cf0a02b0a7411182f2a027139c10584de92e3105c2098970a023050c6d7500f81c60f8a806cbd31896060465948df81ba3b2246dc8db0966129c46f48db91b612ac4bc500b82aa38041da50099c5a0be2803c297076940160748e928c4b16cc3125003888a0f6422146978cee1a5a800c5d305953ffe76d862c8b9713242e54ec58c263b142f24ffd89da17941ab846d08c53fee2bc8d6c9ff31b3c3964ff78e6a1bc42c14ff5835233227f9c36f0bb6118a7f8c5d31b153fbe2ab82489fdb0e9c1f943b5876a055429d82fa9fd714242f24fe98ab2127c6b84fe78b6e3cfa6c3c5bd1b0d3f9624e8d709fc71bbc38a4fe18a1a18127efc35d1bee12b43a186df07e53f761a283c69fb7052c2454fd58ac6151420b85829fa7140413c85849fa314047334f598bb20b22774c3b706a921b643685431dd218542d7895a9dd30c3c4ad486d8a8621b443784970c26169c4b5495d9eb21d02436c86d1d4216bc4aa4957892e0c2430c486d90da150c2db8fd30c2616b42d7895d1d76255a4bbc4cb1d0125662d783030c2921b623e846d1faa21b42b1895912ae17242518fd11b1a18b2436c47d08da150c2b1886d092e184c2c4849b12ee3ba43164fd982aa38da436cfd510d93f5e6f8862c9fab150c2d786131fa7125c4374fd1882e124c25e49778946129c6c489769f9f0d4c2234fcd9be2160a7e5c337024d3f26210842b01c2102a2f9c5f30bda168a7e3c16502ea3daa08ec11d08cd3f1615281c081ff03fc2d14fc380fe036c6d480a9018a030c7e0c3a90afa3c4a33dc6c50cf53ee67dc86549f7f04f422e81269e0b03c408546c78a5214cc1f043e78a2a3c1428d43df87ce14b41ef469f8d3e))) (q (ReplayFast.packedGroup 6 0x26b28dcc0ab2266021424651b782aa122a8dac5d70b4546ce8998b9ea2e7175c244848b0a6e0ee48b951b18ca218fa8d7c57b226b175c321512f829635d209bc137225d44c60aa913485eb463c0aa82f497d70ccc8984be197c212c45f54be197c2247a76dc5630a863b6a38bc1a3033e021c06346178c2e1c5a712c57b1c4946b60ac81571bf546ae2eb863ea35315ec6dd51a78e2e261a8d2cd4117e6060c62c43b586620ed25c6c1691719468e0a381ac89f315cc27c51a1881a100a8cfc5d70671467637886f6a337154c2735199807600e427343398af60ce43215197866e04940d14e0380b200a20efce3f03be380a8cac3ad07c5464e09181028e3f132438f4f2d8a6e168a17acf2d05e93f4e2ba84f883c307847e942f786360bda8c8c38d0cc1463e0aa8df8a31b14041a284dea317173c27c51898b36167c3025187874e149a8c2c54d0ae236d28c1c50107994606024804b09fd1a9e0eb86a70d1938b62b08e2c851b0554146517f8e4e10028bec5610a0e170c277517b8bae118a8bcc5070b86179a271c55509c50a3614b828ca2ef086c35f512d853244b28bac41121fd45ce7c1815aa2e30ecc711516f86663c8a8b6c125033945ae2ee84fca2d315948af51678afa0ecc29e516583ca0b228b1c18d034945862a085090b05457e2088582a2bb075416982c8a2b715cc2ea84faa2b314b429d824aa2af00e401a8242a2ab15ec19a8d6ca2a70084012815a87530ea41f15151832a0b1a2a8c5510a4d453e5e68c43030632aa654c16902d632a28a6cbd11892060c66a514b981630840c18bb8a2932e6c5bd81831711389e2b28e269c5b141c2c24a7b9c5a380417c4a7594ea141453d4a7d8a1229f2146c32b051a0bea8a3c0830151451607280ac9af30c9c6bc514380960db401451418406079a89fc533091d1b3e3678710a27b09bc136857d1d6544ee09e81269e4717747915139808e01140d14e3f84de38fc13b5013a026146426f4e2b9c5a38aa89bc4e72026072a711c57d1c4544d610f832d05f544ce04080aa89b31c2438842298dfe1bc426c82290b0944c60f285dd079a0b2428082d30bcd3f4e2bb826f1fa613ea804c155201144be07b8126a25b08740ef81baa24f151c2d684d89c930ee40144dc1876e122239cc3ad1b8118f631e85350d7d1aae2bb83cd03ca14047244231872e0dc2109c30d042609ec6c282310d561ce276dcedb1bd9445e4ac8e4b1e353bbe14a83011ddd42460fa90908d830df4360465f83e2197a83ec52b20f93a9e0258ea6a21f0e3c88b41dd83e2077274bc5c11d2d3f1e0698fc6a15b01f48564fdf8ada3f7a7d6c3a31f5939862de8e6088f30e3c23c50af8262443a72ec0471cb9424e098909287af0f541eb50a781a642ba84ac389214d3f1609790948137034c04d4f4983d63d227b5c0cf1ed53ef60f88fbc9e8b07d47e242ff85fe3d127a0c30d1e813de607291269ee3082c7b844db8416136a3bec0db0ef92c361058f7889bb0e7426e45cb8a562c322b5c56b0b953cd62ee8f349ea7033c7a94f47840e3d1a7abc0d31ead2f2606c8bc89d7716f475d47198b8e1c62387c12b0e1d1c1e2e3870684cf080413346fd841a1bf284ec07f2139022606f8088857f00f415f4b2581b62c92895c3371ff53ec62ea8fb09da30e447684dcf8722373a894c57d018209da35fc32b1b05185e35f87390c2d39561068e54a24f081c11c82908d3f039c056434b8b7a13920e1c38909aa02a46d483bb044a0d2c34f81c2a24b15f47645123832a3aca890c07300da0a3a88fc03f025e19820e1c1f109aa06c40e144e18b6a1382755c0df018e0224755511d800e02e288dc57d08094466079813302c2042288bc1fd222b04d43304479826a178c23c511381ca43da888c0df1d91443e152810ca21b03ac0d7510b81ce0f547b651098a5214d412251078ba211aa882c0eb1d2536961078da4811b023c046853ca20703ac2155101891e055c0144e5d8272397287fc3a7078d43f61c983729f4b04fc0d2427580da3e92136c2750a6a09b287dc50d079913de2a984f687af0f5c0408e3d010536363868d8d098543e606e8eb2a1ef02046d450f58a86256274bc5a71ffd355674b8a709807300c6ad83ed1aa91bce3798d731bed1a4e0a786930cf9099607882649cfb0e1419e83eb1cf93e060958f80a1e7165c22250f186e242c41ba50ef878605ac876c07921d9361e2aa8d8683bb09840ee47ab80de1eaa876c0cf013143ae01983851c6943a61ca8074a15f01f48574fc787863f1a873c173034d43960b981a8a0e3039c83841dd89d60772126c3ef016d090e121852f0499438e22481168813045c2048362a1c3051c84d50df83163f0a86ec39706e9436e1d18484a1b316f40e750d78396408c0e750d587b202a2869c0e30151434606b83c10131433e2eb9096a19b084403a50cb828e41be06e81ac8d6f1adc34742658256099483750c9819e0f041f78f6aa18f062479050c580f2033c05b50c381fe049a161c2bd0586168a860c39506e142fe03f80db015139f622c835e856b0ad473e477d818a0cb4592477b8efa1dec03a50bd84220b7a007c00f002e01d285dc00d002a01d27bbc66b1eed42e62fd90611d2542de1cf80eb084542d608885b71b911b06021833d0d8142ce1088516a16315d427d40838106) (q (ReplayFast.packedGroup 6 0x35d48f88a6d094e2942430c861076635ac49c84ab14d921864308927094e246a430c4ab096629221dac9c104ba0ed443088f89227011c025846a9003200c400802891e33cfc8d68f2c90c3289c48987730ee2249c253891b1aea36240ab81591bf621844998ff3085e3cfa430c9130ee6289c49384a7123635d40ac877102ae37ec4308d89092215a414b8f3f11e21cb46b98e0f063a248479c8936924313bc28285bd1259244e51384ab141523e612e83b5144e239647289210956295a472c4a30962249a278c4a514dd0ed64e09007065227021b3c5df0532168a12ec25d066e097427888f913ae129425489d513a235d42bc8e510766175c1b3901b010e3ac47df436792260d9c1da8ead08550ed66ba891306ce15e44728e510766175c03583b51f7f119c6b5847d0ca10ed61d980fd1f7e0acc15e8d6b0ca20ed42db84cb0a2a1812489c3b30af235d4200840b22aa46f2472d1ef06de0b047a744f1865609721dac6371d02194212ec3b524fa097450592810952433c4f944c99d5a108212eca0b250244d4298855f23a6124493890cf235e3afc2eb8fb11266246c47288610992127475689390842244c305928307e223c439a8705230e097427882970b863a0449b48f19e0223c2941c40f03522f3a940d28125064a142578a56a50b4a044939283895212844905281a5023fec48d84a514854a067fd8a48a4ff14cc6b6527d876a23e493e89d5094a275a93ec3b511f2433c4e884a913ad0ed61da89d70bb2425c32189d10a66128424489d5093a46c492cc47d1b210ed60aa83b50b3e496293dc3c307de3daa874c04b21d149e62ad8628a4ef193c37a5275829647c2939c3e90942103c2108d5aa4e3123c2999134a23b38dc2104361a0c2396202bc0570cc21b1433a911d06c113ee2b784fa9e7b156c189821b1e7a18a28e0c57908153d861c983749e5b3cb4247473b84f6389a32dc4c7238118c632d82e88b1b085c31844ff899a132c28b44fb8e7613ec2c68f6089f737b42c4873a8683150c30a423189fe13ec1a08230a4df082c0e6526d8106029a935c5bb1e7d49a61a78446a4cf0edc1a1518f8436463a932cd731bdd498e0408028a4c3067c04381a2a4bf13fc92984faa4bb194431d525b8a12141450d5259a27e190a19ac335212d478619591b097d715945f54397872e0dca8afc60f23c13ff62e18ffca1f30c2444b5021831643e279ac50106ae13e2770c56f20412fae284915e8b4b16942cd8bea86d30da420046338652402a318c31f05cd16461b791ef1dc23cd409183b08a4718cc31885230b213c663a18f18926b140c49a52578ac618ca8c2c49923093bce2ba81e3080e100405f8ef2a4ab140c909515da27e391a277c7330dde1cd438285c30b4a166c2cb84ef22ba179a929c3970416146a928c5731c8d45962cd859722c93b162e185430a0e3b127fcc54322fa3fe4309524f9c6a1ad416b495d8b8225748ee524d8aca159c4bd4a778a0e140c53b46af8b6e180a285c6af0a15492e20b8d9ca49315e42005247810e3ac2922c563096217243165243880249061ca83749b2b12a46ca523f88da3aea91ec08702b548ee2e88604a473158c7e6870ca46f3ca47c050cd8742433290cc3b3243148d625192338b921c32918c5d30c0948be2098543097a1cbc309522d866e17648d8522b8b8218b28ebc0c10afa03ac07491d69cb7173432141eb83d6396a7cfc68b0d4a3e7a914c0790169444e11d9112a44f0e6c01d804501be3952912c3131c41488e09f8daea24f007403481109ce3449c7388ee4a4430414223521f81e242028edc4cb23b542b6198900a8a97034485641bf8a9606fa5ecc1b717b13ee60208fb8a43b1c5c06f81a2a4373354610816b1735108e1cf842289f3175427c4f6780e23d9a8ccc553233148660608da2a42f12a46ef52158a823f8e2848feb1fc6484e2b284130b0548462b0858292ab255413d8940a41f085c1714e278a8a389a8b0c565082645828f7c5db23dd48366b58d718a5a35c2905ce710c25482619f8354a40f16f481152058826161a901c5630b0515462b685509b7713342bb8dbaa31b129c6ca4fed881e3fb282bc12f20ad3dc62c1918d079106ce0d98f70a30f15348c3520186aa111a7f5c5a91fd528be2098417145d26a620b89a8a3ff127485051fd8736111a8fdc345088d47e66e78468a3ef11c425e51f5892a13028f9c4670bb6373a8f8c49d091535de2538d76a3df0dbc23551ed894e104c25e4fef84363fba30dc2170c35249628389248c370b8c725861aa3d714b42465143a28613fa8f4c5430c25479e1068cc28b2b131c2ca8ee4a3cb158c2b68a48a3c7008c0ad4edf874e160c76f83f283c308740f051e1842e1c222a8c3a70aa1477e28384eca3bb17043864d7d9afa11828edc4cd0a222de27e9c5dd1fa5476604090d2a0430c946f646358ada053419184b3204218d27b1c3210ade085c7b151d79c4614ec13951d5852a26d28e9d13523a314cc24447098ae20e9c38451cf8a6a09228e6cf6523970edc24751c9896225f2724cdc11c9212228e3c56d096618b28e2c21705d129862848a608c2f0c0c30b51c3852a16544ac51c18a82149a8dfc31f222d46ee51b8a4b082229b24d5d1bb135536462ef8d909ecb0a647b24e2f891214cc71751bd81c242928ddc9b10822) (ReplayFast.packedGroup 6 0x2d3c1348b49008e075c59d8131005e0a94849810715ce00040048a510cba00d434d8a99045607023a5c1d716763d7c588909315ce06546ab911084d3075c59d80cd01b2034c06b8b2d15662a6457b8ac900fe063c58e82690185029e3648b4f0d3a1d2c06c80d3014e2cb45598b1d16af08041348e068e9700bc3648b4f1692075c59d81311c6a010458e81d71676132c6e68b11054a1d2a5a4c37b07160dfc9478b50926f01ec06a80968d932bdc07591da83af2bdc0eb80eb1cb1152e13590a483af2bdc72c8b57165a24dc58e854b03ae1a6c053866b0b3a168407180dd15322acc6038079012e057457386c90351152e082854b00c2016407180dd1e9606a22a5c145126e2c745ab8b2d03da075c34d80a700822d240179163034a2b9c0c8819315b22acc0958eff0a9539e606e8da6980f132c268822504563d745884b5796c22bda053cb4f0996134406c80d301ae2cb45598a99014e3d1c80b8b3f162208947a4493796922d3c1018e07126e03640698b2d04d22aca5a4c37b16ad24de73c82b715b204ac1588b49180e00bc71a868d126d39e61018e07049e0ac45a482b715b2132c2688e790d1a19dc7a88b2d04d22acc0c0922901762a641f483ed1e8e2d34588839703ee2d527a8c1f31f09075e34481d71cf30adc1588ad9169224de841818516a5084610885fd126d2d5e26584cd169e0e2c73c8b510bfa42ca0ebcb1d0d463d441598b5716aa07c494b929303ad4a5e5a4859d0a62190c4e885390b42093c1308257064a0c845598b2d01be4a5c17d81951d914a5e47a818f15ed4a4e0d88f8594ce2c427a8cb1d00821a8c344802f0b3a1684266859915b204ac0789083022e112494b8b2d03da3e1494d806d019a4a4c753865d15662d3412c835b1ea13e1609580f1022e11242ce85a1099a166403881491d4e2d447c28b4ca52716742d084cd0b3201b406680e11d4e4a4c32e529b82e606b457b529988921334267845308b22d449208b4ca52f05cc7ad8af6a52b01040f8865c980f010401f8b1d056e2b625abc4cb099a2d5c2fc85109593075456480e905a616742d08c0695930b4c5645293969e0dfc5a652918a0a2d52947cff316994a3618b81a503260bea945c23b0515405e03f9016814f01fc05352898a0a140c5115287808a012413b45858b0a37cc1a04a5f8b3a132c266859914be1802942c0dd1f494a0e568817515594a0601b84d1099e021c07c8028a4fb2b5457184eb15b540ee26584cf20752d860a28dca964f2c9c5bc4b13969a13545894b27964e13ac5b0525596f22d5c26a8b18a49735a458250f9938e43e4516522b8326369a905c4cb099a3b0a8edce59035e04e40d4806f206546f626584cd042246f28e0d00306a946f61ce8516a35f2a34577822b15d5380e26884cf00c2380a364c18905a106fe0df86c90e663612744ce89158546861008e06a26b06240d2508983ea07e4585505b88621232825c3d306a9401e2cc84469fe71334267845d06e93efe58484d516393ac6425850510a518be2ce85a1099a134416582670c5d35a68258aea991706fc4a943e787460f9a527c0bf080d135e90584d6943315842b28a4e93a3322c4e88a2714322de47588e59160d27462ce85a11ad21ec47588c8b13a20b24166905b160d2cde58c8b3704562a927bac2051c0d3d2e2ce85a10b3206440c68ea49d8b1ec40d74eb18996133472bc06d1ee90e5e26684cf072d286626584cd1432140c5104e0f8b022cda6b4d041144e35a432484cb099a2864510850323b5363e6ba80c89ad316742cc864d0c01355e2ce85a104d609a416441cd8996134411b82070399354e70381a90a6214e41999033031e09ca66dcb0521122bba645d0410c99301e0d282c903220b32600c59915030e6c2214a5f8c060e8c6bd4a5181fa3d2a4eac5310a7235a470349d18b3a132c26685990a220814301893b8746145249cc39f085124b6265892c926f0e8427f493398da05945cf492192423092496c5bd1e7d249e1cf8e56924305ac5cf491b9a3a33b41158bb2909f0c6c6bc46338c66322a3e4cf651b1d1f1e38e86dd0ad51f162a685a70a0e3fdc73a47c182b6007c72447bd98020fc46a947bb8b4e3b122afc55f0f7d1ee66b18d5707da301a2afc55f12361f222afc55f0f8e016c02f86f30f7a121425187c10dea17a43dc805900960124022805f0bee1f1421584fd082e100c4df8d5106ba1eea3e0c05f00b61bcc24287bd0abe1f1c0258049008a38ec2f485f70f8a399c27e8563246a1f044df87430a06150442786f10f7646842c146f38bbe244a2afc04b008e385448d87c908da1ef42e484a31d5a1ee424986f30f760ecc2af46f38de635da48dc0590096011402f8827137e1f1448d87bb0852104c47887bd09420d746a8491b87664702478c5d71225157e3df80590096011402f87b90926157c21584048abf157c316924b0f8923961d38fde90c315b4915484f8f7e016c025804900be1ef42428df70bee17a43a184fd0f8a1bc44df854124a9209e2b985d52301205e65f83ed198d18ce66d84eb198113c66e08da109150ed6187834084bb09744e083b510c213c44728817094620944138632902f205c40c863289e3218452f884f09e224ea427c851109e18ca430c8611502177c4278851052e16ec47848f98b663fc2430c86102aa)))) (q (q (ReplayFast.packedGroup 6 0x2f433a86810d1622b454480471d4603bc07b8109150d02ee075817b02ea2a5c82e8a8880df0d5c1ce80bb019e03440378a4515ce2a4a05dc4cb099e0e741aa83bb06ae19a4336867521da01bc81d80eb148a2b9c54986a501761d3e0b98ac88d4b093c12c8f75152101be26584cf073a0d5405785310a6e01ba334c4cb099e0e741aa83bb06ae00f405785310a6e19a40b98f6b0d4a01be2028a9d07b201bc3a7909b041e08144578b3304b22c8a456cf8101ea2a1c7e28ae08cd30d5c0578669115a2cb403c88af169340ec0758ac8965b02bc1ab88ad0cd2132c267839d06aa0eec01e80b90ce619ac04c88af0d4b291434084cb073a133428a8ec303d2082c54a8a8f006242bc3528a8715c310d454f4ac980de069a457c4cb099e0e741aa85310a6e14e42028a9d07b21d3c03788711592426a456c39d15cd19a61ce824f1eea19a4591825915ce2cca352c381222919a607587b10359077626584cd099e2bf41cc8a4506aa2a341dd802d00f2033c04c866d0cd219c405c824f03ba3dd457682591af62bba0eec681007a2c141c181dd15fe10d45618f8115a21a94578813103fa1982352c2b715da09841598af483bb0e0c352803d221e2bc45338aeb03ee447c56882b3056e2bd40ee8aec89af0d5c04880af0a6214dc206840515c22cb40008b01085a0d5c26584cf114e2d244568501073a41e426b88ae96932bfc1ab859d15a211a422b88a2915b133445484cb114e16742cc8b051e9a141445682b70c092cb60008b2d204e132c2678b3b87b23e5c1aa4b2d8002024429b83570a6202bc206840520722cb4216859d08c62cfc56d88a2965b14dc29583e315662a0626584cf0b322a041aa4ae18922409a564c20504e1290e0718fa4850b038c8d14091800214dc521809115ca2b242468a4515fa034c01e84cb099e10b421d83d915fe2b6456183551b8604cc582802f02be01b457980ad044a08fc11d8aef18f6336c1424ac995ca2a34744816508762c02048ca4300022b2471e843b0121107e5bc8e0f16d5024600080af0a6e14e4048803b0b3a16842cc841f02063a947018a9980b606ba20fc0af0076011c751811f035101be26584cf00e201bc034814715320d5208ec5390a6e024401d859d0b42132c29584cd09a2133c2cc804b07221c9c751835507c6107c08e81a70242366421a8ea4823b051c08e4ac99486000407184cb099e38f41ec8f8d06a92a662cc8351088604fc0078110948b132c26783992095290e5648b3b1486000429b8b2d0911290e0008537099614ac2678599148630041aa8443220a0f8a521c0af000214c429b84cd2076101c6e78a3f14832a645b283ed16b928fe000842d099a373c2ce8463167e2b6c2658a3f148228f4522850314852916000842d0b3a13346e78463099628fc81d8491099e2b841ce9079148a135e2d684d695c32dd45b384b916dd135e2a384d695bf2dac5bb84b916e12b6e5708adf089e114c56d4adf96b6116456f4b3f8272431a59dcac9015e00042ce85310a6e13345818ac315ee101c57e8dcf07de2be4813842d15fe419c231844f14792cb626584cf01020f6477b90d4963b011c07e874a95ef132c267839920760d5458083d315ed2c465618b0115ef05ac5464ae7899613346bd4ad98996133c2cc839d23812b2e034842895930004559c5370876122254cc3ef07e22d62531cf69012d293e34b814e90f71b9c34381188d93011478446b5893a191a141c4cb099a298a134c3d50d3d000629b84890d920002126c13f22190716022928080ef13342678f6080032bdc1268b4f16a60004565859d0a6214dc26684cf027e06a40d7817300da037403b8ab3080e2b9c1f78373038a2d342358ad908b228f2126cb4f16a6000456584b904d107165a78b5300022b2c01b85310a6e011c52881891566101c1f7891880ef00045658b4f16a600dc0a5843116a20a0c0e286e70ce21a1c43d8ad9008e03dc35a8dfb00fe01dc55980d3049921ee07a929902291ad609f8037008e03dc75182d9831e41ba141c001159604bc80f8ad884d310c45a841c5969e2d4c0008acb071611d494c81c501ee2b620e2cb5300022b2c01b85310a6e133426784492532113c56c8b4d008e04dc1bc8a4f1bf500060008af6814f11b4222400180022a6407191da8003029c000815d15ce2bdc0e281d7831a06a20e2c1d7014e00040e2815d15ce2bdc83b859d0b42354c82c8ef8838b2bdc07491da814f075c59d81f903ea2cb47af8b1080031b245a781d7167604c40008ad901e2071454c8269020e029c06c862f165909a60eb8b3b0996134415282a316222cfc11f81d0838b000456c80f10d922d3c0eb8b3b0262132c06b80a7020e0a948248b10814f03c401f8b4f03ae2cec098802f099a133c33e86830d0e38d41bd837f169a438c1ba40018d922d3c0eb8b3b026200bc2668b49014e1ad4341826900022acc01e865d0d360a0c58882a5020e00240e2887b05b2413c948474b89a2133c01a926285071b245a782691692000455981d71ebe2cb401e8b3b026200bc26584d11b9a40fc0e88b1d16aa089414140018d922d3c13480a70d062d2402381d7167604c401784cb09a21d2c5968001162200e45288ae701e6041c1518dcd207e074459f8b1d16aa089411f9295153219ac49b4001814e1a0c3a58b2d0d92) (q (ReplayFast.packedGroup 6 0x6c406f80c3086a2bfc0e28b0515fa0e340fb8031008a00ec26884cf02522a3403f802901de03dc568812f1f7104a65768041086a2bfc5828afd071a2bac0fb8031025238d437681cd15e210ec23c84bb160107365828aeb15da00c409481b1041a330c1c8865f15f104a621a8aff026a2bc41068cc307223d341a88ae5099a10ec58083c302ca2272061cb0515fa0e3456180c3151a035c09481cd026204cc578922715fd073604f8aeb16ae2bb40d88041160a07dc018803b0cba19fc0e68f6f15c907365ab8aed01be011426884cf010e29440148ad101de3ee2094cafd01862a3406b8ac3160a0e3404f8aeb03ee011401d85390a56336c8d782470f1a04a45288ad102f605ac0b48b0115e6188418d4129951a3a2443440c395862bf4022803b0996134426780db00fe00a407780c3026204ac0998af115a22bfc528839b085a489c572835516022bbc66d81ff205e04a2061c045099e134401d807f005203bc06d8ac315fa2c1404f8aeb03ee16640e680d915de2d5c57681b10186093c135812114a22b940ff8283020e19f434186650d3a3ef40e08af9044a0e447f990031e610a0e5618aeb054e2db437e8af283ff058486a8b0082432d5c2ce85a105a1030e5ab8045099e134401d807f0052036c2ce85a1164a030c0908103214a0b42090c5310a6e1334090917e839b42fc582809f15d607dc0188afd071a073433086e50cba19fc02284cf09a200ec03f802901de2b0c26584cd07760f645808bbb2102042c5b685fb244e41041418cdb14ea125c20e41cd8996133c2cc8043007e2be456883911fe6470204fcb05008a00ec29b84cb0a56133426884cf013e2bf41c68a6715e207f43348b01039a2b0c7af8a81005e04c45778cdb07c6036406d807f005203bc35f8aff03fe17842859081108a4a2441d450b82da427411f8af283ff0e6c57e8aef01b2336c582838d00761334141847d09061c9c03a8af903fe010c7a6850a8d7f2bc4582859d0b3211b42f18605050507363348b0114ce2bc4582809f15fa167429b84cb0a5613442cc843515fe18142f182831e8e073454683e315e605bc1e188a08cd32c145338af1013e16742cc842d15fe18142f18f5f0507336c511409f94ce132c268809f044a074204fcaf103fa133434a8af90706010c26584cf07320d541dd8a45151a027c21a8ac31ebe2bdc0988aef04230354381409f8996133c1cc83552076166422181c51c6d02460378091160d027621a8ac30996133c1aa83bb151a00ec10886830cde1a7404f809d01aa00145778f45244e2bc2108cac3008a14e429584cd1f0242bc5688af11fe604f46048dbf1e9a219a086ca4507322b9c0ee8a8d15de035426584cf06aa0eec21a821115862bc457b8131013e19b4340810d207e2db20eec4cb09a2089493791ae82530eec57e8b05071a133406c841d0dca1a040848f81025204c4568807515e23fcc1018f4d11910246000859d0b3219a40ee8283073a0242141c66905051a96350835483bb00040ee86690b3240ec2218a45158207145b98aa502ca2ba2350c5370a5603ac807467989a2133c022807f0cf1077600081dd0cd3051c88686688d2b0ff46e74669885a10d4540803b0a6e14ac33483e28cf31014014466981c6051c26884cf1582011403f8029034e10162d0818f0316040a0eec00103ba132c1ce859d099a16648238ec30c050a0e74f8b7915be0a0c5064271831e04da048d0472416180a037c00100de024400082710809135e2ce85a10b3201640718ea4880b13341f48dcf148109c6000824d207603ac05dc5991d26110a05cca9b07e22a82048c4cd07d2373c57c83f1160501be048800100de02e457c80bb099a373c057811d8a6214dc20340bb8996133c57c839106aa0eec266804b007614e481d8a4516022a345818f6b02fa060c0c3817315ca2b4457a80fd0f823fcc1768aff096a1afc59c40b98002132c26780b9073240ec0758a4506aa0eec05d8a9b0e9e3daa05dc4cb099e0e641aa84cd1b9e1c9c1dd8a4501d640ec0578ac9023a05cc0c48f6b208a11f428888d1154502e605780010a6214dc26680b90a6e14c40578405000202ec1388001073a132c266851484e302bc2988539041e08145978b1f04e2096443840bb815e14c429b84cb099a02f420280bb16bd077674f9062817b14c429b84cd0173101c6e7406f812202bc00085310a6e132c266835709ae077403780b9080a2d9c05dc8a9114e140c45540b98996133c2cc8399207603ac1aa83bb01723dac0b980bb2346110a05dc13f0172132c267839906aa0eec7b581731c0902e652280eb007a02bc551838301762a4c06881fb017202f409c9134817b291454480bd150e05ee095921e817b291454483570a6214dc21a8a9f208a115c20588a2817303441cc8a4500762a2c05c8a8902ea42ac33a86810d1622b205cca8b00fa07ec068838301d600f405780471cba04e475180ef01ee2a1c8408131152a36fc1048a91151e09640d880b91f7a1a8433c40bb948a0e64057803b02f62a2c03e80bb017a013c05b86750d021a2c4568a89008e3a8c38080f7152a04c454340bd948a03ac05e824f23422a441308a9720ba2a2c05d807d15122a8422c869482f729141ab859d0a6214dc5a48189151211ac2058aa108b2228a05eca45015e00ec54580bb00fa) (ReplayFast.packedGroup 6 0x132c7a38001068a064c9258ae501724a0c01a8531099a133c02491a104ce00a4792819b11ee217c1848af304760f5c34f400b80022be419e8b05009a01440198aed1e9a06c400586530d8a1a8c84a80b103b104860278001068a132c26684d102422bf40ee874b017201240258aad01a22bbc7a3819324963d3441b41dd8002013c0908afd221603e40e641db8002442c0e6c345200d048606681208207033408181cd15fa048606980d9155a2bbc2a58120839b013c081904100020d142cc910b206e13343a580b900be01240258849155a3d340688ae715dd040e0278001068a132c2688103039a02e455680d115de3d1c0c9924b20822b9494184cb033a24c20e6c537009e040c00e81dc8207013c06680010b3a168426584d100df2bf406980d9155a2bbc03f8b5701723d1c576810315d6070c0378b04817300d426884cf0d91013e05c81cd009e03540678ab10b3a16842cc82710591013e31780b9019e03340278b571cb22ab2027c62f05a2064c0e6904500ee02e4067804f00a60144066800105060d4457f8aed1e9a2be419e845706c61024368800903b50d466d3835120da2b021a8cda7041a1674147904106721932141c62f0172033c066859d0b422b441418aa885a302e406a80cf01ae033457e8ab9166618bc5ab859d0b420a0e91582d0839b02e40e680d715fa03548028b32839b033474980b901aa033c5568aef039a064c5ab8f4d160a2be45688001068a167426584cd160611ac22c8a5d1ebe35a2086c001068a413205fc45301ea05e482b40b9821a02e454d8a8d0b3a1334267837908ce0a0c1ca8373017e2a140689005152502fe0258a8d09a2133c20280bf018200a4032835086f3167429885370b421334267859900ee0de475384071c4601cc1a8ce0720d9043605c8a9b151a03342ce810d2346119a086c59d0b4213342cc8e1f1d4d02e65448001067a0a0c54380f11542116405c903906a22a140c183f102190d4622c8001067a013c02980cd1d660fa41af86c50d22045a05cc45900020cf41ab8a8d0b3a16842cc8173021a02e4542818b1e590b26843800085072a34139c13f019a06ba138c1c51e5901be168820f006a167426684cf04d601bc86e8db90286119a108c6b305ad043602780530219080e72a862e839b0ff40e641ff80020d1458984eb1f7d07ae29b81dda0e212320e6c4cd099e43f20c9c3a115cd0436086811482530cf41af410f8d4e044a086c68d0d860d7a06dc4cb09a22c6c7a38b168177037c2a5409f8a6214e426684d10406079c6df82b101da3b4a04ec04300822c7a048c3c321d901be298853708022c92000d027013a01bc04f80910176000205ec6210ca102ee2ce842d0b32037472c86050a62132c2678f9720f2192c0d481930c8501be000806f013a027c05e80bb0996133c59d806f0002027405d903b15722acc55385310a6e1334542815d15562af42038a3f1b9e0fac55a40bd817640ec2168ab3154e00ec26584cf0b323e5c05e8355156a400c08681a902e6036c09c82651551036e55c8abf099a06bc035805901d22754558903d155d02ee55980bb0996133c03686a4813f027400084cb099e0e741aa809f08761a8458740c381ea415a04fc00100de024404e809f01860e7457380db0076167429885390b422b6408682731eea0b22086c1a9032206347a584d71531030e1ce80db099e132c1aa84cd086a10b42fb8f8f154e1a8455d8517089208145649077032206345548aab1efe2af204fc001073a132c2678355013a00ec29b852b01ba027c061810d085a051c1f1867903590436000809d013e030c1ce84cb099e0d542cc849b0885030e06e8045073a2b9c26584cf06aa14dc29c85a10a5604fc0e2843b1c720f8c84e820b20824a34122409f813a0244000839d0996036c2ce85a1099a166481d86950a2a144410285f708c6110c13882cc813b024403780010b322ab404e839d013e2b9c06d80c32076043422140db8bf246f2061c001012201bc556809f099602741ce84cd0a2a2bc457e8ac30262133c265839d06aa011401d85370a561344102820b15da2bac5b680c315fe10b41f1807f005203bc08590910d09030e0208aef01b22b0c017846d07162b640ee81ea813f132c267809d073a0d54022803b0a6e14ac268843508762bfc04f8afd07c60e2c06d807f005203bc07b810f15a238e481f812f03d208141078aeb15da2bbc01881b101b23ee204fc4cf0996027421d8b01038a2b9421a8aff073a0d541dd84cd148a1a546d58ae7151a145457c8af115de07740b281e900860e0409a8210813b0114061839901c2027404f91e7148a2a3481d8b01038a2b940b2843515fe133434a809d16ae3d34582859d0b322bc430285e31195027e04f80c3013a2c1481d85991586110c57b9227205902761cc80e1148a40ec04f8aeb0b3246bc0948ac308862bdc04e4129a07614dc0e2848c81872c1404f8aeb03ee00c457e838d018610d457f812915de336c06c81cd223e407c56841cd81b21b9421d8b01086a2bfc25d841d07760f0c85f8a8c8253030c57e804500761344267812901ae2a3403f802901ee18bc0618045099e134401d8afd0252035c546807f005203dc568843515fe10ec58084bb16ae037c2ce84cd041a330c1c88af91e9a11a422b8a548253027c5758b5715da))) (q (ReplayFast.packedGroup 6 0x9c63ec86110c56018c030806500ce09c41dd842b0722191c81885bd0a3609fc1eb837914190f5e24984171ac10e4601b803b072109c601b803b04e20e462db844684e309c43f380370076110423687d920621fbc2de85c10fd248546c487e086f31424410427180c2019c01d803504e10d4610b84fa84fb169c2d787ae84e70c8478d42298e1a080e6f391e8837f367c6b984ab0646148a0d8c7430de2480a015ce85182d003e0ec87db005616dc01d8037211e06fc10181b10a86003c22384910c2618642d782fd0efe1ea410c855720fd080e0df802b0b6e00ec01b908f0a8e003c7468ee4801f0194031806100ce003c10187350e5a1bc46b98e4104521f642b1923324ae1e1418e82190d5508a61398202837f00ac01d8037211e0194031806100ce003c10181bf04523904139c8132466210a114c73f0cae36143d041bf8a9e00ac032806300c2019c007820321f60f3428081bf0e861cfc32b8d850f5a1ea42b185ad04523a420dfc273037e1eb491987a484e720e49198810836300e401d883909ce155c3c5417b807e05ea081c5ad1d41029e2b185431ffd00ae03280670056134c28d8273036200ac08185a9040617040318061006e00ec0328067001e0f343f585051c821d0413e86ef0fe217942dd80a6836306c401581030a12141428083cd14350b461418de71df909fe01a803b176e35341e08d64836309fc10181030056018c030806500ce003c0d8806500c60184033800f0406040c2e0802b09a6146c1e681d91436213413e8e4084ff00ac08185a904061704031806100ca019c0ec882904fe36242488e750e5a35cc007870d104909fe3fd82d11046460c10181d910521704031806100ca019c13f42d18406076441485c100c6018403280670a0a09fe13e800f10c109f62d4803700761d0439f86ef0cae1794772846d09221102113c21f1e4a0a5c70d81e50bba44a439041b18a92158c28484171f9a4772081c2030c5609cc0158a0d03b21fbc2698061007200ec03280671446146c2158647082e1bec6b2402b85a209cc101862b0c1a018401a80390076019c0158a0d107a1fbc08185bd09ce191c29f8557144610ac113878e80570b4413982030c56018401a802b007200ec03385c103621d1c40f87e7020616f42738647105240c42968557104a10ac2d384910f0e158c6fa8f0704f209f413f87330e5a246c3778d73082210542f285e723ba1fec09a843d0962388c3b341b18406170416882730c56018401a80390076019c1a881030b7a139c32390310a7e155c215849103621fc43c187ed0b4e3c1c2b18df50e661cb413c86ef1ae6246c2f284b923b906c63068035007200ec1bc81b1109a089e2b18417176633b46a48b690b060ef411384d88363170401b803b0b4e3bf40d8873286f31e443c58efd0ac60d8e20b8ff686a30b4413982030fd218ac030806500ce146c41c842b082e35940ec864685a300e401d8501069620f441c8507079a20d2141c4a710c109ce0338061006a00ec24d827187be36242144267898e398a101d1550fb907ae2a1861883bb1f6c0ecc5bb093a40c20e6c17d02ea312a0e1cbd302f22ef20d1cc7d054e325a0cdcc811996135465c410d8c8a382205cc5d708cd004e03c80cf14c648a2007c0b900ea003c0cd81a301820ccc009921906ea079408691288347003c0cd80c1066604940d781a2833702e403a8013001e0ccc0e68125038636446ee8373079a066c85e41cd839a02e403a81d90fee128c3fd41d9894e12b440541cd817201d48aa8805039a206c250882e839b02e403a800f066600dc009803b024a177c84781c308d60dcc85e83cc8387177c16381e506e611aa0cdc3cd03ca17f4163410d84da0864148400f817201d48aa90bb001e04343bd819b076600dc01d8ead1ad61d6c3b3848f0eee128c3b1815b1c36423c193892d0eda1dd43b585c70ad23bf42d385050e6613bc0d8c6ef1dba11120cdc75f094e1d9a086c0b900ea00dc01d91552176003c08683b3033620bc7568d6b094a1fcc24788551036124c70d908f034e056c4258853125a3bf42e185a70a2e210439987b31d6239c43778c23054a179a0cdd155017201d408683b3006e00e401d90bb001e12c4255880b1aea386c6c4908f1d5a35ac4118491141a1f9c4148569034e056c2d3854d064e24b43098517103e141492584ef1e7d043608684b309561fea086c805095220ba081c5b9233102e68aa80450096043405c8103100d02e60259155021a02e43bd8ddd103a128441941938092011429d853304ed043608686f30f9e12b43e9412182421d942568760824312c425987f8821b012c02281038766368a05cc04b008e12bc70a881c81630e44904407f805a00f4829406f92de0146191895e809f10dc2d1400b809e002c56880cd1d89013e005804f019a000426584d115c6014456e80d301b22aa456b807f16ae3d1c56a81c315a501460058ad1009e00041a285990162442c1ea806f00a102c60058ad1019a3a4c086406f9aea42da028c24d088901360e680008017013400580cd00020d142cc8e9308890136139800b809e0334000859d0b42132c268812100de013c081812115ca03d4005801d03d5002e572804f006a033426584d101722ab4068807d15de3d1c0c98aeb009a002c02580770726080c822404d89a2) (q (ReplayFast.packedGroup 6 0x194e00691cc8c570034856461b801a440230bc00d178516e60068e008b5b0034752429f801a0a7a1d8c00d07610eae00683aa805300340144075801a01d22d4c4991ce108ae5d6822b19d1165617683168b1b47ec000457184ea4262089c12d0225106e1f784b70306106c37190c48ad30eec93940118716004201bc295006d15062a08bea8a7f16b429f411588220452028c32500a108c6299823086cf13441b343b58b5e0ed22a8c5a71ff1041e095810686e303cc1b8412986fa04a2113c327044d152e2b1924c85370a6c8c945498316237a29fc60b0b2914d630685508a4316bc30b451780661b02285c54522e9041e07881068a0b060c09580f108b2001c83240118972004227dccb519ba061c5eb435386a6243425489f886a712ac25388fc861b0c34188830f12810b8e32b86bb052a256429082e2855316f41a98d87037a488415444f38c9a33720efc00d02b214cc1d981de89c700348d68e3c835b01140258403035905360a6858c809f371402744d98bb6460226bc47d04a506b626b8833100e136442b805b00b2069c3ab84970359136626b84d909c61fd226cc4d7100e20cc20784d9092a1d5a0d6c0450359139e178815a835b06b45e844d9808a1362271c059002e00541d68559091a46547f491131b62056c6ff8da889b32ffc0d6c05b00b2012c0d6881689af135c3e784a709a5135e3fe87690966134e22084048977115c60144798096011c883446198b60fb462f444180b601640d64405809601146648bd307da33021fac4bb19910f6615e85a286e3057c8424039801a012c1b883b100710f1e370871a86a308b40b1893686930034866430d9e8221ca003c6770d8602dc003835e85630cf41be8348854f00b40678654851f174473b427f80da01ac28c42718b8a15941ae850709da1b741f94255858e3c5c16542538b6e110a109c39f1f4d079e017802d16fd07762a085c508e23f8a0dac8ff120e159447d83a7082215140da890d0c1a12b47ef8df7120a1d0c36f86f103ba173c0ec857711ae084c392865b03ce240a0eec90711f615142088565121a37dc3a186f10b06140436b83a7121219245f589030aa616e475b8f71068a0f1c24884f703ba0c4c46a809510b1077648388fb0a8a10442b2890d1bee1d0c37885830a020e9c7ef8905079a084a0dac90711fe07740da890083bb23fc48086f70942241c20881dd121247dc128c49510b106d625085450369084e46b88f5042e183c48388fb0a8a10441d3856507d2243419d8df706421d0c29384211695079e2a28411074e16d42b281dd121a18342568fdf1bee24143a1873f0b9e076436b86df0de2195c29485351c4e1c947b8827904f6149c04988d50b16092418982fd0682242a0eec5450c8a240448584a111da16bc7508735036b1b7c0da871d120907662b286f10dbe104476f41b5882e1b7c37892131e6a04561d3856507e503b606c843c80cf019c538849511a5019e2498499117d00c60188f2a80cb04bc08a4063882e10444e740618ab6090c12481b5039d00ee00680ed1b4a3954300403986e243c41ba84f3080d00460998453030611d4737870e801f14a429a824a801b07643ed800d0f9600e43c0800f0f261e84008850106a21f6410987d680231f64008800d0f4207642b387db0f9616bc2a180390f020c3413d85848073003c0308065051e076413f83d8806f16bc181861a801b10143e6800d0023003c3c9400d802200342078824801b0764008884d0a9a1e842d7860b0ae20184033840507761094138800d001e031c0328037156e079c73a87350e5a461c8af828f0f862f94195825317e900de00881d9109a15343d085af0c1601840338405077610940598771006e096c12f80390e121cb475088248073003c0308065051e2cc201bc1d9109a15340308067080a0eec21282710f42018c88b87c3066206bc65840118022077201ac54504b6097c71387090e210046208854500c2019c20283bb084a1e8401b80390076182c2d780110c2a184c01a83c519d60a9c6184035806e00d401c8b85054e2e820f3c03500762fdc1e28b7c802310442a28571074e0184033840507761094138800d001e031c3d0801100ca1cd439686df0de2161c2c1850104aa0fd455b83570e1213e412881e717bd09562088545006e00e412d825504b21c245908b4b159a2c5415882a5167910762d791e8880b1014138c2710fb9105619583168813150c8df44058fb207747fd87a1001e1e4c2a1831d222e0cac3da43d9862e455a1ebcd0b174e08bc67243bd8c46156c18a427183b209c21c8c15d18dd09c613887da86f30a547b14351807200ec271427f801e018401a803900ca157410d828f048d09f6190835084e31f640078037007609f413f872d1ae609c43ca87e7246a1f9484787ef0b82118477083210eb637943db4271893609c213fc27d04e212443ec803923d23b942d787a31b0e1ea213ec7d506f209fc39a827d1d4109fe03080670fb20eec21580350faa105c308862b06f2191c5d9803b1a920ef401c8ced16d2158c138849104fe150c306800f0de2149c2c185870a0213541a5883d0f3a094c23043798faa1f642b18271092209fc91a80370076423c3e8427f882e150c007803900761d0c39f86f10cae160c2c381030c32140413c82fd0696455c3ce827b0f11) (ReplayFast.packedGroup 6 0x4f482f812509090a862fb90da852304f486d848500e60e6c40882a100463f2c14842a1a1b2435a148c1b71eb1015e14886b719961e1464c8cbd179e20f43ea8c89005e04c41c184eb00ad068e0d18c11182a0a8460b48399072306a420c131210120f66648bcf07e232f23f2c5431fee1f9241dca7714fa29ca41ccc99054a320241bc9e9082e283a3f2c5af06810a460218041007a2f7213bceb707461f72019c02f006600b45c1421da1ae3df43f24207868a00041488237040e037c80c81cb05163b5410e857b086618dc13b47ad8f5a302c0968c14906b1fb448848299356104c4d448139026284c50b45138a2620a20f3c3752491024604881e68f6b1fd43da47eb8fd6036406a8b96905f079c60d482984ea39142424825a2b60aec6d94823a49646bc4a548218002090c5498b2b166a08bc585481f8826105c4ee45098a1224bc283892a8a13142449a481b8b36111a3f3c7e7179d205e2ec8254902714248214811a032481c6e64683807e1a0a3eec5190a22082c8cd46b78d6e306a3eac7d50fb911ae86785d71f62373c235480b8c6e201617585a28fab03643ea47f583f607cc0fc87e319cd1fbe60d8431198d0e361c687f48f6b1f8c3da47718ee207443f2c4d10b451f8e0f4902503e10e361c2838d1a211ed60fa81fd19c51ade6098581184519c6647858119390a9e15386711ea51a0e020803d177d19be7af82071ef6435a100c049040201d20d1c1a305460a9463f41e78cde307c0f38bb918162dfc60a87e5184500c63378c0b182a308c60887b5025a0e3401890748cdf034c5dc4091881a1fa435b8f810d0619bc3f187ef19362e440488bca8fc7335c5ea809117391ade20687e90d6e2ef23d7c41708261f8a282c5050b0b1614506410799761ed4083865c8f5b04c40958c40820f1ebc3d6409798362e5c0838097188d1dfe022877e8ff703343f4804500e91fde02480748feb346c1c48d0e8fe717dc32847f1819e035c5f247ef871a07f40bd47eb971e035c64947e98fd61fa23f6c4170826243a3f5c0d701a62dea3f4cb97019e2f3a0bacc6d17ae05d462747e7988e060c66446b7807a00bc5c48c4d1892310487781310d6d1f96048838d007e04b40fe8e68820f00bc5e58bcf177a2f54098803f020e07f41c68eea8fc3049c2ec8dd08fbb3d5c5e48be48b0b141c53045058a0a142451741b5836a23f21cec5430b4e16121b9c39d067e02c428683728fb730ac5d48be9012e31523ecc57723011f5e20889ee8ed325c43b489728fab03445e7410f821e25142088946821f09ec087841112c50f4e1e984dc81ff3f2c31b80fe8fa703c408b47d19da2111a3e7c339018d025e03c80968f9b252413d89668f3b03843ce47cb8aae1f262da84de8d6f1adc33647c3890a11243e0c70f1e663e023dbc39508ba04f4242467b8a5614dc1f043ed87da429c33d81288f6b010401e8bc683e31ed40f881fb03da33da0f8c7b519de07c468047b583de07f40fc8cf28f6733e40f68d028f5f07c40fe8c848f5b32340f78c9c8f5304f435046b783fa464216bc12b21061adc16b45059446105c2098a3087d73d0c439416382be058c5bf400384b2000a0e6c3f10a09070e1f581cd03850fae5e28c3b030631aa1bfc37f07d6141204bd237012d1e361f8878c8f4b1e943d48bb5077e2eba3d4c3c10786352a3d2cd4917660f146b047a38f720fbc1f58bfc87af01ac12a422b87ae2e8c115439187222e9a3d0c34d00511e761cc842a8f2b499c0144793868600a23c8ccd902c230921a4c14501d60d223c7c2190996155c29e46a3808a1a8a3c6c0cf0a090a46103823705211e2e1c580c28f130e8421447878c16470a3c2cbcf19120964649478380e204441e74781893a47ac727477f81be01d23bbc04700920b1a3bac049040a01d23b8c1b703a11db60b48c208ed72e54650816918311da64c2841112f11d9e20b840f1155135645e889b08222292117c22f09aa252a3b1c5d11ca51d7e03189cd13ad018e03189cb082627223adcc6f18e6160463b47578a5e14a4943474f89521294523474b8e8e247449484a112451d1e5f084ab094e128c48b472f8e8a19648c647218956495a38fc32b1f350b9e10b832105cd1c6e260872f0c311c0e2d1843f068a0002380c5cd06711bee2e28de30dde1c7c276844d0bc91bb63fa8851082e20ca372c16917211b8e2bb821f064e079479282271c7e021c13b46e180e23bc236ec545082e4842101c20324691b4632685fe84cf0a5413346c983ca1b221e7d1fd08850836106820904850b8e18182e283bf159420986b2810714b429983cf0106434a0a7c0f502ea053a087c9e504f6258205ac21f1e4a0c9c0c981de800b155c270400383da3e7c33a80b50006001408746c98aea3d3c1b580c1066609dc110821d0cc200a408f916e8d830c8479746bfa4c219822c8cf1d1c1a08140f1836f0bba15d48c0859108c647bc091813d07621a8c20546b3897a46742c146a78a863cec91a46a58102056a1e4c02d00660e9c2a28411079115ae2b58dfd1bed05361ae84af17f5027e184814c801b003404f46a3801a249a350c00d21d11a7e00687c88d3b00347154695801a1f02278c00d09e1164600685908d0b00347794679801a450a334c00d201519960068a7a8cc300347b2465f801a368232dc00d1c91))))) (q (q (q (ReplayFast.packedGroup 6 0x3eba0f3c92119b1074e0d18ccc83930bdc18c419b9b6e3252087c10f085e10b433d85a2821f013442840ff86d6198201cc111216a00746d481f6800b074c0f3810f033606a40e9842d085e079c1cf8f73052200e42bc80050fe619442f48e5b04ee454c24d83b3039203fc74082bb21e109de78882f10516168c4bb87711045079e0cd82910072365c2bc86510bd216dc2408e5b04ee021c0f3810109cd079e2d18db303cd0a466ba803884ef15e480d41d39b1200e20cdd12b0071043e322849f0ae1041e172808d9c96255a040cc91171e05a46094003825a000a02bc7cf033900e60878039000a09d405690f71c6d00e601c8143086236bc24540398072043c02b810f0ca1015e24f855904ea24e48ca4039811a020402b810f04ea15c4002865123e2041c84f8eb300721d9c262403980721942083c651066200e43b383eb194900e601c885e811b043c0468fb1020e020402b810f0ae200143288fb1033604f414884851bd60e6c24e83de833716ec2898fb1048200c4152842d04ee074c0cd42a58b7613dc1e788988103043c7cc4057854a013408780050ca2023418a85bb060e202c026810f0ca216ec04080311f62015a183c005051a0c5216dcc69172e05743f742338a5614dc1ee41f78a5614dc1f241b5905e32b2087cead021d06861d587a10f25043e002810f0156007479b909d2266120c0d08fcb033a06d20d0c005021e02ac00e8f37213a44cc24181a1024e06d60e181b4821f120c0878daf021e06de218848a821f108432285e9090217dc2db800503ee08cc16d863903ae21540db842d021e45540eb80050c7221542828197060e20941bb430785160e341c1830d1d51043e3b391550516043c1a18307106d0d0e2d189770ee22082183c42105e21d7c184882f1a1106de21084810b6e16343e8885f1f061d9c24488991d0214b404784e105e206dc0ad865b032e1d242af8755060e0e0a16dc23303ee10842f485fb0bee16dc0028e5b1f6214cc298857b0482228421683430b460b6c1ba8433008e427c29dc1530cc110ce21985059d7e13163f381b4886744e435f4375851610843b3810f0d6e32440b48b8e85b73ec474981a9167e01ac3c2423383ee191423683751f0e00ac454421384f621920fbc645000a0c6a0d1c7ed106a104448c4163a2aa2fe202bd155102d00ce11e823280131ed43fa8ce103ee3402002c0050012015c13a816300663db20b1c00500ae00cc004805704ea02160548085091d020609e87e080af001424d800902c6020402b8005085a17a421790691eda01ac072848720fa168c7c181a305e2212a0d1cfb11cb6425c1209109036e1e4a0b1c005001210bc21685f70bd21f2c02b849b091e14b429d8085211602a4035821c80af0014217805680c314c42ca864280af19142194033893e1942004c033000a002432880398c3e3f92015c02b02c62e346064033800a02f4004c005085e00246d985f722b60aec7d8400f91ea0c244854009801200143288505006210b4083920700c2455431b40099d5a001421785050b9610b42f48107007219bc0078e5b109a45642d190050bf6178421882250426123c05d87e900660aec0d1800880733ab4002842f0a0a21a404b8e5b109a090c2f485a30fb610b408392070862123c7c185fb03ae1eb417881b70bd212042f081070066087440887e300d6455419b9099214a454c3f580390d0632ec02b82db0ce1041e2fb8fac806301cc7d540098f5a31e4083867f0d3600240188c1a838320ec2c28543098a1862004c10b001203c40e08c3e8a0b0014152c42f0c4210ca0cdc6b7033614144148671054a320a0cdc19b197a20e46648c4708b226ba219c651062e17a421985a10a623cb41768e5a8867168c40582ef06eb44fc72d434f996e2bc44208ac283cf133c29b81e6841f155c8094207841e1dfa0e4c4cf099a14dc1ba80fe800b362400240ff8af23f24924409196022bcc0b38ae4811b052482f8484800b0244046878d099616dc0028e930352038c44e80971c8d0286180830f1389001604685f70f1a1f2c7338005039217a42658433069e10d4241848101fe41a403a80a10cc103fe2fb8e670c8a11b407f885f115103fe2658870812302342fb878d1cce1f2c21a9005000a3de410384210392120424187fb0efe132c2fd85b7044a228c07f80909153222c4448887112a21cc4428493094216bc91748a78a5614dc1ee9069206922763228e7e8f1b0234241889d0bd2409c85a438d871a34646138be5174a34543c68c5091470234450d1d11cb50a7e14f8316849714ac29c824a913b023424085b711333704756920090e319142db8e7e90d314ac29c824890a700540ad43df87be217c4298767199520be648858119491f6e2968efa812f14a48e7409190be20bc0488ca50fb60a8c04b485f90be21a45bf816f183d21a60b68ca91731217e5c98ca9182d215e6568c2302d22e7242ace47213d1d9e26a876708262262429d055118909061ca8376846b08d4120485188660f7a426c13d01fd21260a18ebc811b023424546379e4e4484242408d8ca221242ad9041244a16ec31c8637011a3e0c425c33702b52126328927f1ad521162ae83e29087158c50c483d8b7a49a401447d58b7a3eea1c1cc2d1a5e34e462b8d3717de2eac1c1878c8f0b455419b881689d7) (q (ReplayFast.packedGroup 6 0x11f4201836f09f60eac05e8f8a818f02242ca8d7481170074802808b227219a418b40a59aea0222045c01d200a02240b980210116029406080bb03323c9c89090a308fa19441a18431086a0ea47c585cb0f4a226a052c01d200a022401085950d35022e11d928b065a0c62044c47f08f6007404580a5008a0e0c0448eb5053d0296045801d200a11f43288021018e165475680a4818f022c00e900508fa194401080c7235613ec66e8ead09160a440d1849105b6217443184a710b5031e00e90051d5a0a44245847d0ca211fc23d8431085e031c0318342818f117c1ec408b803a401423f847b0722011406f808b0176448c90e828702aa0c62045c01d08fe11ec1c8804501be08041038089200a11f4328808b2356067c0e4845f08ba08f414384fd0afe3aaa045c0df04d6031c045848e87230e440aa831687230074802916c8697201418b429f8e520a1c0e441e78af64a2c7ca41d3828e3932087c1e700ae104c51940bd88fa10b421785912036161427d852909be1422052c4fb03a5008600e839f1d5a3e9a00ec01d004211f405e40218042029420f9105160d029600e8021085a166429584cd08fa1632010c01d004210bc23e842d021e007423e842f014a051c01081af00b209fc2ed85a3093a16e418b41e7882e015a0cec125035105761c88c28814b0074052802108fa10bc216810f821e0e8c14f410f8bb617ba052c437003a043c217851b217e0574010810f0a3602941d1801d1ee635d40e9415d82ba05d2087c1e7003a008423e80a5033a10c40878d750c4e074a0f3c01d004211f4052819d074610c4087842d085e1edc0f3829f8fba1444107831a83cf10bc2c8845f03ce074c2d183d9052e06ac1e780511a89043e216842f093e1b1c1a584d90bb60c6c1f5829f021d0d2e28885550b19067628d8d7508410296010801d08fa0d2c09283dd085a11fc21783a3093e0f6c18d80a50d7e067c0ce877d062d0f7685f819c869705cc01083a3003a11f4218812508fe0d0e6368c25189e3a1c3e141e981c242620e0c3b90ca500860109105003a10dc23e8021081a0bf4236851b084207a424e8f1d0922070466f41e9885a10bc2108f1d213201ac1cf8eb90696083c294852d1daa168c22d8fc883cf1a5431f415d88be079a010c343024a0d0c23e843707ba00847c4819a8043007421882bb025605cc224870f0d0e1a3423f847b0f8600fc017842d085e0c1c0cd815d0eb6062c2af81e9004213822f7cf0f093a0c5a1a1c01d08fa02f41a145b182ba1d6a28dc49b003907a60f48dd7001100860108654886f11f405e801c800f1c3c003868c804343ac1c48d64803b17bc01084cd0996007420f847d0a2100760108001068a17bc00e839f160e0a140fb910286ab00041a28fa103ee1082155c85b116212ac45241e787b213ea010c47d0bde00740d486b7004210dc244852d0cf2066a010c6b7003a06a423e85ef1c52008423d8343055610cc0f38f6d00d609fc28d85db062e16f478742ab803a06a42f78ccd1b121d9a102cf810cfa009e34382aa804338a435b801d035211f42f78ecb08f616ec31184470a520d540108025004e066c2d88511040a01ba35fc58d0eea38322f7d02708fa007432785ef22e6202c8e942cb8cc20b2a34ac5d707b119e621a88490bb61632275c4ab0e9d03ee07d8ec08823150c90943d782563c12155c12b0fa500ee1cf803a832f15843e2406f8bb619e202bca4d082228e2028c06f00a20c7c4e3401d832e0aac00e90b907ad00761eb8ec1003a11f480f8dbd0d2a193c830912b00ad0aae0cb83d7009a11f42f7864f088e46d415584eb08d51ade6c48e290841065e0cb848a8d37100c22e819c832f065c1ebd1b70ab9065e34d8197032a021c1eb847d0c9d0f5e2eb909706723ec41eb80c68d371a6c0a38daf0d3617bc0c6818908fa111c235864e8d3711f48cb864e8d2b175c2e8864e8bdf18742f7865080131f8c0044683912e221c253888a89c335342708d12829f01f40a746718b7a3f3a297c4cf099a14dc298924284df14a4297826e85133354635816517350a1e144828700e90f3e40f83ce8cdf17241bc46399fae161a31bc885082e222a313cc6d189e05e466e461f81c23b222e5c93319b116b642986948b1b0e8c80985108b0b0e8c39e42a5854a3352282c7a30f7a1ee213bc5051849060e06980d917cd0016756800480c7313c66e818317ad0016002806304ed00162c280051f21161621080050c7616140318fad033516160318f988abf03543f8455d877a16ec18b43bd877a0c5a180d14d229205ac8a542a5997e0fc45e840639d5a00142af855d0e6217342db8eaf0a62108478585a305e21bd40d48595054a06a42108ccd00c620a41808cae8abf001489f8eae8abb00147d4455784ea3db2284c50919bd144e02685bd1f06071e3ea81c7107914160b68cae89ef2b144394037927e253c4a180371281139e14e802889c316046a444c58b3216842d644338f2231b21f5c55d108a10b41f043e582ba057c5d643df8aba09221eecc6318a61604630400381a2000a1e7c7d713c10eae4928a0c871b16cc313438384d61ca21bac2091da90d0e0d4819a866310dc4244307974e2edc2c08bb284ef00c413a827685ef017c02d8484857730a461c858118650a963b38ccc852308ec8a24277800a) (ReplayFast.packedGroup 6 0xd2c74b436b879a1aac280821919150c1639f8657076a264a16ec64d05420dac0e083171a8234f45a28a0b05ba296c4ed8a71136a112c2288543076d0b7615081c1062e34ac1658b451a7a2d1c6a085d3060a0ebc16e90b507ea283c2a183e287eb088c90c872721190f8e4fd899b07b7112c1dbc5af0f0d0ebe0e085d30d5d0dae150864d06d6173c26681c105ba0c5c69582cb216a0f340d587d90d9217d4768844486d719342e781c10c060c5c695916505950d4653789d7130a19bc4d841e3a1623f4c0f1836b0cbd0c7e2e785b51fc109062a1827d23aa18c20e3c36b1f91070612081c105ee18ac18f91f104820cdc18f83db0482070418f85bb05ee05440a9849d1f621e0c8088fad038e226218fc241038248b218cc5c1075d0c4e2c6849d0c9e1572120c241038249da120c88b0482070450682f704ea191c18981551aea38dc49c8319092233348dd810f0b4e0f8c2e091e50c261cb46b983b71bd90c6627185550b950c4e0e08647048233740e08ead0ae2120a07fc5dd0aea168c07f8400860b17242e38a54850f1f3450540c181820a1a163c31324f10a86507830913790a1e2be82871e290a7617e830524f2252212ac319195d070616381c104aa12047568fa7063e47c46ba83510c9a0a720e0c2a104aa12048f88d75091e3ab47d3864d07ea14dc0e044839422283c505834b137a150c8b8830904fa259a15dc59d05750ede18e8668869727ec50884ad13dd0cc690d8621060f0c1c6554255863e47c412a429d89aa358a12ac64d063e35d4756842107ea090412a8caf09e6199414e42559d5a0c7c6ba864d0482122c2108ccd23760f8c24783b72182124429b85330b6e0bf430c872d1ae60cc42f6834b04a90fd602285848663462c0cd8a1b14de15cc720431f91160a8615086f502aa09041508317063d0a860aa84810b6e120c15085e9066219341edc3150b190cc6326824120821634310833107ea486c0a98d8907b61ff440784ad10650fd611f8deb11310f6e289889886a335d41ed43078eda2e6a14ec3db1aaa0c24111c9d30af6276a0ddc223053a06ea02bc75f00ae09f43b44255a2720aec0e0424184823e62042cead1eda0212120c241066e0c1a120c2410bfa40148828e9301ba3e24183831d031a0952183ce9300b219a412085fd0bf6401488286f5062e0c3469d8d431a16160450542bb8b42185c79642419f323a4c02c806b048206440c690330383174c24781c11d010a9e01e82a684ab35d4247848b23e214b429983b7086210b432690c10f92462c2828fa305762922120d105048101de29880770815090674980dd0482475c13a806b1aea2cfc12a901a859726f4508832112cd090612082c7800a282a120ce9305960d4459f827500b20c1c1fa82c70abe13d4120435185963a4c02c86691f1240141a891f1062d0d462458e3708620d42165ce9304ea17a432685b1167e176c31081531b820b2a2edc58d0c9916c68f8864c8b1b12749064585809614143fe457b895a273a2b9ca6f14ae12b4524455f82a60544278842d0f290d461a88559879e282a1d1c49d074515562aa848c860f174c35c42bb857616c418342558aea09522aac52d0a660eb48a3454f98ca05e4621417782ee32ca0bfc17f18ce061461d4529979a05f463242cb8eee0b2a290c1ef03f233d21a8c3511a4d146e1e789f3081e2792284c001068a19ea270c813142a496c51144df805e00b45c044d98b32168438141cb8412072a23fc0711595117e10682de87bb0f74669445b8f1e08647634351976634746198d3b06a231ca1b8c5990b3a18121a8c3711e520d4221bc401224a100a1fac29920010fae6838bf104b233f21f1c54314690f7666e84b9199905fe0bc817f188904ee2f585f10276430a0a7c14f0d2e42aa14fc29f140a12844fc43db917e22cc25688a487b3112c3c343c581f216b21dfc74714b624a42578a4c875f171452d43ab80ce28e21d4c5af052a18c20bbcc6b02ee312a1d1cd71091909de13b8cd8872315648ca4389875a0ecc21043838afa1e3a1bec1cf048506c60d8925686df039c7b642558ba609521a6c1e5058d0d0e2d38f0c847708dc11d42678c1e099a17fcf4305fe2502196ce571f690c7e1868cae821f043c5374311860621ca186ca0f11160bae187899a85b70c3444a894f0616269211dcccf19aa12e46634237846e08ea14fc4a7094627b2148c3b306a6335211ec2b9246108ee1fa8cd0846f12d425b8cc4840f283c4a483111115080650789bd0606266a0d0ce47024a15cc3c240a3814606820f3ca39012a254a0e9c555226d072600083c5077e2a72070c0e10851067e8d389b28333153c10a8630818f00041c4837d16bd02f618f8520814b0114025840280430a5431a401f803e478a00ec01d0042401423e9041011319445834021811200742dd80a5017a175c010828b1e22467c8b94021818e00740108089017a175c19880a50b7646d440d847b046e1f547748488818f02242dd80a5017a00748da847d0b0a3ec42b982eb1c8e45ca010c089017a175c19880a50b7646d440d8913003a00841a6855903ce49b41f183af0cc102f6044847d24ed029624e8088811723cc56388ea8113007423f847b0112011404580a522220a1c18d4089818e022423e8651003a022c0e9802108060dbc2c28cdf003a))) (q (ReplayFast.packedGroup 6 0x78c250851b0986078c060829d093a108428d85c90b1a0bf42dd8151059611b413e8495136e0a547b1896101fe278c7ef83a509110b4e14e81530182078c24e90410b7605441658ead144e104c25089eb0842125413e84bd1ab21bdc2f48849038f1b5c0e3844684fb11b421f82531da2407c6a7845718b9054e0a9829c82cb12840aa8fd9093a0b4c79e848d2372146c21083a504fa15b46fb87430e8a1b7c32c83f3098611b422b8253203e31745c58165187909f64f58951092a09f2169c15507450b2e0f180c105a627d423882cb053a12747568d6b13ba0e244f9851b092a00146ac42d385960a7432286f4859703040f182cb092a3ab44ee42cb818227e40f1829f1d5a27cc91a87450cb2146c260427d812a09f214ec2cb053a2662150c6f105410a7616589a503c60b4c25082cb05ba267c1ae82cb053a0304146831713220c24698837700da01c40d78caa85bb494414e42d38182265c165c2cb245a0a72165c2cb14060c3c14e828d0e0226ec4b289ff042e150c1d4814b22b90b2e16980c105960a741468317014228940f184a10826132469b42d3853a0b2c0f184a105a60c5c16e922d061e16bc3808b43138225a48c282e59d5a279216ec2cb03c60c3c24b84a10a86104c38d42d3851a0a72165c0c113ee0c3c060829d1d5a27742a6828d062e26e44f98005079e108469a8d37168211441ed429d853a266414e89a5053a03040f182cb092e269c4cb89a11bee1cfc32b8ee5133a1d1432c923f23d90b2e06081e3053a125c4d38997132a1cbc6fb42a18a02104214ec0c103c60bd414f80a1062e19346a040c1a2560302114c5c10b4e08a213ecbb30c422ec2060cd971d5a0302133c99106122692060c0c11aea05540f1864d062e099c4c88999134a128c1848d4084cf0c5c0a580a11a82128c4dd8a0313be27fc14a85af0a9a105c13e8ecf1a7632bc4b2831d0dc2475c0d740c183c603046cb8951134e0c2c3ef831b145a099c24b89c71e060a5410a872d1b3e44bc17440c19b2e463c4e389a7052a078c516849721f21934780872d1b3e35d40a591c505ca25bc18e80c0850f0a1c51640ad8156449c0564287861e269a133c1550b72402212ac5772315090617e927905fd08c610b83210b25088e5da8d3f02d230d210cc5a70bc9078e445805783c6015c6ed8e468373209c2ea85bb093a35ac6d984f1037208c20f1c057051a015c916899b062e1c047568201225610844de8a0f14160f3c4f0896713de16bc5a0918483b3167c301405780ae222a0e9c64f1c75054e0aa8152838316ec24e843e82a712747198df880af015c0a98155093a1e0471e88f90c9d054e0a981c1109e015a0e0c153040e193418d828b050e342a0cfcd3d18b2114c6a04153a31e015a076c5cf0aee15140ec4057937a03b4189805681db015c2dd80ed093a0a720a8c3bd071903b650885d300ae16ec0e080ed0c061e0424e8dbd04a503b6076805713f607042dd80ff1412174c2dd8d97093a27bc12984d90ad637242808ec1246103fe19985d3079a06ac3ec85f90d920d34768815281db015c0e089fb0596174c1a880ff133617242dd83790f36260c8208d9701da1da44bc88e512e503fe2e48def0e7e1aec2e984cd01fe256c76c920e81ff37bc39f86bb052a49d417240ed9c6e126c77a853b0b45015e02b80ed01fd043e283839c81ff0ccc5388a6f0a86276c18e8989222e26d2076c057063a03b44eb89d313b2158c2e483051bd903b61508057063a03b45368a590b9237bc39f86bb0666067a076ca0b0612015c18e854304fa0ccc4be886d0b924994396405785ba283418c80ed14b620b441889db14e229bc30785a70a860c2430a87350e661c1437886ef00ae29ac283856122fa38b48bc86fb09da160c2f281ed026a0a541ad80d9249d015e0768a7113b60c2416e8a6f00ae03fc0878a71141a169c2a186150e661bbc0a88734838f0d142854151949a15944da85770de21bfc18c85dd03561aac2d2836b03c20764768821914ca074c51c40ff80ae03b453889db05ba28342d383190c8e070408780ff1369043e41986c881ff29bc2a18a5b1d5a043c2108b6907b2357202bc0ed14e2276c18482dd141a169c53785430c8e26242b382170482052c6ba8e37223a293402b83ab14722da46da40ed941626f407f82dd141a03b452c8a690542141c2b58a4b1d5a35d451b814b0a8a05444c3921922e20d5c20687070d9e480a0a8c3211afa0b9a076c0ff05ba283418c85a70a860c2430a87350e661c1437886ef02a220244068a550a0e45e48be8e2d0e0e480c2f281ef026a0e0407641518612169c2a186150e661bbc39a87050ac63ffc50485070e0e113c2f240c19d5a48648b8804b0dc20e4c88180c104a903fe50582dd141a03fc4ec82a10bba150c2d387bf0ac60c6474b834104461ccc2ba83b31aea1bbc0a881e3132614043f285e7081a0b4c203868522a103fe16e8a0d01fe0a844158319038226cc2d58379130e0f340d586c90a023b446aa895d05a645941a68153a03e111207fc2dd141a0c244fd85430ac63a5c25685dd04fa13341d78267069615d48c08ead1aea16f41d9815303c6168c07f86610a1e071a1d7c95b0f4e1b244d642678bba169c1a087330dde150c13e856306323a5c1a5857523021b244c08feb0896099a1a5c5430ac6) (q (ReplayFast.packedGroup 6 0xe7c6c483548077003400083450466071423e807700762c0403081c920821934002889e80c301840068001068a229a030c00d009900ee01d800d0b3a1664300804d1b7a38f2006c1c5086200ec2ce8599001a1804310903900c216742cc800d00763604300403b838a17dc583400d838a01dc2ce84cb099a133c2cc85fb029217f40b180db02f60e7c006847d162e4904063803b221617f40b185fb03e714e4295824700020d14265828082f7036c0e285fd02c617ec03b8001068a14dc265852b099a1344267847d043a49040bd88c111862c9c20f914116ae444c88d83e1145e2daa0bdc0011cf62c6206dc1c50bfa133426780db08fa4904063839f02c605240068b170bf601dc2ce84cb0b3207cc01dc03b008e1d4c3a8800b24fa07fc0bd8ace83e707142fe80db0412058c00083450a72132c29581f2843b17f40b185fb00ee0872104c59920d5036e26684cf038a11f492085fd0bf6058c03b8001068a132c10486fd01b62c9c92a88c0843b00041a284cb24aa22e2104c1c50bfa17ec03b8001068a132c20f924b118507161649039060a0b5c1b8416d84960004265822e82c700041a2859d09961664104821c823b13440e540d995fa036457740db8b3a01245ab82b709890246192885880ef000c0d4811d00ee0c4c0b68077023a10c4048883f08f201dc0b6811d02c610c404880e71eda0eec58e800b107e012400084cd099e490458385fb0bee04b406d81c482db047403b816d062507ce123882283b7197433382b082db047403b816308fa133426792410002039c0b6883f163a36f48898f6d1b620124005812d077607cc0e2c51715f105b603b81c5023901de0b1807702da076c14f4077809a01dc310852b1c9d01de08e847d02c614dc2cc82d30576011402c80770936108a169c32116063a2c26684cf023a11f492085310a6e018416989d080c3167403042d38e8e102c02282d3062d0c8608e8163073e3dca0e2c4311c79058e08e8163062607140b1c003023a11f408e859d0a6214bc0b1816d16223a2c581874713a23abc32186210b29058e08e852f064217ec81c8b1d065a27440b1806b0109058e2d0859d099a13440b1432d8e8e2c0a190c11d0a623abc4e8852f0e8e2dda189c43120390c2e105893a838b047429b905120b5047608e8137800606a208ec2c90996133481c81c5060a0dc408e8ead065904762ce9067023a0e5c2318057026e2b6c51e8a4115590c161648dbd207108be5758af3151a08bc58242d78f6236ba0f9c1f305ad0ba625184a70ff10b5e8448b2885a714dc26884cf02b2186a14fcaf315ca057c56141f383e607b4584428f80be016421540fd81fa1a92140d255166e252a12bc05f00ba13fa096caf1025a2b42111c90911fe11c448041cf9e660f5a0d0c5210f6505be04b82430fb637a40e7416d951a2bcc0b48ac282d70e4c0b540cb995e0c2c61240c98196449c064416b87aa3012049c01d0009000e04992590005059612b81648007000c1b081a10dea0c4a0b3d08f06e60a3a001c1a10dea000c189900505d10556111815502de05b45c3404f809e0c140b3816d181d05565d6816b185d013e6388c2f02c234fa001c29f05a60c4c0d08093089205cc6928d0b03f2013c0c4818d2446062c62c8d2b185e2fcc38782d701a2000c12d868f1d1e33fc3549019044a0a02027c1a1168e024c09285df08ce3e240a3804f02a90c4e14f83128633442c184431385a60684657430b82be31b2184ccaf173e05a46124305986a31d40af8d3e85ff347468b8be71a260fb463740ad9c7602b2058c469016210fa14ec2dd0885099e14e8c9684af095c13342f599f6341412c8bec838f329c0e38caa8343024c17a8489077214dc6e081a10c9a193c23c85b30d3d0bd604982f508fa0ba217ac1a10d690ba66c8809285cf12e411b42dd8b2e119a169cde501410b2e0988c1c853f379418b41b99e8606e201ec041007a2f6a14ec6e51829099e12d8bda82e341040b840a18142099a13ed01f0862119a120c51b0ab108de1c5843c838f12e465241b985fe26420d0c09322560cdc092919f034206e438b41a1824a175c0358467034217ec6eb41b9824a1eac0d083610bf618220b8c21b0ab6025c3ed853c82cb33c45f1415598e20f94617415382aa08dc0a94155881a08ec3108cab0972329a0a9ccc70c4232920a8c6410e02194207fc0591531030624e855d2141024e02b815301fe0a74500858d02a2191414e80c100ae16340a882fd01fe27b44ff841302a628040b9829f140a055471b8fd9029626ec18a8d9312ca36ec4fe8e410e7e1d1434c86590126130a0aaca0513da27fc2098a01093a16ec4ef8421092a2d8c0aa843f1c2e3564768901f1a9e31741c0812f10f611da0aac46d0bd235dc42481c70ded054e2f080ff13fe0a74060849d0b1a05443278ead000a47c42108e17244608ea0a8c49d0b761e040aa83bc81ff03fc0f182cb053a0304250849d091206e475683891ade146c6af8d51092a39b207fc15101fe269c16581e3053a03040b289910b9216cc250849d04822684209870d0e8a19640a989950842125413e8d7682a712842e489a10e1a1cfc34c8413012636320a8c29d02a60c4a07fc15305a63ab407f40939c6e052c24e846d04a604146d7847f0722024c0b840ff859637dc3a286590182) (ReplayFast.packedGroup 6 0x177c35581e5035615dc0f0822106da01bc33081231e4501d60f1885c80ab016402f842b0359004664a81a900223252016c17304c90046691834d18a60d540b980111a3e051c0168c6f01ea01545f3804501ba1a8c35080751a3a345c1cd84591a2639f43628691023501560168c6f0022347c0a3834d18a60d5402a844908b2345c02583950d42438406680eb03c6347425b84a11a42053c218815c80ab02bc01680111a3e05cc02a839f07360e5417f4055869a314c0168c6f0022347c0a3835502e6015403a90e1220a03345d38d1d07de3d547e386751a421a2c387835080ab00b41a68c5318de03d40b9804b00b2345c1f880550d1a044c72c8d0280ab19dc36190c5214e04a45d38d1d2052344a016c0111a3e051c1a68c5306aa062c5f3802d1a3a0fbc02a8c290862348421a8333096e344c0f18385089211ec0048347174e345c025909a80ab062c5f3802d1a3a0fbc0c180111a3e0d34629835502e604ac078837f1a2e012c1ca90e1174e1af4862402d831a34340c58be70022347c0a3834d18a60d54075839f0d421fdc03a8d1719ea09b422c82611bba1e5a008c34d18a605cc229811918de062c5f3802d027e30a438780110d121a3468e866b0cee01540828ba680ab05cc03c80cf218a0fa47b383bb00060262016cf9701fe0464637834d18a6114c097803f06aa059c02a81af213609340668ba71a3a00b41734119869a314c2298173023234741a68c5301ea0194344867f02963e5c12681610659046622984b90f15015602a834d18a6114c097817302ce046434886d3049a3e4c23a4167831a34340c58be7069a314c229846d06aa30a407880111a3a03ac19e80750fee059c67a826d04c21e5a089c34d18a605cc08943558f5632521a8c431185105866378c2902c205747b98d20867b30a41bd839f07320e4c68f8d131a2e04cc19e83f1089e0d7c366834f8cfe000c084434d85b22f9c09c81a9035e407c614818918de348c0b980cd01c603ac5d3815d1a3a0fbc93d90c91eaa34846898675085a1a0468f81331edd0b6609c82d88697090c04b87db08b5044607b8139022102de52780b686670eec1e18332866f19b43758474866747645d3432d9f0230a2190c30311050a7607986e8820b01c47b98d2121ca04e4082849118a611b469184b508a60a740f1891e863311845e042af855e119a188c3111129073e0e7870e82cf011c74d40d981b2407c0b3431392ee16d4272902306ea4622187c40b0f3a1002185c3f70dbe3c62087c561021d0c162d385c11db506fe2558323060606fc171872d0e7e35fa17bc6450c490b5e2e881c485a70f1422142cfa022122a144c2891b5e486a165cc21177205f460642c980d63b2215cd0c11a650ad615c862685030ad414042c387620da401442bb8632032a15ccec900c50ad625884b313d90ac61d386d71fb90a7e30f80628503281425789f882c7407c6e9413b8ed6058c1834001800204ea12bc00111f100ce0008032846b000411a40838002020a125c00121bd092600082b8848f000479c4245800249aa11ec0011c4908de00091a8846700047e042318002459a117c0010e71087600090a8841300047c141ff80020ad20fbc0011b1507ce0008fc283b3000478941d1800217ca0e4c001059d07160008e8082ff00042d1417b8a86480a0bbc0011fcd05d6316858923d105b612e8e4082c70614621412d8f76113c0b140418b4e47a439986ef0e6a1bc42a187bb0aa2065c7169179008207b420c812c82c7170c06d41498a0e04d62ef8ffc825b04d411b40c9a03e03240ba411d80023a0a073c00102823af206dc56123bd031e65280c710ad0366000823c818f160404040a382fe05da04ec001058502260008f3e80ef00047f8406180023c3a026c59b03b100ee485830f11d900e618183a8801f15bc118400987860022006c1350595002606b841a8003409c000800900b2396472f40018012000412b804b0092011c2ce84cd12260bdc56d8f4d1029002624e800900020222005c00f10b1000600580ff0001002e00080098b320aec0d440018002407c004809d0c5d00060008345001202747af800d158a071400585f700ee132c92588788017002404e8a5e80130274000834500c20eec0e284cd099e166401c85f70012013480f847d001604b428b924115f100e6006809d00c200041a2803b046607dc07381c50a5601dc2ce85390b32180481f824509ee050c01c404d8076013204ec1c50bf62c1a01dc061013a0f5400685390a5609240e2803b0bee134426581d102d900ee006803b0a7214ac030809d07aa09240e2859d099613442cc860124de10c4295853904922b1411589408077003429c852b00c202741ea8249038a17ec2fe803a813b018400681c500ee00041a284cb099a1344267859901b21424218908f2482031c08e85f70012036c56281d11c862044051809d01de0d3a08ec00d038a10c40638077023a13da063c1c500ee17ec2fe841f14ce031a08ec59d099613342cc830b0c01036e03b902b1609031e0008345099649544614061838a031c030804c818f071400680c7073e132c26880db03a23dcc43440db838a2c1c2fd800d086201dc27b40c7838a10c40e28b070bee00342fd807720e621d443e88772056105c5b34061a02238f201dc11d03e50036006803b038a)))) (q (q (ReplayFast.packedGroup 6 0x1d40f184af1fe9036e248849303c60052025c035020a02e40d68887077610840258859035222242578cc8809717340f184931112012c2508e1c8173036401a404b8daa195c2858ee5068a0c4c4464035801e497402583bb0842003c44381ad1126222c2eb8545006a11b423d80b90a0e170c8b487150dde08642f285ab10fd02e62b28545119a169c2498efd242e1cd442c86d70de20ce487f85410b0e21bc1a288c104f616f41078866806b175c1d385650a8a45ec2338357006a233477e87350dbe0fcc2eb84a910b20ce405c886e806b170c01a40b9919a3bf414681910e5a26fc57d915e80970eec210800f110e0e9c0d680050096497444480b9094212bc03a40b984e2356c23888ba80970eec0078887035a22d450684a1024100d62a2850701b61b3c8b4400f8b1a16ec24e800e805347e421f400f805206b4443803505fa003c44983bb0842024c445823b1ab606a4238848b038222240c4818d08d500a60d68887006a0bf400783bb0842222c04984a1095208ec4448859032202e2007c897001e12b4259888910b20d9c014400f9126225c2e083a70a8a21841328743001e1bc490185010a0e0f344474035910e15940d683bb0b66012c24e86230c52191417e84211116070c44b817f1fda0d5c01a417f874e151436f86d90e861c447208fd503ca223c28083cd001d00d630685650a8a080c280921302fe06c4388888f1ae61b643868e990b1e00d40d5886e84070bf42d983a70a8a080c44485c911ca09940078255111d003e0d7886f058e003c44142038ba211f40f0d23b049211a20e1c4a1094e12a445b88590052174424591b708fa08ec7db8466821b1c94437404b8ab621944438553111a131c08688970d06012c10a82571105012e30683a70aca151429a870b0e861c4c6fb92571c821cec444831d0096223a086c6450ab6070c08681af0021070e3228f9c835b0eec3b34191831206449384193a2aa21ba0bfc4130b8e129c91c40a98b7602a20afc40f0e3a109c25e40ff8b4e11c407f4121884219446b140ff8942377a054c49d0029023e86785b7013a1d8a037c15f195501460288e731219017e09c8e0480bb19141c6404b809621ba02dc4a3120100566e0848b091205fc047801480b317442db8e9501ce135a02ac2170071005600a81e0809700540374049802a0b0a023c0150691011600a869c80530054278401b802a199200cc0150cb5005e0148015808a012c054840300aa1d3410986f300aa1d3402b80150de6005c250823d000a011a00bc6f300aa1d340018764802b01543798015008a012c0548403103a0b3c3798045009602a420187f901fe101200ac045009602a42018059100e0154022804b0152100c00d8019002a005c400805d0de60b3c02486f3008a012c0548403040501263798045009602a4201805b0092017c24285f70bd213f407f86330ffd01760c98045009602a420186f300aa1d3402b82cf1ac638ec3d740598386011402580a908061bcc02a874d00b6016402e805f0ee61dec0908df70e8a015c0d68659008e124423691ec83271bcc02a874d0326015a109c0030ec1064e0e18192840703fc16940478152012c02280470826084c18c41938326011402580a9080601541108760832708f437980550e9a016c02c805d00be000c3ac87650ef21dec2d78193040508f63a6805500061dca0e1c0030e99064e02a874d0932097a0a6c2bb04ed029614b82cc80ab015405280a99d5a0a3a02ac04b008e0154232817300b6016400b8015008a069c0e1815b0152016402f842900b605cc0d3804b008e015423282d2815308f405440559d5a0152054c17305b9015602a805b00b2439a02ac0450152016c02c804b00be10ac242840311e20152054c0a9051e0292054c173008e011422081c308f2005c00a815b00aa209c0828193108e20643cf814d1005015602f8059084a011c02281c3002a02a40b9805508621f9c13682cb0dd90b760908807095e2072169c04b008e33046258cd1080a39aa167c74d05d2015a165c4ab09661ff2136c74d002e00540b9815b008a011c18382ed2019015e02b890084cb158c31c42619b3a18b20c9c32f03250536059804b008a053211ec5d9065609820c9c1930eae08f2130c2971cc90886413804b04421dbc478876509420d746a8840f04bf3ab43ae42218952134a109c4bb1aa1058e0b1862683cf10441e3811481b33ab423e85b701b21d8a0f2c5652409078608084e702b506be109886e83071c9c1874167814222540aec0a1064205720b0c4b30ada02cc18540138a9a15b43058493094e3a8439a872d0e6e1b5c36f8d730cb2366c74c8e191dda18b4009825f0b1e1c220aec0a110e5053e2558cdc825f0014511412389561be208dc46505ba47cc21f4119810e453a089c5df02fd01860e1901f0595008648085bb093a0184710922505fa222c7568489091602bc1d985ad0412008408991730aad00862df8a11137a27bc010899a80c3222c2c683150232163424e84890766122c2dd80610236177c1df411b92021274245858d05da04640d484891d5a46e45cd8cb303ce0c9405a89668233240424e84890a663ab48dc8e13022706a424e84890766122c2dd80af22e6427c13a82cf1d3a0c02082c47d000903d62f09276815f16ec24e82d323e1026614b81c480df) (q (ReplayFast.packedGroup 6 0x19469f868d0cee43147b98bac805f00b401380251a7a0024617802318b211bc01e91a50f8100b601380251a7a350425c8d3b005a0dec1c0807b01c100b60128d3d004e350425c8d3b008e0fec25a8d3f195e008c0cf804b07d20ff41ff8d3308ca00b41b2812909d234b41e88182805b0094011819f1a7a31640048c2f01e204ac017803f0d9a1b2c362867f0dce1a44085847700ca00b469282d50ca9012e0048c2f0046316481080c518e20f940bc87c0808f009469e8023033e31640048c2f01e204ac0b98065069e1a22021c02318b2002461780f1025600f40844027804a008c0cf8026805b05cc73c8cae804f00b401e80251a7a008c62c8009185e04ac23a80270dcd00f60128d3d004631640048c2f01e204ac1c58387071e00f469d8d2d1a86053402381170d1219fc0218e8f07ad010e26e83d307a20552016c02d004631640048205185d00b60128023033d00960128003001230bc0118c59005a009665790cb1a82009469d802317e6469406983ef120212dc6578d3f028e36b48d18bad1df203a403c90c50ce610b43358d2d01360e141e08fb3045500968828cae801332bc012804b1a7e32bc021813f0046350425b805f0012067c48f81a701ba4692004ccaf00be01d45d68d41009634fc0118c59086a34b41c2800921962fca03ac0e30109017e0258d3f1a8212dc02181e28097010c2188d3d0096078c027c4b91a81012e2188023033e32bc21d8d2d14862eb41e080430936277a021ccaf2446012c69680431a7a0e1c0118c5918e2350405f80431a7a350403a8cae8087013c0218c70809f10c47ed404b886a10ec0118d890235010e9118cae804732bc088804b0006017c69d8d4100862fcc1f780228087012c617821d00fa0f946384023804634f4617813300be34ec1c58139034a393406e80e300222fcc5d6804f1a56096c15381f903da010c692404f80220acc1608cff03420964153404b8046013c2248d3d00be34ec1c58d41097230bc025829d18e1012e011805f1a7a30bc0998d3b0716350425c804f089204e40c488591b5a2eb403e8337009501f60c485491af2491a025c05f1a76035c0118d3d026600bc1c58d410972013c22482bf17e601e40c390d11a5634b4159804b0879017e02f8125009d01ee1fe8d32809f013c59f8c71004634f46a0807b1a7612e4480817d05b22fca03dc05f009f2cfc63880231a7a05cc0c78bf300fa01ec617804f011e0f94041848e811f30bc0798d3d026601f40b986930211013e6388c2f01e634fc0278693223101ee6a080231a7a078c03ac4b9004b093469d4023833a04e459f8023024e063c01281b7185d00967c48c7101e62fcc03e81731a822eb41f2809c80472cfc6388d4101ee30bc047807b21962eb40128bf302fa008c86283e907e20ae2011cbad17e6033c1f280230cea19cc03a866b1a4a41ec7ad8225039608aa03dcb3f18e2023c5d6807b01ee30bc1f280ef1a8205cc0c78bf3013b033c4458889094202da047c11f050901d634080ef02620422025cd2503ea33a469281ef03fa33fc0d98d4280870adc67f403d87020e1c699833f1a5900a64fd84b11421003600e800d1ca2010c025400d8bae0074021807504fa283444580210052093c4808449035246c404780b900563afc1958201229e137c159809d0582099c2178439190e00f40068ca7194607bc2f1838710ae10f406687890fd102e600e80430042175c20a91b0811f00740218021011e0c5c00e80430042175c8f0408f803a010c01085d723620cac00e8043010a039475690bf0042175c8d881a900522404100914f01fa0b046328bcd02fa0faa03ac01d008638bc025c0210ca1010e04780d8806b0bac5074029a2aa259a00ec0031115004e0d78890801f003c44a80291126010c0078887002600d4103801c806b129c24982288027221c02185a7044a004c445401d8086003c01a8029110e15940d6854507763a5c25984ad10b222246c884210c8e007469d4043806a225a014c035001e221c1d38565035a012c014846d08fa010c03388b300ea12b46fb88e502c21d0c45d80ed10dd019e253849304c216246ef40438c160e9c2b28545117e019c45b84a102be02e46ef84bd03be233c1ab858b0dee14042e78ed70a4e1b7c378810c8053012c2db8035001e221c0d68029117e010c25088b701b61d8a021c067117e16dc05c8357008622dc2e8846901b7019c2a28881203e107422282b10e6902e61d385650a8a0fcc0f386db0db2140436a86570e22142c1e581030c32161c1a288c7045a1f2c435404380ce0d7446780430e6a107444040438b9e16dc2b285450de2160c28086d08053012c44383a70aca06b40148449095a37dc47287430dbe1bc41f9817b06ae14040218075117605842e78ed710dd010e2a284ad0b9209946fb87430de205ec0fd83a70aca1b7c1fb80d107e60d6402186d707921cfc32b849304c2040c285847303b500a6444804b0b6e221c1d381ad077600a424880b109661d8c09288588163159405887350e8605d2058c5d10aca1b7c37883f302f60d5c28081e080530b5c2e882530b6e407c058802901f60c7a01ac0350097003c44a4035806a04142db85cd110e06b42a283bb084202e406d804b0a0245a438986d50a160d14222901f02fe22242b484a103ce115c62f417f9166) (ReplayFast.packedGroup 6 0xeb46cb8bd30302312c00c81271ece0092004cd97008a3afc0d4890110b223f46b583ad090e09142dd81f70bba35bc152849511de002448a40719ada3e6c299866280bb455402e804f00e2022a02ec49d00b901c6027807100ff013c4d3407d8122225a038c323132101a649e8d9514a5013e004804f00a62834449800303523ab4034849513cd014e02980851121014e2e98003015100a601484a509562812027c04f0012014c4498003015202bc2eb812e80a71914060404f809e173432281c50f020bbc8ff404f809e06a40028009141a224c8f8849d1b2e01c425489f4809f002400188930b9a191417b8052801301f400180f500120a34441400980fa000c445800900fa000c444889108e2171414a82e100fa000c2d5808f110e003c0ee849f00fe223402787230d620aa2047c0f5225601f2004c07d01ea000c44880092256003a004c5d71c763fa40498467203e002200cc019227502166cb80839d5a003a03fcfeb0bca3f44446407d81ea01e62ec80a880e348940ac8ead1ad61bd4055838905120cc40a1823a80d312741488d6a80cf0c540dc8006801f003c44240198032044a02ec0b50911013e17e8e21037100fe00188908073059417a402d8a8600e200bc1c906dd00568e5848f0772005a005c317007d001601d800b009e00142db85cd038a0054322805d05de0ef200ac03b000a241c08289010016094c2e685b7009e362447e890b10b200b46de849703d618141508734800b00ec00580051c5e00542dd8650802b175c00a40058076241c00288ff1212002c6c488fd1202088c20981dd1206398447d842104a23562027c48b0017241c24d88fb12021274248803b001623f402784a100ce036447f400b893a242c24d88fb0a9a240442c8491007615e46ba814b00ce173472d81c5063a0bc414988f50016041a033c901082e242c4848651032e01a2027c901093623ec20b849d024223f424d88fb0922240424e890b00e204542b284170a9a00ec2e680d9038a23fc14980670a02013c3594071882e1b7c37b84c080cf0d5c1ae84f91209013e28087c703ce241422a844d0a1a14fc481403b921a241c2b1804f11fa00ec48580790922126c48088fb03460d4c03882d1074e019c47f890908da16dc05840798076013c483890d120219341a9890b10b2125c038822911fe0164484403ba3e200ec24e82470033040414c8018807700ec0e988fa8077127442c864f0075013e0278d8880e3242c353802d805a2162027c04f1202241c4868491093a193442c890b00de23fc01686a680df11f416b85d1055e3a52027c907120224344848d9712163624248849b009e23ec47f8417032e164448240698c762412027c4490446240448485a70b8a013a026c2db00220282011c325144d004602680231c62006c008813d1b8e0262008c04d1c62006c0d4817104360f7c8bb80230c9a0b8403488590022018c03c82f103a201ec0f48db680d301347188069035210c40b891770c9a0c22034c7db09110136037802322ee05c4026864d0c0d013610d8069004601c40269177048606f41ef81711fde140432683dd141e222c50385a913c101c612190151dce05bc1059188809b008c8bb821b02e2193402681d705f101a6011806900de181c8bb81710c9901be7f7824300462f641234069804645dc0b88fef0486082c1d085150b9e19343578bd90389008e1218fef1b9a01f404b80690046082c586925307ce43ca011c2251fde008c03e817122ee19241218dcd034201a42ee806e80d345dc10d81710c92001c03e859f05f20f7c91190111b5e01c4034842b07ba0c3203ec02304863fbc03e8dcd203e029203ec02322ee05c404b8fef048608946e6925f0a2207c4324806f89c200440038d29176e30e403780d502d204c47bb821080df001c1518c3880470834011814505bd008e7f7821b22ee090c5ec82f3056605c40118de11af21924184885920c20ad2030cc6b00de018203dc1a904ba337203cd01506960b240b7407581be35e47644065800621ca02fc647000d014e7058012809f128c28e84be807b3ab401e404b850637c48b04047893638dc75d90110ce1010e308864d062e00bc003403f8622001a01ec875001e21f201dc03b0ab6376201dc3bb0076025409b803d236610ca01ec0ad173d00ee01d8495129100ee09b8cd880270a2c0098010805f18440ae402d800600ea013c195248d00960a983dc8047050422f40098c42385a003ccaf000e009c5f980d11a16033c5d680d31a76014c0128d3d004631640048c2f01e204ac6a0819f234a019434886d3005a34fc134823916c23a3c0e7402d896a11d2013c00700a6009469e802318b2002461780f1004e092c0f990bf18e205cc6a0819f00ca1a2433f91191a7e0f5469d84b90185009e012802318b20024617819f035205cc0c58c7107ca1f02003c0251a7a009c003804f1a75001e0168bf3004e009469e802318b2002461780f10256001c0178d331a82067c8d284b500ca32bc69f86890d1a1a44075816b0cfe1b4c3e081cf175a010c23b807f05aa000c6d38d24805f00b45f980251a7a008c62c8009185e0e040e68d40800f00b401180251a7a316401e8d3308ae0fa45f98009185e00bc8d28006807b0fa40168bf3004e009469e802318b2002461780f1072635040cf91a5096a))) (q (q (ReplayFast.packedGroup 6 0x1c64206804913f90036006857d231e1b8c10d8d83000a008c04980b504620e0c01982c5014a14446a38d67030a337c16c8c62801b019c8c780230dc602144218005003a018403f85ab0966218428387430e8215ac38286ef026a015a000d18f001a000200fc09509f5000600080930df100360338051231e02d401186e300ce086c0068d8305fa00fc2a186150e6e196400f8a7f00f23ab45068a3b015e01a41c18a78803f086c8c78067007e360c17e80230a86185439a8705012602d4371829705f612242488a21021e45f4283801f04f207546b3827f2279007e39a87050ac2141c277812d01122812006c21b1b060bf4033918f000a007c437800d112e12ac445401f80fa008c44b808b060a224a006c8730046225c04585630a860302005c00b0352002c016802b001a007c0508005009a48f401381f301f204ea00fc02b001600b4050800d003e03f400281f3229d007e18e800d005a002c002805310be124400f8023007a0a2c04089550132150c01b8ecd04f61cb44af8d9f1ddd00f6006802d01424554020401f80a6007c01e8055012500f600683090059007e011800d005600b4050800b00a600148a780bb0486025c91e885f090e007c02d803d0676187c2ec80c709b6082202dc07300d6082c7598ec9036a08cc2154053801600ac07c923d005a028480f800d229e001200bc01722164742015c00d00a602ac0158053015632aa02ac2bd048d00ae016800b000a153c294901f03e600aa016c02d0045014e00581a8805b022c439800b000a220c44581bf112e21cc441800b000a10240c9400b8006220c01280650116002c8cf886f042e4574011814b0059002e001888300a6002a021c001014d01060298006807f169c2d789a28003008c021803f0002023c25580708003236c6c4849110de3ab42c8844900021e644b9898300820474506400190da1cd43788ead0956238c46c80af0dba23842808507011a16f42e8847d000100fe0218067004623a402a8989095225ec2c88ead007d01560bb804380ce010c474897f094a2622021c0b900b6237201fc05d131a26244c589750a86169c2b08507017d00ee08e80928073104c25483f6805f05cc15a4023804600fc002802f1d5a455401c89a1013625a44f280930a9a16dc03b80bc805f00bc0218038805f05dc04982e100f5008e4ff803f005e00ec029802313ca126c5058039112206a405640239416289c25880390a9a124c02a8297048e288c2d3834301fe01d401189f31436089c4b440558072270478f809f134100be01c80051342028c049824705260a5c4e0802f00aa27942a691bf22aa25a202ac0390b5e38dc023814b142a06642a3894d00aa021a051c9a10bb2282c3958e0913e625a405182e4817b46fc4e040a38072124c07f80bd144604744e0409b9c1225a44d08a0b00723ab438f89e51382124c05e40678bb20a5c1958066810f08dc4b440758072184c708872d064635cc0b6404d99422f340c38caa8037407c942804d0036028c002401b809a006c06f826b1b1d006e0f982fd009a006c04d404d85fa07cc026808701f20bf403a815a802302ec00840c18b5e3a5c7ff85c70dc6232a05cc4ab2391006600c874a813706e43ed848e80cf071404d40259112009444b80670946222a033c06710de220c0458025112e1724360873f0d7609cc4394067804a225c045888b00a6224405c8067246a15f41d981d90f1e1cfc442888d0cae040a05cc891004a225c0458883110e37dc39f865721ea21ca012c891004a02e42e68335010502e605c8025804a2164045888310de10244394025a256009205fc3631d4102e60498e08813f0b8c39f83030a46392c6bf408d92d6000c0028093010a150c046871f1456048c506408d810a270c0468a0c80f301e424c8ead14750236046809e816f0a7c313405f80be3afc17d40b19112223c2c88886815f140c36e8df30205000630280010bfd02b624b8cd880bf087c77140218042222a004c00900bd0136004804c801700240054035801200d2055c00902cd02a60048286814300240504037801200da052c009107502760048594813700248d8409980123aa204ac0090c95024e0048650812300244b6408f8012239a045c009112902160048a2880ff002450f407980122a0a038c009130d018600489f680bb00244c740578012280a028c009145900e60048a24803b00244d240018be201dc004831700010036004831680030074004805300a2059c2f885fb028a0504221849b001a000200ec0090bd60714029805102ce17c42fd805d0886126c0068001026e39640d48dcb03fe0ab406e8151007100062fd81c7000100362f585f1084207fc84b40018bd617c4006888b003a000402b80710056153c0f9806080e3082408c815a80bb17ac2f880e680a7002432640518be201da01cc03910dd00860b98020809f002418d404588061174031403d8f1e0df2004c04f0012365c001803c804b3ab4012400980f201fc7568d97048201e40228353000a013c004899513421c843a2865923ea003a022c04f133500960078890804312a4155401989d60efa004c58d00a60c746cb805d00e2014402281a91d7e002400c84890c4213ea00cc05d063a01c40288053004200246cb80451d7e06a40ab80190112187427d401985fa365c27585bb090e) (ReplayFast.packedGroup 4 0x1c000832700ce001404e80c902c6189c66e823f058200640dd829b00290036033800700020c9c2a5831d231e0014437888b0042003c44b822f0e4215fc3a186ad0dbe221c05980390826149428f83f904c606c41ab81d50a0245aa003c011001a019c04a918f0352000419380050766005c00383dd04ea00c401787a9086e123a003c035000e02742474017812a222c0a7889680230ecc244918f000a06a4033809500020c9c05b800d0766126c24786e11e4100366ba8067012a463c0d48001000a086c1768009001a018c00e901f0022005c02283dc803b00d444540118002019c04a918f03520014006806305660bb40048309112e327c439888b054612ac61b400d85da07cc008400180ce463c002829704360bec000824f003a06a404a800d0c3e3b248888cdd00da01ac011819b0052164428c401d8002093c14b8067231e017c006c0050352007a000c001001a0244000800d0436360c17e918f007e25ac01185c10085003610d8d8305fa019c8c7800d003a00fc371800500460d0442187350e661cb438286ef1ae6009c2e091dd238e0a040a489f0804f28744fa84b31c810076006803f231e1b8c14b821b05f6360c17e80050afa055c0ac8023016a08c41a08383046a00cc13787350e5a44b40ea87050de235cc922881302f6)) (q (ReplayFast.packedGroup 3 0x24c0654001812600240028003035200041848277093644ca004c001009d0016000804f001a024c002863d0015001600680930006407c0d480050012006c0314001801a0004005400d823a002a003c023001a009400783290022003c0068025000e00548988012802b00340128011043637540074011801a0a5c012400f801a22244458005094a06a40038cdc801b022c0068449000e003c1f48d890162124424d8637110a065c0378892801f222c003800f110e011c24d888d00b2012c449400d800e225c7288082800f00ec00540018046019c8c78005012606a40068001001200740a780a8800300348c781a90126) (ReplayFast.packedGroup 0 0x3800d0012001400181a90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23304 : (runProg 6 (evenMask 217) (s23304,get4 s23304 0) p23304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h64 h78 h90 h91 h96 h106 h109 h111 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s23304 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4538 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1002 68),(R (R Z5622 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2024 u111 111),(R Z7026 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3100⟩,⟨⟨(R u65 Z206 65),(R (R Z4798 u78 78) u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1203 u32 32),(R Z5871 u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2282 106),(R Z7405 u16 16),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3415⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1506,(R Z6334 u16 16),Z1506,Z1506⟩,⟨Z2666,Z7641,Z2666,Z2666⟩,Z3784⟩,⟨⟨Z722,(R Z5292 u112 112),Z722,Z722⟩,⟨(R u4 Z1827 4),Z6738,(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2878,(R (R Z4138 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4652 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R (R Z5646 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z7079 u16 16) u111 111),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3200⟩,⟨⟨Z257,(R Z4846 u78 78),Z257,Z257⟩,⟨Z1299,(R Z6018 u111 111),Z1299,Z1299⟩,⟨Z2406,(R Z7444 u16 16),Z2406,Z2406⟩,Z3498⟩,⟨⟨Z532,(R Z5025 u120 120),Z532,Z532⟩,⟨Z1568,Z6425,Z1568,Z1568⟩,⟨(R u53 Z2725 53),(R Z7684 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3854⟩,⟨⟨(R Z755 u111 111),(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u68 Z1863 68),Z6800,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u121 Z2943 121),(R (R (R Z4262 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4690,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1120,Z5720,Z1120,Z1120⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z7191 u16 16),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z327,(R Z4889 u78 78),Z327,Z327⟩,⟨(R u91 Z1384 91),(R Z6098 u64 64),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z7471 u16 16) u111 111),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3613⟩,⟨⟨(R u68 Z586 68),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1698 65),Z6545,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2754 53),(R (R Z7767 u64 64) u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3883⟩,⟨⟨Z885,(R (R (R Z5517 u32 32) u96 96) u120 120),Z885,Z885⟩,⟨Z1937,(R Z6914 u111 111),Z1937,Z1937⟩,(R u57 Z3000 57),Z4400⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4747 u78 78) u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1146,(R Z5838 u112 112),Z1146,Z1146⟩,⟨Z2235,(R Z7282 u64 64),Z2235,Z2235⟩,Z3353⟩,⟨⟨(R u68 Z367 68),Z4931,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1447,(R Z6222 u111 111),Z1447,Z1447⟩,⟨Z2608,Z7501,Z2608,Z2608⟩,Z3686⟩,⟨⟨Z659,(R (R Z5235 u32 32) u96 96),Z659,Z659⟩,⟨Z1788,(R Z6650 u64 64),Z1788,Z1788⟩,⟨(R u53 Z2807 53),(R Z7839 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z4080⟩,⟨⟨Z956,(R (R (R Z5591 u32 32) u96 96) u112 112),Z956,Z956⟩,⟨Z1973,(R Z6970 u64 64),Z1973,Z1973⟩,Z3052,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4593 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2028 u111 111),(R Z7036 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3104⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1211,Z5962,Z1211,Z1211⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R Z7417 u16 16),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,Z3424⟩,⟨⟨(R Z462 u42 42),(R (R Z4988 u32 32) u96 96),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1510,Z6350,Z1510,Z1510⟩,⟨Z2677,Z7650,Z2677,Z2677⟩,Z3801⟩,⟨⟨Z732,(R Z5297 u112 112),Z732,Z732⟩,⟨(R u4 Z1834 4),(R Z6749 u16 16),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u57 Z2914 57),Z4166⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4666 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1087,(R (R Z5650 u32 32) u96 96),Z1087,Z1087⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7117 u64 64),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R Z3209 u125 125)⟩,⟨⟨(R Z276 u78 78),(R Z4854 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1313,Z6034,Z1313,Z1313⟩,⟨Z2410,(R Z7449 u16 16),Z2410,Z2410⟩,Z3505⟩,⟨⟨Z546,(R Z5041 u112 112),Z546,Z546⟩,⟨(R u91 Z1591 91),Z6450,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u117 Z2737 117),(R Z7732 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3866⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5352 u90 90),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u117 Z1900 117),Z6833,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u57 Z2948 57),(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4704,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1126,(R (R Z5734 u112 112) u120 120),Z1126,Z1126⟩,⟨Z2189,(R Z7198 u16 16),Z2189,Z2189⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z332,(R (R Z4894 u78 78) u120 120),Z332,Z332⟩,⟨(R u91 Z1389 91),Z6130,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7476 u16 16) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3641⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1736 u42 42),Z6570,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2759 53),(R Z7807 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z3980 u78 78)⟩,⟨⟨Z903,Z5521,Z903,Z903⟩,⟨Z1947,(R Z6934 u16 16),Z1947,Z1947⟩,(R u57 Z3011 57),Z4420⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4764 u78 78) u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,(R Z5845 u112 112),Z1161,Z1161⟩,⟨(R Z2239 u105 105),(R Z7301 u16 16),(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3372⟩,⟨⟨(R u68 Z377 68),Z4936,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1472,(R Z6290 u64 64),Z1472,Z1472⟩,⟨Z2613,(R Z7530 u64 64),Z2613,Z2613⟩,Z3726⟩,⟨⟨Z669,(R (R (R Z5243 u32 32) u96 96) u120 120),Z669,Z669⟩,⟨Z1802,(R Z6669 u64 64),Z1802,Z1802⟩,(R u53 Z2817 53),(R Z4096 u112 112)⟩,⟨⟨Z970,(R (R Z5596 u32 32) u96 96),Z970,Z970⟩,⟨Z1977,Z6986,Z1977,Z1977⟩,Z3084,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4598,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2033,(R Z7068 u16 16),Z2033,Z2033⟩,Z3158⟩,⟨⟨Z225,(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),Z225,Z225⟩,⟨(R (R Z1234 u96 96) u120 120),Z5978,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2348,(R Z7424 u16 16),Z2348,Z2348⟩,Z3430⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4995 u112 112),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1520,Z6370,Z1520,Z1520⟩,⟨(R Z2713 u120 120),Z7665,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3826⟩,⟨⟨Z737,(R (R (R Z5327 u32 32) u90 90) u96 96),Z737,Z737⟩,⟨(R u68 Z1848 68),(R Z6782 u16 16),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u57 Z2922 57),Z4182⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4671 u112 112),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1098,Z5660,Z1098,Z1098⟩,⟨(R u106 Z2175 106),Z7146,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R Z3234 u64 64)⟩,⟨⟨Z291,(R Z4858 u78 78),Z291,Z291⟩,⟨(R u91 Z1372 91),Z6054,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2420,(R Z7455 u16 16),Z2420,Z2420⟩,Z3564⟩,⟨⟨(R u4 Z560 4),Z5045,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1595,Z6469,Z1595,Z1595⟩,⟨(R u117 Z2742 117),(R Z7751 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3875⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5399 u90 90) u112 112) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1909 117),Z6870,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u57 Z2955 57),(R Z4303 u90 90)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4720 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1130,(R Z5748 u120 120),Z1130,Z1130⟩,⟨Z2195,Z7232,Z2195,Z2195⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u4 Z340 4),(R (R Z4898 u78 78) u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u91 Z1393 91),(R Z6174 u16 16),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7480 u16 16) u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3649⟩,⟨⟨(R u109 Z638 109),(R (R Z5126 u32 32) u96 96),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u106 Z1749 106),Z6610,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2763 53),(R Z7820 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z4028 u78 78)⟩,⟨⟨(R Z915 u90 90),(R Z5538 u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1961,(R Z6942 u16 16),Z1961,Z1961⟩,(R u121 Z3028 121),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4773 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1178,(R Z5852 u112 112),Z1178,Z1178⟩,⟨Z2248,(R Z7361 u64 64),Z2248,Z2248⟩,Z3382⟩,⟨⟨(R u1 Z389 1),(R (R Z4948 u90 90) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1485,(R Z6306 u16 16),Z1485,Z1485⟩,⟨Z2639,Z7568,Z2639,Z2639⟩,Z3756⟩,⟨⟨(R Z673 u16 16),Z5247,(R Z673 u16 16),(R Z673 u16 16)⟩,⟨Z1813,(R Z6686 u64 64),Z1813,Z1813⟩,(R u53 Z2822 53),(R Z4106 u120 120)⟩,⟨⟨(R u4 Z980 4),(R (R Z5603 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1995,(R Z6998 u111 111),Z1995,Z1995⟩,Z3091,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4608 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1053 117),(R (R Z5642 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2046,(R Z7073 u16 16),Z2046,Z2046⟩,(R Z3182 u64 64)⟩,⟨⟨Z250,(R Z4838 u78 78),Z250,Z250⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5998,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2368,(R Z7438 u16 16),Z2368,Z2368⟩,Z3452⟩,⟨⟨(R Z518 u27 27),(R Z5005 u112 112),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z6398 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2717 u120 120),(R Z7675 u111 111),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3830⟩,⟨⟨Z748,(R (R (R Z5343 u32 32) u90 90) u96 96),Z748,Z748⟩,⟨(R u68 Z1857 68),(R Z6789 u16 16),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u121 Z2932 121),(R Z4225 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4678 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1114,(R Z5692 u112 112),Z1114,Z1114⟩,⟨(R u106 Z2179 106),(R Z7172 u64 64),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3246⟩,⟨⟨Z304,(R (R Z4883 u78 78) u112 112),Z304,Z304⟩,⟨(R u91 Z1377 91),Z6078,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2459,(R Z7462 u16 16),Z2459,Z2459⟩,Z3589⟩,⟨⟨(R u68 Z577 68),(R Z5052 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1599,Z6494,Z1599,Z1599⟩,⟨(R u117 Z2748 117),Z7757,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3879⟩,⟨⟨(R u65 Z851 65),(R (R Z5510 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z6886 u16 16),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,(R u121 Z2977 121),Z4376⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,(R Z5800 u112 112),Z1135,Z1135⟩,⟨Z2207,(R Z7256 u64 64),Z2207,Z2207⟩,Z3337⟩,⟨⟨(R u4 Z353 4),Z4925,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1418 u27 27),Z6202,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2582,(R (R Z7485 u16 16) u64 64),Z2582,Z2582⟩,Z3680⟩,⟨⟨(R u109 Z645 109),(R Z5199 u90 90),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1770,Z6630,Z1770,Z1770⟩,⟨(R u117 Z2787 117),Z7833,(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4060 u90 90)⟩,⟨⟨Z940,(R Z5570 u112 112),Z940,Z940⟩,⟨Z1968,(R Z6958 u64 64),Z1968,Z1968⟩,(R u121 (R u91 Z3038 91) 121),(R (R (R Z4454 u32 32) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4793 u78 78) u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1182,Z5861,Z1182,Z1182⟩,⟨(R Z2268 u42 42),(R Z7398 u16 16),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3388⟩,⟨⟨(R u65 Z418 65),(R Z4975 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1498 u125 125),(R Z6322 u16 16),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2660,(R Z7587 u64 64),Z2660,Z2660⟩,Z3762⟩,⟨⟨Z718,(R Z5261 u112 112),Z718,Z718⟩,⟨Z1817,(R Z6710 u64 64),Z1817,Z1817⟩,(R u117 Z2846 117),Z4116⟩,⟨⟨(R u4 Z987 4),(R (R Z5607 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2002,(R Z7015 u64 64),Z2002,Z2002⟩,Z3096,Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4540 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1004 68),(R (R Z5623 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2025 u111 111),(R Z7028 u111 111),(R Z2025 u111 111),(R Z2025 u111 111)⟩,Z3101⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1205,Z5872,Z1205,Z1205⟩,⟨(R u106 Z2284 106),(R Z7409 u16 16),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3417⟩,⟨⟨(R Z436 u105 105),(R (R Z4985 u32 32) u96 96),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1507,(R (R Z6338 u16 16) u111 111),Z1507,Z1507⟩,⟨Z2667,(R Z7642 u64 64),Z2667,Z2667⟩,Z3787⟩,⟨⟨Z723,(R Z5293 u112 112),Z723,Z723⟩,⟨(R u4 Z1828 4),Z6740,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2880 u64 64),Z4142⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4654 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2078 u112 112),(R Z7080 u16 16),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R Z3205 u125 125)⟩,⟨⟨Z264,(R Z4850 u78 78),Z264,Z264⟩,⟨Z1300,Z6022,Z1300,Z1300⟩,⟨Z2407,(R Z7445 u16 16),Z2407,Z2407⟩,Z3500⟩,⟨⟨(R u91 Z535 91),Z5028,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1569,Z6426,Z1569,Z1569⟩,⟨(R u53 Z2729 53),(R (R Z7686 u64 64) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3859⟩,⟨⟨(R Z756 u111 111),(R (R (R Z5349 u32 32) u90 90) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u68 Z1864 68),(R Z6805 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4694 u120 120),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1123,(R Z5721 u120 120),Z1123,Z1123⟩,⟨(R u106 (R Z2185 u105 105) 106),(R Z7192 u16 16),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,(R (R Z3263 u111 111) u125 125)⟩,⟨⟨Z328,(R (R Z4890 u78 78) u120 120),Z328,Z328⟩,⟨(R u91 Z1386 91),(R Z6110 u16 16),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z7472 u16 16),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3620⟩,⟨⟨(R u68 Z587 68),(R (R Z5102 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1706 u105 105),(R Z6557 u111 111),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R u53 Z2755 53),(R Z7768 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3884⟩,⟨⟨Z887,(R (R Z5518 u32 32) u96 96),Z887,Z887⟩,⟨Z1939,(R Z6916 u64 64),Z1939,Z1939⟩,(R u57 Z3001 57),(R Z4406 u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4750 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1155,(R (R Z5839 u112 112) u120 120),Z1155,Z1155⟩,⟨(R (R Z2236 u105 105) u111 111),(R Z7292 u64 64),(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,Z3355⟩,⟨⟨(R u68 Z371 68),Z4932,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1469,Z6226,Z1469,Z1469⟩,⟨Z2609,Z7510,Z2609,Z2609⟩,Z3689⟩,⟨⟨Z660,(R (R Z5236 u32 32) u96 96),Z660,Z660⟩,⟨Z1789,Z6658,Z1789,Z1789⟩,⟨(R u53 Z2808 53),(R (R Z7841 u64 64) u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z4086⟩,⟨⟨(R u91 Z958 91),(R (R Z5593 u32 32) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1974,Z6972,Z1974,Z1974⟩,Z3072,Z4472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4594 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2029 u111 111),(R Z7038 u16 16),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u65 Z214 65),(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5966,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R Z7420 u16 16) u111 111),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,Z3425⟩,⟨⟨(R Z464 u42 42),(R (R Z4989 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1517,Z6354,Z1517,Z1517⟩,⟨Z2691,(R Z7651 u64 64),Z2691,Z2691⟩,Z3803⟩,⟨⟨Z733,Z5306,Z733,Z733⟩,⟨(R u4 Z1836 4),Z6758,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 Z2916 57),(R Z4174 u120 120)⟩⟩,⟨⟨⟨Z35,(R Z4668 u112 112),Z35,Z35⟩,⟨Z1088,(R (R Z5651 u32 32) u96 96),Z1088,Z1088⟩,⟨(R (R Z2082 u112 112) u120 120),Z7122,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3211⟩,⟨⟨(R Z279 u78 78),(R (R Z4855 u78 78) u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u91 Z1368 91),Z6038,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2411,(R (R Z7450 u16 16) u111 111),Z2411,Z2411⟩,Z3534⟩,⟨⟨(R u4 Z548 4),Z5042,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1592 91),Z6454,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u117 Z2738 117),(R Z7740 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3868⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R (R Z5356 u90 90) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u117 Z1903 117),Z6842,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u57 Z2950 57),(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4706,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1127,(R Z5736 u112 112),Z1127,Z1127⟩,⟨Z2190,(R (R Z7199 u16 16) u111 111),Z2190,Z2190⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z333,(R Z4895 u78 78),Z333,Z333⟩,⟨(R u91 Z1390 91),Z6138,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7477 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3642⟩,⟨⟨Z599,(R (R Z5121 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1738 u42 42),Z6577,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2760 53),(R Z7814 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z3987 u78 78) u90 90)⟩,⟨⟨(R Z911 u90 90),(R Z5525 u112 112),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1948,(R Z6935 u16 16),Z1948,Z1948⟩,(R u57 Z3013 57),(R (R Z4422 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4767 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1163,(R Z5846 u112 112),Z1163,Z1163⟩,⟨(R (R Z2241 u105 105) u111 111),(R (R Z7304 u16 16) u111 111),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,Z3373⟩,⟨⟨(R u68 Z378 68),(R Z4938 u90 90),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1474,(R Z6294 u16 16),Z1474,Z1474⟩,⟨Z2623,Z7540,Z2623,Z2623⟩,Z3727⟩,⟨⟨Z670,(R (R Z5244 u32 32) u96 96),Z670,Z670⟩,⟨Z1803,(R Z6670 u64 64),Z1803,Z1803⟩,(R u53 Z2818 53),Z4098⟩,⟨⟨(R u4 Z973 4),(R (R Z5597 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1982,(R Z6991 u64 64),Z1982,Z1982⟩,Z3085,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1027 53),(R (R Z5638 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2038,(R Z7070 u16 16),Z2038,Z2038⟩,(R Z3179 u64 64)⟩,⟨⟨Z228,(R (R (R Z4835 u32 32) u78 78) u96 96),Z228,Z228⟩,⟨Z1235,Z5982,Z1235,Z1235⟩,⟨Z2362,(R Z7428 u16 16),Z2362,Z2362⟩,Z3441⟩,⟨⟨(R Z514 u27 27),(R Z4998 u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1535,Z6374,Z1535,Z1535⟩,⟨(R Z2714 u120 120),(R Z7666 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3827⟩,⟨⟨Z739,(R (R Z5333 u90 90) u112 112),Z739,Z739⟩,⟨(R u68 Z1851 68),(R Z6783 u16 16),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u57 Z2927 57),(R (R Z4202 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4672 u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1104,Z5662,Z1104,Z1104⟩,⟨(R u106 Z2176 106),(R Z7162 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R Z3235 u64 64)⟩,⟨⟨Z301,(R (R Z4869 u78 78) u112 112),Z301,Z301⟩,⟨(R u91 Z1373 91),Z6070,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2421,(R (R Z7458 u16 16) u111 111),Z2421,Z2421⟩,Z3582⟩,⟨⟨(R u4 Z561 4),(R Z5047 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1596 91),Z6470,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u117 Z2744 117),(R Z7753 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3876⟩,⟨⟨(R u65 Z840 65),(R (R Z5401 u90 90) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z6873 u64 64),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,(R u121 Z2973 121),(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4726,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1131,Z5751,Z1131,Z1131⟩,⟨Z2196,(R Z7237 u64 64),Z2196,Z2196⟩,Z3319⟩,⟨⟨(R u4 Z341 4),(R Z4903 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1394,Z6178,Z1394,Z1394⟩,⟨Z2560,(R (R Z7482 u16 16) u64 64),Z2560,Z2560⟩,Z3651⟩,⟨⟨(R u109 Z640 109),(R Z5177 u112 112),(R u109 Z640 109),(R u109 Z640 109)⟩,⟨(R u106 Z1755 106),(R Z6618 u111 111),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2784 117),(R Z7822 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4032 u78 78)⟩,⟨⟨(R Z916 u90 90),(R Z5552 u112 112),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1963,(R (R Z6943 u16 16) u111 111),Z1963,Z1963⟩,(R u121 (R u91 Z3029 91) 121),(R (R Z4436 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R (R Z4786 u32 32) u78 78) u90 90) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1179,Z5855,Z1179,Z1179⟩,⟨Z2249,(R Z7387 u64 64),Z2249,Z2249⟩,Z3384⟩,⟨⟨(R u1 Z392 1),(R Z4951 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1495 u125 125),(R Z6310 u16 16),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2645,Z7576,Z2645,Z2645⟩,Z3758⟩,⟨⟨Z705,(R Z5251 u112 112),Z705,Z705⟩,⟨Z1814,(R Z6698 u64 64),Z1814,Z1814⟩,(R u117 Z2843 117),(R Z4108 u120 120)⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5604 u32 32) u96 96) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1998,(R Z7000 u64 64),Z1998,Z1998⟩,Z3092,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4618,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2052,(R Z7076 u16 16),Z2052,Z2052⟩,Z3183⟩,⟨⟨Z251,(R (R Z4842 u78 78) u112 112),Z251,Z251⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6002,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z7440 u16 16),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,Z3489⟩,⟨⟨(R Z519 u27 27),(R Z5008 u120 120),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z6402,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R Z2718 u120 120),Z7676,(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3831⟩,⟨⟨Z752,(R (R (R (R Z5345 u32 32) u90 90) u96 96) u112 112),Z752,Z752⟩,⟨(R u68 Z1859 68),(R (R Z6790 u16 16) u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u121 Z2934 121),(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4679 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1116,Z5706,Z1116,Z1116⟩,⟨(R u106 Z2180 106),(R Z7173 u16 16),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R (R Z3258 u111 111) u125 125)⟩,⟨⟨Z306,(R (R Z4884 u78 78) u112 112),Z306,Z306⟩,⟨(R u91 Z1378 91),Z6086,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2465,(R Z7466 u16 16),Z2465,Z2465⟩,Z3591⟩,⟨⟨(R u68 Z580 68),(R Z5053 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1603 u96 96),Z6502,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2751 117),(R Z7758 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3880⟩,⟨⟨Z859,(R (R Z5512 u32 32) u96 96),Z859,Z859⟩,⟨Z1924,(R Z6900 u64 64),Z1924,Z1924⟩,(R u121 (R u106 Z2978 106) 121),Z4380⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4740 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,(R Z5801 u112 112),Z1137,Z1137⟩,⟨Z2223,(R Z7275 u111 111),Z2223,Z2223⟩,Z3341⟩,⟨⟨(R u68 Z361 68),Z4926,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6206,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2601,(R (R Z7486 u16 16) u111 111),Z2601,Z2601⟩,Z3682⟩,⟨⟨(R Z646 u78 78),(R (R Z5201 u90 90) u112 112),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1773,Z6634,Z1773,Z1773⟩,⟨(R u117 Z2788 117),(R Z7834 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z4074⟩,⟨⟨(R Z941 u27 27),(R Z5571 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1970,Z6961,Z1970,Z1970⟩,(R u121 Z3039 121),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4794 u78 78) u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1186,(R Z5864 u120 120),Z1186,Z1186⟩,⟨(R u106 Z2270 106),(R Z7399 u16 16),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3390⟩,⟨⟨(R u65 Z421 65),(R (R Z4979 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1499 u125 125),(R Z6325 u16 16),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2661,Z7588,Z2661,Z2661⟩,Z3763⟩,⟨⟨Z719,Z5267,Z719,Z719⟩,⟨Z1818,(R Z6716 u16 16),Z1818,Z1818⟩,(R u117 Z2847 117),Z4118⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2007,(R Z7019 u111 111),Z2007,Z2007⟩,Z3097,(R Z4526 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4550,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1006 68),(R (R Z5624 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2026,(R Z7030 u64 64),Z2026,Z2026⟩,Z3102⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1208 u32 32),Z5954,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2293 u112 112),(R Z7412 u16 16),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3418⟩,⟨⟨Z440,(R (R Z4986 u32 32) u96 96),Z440,Z440⟩,⟨Z1508,(R Z6342 u16 16),Z1508,Z1508⟩,⟨Z2668,Z7643,Z2668,Z2668⟩,Z3789⟩,⟨⟨Z724,(R (R Z5294 u112 112) u120 120),Z724,Z724⟩,⟨(R u4 Z1831 4),Z6742,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2881 u64 64),Z4154⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4658 u112 112) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1076,Z1076⟩,⟨(R Z2079 u120 120),(R (R Z7081 u16 16) u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R Z3206 u125 125)⟩,⟨⟨Z270,(R (R Z4852 u78 78) u112 112),Z270,Z270⟩,⟨Z1302,(R Z6026 u64 64),Z1302,Z1302⟩,⟨Z2408,(R Z7447 u16 16),Z2408,Z2408⟩,Z3501⟩,⟨⟨(R u91 Z538 91),(R Z5037 u112 112),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1573,Z6442,Z1573,Z1573⟩,⟨(R u53 Z2735 53),(R Z7696 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3860⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z5350 u32 32) u90 90) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1871,Z6823,Z1871,Z1871⟩,Z2946,(R Z4278 u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4695 u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1124,Z5723,Z1124,Z1124⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z7193 u16 16),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,Z3291⟩,⟨⟨Z329,(R Z4891 u78 78),Z329,Z329⟩,⟨(R u91 Z1387 91),Z6114,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7474 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3633⟩,⟨⟨(R u68 Z589 68),(R (R Z5115 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1712,(R Z6565 u64 64),Z1712,Z1712⟩,⟨(R u53 Z2756 53),(R Z7786 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3885⟩,⟨⟨Z888,(R (R Z5519 u32 32) u96 96),Z888,Z888⟩,⟨Z1942,(R Z6917 u16 16),Z1942,Z1942⟩,(R u57 Z3002 57),(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,(R Z5842 u112 112),Z1158,Z1158⟩,⟨(R (R Z2237 u105 105) u111 111),(R Z7297 u16 16),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,Z3357⟩,⟨⟨(R u68 Z372 68),(R Z4933 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1470,(R Z6234 u16 16),Z1470,Z1470⟩,⟨Z2610,(R Z7511 u64 64),Z2610,Z2610⟩,Z3691⟩,⟨⟨Z661,(R (R Z5238 u32 32) u96 96),Z661,Z661⟩,⟨Z1790,(R Z6662 u111 111),Z1790,Z1790⟩,⟨(R u53 Z2809 53),(R Z7842 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4088⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5594 u32 32) u96 96) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1975,Z6976,Z1975,Z1975⟩,(R Z3073 u64 64),Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4595 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2030,(R Z7053 u16 16),Z2030,Z2030⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5970 u16 16),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z7421 u16 16),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,Z3427⟩,⟨⟨(R Z466 u42 42),(R (R Z4990 u32 32) u96 96),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1518,Z6358,Z1518,Z1518⟩,⟨Z2694,(R Z7659 u64 64),Z2694,Z2694⟩,Z3806⟩,⟨⟨Z734,Z5311,Z734,Z734⟩,⟨(R u4 Z1837 4),(R Z6764 u16 16),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 Z2918 57),(R Z4175 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4669 u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1090,(R (R Z5652 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u106 Z2173 106),Z7131,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z280 u78 78),(R Z4856 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u91 Z1369 91),(R Z6042 u16 16),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2418,(R Z7451 u16 16),Z2418,Z2418⟩,Z3540⟩,⟨⟨(R u4 Z554 4),(R Z5043 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1593,Z6462,Z1593,Z1593⟩,⟨(R u117 Z2740 117),(R Z7747 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3873⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5366 u90 90) u112 112),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z6847 u64 64),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,(R u57 Z2951 57),(R (R Z4298 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4714 u120 120),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1128,(R Z5737 u112 112),Z1128,Z1128⟩,⟨Z2191,(R Z7200 u16 16),Z2191,Z2191⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨Z334,(R Z4896 u78 78),Z334,Z334⟩,⟨(R u91 Z1391 91),Z6145,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7478 u16 16) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3644⟩,⟨⟨Z602,(R (R (R Z5123 u32 32) u96 96) u120 120),Z602,Z602⟩,⟨(R u106 Z1743 106),Z6602,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2761 53),(R Z7817 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨Z913,(R Z5528 u120 120),Z913,Z913⟩,⟨Z1954,(R Z6936 u16 16),Z1954,Z1954⟩,(R u121 Z3026 121),(R (R Z4426 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4768 u78 78) u90 90),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1176,(R (R Z5848 u112 112) u120 120),Z1176,Z1176⟩,⟨Z2242,(R (R Z7306 u16 16) u64 64),Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1476,(R Z6298 u16 16),Z1476,Z1476⟩,⟨Z2634,(R Z7556 u64 64),Z2634,Z2634⟩,Z3729⟩,⟨⟨Z671,(R (R Z5245 u32 32) u96 96),Z671,Z671⟩,⟨Z1805,(R Z6678 u111 111),Z1805,Z1805⟩,(R u53 Z2820 53),Z4102⟩,⟨⟨(R u4 Z976 4),(R (R Z5599 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1984,Z6992,Z1984,Z1984⟩,Z3086,(R Z4498 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4604,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2042,(R Z7071 u16 16),Z2042,Z2042⟩,(R Z3180 u64 64)⟩,⟨⟨Z248,(R (R (R Z4836 u32 32) u78 78) u96 96),Z248,Z248⟩,⟨(R u57 Z1242 57),Z5986,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2363,(R (R Z7433 u16 16) u64 64),Z2363,Z2363⟩,Z3445⟩,⟨⟨Z515,Z4999,Z515,Z515⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6377,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2715 u120 120),Z7667,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3828⟩,⟨⟨Z742,(R (R (R Z5340 u32 32) u90 90) u96 96),Z742,Z742⟩,⟨(R u68 Z1853 68),(R Z6784 u16 16),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u57 Z2929 57),Z4206⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4674,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1107,(R (R Z5689 u112 112) u120 120),Z1107,Z1107⟩,⟨(R u106 Z2177 106),(R Z7169 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3237⟩,⟨⟨Z302,(R Z4873 u78 78),Z302,Z302⟩,⟨(R u91 Z1374 91),Z6074,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2455,(R (R Z7460 u16 16) u64 64),Z2455,Z2455⟩,Z3585⟩,⟨⟨(R u4 Z566 4),Z5048,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1597 91),Z6486,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u117 Z2745 117),Z7754,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3877⟩,⟨⟨(R u65 Z843 65),(R (R Z5402 u90 90) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1913 117),(R Z6880 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u121 Z2974 121),(R (R Z4370 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4730,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1132,(R Z5797 u112 112),Z1132,Z1132⟩,⟨Z2197,Z7242,Z2197,Z2197⟩,Z3327⟩,⟨⟨(R u4 Z346 4),(R (R Z4908 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1409,Z6182,Z1409,Z1409⟩,⟨Z2576,(R (R Z7483 u16 16) u111 111),Z2576,Z2576⟩,Z3672⟩,⟨⟨(R u109 Z641 109),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1761,Z6622,Z1761,Z1761⟩,⟨(R u117 Z2785 117),(R Z7824 u111 111),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4044 u78 78)⟩,⟨⟨Z917,(R Z5555 u120 120),Z917,Z917⟩,⟨Z1965,(R Z6944 u16 16),Z1965,Z1965⟩,(R u121 Z3036 121),(R (R (R Z4442 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4787 u78 78) u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1180,(R Z5858 u120 120),Z1180,Z1180⟩,⟨(R Z2264 u42 42),(R Z7394 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3385⟩,⟨⟨(R u1 Z398 1),(R (R Z4966 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1496 u125 125),(R Z6314 u16 16),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2649,(R Z7577 u64 64),Z2649,Z2649⟩,Z3759⟩,⟨⟨Z716,Z5257,Z716,Z716⟩,⟨Z1815,(R Z6702 u111 111),Z1815,Z1815⟩,(R u117 Z2844 117),Z4110⟩,⟨⟨(R u4 Z984 4),(R (R Z5605 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2000,Z7003,Z2000,Z2000⟩,Z3093,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4620,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R (R Z5644 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2056,(R Z7077 u16 16),Z2056,Z2056⟩,Z3197⟩,⟨⟨Z253,(R Z4844 u78 78),Z253,Z253⟩,⟨(R u121 Z1279 121),Z6006,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z7442 u16 16),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,Z3493⟩,⟨⟨Z523,Z5011,Z523,Z523⟩,⟨Z1553,Z6418,Z1553,Z1553⟩,⟨(R u53 Z2721 53),(R Z7677 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3833⟩,⟨⟨(R Z753 u111 111),(R (R (R Z5346 u32 32) u90 90) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u68 Z1860 68),(R Z6791 u16 16),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u121 Z2936 121),Z4230⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4682,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1117,(R Z5718 u112 112),Z1117,Z1117⟩,⟨(R u106 Z2182 106),Z7182,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z3259 u125 125)⟩,⟨⟨Z307,(R (R (R Z4885 u78 78) u112 112) u120 120),Z307,Z307⟩,⟨(R u91 Z1379 91),(R Z6090 u111 111),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2475 u64 64),(R Z7468 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3594⟩,⟨⟨(R u68 Z581 68),Z5055,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u1 Z1663 1),Z6509,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z7762 u64 64),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3881⟩,⟨⟨Z864,(R (R (R Z5514 u32 32) u96 96) u112 112),Z864,Z864⟩,⟨Z1931,(R Z6902 u16 16),Z1931,Z1931⟩,(R u121 (R u106 Z2980 106) 121),Z4388⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4744 u78 78) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1141,Z5802,Z1141,Z1141⟩,⟨Z2224,Z7279,Z2224,Z2224⟩,Z3351⟩,⟨⟨(R u68 Z365 68),Z4928,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1430 91),Z6210,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2602,(R (R (R Z7487 u16 16) u64 64) u111 111),Z2602,Z2602⟩,Z3683⟩,⟨⟨Z657,(R Z5202 u90 90),Z657,Z657⟩,⟨Z1782,(R Z6642 u111 111),Z1782,Z1782⟩,⟨(R u117 Z2789 117),(R Z7836 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z4076⟩,⟨⟨(R Z942 u27 27),(R (R Z5587 u32 32) u96 96),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1971,Z6964,Z1971,Z1971⟩,(R u121 (R u91 Z3040 91) 121),(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4795 u78 78) u90 90) u120 120),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1195,Z5866,Z1195,Z1195⟩,⟨(R u106 Z2271 106),(R Z7400 u16 16),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3412⟩,⟨⟨(R u65 Z424 65),(R (R Z4980 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1500,(R Z6326 u16 16),Z1500,Z1500⟩,⟨Z2663,(R Z7594 u111 111),Z2663,Z2663⟩,Z3778⟩,⟨⟨Z720,(R Z5278 u112 112),Z720,Z720⟩,⟨(R u4 Z1822 4),Z6725,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2848 117),Z4120⟩,⟨⟨(R u4 Z990 4),(R (R Z5620 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2010,(R Z7021 u64 64),Z2010,Z2010⟩,Z3098,(R Z4528 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4552,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2027 u111 111),(R (R Z7035 u64 64) u111 111),(R Z2027 u111 111),(R Z2027 u111 111)⟩,Z3103⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1209,Z5958,Z1209,Z1209⟩,⟨(R u109 Z2330 109),(R Z7413 u16 16),(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3422⟩,⟨⟨Z461,(R (R (R Z4987 u32 32) u96 96) u120 120),Z461,Z461⟩,⟨Z1509,(R (R Z6346 u16 16) u64 64),Z1509,Z1509⟩,⟨Z2671,(R Z7649 u111 111),Z2671,Z2671⟩,Z3799⟩,⟨⟨Z725,(R Z5296 u112 112),Z725,Z725⟩,⟨(R u4 Z1833 4),(R Z6747 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R Z2883 u64 64),(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4660 u112 112) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1082,Z1082⟩,⟨(R (R Z2080 u112 112) u120 120),Z7112,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R Z3207 u125 125)⟩,⟨⟨(R Z275 u78 78),(R Z4853 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1305,Z6030,Z1305,Z1305⟩,⟨Z2409,(R Z7448 u16 16),Z2409,Z2409⟩,Z3503⟩,⟨⟨Z541,(R (R Z5038 u112 112) u120 120),Z541,Z541⟩,⟨(R u91 Z1590 91),(R Z6446 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u53 Z2736 53),(R Z7722 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3861⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R (R (R Z5351 u32 32) u90 90) u96 96),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u53 Z1874 53),(R Z6828 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u57 Z2947 57),(R (R Z4288 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4696 u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,Z5724,Z1125,Z1125⟩,⟨(R u106 (R Z2187 u105 105) 106),(R Z7196 u16 16),(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z330,(R Z4893 u78 78),Z330,Z330⟩,⟨(R u91 Z1388 91),Z6126,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7475 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3639⟩,⟨⟨(R u68 Z590 68),(R (R Z5116 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1734 u42 42),(R Z6566 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2758 53),(R Z7796 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z3947 u112 112)⟩,⟨⟨Z897,(R (R Z5520 u32 32) u96 96),Z897,Z897⟩,⟨Z1945,(R Z6933 u16 16),Z1945,Z1945⟩,(R u57 Z3010 57),Z4416⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4763 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1160,(R (R Z5843 u112 112) u120 120),Z1160,Z1160⟩,⟨(R (R Z2238 u105 105) u111 111),(R Z7298 u16 16),(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,Z3359⟩,⟨⟨(R u68 Z373 68),Z4935,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1471,Z6262,Z1471,Z1471⟩,⟨Z2611,Z7520,Z2611,Z2611⟩,Z3725⟩,⟨⟨Z662,(R (R (R Z5240 u32 32) u96 96) u112 112),Z662,Z662⟩,⟨Z1796,Z6666,Z1796,Z1796⟩,⟨(R u53 Z2810 53),(R (R Z7852 u64 64) u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4094 u112 112)⟩,⟨⟨Z966,(R (R Z5595 u32 32) u96 96),Z966,Z966⟩,⟨Z1976,(R Z6981 u64 64),Z1976,Z1976⟩,(R Z3074 u64 64),(R Z4486 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4596 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2032,(R Z7067 u64 64),Z2032,Z2032⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u65 Z219 65),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5974,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R Z7423 u16 16),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,Z3428⟩,⟨⟨(R u106 Z470 106),Z4991,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1519,Z6362,Z1519,Z1519⟩,⟨Z2695,Z7661,Z2695,Z2695⟩,Z3823⟩,⟨⟨Z736,Z5312,Z736,Z736⟩,⟨(R u4 Z1838 4),(R Z6781 u16 16),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u57 Z2920 57),Z4178⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4670 u112 112),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1093,Z5657,Z1093,Z1093⟩,⟨(R u106 Z2174 106),(R Z7136 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R Z3233 u64 64)⟩,⟨⟨Z281,(R Z4857 u78 78),Z281,Z281⟩,⟨(R u91 Z1370 91),Z6050,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2419,(R (R Z7452 u16 16) u64 64),Z2419,Z2419⟩,Z3550⟩,⟨⟨(R u4 Z555 4),Z5044,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1594,Z6466,Z1594,Z1594⟩,⟨(R u117 Z2741 117),Z7748,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3874⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5384 u90 90),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u117 Z1907 117),(R Z6862 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u57 Z2953 57),(R Z4302 u90 90)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4718 u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,Z5746,Z1129,Z1129⟩,⟨Z2194,(R (R Z7201 u16 16) u64 64),Z2194,Z2194⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u4 Z335 4),(R Z4897 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u91 Z1392 91),Z6162,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7479 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3647⟩,⟨⟨(R Z621 u45 45),(R (R Z5125 u32 32) u96 96),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u106 Z1746 106),Z6606,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2762 53),Z7819,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4008 u78 78)⟩,⟨⟨(R Z914 u90 90),(R Z5535 u112 112),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1959,(R Z6940 u16 16),Z1959,Z1959⟩,(R u121 Z3027 121),(R (R Z4428 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1177,(R (R Z5849 u112 112) u120 120),Z1177,Z1177⟩,⟨Z2247,(R Z7342 u64 64),Z2247,Z2247⟩,Z3376⟩,⟨⟨Z387,(R Z4940 u90 90),Z387,Z387⟩,⟨Z1479,(R Z6302 u16 16),Z1479,Z1479⟩,⟨Z2635,Z7567,Z2635,Z2635⟩,Z3732⟩,⟨⟨Z672,(R (R Z5246 u32 32) u96 96),Z672,Z672⟩,⟨Z1808,Z6682,Z1808,Z1808⟩,(R u53 Z2821 53),Z4104⟩,⟨⟨(R u4 Z978 4),(R (R (R Z5601 u32 32) u96 96) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1986,Z6995,Z1986,Z1986⟩,Z3090,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4606 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R (R Z5640 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2044,(R Z7072 u16 16),Z2044,Z2044⟩,(R Z3181 u64 64)⟩,⟨⟨Z249,(R (R (R Z4837 u32 32) u78 78) u96 96),Z249,Z249⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5994,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2364,(R Z7434 u16 16),Z2364,Z2364⟩,Z3446⟩,⟨⟨(R Z517 u27 27),Z5003,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z6394,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨Z2716,(R Z7672 u64 64),Z2716,Z2716⟩,Z3829⟩,⟨⟨Z745,(R (R (R Z5341 u32 32) u90 90) u96 96),Z745,Z745⟩,⟨(R u68 Z1854 68),(R Z6787 u16 16),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u121 Z2930 121),Z4220⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4676,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1113,(R Z5691 u112 112),Z1113,Z1113⟩,⟨(R u106 Z2178 106),(R (R Z7171 u64 64) u111 111),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3244⟩,⟨⟨Z303,(R Z4875 u78 78),Z303,Z303⟩,⟨(R u91 Z1375 91),Z6077,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2456,(R Z7461 u16 16),Z2456,Z2456⟩,Z3586⟩,⟨⟨(R u68 Z574 68),(R Z5051 u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1598 91),(R Z6490 u64 64),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u117 Z2747 117),(R Z7756 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3878⟩,⟨⟨(R u65 Z845 65),(R (R Z5509 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z6883 u64 64),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,(R u121 (R u106 Z2975 106) 121),Z4374⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4732,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,(R (R Z5798 u112 112) u120 120),Z1134,Z1134⟩,⟨Z2198,Z7251,Z2198,Z2198⟩,Z3331⟩,⟨⟨(R u4 Z347 4),(R (R Z4924 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6186,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2581,(R Z7484 u16 16),Z2581,Z2581⟩,Z3675⟩,⟨⟨(R u109 Z644 109),(R Z5196 u90 90),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1765,(R Z6626 u64 64),Z1765,Z1765⟩,⟨(R u117 Z2786 117),(R (R Z7831 u64 64) u111 111),(R u117 Z2786 117),(R u117 Z2786 117)⟩,(R Z4048 u78 78)⟩,⟨⟨(R Z938 u27 27),(R (R Z5568 u112 112) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1966,(R (R Z6945 u16 16) u64 64),Z1966,Z1966⟩,(R u121 Z3037 121),(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4792 u78 78) u90 90) u112 112),Z175,Z175⟩,⟨Z1181,Z5860,Z1181,Z1181⟩,⟨(R Z2266 u42 42),(R Z7397 u64 64),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3386⟩,⟨⟨(R u65 Z415 65),Z4973,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1497 u125 125),(R Z6318 u16 16),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2659,Z7586,Z2659,Z2659⟩,Z3761⟩,⟨⟨Z717,Z5259,Z717,Z717⟩,⟨Z1816,(R (R Z6706 u64 64) u111 111),Z1816,Z1816⟩,(R u117 Z2845 117),Z4114⟩,⟨⟨(R u4 Z986 4),(R (R Z5606 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2001,Z7010,Z2001,Z2001⟩,Z3095,Z4518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4650 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R Z5645 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2060,(R Z7078 u16 16),Z2060,Z2060⟩,Z3198⟩,⟨⟨Z254,(R (R Z4845 u78 78) u120 120),Z254,Z254⟩,⟨(R u121 Z1280 121),Z6010,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2391 106),(R (R Z7443 u16 16) u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3495⟩,⟨⟨(R u91 Z531 91),(R Z5022 u112 112),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1567,Z6422,Z1567,Z1567⟩,⟨(R u53 Z2724 53),(R Z7681 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3837⟩,⟨⟨(R Z754 u111 111),(R (R (R Z5347 u32 32) u90 90) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u68 Z1862 68),(R (R Z6792 u16 16) u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u121 Z2938 121),(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4683,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1119,Z5719,Z1119,Z1119⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z7188 u16 16),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,(R (R Z3260 u111 111) u125 125)⟩,⟨⟨Z322,(R (R Z4888 u78 78) u112 112),Z322,Z322⟩,⟨(R u91 Z1381 91),Z6094,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7470 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3596⟩,⟨⟨(R u68 Z583 68),(R (R Z5060 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1689 65),Z6538,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2753,(R Z7765 u64 64),Z2753,Z2753⟩,Z3882⟩,⟨⟨Z882,(R (R Z5516 u32 32) u96 96),Z882,Z882⟩,⟨Z1935,Z6904,Z1935,Z1935⟩,Z2999,(R Z4396 u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4745 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1143,(R Z5813 u120 120),Z1143,Z1143⟩,⟨Z2225,(R Z7280 u111 111),Z2225,Z2225⟩,Z3352⟩,⟨⟨(R u68 Z366 68),(R Z4930 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1446 u90 90) u96 96),Z6214,(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨Z2607,(R (R Z7488 u16 16) u64 64),Z2607,Z2607⟩,Z3684⟩,⟨⟨Z658,(R (R Z5222 u32 32) u96 96),Z658,Z658⟩,⟨Z1787,Z6646,Z1787,Z1787⟩,⟨Z2806,(R Z7837 u111 111),Z2806,Z2806⟩,Z4078⟩,⟨⟨(R u91 Z954 91),(R (R Z5589 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1972,Z6965,Z1972,Z1972⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4797 u78 78) u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1198,Z5867,Z1198,Z1198⟩,⟨(R u106 Z2272 106),(R Z7401 u16 16),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3413⟩,⟨⟨(R u65 Z427 65),(R (R Z4982 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1505,(R Z6330 u16 16),Z1505,Z1505⟩,⟨Z2665,(R Z7596 u64 64),Z2665,Z2665⟩,Z3780⟩,⟨⟨Z721,Z5284,Z721,Z721⟩,⟨(R u4 Z1825 4),(R Z6733 u16 16),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R Z2857 u120 120),(R Z4126 u90 90)⟩,⟨⟨(R u68 Z999 68),(R (R (R Z5621 u32 32) u96 96) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2013,Z7023,Z2013,Z2013⟩,Z3099,Z4536⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23304 ok23304)
