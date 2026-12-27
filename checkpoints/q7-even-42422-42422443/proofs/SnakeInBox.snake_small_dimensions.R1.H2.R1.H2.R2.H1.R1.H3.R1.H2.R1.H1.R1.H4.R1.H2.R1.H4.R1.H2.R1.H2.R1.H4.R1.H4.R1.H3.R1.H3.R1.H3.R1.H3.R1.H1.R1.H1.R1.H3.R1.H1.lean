import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s32645 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309881) (lf 936836688792485920) (lf 90117)) (node (lf 7046897705) (lf 126456051843126) (lf 7046897705) (lf 7046897705)) (node (lf 14698520779) (lf 981896875664425036) (lf 14698520779) (lf 14698520779)) (node (lf 107598678076773038304280612) (lf 1022438074846249028) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1812045835) (lf 3457383) (lf 1044931877553012784) (lf 1812045835)) (node (lf 8781505959783715651750) (lf 139653412798566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223439) (lf 1035945568885309526) (lf 6510223439) (lf 6510223439)) (node (lf 8389501005) (lf 7969822179145682452492) (lf 8389501005) (lf 8389501005))) (node (node (lf 10403111059) (lf 17046741118) (lf 8560289163674697580624) (lf 10403111059)) (node (lf 7010591510958326464662) (lf 95665565368366) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103972048137830297584173080) (lf 1022425976594284558) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 2023543) (lf 720657308266528788) (lf 2023543) (lf 2023543))) (node (node (lf 6241624091) (lf 123154228609120) (lf 6241624091) (lf 6241624091)) (node (lf 12416589985) (lf 9371873831031705026614) (lf 12416589985) (lf 12416589985)) (node (lf 69825498701911) (lf 1022439171941974048) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326211) (lf 855766396733718550) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204359) (lf 3211591) (lf 8560262115688654241824) (lf 1204359)) (node (lf 11745468587) (lf 13690896460) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 1144027563506171982) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9076843046387410583718) (lf 1044959922616074328) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112711552835723) (lf 3473779) (lf 8117423177522647384120) (lf 112711552835723)) (node (lf 3691421747) (lf 7527109346167288709164) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1144034160576069722) (lf 5839167571) (lf 5839167571)) (node (lf 16040911055) (lf 8117504218126684389388) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632912558071889926) (lf 95666438078510) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12416622745) (lf 7600896326860307644468) (lf 12416622745) (lf 12416622745)) (node (lf 104576584825608357357895706) (lf 1022424877485293588) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 6789149498030877360148) (lf 16577650871) (lf 16577650871))) (node (node (lf 1297089471455625232) (lf 139646903238776) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97926681115941660810297348) (lf 8486511180285328752694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 140202699579599) (lf 124805710315558) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326223) (lf 720660606801412122) (lf 3326223) (lf 3326223)))) (node (node (node (lf 122887) (lf 3375445) (lf 990882084149493796) (lf 122887)) (node (lf 90673421184014633310388236) (lf 139651802185806) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132620) (lf 9298194954321929224270) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15638003880) (lf 5903651734897633214476) (lf 15638003880) (lf 15638003880))) (node (node (lf 927820697673220230) (lf 3408255) (lf 936857579513495612) (lf 927820697673220230)) (node (lf 33538930286613) (lf 981879284820557868) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632852) (lf 1135033558257041510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958515) (lf 7674566188674247294990) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 1144014369970962486) (lf 2214797333) (lf 2214797333)) (node (lf 1126002723126591642) (lf 1144013269855010868) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725987057755) (lf 1022431474689376278) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056411) (lf 855765297222090772) (lf 2056411) (lf 2056411))) (node (node (lf 88255274414891845003001860) (lf 98967723868206) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 9298086856935755857978) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 53332555800609) (lf 1022435874480783408) (lf 53332555800609) (lf 53332555800609)) (node (lf 3277089) (lf 855768595756974106) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1187975) (lf 3440987) (lf 7969849215037097885734) (lf 1187975)) (node (lf 1433647) (lf 14630551642) (lf 1433647) (lf 1433647)) (node (lf 122609573945487) (lf 1144037459110920276) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958091) (lf 8191075021639542636556) (lf 1958091) (lf 1958091))) (node (node (lf 10805715087) (lf 14362386518) (lf 8560181070686570725444) (lf 10805715087)) (node (lf 9002839869819446395028) (lf 7600878309163263246382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 1022425976460066828) (lf 119311441649815) (lf 119311441649815)) (node (lf 1859763) (lf 6789077440436839301140) (lf 1859763) (lf 1859763))) (node (node (lf 6107389979) (lf 8926298196) (lf 6107389979) (lf 6107389979)) (node (lf 69823216705583) (lf 9371981916323250487348) (lf 69823216705583) (lf 69823216705583)) (node (lf 8389369941) (lf 1022435873004388378) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443678910) (lf 8560226080294565445652) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 127005875364007) (lf 12080283700) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399367) (lf 9372080998813587701818) (lf 14027399367) (lf 14027399367)) (node (lf 123709890896033) (lf 124807723647036) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408175) (lf 8560226083593100328986) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3473723) (lf 1044923081459990560) (lf 155659)) (node (lf 15637749927) (lf 112162668904506) (lf 15637749927) (lf 15637749927)) (node (lf 14698504387) (lf 9371927886321861476428) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798918) (lf 1022431477910601798) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476770955) (lf 3359083) (lf 8560172052492199690288) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 7527055302971760164908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573325) (lf 1035945570093285462) (lf 123709085573325) (lf 123709085573325)) (node (lf 16980484269) (lf 936825693676208140) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161240211) (lf 94566926155820) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 9371927869829187059758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 1022439170734014478) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147447) (lf 8117288049742616723476) (lf 8121147447) (lf 8121147447))) (node (node (lf 4093911053) (lf 1144037459580928096) (lf 4093911053) (lf 4093911053)) (node (lf 12752126112) (lf 1135007169977679926) (lf 12752126112) (lf 12752126112)) (node (lf 69825364451407) (lf 1022418281489170468) (lf 69825364451407) (lf 69825364451407)) (node (lf 3547567) (lf 990874387568099350) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3342663) (lf 7969741127546529169444) (lf 1335443)) (node (lf 11745452195) (lf 126457528238156) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 8486466157483194499150) (lf 121509793849485) (lf 121509793849485)) (node (lf 66527500755045) (lf 5682263784414951669772) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 8560289150480558047288) (lf 7527046280383705464964)) (node (lf 12550840499) (lf 918828890037256236) (lf 12550840499) (lf 12550840499)) (node (lf 14430134467) (lf 1144034160576233562) (lf 14430134467) (lf 14430134467)) (node (lf 16040714415) (lf 8191327223218675843084) (lf 16040714415) (lf 16040714415))) (node (node (lf 10256777044238822162438) (lf 918833288956182580) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638710399003) (lf 8265060178308352278580) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610379350171) (lf 1022438071625023508) (lf 122610379350171) (lf 122610379350171)) (node (lf 8121131097) (lf 792714902304587796) (lf 8121131097) (lf 8121131097))) (node (node (lf 2617548835) (lf 98967589650476) (lf 2617548835) (lf 2617548835)) (node (lf 112163408068740) (lf 1144014369366769718) (lf 112163408068740) (lf 112163408068740)) (node (lf 1144036915530088654) (lf 1022431475763118118) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3293461) (lf 8560009910810986151962) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1171591) (lf 3490133) (lf 8560226089090658467876) (lf 1171591)) (node (lf 97318390292621) (lf 819284) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232238784583) (lf 117654455763028) (lf 52232238784583) (lf 52232238784583)) (node (lf 909355) (lf 7674539165976971395084) (lf 909355) (lf 909355))) (node (node (lf 1187857) (lf 11543814188) (lf 1044943972181000252) (lf 1187857)) (node (lf 93091568025198314593337380) (lf 1035922480349102124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232775721043) (lf 1022395190134030348) (lf 52232775721043) (lf 52232775721043)) (node (lf 679987) (lf 990869989521588238) (lf 679987) (lf 679987))) (node (node (lf 5973155865) (lf 1144016568860000314) (lf 5973155865) (lf 5973155865)) (node (lf 68723570860085) (lf 9371909858729212428340) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241869909) (lf 1044959918186889238) (lf 6241869909) (lf 6241869909)) (node (lf 1139548161054703836) (lf 990873288056471572) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 810740302977712260) (lf 113261375242286) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1646665) (lf 1144016568389894202) (lf 1646665) (lf 1646665)) (node (lf 6510288977) (lf 101161714024504) (lf 6510288977) (lf 6510288977)) (node (lf 3309861) (lf 999883785980313626) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1187973) (lf 3277151) (lf 8560172046994641551398) (lf 1187973)) (node (lf 34637770711055) (lf 139652607492186) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439662223) (lf 126451891093588) (lf 122609439662223) (lf 122609439662223)) (node (lf 2056395) (lf 7969732107153134878732) (lf 2056395) (lf 2056395))) (node (node (lf 11879456909) (lf 15033475168) (lf 8117504250012521594950) (lf 11879456909)) (node (lf 31339772796967) (lf 7600896323561772761134) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571270) (lf 1130524462145044492) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389599349) (lf 5903651739295679725588) (lf 8389599349) (lf 8389599349))) (node (node (lf 119857170497674) (lf 981902375437156438) (lf 119857170497674) (lf 119857170497674)) (node (lf 17114325179) (lf 8043618185729653817398) (lf 17114325179) (lf 17114325179)) (node (lf 139103053766861) (lf 1044959918455324698) (lf 139103053766861) (lf 139103053766861)) (node (lf 8523849849) (lf 8191345242015231868948) (lf 8523849849) (lf 8523849849))) (node (node (lf 8486322024707362447494) (lf 126455917625396) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14564270277) (lf 981896874993287244) (lf 14564270277) (lf 14564270277)) (node (lf 1013431976714764448) (lf 138003473989692) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3244337) (lf 8191345245313766752282) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548883) (lf 3350935) (lf 8117459193125526880288) (lf 548883)) (node (lf 12416589993) (lf 119859250413626) (lf 12416589993) (lf 12416589993)) (node (lf 51132727140421) (lf 9371954907919625748556) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407277777063) (lf 1044959921408114758) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624270987) (lf 3506539) (lf 882806686598266936) (lf 13624270987)) (node (lf 97318524526761) (lf 6862999537914772619308) (lf 97318524526761) (lf 97318524526761)) (node (lf 123709085556881) (lf 1008926170010091610) (lf 123709085556881) (lf 123709085556881)) (node (lf 1040495) (lf 1044912086343712780) (lf 1040495) (lf 1040495))) (node (node (lf 5704687637) (lf 94566926450732) (lf 5704687637) (lf 5704687637)) (node (lf 66524279136309) (lf 1144009971320422446) (lf 66524279136309) (lf 66524279136309)) (node (lf 123159866687640) (lf 1022405086275698708) (lf 123159866687640) (lf 123159866687640)) (node (lf 7986798679) (lf 6789140490831622602772) (lf 7986798679) (lf 7986798679))) (node (node (lf 6241296397) (lf 9060679780) (lf 6241296397) (lf 6241296397)) (node (lf 5033730115) (lf 963870383869182006) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195727) (lf 1022425978070679588) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227913) (lf 8117423158830949711894) (lf 3227913) (lf 3227913)))) (node (node (node (lf 106501) (lf 3490125) (lf 8560081973902582349860) (lf 106501)) (node (lf 12550758539) (lf 13825114190) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 981897975176052814) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121032805) (lf 666609714691473420) (lf 8121032805) (lf 8121032805))) (node (node (lf 43433863553039) (lf 3219847) (lf 972881979022753852) (lf 43433863553039)) (node (lf 12282388643) (lf 963864884029325356) (lf 12282388643) (lf 12282388643)) (node (lf 981902380672499858) (lf 1035951067651424352) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7315726417) (lf 666610814203101198) (lf 7315726417) (lf 7315726417))) (node (node (lf 963853893275631750) (lf 1008905281503756340) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550600218) (lf 8043708256622689763380) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 1022405086409916438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66527500640313) (lf 828743699323617300) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 11476983971) (lf 113261241024556) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1144014369366933558) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690018385) (lf 1044959919260631078) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227927) (lf 8560036932408750424090) (lf 3227927) (lf 3227927)))) (node (node (node (lf 139271) (lf 3178841) (lf 7674674288259443916838) (lf 139271)) (node (lf 130304007577741) (lf 17046683732) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465414) (lf 1144031961552699476) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 109412288176133264657432618) (lf 8559982881516640485388) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5435957263) (lf 12214919222) (lf 1044949469739221052) (lf 5435957263)) (node (lf 101716973740197) (lf 9372080991117006307372) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 1022405085738827788) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007251) (lf 8117504219226196017166) (lf 2007251) (lf 2007251))) (node (node (lf 14563877015) (lf 963882479503720524) (lf 14563877015) (lf 14563877015)) (node (lf 4094074925) (lf 9371927873127721943092) (lf 4094074925) (lf 4094074925)) (node (lf 53332555767885) (lf 1022413882771505178) (lf 53332555767885) (lf 53332555767885)) (node (lf 1139548161054703836) (lf 8117423157731438084116) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 30239724216359) (lf 123156980039726) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028807) (lf 981886980059775034) (lf 7047028807) (lf 7047028807)) (node (lf 123710025212121) (lf 1022425979412856888) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260711) (lf 8191210137324945391642) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1253521) (lf 3391845) (lf 828759092486406192) (lf 1253521)) (node (lf 105015240155303) (lf 138553498501216) (lf 105015240155303) (lf 105015240155303)) (node (lf 8781587041621250719886) (lf 1144052852273938516) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941613) (lf 792710504258076684) (lf 1941613) (lf 1941613))) (node (node (lf 14027202705) (lf 15436128358) (lf 8191345269503022563398) (lf 14027202705)) (node (lf 34638307581975) (lf 9371783754641110941742) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 1022399588314824718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566565) (lf 7010456383720266088468) (lf 8389566565) (lf 8389566565))) (node (node (lf 2214813709) (lf 1035945571099918422) (lf 2214813709) (lf 2214813709)) (node (lf 105015911309487) (lf 8265060179407863906358) (lf 105015911309487) (lf 105015911309487)) (node (lf 1135030266232520908) (lf 1022418281220735008) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8523817057) (lf 7674593214670058078230) (lf 8523817057) (lf 8523817057))) (node (node (lf 3288670247) (lf 102266795671606) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 112158239785036) (lf 15638143177) (lf 15638143177)) (node (lf 827491) (lf 1022425979815510078) (lf 827491) (lf 827491)) (node (lf 3473717) (lf 7969741125347505913888) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 8191291205416773091360) (lf 1204357)) (node (lf 3154485291) (lf 12483231802) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939109294114947140) (lf 1035940072535146572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407143297191) (lf 1044959922079203408) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 3020038157) (lf 3539313) (lf 999900278654730296) (lf 3020038157)) (node (lf 11879686313) (lf 6863008545114027376684) (lf 11879686313) (lf 11879686313)) (node (lf 1008921229322190992) (lf 9371954915616207143002) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7449927727) (lf 8117450174931155845132) (lf 7449927727) (lf 7449927727))) (node (node (lf 810731505810817156) (lf 95666572001326) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11511308765289616048152) (lf 8264961099116549947444) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1794139) (lf 1022418280415428628) (lf 1794139) (lf 1794139)) (node (lf 17114783959) (lf 7674584206371291693076) (lf 17114783959) (lf 17114783959))) (node (node (lf 10478164998020239933452) (lf 126452897874022) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 1613893) (lf 981884782378696758) (lf 1613893) (lf 1613893)) (node (lf 140202833862863) (lf 1022439172210409508) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244301) (lf 8191291199919214952470) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3457359) (lf 855774093315112996) (lf 1155205)) (node (lf 26941055082509) (lf 13825245262) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629901) (lf 9371927887421373104206) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638249640) (lf 8191020978444014092300) (lf 15638249640) (lf 15638249640))) (node (node (lf 9961593105863934074886) (lf 3441021) (lf 972885277557686332) (lf 9961593105863934074886)) (node (lf 1482805) (lf 8265105209906579554348) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 1144040757645852772) (lf 48933972254741) (lf 48933972254741)) (node (lf 663601) (lf 693632411967373326) (lf 663601) (lf 663601))) (node (node (lf 1677910037) (lf 1144013270325116980) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 98962758074420) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956382669815962) (lf 1022418280549646358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007707) (lf 7969822183543728963604) (lf 1007707) (lf 1007707))) (node (node (lf 55528894308389) (lf 11543543852) (lf 55528894308389) (lf 55528894308389)) (node (lf 118211393151171) (lf 9371864826031473524794) (lf 118211393151171) (lf 118211393151171)) (node (lf 53332689952801) (lf 138000520937520) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375389) (lf 8560081968405024210970) (lf 3375389) (lf 3375389)))) (node (node (node (lf 335897) (lf 3293529) (lf 936839987327369254) (lf 335897)) (node (lf 8707655931444491223180) (lf 14362280022) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945543) (lf 1135026961187029076) (lf 122609573945543) (lf 122609573945543)) (node (lf 1941707) (lf 7010483400919983849484) (lf 1941707) (lf 1941707))) (node (node (lf 3288604689) (lf 13825515598) (lf 1044956066809086012) (lf 3288604689)) (node (lf 134702322458773) (lf 8264952088618760306734) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 1022418279878557708) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023603) (lf 8560280120191559106574) (lf 2023603) (lf 2023603))) (node (node (lf 12416458905) (lf 117656804573268) (lf 12416458905) (lf 12416458905)) (node (lf 11658900734477227950124) (lf 1035926877187637300) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 6510321741) (lf 1022424877887946778) (lf 6510321741) (lf 6510321741)) (node (lf 140204310388959) (lf 8560172037099036901396) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88859811120682653817520134) (lf 139649654702126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 9371954898024021098554) (lf 5973352521) (lf 5973352521)) (node (lf 123710025179297) (lf 1022438074040942648) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440941) (lf 8560181047596826542106) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646745) (lf 3539301) (lf 936845484885508144) (lf 1646745)) (node (lf 105015105904807) (lf 16912449636) (lf 105015105904807) (lf 105015105904807)) (node (lf 1712209) (lf 9298140915524447191126) (lf 1712209) (lf 1712209)) (node (lf 892973) (lf 8117360102938608271372) (lf 892973) (lf 892973))) (node (node (lf 10134659219) (lf 1106040) (lf 8191327260602071187536) (lf 10134659219)) (node (lf 105015777091735) (lf 8486430111093989425198) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526426882133) (lf 1022413881966198798) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564533) (lf 8559982885914686996500) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093861909) (lf 1008926172358901850) (lf 4093861909) (lf 4093861909)) (node (lf 1144019321196298414) (lf 9371864823832450269238) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690034775) (lf 1022425977802244128) (lf 53332690034775) (lf 53332690034775)) (node (lf 1024097) (lf 7010591492808599076886) (lf 1024097) (lf 1024097))) (node (node (lf 3825541157) (lf 117659958689846) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 8265105227498765598796) (lf 6107537483) (lf 6107537483)) (node (lf 1859747) (lf 1044959920871243838) (lf 1859747) (lf 1859747)) (node (lf 3424567) (lf 8560081971703559094304) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 972865486348320800) (lf 155653)) (node (lf 11342766245) (lf 12214796342) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 8486484170782192386124) (lf 13893198019) (lf 13893198019)) (node (lf 107598678076771388835266596) (lf 1022439174357893188) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1812062219) (lf 3506535) (lf 7674728336952530599984) (lf 1812062219)) (node (lf 8781442908838841073806) (lf 16912449656) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436465169) (lf 117655798054998) (lf 5436465169) (lf 5436465169)) (node (lf 8389500973) (lf 8117396131735627300876) (lf 8389500973) (lf 8389500973))) (node (node (lf 12013723795) (lf 17046757502) (lf 8191345279398627213400) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1144009971320127534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103972048106303450790821912) (lf 1022431474152505358) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8523817079) (lf 7010483405318030360596) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214764557) (lf 123154362826848) (lf 2214764557) (lf 2214764557)) (node (lf 104465954111648) (lf 981884780365381686) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825498701903) (lf 1044959918857977888) (lf 69825498701903) (lf 69825498701903)) (node (lf 3416479) (lf 891795194289553430) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 3227975) (lf 8191345248612301635616) (lf 1204363)) (node (lf 11611234467) (lf 117661435084876) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082829) (lf 8043744299713359953998) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870067985174806694) (lf 1022439175968505948) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 3506547) (lf 8560145035292481929272) (lf 112711552868493)) (node (lf 3959857203) (lf 9371783753541599313964) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 1035947769116541018) (lf 6107603027) (lf 6107603027)) (node (lf 16040911023) (lf 8191291194421656813580) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777027746147745798) (lf 95666572296238) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 833265998702641304) (lf 8264979113515059462196) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584816600607743361050) (lf 1022425976996937748) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147481) (lf 747678906030800916) (lf 8121147481) (lf 8121147481))) (node (node (lf 15100813465) (lf 139647037456504) (lf 15100813465) (lf 15100813465)) (node (lf 97926681115943860034904068) (lf 9371954895824997842998) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1008928926708973774) (lf 1022421580158320678) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178773) (lf 7674566195271317061658) (lf 3178773) (lf 3178773)))) (node (node (node (lf 188423) (lf 3391829) (lf 999889283538452516) (lf 188423)) (node (lf 90673421238059478307651596) (lf 14362001492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 1135020364117508174) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893027) (lf 6493947545257412608012) (lf 893027) (lf 893027))) (node (node (lf 7600842263877932630150) (lf 3441023) (lf 972886377069330492) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 9371927868729675431980) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 1144040757646000230) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 8560009904213916385294) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 102263507550266) (lf 3825410069) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 8043744285419708792884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321755) (lf 1022435872735952918) (lf 6510321755) (lf 6510321755)) (node (lf 2056379) (lf 882786895388966932) (lf 2056379) (lf 2056379))) (node (node (lf 99517413531813) (lf 100067235512366) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 9371873833230728282170) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6510321745) (lf 990888681689284656) (lf 6510321745) (lf 6510321745)) (node (lf 3178789) (lf 936833390257602586) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253511) (lf 3473755) (lf 8117423167627042734118) (lf 1253511)) (node (lf 34637904994343) (lf 126458467762266) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405666967695) (lf 126450683117652) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958059) (lf 8560009903114404757516) (lf 1958059) (lf 1958059))) (node (node (lf 11879456911) (lf 14362402902) (lf 8560226106682844512324) (lf 11879456911)) (node (lf 1098977826827436180) (lf 8043600166933097791534) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415255) (lf 1022431474018287628) (lf 135804250415255) (lf 135804250415255)) (node (lf 1728691) (lf 675621311992741908) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 126452897726548) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216672815) (lf 1135006070466347060) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369933) (lf 1022438072027676698) (lf 8389369933) (lf 8389369933)) (node (lf 1148555360443547838) (lf 8117540251321749930004) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 6715398561535624495238) (lf 117659824472116) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564270279) (lf 8265069198701746569292) (lf 14564270279) (lf 14564270279)) (node (lf 123709622460577) (lf 124807857881148) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440943) (lf 8117540254620284813338) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 286731) (lf 3506491) (lf 8117423164328507850784) (lf 286731)) (node (lf 11879653541) (lf 113262180548666) (lf 11879653541) (lf 11879653541)) (node (lf 14698504331) (lf 8486511192379956658252) (lf 14698504331) (lf 14698504331)) (node (lf 108203214782563847118798886) (lf 1022435875957178438) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624254603) (lf 3391851) (lf 8117504237917893689392) (lf 13624254603)) (node (lf 1450033) (lf 783720901215895596) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 9298194958719975735382) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906480301) (lf 972854491232043020) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 963864887183458348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 9371954891426951331886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 1044959917650018318) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800679) (lf 8191075026037589147668) (lf 8523800679) (lf 8523800679))) (node (node (lf 6241394701) (lf 126452763508836) (lf 6241394701) (lf 6241394701)) (node (lf 104465954111648) (lf 1144014369366638646) (lf 104465954111648) (lf 104465954111648)) (node (lf 69825364418639) (lf 124805576097828) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 999881586957058070) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3375437) (lf 792723698397610020) (lf 1597587)) (node (lf 12550791339) (lf 13691191372) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 963883578008715342) (lf 121510062301381) (lf 121510062301381)) (node (lf 57731273498665) (lf 5903624713299868942348) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828891447050372) (lf 3449251) (lf 882809985133166652) (lf 918828891447050372)) (node (lf 12148170915) (lf 9371864818334892130348) (lf 12148170915) (lf 12148170915)) (node (lf 14430134419) (lf 9372081016405773746266) (lf 14430134419) (lf 14430134419)) (node (lf 909393) (lf 8560262104693537964044) (lf 909393) (lf 909393))) (node (node (lf 118207768879251) (lf 98964972666932) (lf 118207768879251) (lf 118207768879251)) (node (lf 33539064487963) (lf 918833286741590068) (lf 33539064487963) (lf 33539064487963)) (node (lf 121510733439131) (lf 1022439171136667668) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121032793) (lf 7674638249566820237332) (lf 8121032793) (lf 8121032793))) (node (node (lf 11208532131) (lf 100067101294636) (lf 11208532131) (lf 11208532131)) (node (lf 112163609419908) (lf 1035927977907241014) (lf 112163609419908) (lf 112163609419908)) (node (lf 1843297) (lf 1022435873809694758) (lf 1843297) (lf 1843297)) (node (lf 3326229) (lf 8117306067439661121562) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1237127) (lf 3424599) (lf 8191327236412815376420) (lf 1237127)) (node (lf 95119232770189) (lf 15435874388) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 1035945568885194836) (lf 44535523106831) (lf 44535523106831)) (node (lf 811083) (lf 7969687071156861091852) (lf 811083) (lf 811083))) (node (node (lf 1140973581) (lf 11678048302) (lf 972891874627551292) (lf 1140973581)) (node (lf 93091568025198314593337364) (lf 9371981911925203976236) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775721031) (lf 1022398488668962828) (lf 52232775721031) (lf 52232775721031)) (node (lf 111830139851395718072385586) (lf 1044913185855340558) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893333) (lf 927853682484691020) (lf 10268893333) (lf 10268893333)) (node (lf 4094124077) (lf 8265123228703135580212) (lf 4094124077) (lf 4094124077)) (node (lf 68725718605901) (lf 1022405086678351898) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105000128748) (lf 999880487445430292) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 810742502000967812) (lf 11677630510) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 4899528773) (lf 8265105217603160948794) (lf 4899528773) (lf 4899528773)) (node (lf 53332287299617) (lf 124806918275128) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 1044919782925107226) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253509) (lf 3318163) (lf 7969930279830390702118) (lf 1253509)) (node (lf 61026049777679) (lf 15033204832) (lf 61026049777679) (lf 61026049777679)) (node (lf 131406606491791) (lf 1144040757645852756) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056363) (lf 8117306059743079727116) (lf 2056363) (lf 2056363))) (node (node (lf 14026940557) (lf 15033491552) (lf 8191291226307494019142) (lf 14026940557)) (node (lf 34638441930791) (lf 8043618181331607306286) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191327264458147414166) (lf 1022439170599796748) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131109) (lf 6493947549655459119124) (lf 8121131109) (lf 8121131109))) (node (node (lf 119859250946194) (lf 1008923970718318597) (lf 119859250946194) (lf 119859250946194)) (node (lf 12819292335) (lf 837769594302578742) (lf 12819292335) (lf 12819292335)) (node (lf 139103322218701) (lf 1022407286104293408) (lf 139103322218701) (lf 139103322218701)) (node (lf 1040509) (lf 8560280123490093989908) (lf 1040509) (lf 1040509))) (node (node (lf 8486322024707295297670) (lf 12080578612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 1008918473160163404) (lf 15638012101) (lf 15638012101)) (node (lf 1013431976714698912) (lf 124809468690492) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309873) (lf 8560280126788628873242) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548899) (lf 3547567) (lf 8560181050895361425440) (lf 548899)) (node (lf 15637815465) (lf 123157785346106) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 1035940071327170636) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805324288199) (lf 1022435876628267088) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11476885643) (lf 3539307) (lf 936849882932019256) (lf 11476885643)) (node (lf 11879702701) (lf 810742496564248620) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322191048) (lf 8486511200076538052698) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 909391) (lf 8117423153333391573004) (lf 909391) (lf 909391))) (node (node (lf 83418980840614172431630340) (lf 1144008872278605868) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511025036863824265240) (lf 9372080992216517935150) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311374549144) (lf 1022407285298987028) (lf 119311374549144) (lf 119311374549144)) (node (lf 7986798647) (lf 738671706776043540) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241624085) (lf 139646903238756) (lf 6241624085) (lf 6241624085)) (node (lf 13356277955) (lf 8265123229802647207990) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862875) (lf 1022431475628900388) (lf 140202833862875) (lf 140202833862875)) (node (lf 3260681) (lf 8560145016600784257046) (lf 3260681) (lf 3260681)))) (node (node (node (lf 172037) (lf 3359055) (lf 828752495416639524) (lf 172037)) (node (lf 1417261) (lf 117661569302606) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 8486484171881704013902) (lf 130306960629957) (lf 130306960629957)) (node (lf 8121032745) (lf 7010429357724455305228) (lf 8121032745) (lf 8121032745))) (node (node (lf 9961448974183116652550) (lf 3375485) (lf 990896377800671292) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 94566053740588) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369429) (lf 9371981940512506298464) (lf 48933972369429) (lf 48933972369429)) (node (lf 860241) (lf 7305577264003856629774) (lf 860241) (lf 860241))) (node (node (lf 963870386017198214) (lf 98964972798004) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 94905178115550791936065562) (lf 8265069185507607035956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029675162) (lf 1022407285433204758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643491687329514818043960) (lf 7010591491709087449108) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013854883) (lf 11543412780) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 9372080996614564446262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338137) (lf 96763667513392) (lf 6510338137) (lf 6510338137)) (node (lf 3277079) (lf 792718200839471130) (lf 3277079) (lf 3277079)))) (node (node (node (lf 204817) (lf 3211609) (lf 8117396146029278461990) (lf 204817)) (node (lf 130303739076749) (lf 119861129461846) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644899552838074382) (lf 1008926169741606996) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958125) (lf 6493974566855176880140) (lf 1958125) (lf 1958125))) (node (node (lf 2214731789) (lf 12483338298) (lf 990910671452045372) (lf 2214731789)) (node (lf 101716973625493) (lf 6862999539014284247086) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 1022407284762116108) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007219) (lf 8560226076996030562318) (lf 2007219) (lf 2007219))) (node (node (lf 10805780629) (lf 112159112331340) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810925) (lf 1008905279289163828) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057749) (lf 1022418280818081818) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089087) (lf 8191210134026410508308) (lf 2089087) (lf 2089087))) (node (node (lf 56628540203047) (lf 126455514972206) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 981886981401952314) (lf 5436416069) (lf 5436416069)) (node (lf 123710025212113) (lf 1022431476971077688) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309863) (lf 8560145018799807512602) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1384593) (lf 3424613) (lf 855780690384879664) (lf 1384593)) (node (lf 97318524477583) (lf 139653010145376) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297806) (lf 8265123247394833252438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 893029) (lf 7231916387398939181068) (lf 893029) (lf 893029))) (node (node (lf 1204243) (lf 15436144742) (lf 8560280150977884684358) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 918829989548884014) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1022405085873045518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566549) (lf 7674539170375017906196) (lf 8389566549) (lf 8389566549))) (node (node (lf 4093911067) (lf 117656670634070) (lf 4093911067) (lf 4093911067)) (node (lf 140200551866551) (lf 918834386253217846) (lf 140200551866551) (lf 140200551866551)) (node (lf 138553297944780) (lf 124805307662368) (lf 138553297944780) (lf 138553297944780)) (node (lf 1040481) (lf 8117315072439892623382) (lf 1040481) (lf 1040481))) (node (node (lf 3825541159) (lf 112162400469046) (lf 3825541159) (lf 3825541159)) (node (lf 8560262142083443769540) (lf 1135019264605585484) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 843875) (lf 1022431477373730878) (lf 843875) (lf 843875)) (node (lf 3506485) (lf 792721499374354464) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 8560226086891635212320) (lf 1335429)) (node (lf 3959791659) (lf 138550948364346) (lf 3959791659) (lf 3959791659)) (node (lf 100344237589254090412032012) (lf 1135019264605880396) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 135805189808295) (lf 990910671921840216) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5167521805) (lf 3359091) (lf 1044936275599523896) (lf 5167521805)) (node (lf 11879686289) (lf 7527091331768779194412) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229322158224) (lf 1035947767908565082) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523735087) (lf 8560172032700990390284) (lf 8523735087) (lf 8523735087))) (node (node (lf 98966046916740) (lf 981880385204600878) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416639157) (lf 8486322028001467220020) (lf 12416639157) (lf 12416639157)) (node (lf 52233044189211) (lf 81370504724500) (lf 52233044189211) (lf 52233044189211)) (node (lf 17114783927) (lf 7969732111551181389844) (lf 17114783927) (lf 17114783927))) (node (node (lf 10478164998019837231116) (lf 1135033558995271782) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 55531042086981) (lf 9298140897932261146678) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610245099727) (lf 1044959919126413348) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162383) (lf 8560262110191096102934) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1220741) (lf 3178833) (lf 882795691481989156) (lf 1220741)) (node (lf 33538393350157) (lf 126457662455886) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132676) (lf 1008919574282502222) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108541313192) (lf 8559955859918876213260) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 9961593105863866925062) (lf 3473789) (lf 990899676335603772) (lf 9961593105863866925062)) (node (lf 31339638579221) (lf 963864886311043116) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995510293) (lf 138546787582052) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577299093589848621104) (lf 8117261024846317568014) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 2214797335) (lf 100064484425782) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078634) (lf 1035926877187506228) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810525) (lf 124804636573718) (lf 1810525) (lf 1810525)) (node (lf 1007675) (lf 8117396136133673811988) (lf 1007675) (lf 1007675))) (node (node (lf 55528894341157) (lf 11543707692) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023044291) (lf 7896134307331279798330) (lf 127008023044291) (lf 127008023044291)) (node (lf 6510338081) (lf 1022424879364341808) (lf 6510338081) (lf 6510338081)) (node (lf 3178785) (lf 828746997858500634) (lf 3178785) (lf 3178785)))) (node (node (node (lf 598041) (lf 3342681) (lf 972868784883204134) (lf 598041)) (node (lf 1062946280693907596) (lf 138552827412566) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 131405666967751) (lf 1144034160575987796) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941675) (lf 7674566187574735667212) (lf 1941675) (lf 1941675))) (node (node (lf 5436088337) (lf 13825531982) (lf 1044957166320730172) (lf 5436088337)) (node (lf 828761849185206420) (lf 9297969756748374245422) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881991) (lf 124803965485068) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056419) (lf 8560289127390813863950) (lf 2056419) (lf 2056419))) (node (node (lf 14563942553) (lf 119855693643860) (lf 14563942553) (lf 14563942553)) (node (lf 1564735) (lf 98964100382772) (lf 1564735) (lf 1564735)) (node (lf 8389402717) (lf 1022425977399590938) (lf 8389402717) (lf 8389402717)) (node (lf 140204310257855) (lf 7969930269934786052116) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 88859811120685952419553286) (lf 100067638165556) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047094345) (lf 1144016568390025274) (lf 7047094345) (lf 7047094345)) (node (lf 123710025113761) (lf 1022439173552586808) (lf 123710025113761) (lf 123710025113761)) (node (lf 3457325) (lf 7969930273233320935450) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646761) (lf 3359079) (lf 972874282441343024) (lf 1646761)) (node (lf 105015105904783) (lf 17046683748) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750412365) (lf 9371927891819419615318) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389501029) (lf 8560081960708442816524) (lf 8389501029) (lf 8389501029))) (node (node (lf 10403094675) (lf 16912449541) (lf 8560262142076933308496) (lf 10403094675)) (node (lf 101717107859607) (lf 927837188803641390) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 1022418280012775438) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852433461) (lf 6051252713483388846100) (lf 7852433461) (lf 7852433461))) (node (node (lf 6241345557) (lf 119855693725786) (lf 6241345557) (lf 6241345557)) (node (lf 12819308721) (lf 8043708257722201391158) (lf 12819308721) (lf 12819308721)) (node (lf 53332690034767) (lf 1022431475360464928) (lf 53332690034767) (lf 53332690034767)) (node (lf 991329) (lf 7674674279463350894614) (lf 991329) (lf 991329))) (node (node (lf 7046766629) (lf 119858981978166) (lf 7046766629) (lf 7046766629)) (node (lf 6107553867) (lf 8486466156383682871372) (lf 6107553867) (lf 6107553867)) (node (lf 57731139018789) (lf 1022425980218163268) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473719) (lf 828750296393383968) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 548869) (lf 3391803) (lf 990879885126238240) (lf 548869)) (node (lf 11879653543) (lf 138550679928886) (lf 11879653543) (lf 11879653543)) (node (lf 14698537163) (lf 981896877006602316) (lf 14698537163) (lf 14698537163)) (node (lf 1892455) (lf 1044959921273897028) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3539303) (lf 7969876242132420296752) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 17046683768) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223437) (lf 1135024762163855446) (lf 6510223437) (lf 6510223437)) (node (lf 7315497005) (lf 855760899175579660) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161207443) (lf 810742499852582956) (lf 8560280160873489334360) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 963865985822670894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103972048137830297584074776) (lf 1022435872199081998) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121147495) (lf 7674566191972782178324) (lf 8121147495) (lf 8121147495))) (node (node (lf 4093911061) (lf 1035951068658057312) (lf 4093911061) (lf 4093911061)) (node (lf 12752191664) (lf 100062269702198) (lf 12752191664) (lf 12752191664)) (node (lf 52232909938767) (lf 1022408385884373028) (lf 52232909938767) (lf 52232909938767)) (node (lf 3449251) (lf 936831191234347030) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3260743) (lf 8560280130087163756576) (lf 1335435)) (node (lf 12550774955) (lf 119860458373196) (lf 12550774955) (lf 12550774955)) (node (lf 121509793849541) (lf 8265105228598277226574) (lf 121509793849541) (lf 121509793849541)) (node (lf 1908841) (lf 1044959922884509788) (lf 1908841) (lf 1908841))) (node (node (lf 774698310208405636) (lf 3539315) (lf 8191327247407931654200) (lf 774698310208405636)) (node (lf 3959873587) (lf 8043699245025388494892) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 9298194960918998990938) (lf 6107619411) (lf 6107619411)) (node (lf 17114718415) (lf 8560226075896518934540) (lf 17114718415) (lf 17114718415))) (node (node (lf 84023517546404981246148614) (lf 1144009971790233646) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 9371783757939645825076) (lf 1531963) (lf 1531963)) (node (lf 104576584825607806998102042) (lf 1022431474555158548) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147449) (lf 7010510426915794632724) (lf 8121147449) (lf 8121147449))) (node (node (lf 15100813457) (lf 1144052852743716988) (lf 15100813457) (lf 15100813457)) (node (lf 918844288368394372) (lf 1035927976699265078) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1144037465621479638) (lf 1022424878693253158) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3195157) (lf 7969714100451206758426) (lf 3195157) (lf 3195157)))) (node (node (node (lf 319495) (lf 3424597) (lf 1044925280483246116) (lf 319495)) (node (lf 90673421238057828838834188) (lf 14630469716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898083468) (lf 1144027563506466894) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893003) (lf 6789095450437302304780) (lf 893003) (lf 893003))) (node (node (lf 927837190414786694) (lf 3473791) (lf 990900775847247932) (lf 927837190414786694)) (node (lf 33538661720085) (lf 9371954890327439704108) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400518164) (lf 9372081023002843512934) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 811091) (lf 792711603769704462) (lf 811091) (lf 811091))) (node (node (lf 5972893717) (lf 102263507681338) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504365) (lf 8265105214304626065460) (lf 33539064504365) (lf 33539064504365)) (node (lf 51133398294605) (lf 1022438071759241238) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389369917) (lf 936830091722719252) (lf 8389369917) (lf 8389369917))) (node (node (lf 6641602578041397330052) (lf 102266258800686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466157489772093574) (lf 102261292957754) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 53332555735073) (lf 1022438073504071728) (lf 53332555735073) (lf 53332555735073)) (node (lf 3195173) (lf 972862187813437466) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3490139) (lf 8560145025396877279270) (lf 1384583)) (node (lf 26941189316623) (lf 14630715482) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439694991) (lf 8053882964) (lf 122609439694991) (lf 122609439694991)) (node (lf 1859787) (lf 6789140486433576091660) (lf 1859787) (lf 1859787))) (node (node (lf 14026940559) (lf 14630821978) (lf 8560262135479863541828) (lf 14026940559)) (node (lf 1098979476296204436) (lf 819750797746552878) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976631447) (lf 1022435872064864268) (lf 122609976631447) (lf 122609976631447)) (node (lf 9224480056518695862450) (lf 7010438369321756573716) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073868939) (lf 8926462036) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325111) (lf 1144013269855305780) (lf 12819325111) (lf 12819325111)) (node (lf 123709890977997) (lf 1130524463084568602) (lf 123709890977997) (lf 123709890977997)) (node (lf 1148555359906676926) (lf 8191327227616722354196) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8486285992611741450374) (lf 119858847760436) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 927853681478058060) (lf 15638012103) (lf 15638012103)) (node (lf 1013431976714764496) (lf 124808529051708) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457327) (lf 8191327230915257237530) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 548875) (lf 3522875) (lf 7674737335355692335136) (lf 548875)) (node (lf 12416524453) (lf 12482936890) (lf 12416524453) (lf 12416524453)) (node (lf 1679437) (lf 1008918474770874444) (lf 1679437) (lf 1679437)) (node (lf 108203214782563297027211302) (lf 1022438074980466758) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403045515) (lf 3441003) (lf 8560280138883256778800) (lf 10403045515)) (node (lf 3288719405) (lf 9371729710346070769708) (lf 3288719405) (lf 3288719405)) (node (lf 123709085573265) (lf 1135024762164019286) (lf 123709085573265) (lf 123709085573265)) (node (lf 1957999) (lf 990868890009960460) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 1008900883457245228) (lf 1220629) (lf 1220629)) (node (lf 1515577) (lf 1144009971320258606) (lf 1515577) (lf 1515577)) (node (lf 123159866687688) (lf 1022399588717477908) (lf 123159866687688) (lf 123159866687688)) (node (lf 8523800663) (lf 8560009907512451268628) (lf 8523800663) (lf 8523800663))) (node (node (lf 6241624097) (lf 126452897726564) (lf 6241624097) (lf 6241624097)) (node (lf 12349472928) (lf 8043744286519220420662) (lf 12349472928) (lf 12349472928)) (node (lf 12913153249393756520526) (lf 1022421580024102948) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3178761) (lf 7674701301061115166742) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3440973) (lf 7969786163542802956324) (lf 1597603)) (node (lf 11745452171) (lf 138552156323916) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 9298122896727891165262) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121032807) (lf 6493920523659648335884) (lf 8121032807) (lf 8121032807))) (node (node (lf 918828891648401540) (lf 3473785) (lf 891817184522125372) (lf 918828891648401540)) (node (lf 12148170899) (lf 7896134299634698403884) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 1035951066443448416) (lf 14698569923) (lf 14698569923)) (node (lf 909361) (lf 8191345237617185357836) (lf 909361) (lf 909361))) (node (node (lf 118209782145171) (lf 963869285229969460) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178124558541550665770) (lf 8486421107193269551156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066907) (lf 1044959918052671508) (lf 122610245066907) (lf 122610245066907)) (node (lf 8121032761) (lf 8117360107336654782484) (lf 8121032761) (lf 8121032761))) (node (node (lf 11476967587) (lf 102266124582956) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 9371981917422762115126) (lf 1630279) (lf 1630279)) (node (lf 53332690051153) (lf 1022438072832983078) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162391) (lf 747682204565684250) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3473751) (lf 792724797909237798) (lf 1368199)) (node (lf 97318390243469) (lf 983124) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232238784527) (lf 117655797940308) (lf 52232238784527) (lf 52232238784527)) (node (lf 811051) (lf 8117261023746805940236) (lf 811051) (lf 811051))) (node (node (lf 2214731791) (lf 12080685108) (lf 990906273405468732) (lf 2214731791)) (node (lf 93091568007182266614972436) (lf 1135001672419835948) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 65427317923927) (lf 1022399588180606988) (lf 65427317923927) (lf 65427317923927)) (node (lf 2023669) (lf 8560172033800502018062) (lf 2023669) (lf 2023669))) (node (node (lf 10805780631) (lf 112159112200268) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860077) (lf 981883681524891700) (lf 68723570860077) (lf 68723570860077)) (node (lf 6241869901) (lf 1022407285701640218) (lf 6241869901) (lf 6241869901)) (node (lf 139105000128732) (lf 1044916484390223892) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 810742502202318980) (lf 117659421818926) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436416071) (lf 963872582892437562) (lf 5436416071) (lf 5436416071)) (node (lf 6510288929) (lf 1022421581366280248) (lf 6510288929) (lf 6510288929)) (node (lf 3211559) (lf 7969849208440028119066) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384581) (lf 3514795) (lf 8117540261217354580006) (lf 1384581)) (node (lf 91277957943850287122169894) (lf 126458870415456) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297862) (lf 138546787582036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1663147) (lf 8560027917512914272268) (lf 1663147) (lf 1663147))) (node (node (lf 11879587985) (lf 1089636) (lf 8560226107782356140102) (lf 11879587985)) (node (lf 34638441930775) (lf 837765196256067630) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571222) (lf 1044959917515800588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131093) (lf 6789095454835348815892) (lf 8121131093) (lf 8121131093))) (node (node (lf 119859250946186) (lf 1008923973335646294) (lf 119859250946186) (lf 119859250946186)) (node (lf 17114325175) (lf 9297996782744185028662) (lf 17114325175) (lf 17114325175)) (node (lf 123160135155916) (lf 1022408385615937568) (lf 123160135155916) (lf 123160135155916)) (node (lf 8523849825) (lf 8117261029244364079126) (lf 8523849825) (lf 8523849825))) (node (node (lf 1384489) (lf 138550545711156) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 112156897607756) (lf 14564335817) (lf 14564335817)) (node (lf 1013431976446263456) (lf 127558583386172) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375413) (lf 6789140497428692369440) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 7969930276531855818784) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 12483067962) (lf 15637881001) (lf 15637881001)) (node (lf 51132727140365) (lf 112158239916108) (lf 51132727140365) (lf 51132727140365)) (node (lf 135805324288167) (lf 1022438075651555408) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 972878680487854136) (lf 7453250302387237781643)) (node (lf 11879702697) (lf 810742498980167724) (lf 11879702697) (lf 11879702697)) (node (lf 8265082710607389065360) (lf 1008926171352268890) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 909359) (lf 8191210129628363997196) (lf 909359) (lf 909359))) (node (node (lf 810731505810817156) (lf 918829990421299246) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94300641405253634983526424) (lf 6863008549512073887796) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1008925627905540248) (lf 1022408384810631188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7986667575) (lf 7010501419716539875348) (lf 7986667575) (lf 7986667575))) (node (node (lf 6241624077) (lf 139647037456484) (lf 6241624077) (lf 6241624077)) (node (lf 14161600707) (lf 981884781036519478) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162959) (lf 1022435873675477028) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293449) (lf 8560172038198548529174) (lf 3293449) (lf 3293449)))) (node (node (node (lf 303109) (lf 3408207) (lf 7010591500505180471332) (lf 303109)) (node (lf 33538124898341) (lf 119860592590926) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793800333) (lf 981897976518230094) (lf 121509793800333) (lf 121509793800333)) (node (lf 108807751456828358694338600) (lf 7674512144379207122956) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9961593089371192508422) (lf 3391869) (lf 999903577189630012) (lf 9961593089371192508422)) (node (lf 12550824099) (lf 1144008871808499756) (lf 12550824099) (lf 12550824099)) (node (lf 51133264076869) (lf 1144037459111116896) (lf 51133264076869) (lf 51133264076869)) (node (lf 860209) (lf 8117234003248553295886) (lf 860209) (lf 860209))) (node (node (lf 963870385950048390) (lf 1035926879268028468) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 94905178124557991190806554) (lf 9298086853637220974644) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956933029609626) (lf 1022408384944848918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1024123) (lf 7231952420594004721684) (lf 1024123) (lf 1024123))) (node (node (lf 1351717) (lf 119858310889516) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 8043699252721969889338) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690018337) (lf 124806381404208) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293463) (lf 7674638252865355120666) (lf 3293463) (lf 3293463)))) (node (node (node (lf 335889) (lf 3227993) (lf 8560118003799113007142) (lf 335889)) (node (lf 792728653582860428) (lf 123159664394326) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858300615) (lf 1035947767908483156) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941731) (lf 6789122472035066576908) (lf 1941731) (lf 1941731))) (node (node (lf 3288473613) (lf 12483354682) (lf 999917870841004092) (lf 3288473613)) (node (lf 134702591025317) (lf 7527082325669036064814) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 1022408384273760268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 8191327224318187470862) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 112159112495180) (lf 12416393365) (lf 12416393365)) (node (lf 8389107765) (lf 8486511179185817124916) (lf 8389107765) (lf 8389107765)) (node (lf 6510321749) (lf 124804905009178) (lf 6510321749) (lf 6510321749)) (node (lf 8523604031) (lf 8560145015501272629268) (lf 8523604031) (lf 8523604031))) (node (node (lf 88858040197222780681601030) (lf 11677925422) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 9371927876426256826426) (lf 5973286981) (lf 5973286981)) (node (lf 123710025212065) (lf 1022435875017654328) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326247) (lf 8117450182627737239578) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1646737) (lf 3457381) (lf 882802288551755824) (lf 1646737)) (node (lf 131403519221927) (lf 15435874404) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125265038) (lf 981902373222563926) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1024109) (lf 7674638245168773726220) (lf 1024109) (lf 1024109))) (node (node (lf 1543675923) (lf 983045) (lf 8560289158177139441734) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 9371864819434403758126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 1022407284896333838) (lf 1777753) (lf 1777753)) (node (lf 8389566517) (lf 8117261028144852451348) (lf 8389566517) (lf 8389566517))) (node (node (lf 6241394715) (lf 117656804851798) (lf 6241394715) (lf 6241394715)) (node (lf 140200551866543) (lf 8486421108292781178934) (lf 140200551866543) (lf 140200551866543)) (node (lf 138553499295948) (lf 1022421579755667488) (lf 138553499295948) (lf 138553499295948)) (node (lf 1024121) (lf 792716001816215574) (lf 1024121) (lf 1024121))) (node (node (lf 7046766631) (lf 113261912113206) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 1144026463994544204) (lf 1663051) (lf 1663051)) (node (lf 1892579) (lf 1022435875420307518) (lf 1892579) (lf 1892579)) (node (lf 3522869) (lf 7674638256163890004000) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 8117540257918819696672) (lf 1597573)) (node (lf 3959808043) (lf 139650460008506) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939109294114947084) (lf 1144026463994839116) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9076870068535266394310) (lf 1022438076188426328) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 5167751181) (lf 3391859) (lf 7674701319752812838968) (lf 5167751181)) (node (lf 797232803100295312) (lf 819749698234925100) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1008921229187940496) (lf 119854821310554) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449731119) (lf 8117459182130410602508) (lf 7449731119) (lf 7449731119))) (node (node (lf 98966248267908) (lf 1008901982968873006) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416639145) (lf 819754096281436212) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357961290) (lf 124804502355988) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16577781975) (lf 8191093040436098662420) (lf 16577781975) (lf 16577781975))) (node (node (lf 1318945) (lf 1144040758250029158) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 9371927874227233570870) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140202699612375) (lf 1022413883576811558) (lf 140202699612375) (lf 140202699612375)) (node (lf 3244303) (lf 6493974574551758274586) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1351813) (lf 3244369) (lf 936838887815741476) (lf 1351813)) (node (lf 33538124849165) (lf 13825409102) (lf 33538124849165) (lf 33538124849165)) (node (lf 8117504253868195217548) (lf 9371954909019137376334) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 128108541313192) (lf 7969669056758351577100) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 113811198697611) (lf 3506557) (lf 999906875724562492) (lf 113811198697611)) (node (lf 29140480991253) (lf 9371909854331165917228) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 139646433427556) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958563) (lf 8559982882616152113166) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 100064484589622) (lf 3825410071) (lf 3825410071)) (node (lf 1126004372998078618) (lf 98964100251700) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555817045) (lf 1022424877619511318) (lf 53332555817045) (lf 53332555817045)) (node (lf 2072827) (lf 8191183112428646236180) (lf 2072827) (lf 2072827))) (node (node (lf 88253503491431971867082756) (lf 138550008840236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 8043708259921224646714) (lf 127008023109831) (lf 127008023109831)) (node (lf 53332555800657) (lf 1022425978875985968) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211553) (lf 7010591495007622332442) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598057) (lf 3359067) (lf 990883183661121574) (lf 598057)) (node (lf 1062944631225090188) (lf 139652339056726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912858267791) (lf 123152013983828) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958115) (lf 7969714092754625363980) (lf 1958115) (lf 1958115))) (node (node (lf 5436219409) (lf 1089620) (lf 7969876249829001691198) (lf 5436219409)) (node (lf 1098979476296319140) (lf 9371756733043346669614) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610110881943) (lf 1022421578413490188) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056403) (lf 6051207677487115059220) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 123154228576340) (lf 14564139161) (lf 14564139161)) (node (lf 34638576148527) (lf 1144013269855141940) (lf 34638576148527) (lf 34638576148527)) (node (lf 68725718556749) (lf 936833391532834842) (lf 68725718556749) (lf 68725718556749)) (node (lf 140203773386943) (lf 8117504222524730900500) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 127005875314855) (lf 102266661453876) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047159881) (lf 1135009369001230394) (lf 7047159881) (lf 7047159881)) (node (lf 123709890961617) (lf 1044959920468590648) (lf 123709890961617) (lf 123709890961617)) (node (lf 3506477) (lf 8117504225823265783834) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7379454317793767374980) (lf 3408231) (lf 990888681219260464) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 15436021862) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436465229) (lf 1008923970986836054) (lf 5436465229) (lf 5436465229)) (node (lf 7315693645) (lf 828739301277106188) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 16912523388) (lf 8191345275000580702288) (lf 12013707411)) (node (lf 135802102669479) (lf 1008901980485746734) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526963769429) (lf 124804099702798) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549813) (lf 6493974571253223391252) (lf 16980549813) (lf 16980549813))) (node (node (lf 4093861901) (lf 119855693889626) (lf 4093861901) (lf 4093861901)) (node (lf 12819308705) (lf 8265069186607118663734) (lf 12819308705) (lf 12819308705)) (node (lf 69825498701915) (lf 1022435873407041568) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162371) (lf 8117396137233185439766) (lf 3162371) (lf 3162371))) (node (node (lf 3825606697) (lf 123157516910646) (lf 3825606697) (lf 3825606697)) (node (lf 13893214411) (lf 9371909871923351961676) (lf 13893214411) (lf 13893214411)) (node (lf 59930162274341) (lf 1022431477776384068) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227961) (lf 855771894291857440) (lf 3227961) (lf 3227961)))))) (node (node (node (node (node (lf 90119) (lf 3440955) (lf 999887084515196960) (lf 90119)) (node (lf 12416524455) (lf 139650191573046) (lf 12416524455) (lf 12416524455)) (node (lf 13893197963) (lf 9298140910026889052236) (lf 13893197963) (lf 13893197963)) (node (lf 57731273252903) (lf 1044942873944719428) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403029131) (lf 3309929) (lf 8117450194722365145136) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 139654889193596) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553310987325458780586000) (lf 1144031961552814166) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16980484301) (lf 882782497342455820) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013756563) (lf 918828890909671468) (lf 8560289168072744091736) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 981880384332185646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103972048137830297449857048) (lf 1022438071222370318) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121147479) (lf 7969714097152671875092) (lf 8121147479) (lf 8121147479))) (node (node (lf 6241394709) (lf 123154228772960) (lf 6241394709) (lf 6241394709)) (node (lf 12752191648) (lf 1035927976699134006) (lf 12752191648) (lf 12752191648)) (node (lf 69825364451415) (lf 1022413883442593828) (lf 69825364451415) (lf 69825364451415)) (node (lf 3514795) (lf 972859988790181910) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3293511) (lf 8560289137286418513952) (lf 1597579)) (node (lf 11611234443) (lf 13691027532) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 963883576666538062) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274597) (lf 1044959923018727518) (lf 7047274597) (lf 7047274597))) (node (node (lf 918813498284261508) (lf 3252619) (lf 8560262128882793775160) (lf 918813498284261508)) (node (lf 12282405043) (lf 8486421102795223040044) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 1135026961187274842) (lf 14698602707) (lf 14698602707)) (node (lf 17114718383) (lf 8117540246923703418892) (lf 17114718383) (lf 17114718383))) (node (node (lf 10256777044238889312262) (lf 1144009971924451374) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638710399027) (lf 8043699249423435006004) (lf 34638710399027) (lf 34638710399027)) (node (lf 122610379350227) (lf 1022435872601735188) (lf 122610379350227) (lf 122610379350227)) (node (lf 66528440164409) (lf 8117315071340380995604) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 123156108083344) (lf 1144052852877934716) (lf 123156108083344) (lf 123156108083344)) (node (lf 109964384813188) (lf 100063612010550) (lf 109964384813188) (lf 109964384813188)) (node (lf 1144037465621479630) (lf 1022425978204897318) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3277077) (lf 8117288053041151606810) (lf 3277077) (lf 3277077)))) (node (node (node (lf 581639) (lf 3473749) (lf 8560172045895129923620) (lf 581639)) (node (lf 97318390292645) (lf 15033172052) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 981902372551442516) (lf 1695823) (lf 1695823)) (node (lf 892971) (lf 693631312455745548) (lf 892971) (lf 892971))) (node (node (lf 927837190347636870) (lf 1105925) (lf 999907975236206652) (lf 927837190347636870)) (node (lf 64324987297813) (lf 1144008871808630828) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 1144052852273938552) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 936826793187835918) (lf 811059) (lf 811059))) (node (node (lf 5972959257) (lf 102263507845178) (lf 5972959257) (lf 5972959257)) (node (lf 4094124085) (lf 963869284357554228) (lf 4094124085) (lf 4094124085)) (node (lf 68725718605909) (lf 1022439171270885398) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852565098911132447113276) (lf 972858889278554132) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 774711505958748292) (lf 112161863598126) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 8486466157489704943750) (lf 102262635135034) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6510321697) (lf 1044959919931719728) (lf 6510321697) (lf 6510321697)) (node (lf 3260709) (lf 990876586591354906) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1646727) (lf 3539291) (lf 7969876236634862157862) (lf 1646727)) (node (lf 25841409253391) (lf 138553095848026) (lf 25841409253391) (lf 25841409253391)) (node (lf 131406606491847) (lf 139646433263700) (lf 131406606491847) (lf 131406606491847)) (node (lf 1859755) (lf 738667308729532428) (lf 1859755) (lf 1859755))) (node (node (lf 10805715085) (lf 14630838362) (lf 7969930297422576746566) (lf 10805715085)) (node (lf 1499191) (lf 9297978763947629002798) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 1022438071088152588) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007157) (lf 7969669061156398088212) (lf 2007157) (lf 2007157))) (node (node (lf 102264984453258) (lf 139646903238740) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819325103) (lf 9372080995515052818484) (lf 12819325103) (lf 12819325103)) (node (lf 139103322218715) (lf 1022439171539320858) (lf 139103322218715) (lf 139103322218715)) (node (lf 9408965512754617893054) (lf 8560262109091584475156) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8486322021408760414342) (lf 123157382692916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027399365) (lf 963882476215369804) (lf 14027399365) (lf 14027399365)) (node (lf 8302034753247350751392) (lf 124809334456380) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522863) (lf 8560262112390119358490) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 286739) (lf 3309885) (lf 7969885240535582031904) (lf 286739)) (node (lf 15637749925) (lf 117660227125306) (lf 15637749925) (lf 15637749925)) (node (lf 44535388921869) (lf 9298167931624653324364) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407277777095) (lf 1022439174492110918) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11476787339) (lf 3457387) (lf 855785088431390776) (lf 11476787339)) (node (lf 11215841098488869093392) (lf 6715425585324827770924) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709085556937) (lf 1144031961552978006) (lf 123709085556937) (lf 123709085556937)) (node (lf 909415) (lf 999876089398919180) (lf 909415) (lf 909415))) (node (node (lf 5704458261) (lf 94566926286892) (lf 5704458261) (lf 5704458261)) (node (lf 31339772813353) (lf 1135002771931463726) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008925627905540248) (lf 1022401787740766228) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523800631) (lf 6493992585651732906004) (lf 8523800631) (lf 8523800631))) (node (node (lf 4093812749) (lf 8926462052) (lf 4093812749) (lf 4093812749)) (node (lf 4765294659) (lf 8265105215404137693238) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195735) (lf 1022424878559035428) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211529) (lf 7969849206241004863510) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 8117360116132747804708) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 139651667968076) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 8265123242996786741326) (lf 121510062301325) (lf 121510062301325)) (node (lf 7047274537) (lf 6789068428839538032652) (lf 7047274537) (lf 7047274537))) (node (node (lf 1171471) (lf 3187075) (lf 936853181466918972) (lf 1171471)) (node (lf 12550856883) (lf 927836089292013612) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 1144037459110953056) (lf 14698569875) (lf 14698569875)) (node (lf 7449747505) (lf 8560280119092047478796) (lf 7449747505) (lf 7449747505))) (node (node (lf 819738705199775878) (lf 981883683739484212) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94905178124558541550665754) (lf 9371864822732938641460) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 1022401787874983958) (lf 122610245001371) (lf 122610245001371)) (node (lf 8120901689) (lf 8560081965106489327636) (lf 8120901689) (lf 8120901689))) (node (node (lf 12013838499) (lf 112161729380396) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 1135007169977974838) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510338141) (lf 1022439172344627238) (lf 6510338141) (lf 6510338141)) (node (lf 3211543) (lf 8117315074638915878938) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3490135) (lf 828753594928267302) (lf 1630343)) (node (lf 130304007577765) (lf 16912449620) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 1135024762163740756) (lf 52232104501263) (lf 52232104501263)) (node (lf 614443) (lf 8191048000041778364428) (lf 614443) (lf 614443))) (node (node (lf 3288473615) (lf 12214902838) (lf 999913472794427452) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 1144008871808794668) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775720983) (lf 1022401787203895308) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 8117459183229922230286) (lf 2007267) (lf 2007267))) (node (node (lf 12416393367) (lf 963882479369502796) (lf 12416393367) (lf 12416393367)) (node (lf 8389107771) (lf 981883682867068980) (lf 8389107771) (lf 8389107771)) (node (lf 8389369947) (lf 1022408385213284378) (lf 8389369947) (lf 8389369947)) (node (lf 139105000063196) (lf 7969849205141493235732) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1368103) (lf 119858445107246) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 9371909862027747311674) (lf 5973286983) (lf 5973286983)) (node (lf 6510223393) (lf 1022424879901212728) (lf 6510223393) (lf 6510223393)) (node (lf 3227943) (lf 8117423161029972967450) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646725) (lf 3375461) (lf 8560262118987189125158) (lf 1646725)) (node (lf 97318524510375) (lf 15033368672) (lf 97318524510375) (lf 97318524510375)) (node (lf 8191291231262545068174) (lf 139646433427540) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023323630321834) (lf 7969741114352389636108) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14027071633) (lf 1106020) (lf 8191327255104513048646) (lf 14027071633)) (node (lf 31339772698647) (lf 9297996778346138517550) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 1022398488803180558) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131061) (lf 693635710502256660) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214813717) (lf 117656804687958) (lf 2214813717) (lf 2214813717)) (node (lf 17114325167) (lf 8043699250522946633782) (lf 17114325167) (lf 17114325167)) (node (lf 138553499295962) (lf 1022413883174158368) (lf 138553499295962) (lf 138553499295962)) (node (lf 1040505) (lf 747680005542428694) (lf 1040505) (lf 1040505))) (node (node (lf 2751782949) (lf 139650057355316) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 1035940071327039564) (lf 15638077641) (lf 15638077641)) (node (lf 1013430876934635680) (lf 1022424880303865918) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3424565) (lf 738678303845810208) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 8117504229121800667168) (lf 1138821)) (node (lf 1400875) (lf 126456320278586) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 1144026463994675276) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108608413863) (lf 1022439175163199568) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 3482023) (lf 990893079265771576) (lf 1155085)) (node (lf 11879702673) (lf 9371756731943835041836) (lf 11879702673) (lf 11879702673)) (node (lf 941365585509941392) (lf 9298167939321234718810) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7449927759) (lf 8560145011103226118156) (lf 7449927759) (lf 7449927759))) (node (node (lf 83572884127876) (lf 95666437783598) (lf 83572884127876) (lf 83572884127876)) (node (lf 11511308765289750265880) (lf 819754093865517108) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 123159866572952) (lf 1022413882368851988) (lf 123159866572952) (lf 123159866572952)) (node (lf 17114783975) (lf 7231862348601457147924) (lf 17114783975) (lf 17114783975))) (node (node (lf 10478164998020239933460) (lf 126452763656294) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 8338874188302428700867) (lf 8486484158687564480566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202833862871) (lf 1022438072698765348) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326217) (lf 8191246163922941165590) (lf 3326217) (lf 3326217)))) (node (node (node (lf 565253) (lf 3440975) (lf 7674674287159932289060) (lf 565253)) (node (lf 33538393350181) (lf 123159127523406) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886822541) (lf 9298140911126400680014) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638249672) (lf 8117234002149041668108) (lf 15638249672) (lf 15638249672))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 1044939574134423612) (lf 81605370723237347941498886)) (node (lf 12550824083) (lf 8043744281021662281772) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076821) (lf 126451891093604) (lf 51133264076821) (lf 51133264076821)) (node (lf 7047094321) (lf 8191029986742780477454) (lf 7047094321) (lf 7047094321))) (node (node (lf 1253401) (lf 98964972961844) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 963869282075836468) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 1022413882503069718) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1040507) (lf 7674674278363839266836) (lf 1040507) (lf 1040507))) (node (node (lf 55528357437477) (lf 123156845821996) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848774) (lf 918836585276473402) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510338129) (lf 96765278126128) (lf 6510338129) (lf 6510338129)) (node (lf 3326231) (lf 8117360110635189665818) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598033) (lf 3277145) (lf 855775192826740774) (lf 598033)) (node (lf 1062946280693907620) (lf 14362116182) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114912858300559) (lf 119854821228628) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056429) (lf 720652910220017676) (lf 2056429) (lf 2056429))) (node (node (lf 5435957261) (lf 13691297868) (lf 1044953867785797692) (lf 5435957261)) (node (lf 134702591025301) (lf 810743596075876398) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 1022413881831981068) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023635) (lf 8191345238716696985614) (lf 2023635) (lf 2023635))) (node (node (lf 14563877013) (lf 1144026464464650316) (lf 14563877013) (lf 14563877013)) (node (lf 8389107757) (lf 9371954894725486215220) (lf 8389107757) (lf 8389107757)) (node (lf 68725987057741) (lf 1022421579353014298) (lf 68725987057741) (lf 68725987057741)) (node (lf 115457101795695841518534718) (lf 8117450179329202356244) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811084653856798556166) (lf 138550143057966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 8486511182484352008250) (lf 7047028805) (lf 7047028805)) (node (lf 123710025179345) (lf 990893079735795768) (lf 123710025179345) (lf 123710025179345)) (node (lf 3375405) (lf 8117459189826991996954) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384601) (lf 3506533) (lf 891809487940714544) (lf 1384601)) (node (lf 105015240155279) (lf 983140) (lf 105015240155279) (lf 105015240155279)) (node (lf 8781650092016033906830) (lf 981902374564741206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 893005) (lf 7969786150348663422988) (lf 893005) (lf 893005))) (node (node (lf 1812127763) (lf 1089656) (lf 8117540284307098763344) (lf 1812127763)) (node (lf 105015777091751) (lf 927837186387722286) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332287348821) (lf 1022408384407977998) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852564565) (lf 8191048004439824875540) (lf 7852564565) (lf 7852564565))) (node (node (lf 1812111373) (lf 1135024762163740677) (lf 1812111373) (lf 1812111373)) (node (lf 140200551833775) (lf 918834387595395126) (lf 140200551833775) (lf 140200551833775)) (node (lf 1826911) (lf 1022424878290599968) (lf 1826911) (lf 1826911)) (node (lf 8389599329) (lf 828744798835245078) (lf 8389599329) (lf 8389599329))) (node (node (lf 3288670245) (lf 12214501430) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 8043744298613848326220) (lf 5302231115) (lf 5302231115)) (node (lf 1859779) (lf 1022438074443595838) (lf 1859779) (lf 1859779)) (node (lf 3408183) (lf 8117360113933724549152) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 8191327234213792120864) (lf 1138823)) (node (lf 3959775243) (lf 113263388508236) (lf 3959775243) (lf 3959775243)) (node (lf 100344827939107644646129676) (lf 9372081008709192351820) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9076870068535266394278) (lf 1022439175700070488) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81000834017446539126980612) (lf 3424627) (lf 7969849224932702535736) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 9371765739143089799212) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1135026961187111002) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 7969930265536739541004) (lf 17114718439) (lf 17114718439))) (node (node (lf 1237015) (lf 95666437914670) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 9297978767246163886132) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608357357961242) (lf 1022421578950361108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 8560027921910960783380) (lf 16577781943) (lf 16577781943))) (node (node (lf 6509830161) (lf 138547391594616) (lf 6509830161) (lf 6509830161)) (node (lf 97926681079912863791333380) (lf 1008906378800791606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612367) (lf 1022418281623388198) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260687) (lf 6789122479731647971354) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1613957) (lf 3342673) (lf 972867685371576356) (lf 1613957)) (node (lf 90673421238059478307651620) (lf 138552290541646) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 1144027563506303054) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 128108541313192) (lf 8117243009348296425484) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 783705509597364358) (lf 3383707) (lf 1044942872669356092) (lf 783705509597364358)) (node (lf 33538930286629) (lf 981879283478380588) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762089264516544363790356) (lf 1144052852273938532) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 958547) (lf 7305631307199385174030) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 1144014369836744758) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998013082) (lf 1135006070466052148) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555817037) (lf 1022425977131155478) (lf 53332555817037) (lf 53332555817037)) (node (lf 2089211) (lf 8560117993903508357140) (lf 2089211) (lf 2089211))) (node (node (lf 88255274378863047984037892) (lf 139649520484396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 8265069188806141919290) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 6510321753) (lf 1022431476434206768) (lf 6510321753) (lf 6510321753)) (node (lf 3244321) (lf 8117396139432208695322) (lf 3244321) (lf 3244321)))) (node (node (node (lf 79791760605869320014184452) (lf 3391835) (lf 7674701309857208188966) (lf 79791760605869320014184452)) (node (lf 1062946280693858444) (lf 123159932829786) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 131406606508239) (lf 1135030259721961556) (lf 131406606508239) (lf 131406606508239)) (node (lf 2056431) (lf 8117288045344570212364) (lf 2056431) (lf 2056431))) (node (node (lf 9731956877) (lf 1106004) (lf 8560262132181328658494) (lf 9731956877)) (node (lf 1098979476296319124) (lf 7527091332868290822190) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804250415303) (lf 1022424876948422668) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859795) (lf 6124994653782087483412) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 123154362794068) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 1035926878395613236) (lf 69823216705591) (lf 69823216705591)) (node (lf 6241820749) (lf 1022431474957811738) (lf 6241820749) (lf 6241820749)) (node (lf 1148555360443678942) (lf 8191291198819703324692) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 127005875298467) (lf 112162266251316) (lf 127005875298467) (lf 127005875298467)) (node (lf 13490512069) (lf 1144016568390189114) (lf 13490512069) (lf 13490512069)) (node (lf 123709890961569) (lf 124807320944700) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522861) (lf 8191291202118238208026) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1006739467) (lf 3424615) (lf 999895880608219184) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 138553901154406) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436465225) (lf 9371954913417183887446) (lf 5436465225) (lf 5436465225)) (node (lf 7315693613) (lf 7010591487311040937996) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 16912539772) (lf 8560280156475442823248) (lf 14161191059)) (node (lf 135802102669463) (lf 95664223191086) (lf 135802102669463) (lf 135802102669463)) (node (lf 103971162662587912732344344) (lf 1022424877082640398) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16913440948) (lf 6789122476433113088020) (lf 16913440948) (lf 16913440948))) (node (node (lf 6241345549) (lf 1144034161046044762) (lf 6241345549) (lf 6241345549)) (node (lf 12819243169) (lf 9298086854736732602422) (lf 12819243169) (lf 12819243169)) (node (lf 53332690001999) (lf 1022438072430329888) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195139) (lf 8560117995003019984918) (lf 3195139) (lf 3195139))) (node (node (lf 7046832169) (lf 12214632502) (lf 7046832169) (lf 7046832169)) (node (lf 13758980291) (lf 8265123241897275113548) (lf 13758980291) (lf 13758980291)) (node (lf 107598678076773038304280644) (lf 1022435875822960708) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277113) (lf 891800691847692320) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p32645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ec11f521b809e13aa8f3c027080e479a805ce931ea2060c805520da41a2fcc2a48c06a43305bc0c18e4ca42f0ff42395215a42200a408081e50615484e72c8f030322402a908c04b009a0c2a907c01f004205a2906c55f0a9a3162905cf571faa05dc74c48038be61a6438981d30c151e2e3c58802a413464c13647db912e1f6a903c3fb222948160bb8d4aa4073e7477e81771ca5447e10e911ea4030a2c13651ff894a161c28f4839912e20e28fed1fb1cae05dc7d051fb82de060c72351f98e7608741ae832ca3ef178c0d351f5859221d643a88970fe147ce43988ab0fb147c63f28808a27744ec365487f83de36c241bc87f115620da8f7c89710e91e46453879100bd265602f8995037909c613881e4a3db21443d6c8af0f5947ae4408862913b22dc44e86caa3c347843d847a591621e928f4ca9706922a8a2a0c54123d12ffe629855d17fd47a62a5854717d5303e07a81228a7f47a429f8c0f0a8a317a29fc53d0a7e2fca8f4cc97180e154462c51e7878611da3fcc8ab0ff1479637c889f9156227c3654855914e21523cdc8af0f35478e42a91e1914e1efa8ead1e123aa31e28f0c5870b1630da8efc8811011462638884d5231218228eec15b01da01f28edc0ef00f9476642084c0930326044c1807c932b1f143c747f7900a1fda3c9c05f0f26215a4c9c993132a01f28ebc0e500f905b60ae807c82d705b4011816aa3ab162461651d386160c0c080814f026107de0fb81bca3a31d0435284050ece1b5c29851c18e8214d429986612381468e39f86a723452036406881310cd473e39f87170d3e1d828d6d1ad0ec1212e455884aa2631cec0b0854d22614736409880ca3970a4c14051c987de19028e3c293050947163fd8881912e22028c2c73b06be46128e1c4991165470636b8766a36f1d0c8db51bfa33219ba419c8bf1065462e2f9918aa37b038c06051bb8cca1b7c29b51b9875e18228dbc33b0da61d2a8dac743055e0d941a1465f855e197a8cfc3fd087544461f5807ca21b1d0c886834122220ad415b919ea2671d0c3a6874f0da644ca8d9c79300bd44363a1866d045e08c488647fd914e1ff28d8c859100321ac40044d7894a135a8d7c6170c791e2e3c587d6a35b1b6419d488f911e19428cec5670e9a1b4429848b58e861b8c15a82b7233a14e23c1c783116946ae3a1822b06ce0cfa884c22b0cdd217645f885c8a2301d403c81a68a1b0ef48844135820204d2278c50d00f21442275c4f10dae13aa8d4c407080600ba306c5f30c19469e2fa86a1077a1c7431151a58e321d7a8d1c3750ec146861bb8760911717d42fc81e491131e2c444865090cb1944136888b116e1f823eec83110da1f723c3c78710c9217e45b885ea33f102c8cec409005d466e0158168a33317dc2fc802e905f225c41751298ad644a28cbc67908fa46561fb809d08391f9e25185450a391e263c487e6a3271f8c8c8c8ab10fd463e10e826ca31b0864146826ca2334464328518b875e18328c4c881112e21328c3c65110c6225c447465f8cc6197c1b2833aa30b0a941965183843a0a9419a518182a204ba8bfc51d083a217445f882aa2fb217445f88b28fcb225c3f2517b83c61a8c0f35179809a078c35191488f2722543c9461187260f0213ac04d0c2209d40f242e5807a080c0d581c885b70b6c36982e4a2ef129c299517581fe03f4372517385520cea8b8c12f0e4204c28b7c2a70609442638f9108a2db0f8422d8496a2d700ec0aa807ca2ab185c1f291548c3317d430c866ea2d306ac0e3516785b6083c31e5165809a088411181e4a2c708141018256a2c30f7c1f0843aa2bf1d0c112866ea2b305741f89158a2bb1a841fe866ea2b700e41298431015145560269154a2b30134103807c822b03ec08a515781f6055408a515583ce00b41e1515387c2116424d5151809e0f9403e514f8d6a1ae480d514d814a029c3458256814b00e405247c591621f128a2c04d228945261019148a2970df41c09072a29301340d581e6a28f09c4003514583ce006c03e4007809a08140f44001801a001c000805f07621e3440fc8af103d450e247807c8d831cd48a08521065e2174360878b11661d1a8a0c7351006202c3c587871166219428f85210d7e19143a3513f8d4e0dbc3b041998e760fe40b081990f16200c42e913186661b2429141998f7220ac8988198a27b089412e82570682021c07480a6848b06ec1a882448c8f0fbc03e46438c861d1c459878b1006226c196864d0d95190e32186470d960cb489dc89f1156201a3c2c0f9023509162af839b0dee02742f8860310e61e143ec882d048a193c20f5139906219443c38890893322fc4014493892601d424c510ba21614e289bc743044a0cfa122c685048944d6344825aa23b17c437c867f223944ce32d833aa263173c20e512f8d0e15b2896c2a905c544ae3a084010a6d1d4639e868708021d443688536a2531a1c3a7512786a206ec892c1111e25448e3a084a70b36101429851218e82129c2cd84050a71201645b8804848b0274122511f85460cb288ec1bb0c05446e3cd88af1075446645b888aa22f0a9419951158e72128c2a3851ca2270e4c1ef83a6a22314dc3718340a21f154425e510d8a6e442e25684af005d44262fa86a303c2188a545c71b0ecd18e610e821b151518de31b807b0c71) (ReplayFast.packedGroup 6 0x1dc28b51418c9a498a197d141065d4a6e0a88132a533039c21f46cb8fea1b2a94bc3fd0b454a560398077034d2296329865b114946fe36686d30ec20ce6331833a82cb1a9c11588a482c705940b18339237d4a4e038849ca5230aa416f528f829a04ba933c4a124cd4a361b49282a5170a8c19952898d5219ba943c22506754a1604780c6a50708948b952818112029291ac401246949fe1de846ca4fb1c5c34f875ea4f70d9c92d52798df6227a93bc813107949d68f785fea4e706bc0e2527182220d542618747109222f2937c419105e211a90ac6eb094a13e490a52518ad64942936c69f0e2e188c30e82090c8149ae10481e2a2e304048b8526986aa1d1a408c39d1022017a933c4f909a9499688f8470a4c71e1c449521587364852930c08d017d497e10a863e8fd71fac3c7525d82aa046292dc22b0675496604680c6a4af3fc43039020a37318a4883c67d237142a6397872b2151429688390a4a42b151490a87e6a4ab230442f87e6a2fb45f43a346838d061d1a887c39b09ee128437b910ea4a704943d68780a4a31a1c3a4524f811a0302926c6590e910a5e14b829500f9492e35391a4a4930dbc923c6a70ec9491625e884910ed490e34385690e91490638c913e8663087419851c3880a159c2984331869e1d1c8e18330a47f0394062523d9072218a91dc6870e9548e635291a4a20f1cb488352378d0e1d3a28ec3f90a3948d62b28530a4671a942cc875e85770aec260523184160732917c4a324530fec28e521985360a6403e5215897a47fe4228860a3f7040409751e789d613a4255812ea3a7163c2538530a3730e6c2ff51ad8cf61d1a8d0c0ed034d4676109863ea31b1a943af518981c603128c1c21910e511be330846e87270e4c1e1517f90c2147a8a6d11910f91f9e1fc87e6833315340cc513d8e7245fa898c7432279190e39a8642a23f01249145117803e479a885c2b32429303e2f99188917f0fe489848b7a422474a458c741221522be01c914c91571c448dc48a78e824672452c73f2359228e39f91a09143061c90c489b830a47ea44bc73b223d22560218c0e84e30134138488f8e6e47fa0fbc03503ed223634a918c910f0d748c147e78e721f9a08ec03902390cc639d83308bff17c42ff46098be618220dfc035037d070601a81c0837b00d40de439f806e0e7a1cec03707390e8601b83a0813f00c404f412580860492091c043024504a60218128824f010c093412180860482089c033022502ce02080b2816f010405b40b5808202d205dc041017502e602080b883af01140eb41d9808a07620eac04503a90e8e01b83a283b701140ed487b8e76445a1d9c04707650ed602383b48763011c1d843b7808e0eda305c5f30c15210e45b884290e322dc438486d917e2232412c8bf10f5206644a88188fa322543e847c7912a1f1a3cfc8950f3d208e44a88248f9f229c3e747b1914e1ec2409c8a710451fd640987f48fbf204c3ef484f90da213a424c86d109120c6436883090e7225c44747ef91561fba422c8ab1089207645588729023204440e485b9022216a41fc811107d20a6408882890d721ac443480f90d6203a3f5c86b0fd51f4e43587d28f9321ac3e4477f91621dfa40bc8b1102d1df6457877c8f9722bc3e546cb914a1b2a449c8a30d95224645086ca911b226c3654651912619423cbc8910ca11e56446865080bf1e5c02f478f8f2a017a3c6c78f00bd1e063c6805e802b1e0400a477f8efe0052916c39b0cfa1bdc20f809704ba06d4301432d8e760cb219ac73b06690cbe39d832e86671cec19947478e6a1d1a3abc7370ead148639c85208a4b1ce4292451d8e72147228fc7390a3d148e39c85228c0317c430046038be2180a122c68504894876024921ca303012c8c051bd809246f28e8c59f23a1469639f91a4a2e3012c8b84275840a09d28bcc20322f145ee026917a8c23013c3084135809604d2894c73d225145de3a09176a2e71d0c8b95169840645a28abc03b22ad45561049154822b00ec08a515b81d6456a89fc73f227d078e02681e283cb01340f241e7809a079a0f5c04d03d50f0e02783c2878f013c1e343c1809e0f021dfc04f077d0f1602783c48ec71cfc3b147618e7e1d823b2c73f0ec91d7e39f875e8ecf1cfc3b34a8b8e7e2a2a0f4c04d03d1071e01e81c68a6b1d0429a45338e8214ca1a1c743068514e63a085388a631d0429845378e8214da3a8c5690ea11d3639e874c815700e405540a78072029a1cbc5f7072d046e01d811a822f00ec08b40c38092030a063c049018d188e2fa86228f0b00ec3c24131809604c2099c04b0265031602480c4817f012405f40c180920302054c039015102b601c80ac823300ec08c412f809604ba915c03b023918862fa86208c3f17d430f461d8bea18720e2c03d0389073601e81cc839300f40e441cb807a072a1d2c03f07490ea601f83a8874f00fc1d343ab807e0eaa19dc74306750cf63a1833c867f1d0c19f43418e860d023a7c73d0e9d1d2e39e874a8e931cf43a444578092115a8ddc7412375222e026888aa22700fc889477d8efa0052914c0bf011e489e048866ea44b164c0b552238a5205aa1cac3c30bee0e543725221895212ac01750cba19640042e49002a197173c2e690caa43f413483882ef1ee9115e0728457243b0244060423f8cfe)) (q (ReplayFast.packedGroup 6 0x35eaa21d4431c2616d470b54438b9616e470f544182ba0f8c28b543f8f66048aa1ecd2309a23432a1dc87310120ccaa1cc2651a1532262fa8c810c623222a1bc4b91a5550d62f087489a3f347c25c8deea867146c6a2543182a648aaa17c5f518d331943138c6897df2fc45f7862917d947b609191ed09fd50b607d811aa857045403193eea85317e49f954278c5a18c4656542589321fb2a11c023014d508622e83c0a83f17ec6bb541d8276048a625c047008634fa624c5f5189618a4624541b8daa1b7c2fa85f709de13b422c83c0a8335064395872d1ba950666ee872f1c415026a0485cb0b8a3872a04ce150b82384aa02d4052811505e3278522a82b17e4a09c20f039147fe8ff84c0a82350346bb540f88c24c6aa06c5cf1bf9502e2fb83a6a81335ec2e48d7ca80f17d42fb84db078550162e685cf1c25500e21583e7074950061778d30a7df00ec9f753ff9b3634b41618ddca7fb055491553fb8bea019c032863aa7f34fe467381831a514fe60c3818b19954fde6c485fb1b9d4fc6712817527e14d2e075934a8fd71fac14753f59c321ae46e353f3841a07226a3ce0f1c3e13446a353f19ad238940c3818b1a5a33b49f7c0fb010e46629f6c6cf0e914fae078849aa35f0f948d747938f2613fa9f4c3172362140a93bd277090d4f9e329865b05094f961e7838f09720ed428193e39046215a9f0c7a502254f7e0a893dd89c20f8c28951af841246ba9edc81910ad4f6630d81e6a7af101423953d5840e079a9e9c1ab03894f4607480a48c4308141098620a79f0ad4117833aa4d7188c935861ca79b1a2c12e53858dd64e1294cc0ef25314f2e0738440a793038493053c78802159429a440b8dc6102a9e2c66d045e08c445853c3894a14929e0c029039122ae2f988aaa77f053409853bd8d6611429ddc3690ec14ee638c8762916b0da43b1440b8a72102c45a53b7894e13a29dac3bd0e3a13a29d9c52d221945762fa915ca763163c8bb53af83ca0c0a9c1d3830c014eb62c79234a7570ab48ba82e2a7530abc19d53a78b2e49f29d2c87311214e8e2cc927ca74347bc431539f8bfe10649cec83110ed4e6e2c9875ea733083c0e6539787d60eaa9cac2a110d94e4e1d78c0ea7230a9c372538f84360cb29c6c68725754e2e0d581e2a33f12248cf53898db20b729c3c2a9225a0b740aa8116a70b18c42ff538390e222a29c0c6270bfd4dfe0ab850ea3ef03bc8fb532da65a0e92938c029004604ac938537da2ea4daa9bdc26903a94de608281030dc94dde04280df014a029c98d80bf07fa1aa49a3537590521e829b9c6a305014dc625c80f5022511163298661087d10f6222865908794dbe21c84290cdd4db615a822f06814dae0a98116a6d3181c0eb536785e2181c0ec47d58c0e075c1db88290fa94d963e581d526c7098405f53618062035c3c044df8c26137c1e1535f82b2038402f535d87e218f20dcc1b907414d6e02e805908960ec4093935990521eda9abc4b9071e0e7223ac10d058612e41708b3888df11bc23a53558d3e1d9a9a9c63f26a301dc28a534f81e212729a6c0710a294d2e217849ca693048400781d4a42f1a9490b4ab1a69213f427d8ab0a6932acc27b8abaa68f1a2c95b53458c4e32229a1c07b00e6126a9a0c3d10f214cfe38d8762a67b1c7c35181e10c3d4cee32c866d04ad4ce634493378dfa1d22184c423086219ba180c3090db20c0299ac21525894cce0a280f509a20492998c88111214cbe15982ad06454cb62878489077d0b66107802922ea0b640e4532b841e1902994c0fb022d4c9e21583a490d31e7c434532588b2139c1df5323810e029a049c09302d14c86626876f18a14c7e17781a903b14c7603f80b6a637021406f80c0a6331b8436a8306a62f022498ac0eb014d4c4e10581c8a62308340e3511182764c2c07b879d0f62048a02fc03f222100468d9805f0f6620a4092801107614c3e25384eca61b1bdc37c86eb16794c2e04180b4a10b0f641e99084a6130f6470c53079c1636ac3038e20a60b0be40995303899e385a938d22109d91bd637a927087270f7c1c95301835206f297fc24d038d4bf669682c51b354bee0ab922aa5f3056c28792f780ea069a97ad2cb044a1b4c1a052f3856e0d028dac22b23694bc607380aca5df053409952ed81c20312975c6a103be188a974c08d02d14b9e06f80aca5cb1bf4154874b25c7196c1a052e182220b2a8d1c3750456468c36c8342a5bf0abc1b2833c8d070d5c3798682a5bb0abc1b992cd259d4b6e3318760a56319f495852d984560d0a20fc3f9083d4b5e08884c2a5ab21743dc44b1821212c4013816882cb0dd40b252d3820204c2968d10b03ca00940b452cf8e360dcc3b052cd8cc60d0a965c6890e954b26157836506754b1e350871d077a1872962c3f10c814b0e0dd86f90c014b061a48896914b0da48df88a50e954afe186830491471c6c35388a2a57b1c1444f52bb8dfa1d2a158c2b103c94ae61108284a56f088433752b583760b22959c4a30a3d4ac61cd8602865f0d3c0b0832e86731d8c3b286d906714abe38e86e4a4ff1a8493f52ad810a00ba954c36925521d92950c367254149a637a9268a55713e425e52a98cc645ca953c14b025d47168e282f2a3071a748c152a584620cfa951c21911114a861159172a53f1e443ce529d80f6) (ReplayFast.packedGroup 6 0x1eec2e681a0a9f71b443668db51b720b4481581ef03f641348d79080a88304147ba805900aa07b40798021003205741f1944100fa144c2d581a5098e47867f9941d23c206820dcd4fb205607bc0fd904d210246bc83b94fb205607ec84082e7020a3dd402e805903da03cc01581b907e2456426381250f660e9c4119075071e0ed4302863e837341dc0dc907a85fb01740f6838f07620ed41ce860508f618f41f79078837303cc0828f7505ce016426881250f5e205c3d294fb205607ec84082fd275641d41c7951d00ba01649b884b903714eae01594ba85fb53ec81581ef209a0bf40fd9081020a3dd402c802b1b6a36e415c93ab05ae5482a7dc2e7020a3dd402c80f3005653ec38f82fd0e4241340fa908122b241eca8b907709a204943d787a52a220ae416995219e524dc4a8fd4bb20e954769fe8f28aa2f0f941e154fb83da00a46da8db92a2e53eaa8dc1a11fe554663958502aa2f0b9c07f84ab02123ca47d9951520f613c40b7817b1fe6177c83e551580b204147ba80f302421ebc3d280232a220ae49b8907502de05ec7f99513aa1e41f2a88c1ed2781543e0bb8e712a1b039c9abc435014d45660ae82ff87e2144a082c1ed1b6a36e4082935720e20bec17f9158a6af4d5c0f981f9209a0b94815550b82ee39c2a84c1c92055476e010801907ce476aa75c6b320f10416a759071029e04140f68322aa0b039c05354eb81f23ca40808fb329d605349f054eb840242040f6802903e641340f3861720ee00ac0fc902b05ca52ec83a838f0572181407c8f2900ba016407994eb20f612e408987a3103e54061da84c7026553ae100908103da4b12a3dc10102de3eca9abc0f92a0a420415c8f2903da4d5c3204105a8f607b46da8db9020a0bec38f9159a09a53f40f7902a820b053ca3d81051b6a36e48ac904d03de5404815515981f23ca40808fb322b24f860b78ff2a6bf53ac762515983da053c07c9505210251ec30b9077005245ec0f1860505723ca402e805901e6008c010801906fa542407080c126be04cc8ac844720ea131c83d83b709724f84410550981f23ca40808fb300464ae40bb8e712a0f039c0525505a8f604146da8db903f607d4100902b209a41c417d814f2a030b4438e8132a8f707b40149501210207d4100904d28f641c2a81c0c11d89540615c80f91e5207b431e935780ba0164079802300ea0f941f783f107d641dc83c907b20ea12e408987a710324d5ca7fc40d0826029c73854fd820a00a4a7dc2d1039153e60f3904ca9ef12e41d29074a9eb0f341d854f3842a01f2a78d07908ba3b12a77c5a30b4a1a9438d8760a9db032c05a54eb84fa41caa74c1f3062d539e1f183bea8b34ddc762430f81ea010c0198ff300e6539c08982b903421eec3df87ad0f225164173830f064641c2a73c7a50f7a0682a72c08501be029aa71c42d014d53861c784d30761537e07c81309207240c480807ca9bb1a943b254db87da178c28a54d983e607bc83882d32055535e04388aea9ab03eca535341808e4d02a69c019004201f2a68c017003e01f216ad175022d0b4616a82d10dc9533e1e68449090d533603880750a2d532e1f680ef0929532644e887d0c19531e21a83a49023011c1c78810a98b0b440e454c38d42187aa60c089011619baa5fc3ed02a2137428751b1a3620c62a5ec44d016952ee1f583a6a7a7080c9e954b9889602d2a5bc38f0c0e0eca04fc07f0826027a91cc0df01492ffe01c80e700f9155e1e5838f07620e7440b88208aa71a943b345418b4248e229fc5410a7e2ffc2a9855717d115062a0853ea41b48342b0854f0ac62fa2a5ac3c900ea20549ab840d014d52ce2688122a3c7478c27f54b18baa069aa57c15109ba04c2a56c78f10020c4aa55c7d303b113962728105026152a6232921ca30304048c054a782ae045aa52c469077d07060f781a90381528e41191b3000a0ec2323c0f10c8d528601b83d52365527e16b93fc9137226c71481731c61527637e81c8a9371a24a4cc6cf0e9551dea3b818902e6333aa4bc25704ba03a4053549589a23522a49c60110e321c443e5163a2c609c418281e6a92338842da8e26a91f02348cc5111819a4442a46cded02e635a2a43c667290d522e025804d26315186a308d891b960b1468c5489819a340aa43c25d28de096aa42cd11028a35f2a41c62d18c5520609c945981ea0482a17c5f50c6250bc1cd8c198c4e30625acc5f516b218b45ad5457a8ae38141e98e1890ff516443f8d9aa8ff0b14980547d828e0504693547b85f6079aa3cc0df010a02faa3bcd5502e2336aa3acdcb03123362a39c03d00720972a33c6670dc217e4367825b04ae4fbca335471a3661cc43ff8318a8df17e4989546d82ae145aa35c0dd019e340aa34c3e9074d519e16f81c8a68b17d49a28c82a8cb052c07c811696bf189c5af546385de2c5aa30d4611a3a0afc689546185820b0c6c5545f9b420b0468a545d80ee070c915545b885e029aa2cc1fb03ea3612a2bc3db07ae37f24cac1a913295156a2a818502e6343aa2acd1d02de3552a29c0d301b6338aa28c435075131266248c4ca88f511c66d81831a39511e0c29446a89f007c03080a6a89b0b4ca14544ba846045aa24c0850185511e0c48ccaa88b51146e381f11b6151160ff81f51b39501e1f19406a887510c6be8d810b62))) (q (q (ReplayFast.packedGroup 6 0x3dd430b8e71032241f409c8043205600cc02e80f302b6056483d90710586044c3d387c704be4c0482687bd235e41da12fc05d005602648d994a107b241d4993907884ab095432d825e8c2f04e4815805d01e6008c010802917fe039c052815b02b222bc119907b20e2088416181130f461e9c3d687c7260241340f1916505ce185c9999076837b18cc7ba813900ba008c010817702f639c483e8bff01ce0294053842f2a1e056c0ac8233081a41e483a907b20e2421416193710f4e1f1c40c81bd00260e72319c02102023ecc0b781771fe639c40a68bfe8c1f01d41e483e507de0fc41f5907720f241ec83a8145020a0b647ba410587e241ec1f5907507ca41dc1c783ef20f20f2403a802309a2041440f94f509c7111c225950285b300cc02e80231b6a36e40808fb302ee39c49bb80a71d8a10343cc409f9e5200cc02e8023004236d46dc809f1eea04047d982d90c1e3fcc0a684e30c6605dc0bd8e7120fa2ffc0739377014e10bca8783e51d8a103483c907520ee1e6606888108c67053401594bb20ea12e425d907b20fa0fc430ac5df0a2d138e6da8db9028a050c83d907129fa138c8ac460f9e52027ca3d8f7489bf516473842d9813e3dd401583c90c2a41dc9d5907507aa0f4c83d907902a21384a6983bf091a143a04fcf2923c241dc9d59075013e0f5483d83d320f20f941688ff305b2008c0148db51b72060c738915b09be115422d866f0496071a26fc01922a20f94014802b077e0f04285860f092a071c125830885b30f4c83c80eb030639c2168c15b01de534a04fd1e120ee4eac83a83e51e5204e4021803300ba0084014802b22ce137c319807101921e043c887ad0f320b448aa8ff317fe03bc0708e7120f23b1404f8233038d0b460118021003200a46da8db905b24564173922105a20c8a319c3e50272010c019805d003200a48a8815d20e24d6c3da87b3100246cc31981c905720c4a9adc15b1fe605748aac0f3023e507409084c705ce455490f5167a0f6478483b93ab20ea0f9479481390086047c019805d01e600a40e482b9055a4dc43d187a70f5a46cc9ad91670c2e487c090535b803203248a8802903920f940158db51b7205647f9863d01b6033430990791d8a0b4422e84ab077d4786794802b258a41ec084951e978f035c83c4109827200a408487bd81e64cbc3d1463385ce047c01080190052032403e815d02b641c490f8ff305da078c066935e8c2b0f2c9d5907485b30fc4021805d01e60574a6991590192131c92942d3824a094e9ac83b482130b649b841058272010c02e802307de0fac83c907526c252d4738405d805207b40828f75021241c40fc82012056420412983e507e20fac83b907b20ea017479482d305b30ae40e4405d820a3dd408490710402420412983e520ee0fc483d84d107d641d41c783ef20f201d40fc902b03e6413402e805903da03cc01180291b6a36e416c861503ce0b9c09287b326b6208c76283b1088e030217ec5cb03410b5e0ad8bfe84a704248388201210207b432041b98a5215ba084c1051eea016402a81ed01e600ac0849077178e0ae412981b91e5252ec83a82d320f605748ac83f1098e145ca6985ab034a47820dcc253178e0ab40dc81ed005236d46dc80ff05ae5364372904d0c2a079a169c4d100ba01649b884b90f461e9c3d5881f1032216c17e84fe84a72f1c0849077037204147ba81ed005200ac84087bd03f607d436b902b209a0b4c0f381e322f63ca4302871d038e094c83d94410d1618cc9f254418372042483b8bc7057200a43de86d7210207ec81581ed03ea41340f1917b05a63ca40f386050e3a071c129907b044236d46dc825b28823fcc0828f7500b203cc0158db51b7252cc0c387af20fa1e949b7937127cb0ea483a42538442017402c80551b6a36e40ae851309e20fb41f485ab20f241d41c7825304b64f940d08ff328830df49bb92b8a7cb36d46dc87bb103e0ecc225945884a7196434582530d1239c49f281831fe54f962ec85df0a62483483e463380b2134431993e4a7b7008c05253d9a7b613fa997c7ad2965478e0ae8322978f042483b81b9020a3dd402e805900aa07b4015832300f205740aa815920f63ca47f984d1074e478a3dec1ed210207d482681e722f6187230dc61703cd0426a7d93d91e52510483d81b903da006401587bd1fe605641be914b265e0c8c1718109209a07d4840915129760694077907520f212e42e48a46821307b40148db51b72079c0f186170c36473c95090810dca1cac0848fb32a2a544483a84b9178e0d7c6375511a3b653aa9ecc1b903da00a46da8db902aa45d419194d927b241323ded4fb288241ec0dc81ed0046008400c80291b6a36e43de92212a2241340f386170e3a420437281fb055a5422a88d44120f61ef4263805d00b2015401581f5210252ec8f1d075097217348f181a08f7b06e40828f7500b201540f6802b0b6a06843dd87bd0f5a1e94a91807907be0c8c83a82b926e116d62e585b520f241fc1f08459077d53eea20907b0372016402a81ed29f60c8c03c815502b23ca47f9951d2a22548e0828f7501e6548c83f84cf2839548e01583bf088e04147ba805900aa07b40798029294a116476290790b9604840d087bb0f3602e413081d12a43078c826551da0f604147ba805900aa131c44a95118f5a) (ReplayFast.packedGroup 6 0x8c0a691db26ae214a26fc1091e5218cc6da8db90f7a137c83c47bd80f21ef483b810902023ecc04f9081000241ec1ee86171e520174011802907ce41d41c781771ce252d440f9073076a181c13c904d05ce0bec838873127d141ce794800120f604240808fb30f7a41dc0bb8e710192132c83f940f1d8a03347f98bc78bb6069a429cbc71ce11ef608481011f663ca46da8db902ee18cc738937707c246ba30ac0d120f1183e27385cba53e0f8483c80d701a239c47628469263510ce215907c884b1e043d6889484f3181430394f882133dd4021809f2102000483d83dd0c2e3ca4019805d01e600a43de907709a218547f9810920ea09e406480e701c203bc9a087811ce23b1483c879d103e1eb4225931d076e0494130860705ce5482084c00120f6134404f908107ba185c79484b9071e042481585fb0742205c429951884f33ca4011802b04f241e41f394e31ce20644993907c84f3027c840800120f6185c79480230b9601e413c8e7126ae4bdc83e4279813e4204000907b02b241c4398807900860f7430b8f29006601740798029005636d46dc80d703224d848d9907d0f5a215c092850305ce183c17694f722f6078c8398425086609e433745cb80860f74019805d0046172c25b907d26ae39c406b91b310ae069c2d591598e56141230ad08120f60f740118183030e456430a8e7120fa0fcc03a93568f7b3dd401187bd00ea0f841ef907920ea53fc98a800120f63ca425c8043013e42041ee86170066017401491b30f1a1e9c40b937107470e8c15c85fb2a11172e02180330b964d7c7f945cb81b6172a9afc04300664c543c9935b8b56069a98acdb51b72137e06b84de8f7b3dd4021809f2102000483d83dd0c2e3ca43de84c70c2a4c547f9461580660174011802b02de060c0c391591f6639c483e90790c2a097c2e5c5cb0f254c563de84c71eea010c04f9081000241ec1ee86171e5200cc02e80f30042006409187b50f661edc40091b310b6032403e815920e21cc4281811106314bde021809f2102000483d83dd0c2e3ca4019805d01e6008c01080291b6a36e425b81911ce24ddc5ff80e71d8a056405280a720e21cc4281885110ae1eb48d9812501a20b9c307907922f6078c21193468f7b3dd43de802b077e010c04f9081000241ec1ee86171e5200cc02e8023004200643d987b72366216c064807d253e41fc26792f720f2456422e8ff31d8a056406590711ce21cc40538503085e12dc83e52f787ba036c2d88ff30a0a05643989070a53f0efc22c94a5235f41e40688ec48f7b00ac1df8f75013e4204000907b0c2e03cc09184cf20fe1164a7540018c2e027c8408f29006601740798029005636d46dc80011fe61ef483b83e3235e41e406d83db0c66060c7ba8e7100861e043cd87ad0246048426382e7077e111c94f81e304c202e4a2c529fa43e057428951e19d8a010494f930aa35f3ca40008ff322cf008c8ac47bd80463ca40008ff30f7a41e48acc183030e39c483e915581d6516a40cc60703b51ef6794861700023fcc04f908101b600cc02e93410f7e00047f980db0c2e173c0d040018c2e027c840805d004200640ad82d120f20f6c3de8f750086206483b800120fe17648aa8bff00fa39c406480e126c23b143cd844b00fe02d28aac15b25ed000640c90770f7a3dd4021809f21020b4483c83db02b6185c794803300ba36d46dc84d3089200041f49075071e0ec440f90858f024d8426fc0d109bd000622484d300860174010801917fe01f473880c901c24d840008ec50f3652e240cc7bd1eea010c04f908105a241e41ed815b0c2e0174010801907c62ffc03e8e71019203849b08ec50f3601fc40894bd20fd20461f1815b09b6176428747bd9e521e960808fb32a1604047d9815b01ce05ec83e87998bbe069a30bcf2902723dd40808fb30c2e542a168c3ed05a1185e794814520f605047f98137013e42040108bff07da53aa307c14d02b2487a16bc4b9096e41d483e83eb298d06f621683a4821f0b0c18c41058f52200418c409f813e3ca40de810f05ae39c40bb81911f6641f40808f75020a183c83d85df02b6145a307c105005612e42dac3a720e90b5e011802101ce029c16b907b097212dc83a843520f90b5e1f882d6821f043c019805d01e6008c0158ff302de060c0c38fb31ce241f408086151eea010c082825f20f6531c83a830f20f20f4c8d987c10f66507426384f10b560682187c0eb085e4c5c457425f897253dc21a9074837b027c8158f290066017407980230c1e18cc7ba8139037a3fcc0b78183030e3ecc738907d04be41ec18790770c2a16d41ec83d520f241d421593148b6b04e4021803300ba03cc01591b30f821ecca0e84c70b6a068230ac0c901b64c8c2179078861f010c1e784d129661ecc3db91b310b6067c27f425f9fe604e4019805d004600aca639075061e41dc30a80a700e2097a30ac3cb081a10bc40880db20f10c3e09c80f304be4d6c0ae87af20e21e94161811284bf00aca6390750272534c28b80c901d616ac83c83d3061d06f6794860f0c663dd404f902b037a3ecc30b8e71032241f412f94d30f32185483d479981de41e40648139008600cc02e80f300560f648d987a702260b0c83885c90f26131c26784d120fe41dc2ea852907860df48e785a484bf3ca404f860f0c66)) (q (ReplayFast.packedGroup 6 0x20f405a807f1ce209e4865951a81030014267907f09a241dc015800100f6131c1df845920f20f64a528ec5088e172c021811f00ba03cc985879d0f621e44090803520560834101921e800b02047f98005025241c2002c42520f604fc07981230f6a186c3db885b1002109483d813f000a02047f9907f00ba1cbc2d983190a020ae421994311e51186e00280811fe6000403b8073178d10ce000807b005612e425b94f7086641d2212c0811fe600142f1929500010ece13488188253452c0008207209a083481581a9042a4204002807b00ba00ac17881290f6a1f4c0ec936726f6181483b94211d8904a60798128800b02047f9800101e641e40028139027a3ca48388207209a0ecc8a582f102510ece0008215210208348158207209a01ec01587b50f920e9c83a85fb03820ae4a18400580860004039805d01e6008c01580051e52027c98a81230f661eb48d99361006a39c4052945d20550bf600981be800b00cc021805d00560bf498a800487470b0c9808233014909e60399323252a10342d584868103010c02e802b027602047d980fb1e5200cc13c907901b6027c21242fd8f66225213cc0811f6603ec8b38f28810304ec02180f3283a02043d9410983520752040c00100e60174011802b02e205d4738907d0212029c83a842f006e41e406d8005813e46ca000c00101f63ecc0408ff3000a41e413c907b05a203ac0b88e7084f30e8c0408ff305fa3b14066800520f2000407c8f75027603ec7d9804300ba03cc015827920ee05d483e940320ea00dc1ea94a10f021ecc3cd881484f302047f982fd1d8a033400080f91eea04ec021805d01e652cc3d994a104f241d21d1c0811fe60bf476280cd000a41e400080f91eea04ec021805d01e60f841f683e720ee41ec83a94b329421eca17ec00520f200046da8db901ca09e483a82d120f60bf473883a30f5e205c1d99077071e53941ea840d085e18cc1ce43b381ca008c01583e108ba53941e0944908461a8c9a380a487470004002907901ca0b4483d80f91eea02047f9813b01e600ac09194b3098e133c83b907f07c2529217ec00101023fcc07d81711f650b46010801902ae0fb403e4279800a41e400080811fe603ec7d9802b28060bf2002c0811fe6000407d8fb3004605c47388279006e41d400280df021305d49ab907c800b09e400282d1210200ac000809f01023fcc06d80f91eea04ec07d8fb301e600a476283a320ee0bfc225879d10261ec41d9810902410e8e13c803720ea00ac1ef83a504f200dc83a800101f63ecc0408ff302e239c421a82fd82ea41f213cc02b0002027c0408ff301b603e47ba813b01f63ecc021805d01e61e048d9879b0f5a1f0409184c704f241dc1d18ec52616111c1df83e305fa41ea1d1c00101f23dd40408ff30276010c015809f01b601743c0827920ee03ec7d981711ce2008400c80df074641ec0ab83e300f90e8e079805d000203ec7d980f91eea02047f9802b013e05c473880df0276010c06d878104f241dc3d68123098e008c6da8db9099e41fc0ba8469014e029483e83c7289210e411084290d4619ba13cc00101f23dd407980811fe604ec07d8fb30f5a0484173879b103e0b44840802b013e05c473880db0042006401494b304f241ec0ab82ff1d8a037c03e83e920ea0e3c1d9844726350bfe04194b885a300ac000809f01023fcc06d80f91eea04ec021805d01e60e8c3c087ad05a2048c83b84c7296641ec0ab82fe874700ac01b951e85a30f94079800101f63ecc07c8f7501023fcc01581711ce2036c09d802100521e6c3d6812102460b9c263861b077e487c223916b2616037c762409f87920e8a040c001004200ac0a9809f20f20b44a698bff1ce202041d1c3d30b69020607d8fb301f23dd40708ec5010200c4064804300ba1ef483b94b902fe1e7483e8791027e0e8c83d47bd81f63ecc07c8f750062010c02e80f300561ef483d813f0f021e6c3d68815a616048c22384c7077d1ef607d8fb302fe41f41d1c5df28d90b46168907b07e2420404f94ea85a30f2403a809f20f200040a980f91eea010c02e802b027e0b4483b83e507be420483a80370746131c267907f0b9646cc42b872b034e16ac2ea85070c6712d483e43a3806e03e47ba813f0086017407981230f664c548d942d1800203e47ba813f013e41e407983a3000a4cbc07c8f75027e0f2416843a38002027c83c863320ea0fac84080f91eea134409f83c900ea010c02e8023074621449b08e7126ae41f42de91588c6703e47ba84d1079201d4011838f0c66207c27183b08c6700dc07c8f75027e0b46021805d1b6a36e4842409f8002054c07c8f7500860174010801905a203bc8ed907b00fa41d409f83c907de0f8401b908120ee13441c783a3102a1e0404f84b50c2f41f426fc5e1034d0e8e00080f91eea03cc014881f0f5a0ed4092810985ce09e204fc023073a1034053809b1ce100060118f29021204047d987bd000241ec04f84b920ea12dca89409f8f7a137c08481011f66027c840800120f60f7430b8f29006601740798023005236d46dc863302ee05ec03a8e7120fa54149bb9357081a3b1483a804123661e343d388170746044a3decf29021204049f08fb289bf0424000907b1e5200ac26f84b9096e41d483e87bd1fe6036c06990791ce20f9c12f47bd8192) (q (ReplayFast.packedGroup 6 0x46fe1eb94b6a35f04fca59517b83de51fa8bcc1f526d145a61f48512a2cf118491f515b87de46728acc15b29b5452e10694c4a1df052ca6f50858bae52fa83fc5e3299541de0f79300a0e719cc9c250718caa521a455c697115541361f09324a0571c7c97546838ac21a0a7f9c20b25fd3dd60a793049dab16448e1489582722252138c20504e1221e39d8886823b054c08e4ec5810a48e26dcc203271536de0a993289b67037ca244c9787d2502a62fc71726a918460d5917887bf0f7c3084c53807a45a2607c71724d5214e1b993a89033203419948158e3e188a0b6c21102d91fde10581c48fab0fbc3e5c2130c81172e2de85ca8f8303ac05647bd87da144a023c4cb0b62011c9f184fe808f132c22483b08023011c26880112946000c3d981248f23010c09f8790837f07d42fd81a9037d1eae026802f03be04ba3d3c0e508c2493a3d2c65908e51e8e2d8844d090d1e3e074810484eb009413a94c08f0301c424d477d81de069a351c0eb085e4c8a324c15b034d191e0ad91f68c67194c33182568c37084c323461781e2084c14e461581de1272309c0eb29c5183ea1282ca8a971a041fc854b083117f615282f50fee0cb22e5c3d3096a10441ced3d9073916d632786491072220422886b30c11140e1fb84188a030a9c16e44e58bee17d436f86d509d2138e1f083c089bb2974520858514d10a1e03a934c84ff0a1c331827e899b17cc347888889931d3437e89ea88631b443a4426b84d610c4523443386d60c12218c26b0ac229c2212c7410862021c8dd94c08103020421d439186d246fa187c2af06ca4a1a13cc14d04f204c4174c4af0a610b66157925a85af17dc03c83a684d715541354279829a1394969853684d7156c527425f894e1674298424b863645ba07fc153022e4ca407f8536844f1b4c182412981ce041604380a480b7150c02d40bb98a6158464b40a9844e025204fced521f2112c87740818d16029421e405d875e18a4607405b8a9e152462f4005a366215c2824001800201ec03b80a9098e09e40028f7501f23ca40808fb3000201ec015805d00b612dc83e825f2a1501761e7809f20ed016e054805b20ee132c83f80051eea03e479481011f6600040b7817b1fe641f42ea929480b702a4263805b000a3dd407c8f29006604047d9800100f6017401583bf088e020426e91e08103020483c80d109c50206015800100f602a426383bf05ae39c40028f750c1e41fc26484cd07861a8407c8103004600a46da8db908aa1174762808101760834101915b025219bc366824b05be072a05dc0a9005600147ba860f20fe133426480812102000402d80f91e520174079902b0176081c83887310586041408940bb800201ec01580a9098e0f0c0028f7500ee04a438f8132810300ac0028f7502023ecc0418051000201ec05484c7078618141df844700b603e4794803300ba03cc6db8db31b6a36e4104820f042a184c826902b20e24de40d482c30dce044c04087a30f4e41d43cd87cb0efa1f1c05d81d907220704135826705d217f49d242d781ae032ca7840a980b600147ba80f91e52000407982d920ee027c0549081041e0854187902b20e241ec16182d702261eac42d872f0a050b5e054908105b241dc187907b000a3dd407c8f2902023ecc01582d72a1502a60549075000a3dd407c8f2902023ecc0008073004605ec0bb907d26ae39c2054c0a920f600147ba80f91e5212e4212902b0bf62922212c0051eea02a483d80f91e5212e416c9077013e016c01981011f66000402e820d040641c48268731008a140c0b784dd10ae3fcc76291b3084a18521d1c73105862d1a054c2d9061e41da04fc0051eea000403b807b0056027c83c80a921020f741eb907b20ea138499640a9805600147ba809f20f2016c07c8f2902023ecc000807300ba03cc0118209041e0854826902b20e20b0c187907b0866044c3d387c7260208cc0bb83d51ce241d421680a8861f00149ef8f7485b3000403d802b05b20f2c2da42d980b600147ba80f91e5204047d9800100e6008c1d1904d040605bc0bd81771fe641f4738950f061e41d483c82d909721e9483d43a38746138e76284dd800a3dd407c8f2902023ecc6da8db902ee4ddc73843a3800a3dd407c8f2902023ecc000807300460e8c271907902de10947f943a3800a3dd4023805b01f23ca4019805d0746004c1d8881f0f0203340688ff320f210960028f7501f23ca40808fb3000201dc039817b0c2d0e8e023805b000a3dd407c8f29006604047d9800100e601740118425076e0ec4303838f210241d41078215205641c4040878f0f920e8ca854081800201cc01180d101960202212c0051eea04047d98083008e016c07c8f2900660004039805d01e6008c410881f0efe1e041c780d1019641d4040d07929c639c202dc0051eea03e479481011f66000403b807300f60174011805b00a605140a1907b20e2081c9ee820d042a413483b902b2102181c0d48513098e137483f80811d8a020c22780b526ea0eda040c0c1017e111c13087d4800b000403b807b000a131c040813f04f1020600284c7000201dc03d808104f3144c83d4129877e530c1e14081800a131c021800100f6017401584f509a2133c83b907f077e172ca52844708b23b1483c83d901023ecc07d8f29006646cc3c887c10f3a) (ReplayFast.packedGroup 6 0x2b1463f811106a24b7c27c942d1e8d52961b294a490871304421887caacb0db48e786371e9a4ff4a18838690eb06ec9618875059d557e43b887910921fd4aaf54258546086c0dd8333284a0b3aab1c1cb2ac306ec1a88f12aabf131439782caaabb1c1c8ecc6ed094213e443691d8aab70d9489955598d121d3aaabd0732a9221baaaac6fd0e99554e436886f20e648dc608555186661264437554f854e0c6c181554d839e07843058cb2aa971dd453855498d3a0fdc444554786da29caa65c3fb29951fce25186ed05461c9c08887230e4a13043f982caaa8b1c6caa1c7610ec61a942d147278946044437682a302c20d1c39385230c9e192c89d8332aa83198c12d54a5a5060abca5286cd279e4c4419e52b98526096c98d92b8a94317cca5052a387f24a8aa9fc6292585529618782af11270c6c125830328ca5292393c2a30dda21844338787108a1fbc8e684c105960ccc393864d112554f6200825eaa770384060553981da54de102829caa6b1b3c62982dc9927182c64955338dfa4b2aa98c6612a5954be055934d011614daa96c4a70b3a14e2a95c25f0cc25442a94cc11195e09145ab53918e82129c3909390aa4f00f401d82e2a7231bf49c845538b3e154aa92c15f2241548e1de871d0d4249aaa90c6d90ecd21962f9869903a62192a8fc569246d547610181e4895729cc52f8589146d12a627684eb09520f02114c4ed09d61b7436f84ab0952013c11451098e7e1a9c884551b8e3254662ce8762aa2b167c8c655138a621b5c3b355118b3a4692114c2290cdd543e1fe843e87570f9c1d554fd831e39029cac709272914f629e94fcaa171a7c30e52b78d12526c95b5509a272140aa81c6ed0736491483954ff81c2447aa7ec57b245d51262509448883320bc20c54fb8be61a5c1fd8872a8f704b4255810aa57b17cc95e48b9916621749d484a31172211445d882f28f6107a9f2c44127ca110a372c6650dc9190e15286f30c8553e61ee8004a7c74f8c19954f782c2148aa78c6f30e6a1284a3346438942190aa75c079092d0e7e2fd839ea9c705dc72f54df8736140aa6dc1111271347e68f8df4a9b30fdc43954cb8d3a21ca321c7150c8553260b0943aa98f013402786228fa307543e887b2a877128ca1d488d83a62232a62c1ab03c9182e347862d0e0a182aa5fd1ef20e54ede38c93b6a8cf17cca3354bd80e2508a8bad175023552e620285910a691fce42487f2845308b4114802ea96f11f428154b5a73a107aa59c4bd1092224aa52cc5305b5528e25386e4a9431a5c444441f8a8a107aa4bc85d27514aae25092aaa8b71bb4a2d54938c9e0cca839c39b20e5521e0b093a8a9071c7c0f08306a5ab01e403b864083374ea496a819a903320649d4547fa8824d7e40385230c96227a9aec16114d11846110935f26ba184412b547b82ee130aa33c711113d517613691930c15516e2f9870526a9516634f87170c3d512627c84c0a7671a949d954418e762184433889f239a193419a53a98a8a4ea2a1dc3fb0a454f7e2a283f927bd503e32c866d04b94ece1fe93b2951700f401c825486ef1a9c1bb8a8aa7d3009c0158166a7cb123c1d353e38d8e21ca301c5450c05090e04e868504854f8610581c6a7bf461c9d453dd9e923a340c19004a7b3063c0c89004a79b055499453c5844a0aa41a0452587f614929d9c48908e54eb6115833e88174f142058340886f1b5c29c4427884e10dc33753ab8be621b2301c6f70736180c9d4c4a3274148b68f7882f24594e960c281891c754e861fc8522a71f5304053538ba92e021c12e52138a8a484a9c4c86d10dd180e9d08602a70b03a405653758ca6198421d52138dee19cc31884a307360fe490985fe96132e7416c8b08a4274e842914f9da6ea4e140c38f9c85b30dc416c519b804e466a7ced38502f63e72805d00b2426061c0c58e32a70b3bac0ba8efca6eb3fdc796816f1f6d4dc610381e4a20b152427c9104a6db461c29152658cc6199c3369264a6d318b465c53678abe1524604521f8d26487a9b0c24518394d7e12d94e504fd4d7612d94e525710e5e9358661072d4c0616f946522dd0ad615a930106854d5e33c8242a6ab1ce4251889ca43f1c542f983af243e224c178884f09b119461fc865110e6473443188bea6a71bf496592e526024c429a6c08701554c46154934d01f644b498882dea69b0aa49c381c700ee083408b82dea68f0f9432047fb843a0a940e987e585e609b43f287faa6831b349c4524b8b2e492a8a1c40502c512b625684090a6112462489142a65f089412b5271a6024db2904c1d3241249c2996c73b28754c9e10a8640a64b18a4401531d844a4ea298ac4a727594c1634593cd2626096a980c025005205a297fc74f0e9a194c3668760914f1d3c32c88a6a5ef1cdc34d821d06c221cc4048863066a1b2429152eb804a088ca4b52d1813a0d4473351b78d1208948db529f8ce6189ca499270a38b1c4c0e991c524e3189c401525b85460d149c7523f8c62520a91cd2d103d1487e2f994c882c71d0c0b14011879e00421cec3d5073947de32a9466872b013c1ca513d87f244f23d1c3d90f450ece0fa83b2a3c301ac93851db842a4d72854c3f126a5149e29393b2865f153c19750a5a1524292607c69f181d140618d8500884b10bc21242ff81a20bfa8e1c0d12979))))) (q (q (q (ReplayFast.packedGroup 6 0x157c43886fd05522022605c76f064e1bb4aa5825f06d226246578c0b16ae0c4415081110e9e1d2c2b486d318224ed4839913110f206d43fa82cc98171dbc193836706d22c2c3a086fd0552490c3a48c110a7621c4404cc7f169632ca12fd54b064e154c61e837913a229ac193835b0be2284c39d8b9f14aa1674a88927d0cc254b412f815f0ad2221c40491ef11024c948398c0a987b1dbc193836f14e52fe635492b696a70da45394b4b8bea2d4a56cc2a516962b6425181610a9251fc4434ba182c2297a5a2cb450e910b2e1888111068e0b2a5cfc21d054a1c2437684a1113e201c443832d030205e48ec4871a64a21c442144378b3e101421b951497271fbc1644b8f813a38c25bec6ed28912ca635391c6864f1dd41934b19842245aa193c327272222945384a3780e20a72454c2a905c603ec9c3472782b2069a327c3ef24bd0fd628b84ee864f154caa58a130e761dbc1fa8ba3239e2e843828327172615243938b19257644bc97f432787ea154caa5876f1746546c5c784f9094213c48e78ba10c5a1c142f98a130e761bb45cf863721be0c9c436889d10de21f483988ab16e22df42b491d0864f0c9c86b43f594260a94384876f0dda2ca432784f107ea32bc63e91cf09f218dc656862d28b6437c43e88a92042182a1fac64f1652128c50982a50e121dbc39d954b0dda17c49aa889f10da21f4454886110de0fd48e78bf90d0e4bfc3a5853b0d9a1d8c3b085770d4a48a451b4bf98c6e13c438486ed0c6241cc5fc8c0b09f2182c81090de87eb128c15286ed0e761c242f8889f10c2201c1fa464f94d62ca42518a13054a1c243b7873b2a961bb42f8889f100e21841fa87190ec615dc2a481610a3d0fd6251873d0a920584a6488870a4630f4585864f07ea1aa443d92b706962b12594ca13054a1c243b7873b0dda3f942788b291932324486e8c73239e17c4318889d09f218dc43e88a921be324c810c2eb0e652ca6aa592af0ad214ec7f284f114260a94384876f0e762ca46578c7d239e13e431b8cad0be618b48ec90d7030a063c0bc90211d5655a47f34b29aa964abc2b4853b1fca284c152876f0e761bb43188c7f239e2ca41ae93890d9a1d2c32987650aee167c52a8a3714da128490f4b298c6e13c4509954b216e437c27c834706962ca4a998ab898ff31fc6089417894213e4a815389a27e2742957cfe514260a94384876f0e76552c37692ff195e31fc2f884a12aa53f9652f8a13054a1dbcaa585532a3632bc2f88673255e14ec2b48c1120e621bc43b849910623f943088ac504360d2c8cb83332a4a30f2308c6890c213f9624c8b0b1fca549444352afaa96546c3b7874d0e9e1bf4344868727692d569c4907296a7129c9574b458da214c2308c2930c212ca62788b4516aa2d4c59484f90c524e5c86f42f383a6201c3fc82f2a76f152439353b5aa522b1286ec4a3094231ca594c4f1168a2ca45a984f9073643729c9c02902cd279e088886d13cd1fce253859b0fe6448299cca710ed229ca8efc62d110e477c40151b98ac20d3c3214fe58e7630f4585821d2a912f5e8a48280979716749db4bbf82c2505c19a4b23a85a046c15b833c93cf1fb416548438dda46e23f9c71d077a4ed48c084f28aa71fcc2a983651425154e3b787f30aa6128caa589e71086551c452871b17961d8c8e7876109f215dc5eb868d0d4a18b49c98bbe93cf1fccaa587211fca2c8c0889339114a0c3c1578ac513ce32ba99cc7f314252c8e59188a516ad3f9615386fd06364c024f3c33d279e50b4ab147f38aa61ce428c832526721fcc27881610a92279c1b68fe493cf154c2a481610fe613c499c83250e7214644f38fe5aa321c0c3938b4509f2161c0b585a51fc954662a4873918fe2d5c383872693cf154c3f985192a891fce99c85530e7215243f9836d13cd1fce2a9854926721ce43f989e7aa321c0c39389e68fe7154c2a481610e424ce419284a30e7214643768a6b0ec6473c0b585770c6e147c43086311fa655343f989e6aa9b0d1c19392bd16a954662a4873916ae0d1c3f953e3913e1e1c3258522a6734ce41b693918ede29ca99cd54b054e1bf418d82df28ca0b742a9851904960c0438f820303560794629933904420a4c2b691350706028c599c153034d210eaa582a70dfa0c6c16f946504961c6c08682dd0aa6128c3768c7f2a3213e42a48842904b0d2c10d867927c5154e3b7939114d6297caa588251666551c452871b1796128427c836d0aa61d8c8e78761177e15dcaa68bd6aa8f2f64187956696670a9c37e831b294a0b7c5ec94650e360db41824825aa8e2094535863114be552c59982a302220d1cab2955e96674e445358a5f168a2d5c25084f90e36154c3b191cf0ec22ccc2bb8b552a9b1a3402e4825a72229ac31886732a961bb415386fd06360b7c16e810d28ca06d4300886f10ee2094424951906da31fc25084f9098214ec3a655198636092c180871b0e3e06ac101954d03c94e463b78a6b14be552cab593912a322f645ab92c925be0c3c088822f285a558c562556b94d6297caa5951927222d5c08883470546557e37686730c6221d456286890e9e14ec2b48c1120e60e6caaf53918e420a9c37e831b27220b7c16e949b28ca314c18351f38ce60a34961823fa3e608faa8cc72106da5462ab4c0872a09559e2788b5717b2) (ReplayFast.packedGroup 6 0x47b433d86e714560e6c2a5815f0a8e058445c8a190d064f144dd454ba752218c8f7882f07362b54359854aa3db47b453b41dd8c46187493581dd0c81487e1f2932aa3ff097c5e851ed8eea47b28faca1504be27fa8f6c6fd14f147861b6876298d348fc63451d98c5a189c65d514d8d4a11b28a5c46d22830f8c1e1513d880a167c298510787de53ca810c54d0d0a027489e4e1b8a9e2d32137c53d0222128c8ff41b1840a06c413781e2932b07bc4ca47b18f621f3c9a44cab80fe02ca08ac1530229327e05580ad269a4e14978802300e204647ce4c7595aa0e6ca5a4803a29a200a118c0ab269a08c41a04c1f86a20b2a023c3cf008d301e1159288969b12942c29228969719fca9f4b458dc254d21cfc3d7073d2d0e0c193d8856b08bc15a47a381a21e8a598c06323c12cb63a08b4a96571bdc9584ad58dee441a55fc67f258506be0d7914a956f454403e804908dd11d6186847494530c7c59649cf85264082326c0730c810b2e33f92c3037647d212fc77527c6097c165864d139e164c93e9249145a29e453f887113ad289633e925a939f0b2c326880927c5193632693e290330d1c1a58a968c9b19343b78709054a1cec40c924304be386a40cc2cb0b1e229a179c2a505e647e2404c5930ace18443a48b450d9a19849cd46118b26194c32c832da7361b5c29842cb8eea184453393e3065a12844048611183e097c40c82cb0fda12648fc8a532496273a40cc81913ca4aec55b8653043632ac5148c7490332fdc59385972576194c8d2432d90321cec1528709065a184453048198c22097c51248098c22307c12f8709054a1cec1a3834b1032128453388090ef6157c33b8553156e2d345a1839b20e6150443b8b31106252da55bd53325762adc3298a298b2e469240cc819241a301c4488c9e903320241968abf2a662d32404caa52a662c9a308c2a50e121bb43088819183e097c516825f0e121bb42518549054a20241ae835b239e058439d93b715aa1d942bb92b310c24af45144ad58ca61a9c95d8ad48c23128c60f86ed0e120a9439d86110a8a2244404948706b6218495e91cf14e9184660f825f0e120a9439d93b710120d2c1ad89af239e128c12f8a2d04be1bb417395330c222caa60fc76f183e29a2655c55f013a19dc1cd907310ee21e441887df08421ae41214c1f983e47b43768709054a32ac40cc4a30e760584a439141103132ae251825f0dda1dbc38482a50e762aac10d936702c24e1a60fc25f0ede08cc60f8c091956476416587f1297e328260fc25f0ede1c24957873b183e54cc9db8b2ea3db097c3b78709054a487c8f6834b158547b639d84a3069647b290fc25f0ede08cc90f92af19560d1c8ec52af84be1dbc38482a50e760b9c2518545112220241ad835d161a184465f521f983e54cc1a38b2e96872d3490f8b42a48729ec52e921f89420cb270dc76f145d22463768890892b0fb424a48918be22d4c1cd867d11212e7e3b187650d9a194c3a5425f8eea4f8c5cf8e1b04be44a41a382cb0fda12648fc8a6726ae275a8bfc7172a15386e3ba876f150e44a49f14b9f8e76097c38493b684bf1dd490f89ed243e45fca20945b04be279427e92af248615a427886cd227e155470d873b13822e7c4f1545ba43e44a44f65441a43e516a8bfd3e3243e519ca2d917f288244faa33c709054a20241ae89c0a8b71dbc4f7544988021a1c2b48b44a8831b34928521fa43e4f8e3bd825ea43f1dd490f53b586ba276290fd355276a45fc9f1921f093e12849d08c78a43f4d549da917f243e164c533521f8dda4d549da927d2492487a9f1d31514cd45fe3768709054a1cec25193e302c21524404835b06ba296c8e789d714fe4924a33857722fd4f8e25186ed2496165c93e921ea76b4d54326c76f150d190e1ae864286672184433889f239a1934199538790f6201c9f1880aa43f1c24152873b243d2cb610782da96571c24152873b16562cb49c38ad4a743164c91a53898a9231e29c3c62916a9495603c9254973f0d745cf535f84160e329abc59324914d5637e9250a66f1a1c99b52b78946128463d52af8ad254f292dc39b24b549d61fb9508a4b711ec281525580e2125a926c62d14fd487e53f89d70c5a2d528fcc2a523f147b6563832d15554766561953316a1324e38e8c92a3a3088c0f151c7827e47b2241c48308a145ae34094d8a25f10142c8853897271bac15283110376496c1a28b93100d20260b0880897f31cf45fc48098e761bb42518808a1bb49543ab50218442095a453c567114d3f9631688aa99671bac3778b38995b05842a693a091232244395927499270ef427949b582c226d2648c5330a6a1b4492642cb8dda0a941654c7f9cfa3fec0b88fba987b093c0ae85e895b70d1c56d4c0b80e601c4191424f8bd21ef42f54247848e093c3374b558be64cc44014b538be20e6ca594b0b875a114256cc71d09d9225e1a88219051a090a2a9c55304be27f2307d5312a210cb637685f116a90c9e10e834b013a0a34196878b26ad097e193876f16a60c9c376835b0e121dbc12f8b0b06de552c5df8a13054a1cec384832706b61bb44e88ad9062204441a3860f112d2efe37e92bb225e1d32585cbd919321cec15284a302c220262a4944126be2efa12fc7410ede0c9c605954b0d121a1c12f836906ce32bc60893b51616)) (q (ReplayFast.packedGroup 6 0x1b8432a85f50bf2371c12d91f71ad20ca46fc836b03ca2c4c183943901f202148cc555f8d9e269c37082dd2a7e1b542fc8ad1168a071c181820b06d6371c1468b12a9331954a4c49a7aa7e1954367831b134e1d2c5b349a78bea18dc9b4831b2852366ca9f86670caa1b3c9648ded25fa269c3a58cbf997e06ec56849a79bda199c32a949b04ae09744d38be106f64fbc6fc83291ad1554e0c2948d29aa34b2aa6c3810bc64fd2aa3c1791bd95516a3282deaa7f1dd4542553d8bea18daa94c6d50dc20c1498c836b2a5154d69ff878524560c1498c807706d6222aa98c77518dd54b668b84b91b7554a6104888aa9e717d403a94f2a4d717d42fb926aa6d317d49b486310c4e330a9b4c5f526d232f2a92c6d50cce1b8432a85f50bf2458c98c551b9b2e17ec70055198cca19542fb83e72a2b11041d4548f8202523aa85c0e1050954266858df904d236c2a79c0730c7550e6a1c8db0902b1a841de8814a0830b041619040a9b35334a64c3ed09355106a208a6ea3e71c841b99288927308648f949139272244aa5fc3ef223152de5b2811118dd43dea5b85cf0b9a43da8ecc77b0ef2476466054b7a03a172480b54b596ca2d743148b60a96731bc3188c66a9471dbc6365339a8b64ce4a3fc77314dd4ce63b89338a8b7516ca33c77b2881516e5378779198d51062a98c60a3af0fb48eb4c598ab6016c2aa8c58a877154c53747a58ca61e9287ec77112b924e60358069007600f403789391326449c4b3495d8aa62572137c55504dd43c636686d125e53b5e87e8ed7089643c29f1c719094e4bca8f0c40523c14f6635283fd08ed4ef634f8717298d4e1e03180670a254d5e1bd8760a6930f8c1f6846ca6570dbc2cc9246a2db04442af916ca5e7012c02784f2a5871594244843c84b30a4c12c516d8eaa3d42651c39b194511561f0916d092e115433752a781f24a9a95eca0306c62752957ca650afa2a12952c2a906793a4e8598e93031e3d42512c551144947ae8f58c40a17742ec7a484b921a542e634c90b893cf1ce425186fb13cd4a36108829ca51704447ab52898b2e1d8a91ec3fb169a48f4229438b98160e2a93cc1831d0947b605f9261254947863528476a3171db45374525894a149289dc3e1078531063888c408dcb1d0437285388a5b1b5c296875e85e71c4c1794645894649e2210c34702c24a2a20dc4210c8a106a88cc5f50c7944568e781e491270db4a99871b112542e61ae91f903a647c41364cb5841e071a652c1bb1b19310634b918a986f1bec08882ce96ff046ca1692f2906b021c01747958e82528a37ec697075e17cc3ca9119232220d49de88aa89af45f465a84f7191d0e4602e803d00760b8211ac36d267d017611a911500ba135c1c8405da22a08d489d86fd0d9a01749468b7f186e48cc1c84b7f8d9a44eca8a928d00ba445411a86fd25122f0412f8b7f06da1d8c2c9839084970db4125405da51a0172426cf47097642e202ec05d222a08d41c8c77b0aa5017611a9115072213e4250913b23da1bf436692af109a01742bb91e0909b21342c991e0909b490c65244d7a51a135c957405d8d2e017226bd13b0d9a48cc88a8391094208d438384f923da1bf41b6954f0496490c3b18761039e047c2bb868d09ae21344408c4100ba29fa620c60b18814ac62c98762a55f08d43ba86fd140a4a2488a82350dfa4af223dc5f108f50e4695892af222a44ec11a839113f3283c12f89f8a56308d43ba913b222a08d43bd85530b2e4aa411a9115255e1bf495852bd84be286a958ca1b15d7097c5024a1184be2baa4fdca1104be27ea4cac04513294abe89d836d251a44ec11a9115255e154c36687630b2e1bf452d52af8ef608d288ad115251b1dd411a5289872244ea93ac25f069a2a7a89dc2350eea44ea935c3e50781499e20085650875496e3839266a2771bf489d8a86a4970dec19d524386da473a91fc36113ad461604e8c74a30729142c38a42a2fb13f42a9513b8ede08d288ac6fd149d41d611c9074a05741f4764826520b93a660b59323044a096a576c5390baa14da572cae506be2bb25f8c5610ac62fc2658cc93077a49fc815812d2351328e04e8e98992b12e47a04c3b873649d2606c21d29952c2e903854722f91b062a7834f0d8111ee1cd867d0aa211ea25ec4a10979130e251839b0a8a130a25ec4f7097911ee23d92748f8f1f1c3ff48b98e6e0a9489d91848a97189c53e42358a961dac11a432b8ed631b211ac2350a962a143668a3d246620ca11ac54b046a2a14368832b14ca4e84419c77914dd0cae2a58a850d9a0cac89f89d486570fec526854709461a4c8f6867b0e6a17c437386cd1066218c45d911528761d1c2bb876324fa4aa41b68a7d1432280c313871306562d52419c873230608744dd928d1431152e37e8a82846b1bf454182351499140e0788496846b1de42a591ed0cf62a143668235192a3034a8a855d073630eca5b869308fa0fdc416882b103a20cc56a86250c4e22e465842358ac22a1436692330a9647b433d8235186a3014349847d07ee0e6c281882d105620744198ad50c4a189c65188b9a4fa45fc2bb8b0a846b2a14366923323da1b9c3688593273649f432986630cc21a3429c8a3d145619ec39a85f1073611f4a5b9275105a20bc40e88bb16562b543a381b50c4e08d49c58ac88a97) (ReplayFast.packedGroup 6 0x33406c8cf886431dac3b78cba82c726940b18321176626745a294150c4a2f844938c3d14f60d6c32e866713de28740dd93b5239626fa5a2c9a506420d6c4ce8bb3187a28749da8b450bea2a044f78a7b02c6189c67e4c3d8dc20c841ad866706752d86024804d05112d1632e86670bea4524a378280933b2d142fa85f9134a07ac333832106b645cc5d98b6105d60bb469a804b187a26746d04c3d97660c841ae8a1c96c317d44d28b450bf207ac0b18d9f0cce0c841ad9173176630f4a4c8c6b1b952d16190835b02c6269432e86670dc217d43678b450502452417089a50cba0c841ad86670502249c5d9816326d237741768b60968b0c841ad816305262d12697cd6902e233b267ecddd27fe0bb43c28d48998b0bc469c4b458cba199c37086cf168a0b748f4828097c336246cd82eb124e3612190c3211767269436786550e962ecc4d2877517612d869538d4895bb17d42fc820503cd25064a08d70811b00ec2fc85f7011a03ec01749278bea17e410481e686430c840b189a50dc21b3c56e8d3b124e4a9c16f4927924e27ba56ec92702c6372c4d286e10bea17e436782ef1b42079c8a4820905ba52d46f6492782c6372c1888a848643249c19086e129322b7493d8af195e22d9c1a78b2495e30d541a38be095bb2c4c1aa8adc924f0c840b186e10d9e0b74493899d8d9e19545b0899d069e0d2c3a58ad0933b33144ce8af0998b1b3c370865524f62a8c3a5956a994b34d46a486071a7d2d8636781630dc20b74333949b03862d848fb8341194a2a1a65fcd4f1a5e0bbc6a94ca5869e1dd45ef4c6b96260d3c5784b61a9360a4c58989a38eea2c42493c9a50bea452432e86670bf201940248927038e0a4c1414941a80235b2190c5f50bf2269413081eb02c6199c3708655064231ac4a08d9d1b420e341a08b6104b6039c4d1815b034e178c35c8da89347058c6cf86e10cce0d0465f86cf1b561cbc4d18b6527de4a425b0c1631b3e04a466a823b031e3454a6a8dab0e5e2b3a4a0cc6b0642074c2fa89a504c225040b186670dc21954367874b071a0d0466293c916c236d41328cfc96c3058c37085f50d9e0d541ab8b6115960b740e191f698d70c841308163134a199c37085f518d625040e98ca506fe0d0497e927524954bf66e58d71030a51d49f78d18a4eb17d437086670682058c4d286cf05de0c445b09291254e4fbc69d8d3103123332635c5f50bf226940f581631b3e4bf4542432198d617d42fc89a504c207ac19092751b454bf6396872f1b6255946d5527584c226941bc4cbf857250aca2f4ca58bea32e433386e10bf245cc9438b611596072c6524c6b8bea269465f82612496097c6354cbf8bea17e44d2826103d60c941bc8da2987b0d74190ca1703a62bc20b1d53d26d237b40b183210702554c6c14321aa7a4da46f686cf0caa1d2c0b18dc7197e0c7ca2d83210caa199c12b815d0daa1b7c9fa954d07da17742eb952925e630f2190c5f9038e366c11b8320997f54f49b48dc71bda26949ea8db10d9e19543a586670dc217d4a148d9b04ae08dc65f8acb153e49ec0e98a8c8ff71c4c34c835d0ff5492e6618bb103a62c42190cacf0eea2b420b1d2750d9e4da432a924b0e96516ca9e89a527aa36c433386e10caa17d46f6927b06760d044a0837b1b8e058ca148c0b1b36095c930823728722a320b1c6e10cce0cec1bd83410cba199432a86cf0642549c18f899d02c6124412d80eb1d31492ea9e93690cce1b8492593f4a4eb54f49b48e21134a4f546d8865524ea3814a05807900f60f241f383231c320ae495d92fd1b3600d46f693f50702360c0a380db2ad6265297ed3692a7a51346968ded2a8e06140c781931ad2360c6768e25010e543293ad53d26d2388432a92752852513495d8d2d097231c6a988c70a4eb54f49b48e210cce195497e815524ea095c1c09329291a360a93ac6cf2a7a4da44d286550e9637b4ab5927515a155f62e68dfeaaf717dc3679251075155e6abd8e08a61355e46bc43dba6120f741ed8e12a6134c2471054038bee500aabdce190c0e36a2abccd6d0c0e360aabbc3d707ba37fa9eac5f50bf24f526c8cdfb0bf63642abacd950972344a988ccdf19ca12e4665499d8cce1b842fc86cf26220d024a0c941133a074c49352fd9bda1b8436782e325fa34b425c8b40aae712e46965571934e360aa96d52d1b8131ae63581d3171555be2fa864ea4eb2b3c5519275156955b65bc8bf5183a097c5dc556b86960d5c5f055678306337aab2c3f1223148169029563830605c46875119842644628f4c5f927c132fe8f48cbf16cd47a68f48353069a2c92aafcd6b1ae20afc6b95205a40a3442aa2c3f1223154fe102888aaa6b0dfc1815529807a199c32a825b038603ac03e44e18bea17dc27083c2aa4b36142fd8da4a9170b94181541f98d618a46374cc78daa1b842fa85f9060a09c498c49a7a83e35aa4d2d369134e1b5437085f9134a0ae4663948b2936072ca9a548b934e331c4d282b90daa1b84a45830506060b943c293fea91754fc1b28be1198e26941a38dec998f269415c89a72a5250543c29460934b26944f789a70dc254a43679544934b269ca45953f0dc21b3ca4c89a516ce0b7c16e955f0386558ca92829b029601f48778cc728b61424a0c5563aa7e199c9648be1134a37b44d3948b0daa))) (q (q (ReplayFast.packedGroup 6 0x450452f8a530b5a13b42798dfd07da0f0205cc6650dbe026429880131a4202e466f920f27dd02e604c8e01002634846db818b1aed026670180131a4202640d094d50171068637086cf0daa1b7c37280991c06004c69084330b7635da05cc5b31bfd026670180b9034237fc18a80131a421b5436f86e10d9e026428c86e50d46337c04681b719fd0236024808c862b131c26581251bf506de70185f50bee06dc2728c25078e113c6fd41b79c06111c03f88690b1904962fa85f7227502660d08dff0172380c0098d210daa1b7c2fc94650ade0c5469e814109da526c66f8043228204fc092896b18fa2ae442b8099236607b40db81c71b1d068605c80131a421b5436f86e10d9e535437281a11aee10cea18856f271a15b20d0c0131a4253540d08d58862b10bc2b641a182e215b42178cde817302e46fe8e030026348436a86df0dc21b3c2dc85b11aee37fca6a81a08173004c69080b91aee0c546db8d58862b004c69086d50dbe1b84367815f03431b940d041d581ee450409141a18cca19549b5856f0ada008ca4d843f2532029205cc0131a4202e40a7c13b28ca34f205cce031bfa036c0098d2103421eec3df87ad10aa02e46ff94a70026348407980f91a7a4504a0e40b99bfa0f6405c812589fe45f428240b99c06004c69084c7228243bc69e4033a79a373a009c1d5002600cc6dd81251c02064c6f040139b36337c07380330026373c08686e10bf21b3c94a81a7017205340ad8da505be34f498c8dff03920bbc3978b1c8173197433385f50bf2079c44580b906d6542a092c5e1029d02e636a86e1034e05342194033a4ea004c6e785f50bf203a40ea8c6b1b4a09c410281e7006637bc663864f029a37f409281a68067139c0098dcf021a33f46c782c3106a050c01985f50bf208140f382e7198e02e48d987ff062902e62fa8d53017238148ad8dfc89cf011402084e6906b004c6e7810d03fa07e46dd8cfd1b1d20462fc85f7007220d23d7c6b71c09193e0098dcf0192037406880d701b636ec67f8cdf1aee31ac0428da504e602fa273ccff1b4a0be61028273111502e61e483d9079a34ec6ff4013802602e46bb41ef8cfa4e7a009c01301de0df46f78727024b1b5432e85db17c2380a05cc0b90026060c0c38cdf0d463802062c27724c102e66ac81791bc1004e009814f1b75004e0098d3880b317540624013aace17e47f98d8f00b2369400987c51bc245ec11993d1010e05e46ac405980b237f4103888b017203740688dbb04e633fa02cc3c900b102e605c93d505f634f409c8d9d006646cc3d991c30d7236ea05cc207111609842fc81250f661e7c0f78dbb04e633fc65580b919be111c2258ff31bf6363c93581fb1c0907be2fa81ff0c6e3812009c7af002604968b993d480271ebc0198da5008a004c69e813903de139c3c6812505f237f2092c0131a7a03d409287af07da0f846ff91af1bf50be606e80db1a7236ea092cda5002634f409c81ef006601143d784e70f1a1b5437086db0bea1b3c0928dff28360e546fd82f9266504966d280131a7a04e40f78033008a1ebc273878d02ba049426391411c06175c287412581ea04e409282f985e237bc1bd82f91b75139e69e85f50bee0f2402c956f1c0a0f446fd83c3098e22520a0c3c90daa1b8436d85f50d9e37fc1e7941b176501662fa80588027004c6f7814106f636ea0a0c0131bde050417cc0d905f105066d281f1002637bc022803309ce05043c644e78bea0f24925414182820be61be8d7680b3497ca2b401380b2199c370835b00260be40b1836306c20cec4f842f98daa19743b0401385f236ec009814f8d7237f2009cda50cba0d6c0a780590daa17d43b081630eaa380c00983b38c9e3812009cd530f9a20842fb904d1bf6181c8bc80132a010be61c081d59aee06146f040599b4a1b5432e914905f237bc02c8b44818b380c6f786d50cba269202cc2f91bde0b9c3e685f5018a01640a081451aee37fc40894af1bf6008c0ea91db1c0907561d9860719fe076c0709362818b0be46f782e70f9a00cc2fc91cb03de36147028d531b9603140d48d8f007a50a410681c7250637840ea8cff019e032c97e41d5809617d42fb948f1ab20ca450b86071bf611a427383c6818b4dec0ec81d519fe181c13080c508d237ea6c2d1cb05f237bc0a7804b05ce01143e6821526d2363c0d4937b03aa33fc1308263017e36ec00b808529a2337c1e48d850f194da610a85f9007a01f4a5f83c91bfa1e3406b80dd25fb337c7f98dba83df17e40f781f11b1e36ec7f992759b36337a8e5c5f500ea49d40fa91caa4eb032403a80450bea1e34925cd532397497c702514985ce1ebc8a45141898e17d42fb84cf09a637fc8a08dfaa38708442fa85f903ce45ce17d82e72293520469e4dcb808a07d43c64d9d808a010c6d282fb1a79366e0c78de09a730e046bb4c6b9a7231ac18681cf0daa1b84a9e95351c0a17d45d58d898c4e2e9a58ecd8f061a1b843678d2105c20b0c58e4d8581ae032c6fe8cff0092186a6a9c3c92aee0f4469dc4e11bf534e6175837f1bdd33f637086cf05be51ba18ac31518d731ac88c83f10e5e37fa65dc08527a131ae3968e04987b3564a6a957c97c30d6c4d2407f80fe17d42fb91c329da37f4223844f09c637ea5d9c3951bf52d1670189a58ece26763aa8162924f) (ReplayFast.packedGroup 6 0xcc1ef839308e6165405bc2d7034d00ce00180990656026401980030bee514464b86df0cca14dc33d81bd0f5e0bfc1e680d1081a1994093865d015e11c436a86670caa17d42fc86cf0282502c03d85110b56121c3a4883d107616b4409879b28320e041be8761050a16a40f284c7076e53d4983800d0e56542405b45ad9886153c61a42ff8bee52ec33d8665024e197405784711ac61b7c33285370cce1b841a082ff02c2282a17fce250bea30c46198629186900ce00181270cf617dc0198c9728a216f417f840d037a000a17fc6df0daa13a437086cf0dca199432e80af08e20bfc7048e0b0f6e446c3d142ff85fe384c70a84cb0a36308a17fc0d105fe1e8441f87a3299e16b470e45bd8dbe1b5427486650cba02bc2388d611ab6357c6b184cb0b5a179461240339ace383c0938e17079a034437086cf0daa1b7c37286650cba02bc238867b0bee325ca288e1f1c4616f43db87a1107e121c20680328f6f034498540339c46385c70f85bd0bca00ca33dc5f70cf60ea43d7c1271abe10d470a81811bc919ee2fa844707be112c195cd5b037a10d470681811bc506f62fb83a8824f17dc1f381bc813302bc001865d0cca17d409380990656021c309847307be004c36a832b062a1b7c2fa80030cba199405780870c2611cc1ef84f30cf617d400183df192e0eca3d6ce231c1a134c6a2467b8cba1994057847314650cae001832b085b5464a05432b815e000c32e86650bea500c23983df0656004e0098e170896383a195c003192e17d41ef86df0daa13a419583b3029e1b5432e875f0ee6058a0a7c0030a763094abd814e87670ecc6a3414f8cce1b8432a8c2d029e0d3c1ab8bbb155a0cec1bf825a87670ecc26584cf1a7d0ece70584d31a850cae0a692d2829f17d46138c29185a19ec3788747117647bc9c04099824e026405780030daa197433286df0bea3604688814f08e635ec1ef844d1af2325c6be944309d2132c2f68c24862b012c0808810829f17dc1f39403074a35fc216814e824f000c09381ed87ce502a0e8cd111afe053e0c88cd0824f026400181272226053c0e881d58a22502a0e8c5f70baa502ca5d80672a32204408081b79a921acc6a0414f8cca197405784710daa1b7c2fb811f28160ea4a5d8c9700ea01e41e48511081a13bca5885ab2af6053c9cd8163036e07446928e131c2a12dc268932083a303442258487107a21540e886b31c41074608f813f09a201fc27f8561185906de6918e0b1c22383425b872b0655053e36a865d0b524eec0b541418bee52ea093c0030173502c1f58d830d6635ea04cc003008303ec020407f9c4a351439584d12689016695384ee8083502c03c811680672f8c2a68c2e802711342278e088007000c70080131a4200cc07d8d5903023782019c003002634849b58d770f5e3802001c0131a4251940198d590132000c6bb85df1bfe17842ea8e0300b234f409f81d50f6e216c434837d1b9d00ce0018d77002636dc6904003802634840db8d5929aa37fc00183d91bfa51940a04003802634840db8d5929aa023467f814f033a02640018dfd0ba61a8c7018cdf00fe1e7442a94650765000e0098d21036e3564a6a814f08f2004c690808d19fe03346ff83151a7a02e40098d21011a33fc019885100821eb400181228067004c69088690065010602085f50bf2214442b879b0f5a46cc093812303da0b9c00481e7016607446d248699bfe37f41ec80990b56004c690872f0a0a519469e80b981721acc70243b39c0634f48a08dff013216ac2fa85ed02821414397872b0766373a0a7c013029e348241ac6d50dbe012c02784ee8f7f0124956450f87da143a3d7c18d1bc118f607381a6817317d42fb84c709a2545c6fd4099817235dc04c8a6f00263484a0685cd0f7d10ce2178574813302643b781628173004c69085f502a6069c288929501da03bc31e8dbb0f5e37f204cc0b90132004c69086d50cba19542fa86cf0b3a1d842198d7702a6069c1be94f3050e1d2c702941923b229ba219c099017216742fa85f70b3e0f1c6fd8835013202e42ce859f111621a452a87770b8e10cc52d488b8bea29b43bb85c714fe10ce2198e0090d317d42fb83c71bf620d40098d2121de34f426883af1bfe28e40ab85150c520fc4702483594fa29641d78a3c81731954367874b01711ffe0a9877c8f7f37fc3ddc3ed28d9193e2fa94268b73154c52340f981f2466205cc5b9017214ec0d0805a8b7315bc70043158026519469040b9817238042b780b91c020c542198d7700263484a4d858d19be36dc6ac817d1bc110cea4d819d0866337ca0885b1885e1f02219c0131a4205c461e4315817238040098d21062a337c2198d770312378218ad49b0026348418a8d770b1b039c05284e780464daa18ac979002634849f78d59036f05cc6f040b9817202ec05c8c58834319549f640b98caa14ec9f640998132380405c8d59034205fc66f41a19c06026470080b91ab2146c33286df0a62004c690803b0daa19542fa85f90bee068402480851d8a5394017949b087603e469e9141036e13cc1f09420836f31cc2ad8c78834302e46ac80131a421b5432e86650dbe33fc0d0844708e611dc0758125098e519469e84ed2222055c0d38d768343004c69094650172356470180991c02146c33286df0a621b542fa85f71a7a)) (q (ReplayFast.packedGroup 6 0x193a168c447019a340400180330242342c2fd86d50dbe33c416883ed0916341427784d1033e31f2168c0cd19e2000c1c780330242342c2fd8057019217d41688d05283613441d88c8112de2084303881719ee0e8456e82050972331c03e815519dd0b460668cf1000617ec0198055019217d41488cf7237e181c413898d0fa605b498f8cfa8523013456e816d198d0366029805701b105060018033024203340798d0b0bf23fcc67a85fb0192013c09283e1025611640a080cd006603cc09083e109c23414685800303da12e4a328cee83db17d4634414180721b5436f8cf109da05b46638cfb15ba33dc17789fe81e703cc084c45d025503ce01981090d46000c02493ef0dbe1e9c18a8039010a466407982f9024217e47f986d50bea13cc0f693f10282061c6868d2b1a26345469185fb0c0e134c6404141828235120f6c033010a032406182930f1d076e00183991b22181ca924109810a00cc08491bc825717d42fb84e28213021401981210bf23fcc06486d50cba118422e81ed02120f6c3b3899d1bf104262fc80331fe60214223846108ba032408482f900061b5432e86670dc217d46a78d4d1ab646fc0d483db0c0e209c3b383431aae285c3e9816306c245e2084c5f900663fcc09080850212111c230845d03da1b8436786d50dbe1b9417c80550192000c1cc865d0cce17d416883db0ece0d0c0b180bf04c204aca9285fb1b2246fc6c68607104e285c3e9835f03b504ae22e8461009200e404291990daa1b7c53085870afa295c53584e9025612248eb829125cd0f6e13b80be85a3000c2fa8d33194a45542fd9433193507b601982f9000617d46d78d991c1e389c2fd860714e904861f79118821300cc0428049007246642fc8ff301e645540f682f900a6015c06480030212030c223846108ba04846d78da7071e134c06cc0d90245048636f86e1023e042c079803300a603241ed941d02420ecc17782d10422376c2698dd087b7015c3d9882302ea000c6b394e11ab50b5e1c783b0821317e40198ff3010a012401c919901e61b7c370811f021645540f682f900aa098413b83db0f6a05d43e98d4f1a9a0b5c08443db81e600cc17c804900a60324a0e8121098e04941ed82f105de37c46e691af042205548eb8df487b703cc6d18da705da46bc6cf8dab04220b4216bc5f91fe600e402a80c905e20bbc6c68dcd03520844ab7815503ae01f46fc83e10c0e37c20f6c03305f2014c02a80c91b2e36b40d481410186098413b8df705e2051e3e881208283047c02980570006111c230845d0f5a3834091838f01b31ecc41183b08067036406d8927028e36fc042803322aa3712019c0d9028e249c024818702ea345c9f78d508007000c64b80030bee52ec01941278bf251147f9887e8083038c06240338006049c2fb80330082514467640418006049c01994030bee0ea421a86b319c500ce0a080330006060c0b88d2d008235a20a0c127028200cc00181712806502c03c86b31a4a4ca46af4141830600ca093c00303da000c2fb8655024e1994a8a41278066000c093814101b638540c68de48283000c16b940b00ea019c8898141024e00cc01f93f107b618ac42bcd6302de34a2315c175030e343a1edc83f28fa1b7c1ed94090daa17d418a810509de312ca4d88571892204c2b08c85191625dc31586290009215e41f943d030e1eda41fce1d030e349a16bc2d7265220fa42ac5f50c6218b44c6483d907a05d40b98de681f3012c07c483f8066000c0938141107e05d4409483f806620f66b1818d1aa90b5e16b80028283050400147ff8df221d20a3c0d901a6335a09dc1470276350a3c9c4d10f251ede1c98e0c8f5f036ca44427d8daa1b842fa85f903ca079c13e83048f373884a4a8e108b7b367c6628dcc874b31dc5c88bcd02c232fa0ead3450c5a32220dec5f9252a072206fcb590c621eda05cc561271102de6ba8d6b05f235b40d4808501be344436a86670dc21b3c698830b05e24d946b982e306761f0c162917b06962c52019c033000602dc0f680b8816f000c0ea80030f3602dc64b86d50cba199436f85f72af617543af816302820ea4889923509d211b433d40b78bee06f428880b70ffe0e920decc970bee06f4a5d85bc837b179437080e1037a53940a0808526363b1405f85910f5e49ec0b547af85261ebc41dc6b327e906f632a86650379204e70a86b31c491ffe332865501de4f2a3dbc5f516be2d623d1c5c914dd193e3278a6e8f4305340d3479b83da000a3a2c76b191919ee2fa83210ed6475470f8e270e56189c66045bd9a161acc68145ad8daa19741bf8760890f38642258e10885b111c2c184aa87bf176c3ff42fb85f64f521dbc597034d06f622081bc872738742688d4485ff199c37086550d9e41c412d838105bd02663a28d728067000c04c8033029e049c05c414f9a9633440be8d728067026405780030cba1994019842d192e500c889847107260bfca0594650a2216ac2ea83b30026053a17fc00322260cac17f4393a226325c36a86df09d217540ea432b865605e40bb8cda8657332c0be8d1c85ff000c21694031abe02bc6ad844b2816356c3328003280619742388c971ac21b5436f807500f24d6ca5884e91ace132c0a7407f8dbe1b542778e0d00fe3872142c15b166100ce05780030cba19942fa80e7024e) (q (ReplayFast.packedGroup 6 0x1d7c09082918cf6058a0cfc5ab01aa032c019805300ae000c2fa819f19e635bc6bc812105f20e3c2689309076a2fec640881f0736214427f419f8b56000c36a865d0cca1b7c2ed85e107661d7c298816303b2388c68380032306067c25c808d1a51067e001819f230612d46b1414b81b216ac06680cb01ae00cc00183990cba199432a843f1af635047048d031c26134414885d51c2e11b40a542919c26000c70a81d9882e12d45f3414b80ae03240cf924f1abd03662d580cd0196035c02b80030732199432a85f50bee0494a8b83c7087e35046818e131c3211a470b84cf033e357c0468d2509723122066c03319a2033467080d901f2338c068814b199103e62f180f88297033467080d9029616ac0198cd100ae000c1cc86d50cba199432a86cf021210fc67180dd19ae07641f185df0ebe1d240b1911919da094ea17832083b3000c1cc86650caa042421f8ceb199a1b5436f85f50bee339427684cf2a2e33b40cf8ccf011a4c44624419f899e000c07b91c714ae0e6c511414b8066334400183990cca1954a0385d50bb633942218ce719c6104425a8a2081f3049406dc3e1283503660668ce10bea17dc06c8ceb01f2049406d83c681f3033467080d919d6501c0198cd10bea17dc28883c12836036e2348ce301a2332206cc0cd19c200cc66880c90daa1b7c2bb80d90c9213b206cc6d50dc21b6c2fa86cf0a220e52066cccd00061b5436f83ad071e033466580f501b615dc26984f301f2052c0cf8cc9089e03620cfc4d300060e3c064924f088e03620a5c4d30aee000c1c786d50dbe1b8436786e501b229542bd8a5281f315dc665803319a2000c36a865d0cca1b7c07c85df0ebe14c467381630976460a07cc4d300060e649888a4281b70334001838f199a00cc6688053073233ac06d8cc901f2338c06e8cd705f233540cf814b0b5617542ec8ce72622339420884d10739067e6658ccd00060e6437086cf02b2056c67e8cd9198e4c4466982e10586518a0a5c03319a203240d340f999d6036c66480cd0f4e0cac66740db99d603346658003199a00cc66883990cca195406880cf19c6335c2ed812119da036c0a580f90886339c0cf85fb19a60e0467e419f800612ec62e855917d9052e0908ced19961b84367807902b2056ca0d8cfd19b20b8467283a319a503e60198cd1019252c206dc0d119c633ac0198cd10bb6131c2688ce502b6143a066cccd006633440a980cd098e134c2688ceb19ca176406d8cc901a2143c67140db898e00cc66880c90cca1b7c046819f19c6036c06e853719ae16b42d240cd80060e3c66683990cca1954066843f19c60344664808d199e03dc07c8ceb0892036207cc0d11992037466b82f919aa00cc6688ccd00a6032400180db19ce172c2088ce50bb20e0466c8cc70b860bbc5b840db82a652c2066c03319a2036c66480cf19ae03340908ced19920eb436a865d0cca1b7c2fa8577089e13cc23b8c270c4e30a206dc03319a2054c001838f075a333406486d50dbe1b84367808d199e03dc06c844701a633ac27986e509be000c1cc86650caa110c673907f0a36339425a8c4681a7054c5e340cd87be33aa019c0570006034c066803301b6514c664812105f233b466a810919c20e3c30380f9199a076466780f70296067c1da93592839067e0848ce1098e134c2688ceb19ca175c1f6937e8297036c06980f9199a015ca2980cd199200cc17c8cd5024233b40848ce10c0e052c001838f0092032437085f50d9e332c0cf84d119ca0fb40b68cfd19b20b846638cd305860bbc58d41d980060424670838f011a1e9c6658ceb09a6067e129889481f3034c06d803328a6048467680cd19920be466a810919c2181c0a58049291e03e20a5c0030bea00f40ec898a81f3036c0698033019a332417c8cd528a60484676810919c2181c02480030daa1b7c33386e10bea333c0cf803b0296336c1a08a170652337413b90ef22ce13a48eb820b01f107662fd8cd2833f034c06d80f281f3334c2fd8a7481e7333c0b78cca81b700cc06d80f30f5e012417c8de51b5203e40cf85f91fe6364c9f78d2522f608cc3c7419f81b603cc6f281731abd03e606d80f30bf200cc7f98d930f5e0be46d481a9010a015406487c301f235049b2814105de37cc1bd8dd281f300e418a80f928a9050602a80c905e24d92079c5f900663fcc0668003024203cc6858cf50bf605040cf8d0503b20a4417d8cfb0e6229da148cd051a021b5436f8cf109de134452b41d9819a03cc0cf8d050282340400180330242342c2fc8ff319ea17ec2fa8cf70c0e32dc090872b1a1507063988cb6833f033407981411a02000c01981211a1617e47f98cf50bf600e406485f507da067c678829119ee181c4c6816d198e33ec1778ba4833f0fb40cf8003019a03cc0a08d01071e00cc0908d0b0bf23fcc67a85fb00720324025815102da01f467d820519ee181c0e0881b073e103424b41c18352015c02a87d30f9221ac0ec81c1062218d20cfc0cd01e6050401985f91fe633d401c865d0cca11dc1689085007203cc2fc80331fe6033467a814105a2012c2238d010006048468585fb00ae032437086cf1a0a067c1a18cf7040a0bec03e8cfb029611d4677434380060e3c2fd91bf10421f1440b81c107420ae425c878519dd067e24580cd01e600cc0908d0b033e) (ReplayFast.packedGroup 6 0x32433286df00ae4bc4991949b0aea2bb42b9405780aa005400786d50cba1b842fc86cf00ae3fcc17080990ad6177c2ea875f02c65184058837f013502c659e8769167d026e36a865d0ebe058c00183991a3e1d54a1b8e1e8133005406481a700ae331c56e800f00aa0054064865d0cce01dc04c8cbb06fe0a2414e409982b6018c03c86e10d9e00e436a86df0db617d4a4d80a10ade46640858529050a0e542d683b32a7a058ca0c874480af015400a800f0072032436a865d0cca1b7c37086db0bea1b3c02b8049010a014c762810b29364c6c05f80990ade069c288852902b62cc41ca846c81331b5432e86650caa17d42fb85df0baa08a423683c300f647da02ac0150dc21b3c02a943105ba003c00a8055013203ec0648023014a50c49e286550cca000c1cc80a70876054c36a86df0dc217d42fc8ff30386015c13e8307034e2bb42ef85d509da18dca0c83a510764c0c709409982a61b842fc86cf00a6046402b8ff305b9015600a800f00aa014c041c38100af51ac67c80d11b7d0156a268015001e03243338023070222ba00ac00f00661b7c33386e10bf2015c05b80151af6034406e8cf31ade021417c80531d8a3fcc08582330682026c9fe8d73198e557c4a0834f16290056019800f00ae02dc6a580f7002a008c8aa80991afd01466bf80cd1a9500560198d4b001e00e40648003073217e40298cf3019e020c6b78ff3024235acab88051002a013c09283e101b605b4663894113fd01462fc8ff300060e64090957115ba54fc8da8a15069e35ca00ac003006635e41c78d8300a2015401b8d6d261206a400a877f10521f348df80b103ad02de007803300060e642fa85f9016e35ec062881100a601340278cf3019e35bc7f981212ae24c244c640c5806602dc6bd800f01f61a8c0848d7e816f003c0198055019217e405b4057801e00cc02a80c90bf2015c0698d7b016f034406e8cf31ade02347f980c5016d034e00780c900ae0414a4d80330d4635fc06980fb021334440c98d7281a700cc2fa881100a6019c026804f133633cc98480cf223235ba02bc00f0066000c1cc86550bf21b3c02b80d300a633cc0678d6f1fe60484ab88a7929361f04217874881b3116409540d380ae00cc6a5800f0066008c8aa8d7f019b06046b940578066003c36f86e10bf235ec06880dd19e635bc04282f900a63b147f9810b0466526c02b809b806635ac17c8d6d03521b8436782b905ba41dc3e1814106f635d202bd3fd198e2504aaf8b1e80a700e42fc85f70f7d003e06680d501b204240ec80db024a003c6de8d3701aa370426880331ade032459980d5019633e406480030732345ca968177013635442ab8447249d003e0ec810901b6049406680cb0066032400183990bea0484069800f05ce2b741c08d3119e635f46c18d6d261235e417884d11aea320413b89a724c25134902400f81a603340658033001e0be41c08cf2801f034c0ec81210212036c092803300a6015c02a800302960e046be8d6d261235e41c784d1076a0b4c413800f2955052e0698033070234c2069c1d90242042406d812501b200cc0648cc715ba052c06981c11ae1034e6638add0242036c09280d3283217d45d38bab1722076c3cd41c18bea35f46c193090e622eaa069ccfd198e048406d812528322e4406983b28297331c56e812101b604944a08329029647a4a0c8a6f03820bbc176837f1b450706a4d85f523b235220a5c5f504a6350c6a48ca502960702129c2fb04a50ca66638add06fe16f217dc00307320bbc6d38db12a4a13443988c8281b71b5436f80db09dd0b460019575097245f4696943d0bf6320a129cdd505de36aa0cfc0030bea0b44aba8253260e067c71042d18dc21b3c17085f5170a2e1c58b81db27fd094e00184b922fa50f45c841d98212036406680d50196035c0198d7b1a82340c6df82f91b520e046e98cc705de374c70986550d9e16b43a581630e5e462c5d74109819a035406b8033021235ec6df838104a60f8c06680d7021203546df80cb1a060be46d48d411ba6331c17791191c3207643968d8884a7033406b8109006635ec06a8dbf0702559406680d501ae36fc0658d0305f255e40ecc0cd01ae03546df80cb1a060be46d48d4100060e643328655087e17d46e98cc705de026c5ba419f8bf62e92084c0d901921924084414b80060e642fd952527ee0bbc699410987da033406a80cb0066032400183990bea33cc6b780490212048417c8d6d2612052c0b6803d2ae2262a0a5cd831a6217d46b88cc705de1cb45d540d9819a035406580d70066000c1cc86650caa17d406c814b033e178c09285dd0bae34c46798d6f1af235fc6c0812105f2134c20b930908862fea0cfc0d501ae00cc36a865d1af636fc2ec8e170ebe058c3aa837f1be5052e00183990cca19540cf843f0295067e36a86df0bc6175c679810909e5052e28480030daa197432a86cf1af636fc2ec85df22321d7c3a48e1904a6058a06cc0cd01ae00cc00183990daa199436f86550d9e036427784ed0b2e16540b1812b24d610fc6bd8e190baa1d2412940d9819a03540658033000603640a582d105f6067c69885db0bc20ecc0ec8d4485f7000c2fa8d7d1a0a37042ed85e102420be41d98e1d260e105c5fd42d180060e6436a865d0cca195422184890ad617842e985651ade)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7403793a30d3e1c5c93e8597077e077216ac1b712ae0e6c4b3429f807600e473d8f2f032242320dbc0190ede24840db839f073a54cc02e876f02da0b549c689112a4e24f44a38955053e0d8c193439f8ee61dbc00c806900da0a743449559131e29bca39853b0ad6159c2f88673044a25544be894707f2058497b439d8ede0e74545876f12210e76146803b007a263c49b81bb1e1e04444b2414b829625321c9c41521050e4616282c31cf9020e15f808286e304445be42d5807600f402e912c84570a8416a41bd822224d20a5c111125100660de80190ed223da095c22b12c1006600c812b0726052c488412b825606f200cc1bd003204aa1a1c70f1171067e3438039007e10042b48442803300640cf895322520dc44c7419f872625549c6893703764e3449b835101c7259401d803d224900660de803b007a23f400c80e3033e0e6c0a58393122224f41a192a1128e0b6c1af834b007200f401f903b21563a1c1bd90748687091449b419f91fa038c00c806b00da263c49d822b2542052c1918933121e0c4401d8039013a044471740198032038e1c98964803301b4035806900de038c1a1816d072200ec01f8019125e25ec088839b05f219047ac4019837a1c0c39b8019002e0e7449993b7033e25121cec06d00d601a403780e30fce2184422886323de1bb41cd867d108617fc261862502224cf449a4391931e24dc4be86f70736128c3f3854510c2211496b43438722157c1a143938ede06f21c8c1bd0ace1dcca1d4371a1fa06f21a1c16d029600e401f8343120a328c4994343807600fc1a1839b25150d0e01d8039121e02740888e36865700ec01e904b09723c72194c63112650bf6021925285f718b44c542f98c6225ea16ac5f123c90b4e0dd92d085a317443af42919fda0b147fd428582c2234a129cf0929c63e9a0f0c35102c250920edc39b013a39ca0dec25303c2076c0b6806d037a244a13ece311e0205c477742598e324c3a129c1e111ba23dc46988a304be233a115c93b04be2512114c2a70721078648091a3120207841ba822b0d4e01ac034806d00de473c3b2914504520a2211fc289239e079a114c0690032005c974859f0181078635392ce83b724fc4b389a104be25220ecc3c109e5070e33e81bb0c05050655f8345047d04ae3b7899e81c704ac03e857706ee5344a6980e312061cdc0ed88dd028208a409888e10b021c3425088e90386235c476839b03b24cf40f08625119a2b54153839123de23dc18688ad09f21cca0ecc8ed11c2007401f83c311e218ec0ec41e18be2050438f933d03c2189456a886f10da0a7c151830b06e2234a114d12105b2059a0edc8d911ba162c470858311d215dc11488fd0ace45dc0b3858b11c2129c2bb858311d2159c298866503b6233498a88d700760dc48b6422985b2160c474858b11c215dc0b388d3262a235c253803b007200f429c86590cda19940ed834f119a09640888b8f1191076e390805d054e1e520ecc62721c2134c7ca41c3807200fc96141c1873644720dec2931515038e071857706ee04ac03e8903036f1dac47e40e38aee0ddc095807d11ca038c481857d0b1223a446c812b00fa534ca68819f11ca15dc286873906ee240c46e88f111a623b425181410be61c2c0b688cd054621b4437912911ae210c47b419f82d246d20b6c05d054e549a0a5c2210d1251ca0a0c6ed11ed04ae2bb8377024303e44814109809a01243368661051103e63b788f881c7240c472858711c103762fd82fd073d034e071953681a3099414740cda5f6017416a40c9840a0dfc18040bb8e3648ca05cc2492501020e1618f4c80ab1c4c5aa401586da4a22007d53d00aa005400780831a8203446788ec52936352404cc5f523b2193a041c05500660054698800f010610bc978949b0ae9020e00a8d4500aa015e32a86cf0131015601980151a62003c06486650dbe0154a9e8d4900ae03e42ed85e10bc6036c1d985311a8a02e46244057802a54f40db405580060e6433286550d9e526ca1a80ad0ad610ea00ac6650dbe1954367801500aa015c04180f90bb650d42f085e30a620ecca9e86df0daa13bca0c8c4d017201fa04cc74904d5020e007805501321f042178ec50176020c06480a50cba1094062c6550d9e1d2402d40bb801e015404c87c1085e03240528023020a015c00a85f91fe604846638add0c92036c9b58125033e094c65f8dd902f6346204cc0150192192404c949b00ae015400a800f0dc217e436780db024a09ac70e8e0d072602ec7f9812105ba3894a1882d1189102ee00a80570192195433382570dc21b3c59982df0379016e62c805b01750266a4d80550866003a02bc057002a056402a800f00720324333865501320314a26811704ae008401182110922029a062c6d5002a015402b80990bb61b7c2f180f9076613bc36a865d0bb61d7c0b185e329360df404d876b189d0266064872680af015400787c1085e068400780550f8210bc762801500ae0e0413580839b8a033c6834057801e01543e080c9014a197421280150daa1b7c07c85db0bc61224277875f2a7a0a4202ac015001e032402a809900ae020c00183990dbe199c370865500a65394085872706fa499c05bc33b02d5026606480030732199436f865508764bc4a729323293614dc9068e1501a2341a02bc015001e) (ReplayFast.packedGroup 6 0x9cc06942598b3a0962230c7192511092e38d824a886b0a9c44944338b3e478217cc36f05f10ace159947a88330174948441580ba1402171c05d05c50b7e02e82de881f017437f43f58b3a4f8a1efc05d28250f6e37b8b52876f088495c43b58e7620921d8c2a726010e5e0168396874b196c93243a38e724f7a0cdc54d03350e863479208873f1a4c241439d8e6a45aa1afc05d11510cae37d92e086531ce49db43278e72532a186c6ef2729004609f8010860f50bc00142fb8ac21bd217cc22116510b8600b83f104264772006c13901ea134c006943e85bb2d94a5b8acf2ac232f216ac5b914dd0b2e38e94c6858f018c027804b00ce1b3436883f4857b194c32c847085631b3436884ee813f134404f429f9f2e112c7cc427188d61194337422980ba0b820edc1db22fa29bc27b8a5883b7291c52184fb149906f6223842d095615ec53440b5802e441a01ec03d194e153460d403d8ac600f2006c79f104602d400683b0833f1c1c34983af0c5a182441b845082db0c041588304829729142b08a6681c7162c52940cd82ae0332061c2a1062206f204ac05d05b901be53989fd06be284a036c22d017a0252035c4c50d7e12fa034c68904aa096c0d681c8807f0c141388306807b153c602403b8ca6198c12e4017802e1dd447b401d8cda10fa00bc01711f900662528522802f005c00c801d12621dec49b4019803a54cc00c890d0ef6244200cc019051a00ea00cc01d003224743bd892080770174a9386d9033e1d2c329876106b601a400c806d2a660a740b6806f0432190411482d503b61a544c7893d2412265a00dc01b0b921734782401b9eb6173c78340178572067c035806d002e1d2c329801b064600e638d836d0ec1006e00b874b0d1201a400c806d053a007403581a70719005e00d8017007200f401f803b058a063c732403f8d9a0ae40cf801d00d601a401c803f00da01bc191836d0ec2198c352849b088a194c15c9473029500ee00e829f003600ec01e803f1e223cd43bd82c68037005c0cf801d00d601a401d803d007e01bc15f82c11e2e145c14f8f1b0e5e16cc2e6896506563bec27b83b712e5005e00b801b05860074035803d00de145c071872f207d006e00b830d003a01ac01d803d007e01bc7a18f130a2e3d1c39782c6802f0ae40cf801900d601a401d8017003600f401f806d00de0af47a18f131e620c8c38d836d0c82473c3b08f411e9a079435285fb1e46030c48f82691d610af615c819f003a01ac0348039007e01b403782bd06461c6c1b687610ca6198c3529473093611140a542bd803a00f401f909120660b1c15e829e858f00ec036806f131e17ec3208082857b00f481982c7057a00fc848801d00d600ec0378517212a12e439582f912c20b2c545890885f3172439590930faa020a16ac039007a40c473d823d21010a7e4ae8986850b060c0b78e428453006400d806d239e51640f182f70451099e10e90b883b718c417d41bd8df24ad20dbc6311271052e034806f003a12740368641003a01ac0378517037a052c318896512aa0914488414b807600e401e803f036e411c78f8e6d2092104c0a541bd803a01ac034806d00de263c3bd8980836f06ec48889090746241a041c08321360b1479f419f836e268400e877b131104ae0e98c40803b067c0db806d00d601a403789932252254c320898f0032247c01c812b053a243c00e828d013a262c3168e7a825706dc036806b00d201bc4c98689114a4b2c09586cd28e60db496d419f803201b4037819f124219040de9129122906f600c81b7124a202448d89170c6219cc01d803f242631d41cd81771eb1067e0cf81b7134220244be803b007e01b403786410ce6259437b8549037a54cc49b8111225225541cd83f909863d6442386b3083106f60cf81b7134220244be89650a9201b40378641003201a401e803f053a244414681bd12aa15ac14f90870bf640ba0dec039007e076a0cfc1b7033e44a44b3819f0be222940de86892a6624aca39894d064e19cc4a182a3068e0a1410b869507f24cb20dec19f129a067c484867d114a067c2f88219064e250c34a834b03b9067e0de803b007200fc036806f0c8218c40cf82d51eb23a6c0c790be833f06dc01d938d033e15aca6d839f12fd06f600c8069007600e4036806f037a54cc9aa8641053a099c1cd8631120e0a347978e7b031e4202133c069037a54cc00c806d053a01bc3209355101201ac01f83290a26099c17c83a112d10ca600c8069002e006c01f806d0a82165c061927d03ca18c4834908904ca3b32133c06f00d6144c13384f9129e242c33986312309099e036806f0c8200fc31890e4837b0e741cd867d081a0064034803b0072005c00d803f00da01bc32083290a82165c061849724fa07943188ad51eb2381c74d8ecd21c641a443781bd081e099c266432980da01bc320839b00d6144c194863107470e6c01d803d007e43947ac90471c0e12cc25b8723057a2242194c03f065224b41d0c4f921c90e76404806b00da01bc32083a10a260e741948929125e24b42b5910487431c642cb875f11ae19843298039007e15ac221439d80da01bc320880900760e744a789690c6204442b5839f8a923daa1cec06f00d6144c036864109f244a401d814b0c623d9a193c1b712ce20244ad41dd8e72194200ec0190036)) (q (ReplayFast.packedGroup 6 0x1ce434482250e7a44a46338caf22fa128c2a1826f022230fc260915d10824eac65c406b914a2a14049806b033606d418788a50df219cc318860110ee21245c588a5002e2e7437c84a30222152423a84c1025a2de20cdc30f114a005c5ce8689044a097404b8b8b0c6211ac5bc912901871dec5d1406b8126030c0da806a825b44a48be406b80d61a2411288a506824e2c3a7856b28cd030e06187390df217c445286730c621804437830d09462942061c017114a29a2049c017114a0d7c04982311941024e1af88a501260a840618cbd06221c2445283510572319c08889e71a364ff46e440c386be19fc0dd80930e7204b425180c3033645f418887090c621baa0cdc35f025a229439c80930946030ca2084a303761be42f882a10e720ae445294b706a20b3c25f87f10fda189442e886d0a7a1c543898c450dfe4b1c66140c3914a44a49b085f1061a1fb41a880c2825b0d7c04982a1114a31bc18894b30989024e1af8017114a066c35f86c50d9212942518c6703762e2c62892c906ca4b7c15782d90e42085c58181b70fe2024c1a8812d257e0b220dbc67f23de0c9c55f8c210c4a4b1ca0f419b914a066c633819b114a2e2c1af88a505b22c0c1a884d683370d7c0db88a503362ea40ef9129048a2de20efcba903762ec437d87390a760ae40b1873d174645f41468bad03be2de4343835104de2e041fe915d096608bca9181cb09e240fa0efc39b248a2caa0cdc35f114a06dc1b292df259208bc15c81cb02be066c53d94410e7214ec59182dd22fa0a340ef851f10c647bc15dc631157d0a3633f81bb0be21bec382862916961bac437887710da212415d419b857222948948b23224e305c1a88111013a066a0dbc8a5036e2b1c12088a5159e0a3491b8aaa8d771ce49b6428d82be229400b8ac324262ad20dbc017114a06dc6508cbd246e305c120815f2266319c1b38365275215145868ba910c20a3415083110e1207ec6eb837b1b8509063a6874f0da64b8a0dbc8a5037606dc0af82410d761d3c637868708ca307235dc241036e057caad8631157e21bc39c867f037617c445291330e9e0d9c34386bb09460c342328b788d771ce45fa8b030d2a4a8a120c017114a08c665483510c622afc43c87f5018624e458441b7914a46ac5428351036e276200bc01704820ae4452951f0e9a44cc3a795590da60d9c32d823116fe1aec3d587a70f3e2bd23d5caab158e2b3c2af8111073618c47b593971ead1e9e1a8879f182e06dc60e46bb956a2c0c1a88c6709af52cc49c4017802e22942b38c610ef631ba00bc017114a29ea00bc569114a28bc12081110df615a42b388a50d761a24a20801700d71b4c9654017861e0e6c29d927b0b1606d4595887710622124512806b22fa135c5888bb1188a005c94f8cc28d770904122835e8aa31dec567435f914a26fa120c35f0f562294120855f0aa22d5c5ae88a70ace163c26494171691154612088a52aaa159ca2044bd8ace5552120c8a5048254cc154c77b16c909063d5835f0aa212144528241152e2d7404e839b083620b440e907316c909063d5835f0aa2229402e92a1055252943d381b504822a7c5638a8d07361bdc595929f10ee2b2c4248b2d097a2af2120c551090a02741208b0d07362cac9ce841a848319dc10c828d04821f6440e8b2b0ef632f21afc7ab114a2d04950955525ca54cc33b8b030ace0d7c55a869518c206d404e8219051a121412087df113252cc35d47ab914a547c51747a786be4b923cfc09d0222157c71b479580f24a4a3c9d4c713311dfe9868b5b0df631923b3c22123a11d16108820d04a91cce00580950556078a00bc4a70b36005c3f9471d88fa067a222c6590cc210a4a609504828f444c222400b854e0252004c1f10f621e7405980090016051a385c3850416025219ac2a502c20cd2328c6530ebd18ae2bb823483bf15dc0ef927d0aee077c38d857b231a28ea0efc57d03be2a022bcc2032989077e38585770af215f40ef45ff851a05020efca5d0e3e1a84a638815258e077c10480170c56101c8e4927e802f4b1c40a820903be0ef438f86a1298e19442748c93025a05442ff801708ed1c2e2bd857d14811bae37593830e651bfe64386ff0c62323a37fd1ef157e2d249c68bfd15aa314237ac6f1202206047ff46f182ea05cc86246c1810e059a1f3c3e7092d179e92a85e68cd71cd42519263240d005e00b91d68ca3005c658464f802e2ada205c0170815124600b84908c8b005c8a1463b802e1eaa30dc0170c3518d600b93f08a4f005c293462b802e488214bc017052d182600b92188c07005c88645ff802e46a22e5c017233116f600b88b08b73005c8a8458b802e44c2017c017005d01f600b807c8b0704fc3c943938b060e4c8458413210d0e4e20b83928b0739e473a84111ce51606572836306c22daa2abc6f12359146e353869f03c9143e45191148a1b52743a5450182c21b021d8c05d076107ee39c864481a3033c06840dd83f603720f0c6f903c113fe3b594a289c3161491e4035806a265226fc67d29bd133639c8c0c898b1be460f44c38de62c2a25fc67f0ffd0e9633583a489671d0c60340158e3200520a0c21b0281127623c883a885b1d4c21644838dda4aaa23ac6f7098511ae33e8c7485e70d7417944658cfa180a16bc3cb05ad01b6203806c81a7) (ReplayFast.packedGroup 6 0x18249c2427784ee4622496cf9d0d7223c2467c8d3119e4012495c17302de3d32494ca3f12431dd451e4815924228aa3ecc8150d6a1f620b6c8a302d9249603380630a2924863ba8a2c847f228c353823e923f0fb42eb87df8f2a14523eac7df0d6a1f5248ec9210d722492478c8f1123a247a478d01711e23c12493d0171e0a064472d49258d664232490d08b0d6a43fa3d9c7df0d6e1f52129c7b304a5247e7ee8f5d02de405a48ec18702ea3bca48dc35f0fda246c0b786b51ec112769fa849d0d6a36fa48dcfb51e5605bc7fa47eda29e1fb248bcec902e63aea48ac187031a05d47774913a23e02fc32c80272295244680b8f5d03063a82055cec50d4a11cc90b84070155243e757817d21b12436256919a801304f4004401d8cb60072483cc97120923a6765844b2191235e0c28fca91a7234c46b8e8d02e23f1a0cac181032a3902469c173031a234a436c86d1ed6060c757486b90d6241c0c581871c5923960b5827c912b239444a48d991b2243477c428591d20a140b88e2c921b060c728490b9f963d340bb8e90921305bc0c18e48920f39e40c18f2c920b1954332843a92031954332844284630b7c11882da8ae314a42b848fd87d2499c0b545cb8dc21b7c2e548f782f23e9a478c17b1f45002617780088a3701ec28d48ed80ea01c428947c387e218fc28dc0770a2506ae0d5851a8f67228477a81711c6d09f63e1827d0f6653f477448e9850a3baa472d3a51d22060c7a648e1830a062471a48dd80f64d4246cc16f02e238ea079d20519a2558c07948d7831605d472348d383123932467ce5f02fa3e9a466ce3503163d72435cff710d63bf2464c025039122e632a866704b922c67f090d1030243fa12dc6550cce096a37ac6f51fb122be04080a6915b3d140b78fc2915322a44568185031a3daa456d0d9030e3d32454d0091e1a064c812489b8ca6550244cc8a91132226c71581951e1122a64548189030a063471b48a9a7ba061c0c58e309137064c5a18e5e9133395c5a18f00912b4024786818f1cc5224e318862d182522464488feb02de3daa448c18702ea3be243ac87511173c3473181771f510f161f183c490f305dc72d437798be1a9c1bb8bd688831a2c220487591423dac436c187031638ea435c1911ca521a60c88e62835b06b40e5485b8d6e43621e8cf77211e0bc4827400d9e8a43048688f85219e3b1c74483d1001921462a590d0869326b41a489bc906f27ac50c834513751efe3df8a6e85230a4477d8eff057e3c02162c837058a3d14161903c90774064760844f201920de16282c1057e3c62041c08320890b1681b8f37058a424a419c3c32299100e23783e3080520c6001825519ae36d46e384b31b0d152e2a58a770c5a29d226dc4db0c4520a6414909d1f1a0bbc82f482990523dec1758f7090530bb41789050904f0bb417890528a9718c42a5416d8e3605b22e5c10b0b95100e352847308de100c1e14825846e26e2411c04d040a01f2148c29105820b0c7f7457d8b7615f21eec20107b92076141881c9043509c537481f9de61acc77c481d95061dec538481b8416084416d48159cf61acc73a47ff890a120450f47f59f521acc7d147f39d821acc76147ef9e0a1acc78647ed9fea1acc7fc47df9e5e1acc79542838eea20ca116c22d244e0a0a3edc63f277a01f2313c6b921a1115e3188627159108e611c84568b07010c2c143dd87ba51c23ecc6b91d491f5635c8f608e170e0404a8ff3049a0094a83431f863e1c2a21fc6550cca10fa3e9ce5d02fa3e920fcc2c1058a40d2087c1f9021d18761f0861c8fa309cc3e6c20503c51f2604e89ba8f8709f40c4889a8f7f12142408be48f6705e40be8e2a84fb47f413e400984ca0022006c44f00191ec694a838c8f5f03a4946466d8b325372218ced50ace10c2196c6fb25ad02d60ac80ef0169032e33686630b260cb2006c0cb00191eb6332865d08e11eae07883ef092d1e9e1cd89b88f3f01dc51b45b58b6a1bf23c5c5f114e91bfe9ae8a1c8df300a408c46eb9742284a365c6cb1d5a38e40bd8e4e8d971b2c7f481911ded1b2e0bb817f1ed11b261fe86a108e11abe04e867904360fe4a438161076b218c433882f0fb6473420e82430d5e0ed2104c04d041201f235fc6cb186d01561508054859316ac164467f8d2a1a4c3478af889bf11f426f4601831e062478545fb891a122c03e426f8cb2194c024804f08ed024e0498e591ffa063c781409384de0614049457d8b9e173487c454381c628d228fc78b10f5135e7478f4b0306401a262d0bd1e9612e486a44bfa1323d2c82182c313c1107e1cd886310c220bc422841f031e11d2259c23d08af17ec4dc442d80ea01ec14e435f86be1ae435a8fe086bf3ed43598fb8864f08e474542ab86960aaa186c65b0ca62d82167c36106ba281a166c773002d0b26216857d14690aae10d868503b909ee13d84570cdd078608881e0851b40e484782c31e8109be93c8f4084630aac0e3422f86e64cfa035c36908c1005e452806b13de005c9a941df8ef630720dbc1c7063e4d7a0cdc225226904b67a582c32085024e78181891c6501ae452806b18ce01ac452812d182e32f4049830f17520c4415086ef002e3284344822525ea057c9c58111275206d443087ef059904b6452806b197a024c1878ba90e120a8437780171942))) (q (q (ReplayFast.packedGroup 6 0xf120c3c6351b0505d61298175030e39040c88ee8830f05fc0bd8e2a8307249c4668183030e3a821f4c6730cf226e21e2c231039906360bd893e823b44dc940833e801b063493e800d02ae047435288ed0f7a144c2019349080e492405f42e9841a478a13bc0e524c1093e60c8c14823b0634006815724fa0f1408e845b0a3623b43de824f29aa09dc924829d05d224a42a583ff0b9605cc29942e9aa6648aa127c00d02ae144c1f487bd11da13c408e818d0bbe0ba421d837f049d0ba60c6811d04ee00346db84f10bbe055c3de927d08b60f1437a837f2382108c49b424fa6ea1d9208ec18d24fa0f14006815709e21f0c3de82e9087a4ca41af811d049e1fb42b5931b0a9605cc494853391d2214208ec00d02ae1ef40c6927d0f8610f499482e909e24f1c2ef811d123a4d540a5443d85d200340ab851307d213c43de818d24fa1f0c3ec843d29aa177c1af81710fd90ba6476800d02ae512c174443ba8464daa174c00d02ae1ef40c6927d0f861f6417487ed29aa05c41af42e9801a055c0c6927d0f861ef424e84f10bbe0ba448e44238e9a1d3c366865085d336dc0ab873f2456033436b85332aaa4832143c87921d1003614382e9031a49f43e1800d085e10ec2788565107605ac211428785d200340c6927d050e1f7c201924928f1116e1f8919c850f003421d828705d221a40c6927d01d24c8c3e184238a961fd449588d7103d0ba621d818d24fa24d2143c00d031a49f439f828705d2463436a9377080610bc3ef42e9850e10ec006818d24fa21a417487c309e2159437e883b02d50ba60068907001a10ec1438869031a49f43e186fc850f10ec006818d24fa0a1c43a83ed05d20f1422d845d222e029c9d984f085d321d41f6818d001a10ec143927d249251e417486a510d90ba643a83ed031a003421d8287092e108c448883b05d1224643a818d001a10ec14394c907da125c93e87c3249251e489489291f3a1ad4448892c90eb10ec0c6927d0bd642a43f687d5030e2472436d3d9222e029a434c42f1221052e0a585490a9e293a174c08702d60ba40b3443b90d206341bf927d29ba0f143b286610ca64564006815b25f2177c4369169087521b61bf87630dae1d9433085df0a6249f49248b9f29ba51e4a2782e1126d21a6436800d031a4be42ef8869010e20ec0b5816708020ba2434c18d24fa1f0c434486d831a49f431b800d01ce4c8c434d2f90bbe456440a4287850e03ac2f548158faa24740bd835e801b205400684f10aca177c0c688e510770da419c4815831a49f400687c30dea49f440a46f582b6456437a48158a960106436902510d23c32006c18d001a08d494d400d831a492493e800d29ba205441d8875008209f243ac18d001a49f4924881508061f7c44c483b90760634006918d0dae1f7c89e927d24922054a6e83690f8605ac43a483b831a49f4924800d231a1b54352873f080623b448948158d4a456420180e1017e009c203914a801b23ac4a284f1123e063493e83c50f860034452880911c9003613b8929102a11f441d88e100192516475815b01da1e640c688eb06fe1d94330927d0ec61b5c5cf891f04ee0f1429887c3126d23ae0c6927d09e223b43e18945128e1f7c4754947849e53ac2f54945831a13c493e87c322b2177c4a1c7d90faa064448e492da04e3b0c2279012923f0fb4281427784ee491c8c4445788ae26e213dc27b223d246e48d87628fbf0fb42ee87de92371d9436c92cc922f26bc1a58a0890eb3e7435a88749223177424949098ac615845104879889e3b423f9c7f31de624247d147f38fe624240b88e348fe721e4782418d8fe653540c647f38fe6063448888ed020924462788593031a1fcc043816b02d2041c1b49286920f23b499148f18d16457c0b548b183ce228c0f247f389e206342c9919b0bae22c42e887f291d723ac3f648b19162063491284f091d71f640c187d4916313c42ec8599114a17442c9891f12522054906847d122122a635986b921011fcea34843c8ef323ac3bc88fe8eb31e7c1c642918a5222620c6c75909e2175c2e88291031a1d6c39f890701990636278829102ae17442eb85d90b321d640c6931b0deb45a421e45cb8fe6404c225901a831b473c3e183c502ae48ac99b854b0dea22c4494844b11d21fcc0c68ed887ff3f8475e844b1fb10a46278859912364c6c2e885d70bb21d6439f93870a3623b4454875d06da4a6c496837b126244a434580a1049209342e5866f07fe539c14846f1832624540bd8fa085230b6c49488f112820a4448a891708961bc47eb494193d61dd44f648a989e217642eb85d1239e1f0c47886b31151246e27885d904f91fd63fa87ef02f2402435990009143100494b47b393da26a41a689dc850b0a1490146fd8fda0d7c48d816f0f651a3e1fd86fc83171a3c34a89d282eb22841298175031638a2042c04926ee02142e5493f8322064c723493d82ee05ec0bc8e8c92733af449c8fd292773be40c78e50927309a47d84937a41a152c87f90f31db2112c494493391f21dd447f493186de0a723acc4f10ba224c43ac874f2aaa1a2497d88ed015a22623acc4f10ba2175c2cc859312621cfc90688cf0a3623b4053802729ce24cc32e869f0eb2033449ac7c30a9622a2499c0ad0e7e4b1448e917f04a2152c712938e9263176497c492fa89e) (ReplayFast.packedGroup 6 0x526c4c9c0e91325265e4cb817d031e3bb24cbce2f02f2391249dc93b02f205f471d499587a20bb41758f6e932702e49c7496ba456046c03893da904f209c2e58f7c92d3425c7df817d1d0505264b481491ca925a60b981891c8924467708f2105e23cca0a4c17d1f3d050e0a481431e8d1e063328780845308a4488896a8d634c8c358934c925b3d2484b904112d124ae36686d109d9238674688e11f8d234e84b8f3b02f23efa467c8cf1706153c5c448cf8ac215245cd4195919e234c0ca892c850f0a1c224844d1d9d22b649588ac92fb400c4be8fc4931f0b748be8a5093170b141a88347090a2a824c4ca9115262a5412f8a8e930f3d3c0bc8fcc83ff07fca7c49819f8a3a2c0bb8f46915b22b4800497f868e0d4454c4009a1263e1483c80091d8d06be0d7928692fb05c474541f983f23c5415f8f3292f73f0c7a281771d1125e60be8e5a835f06bc997400980124162495c92b02e60614779492b9f4605e478248579256215a4bbd05d216609a47644973a9364e3a4b5c229166925a6426902b15ad25967a382c3207d256e84b8fbb02f63cc24aad0d509a23e2a4a6cfc91e9605dc74740b981d202e49b748e182ee3d220d9c71b06020c140d9850e917f3ca473881771f6522ae0bb8f62912f1dbc00b48399676285c12f8b1a8d0b315412f8b96895f50b408d84af225506661a5821b013a1a140cc47dd958232741698c048faf063c86a479d8b564ce400b87918ef62f7a386c5550ab22fd237dc8e106aa0d3c56946bd8d7a0d5c1aa8a9689a7132c2698f868d8f32741228c048d8b50b444c46bf8ede2d8a10bc70d042d08ae38a822a8d2f1dbc60d45b5875e16d20ddc6fb06a206ea057c5850e721a5c05742178e1e085a35ecb6706a22b42358c29b0715136634884d88487086c12187d710ba126445f43b58cf2086c0b089530a9a0fe404e83b48d5f0fe4155834b066514962a485248c5f32a412f8b9c8b1330d412f8b7a873f17cc1cf44e1868e13820ddc5f103761afa292c34b0d5d148e44b87dd232d147e2f88c3a89c31c1c4aa43338d7a0cca26cc70d0b0e4372266cb130ede2c3a23fc35d2371114e10d851f0485085e3818b90815f0ebc2f984a5245213844ad8863015e085c440894d05110cce36286c30d8e0ccc29144518ed230aa1cfc2a312c9087e2a78b4d03a647aa059c3af0d2e1c442f984a50b0a0fec292886310c220e4440884b08a611441cf88ab09aa1364358847f0c5e1e4426685890f3a087c0594967a18e430c2678f828a4b16142924955894a05842c289550a492596088955c84530d541a78b20835706ac11449618d1225762b6874e92b70fec8c38b4c92af4dc4185495585461bbc199c73b066514960b0852492a71294656494f8e561cb484f494d839e3102495c92b02e605e4786492b9df206147d448579f9624ac80447ed90ae35fa3a3d4551ae518061a786750de61d1a096c12d2131135e26b86011cc2061471c40cf86be1fb40b887d88013033c0044949a1b61cb484c49479f823d040bb8e84928b3d540c78e96926f39f479881771f7512ae3ea84ab0fb11e063a086590cc210049c7443f80060e6421f44fd8dc247a417144fb80f21e021c8ce310722399a27bc4fb09fa13dc5a344fb966e13ec59e4935a75a47b22dbc89313a915f62be85b68f67173449a457d8afa24da2dbc57d203e16dc80a43c5841e0f121a4c3490f650fae1f58208927f0a9c16f49378b9216cc80c49358b923e8a1a9c5cf1fb50d261a4834506a6286a1c1c367052649ec1c181af04a9213642690ba925b395c0bf8fa0924f01dc969484d909a12d425b8f42848f091c0c84915849a0642193c0eb122a1f0211bc237207e0c9c83d4915a5020c22489d257201d24461a38bc0921303ac991464d80ea1932221c687074e110a167c9d9059e2872483ce811c7a0bbc7374237846e39dc11e902c91ef425482d82ef1f0d08de11d82371cd123ae52189f914b10f760a483dc91d310b49a748e5a47e286a470cadb15dd235e3b78a82919b173470e45c3941a28541cd8a0887b712841ed45bb8b8643da2d7c5af11ae16cc2dd901c8b87170c2e385bf202916be2d788cc91af440c2e69022919b16fc2e3901e915f2a1450e8a0704be2942449c9cb1386097c4e248919fa23d4c0bb8e9490f33a8c7af81771fbd105e00184170822338a1e5c00307ae0f2c70842f386220bca079c021003e05a407948758092013c237486d804a4e4a434cd2f1b0521460b186c98ee619420eec5f1043a0772061c0c317610ef61de86c8903f29bc2a98bea8feb1dec3efc77315091f0e3bd8773296d19a69268a82895705dc1af42c9aa9629ba0dec1bd09560b2452045898e7253ea087c143021d038e2c480e281a307c406840c9863a032221dc0e7087511160a9863c840719a422241ab840606aa37ad251092d1bc6077849a8d6f5334a6c88ae8ca34e4453746358cca197423945cb85da0bac7b94581921228b42af8a4e8a6711242268eb288b7160422d8bdf06ba2ec222dc5811621093e449824e887b4c6ca3c94e51d8a0ff45fc4337866e3f72211c6530cb60a02203d3d324e60c0a201c403080e108c78481731de9108e48a81811dd1101e20186f1030a23da201c4031e0224547a444038de240140b78fc6866f3edc35b8fea84a70cdc1bc41918416)) (q (ReplayFast.packedGroup 6 0x1f3a1dec72b0e5e428a0c6c327130206344bd40fb81f620721dcc42f092504c6098907c83af002400e859f071a1444378859d27d20efc08a929510da14a41c2836d06de303c31f81d702525564135891c83af14443788942803b075c1c6801d0772144494a82f68773144400486150ea24ce20ebc00903ae0e3409485292ab24ce20ebc38d252a00740eb851105ef19041fe41d7801214a429793e9071a144430a8443267106661aa834f13b9063639787a282ff0634718817f1ddd05de1b088e506aa27720b6c6b90305055605080ac819f1ffc16a401da85a50c40aa801d24561e5496a80ce82ab002425780fd8ad24ce200ec009003a4ce407dc751023652f4915401d81f61b02004c16b001200741c080fd028f4ff413e40fd82d6002400e838106f608440b680fd239e051a07ec78524ba055401480fd08520c8a0b6c00901d200741c0816b0b4e05b405280ad00464974201843905ee1cf491d86cf13261aa43d7416d8b4e002400e8381049209449fe816b26721cf44ae915d028f18dc2a58856803b00240b5801d077a075c94a851101da19240b683270332473c8ce8147053a44fc366881d247648c430a828914de05dc1dc42898ef627ac162898b0b9225920a3c1d7001203b43d08199003a05b4324881d25961a2436686d112ba1d84aa184ef22a6051a0ccc16d03ae002407686490f420a2c2d385a5033200240eb816d01da19243d087c882db00240eb80ed252a007422c873f239e16b49bb816d014a4a0414e80250d4e22c4144416d83ae002407687a1252a116400e91cf02da14448ce85ad0e7e4ddc0b58293000e119c53786eb0aa62bf4634893888cf05ac2db854b0ef624e4051c0a3143111660eb800901da19243d092950b4e11640529281015a0a7404586a926721cf491d86870d9e19ba22cc5a50b4e094499c874f2596267423382b0877b00240eb83a781da2cca0ebc387003b00240b5837f003a1d9c20180e903ae02b476285b108720ef439f875d13261b3c1d38746877b05ac2d385a5077a1be20ebc16b00120dfc00e84030ece093412881d70e7e1d743d8899328c225020ebc25102d6100c2d39339133a117c35086f8803b00241bf816b0dba065497d8173003a075c1b7879f24550e9e3a5834883af1e1414585a70b4a066699c84592462066200ed2fb0f0a1f242b7868912ba046c915802b005201e498283a7003a075c2d081da82e725f43e9818902e6392a3e4c5a70b4a4ce422c89608dbb25ac004829304a21b743ae881d0f6309444ce874e8dbb1e142d385a506f24ce436e92fb198e1cf43a7895d12b602e23b3c37f04f913ee9a184fb06451bf646e91e2846f1ae43f9406f8fea01ba004c767046e00240b5827d0e4e05ac37e827c8ecf4ff411b4429863a53bc390830b8a1e0c2a11bc009046e10a43b341778e5a1cbc7f381771d551d9e0b5838d0dfb03bc32684aa885310a411b44f78f9228aa213c77b05a908de1c686490a224a543b386fd084e00240b58385064e0db43ef86f122a616840e687b10c8249b4537823708af22fc35a890a846f24ec22b823706a213da3efc16b0f9f190425547b18e5e08dc4c08989062225fa3b3c6fd071a192428892950c8219443e183b90fbd1166343874b0d9a1b4427784592226543a37ecb33071910a6038922a884f002440e87b100d1088e8b083c08147058453240a18c9a1bf2004c009044602840b580a3088a071639f838908060db43ae8c0b250202b49b786cf0e8e48ec1a440a38e7e0e341c2929525e2541c1b6875d06de00940f180a30d0e48ec36794c081474a54a838025038a039c94092f10c923b141a4856f04d6379c213892c8013088c050816b103a55642b6842f01460024393838906da1f7437e400981422074aac856d085e028c2148689293610f4111873f02d60e341c292950a221e841b6875d0c8219bc3b387d506be05e44548008888b039c39342f782d615bc201422392d6111440e92cb293e0e32050c5a70b4a0bdc94a8511088a039c32487a101424bc494093390e7a1a1c111915d0c7e0ff632887c30fa90ee63e7872f133d028617b80e70f42192439384450b4a169c0b593390e7a10f4965949b2ab20e1436686d10da615b4277895b021610bc1dc80a085ef16942d3816b071a0e2499c885b12d6100c2d883fd234e4b1c17b87dc90b710f41c6816b25965564a4f856d085e0ef41fec6370df904c642d90cc820704c4099802902064eba193c997126d088e06d845f064d028605083fd26de11c4111804f005d0d8e2db88af06c60d844f8495b88ce1aa4277872106f1236645490d10d6a41e2469d49b0d1218cca6047dd842a190403c83228d8f2d3c62b86c715811f3e79c872b1e7d1efe31b87d48f3b3ef47998179211d1be645686370d66215a0c0c8d312b606040c98eec8a0b1cbc28241ff8e5607fa2a8cf411f8205ec85943d1852646dc32887c30ef61dcc22d879d16ca0d1c7a042438ede51fa0ccc24314de27ac3b987dd0f3a15440cc8c1c86a71efc16242438ef61dbc5ec8c99158a304440c824284cb26541e88f8105de415a0f5d5590e9e1a1c64f41718b9e173474f817106a507a60f481eb00ee1be20ebc4fb245503460f8826501a2075c3e787e89117236444546dd8da21b7436b86df22e9114e1a58452933f1cb47b3499d8e7a) (q (ReplayFast.packedGroup 6 0x2541a4865d0daa1d7c03c81628137199c37083410daa19743af85f504b622e4a268cc705260dfc31b941908b637e43598df280a700d432e80050daa17543af816305fe0f4427e91e906fe0e0404d9461016100d600286e1006a014c3c2870b07a1014e00285d500a501e66f587551bbd014e32e86d50ebe058c1e8837f013613fa01ac0050cce1b8401a95690aca02dc1bf83d0806b00142ea86df0daa13b401a858d02a6000c1cc85f50bee18dc1e8860905260fcca3c8635078d00d636f86d509da19743af81630cca1b842fa85f715da042c0298635078e0ecc009845118590016002843f0bda0f5401a40458bea18dc0c486b519d900d61e98005806a17e40028785254e0f447f98414800b00d416485ab000600dc36a86e10db617d42fc86cf001e04ec1e88ff301d20a6c663809515ba0114a9e941903ea1e34915811b12d601e40118233014e001420684c7072a1e6c33480df01ba0d546c5429b87a21b5432e837b0ec2058c0c2c76b11ad00d601a8315046d00d611b800f05360b2436a86670dc219542fa85f90bda14a41e88ff30f1e0b8c119953d07fa51848b180df006a360c0c28d2c87fb1e3c370837b250e05aa1eac5290ae50f4e2f6843f0ae617d431b843f0b26058c434830706410f462fa863709390efe0318061034d0ee61d9823e874f12d42c1438b8bbe1922182c305000507d61c5820103ea367a1c5cddd03e636c21abc6670caa095c00183991bce37147128d972a362092144c8b90512000a11cc00319b6362c11c8dec86170c2c6be85bf1afd0c2e2e388cc860b12d425d8d2685ef068429f41bfaae63882002c003006e21fc3c680050f8a36546d581bf1c4108fe001895112b20e6c4b740359b1600d46d0413b827608fa164c00307a60f54709429ba8fa5212148c76b11c9014641e8050851335ac6b98cd10966360a06ec7c5102e0372009c01301c63422135c83f1af908fe6be813f1a61011602280431a6908de3a394551a9605e4688414fa8ee053a0e8c1d11f950636010818c83d745bc00583010e3e54720ebc60712e1074672881891f51071653789830c5226120c6c063022d060e75388ab1fc505d61a889ec815b4bc40569385071505c60048071103905b6076829c82ab280c4fe8777140905260a48c7e826304c4384870f150904c65018703140d0416a238cd11ae6063c68840fd92ae0c1207dc771257902263b09338810b4fe40e84071914a1b2400b406f86aa0d5c4d4401d914211c200dc1611431002600e801b074e0024044806f12d64bec07d875124564ff403b80710f2a0e1c04289310ca103ee00d8089003a0e9c99c922b27fa01dc0388931070d033e050872f21350286396872b2129022600d800900de03ec004801b003a0a6c599806f25f620743a8922b0f2a0b54042c173219605c43d985c912f101bea16801b80121d0400e801b252a0dfc07687a100de02840428089270a0294940829d004a08fca8f93388113002400d801d01da01bc324837f252a1444044859d0b3e473c378863f103a1d4416a87ff0a96076c87d40a180de006c00e80ed0c920e041bf92950a22002419380a1019e167c8e786f10c7e20740c68751127620840e68288819f4a5428893390ea219040e68615031a24ec32887c304861acc4c78f5a8143007400d838100de03b4324837f252a144400480890b3e473c378863f031a152c49d4089803a006c07687a107020dfc99c92cb0d9a1b4c18283d080df0074145922300de07ac40e406fa446006c00e80ed0f420e041bf800900de4bfc40e406fa6721d34a8f86cd0da61944121870d060a01bc749401b820a002404484030036167c1dc88ad103a1d44067401b8012007404481050806006c07e93848037002400e8089020a0a64128840301121d0499c87512936194405087c3115a006c2e792c50fdd041600e800901121e3c12885290e9e2072044c29104f90076098801d088a4ff4098801d001204140448c0b02aa02b43a881c50ca222bc3b688d682ab0074044800902aa04c460581050e820ff41c44155803a02246058105026200241c4837904424ce43a88689014e095c012820d0a19051e03c807b0645028607583b908be4e3a044c389020a04c4004836d080602242d893390ea20552044c009020a0074098836d028e4ce43a880a10112029a0a3c40322aa0226012808927e6095c3449338820b04c43608101020e21b40048529003a05b42ce859f028e302c37e84fb020a16ecaac82c8828f0db40a3416d801214a409893392a3e55649a64131803a4ff40984147863a1c6c18541318012051c2cf801d026205b494a851106fa1bc48e7863f095505b6142823702ea124c2b4881c826300240a3859f003a14a40eb91cf02da4a5428887270de218fc60592ff0e361d8444d834904d604c20b6c01d001214a40eb81470b3e1674435816d10da13ec9a1871b0a1e1d8445b86530da61d2440e4147803a060c0a392950a221c9c07793fd0f9d05de57881770df5051e0c181470039060e00e915703064a54288872701de0bda0c1c01d22ae002429481d7201621ac037831d0d721ad40c191c90081075e1be8898803b0e341df8009003a4bc4a8f881c803b0e141c683bf01ce075c00e80090e820ff63ae881d0ea21a244b943bf801200742cf838d0a221bc494a81d72862) (ReplayFast.packedGroup 6 0x14001803d00ad000e00280031c4a00f40d08098800700f401a80051c3a00f40098003006e0e64370803312020114712807f2862519415c800f1a8a010c1ee870b06ae51346ec404580060e64002890500b2004a01ec03d0026001400183990daa197432a86cf120a178c2ed94350ebe01e40b1403d809a004c00280030daa197433286df0bea01142ec85e32a7a14c43af81a1007a058c02984111c321da43344045800a0684002804d00261b5432e86650dbe011490691bb273614c407f956902c6176c18284170ed22fca026c013000a000c1cc86650caa17d42fb804d006624148cf85db04460292026c013000a1b5432e85d90ebe06840284033800a00cc673807f000a004c6db8d6302fa379a019c013087601fa009c00500060e642fa85f9002600cc032804d009e4fec0428d7f2612360c4c2898d134e071ca4d855b13350216019818d0066018c0338013000a145c042830504d617044af4035a53a5512019c035000a02340098033018a0014278800307322414480865d0cca1b7c29884250b361ada046c0130066026c2fa88210ab2023204dc033006a004c00284f1299a4a74aa28d830136386424a912305ed026e00184110b8a207a019c0051afe00cc01a801300060e6427894cd253a131c058807d07da241404d40b180060014aa28e2507ae00dc2fa85f9026e055c0ae81511a5237646a280f504020bf417382ef03ce36b204dc013299a00146bf80d929aa001441e408d8aaa036a01ac005002617d401a830b104100d6a9e8005030d004e36a86df002600d404685d725e64e1a046c5ab010a00149fd804f009a012c00183990daa19740588901024e02340f68855096a4c1c3c9408d8796003c00180371c4235241d38e10810b20d49fd804f009a012c00285f51c4a36b470687b703ad00d6a4c8013000a000c1cc89050bea037401a86690ac602da01ac049009e1eb40028003073224149fd8e191a161044243894a802700140d0953d010a004c06f800500060e6433286550bea17dc01a919f0446175c32e86d50ebe058c00186df09fe12ec04d8157011a1ef204dc5f5013634b201ac65d0daa175c3af8163000613fc01a805281bf197400980850daa175c3af805180a2058a05bc5f5049d021600285eb2a7a004c06e800500060e644828085016e3864208805302c6165c0064085802600140018399120a19948dd91d311da535404240dd800a54f440940db8bea2fba06cc0050fda02169918084816f17d433481ed060e15742a38c00814b001471185f50c6e389470e86d50dbe13a470684cb03a901fe2fa8637000a000c70e8e251a5212e40f640798bea18dc001805109fe12d404d8e2080a317d431b800501363892009c0050bd217bc06c86650caa17dc00980a527ca4fbc0284013800a17a42f780130daa19743b0939b0b2e17d431b80d90cce02dc0b58853026a01fc18281ed030d004e06c81630026519406d8079014b17d431b800528ca01fc90680a5279a46ea05bc0050bd217bc06c85f50c6e02dc7ba94190fda0c1452640b78bea18dc002814b00fd029600285f50c6e01fca0c804480f3001400183990cca19542fb93e5233e4fbc8dd85a8808b2fc460d855f18d90016002806100c601e43cc80a5008a001441a8079009e012c2ea856b077102c6025804f27f620d411f80b70f35029603c83bf000901e6a4c8005014a01e49fd804f009a012c36a86df0bea4bcc49283b312ea25b44b789710c5252449844079800a007c03c9155000a053c294920e80f30294002806701ba51b403c80b081bb4fec027804b0bea20d4a02896d038a1e6a052c00500c2007c022949b0ace063405280f2816f21541838990808b24cc002c045000a1b5432e875f10a10236a3284f280b34a54a5f4045808a00140b84045808a016400286550b5a4aec99c4059816e011406e80050cce1b842fc817101be02547f9814f00b20cec9114059811a016206fc6550d9e1d2c022800501bd02de32a86cf0e9600140b880dd008a1b842fc80b7029e3fcc04a80df8daa19749ab933881bb001402280798dc217e40b881051fe60b8a02cc0d90f761b5436f86670a52488c2d292c900b1011603c804502a600143be83d0816f00149f7843f0ae1011603c86670caa54f41c6944d04ae12742d882891062011411c40b1846e0e2499c808d86d2488a03cc6550d9e1d2c0028003073219943708575037205c411b82df25321c9a002c00500f252642ee865d0daa174c3af85f50c6e058c04685650912139433d408d8bba174c32e86650dbe51942b980db0a720494046932908ee495203cc0050bba197436a85d30ebe058c32a86cf0e96004e3b585f50c6e000c27f8669037d001600986d50cba001416881630caa17d436783d12aca1d2c03c809b8ed619a203cc43f00063864676841300a71dac34b40138daa197400282d102c6174433286df0dc219542fc86cf0e96014c0ab94d525f6045c372802307a23fcc07493d1012a2c6428483e326920a4c6d980131251014e00286550d9e1d2c36a865d05a2058c37085f907a23fcc171805328c21dac35f4053800a0f442fc8ff30dc20b8c2ef821106f6478c36a85f5046e20443c78293221500d61cd8320800b5264002946500a5001600280531b6e00142ea803500a6199c370834101360f448f4837f0702))))) (q (q (q (ReplayFast.packedGroup 6 0xfe402980b725961b343739233227e16dc06c80eb02c2521c10e8867239a108444389da81d7286450585c3142a11f431881ee81b327845068a490cee1a541a381dc80a710d402980c5944228244f9825f1455014e21a9533016e027406285251432014c50a40c5aa6602dc50689f702c2114c35680f2816f26b44d989ab015b097c4dd4093806e229400940598be61a643cb40538c6211aa00cd2710d12089497a938b0a1a01cc1058e98802700dc2b585670026174c0298019006b029451740198a7619dc00c876f14ca006c01a83f908f21cf404b80eb0f824c5c20e8689259620ac0c386cd0da2217427493a9111e313201ac01b02d600d452693a910c2211423a8a76803314ec534867702d61bfc542805907f211e439e809701d61f0498b841d0d124b2c41581870d9a1b4442e84e927520064628405982e61cac39781d102920fbc99340538026174c2b5856726a649c402980ad002e11e429d84d704fa1d54049836506ce094c05b80a5002e01643b786c6816f1a242c5819b05321432056c6a325ea1f0202cc0170ede19dc1fc8a4d13d629dc088839b24de11d2029d42d27fa48ac97a91ab0eb1004e2f6856b0ace14ec009922300a60164052c76f1455016602980a500b21dbc53240598d221dbc50c816101e6049c4dd4053945e17b42bb80a5018a19dc0298c5b17aa1cec9ae80d9024e165456180b71872086c6ae91950d260fdc89c40538aee031437f83f90a42218c417812700b2484c02985251371014e2518577015a2f3c551859500a6408202ccbc900b22ad42ca803d18a1049e149953306be0e341c4836b0fb903166548c6f17be0fe43f3852510c62b3c3448221245a32f2052c5ed014a1dbc062410b82c22832062ca2f014a031453440d998f64adc27c95031941031637f8a51242629ea056d21517b502965428a2b0d2215dc33b89d514ca293450c83f902c20d8497b86c321b902365609533169d004e2b5856726a6005c938808d014a0d9c16c80ad00260312046c0170ace4d4c2b5808d0b2a036400b85770a761dbc95e8a2b02621a443ab8a77118a20bc0858c3509be315a085c69121ba2932046c0170ace4d4c2b5808d01b34b7c964830f269a06b4062c76f01b1023600b93530a7615dc046876f0d36085c95e87571186230442f8a031456296439b8a77018a129428e40c5969e315c250822a811b1dbc95e8af3160a2c1c26c8b0080ab259c2698954806f01542b2818b011a174c03f927d249208d408581e70b6e19fc09b8921024e053c1a78037043a22ec459849923f203144f941e786d2246a085c08d0ba601fc0c580550aca14ec41d815f046a492493e925523f609642db810b026f286c5418aeb149d042e4758921024e19d4379814f006e0cc445d835d1102280c7f28a00820b02cc52d4055820a062c046807f0ba6492493e805514ce23ec4eb8a1b14fe2a0c51f81d50166477c52d8015140901562e9924924fa4aa41178669149e299c50289d714fe2a0c4f686ed09461ce402a41058316023403f85d3249214ec2b9848f085e0414230933f0672042a082d27d06d205ac0828719095251943b382850d6a18dc4454105a4fa0412085c10b124223ac2c28136831702342e9807f091612340c5843729ba150493e924906d2498406f83c30865062e04684890ae503a653e80e913aa28642f98863043a062c43940dfa7d2037a0ebc5f3043a200a0eac1611435000e00194fe8173000c05c41cb8006264a0e3c003048d0716001938e837f000c47841b9800609ea0dbc0030459068600182028313000c13840cd800603320c3c00308a90616001910882eb000c13a416380064de20aec00326ed055e001937c8277000c1844135800619ba092c9fb14c90236092808d0aca299c092808d0aca042a092c07f011a159429d85ed0aee16642cb8135147e293c47d8a5b245e2184433884b239a04ec502924306da29fc09280b3143504ee09d8a7f0e2e1a7c8e7913f27760d6c4eb8a1b043a0cd209dc3af24b62a0a09ac07f0bda165c2cc808d0aca04d4921836d024a041209ac07f0bda165c2cc8577011a159429d8135026e0dbc8e78104826f23ac09d8675026e130c0a8c34f029f1dd450c413794160d3c09b413b894a1ce45188a4d141a27dc1fd92290dd21c1c1a78161054a0ccc93141379466282c4fa8643139104d62f685990aee14ec1b481271242481c3c388bd0d0619d4934877512824a0c4dd41278eea2932092c2b5055e0dcc38d91f311464b748e788b701fa249c0f2411b95d22bec570825f15ed04361d2834082171dd453241058eea24a450c88f514ca29640598a7c81e7058435740e994562864532895314b1029618780a5235501be03781751379037e013802d081216f206ec21d043226b206dca3b1416272451a89b10be61a6415540cf877a253c86f40a18142033c86b40d9937628ac53b82d313d503161fb86810e6a0e74a50878a816f302423e8c3881631c442da40a586ce4a84358838281370eec31d409990ae1acc456408d8ae617b4042c59300ff06140264079945611f451e405997ea30848cb8ab480af27044e683711395014e5e1847d1771014618d893e809b2a143ba8a86808b09449c2403d86960ed201bc5610c0100d6086827c80671bcc3354013836e072a007c3ed0de9001633e841e8007) (ReplayFast.packedGroup 6 0x13c02490f51db6112c880411f809e0124876844f1da5041e1438ed68203211488740e98baa03a207bc73f0d4e0dbc17c822105260edc0c4837704ad00de01b81b7018103c694792ef0e32058a066c101251d031e0a692a7025e0ab416f40b987de0822056c1a70aca05a40b58107250d01f614f8eb680b706940d1807c807b058450b4033807a031c1bd836f06da0da41ad803300b61504006405b8b6e0a2c05c805b03ce1c5c05681cf029e0032056c71724fa16dc34e821d054a0a2c13687e110be2014443815f015a1c2412f87e5062200344f080dd029d02b6526800d0c1e165c075853d05a9016e34e821d054a17cc38981d30ff602b413682010fc61f843fc9191100a0bd40958887027a03dc475812302be183c3da80eb1002016c12f81fb0631016e3058a4c8067031c1b7836906da16dc10e8033007a0a940eb837f05160d6c02d811f228e079c389869903a61fec056826d0c4a1f8c3f09191019a217c30682d5075a15f42dd80f10aee14ec0ed87310a822f2c52680b9245e03aa08fc36f06d20db42db8033007a031c1bd828b06b61a7c08f81cf1b7206c406e812701721a74099813703a227ac12f89e082671a243d8825c824f047c1bd836d06de037493e8717246605c208fc7170d3e00cc14c9459268e188a05cca3d04be28c202dc299051602e402d81e72392516202dc5b7043a0a94389869903a609b43f187e10ff2464442f880505ea1834443811f02be033402d8437066a03aa02dc3ad09261a2c09383af11d61c6412c84eb09de0ac40758577093e1d2c02d9228824f182c51e40cda322046c00985990b2e55644758137025653c451840b98e7e001c6dc81b10d3e1c5c09d81ab2746140c3d5861c815b1a640e9945c806700cc16a80ad09e2076c1b7836906da16dc01e80c706f60dfc1ad879f085a02e406681270f9603c2093c0dd02e103c6a2c81e703a641ac2e78ff0817302b41b6836f0f3e04cc21680b9006613c40ed83690b6e00f4063837b01e2185c9a588e91262208c483842b0416516447b81e703a640a483784b320cd02e601982d5015a13c40ed836f06d20db42db803d018e0dfc2d785bb0eb603c430b879f085a24c48a988230c42079c0e989130b8e41b2019c36f015a00cc28d88ed053900ce01e80ad06d20db44758715018e075c1b7837f0236004c2bb85990b2617bc075861701e216dc152828b0f3e10b424b88232252516409b81e70be6099c1a689b1006626ca056c541007a031c1b7836d06d20a2c1ad81dd039602e42cb927d024e16dc0f38267069a02b44d941e794fa097c52541dd86de10b43cf8541018e0db41b4837f27d602dc16a85170696432a093c73b137a275c51f8a6714fe086c33c83fb10c9033693e851503ba15f44e889b7024e29b205cc71903ae0da41bf873f0b2e046c285816b019a02e20eeca6f001a15f20e5c59324fa075c1b683690e3215040e5860e83b31a9421b852d227900f601e836d0eea280a09dc68b027609720e5c4a706fe046c284918101be076201ec36d018e075c1b7836906fe07740e58a05101244a401e81e713ea27cc4e1873b043a27dc23e86770a8a147c4ff41e78e762b8c5cc8b9516de2e0c5bd821d0be219ccaab41cb8a8216640e541dd85aa0db43bd8a02818f0db41b480c713e1072e006811a829f49f434f84da818f031c1b4814e8237004c2f440dd840a046a063c36f06d20a2c1ad80c70d9a1c5c50b8a1b138a4b2c50a80dd074102e68948509125e1d9a022c1cb01720112063c369018e28620d5d34f07de0f848bf40c786fe0da41b781ab142e075c50d81e7018e07720f3d27d0b2e07763bd8a12818f1a7c9d180c722525564216879f0a26140c2f741ab86de0da44e2836914321a640e9837b06d20dfc1ad8a1b142a4c94442878903560374a9989dd06220a848e241d786d223541bd836f06da0dfc46893bd03ba075c491825f123107764cc825f12c5075e10e81d30d3206ac3f1919111f24c9447741d1a31e47c496041ad879a104c93b82d683570e1c1c6835b2401062e025921a830f4b2c4dc417384961c6c1b680392a9e0a9c18d90ef0355052621a81710469031e1688012806f4a1401b80c6826312f49a9412783a6182c8c9888c824b0c6c0f5411b9b721cca079c4cd0ed6268a075c125148903a62e8801281c7161c4f140db8da60c0a06cc4dd0a86137407185871465024e51885851485016643286b503ad015e2c48bbc80a72b8c5088b06807b1a4c34a811a806f024409a4013806e004c049803d0ace15ac29d8053176a2fa439d8c0504be2dbc21a9243002a2c9c601839f17ed014e01e8567148a299409280bb046a490c00a8a350aee298c52983f70e3900f62b5853b00a6015c01e8a0913be28840b0821b084228ac405825f0f0e27cc31592b2807b015c29d856b0ace014c02c80f30a4a00f434a8a432482272a02cc23313ba283450c805913e202ec451924301b6148c4e2405986a20a8438483110656279c3f885f3105e285c8cb93a31415015e29d856b00a6015c2b3816b0ad628244ef8a21145605841a383290e463f1202bc53b0ad6014c06c88a301760fe439c85670ad614ec11a9243002a15dc07587e710c2219c3c38845239a19dc0748057024e0874210805913d1049e4ee8371141d03ae4f08a4d146228342708a4281b3)) (q (ReplayFast.packedGroup 6 0x2ccc2d581cb03be07ac0e880e52952176c2ca859908d205f41e784d128620ae404a801b06ce043200dc1d100360de410780bd005e0204511839303fa141439791b081cb030407081b702a607440ee946503860df44b48b3303961794033845d08c613ac0be80e509a2196c1a0801b041e0254a18401b83a2243c398801b18ed07ae0ef80e102a60dfc599837d0bb2178ca188095123a0fc4107864e83bf077436981578db2055a0bed0c502fa3a720eecce902fa37a20edd06303af209c7c882ef214107564da89ac818303040ca41d19d4e05f486941c383a238fa0dcc3f1041103060db81b9039603040e186fe83a305f47c440c181c2030459941cf870225a2060c66d09ce03020e5c0e1166652e490e80fe83871dbc05141c18ed606f60ea8a66837303840a992a50232008c15b92d9017d06de0db88e1127a05f471b41b79dea39340c788e0836307cc0d482bf03ee1f1c18941ab855a02520cfc5e10ef90636109802e8317325485541218bc2004a026c04d13de0634528818b0a321524088801717be1bfc0b58631024215ac77a8feb25aa48aa0c6c32514a2062c2a4816113de0a8c1a381e102e626fc4598557150e0294457417390ba1264a498172831729440b3ca2f0a8a0e6c25189ef0a32059c19686ff292e21020b3c167145e15141fc84a313de08941cd867d065a0bec4238a870d1248b20c2c4a30a920cb20b9c4a30a9253da0b7ccad101a10820b3c9ef02de29440b38aab03c22ee20b3ca5113de09140b38631159d05be4f78017145e19f452884a30736091417d8ad082cf28bc4f78a5109460e6c2a28ad510ee21241964163a2e20c0a00cc0170032053e3b78a4c80330b34a1d8897026229dc44b82cd287644a400c86c707d2005c348814f002e26ec0b1821913aa4a848d589eb02be070a0b1c3f90be21cdc1d1888902be21bc97281c113d5053e8948a2a81c7038c4f2413b9d521f5c7b241338dda32ca095d2fb2862004a093c5590abe153416a88091489048e2c28a0a814b44a420682430149042600d8fc9068e2862052c0a52252048ca20938d02120d1c1544123861e44a4090c79117b104261928171289206f40b5935d1f910296052810922521fd4a2041098212029208dc6cd044d04268948242814b1a24084831b061e046c2188a2127fa02945978bb902220d1c37f811f82d63bba08dc81f0ee6077a084c0a503be30443448017183a10c4a998bb9144230245978161068e0ca40b587251f75041e853906f05de3e6a01fc6d30d9a520c01f40e581ca06e207cc31b2a9e0c0439090ee81d300540b940df8f964cd41c640b58c6217fa007c00f01d102ce007811a80b7003c02d409f801e037a009c00f002501f600780b480cf003c2fd4065801e0b82031c00f08150186007849080bf003c322404f801e2ffa025c00f0c3501260078526805f003c02f4021801e0a5a00fc00f0c050076017800f8092013c007801d08de236c02593bd1266007c01082d51012231c47188f311ce02cc45288d48043012c00f80610afe00340104061803e238a025c06300c20194033812080430074007804f0092012c240809f00f90076031806100420b540328067036e018c0308021034e007c47182d5001e013c9de800d11e6007446d8481075e40342e690e6803b007c010800f01f2013c02482bd0d4a10cc00e895c81f31de4010c01f001e018c030806500ce03e446388e312064ef42c9813311e6239c46d80b311aa04240938163114a23fa00fc06300ca018403381210256003c0318061009e008400f804900ca019c9de859707ea1f6c09988f3031605a447388f911b618b40c688df0a920ffc091811f020e14cc22684490bbe05bc75f412b903a0efc030801f00ca019c163814f2476194c0538641059606342a58894801f04ac0b3813b030a067c00785dd0315067e0b3813b00c2013c02580670bae165415886f4830b059c2ed85e30315059e031806100ca019c090818502ce239a0c2c13b00c2013c0248067101210cc24d416782ce008400f851902d2061447c933f11a2246c46f825f11a9061600f80210a3205a4471806300c206140d381b0830b15dc9de88f308f2166446d83fb033e23e209dc779118e23fc0e781850356238c09d93bd0b32164c47988db02c6239c059812711a906ae2cb813a830b073c47f877900c601840328067030a165c0e5418591fe007c01081d102d206144738779039e175c2e988e3027606ac084816111a907460e787790b2604ea0e7c13b02ce4ee49de88ff0ef2059c030806729ba491c3b1933f092e1b5c9d0816282cf059c095c2d500c601940308067009e012424d812b241e10cc0dbc7731205059e095806100ce483c0b39129114e164424b4167804204ac00f816706d204ea095c1b71266073c2ed85e102561d3a0e7c3bf036d072e3b589028363045c0d841b7831a06c613e8403085e513a0d5c04f00963f8c7eb84d11ed9062637182de830b158446f416391a223cc47188db1196087c473412b80c2019c1378687092d003e2f4806102561d24137800e82130dd4084412b80c6019c2eb812a829f0b1c3a5413b80c60184032806712061dac47f41278e360dcc093410982120c340c241338b3221d2097c585094a1352095d0f10a25049e1579210803b013c024801d0b45027e04f90ea8247) (ReplayFast.packedGroup 6 0xd8c070804680774b2c0b6401d842603b40d185b9031a177c2f0802b2456000c010837f0c6e473c14e801d06c60394023401da79e44dc94381e303921b6415b862300760e5c043801c81cb008431b837f239e068c2ef802b2456000c1c0836301c2229c0b589870f3a1cbc4f580a305823bc2023c0472169036e01580e081b306644a083471435035e1328a0281ab010c2a58fcb12721bea054c02713d5026e19e82b7251d02161a4807908c24bbc132800d0142280a03cc081004e423c85b872d13d5014619380e100f1009e0fc828c8007008404d8003010a068c076838106fe02a414e80d700a201fc128824900b60084076873d22521d3c05392eb0bc2177c0d0802702ea07941d4861907e5014606b80ed053a035402840d78e36035a06ac6cd01b502a60109479013600ac0d1837f00f60a6410280c9125e04a4a83912900460d249df8461262a03cc0178fad1d7209a47e0409b8042068c1c0837f263a0abc19e816d2a72058c0644079929a251c4c087550e5e2a12001c085005600841c0837f01ca000c3a695590d9a1b4ca9c830280070dfc1c080210056021407280f922521cf40d1922b001e17842ef856702d60c9c0478299281e00ec9658689000604d423986cd0da21b4c08d80a90606459404d80d9027621e4397807881370acc04d84e8811f05b410980d50142023a07ccb9f001e4bfa072c1a3245601fc01c82350076003c2c9834902d602460bf88e0810b068c015802107020dfc1058085080e024406b807e81c32bc43b5876f13d60d1c5ee40d788c2473c08181b281234b2c369948a810b00ac010838106fe1b34390871f0e3615e418093bf00521fdc028d2cb00fd00ae010838106fe00ac20a83b100a203e438f85788057068c1c0837f010a00ac994841902d612f416f86d90ec601fa015c05d00420dfc015873d2a6605b440d8157063d00ae03f837f254a02141c080c7004203740d180ed0cda11843b191cf173e1d948c486d90dae4d04329866105be0c7c29c8117053a00ac12683c700ab02442ef813711d6054402a4091a7ca483407285b6810b0e0401080dd00ba068c1bf800f0e9a021495280d701220384072c13702a225da048c5db001e03b4a3c92ed017e004404885910046483408b844110360a72070c581029644ac20080ff0311035e1bf8085254a00842db408580ba003c3a6838103464ca420c808502d5020614882ce808706f43ba80a2806320a43598107077a1cbc82a82f11efd00860108293052a068c1c0803080430a4c1bf8043225202040108567001e006492380d5906e03063b7803f903229445ed816717a9008601080810346010c915829322524bc41c0837f25fe44cc3a7874d0cb21b4405e91d30a6e09e4436803f106e1dbc40c8a5117b655b45518245164902f60b58327106e1dbc3978a5126ce060a010c1a3008648ac149912925e20084076837f0a120e2c2ec92ff22661d3c45386530cb205ac9a480d90d9502060d1804324560a4c89492f1052a073401080ed07020dfc04085090716176403292ff0e9e229c04786530cb225249a480d88103068c021922b052644a49788295039a03b41c0837f01024bfc04780a1031a21343b78a50811f27ac27b83908103068c021922b052a0a4c0e6838106fe159c00785e10032491c04080a113d60b740968755051902060e680ed051618940c685b90101010e021837f00fe473c31b408389fe31c2040c0810106131425f40838eaa011a040ca1d14f626fc0a089ee808f42c48578f41215a42ac0a2818b071e011a021c29300860d240b2806d8d7a1dbc3b589eb06a22b32021c37f00860a4c14a81a3004203b41c0837f014227ac03681150102176c92380610bc2122c1f3884d09fe31ba040c11501064f3c0404083822a21b4040c7f7010101b60d1922b052600841c0837f23560d2403692f12a0e123c01287f7008602844f58081858a1acc04140438bb2010a036c17f11c2003c021d24700fd00c6118811700524f840d5401b8e2a17f2008c01b0022057421e87430e7e1d04017c1c10dfd006e0088d6502b9004600d8e4d006206dca328f6d008606540708b33005e3ebc0408fb701aa07c4036837d1f7e3f1c09e82ef047606c47d5808f04c20044976408f8fd60a3c1e487e900b61ff410783170e5a3faa036c01b036e06540178faf01023edc07081531666072ca328f6d1f9e0bc413180bd004e008c047811901f201b4976828126e61a9c0608fdd0bb6178c2718fe909d60362060c6b91f6d01b603689c2817b006c0408fb7036e06540178faf1f9e51947b682f103e2393406a80e1166654ec008c011012b1ae47ee4011888e178c22e80111fc5020600d81b7032a00bc7d780e102a62ccca328f6d00863934018837f0702073c7e3893503ae0c0409e81f326d6008ca9d80bf00420a4c1e4848b12fe52b406b8fdc805f03840a99465005e0dfc13980bf004a008c3e88125023100be0708153166651947b68e4d00623edc06a8081005e3f8c0dc891c805f00c4a328f6d01c2054c5998fb701aa02047ee85ab066e08241f583e51faa3f5c26881ad088e00ba040c5ab0086176c2f180b91fd23f8c7f5813f099e07fa008c0111fad006e0ca80c1036e0384017801b06d6139c05f402f89ce54ea00dc0e101820df40db815312d251940e1813d06fe))) (q (q (ReplayFast.packedGroup 6 0x4bc401d80031d421ae473c403ba5e255540778045252a1c9c59981cd1d0638dc01d8e6a808b068c97880031cf2011435a8eae808b55549cc807d1cd60114741803b1c6d0116aaa922a807701143be85e30075012e72f87c1193e1ae480b404582b2056c741803b9d4e1cbc16189ea806305840b9402daa6601a2015c64b0665009ea8f8018804304cc3bf401d8bba0482004c38500060e1a003c04d14f5000e00180ed0f420dfc00180070012008401383810039009e0aa8171173d008600380030042000c004933901da0e041bf81a71666053408d83010e9648ec96582e501a61e5416a81710f4a1dec1a989ea8013000c076838100122ccc49f4009800e000c0aa80ed00060e0459980088043090c061401d819206ca004c81b0011001e003815300550026a998230800f0dfc00493cf0702106401082e70006001c3e6801d02ca009c99c89eb002e1dc416a400780120dfc1c08003000e008420c804500960cfc36993cf005a4c4c013402d86fe0b9c018838104ca00b47bc800301da27ac01d8649019d00ee4f580f502720dfc001838100ca084c84f917d02261ea4407805100762072028c37f279e0c94001838105261fdc0948283206a39fc11e8358805b0b044f5872d0e5e00b41778f8f00ca3e4a025c6d90da6196c331874b011101161bf800900064a1c93d929502d900c6066809a8013000c28887cb01da000c324800905260a54010838106fe033c0c882310151002600380030062002494a803b00ba1f0c16a400986fe2e7c00180ed034e1e7ca9980088063000c40e402d8e5a1cbc832806520c10086010802d05ce000c16a881d01f6005a016c00300420b543bd8a1906ba2752010c00306fe0a2c149803100420b5440e8773002e00b43fa877b239e29dc50c89bb0a960502010c2e707020dfc063802104c900c61498295070208c4018829300060b5440e80170ef620da018c003048500b63bd89ea800f001c0a6802b8006468200ecdb905264f4a003c37f070201441738007003a0dfc1c08f33000603b43248f4f0e5e05c453785b31ea5001e1bf8381000e0144173800301da00ac77080210c923b9c172872f1dba0afc4f5402b86fe0e0402882e7000603b417680210c923ce40b88f3d0b660b52010c381003b037416d829318a5001e7988f4105da3b8a001c0ed07020dfc0d180210056000c915801d001e001c9e791ed22661f3401880cd005a01140c9804b00a324440288f2505de3b92028c2ed05d63b7a025c9db06aa2812022c37f070203b40d180210056000c00e800723da003c89993cf0f9a00c4066802d245601140258b1f0eea27aa025c35515ce2e240888f511d6a09a47934045904e076a016c00f04ca00b4502856113ed00c689981a3245644dc08e806f0121001e00e800f034600ac915800300420e041bf80450062011c0bb8461239e164c977800702d606040a581990b962812018c045003a003c015837f006219b423091cf25fe164c1148199143629fc47d810514cd00c6022802b0702007400785d9006203840d1922b225255643a7874d25e219643688aed017900c600e85db0bb2003c0d1802b2456000c010838106fe033443687cd0096040c01380512ab2132421687cb0061014600e816b0b26036c022404b834600ac915800307020dfc4ed802710da040a022c01d0bb6176400781a3005648ac00180210b560e041bf8045215e42cc8478f4121620f640a184b70e5e141c42c8801021e05ec81c8fc11b72033413294e920ad0116001802106fe0114023c0f906c501160108003003a003c1c0837f010219b423091cf0b264624977800704ca233c016c977138500760d1802b2456000c010838106fe0074016804500f60a641058205008e021489480f9114e1d3c3a6892f06c605ac32986cd004e187c4f58839012218b44a24045803a008402d816d2ab20114284800d00fd011600e802102da55640d1802d0056000c1bf85e500ce462402291cf06721d8c3b280070dae1984298816b01a90116010816d003a556403f402d80ca012c2f2401d808a00b4023801d0bbe00ac001802107020dfc028840f00aa1cfc8e780f1000e036406b4055834600ac915800300420e041bf80e100f101462ef81a3245644a407c88a70e960d8c0b5802713d64294028950500464a3c49580e3115d01464a383bd130d01160168047003a177c0d1802b2456000c010838106fe194c32b8765008a0144a9c80852252229c04740518d1201fa016c1a3005648ac1c0802d0ca6195c32c81c6805b082c001837f005a1184028928f0052143403f405186fe11841058003004236e42ef892b00760432016c0210416011c2ef81a3005648ac076838106fe00b49e4947925da02fc33680250a1a0142016c003008e068c015922b00420e041bf810310da00b407c88a7122a0d8c45788eb01d6161c448402d808e040c436802d00064bbc0108db904160dfc086866d239e1d8c3b283c702da1b5c330824d15da0152086c047003a177c001802b07020dfc07080d78142035a081c02b262503fe453801881e70ce403f404786fe0ce402380e5914e01fa023c37f0672006403f401d8bbe000c0d180ed06fe084c2dc801d0dc61b5c8f38047067a14ac25840478042084c00e86d100760dfc36b876301da068c2dc818d0bbe1784015922b0006) (ReplayFast.packedGroup 6 0x2e4c55391c515110066517951f00324e3402640198016291431780a515864e345a8935d05460aec10d83452aa1002e005938d004e0064894923b14de1b340b880a302d6007c53289eb14322a141a3918d1f9215ec51e401f82d6028c4f58753255e3f241a3810917a50066a8f800b8042002c07f81310032012400789eb2ab2011400f804b006200eca978111182a50b400180010bb655841e289428017002c50c4021801601c450c400b80160084018802f005629ba018d559008a2aa2017c3250ace2914560808d2a660d1c088812b0146047a015ca2b005616ac010873b008a15642b6802f13722acc5678149153a0a940188ab115761c541ed40318e76544492085410d1a18e423d8aae805f16ac022856d00560c94a998171013e0ea4526953313d60d1c2d581710d12044453b8a850736052407b927d1e8642f450186370a961e1497d93fd03d216cc083402b8b56090a010ca2b004227ac526824514ed008652692bb0ca628ac022809d001614ec5328a770ace0e6c53784850fea106ca88882d02022962005c325149a002c0b0802100ba54cc0c38aa908ca06d420a80b680432934017800b0a920584251851913d60084151811100621ee44208197030a13040ce84f500561e9c554402b8d125564009895c8017086c52684a3001627ac0f0816f1829002e526854902c2086c251802f0a320c9495d9555177e007432986590ce2003c2928c150dee002c0b58fc2801700ac28c83250d561acc35d83fb17ca11b401b8b770636002c90f816b1f9500de39d8343054a21ec60e880724661c0444f402f807200bc1a58347006e2aca01cc34b068e26e401bd53313d500be1a5834713d654cc5548005290d00465308161142900060ac8000801315b40224001800600bc00881292ad20004027837d0c7a039c04380ad006e1a2c0d7800902d6164c894807e80131a2c00488fd0bc900de01780110c7a55a4000806080230004017811506fa000c0ce8323006e05c42ec81a500b600e400880850cbe4b3c03f401182e2003c0b593e90b2601fc89480110752012c42688370ede20645dc4039913600b401c807e806f000401b8323046a00bc02180e502d5010e01b81a500020c8c11a837d010a01fa01bc02f022a000c393877d006e193446c40378c9a01d2017c03700fe0df48e78637005d00de0008042805f0df401b8445000200bc00188d927fa011a01cc039028d011e3ea817906bd00be073811d0006067c03085db25e2539498b80a72ab200940458535241a072412b863327ce1d940178fc702ee3f3a021c037088a039c89480471192029a01bc00100c60c8a000c073041a4a540218037008e00043a2806e80030c740218073041a4a54023800100ce00dc1be8003023a0d24319876501c1011e001873d010244a497888d3014d00de10a800311b2010c18e929500e60df40cf806700a2047401b947927fa15440238215040e0df403f91cf23820352028c043042a4ff403e4043863a085494a820d00e601ec1be8003022a010c46c819f00ce019402880ff114e05aa028c90d01e605ac03f866d0eca1844028849680cb191c0949569010e184c99d86332ab206fc42695130105010e08a8215252a0834039837d00060674021874500ca021403683392962019c4a1408581fe52c4899406582d60d2441b8567101244a400880648087000c094956929ae021c056933b0c6606fc894822501960382000c215252a01cc1be800300020474021878115da1b5c958807e8087010c1af400186460854001874500de115c000925c8103018c00181470646302c94a8207042a1d14894922b00fa12ac0cf849704821d3403c86cd298501f6001845680c7018c96f831d000601f444d802d0072038203ed3fd25be0d2418e819d00fa1df40cf8061010101f696f8349106e000c0ce84ab0c9a18dc0d39243225201f4040c011122d01f62b380c080f30d24001819d0c6e12ac49d819f0022093a031d3fd0006018c048403786fa000c039820d252a081c10a827f0846273c762807d00f21cfc92386a70b3200da03ec00306921d3ca18819f095501e6762800300fe1d3ca188063833e018a032c76f2ad9000600086b50c4d018e45f86b912f50026112800900c6006403c4009801220ec94a80ff00fd002603280e7044a535c0408db708324f0403280e7044a535c04080872ad200241b4807d02d2547c99c81a300c215942f24081861e05641be820d25060c8a03ec30f00ca039c112807d06fa44dc94182e929ad01e603c833e80fb002403280e70716556403cc36900fd01d63ec818f0fa90196032819b00fd019644d836900c901a6930925904ee01d44194065aa424a1a02ac1e7142d014633093e48097011491b8a20808b5564008819d081a00eeaaa803b0d8a065201dd555269a25ac20140118022049c2af814f14a1004601d80450096027404b800300225554028805501de019c64880651d763edc35a8feb27324b5431b8fab017218147d781a901a1019e2ed817080ab000c48e92d50c9a069c02a806510122acc3b78ab480cb00640ea4055812a3eda028c00313721034aaa839b2862482c9cb83ab1029012e022803b013a26e42069555022a26cc4d4839b02223d5c9cb83ab1ed61acc7ae40458076011404b95550d89011601d8097032900ee20695550096)) (q (ReplayFast.packedGroup 5 0x14253807f0e3249f427983c1116a027a004c58f22ee159c00440078ace01fa002c0070ace163c00280098c1e01fa003c58f262a448c9d880cd2302179c8fd4005819a46040594003a5a601dc91c40018002008400380450ace001400b8a1d14d226fc2928a50800300040108007008a004c2b3801d002e54cc095816b01320fc406f4001800e005c02280210ace05ac2ea8017000a001c02285670dfe068c00e8003000254cc004831b115d00260048117005206ac65a835e801308c4514835e8003005c0028007008a159c37f85df003a0024001840d00160004095800f064e00fc3978fc4801f00b412a820f06bd00260038045000600ac002840d002e1cf4ab492f10342039ca8286892596071401286330da20b541ef8539003a1bfc1af4005800a006428c8007081a0022002c0190a32001c00b800b000a10d4aaa801d001e03e493e9249006605ac31b835f02c20044085803d138a21c44f84005800e03e4022800f24fa005c00c851902d600cc002801d002218dc1af400581f2001c00c8519002e00cc0b58045001e04ac93e8023000a48cc366801d0c6e4b2c05584aa8047001c022800f24fa04ac00b80190a3205ac1b68033234a007431b80990ca618dc0038045001e103400b800b0346177c00080a10e9624ac94780232a0a226c03c4005800e0114007927d002e0064005800d0026000431b90a50142024c00294870246283a00cc0190041007e92485410d4a101421b809f00d24f5c89d84328033007c00380450a76009c00c867d0be2005c0058809001e2da4522927d24921cec342839b00a6210c10e886f10ee55244248057090615045c6401f8032007c0038045081a005c005856d148a003c12f927d249227144388a1680571dec005401f800e01142b380208033005c0058019086a27fc00f84bd084d007e00f800a8033001c00c8044803f47fc5224019804e27fc00c801f02e2492493e801700162f1459c8c63005e2bfa00fc027002e47d40054019800e002c4048019148a097c022800f046a27fa00cc809002e2f42003c0170032001c00f8a27142a002c01582e704be012c2b5817124fa49244f08055112600be1a382f2805744a40a489fe804f05240078234803f002c9c6843516e62edc12f8a20800f28bc00c801f271a001a00fd51f1941006600b8019004e282200cc0170032007c013d1290041007e00f84350189007e4ef80211012002c013801f0b2e288c510870705461cec250832903762a9200fc23524fa492400f4027aab2288407c800f02560074088803324fa1efa010c4270015007e00f8a9b016a2b7a00fc01f06ba271a00fc3110546) (q (ReplayFast.packedGroup 4 0xa0c924859326561a9c0028675000228f45328a7d0a9e02ba002c00f000200149208a58800b00044ea800f0002001451e854114b10016007800100260db4501800b0506003c008801306da005400293a706b61a5433a873500022864532800914f900560008a588027002c141800f0002118452c401180160a0c007800100d62962005c00100162a0a007c001001601fa000c76f0eea0004543876f00021dd40078325026e003c39d84270ede00043ba82352486005407480bb0b2629fc52d8941147e299c2f987051fca1bbc15184a52661003e213876f00021dd40088013001e286c50282351146164c00140138eea1dbc000842700221c2450d8a5b06d219b48e78a3f14fe17cc1d78fe510fa220c42f884f002615dc2c98a670e720fec09784a527861ca444e815f05424a944a040138ede00043ba883b143500460358a1a80071c6c8e78002801f0db41b48b6c80070abc96e82b5116e000c07e400987f6087402c4007a4661b5c2cc94dd0d4a44bc02f81d9279200743d24005800a002412c8007001d002698a80090bbe54ac01a804500fd003e2c784ad2246129c56c84eb09c61792004c0090b1e4c54059850929aa003c00e89092246247c24b807310d61ad43208040801f163c2f58567001e150403f400f8b1e17ac2b380b30a12) (ReplayFast.packedGroup 3 0x4007800b0cea0a0c00284c7001a00244ea800314ca164c11a927d0166280c53e800703a628f4620887d0f06004493489eb2552286423f8a4c8023002c00085611499000e004800100160a0c00789d5000a131c33a87350a320044501823506da000c92180bb0aee286453e8a3d043a1a3a008c0010016003c0028675002228f41fd8585002629f438b869f239e4eec1ad85011431004e2c283fb0cea1cd405888631c35004628c80090002002c141800f13aa0014263800d274619b453e835b06d2074c50c816b054a08740b0834f065e006c2678fc4800f164c003801e8013003c1b791cf0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32645 : (runProg 6 (evenMask 217) (s32645,get4 s32645 0) p32645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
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
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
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
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h56 h64 h78 h79 h94 h96 h106 h114 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32645 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3586,(R Z7447 u94 94),(R u1 Z4 1)⟩,⟨(R u4 Z990 4),(R (R Z4961 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1905 117),(R Z5681 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2582,Z6614,Z2582,Z2582⟩⟩,⟨⟨(R u1 Z180 1),Z3789,(R Z7650 u94 94),(R u1 Z180 1)⟩,⟨Z1177,(R (R Z5050 u15 15) u79 79),Z1177,Z1177⟩,⟨(R u56 Z2038 56),(R Z5802 u114 114),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u53 Z2761 53),Z6834,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4118 u15 15) u79 79),Z7840,(R u65 Z424 65)⟩,⟨Z1388,(R (R Z5274 u106 106) u124 124),Z1388,Z1388⟩,⟨Z2265,Z6074,Z2265,Z2265⟩,⟨Z2999,(R Z7072 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z662 14),(R Z4650 u114 114),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u96 Z1649 96),Z5463,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2407,Z6338,Z2407,Z2407⟩,⟨Z3327,(R Z7248 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3644,Z7481,(R u65 Z25 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1950,(R Z5716 u106 106),Z1950,Z1950⟩,⟨Z2663,Z6682,Z2663,Z2663⟩⟩,⟨⟨Z264,Z3839,Z7701,Z264⟩,⟨(R u57 Z1239 57),Z5103,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R Z5827 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2844 117),Z6870,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4242 u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u96 Z1432 96),Z5329,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2319,Z6138,Z2319,Z2319⟩,⟨(R u121 Z3041 121),Z7096,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4726 u124 124),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1736,Z5489,Z1736,Z1736⟩,⟨Z2444,(R Z6410 u94 94),Z2444,Z2444⟩,⟨Z3390,(R Z7297 u94 94),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3707,(R Z7527 u94 94),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1099,(R (R Z5011 u15 15) u79 79),Z1099,Z1099⟩,⟨Z1974,Z5745,Z1974,Z1974⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),Z6764,(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R Z329 u79 79),Z3882,(R Z7748 u94 94),(R Z329 u79 79)⟩,⟨Z1300,(R Z5169 u124 124),Z1300,Z1300⟩,⟨Z2159,(R Z5866 u124 124),Z2159,Z2159⟩,⟨(R u57 Z2918 57),Z6940,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4368,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1498 u94 94),(R Z5381 u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2351,Z6210,Z2351,Z2351⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7128 u94 94),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z888,(R (R Z4921 u15 15) u79 79),Z888,Z888⟩,⟨Z1814,Z5540,Z1814,Z1814⟩,⟨Z2467,Z6474,Z2467,Z2467⟩,⟨Z3472,(R Z7353 u94 94),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3737,Z7600,(R u68 Z160 68)⟩,⟨Z1129,(R (R (R Z5030 u15 15) u79 79) u114 114),Z1129,Z1129⟩,⟨Z2012,(R Z5773 u106 106),Z2012,Z2012⟩,⟨(R u117 Z2744 117),Z6790,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4086 u15 15) u79 79),Z7801,(R u68 Z365 68)⟩,⟨Z1338,Z5211,Z1338,Z1338⟩,⟨Z2224,Z6002,Z2224,Z2224⟩,⟨(R u121 Z2943 121),Z7042,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4566 u106 106) u114 114),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1568,Z5411,Z1568,Z1568⟩,⟨(R u14 Z2367 14),Z6274,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨(R Z3259 u128 128),Z7161,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z961,(R (R (R Z4942 u15 15) u79 79) u106 106),Z961,Z961⟩,⟨(R u68 Z1851 68),Z5586,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2495,(R Z6538 u94 94),Z2495,Z2495⟩,⟨Z3538,Z7386,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R Z7451 u94 94),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R (R Z4967 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1914 117),Z5686,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2634,Z6630,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z207 65),Z3801,Z7665,(R u65 Z207 65)⟩,⟨Z1181,Z5061,Z1181,Z1181⟩,⟨Z2058,(R Z5808 u124 124),Z2058,Z2058⟩,⟨(R u117 Z2788 117),(R Z6842 u94 94),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4150 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1392,Z5291,Z1392,Z1392⟩,⟨Z2273,Z6090,Z2273,Z2273⟩,⟨(R u57 Z3003 57),Z7078,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u14 Z666 14),Z4670,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),(R Z5471 u106 106),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨Z2415,Z6358,Z2415,Z2415⟩,⟨Z3339,(R Z7253 u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,Z7496,(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),(R (R Z4997 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1959,Z5720,Z1959,Z1959⟩,⟨Z2668,Z6732,Z2668,Z2668⟩⟩,⟨⟨Z277,Z3859,Z7730,Z277⟩,⟨(R u121 Z1268 121),(R Z5135 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2123 121),(R Z5836 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2848 117),Z6875,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z519 u15 15),Z4266,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1450,Z5356,Z1450,Z1450⟩,⟨Z2325,Z6154,Z2325,Z2325⟩,⟨(R u64 Z3064 64),(R Z7108 u94 94),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4905 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5498 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R Z2453 u79 79),Z6426,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3418,Z7305,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3713,Z7555,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1105,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z1105,Z1105⟩,⟨Z1982,(R (R Z5755 u106 106) u114 114),Z1982,Z1982⟩,⟨(R u53 Z2729 53),Z6773,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z334,(R (R Z4050 u15 15) u79 79),(R Z7752 u94 94),Z334⟩,⟨Z1310,(R Z5184 u124 124),Z1310,Z1310⟩,⟨Z2190,Z5954,Z2190,Z2190⟩,⟨(R u57 Z2928 57),(R Z6997 u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4418,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1507,Z5389,Z1507,Z1507⟩,⟨(R u14 Z2355 14),Z6226,(R u14 Z2355 14),(R u14 Z2355 14)⟩,⟨(R Z3205 u128 128),(R Z7133 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z914 u114 114),(R (R Z4926 u15 15) u79 79),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1818,(R Z5550 u106 106),Z1818,Z1818⟩,⟨(R u64 Z2471 64),(R Z6493 u94 94),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3495,(R Z7359 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3754,Z7610,(R u68 Z164 68)⟩,⟨Z1146,(R (R Z5035 u15 15) u79 79),Z1146,Z1146⟩,⟨Z2021,(R (R Z5780 u106 106) u124 124),Z2021,Z2021⟩,⟨(R u117 Z2749 117),Z6801,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4094 u15 15) u79 79),Z7819,(R u68 Z372 68)⟩,⟨Z1343,Z5224,Z1343,Z1343⟩,⟨Z2236,Z6016,Z2236,Z2236⟩,⟨(R u57 Z2947 57),Z7053,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4590,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1583 96),Z5423,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2382,Z6286,Z2382,Z2382⟩,⟨(R u64 Z3265 64),Z7167,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z968,(R (R Z4947 u15 15) u79 79),Z968,Z968⟩,⟨(R u68 Z1859 68),(R Z5664 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2503 u128 128),(R Z6556 u94 94),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3547,Z7392,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3613,Z7470,(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),(R (R Z4971 u15 15) u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1935,Z5692,Z1935,Z1935⟩,⟨Z2646,Z6646,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z214 65),Z3808,(R Z7689 u94 94),(R u65 Z214 65)⟩,⟨Z1209,Z5074,Z1209,Z1209⟩,⟨Z2071,(R Z5817 u114 114),Z2071,Z2071⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z6846 u94 94),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4178 u124 124),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1398,(R Z5311 u124 124),Z1398,Z1398⟩,⟨(R (R Z2291 u106 106) u124 124),Z6110,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u57 Z3013 57),Z7084,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z670 14),(R (R Z4684 u114 114) u124 124),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u1 Z1666 1),(R Z5478 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2429,Z6374,Z2429,Z2429⟩,⟨Z3353,Z7261,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3677,Z7510,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,(R Z5726 u114 114),Z1966,Z1966⟩,⟨(R u56 Z2677 56),(R Z6738 u94 94),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨Z291,Z3868,(R Z7736 u94 94),Z291⟩,⟨(R u121 Z1276 121),(R Z5148 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2131 u106 106),(R Z5844 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u56 Z2871 56),(R Z6891 u94 94),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z541 u79 79),Z4286,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1471,Z5365,Z1471,Z1471⟩,⟨Z2342,Z6174,Z2342,Z2342⟩,⟨Z3072,(R Z7118 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4910 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R Z5507 u124 124),Z1787,Z1787⟩,⟨Z2459,Z6442,Z2459,Z2459⟩,⟨Z3425,Z7330,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3725,Z7582,(R u4 Z144 4)⟩,⟨Z1118,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1118,Z1118⟩,⟨Z1998,(R Z5760 u106 106),Z1998,Z1998⟩,⟨(R u53 Z2736 53),Z6777,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4064 u15 15) u79 79),(R Z7757 u94 94),(R u4 Z341 4)⟩,⟨Z1316,Z5192,Z1316,Z1316⟩,⟨Z2198,Z5970,Z2198,Z2198⟩,⟨(R u121 Z2933 121),Z7023,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4480,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u14 Z1517 14),Z5396,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2359,Z6246,Z2359,Z2359⟩,⟨(R Z3209 u94 94),Z7141,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z922,(R (R Z4930 u15 15) u79 79),Z922,Z922⟩,⟨(R u4 Z1828 4),(R Z5560 u114 114),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2481,Z6506,Z2481,Z2481⟩,⟨Z3503,Z7367,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3776,(R Z7633 u94 94),(R u68 Z168 68)⟩,⟨Z1160,(R (R Z5040 u15 15) u79 79),Z1160,Z1160⟩,⟨Z2026,(R Z5788 u106 106),Z2026,Z2026⟩,⟨Z2753,(R Z6819 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4102 u15 15) u79 79),Z7827,(R u68 Z379 68)⟩,⟨Z1358,Z5234,Z1358,Z1358⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨(R u57 Z2951 57),Z7059,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u14 Z654 14),Z4604,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1590,Z5447,Z1590,Z1590⟩,⟨(R Z2398 u78 78),Z6306,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u64 Z3270 64),Z7221,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4952 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),(R (R Z5669 u106 106) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6574,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3568,Z7418,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z7476,(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1945,(R Z5699 u124 124),Z1945,Z1945⟩,⟨Z2658,Z6666,Z2658,Z2658⟩⟩,⟨⟨(R u14 Z242 14),Z3832,(R Z7694 u94 94),(R u14 Z242 14)⟩,⟨(R u96 Z1219 96),Z5088,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2080 u120 120),Z5822,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u53 Z2819 53),Z6859,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4216 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1420 u32 32),Z5320,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2295,Z6126,Z2295,Z2295⟩,⟨(R u121 Z3037 121),Z7089,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u14 Z676 14),(R Z4700 u124 124),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1712,(R Z5485 u124 124),Z1712,Z1712⟩,⟨Z2435,Z6390,Z2435,Z2435⟩,⟨Z3375,Z7280,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3684,(R Z7522 u94 94),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1088,(R (R (R Z5006 u15 15) u79 79) u114 114),Z1088,Z1088⟩,⟨Z1970,Z5731,Z1970,Z1970⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),Z6745,(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩⟩,⟨⟨(R Z306 u15 15),Z3876,(R Z7743 u94 94),(R Z306 u15 15)⟩,⟨Z1288,Z5158,Z1288,Z1288⟩,⟨Z2151,(R Z5856 u114 114),Z2151,Z2151⟩,⟨(R u64 (R u56 Z2879 56) 64),(R Z6922 u94 94),(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R u4 Z548 4),Z4310,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1487,(R (R Z5376 u106 106) u114 114),Z1487,Z1487⟩,⟨Z2347,Z6190,Z2347,Z2347⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7123,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z879,(R (R (R Z4915 u15 15) u79 79) u114 114),Z879,Z879⟩,⟨Z1802,Z5531,Z1802,Z1802⟩,⟨Z2463,(R Z6456 u94 94),Z2463,Z2463⟩,⟨Z3451,Z7341,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3730,(R Z7591 u94 94),(R u4 Z155 4)⟩,⟨Z1125,(R (R (R Z5026 u15 15) u79 79) u124 124),Z1125,Z1125⟩,⟨Z2008,(R Z5766 u106 106),Z2008,Z2008⟩,⟨(R u117 Z2740 117),Z6784,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4078 u15 15) u79 79),(R Z7764 u94 94),(R u4 Z351 4)⟩,⟨Z1334,Z5201,Z1334,Z1334⟩,⟨Z2215,Z5986,Z2215,Z2215⟩,⟨(R u121 Z2938 121),Z7032,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4556 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1522 u32 32),(R Z5403 u114 114),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u14 Z2363 14),Z6262,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3254,Z7150,Z3254,Z3254⟩⟩,⟨⟨Z941,(R (R Z4936 u15 15) u79 79),Z941,Z941⟩,⟨(R u4 Z1836 4),Z5571,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2487,Z6518,Z2487,Z2487⟩,⟨Z3530,Z7381,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3783,(R Z7646 u94 94),(R u68 Z172 68)⟩,⟨Z1166,(R (R (R Z5045 u15 15) u79 79) u114 114),Z1166,Z1166⟩,⟨Z2030,Z5794,Z2030,Z2030⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6825,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4112 u15 15) u79 79) u124 124),Z7834,(R u65 Z415 65)⟩,⟨Z1373,Z5263,Z1373,Z1373⟩,⟨Z2245,Z6054,Z2245,Z2245⟩,⟨(R u57 Z2955 57),Z7066,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z658 14),Z4624,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1605 u79 79),Z5453,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2402,Z6322,Z2402,Z2402⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7239,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4957 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z5673,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6594,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3575,Z7432,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R Z7448 u94 94),(R u1 Z5 1)⟩,⟨(R u68 Z999 68),(R (R (R Z4963 u15 15) u79 79) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),Z5682,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2585,Z6618,Z2585,Z2585⟩⟩,⟨⟨(R u1 Z186 1),Z3791,Z7661,(R u1 Z186 1)⟩,⟨Z1178,(R (R (R Z5054 u15 15) u79 79) u124 124),Z1178,Z1178⟩,⟨(R u56 Z2040 56),(R (R Z5804 u114 114) u124 124),(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u53 Z2762 53),Z6835,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4120 u15 15) u79 79),Z7843,(R u65 Z427 65)⟩,⟨Z1389,(R Z5276 u106 106),Z1389,Z1389⟩,⟨Z2266,Z6078,Z2266,Z2266⟩,⟨(R u57 Z3000 57),Z7073,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4652 u114 114),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5465 u106 106),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨Z2409,Z6342,Z2409,Z2409⟩,⟨Z3331,(R Z7250 u94 94),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,Z7483,(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),(R (R Z4993 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1954,Z5717,Z1954,Z1954⟩,⟨Z2665,Z6690,Z2665,Z2665⟩⟩,⟨⟨Z270,Z3840,Z7703,Z270⟩,⟨(R u57 Z1242 57),Z5114,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R Z5829 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2845 117),Z6871,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4244 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1444 u124 124),Z5333,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2320,Z6142,Z2320,Z2320⟩,⟨(R u64 Z3058 64),(R Z7097 u94 94),(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4728 u124 124),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1738,Z5493,Z1738,Z1738⟩,⟨(R Z2449 u79 79),Z6414,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3412,Z7301,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3708,(R Z7528 u94 94),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1100,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1100,Z1100⟩,⟨Z1975,(R Z5750 u124 124),Z1975,Z1975⟩,⟨(R u53 Z2722 53),Z6767,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z330,Z3883,(R Z7749 u94 94),Z330⟩,⟨Z1302,Z5171,Z1302,Z1302⟩,⟨Z2161,(R Z5867 u124 124),Z2161,Z2161⟩,⟨(R u57 Z2920 57),Z6944,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4382 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1499,Z5382,Z1499,Z1499⟩,⟨(R u14 Z2352 14),Z6214,(R u14 Z2352 14),(R u14 Z2352 14)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7129 u94 94),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z901,(R (R Z4922 u15 15) u79 79),Z901,Z901⟩,⟨Z1815,Z5541,Z1815,Z1815⟩,⟨(R u64 Z2468 64),Z6477,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3488,(R Z7356 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3738,Z7601,(R u68 Z161 68)⟩,⟨Z1134,(R (R Z5031 u15 15) u79 79),Z1134,Z1134⟩,⟨Z2013,(R (R Z5774 u106 106) u114 114),Z2013,Z2013⟩,⟨(R u117 Z2745 117),Z6791,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4088 u15 15) u79 79),Z7806,(R u68 Z366 68)⟩,⟨(R Z1339 u94 94),Z5214,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2225,Z6006,Z2225,Z2225⟩,⟨(R u121 Z2944 121),(R Z7043 u94 94),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z644,(R Z4572 u106 106),Z644,Z644⟩,⟨Z1571,(R Z5415 u124 124),Z1571,Z1571⟩,⟨(R u14 Z2368 14),Z6278,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨(R Z3260 u128 128),Z7163,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z964,(R (R Z4943 u15 15) u79 79),Z964,Z964⟩,⟨(R u68 Z1853 68),Z5656,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2498,(R Z6542 u94 94),Z2498,Z2498⟩,⟨Z3539,Z7388,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3595,Z7457,(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R (R Z4968 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1917 117),Z5688,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2635,Z6634,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z208 65),Z3803,Z7674,(R u65 Z208 65)⟩,⟨Z1182,(R Z5070 u124 124),Z1182,Z1182⟩,⟨Z2061,Z5809,Z2061,Z2061⟩,⟨(R u117 Z2789 117),(R Z6843 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z436,Z4154,Z436,Z436⟩,⟨Z1393,Z5297,Z1393,Z1393⟩,⟨Z2275,Z6094,Z2275,Z2275⟩,⟨(R u57 Z3010 57),Z7079,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4674 u114 114),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5472 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2418,(R Z6362 u94 94),Z2418,Z2418⟩,⟨Z3341,(R Z7254 u94 94),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3671,(R Z7502 u94 94),(R u65 Z32 65)⟩,⟨(R u117 Z1064 117),(R (R (R Z4999 u15 15) u79 79) u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,(R Z5722 u124 124),Z1961,Z1961⟩,⟨Z2670,Z6733,Z2670,Z2670⟩⟩,⟨⟨(R Z279 u78 78),Z3861,(R Z7733 u94 94),(R Z279 u78 78)⟩,⟨(R u121 Z1270 121),Z5137,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2125 121),Z5837,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 (R u56 Z2867 56) 64),Z6876,(R u64 (R u56 Z2867 56) 64),(R u64 (R u56 Z2867 56) 64)⟩⟩,⟨⟨Z523,(R Z4274 u106 106),Z523,Z523⟩,⟨Z1453,(R Z5357 u114 114),Z1453,Z1453⟩,⟨Z2328,Z6158,Z2328,Z2328⟩,⟨(R u64 Z3069 64),Z7112,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4906 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z5500 u124 124),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2454,Z6430,Z2454,Z2454⟩,⟨Z3420,Z7316,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3719,Z7558,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1108,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1108,Z1108⟩,⟨Z1984,(R Z5756 u106 106),Z1984,Z1984⟩,⟨(R u53 Z2731 53),Z6774,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4056 u15 15) u79 79),(R Z7754 u94 94),(R u4 Z335 4)⟩,⟨Z1311,Z5186,Z1311,Z1311⟩,⟨Z2194,Z5958,Z2194,Z2194⟩,⟨(R u57 Z2929 57),(R Z6999 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4472,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u14 Z1508 14),Z5390,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2356,Z6234,Z2356,Z2356⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7134 u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R Z915 u114 114),(R (R (R Z4927 u15 15) u79 79) u106 106),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u4 Z1822 4),Z5552,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2472,(R Z6494 u94 94),Z2472,Z2472⟩,⟨Z3498,(R Z7360 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3756,Z7618,(R u68 Z165 68)⟩,⟨Z1148,(R (R (R Z5036 u15 15) u79 79) u114 114),Z1148,Z1148⟩,⟨Z2023,(R Z5782 u106 106),Z2023,Z2023⟩,⟨(R u117 Z2750 117),Z6802,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4096 u15 15) u79 79),Z7820,(R u68 Z373 68)⟩,⟨Z1346,Z5227,Z1346,Z1346⟩,⟨Z2237,Z6018,Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z7056,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4593,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1584 96),(R Z5428 u124 124),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2388,Z6294,Z2388,Z2388⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7168,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨Z969,(R (R (R Z4949 u15 15) u79 79) u124 124),Z969,Z969⟩,⟨(R u68 Z1860 68),(R Z5665 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2504 u128 128),(R Z6558 u94 94),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3550,Z7393,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3620,Z7472,(R u1 Z17 1)⟩,⟨(R u68 Z1015 68),(R (R Z4972 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,(R Z5693 u114 114),Z1937,Z1937⟩,⟨Z2647,Z6654,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z218 65),Z3809,(R Z7691 u94 94),(R u65 Z218 65)⟩,⟨(R u96 Z1210 96),(R Z5078 u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2077 u120 120),Z5818,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u56 (R u53 Z2809 53) 56),Z6852,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨Z464,Z4186,Z464,Z464⟩,⟨(R Z1415 u32 32),Z5312,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6114,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u57 Z3014 57),(R Z7085 u94 94),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4690 u114 114),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u65 Z1689 65),Z5481,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2430,Z6378,Z2430,Z2430⟩,⟨Z3355,Z7263,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3680,(R Z7512 u94 94),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,(R (R Z5003 u15 15) u79 79),Z1076,Z1076⟩,⟨Z1967,Z5727,Z1967,Z1967⟩,⟨(R u56 Z2684 56),Z6739,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R Z302 u15 15),Z3873,(R Z7737 u94 94),(R Z302 u15 15)⟩,⟨(R u121 Z1277 121),(R (R Z5154 u106 106) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2140,Z5846,Z2140,Z2140⟩,⟨(R u64 (R u56 Z2876 56) 64),Z6894,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4290 u114 114),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1472,Z5366,Z1472,Z1472⟩,⟨Z2344,Z6178,Z2344,Z2344⟩,⟨Z3076,Z7119,Z3076,Z3076⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4911 u15 15) u79 79) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z5508,Z1788,Z1788⟩,⟨(R u64 Z2460 64),(R Z6453 u94 94),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3427,(R Z7333 u94 94),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3726,Z7584,(R u4 Z152 4)⟩,⟨Z1121,(R (R Z5021 u15 15) u79 79),Z1121,Z1121⟩,⟨Z2003,(R Z5761 u106 106),Z2003,Z2003⟩,⟨(R u117 Z2737 117),Z6781,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4066 u15 15) u79 79),(R Z7759 u94 94),(R u4 Z345 4)⟩,⟨Z1328,Z5194,Z1328,Z1328⟩,⟨Z2207,Z5974,Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z7025,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4490 u114 114),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1518,(R Z5397 u114 114),Z1518,Z1518⟩,⟨Z2360,Z6250,Z2360,Z2360⟩,⟨Z3211,Z7142,Z3211,Z3211⟩⟩,⟨⟨Z935,(R (R Z4932 u15 15) u79 79),Z935,Z935⟩,⟨(R u4 Z1831 4),(R Z5563 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2482,Z6510,Z2482,Z2482⟩,⟨Z3505,Z7368,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3778,(R Z7643 u94 94),(R u68 Z169 68)⟩,⟨Z1161,(R (R Z5041 u15 15) u79 79),Z1161,Z1161⟩,⟨Z2027,Z5789,Z2027,Z2027⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6821,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨Z387,(R (R Z4104 u15 15) u79 79),Z7828,Z387⟩,⟨Z1363,(R Z5255 u124 124),Z1363,Z1363⟩,⟨Z2241,Z6042,Z2241,Z2241⟩,⟨(R u57 Z2952 57),Z7062,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4610 u124 124),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨Z1592,(R Z5448 u114 114),Z1592,Z1592⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6310 u94 94),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7223,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4954 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1865,(R Z5670 u106 106),Z1865,Z1865⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6578,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3569,(R Z7424 u94 94),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,Z7477,(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R (R Z4977 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1946,(R Z5705 u124 124),Z1946,Z1946⟩,⟨Z2659,Z6673,Z2659,Z2659⟩⟩,⟨⟨(R u14 Z243 14),Z3833,(R Z7695 u94 94),(R u14 Z243 14)⟩,⟨(R u96 Z1222 96),Z5090,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2081 u120 120),(R Z5823 u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u53 Z2821 53),Z6861,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4222,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1421 96),Z5322,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2299,(R Z6129 u94 94),Z2299,Z2299⟩,⟨(R u121 Z3038 121),Z7090,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u14 Z677 14),Z4704,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨Z1729,Z5486,Z1729,Z1729⟩,⟨Z2438,Z6394,Z2438,Z2438⟩,⟨Z3382,Z7285,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3689,(R Z7523 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1090,(R (R Z5007 u15 15) u79 79),Z1090,Z1090⟩,⟨Z1971,(R Z5735 u124 124),Z1971,Z1971⟩,⟨(R (R Z2715 u114 114) u120 120),Z6746,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨(R Z307 u15 15),Z3877,(R Z7744 u94 94),(R Z307 u15 15)⟩,⟨Z1291,(R Z5162 u124 124),Z1291,Z1291⟩,⟨Z2154,(R (R Z5860 u114 114) u124 124),Z2154,Z2154⟩,⟨(R u56 Z2882 56),Z6928,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4346 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1495 u94 94),(R Z5377 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2348,(R Z6194 u94 94),Z2348,Z2348⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7124,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z882,(R (R (R Z4918 u15 15) u79 79) u124 124),Z882,Z882⟩,⟨Z1805,Z5533,Z1805,Z1805⟩,⟨(R u64 Z2464 64),Z6462,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3469,(R Z7343 u94 94),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3732,(R Z7592 u94 94),(R u4 Z156 4)⟩,⟨(R Z1126 u94 94),(R (R Z5027 u15 15) u79 79),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2009,(R Z5767 u106 106),Z2009,Z2009⟩,⟨(R u117 Z2741 117),Z6787,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4080 u15 15) u79 79),(R Z7766 u94 94),(R u4 Z352 4)⟩,⟨(R Z1335 u94 94),Z5206,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2220,(R Z5990 u94 94),Z2220,Z2220⟩,⟨(R u121 Z2939 121),Z7034,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4558 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1553,(R (R Z5405 u114 114) u124 124),Z1553,Z1553⟩,⟨(R u14 Z2364 14),Z6266,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨Z3256,Z7158,Z3256,Z3256⟩⟩,⟨⟨Z942,(R (R Z4937 u15 15) u79 79),Z942,Z942⟩,⟨(R u4 Z1837 4),(R Z5576 u114 114),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2489,Z6522,Z2489,Z2489⟩,⟨Z3531,Z7383,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3784,(R Z7647 u94 94),(R u68 Z173 68)⟩,⟨Z1169,(R (R (R Z5046 u15 15) u79 79) u114 114),Z1169,Z1169⟩,⟨Z2032,Z5795,Z2032,Z2032⟩,⟨(R u53 Z2758 53),Z6827,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4113 u15 15) u79 79),Z7835,(R u65 Z418 65)⟩,⟨Z1375,(R Z5265 u124 124),Z1375,Z1375⟩,⟨Z2248,Z6058,Z2248,Z2248⟩,⟨(R u57 Z2956 57),Z7068,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4626 u114 114),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u96 Z1637 96),Z5456,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2403,Z6326,Z2403,Z2403⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7242,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4958 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1885 53),Z5675,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2576,Z6602,Z2576,Z2576⟩,⟨Z3577,(R Z7434 u94 94),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3591,(R Z7449 u94 94),(R u1 Z7 1)⟩,⟨(R u68 Z1002 68),(R (R Z4964 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1911 117),(R Z5684 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2613,Z6622,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z202 65),Z3792,Z7662,(R u65 Z202 65)⟩,⟨Z1179,(R (R (R Z5055 u15 15) u79 79) u124 124),Z1179,Z1179⟩,⟨(R u56 Z2044 56),(R Z5805 u114 114),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u53 Z2763 53),(R Z6839 u94 94),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4126,Z7844,(R u65 Z428 65)⟩,⟨Z1390,(R Z5282 u124 124),Z1390,Z1390⟩,⟨Z2267,Z6082,Z2267,Z2267⟩,⟨(R u57 Z3001 57),Z7076,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z664 14),Z4656,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R Z5467 u106 106) u114 114),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2412,Z6350,Z2412,Z2412⟩,⟨Z3333,(R Z7251 u94 94),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,Z7484,(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R (R Z4994 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1955,Z5718,Z1955,Z1955⟩,⟨Z2666,Z6694,Z2666,Z2666⟩⟩,⟨⟨(R Z275 u78 78),Z3841,Z7724,(R Z275 u78 78)⟩,⟨(R u57 Z1248 57),Z5130,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z5830,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2846 117),Z6872,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z517,Z4250,Z517,Z517⟩,⟨Z1447,Z5339,Z1447,Z1447⟩,⟨Z2321,Z6146,Z2321,Z2321⟩,⟨(R u64 Z3059 64),Z7098,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u96 Z804 96),Z4730,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1760 u106 106),(R Z5494 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2450 u79 79),Z6418,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3413,Z7302,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3710,(R Z7529 u94 94),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1101,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1101,Z1101⟩,⟨Z1976,(R Z5751 u124 124),Z1976,Z1976⟩,⟨(R u53 Z2724 53),Z6768,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3884,(R Z7750 u94 94),(R Z332 u79 79)⟩,⟨Z1305,Z5177,Z1305,Z1305⟩,⟨Z2162,Z5868,Z2162,Z2162⟩,⟨(R u57 Z2926 57),(R Z6972 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4398 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1505,Z5383,Z1505,Z1505⟩,⟨Z2353,Z6218,Z2353,Z2353⟩,⟨(R u64 Z3174 64),(R Z7131 u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z911,(R (R Z4923 u15 15) u79 79),Z911,Z911⟩,⟨Z1816,(R (R Z5545 u106 106) u114 114),Z1816,Z1816⟩,⟨Z2469,Z6478,Z2469,Z2469⟩,⟨Z3489,(R Z7357 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3739,Z7603,(R u68 Z162 68)⟩,⟨Z1135,(R (R (R Z5033 u15 15) u79 79) u124 124),Z1135,Z1135⟩,⟨Z2018,(R (R (R Z5776 u106 106) u114 114) u124 124),Z2018,Z2018⟩,⟨(R u117 Z2747 117),Z6795,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4090 u15 15) u79 79),Z7810,(R u68 Z367 68)⟩,⟨(R Z1340 u94 94),(R Z5219 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2228,Z6010,Z2228,Z2228⟩,⟨(R u121 Z2945 121),Z7044,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z645,(R (R Z4578 u106 106) u124 124),Z645,Z645⟩,⟨(R u96 Z1580 96),(R Z5416 u124 124),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2376,Z6280,Z2376,Z2376⟩,⟨(R Z3261 u128 128),Z7164,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z966,(R (R Z4944 u15 15) u79 79),Z966,Z966⟩,⟨(R u68 Z1854 68),(R Z5660 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2501 u128 128),(R Z6546 u94 94),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3540,Z7389,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3596,Z7468,(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1924,(R Z5690 u124 124),Z1924,Z1924⟩,⟨Z2639,Z6638,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z212 65),Z3805,Z7683,(R u65 Z212 65)⟩,⟨(R u56 Z1186 56),Z5072,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2065,(R Z5814 u124 124),Z2065,Z2065⟩,⟨Z2806,(R Z6844 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z440,Z4162,Z440,Z440⟩,⟨Z1394,(R Z5302 u114 114),Z1394,Z1394⟩,⟨(R (R Z2289 u106 106) u124 124),Z6102,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u57 Z3011 57),Z7080,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4676 u114 114),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z5473,(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2423 u15 15),Z6366,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3351,Z7259,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3674,Z7507,(R u65 Z33 65)⟩,⟨(R u117 Z1065 117),(R (R Z5000 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1963,Z5723,Z1963,Z1963⟩,⟨(R u56 Z2671 56),Z6736,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R Z280 u78 78),Z3862,(R Z7734 u94 94),(R Z280 u78 78)⟩,⟨(R u121 Z1271 121),Z5139,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),(R Z5838 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 (R u56 Z2868 56) 64),Z6878,(R u64 (R u56 Z2868 56) 64),(R u64 (R u56 Z2868 56) 64)⟩⟩,⟨⟨Z535,Z4278,Z535,Z535⟩,⟨Z1469,Z5358,Z1469,Z1469⟩,⟨Z2334,Z6162,Z2334,Z2334⟩,⟨(R u64 Z3070 64),Z7114,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4907 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,Z5502,Z1765,Z1765⟩,⟨Z2456,Z6434,Z2456,Z2456⟩,⟨Z3422,(R Z7322 u94 94),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3721,(R Z7568 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R (R (R (R Z5018 u15 15) u79 79) u106 106) u124 124),Z1114,Z1114⟩,⟨Z1986,(R (R Z5758 u106 106) u124 124),Z1986,Z1986⟩,⟨(R u53 Z2732 53),Z6775,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4058 u15 15) u79 79),(R Z7755 u94 94),(R u4 Z339 4)⟩,⟨Z1312,(R Z5190 u124 124),Z1312,Z1312⟩,⟨Z2195,Z5962,Z2195,Z2195⟩,⟨(R u121 Z2930 121),Z7014,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4474 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1509,(R Z5391 u114 114),Z1509,Z1509⟩,⟨(R u14 Z2357 14),Z6238,(R u14 Z2357 14),(R u14 Z2357 14)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7135 u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R Z916 u114 114),(R (R Z4928 u15 15) u79 79),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u4 Z1825 4),(R Z5556 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u64 Z2473 64),Z6498,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3500,Z7365,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3763,Z7623,(R u68 Z166 68)⟩,⟨Z1151,(R (R Z5037 u15 15) u79 79),Z1151,Z1151⟩,⟨Z2024,(R (R Z5786 u106 106) u124 124),Z2024,Z2024⟩,⟨(R u117 Z2751 117),Z6804,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4098 u15 15) u79 79) u114 114),Z7821,(R u68 Z377 68)⟩,⟨Z1347,(R Z5232 u124 124),Z1347,Z1347⟩,⟨Z2238,Z6022,Z2238,Z2238⟩,⟨(R u57 Z2949 57),Z7057,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4596,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u96 Z1586 96),Z5429,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6298,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u64 Z3267 64),Z7184,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z970,(R (R Z4950 u15 15) u79 79),Z970,Z970⟩,⟨(R u68 Z1862 68),(R (R Z5666 u106 106) u114 114),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2505 u128 128),(R Z6562 u94 94),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3563,Z7400,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,Z7474,(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1939,(R (R Z5695 u114 114) u124 124),Z1939,Z1939⟩,⟨Z2648,Z6658,Z2648,Z2648⟩⟩,⟨⟨Z225,Z3823,(R Z7692 u94 94),Z225⟩,⟨(R u96 Z1213 96),(R Z5085 u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2078,(R Z5820 u124 124),Z2078,Z2078⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6853,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R Z487 u78 78),Z4206,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1418,Z5313,Z1418,Z1418⟩,⟨(R Z2293 u124 124),Z6118,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u57 Z3015 57),Z7086,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4692 u114 114),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u65 Z1700 65),(R Z5482 u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2432,Z6382,Z2432,Z2432⟩,⟨Z3357,Z7270,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3682,Z7513,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1081,(R (R Z5004 u15 15) u79 79),Z1081,Z1081⟩,⟨Z1968,(R Z5729 u124 124),Z1968,Z1968⟩,⟨Z2690,Z6742,Z2690,Z2690⟩⟩,⟨⟨(R Z303 u15 15),Z3874,(R Z7738 u94 94),(R Z303 u15 15)⟩,⟨(R u121 Z1279 121),(R Z5156 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2147,(R Z5851 u124 124),Z2147,Z2147⟩,⟨(R u64 (R u56 Z2877 56) 64),Z6897,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R Z545 u79 79),Z4294,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1473,Z5371,Z1473,Z1473⟩,⟨Z2345,Z6182,Z2345,Z2345⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7120,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z864,(R (R Z4913 u15 15) u79 79),Z864,Z864⟩,⟨Z1789,Z5524,Z1789,Z1789⟩,⟨Z2461,(R Z6454 u94 94),Z2461,Z2461⟩,⟨Z3428,Z7337,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3727,Z7586,(R u4 Z153 4)⟩,⟨(R Z1123 u94 94),(R (R Z5022 u15 15) u79 79),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2004,(R Z5763 u106 106),Z2004,Z2004⟩,⟨(R u117 Z2738 117),Z6782,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4068 u15 15) u79 79),(R Z7760 u94 94),(R u4 Z346 4)⟩,⟨Z1329,Z5196,Z1329,Z1329⟩,⟨Z2210,Z5978,Z2210,Z2210⟩,⟨(R u121 Z2936 121),Z7028,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4502 u124 124),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u14 Z1519 14),Z5398,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u14 Z2361 14),(R Z6254 u94 94),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u64 Z3221 64),Z7143,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z938,(R (R (R Z4934 u15 15) u79 79) u124 124),Z938,Z938⟩,⟨(R u4 Z1833 4),Z5565,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2484,Z6514,Z2484,Z2484⟩,⟨Z3506,Z7373,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3780,(R Z7644 u94 94),(R u68 Z170 68)⟩,⟨Z1162,(R (R (R Z5042 u15 15) u79 79) u114 114),Z1162,Z1162⟩,⟨Z2028,(R Z5790 u114 114),Z2028,Z2028⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6823,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4109 u15 15) u79 79) u124 124),Z7830,(R u1 Z389 1)⟩,⟨Z1367,Z5257,Z1367,Z1367⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨(R u57 Z2953 57),Z7064,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u14 Z656 14),(R Z4612 u124 124),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1594,Z5449,Z1594,Z1594⟩,⟨(R (R Z2400 u78 78) u106 106),Z6314,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u64 (R u56 Z3275 56) 64),(R Z7228 u94 94),(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4955 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R Z5671 u106 106),Z1871,Z1871⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6582,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3570,Z7428,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z7479,(R u65 Z23 65)⟩,⟨(R u53 Z1038 53),(R (R Z4978 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1948,(R Z5706 u124 124),Z1948,Z1948⟩,⟨Z2660,Z6674,Z2660,Z2660⟩⟩,⟨⟨(R u14 Z248 14),Z3835,Z7699,(R u14 Z248 14)⟩,⟨(R Z1231 u120 120),(R Z5099 u124 124),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2082 u120 120),(R (R Z5825 u114 114) u124 124),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u53 Z2822 53),Z6865,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4226,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1425 96),(R Z5324 u124 124),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2316,(R Z6130 u94 94),Z2316,Z2316⟩,⟨(R u121 Z3039 121),Z7092,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z758,Z4708,Z758,Z758⟩,⟨Z1734,Z5487,Z1734,Z1734⟩,⟨Z2439,Z6402,Z2439,Z2439⟩,⟨Z3385,Z7295,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3691,(R Z7525 u94 94),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1093,(R (R (R Z5009 u15 15) u79 79) u124 124),Z1093,Z1093⟩,⟨Z1972,Z5737,Z1972,Z1972⟩,⟨(R (R Z2716 u114 114) u124 124),Z6759,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩⟩,⟨⟨Z323,Z3878,(R Z7745 u94 94),Z323⟩,⟨Z1296,Z5164,Z1296,Z1296⟩,⟨Z2157,(R (R Z5861 u114 114) u124 124),Z2157,Z2157⟩,⟨(R u57 Z2916 57),Z6930,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4358 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1496 u94 94),(R (R Z5379 u106 106) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2349,Z6202,Z2349,Z2349⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7125,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z885,(R (R Z4919 u15 15) u79 79),Z885,Z885⟩,⟨Z1808,Z5534,Z1808,Z1808⟩,⟨Z2465,Z6466,Z2465,Z2465⟩,⟨Z3470,Z7344,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3733,(R Z7593 u94 94),(R u4 Z157 4)⟩,⟨(R Z1127 u94 94),(R (R Z5028 u15 15) u79 79),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2010,(R (R Z5768 u106 106) u114 114),Z2010,Z2010⟩,⟨(R u117 Z2742 117),Z6788,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4082 u15 15) u79 79) u106 106),Z7771,(R u4 Z353 4)⟩,⟨(R Z1336 u94 94),Z5207,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2222,Z5994,Z2222,Z2222⟩,⟨(R u121 Z2940 121),Z7039,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4562 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1564,(R Z5407 u114 114),Z1564,Z1564⟩,⟨Z2365,Z6269,Z2365,Z2365⟩,⟨Z3257,Z7159,Z3257,Z3257⟩⟩,⟨⟨Z952,(R (R Z4938 u15 15) u79 79),Z952,Z952⟩,⟨(R u4 Z1838 4),(R Z5584 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2491,Z6526,Z2491,Z2491⟩,⟨Z3533,Z7384,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3786,(R Z7648 u94 94),(R u68 Z174 68)⟩,⟨Z1172,(R (R (R Z5048 u15 15) u79 79) u124 124),Z1172,Z1172⟩,⟨(R u56 Z2033 56),(R Z5796 u114 114),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u53 Z2759 53),(R Z6829 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4114 u15 15) u79 79),Z7837,(R u65 Z421 65)⟩,⟨Z1376,(R Z5270 u106 106),Z1376,Z1376⟩,⟨Z2254,(R Z6062 u94 94),Z2254,Z2254⟩,⟨(R u121 Z2979 121),Z7070,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4638 u124 124),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u96 Z1638 96),Z5457,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2404,Z6330,Z2404,Z2404⟩,⟨Z3317,Z7244,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4959 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1900 117),Z5679,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2579,Z6606,Z2579,Z2579⟩,⟨Z3583,(R Z7444 u94 94),Z3583,Z3583⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3593,(R Z7450 u94 94),(R u1 Z8 1)⟩,⟨(R u68 Z1004 68),(R (R Z4965 u15 15) u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1913 117),Z5685,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2623,Z6623,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z206 65),Z3799,Z7663,(R u65 Z206 65)⟩,⟨Z1180,(R (R Z5056 u15 15) u79 79),Z1180,Z1180⟩,⟨Z2052,(R Z5806 u114 114),Z2052,Z2052⟩,⟨(R u117 Z2787 117),(R Z6840 u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4142,Z7846,(R u65 Z430 65)⟩,⟨Z1391,(R Z5289 u124 124),Z1391,Z1391⟩,⟨Z2268,Z6086,Z2268,Z2268⟩,⟨(R u57 Z3002 57),Z7077,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4662 u124 124),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5468 u106 106),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2413,Z6354,Z2413,Z2413⟩,⟨Z3337,(R Z7252 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,Z7486,(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z4996 u15 15) u79 79) u114 114),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1957,(R Z5719 u114 114),Z1957,Z1957⟩,⟨(R u56 Z2667 56),Z6702,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R Z276 u78 78),Z3854,Z7725,(R Z276 u78 78)⟩,⟨(R u121 Z1265 121),Z5133,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),(R Z5835 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2847 117),Z6874,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z518 u15 15),Z4252,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1448,Z5355,Z1448,Z1448⟩,⟨Z2322,Z6150,Z2322,Z2322⟩,⟨Z3062,Z7103,Z3062,Z3062⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4732,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5496 u114 114) u124 124),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R Z2451 u79 79),Z6422,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3417,Z7303,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3712,Z7544,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1103,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1103,Z1103⟩,⟨Z1977,(R Z5753 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2725 53),(R Z6769 u94 94),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z3898 u15 15) u79 79),(R Z7751 u94 94),(R Z333 u79 79)⟩,⟨Z1308,(R Z5182 u114 114),Z1308,Z1308⟩,⟨Z2189,(R Z5872 u124 124),Z2189,Z2189⟩,⟨(R u57 Z2927 57),(R Z6995 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4410 u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u14 Z1506 14),(R Z5387 u124 124),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2354,Z6222,Z2354,Z2354⟩,⟨Z3183,(R Z7132 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R Z913 u114 114),(R (R Z4925 u15 15) u79 79),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1817,(R (R Z5548 u106 106) u124 124),Z1817,Z1817⟩,⟨(R u64 Z2470 64),Z6486,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3493,(R Z7358 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3741,Z7607,(R u68 Z163 68)⟩,⟨Z1141,(R (R Z5034 u15 15) u79 79),Z1141,Z1141⟩,⟨Z2020,(R (R Z5778 u106 106) u114 114),Z2020,Z2020⟩,⟨(R u117 Z2748 117),(R Z6796 u94 94),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4092 u15 15) u79 79),Z7818,(R u68 Z371 68)⟩,⟨Z1341,Z5220,Z1341,Z1341⟩,⟨Z2233,Z6014,Z2233,Z2233⟩,⟨Z2946,Z7048,Z2946,Z2946⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4586 u106 106),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1581 96),Z5417,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2377,Z6282,Z2377,Z2377⟩,⟨Z3263,Z7165,Z3263,Z3263⟩⟩,⟨⟨Z967,(R (R Z4945 u15 15) u79 79),Z967,Z967⟩,⟨(R u68 Z1857 68),(R Z5663 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2502,(R Z6554 u94 94),Z2502,Z2502⟩,⟨Z3543,Z7390,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3603,Z7469,(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R (R Z4970 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1928,Z5691,Z1928,Z1928⟩,⟨Z2645,Z6642,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z213 65),Z3806,(R Z7688 u94 94),(R u65 Z213 65)⟩,⟨(R Z1203 u32 32),Z5073,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2067,(R Z5815 u124 124),Z2067,Z2067⟩,⟨(R u56 (R u53 Z2807 53) 56),(R Z6845 u94 94),(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4166 u114 114),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1396,(R Z5310 u124 124),Z1396,Z1396⟩,⟨(R Z2290 u106 106),Z6106,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3012 57),Z7083,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z669 14),(R (R Z4682 u114 114) u124 124),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u1 Z1663 1),Z5474,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2428,Z6370,Z2428,Z2428⟩,⟨Z3352,Z7260,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,Z7508,(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z5001 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,Z5725,Z1965,Z1965⟩,⟨(R u56 Z2673 56),Z6737,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨Z281,Z3866,(R Z7735 u94 94),Z281⟩,⟨(R u121 Z1274 121),(R Z5145 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),(R Z5842 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u56 Z2869 56),Z6879,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R Z540 u79 79),Z4282,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1470,Z5362,Z1470,Z1470⟩,⟨Z2336,Z6170,Z2336,Z2336⟩,⟨(R u64 Z3071 64),Z7116,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4909 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R Z5506 u124 124),Z1782,Z1782⟩,⟨(R u64 Z2457 64),Z6438,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3424,Z7328,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3722,(R Z7578 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1115,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1115,Z1115⟩,⟨Z1995,(R Z5759 u106 106),Z1995,Z1995⟩,⟨(R u53 Z2735 53),Z6776,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4062 u15 15) u79 79),(R Z7756 u94 94),(R u4 Z340 4)⟩,⟨Z1313,(R Z5191 u124 124),Z1313,Z1313⟩,⟨Z2196,Z5966,Z2196,Z2196⟩,⟨(R u121 Z2932 121),Z7018,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4478,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u14 Z1510 14),(R Z5394 u124 124),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u14 Z2358 14),Z6242,(R u14 Z2358 14),(R u14 Z2358 14)⟩,⟨(R (R Z3208 u94 94) u128 128),Z7140,(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z917,(R (R Z4929 u15 15) u79 79),Z917,Z917⟩,⟨(R u4 Z1827 4),Z5558,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u64 Z2474 64),Z6502,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3501,Z7366,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3775,Z7625,(R u68 Z167 68)⟩,⟨Z1156,(R (R (R Z5039 u15 15) u79 79) u124 124),Z1156,Z1156⟩,⟨Z2025,(R (R Z5787 u106 106) u124 124),Z2025,Z2025⟩,⟨(R u117 Z2752 117),Z6813,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R (R Z4100 u15 15) u79 79) u114 114),Z7824,(R u68 Z378 68)⟩,⟨Z1349,Z5233,Z1349,Z1349⟩,⟨Z2239,Z6030,Z2239,Z2239⟩,⟨(R u57 Z2950 57),(R Z7058 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u14 Z653 14),(R Z4600 u114 114),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 Z1588 96),Z5446,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6302,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u64 (R u56 Z3269 56) 64),(R Z7217 u94 94),(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4951 u15 15) u79 79),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),(R Z5667 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2506 u128 128),Z6570,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3566,(R Z7401 u94 94),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7475,(R u65 Z20 65)⟩,⟨Z1023,(R (R Z4974 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1942,(R Z5697 u114 114),Z1942,Z1942⟩,⟨Z2649,Z6662,Z2649,Z2649⟩⟩,⟨⟨Z228,Z3830,(R Z7693 u94 94),Z228⟩,⟨(R u96 Z1216 96),Z5087,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2079 u120 120),Z5821,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u53 Z2818 53),Z6854,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4214 u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R Z1419 u32 32),(R Z5317 u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6122,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u121 Z3036 121),Z7087,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u14 Z675 14),(R Z4698 u124 124),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1706,Z5483,Z1706,Z1706⟩,⟨Z2433,Z6386,Z2433,Z2433⟩,⟨Z3359,Z7275,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3683,Z7516,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1087,(R (R Z5005 u15 15) u79 79),Z1087,Z1087⟩,⟨Z1969,Z5730,Z1969,Z1969⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),Z6744,(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩⟩,⟨⟨Z304,Z3875,(R Z7739 u94 94),Z304⟩,⟨(R u121 Z1280 121),Z5157,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2149,(R (R Z5854 u114 114) u124 124),Z2149,Z2149⟩,⟨(R u56 Z2878 56),Z6914,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z546,(R Z4302 u124 124),Z546,Z546⟩,⟨Z1485,(R Z5373 u106 106),Z1485,Z1485⟩,⟨Z2346,Z6186,Z2346,Z2346⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7122,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z877,(R (R Z4914 u15 15) u79 79),Z877,Z877⟩,⟨Z1790,(R Z5526 u114 114),Z1790,Z1790⟩,⟨(R u64 Z2462 64),(R Z6455 u94 94),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3430,Z7339,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3729,(R Z7588 u94 94),(R u4 Z154 4)⟩,⟨(R Z1124 u94 94),(R (R (R Z5023 u15 15) u79 79) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2007,(R (R Z5765 u106 106) u124 124),Z2007,Z2007⟩,⟨(R u117 Z2739 117),(R Z6783 u94 94),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4074 u15 15) u79 79),(R Z7761 u94 94),(R u4 Z347 4)⟩,⟨Z1330,(R Z5198 u106 106),Z1330,Z1330⟩,⟨Z2212,Z5982,Z2212,Z2212⟩,⟨(R u121 Z2937 121),Z7031,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4510,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u14 Z1520 14),Z5402,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2362,Z6258,Z2362,Z2362⟩,⟨Z3237,Z7148,Z3237,Z3237⟩⟩,⟨⟨Z940,(R (R Z4935 u15 15) u79 79),Z940,Z940⟩,⟨(R u4 Z1834 4),Z5567,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2485,Z6517,Z2485,Z2485⟩,⟨Z3527,Z7379,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3782,(R Z7645 u94 94),(R u68 Z171 68)⟩,⟨Z1163,(R (R (R (R Z5044 u15 15) u79 79) u114 114) u124 124),Z1163,Z1163⟩,⟨Z2029,(R Z5793 u124 124),Z2029,Z2029⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6824,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4110 u15 15) u79 79) u124 124),Z7833,(R u1 Z398 1)⟩,⟨Z1372,(R Z5258 u106 106),Z1372,Z1372⟩,⟨Z2243,Z6050,Z2243,Z2243⟩,⟨(R u57 Z2954 57),Z7065,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4613,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1597,(R Z5451 u124 124),Z1597,Z1597⟩,⟨Z2401,Z6318,Z2401,Z2401⟩,⟨(R u64 Z3276 64),(R Z7238 u94 94),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z5672,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6586,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3574,Z7430,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7480,(R u65 Z24 65)⟩,⟨(R u53 Z1043 53),(R (R Z4991 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1949,Z5707,Z1949,Z1949⟩,⟨Z2661,Z6678,Z2661,Z2661⟩⟩,⟨⟨Z251,Z3837,Z7700,Z251⟩,⟨Z1235,Z5101,Z1235,Z1235⟩,⟨Z2083,(R Z5826 u114 114),Z2083,Z2083⟩,⟨(R u117 Z2843 117),Z6869,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z493,(R Z4230 u114 114),Z493,Z493⟩,⟨(R u96 Z1431 96),Z5325,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2318,Z6134,Z2318,Z2318⟩,⟨(R u121 Z3040 121),Z7093,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u14 Z773 14),(R Z4722 u124 124),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1735,(R Z5488 u114 114),Z1735,Z1735⟩,⟨Z2441,Z6406,Z2441,Z2441⟩,⟨Z3386,Z7296,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3696,(R Z7526 u94 94),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1098,(R (R Z5010 u15 15) u79 79),Z1098,Z1098⟩,⟨Z1973,(R Z5742 u114 114),Z1973,Z1973⟩,⟨(R (R Z2717 u120 120) u124 124),Z6760,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩⟩,⟨⟨(R Z328 u79 79),Z3881,(R Z7746 u94 94),(R Z328 u79 79)⟩,⟨Z1299,(R Z5166 u114 114),Z1299,Z1299⟩,⟨Z2158,(R Z5862 u114 114),Z2158,Z2158⟩,⟨(R u57 Z2917 57),Z6939,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4366,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1497 u94 94),(R Z5380 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2350,Z6206,Z2350,Z2350⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7126,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z887,(R (R Z4920 u15 15) u79 79),Z887,Z887⟩,⟨Z1813,Z5535,Z1813,Z1813⟩,⟨(R u64 Z2466 64),Z6470,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3471,Z7349,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3735,Z7599,(R u4 Z158 4)⟩,⟨(R Z1128 u94 94),(R (R Z5029 u15 15) u79 79),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2011,(R Z5772 u106 106),Z2011,Z2011⟩,⟨(R u117 Z2743 117),Z6789,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4084 u15 15) u79 79) u106 106),Z7789,(R u68 Z361 68)⟩,⟨(R Z1337 u94 94),Z5210,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2223,Z5998,Z2223,Z2223⟩,⟨(R u121 Z2942 121),Z7040,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z599,(R Z4564 u106 106),Z599,Z599⟩,⟨Z1566,(R Z5409 u124 124),Z1566,Z1566⟩,⟨(R u14 Z2366 14),Z6270,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R Z3258 u128 128),Z7160,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z958,(R (R Z4940 u15 15) u79 79),Z958,Z958⟩,⟨(R u68 Z1848 68),(R Z5585 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2493,(R Z6534 u94 94),Z2493,Z2493⟩,⟨Z3534,Z7385,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3787,(R Z7649 u94 94),(R u1 Z176 1)⟩,⟨Z1176,(R (R Z5049 u15 15) u79 79),Z1176,Z1176⟩,⟨(R u56 Z2036 56),Z5801,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u53 Z2760 53),Z6830,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4116 u15 15) u79 79),Z7838,(R u65 Z422 65)⟩,⟨Z1377,(R (R Z5271 u106 106) u114 114),Z1377,Z1377⟩,⟨Z2264,Z6070,Z2264,Z2264⟩,⟨(R (R (R Z2998 u106 106) u114 114) u124 124),Z7071,(R (R (R Z2998 u106 106) u114 114) u124 124),(R (R (R Z2998 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u14 Z661 14),Z4646,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u96 Z1640 96),Z5462,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2406,Z6334,Z2406,Z2406⟩,⟨Z3319,Z7246,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4960 u15 15) u79 79) u114 114),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1903 117),Z5680,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2581,Z6610,Z2581,Z2581⟩,⟨Z3585,(R Z7446 u94 94),Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32645 ok32645)
