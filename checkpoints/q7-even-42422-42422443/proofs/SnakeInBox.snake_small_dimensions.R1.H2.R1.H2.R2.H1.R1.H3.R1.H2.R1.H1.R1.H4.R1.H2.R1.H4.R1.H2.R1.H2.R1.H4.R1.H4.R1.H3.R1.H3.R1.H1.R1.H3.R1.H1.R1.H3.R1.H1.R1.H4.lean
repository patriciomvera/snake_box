import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s28450 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 1117005965339246622) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 124809334865934) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484269) (lf 990900779739562006) (lf 16980484269) (lf 16980484269))) (node (node (lf 1006739467) (lf 102263507550266) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 11677630510) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308436063486623812) (lf 15235055652) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2040053) (lf 103365233573926) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 1026943869403299936) (lf 10403094675) (lf 10403094675)) (node (lf 1515673) (lf 138552290541646) (lf 1515673) (lf 1515673)) (node (lf 15101255887) (lf 990874390789013516) (lf 15101255887) (lf 15101255887)) (lf 3162371)) (node (node (lf 34636696870935) (lf 117653516222492) (lf 34636696870935) (lf 34636696870935)) (node (lf 98530627489893313900199942) (lf 9371981930616901648462) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 108861181181966) (lf 66528037642343) (lf 66528037642343)) (lf 3391803))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 1135030259721961502) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 1022401787874983958) (lf 14027448519) (lf 14027448519)) (node (lf 16175194287) (lf 91269800181786) (lf 16175194287) (lf 16175194287))) (node (node (lf 80999653353768227677749252) (lf 15301640199) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11216124826914660876304) (lf 8855464071760653877294) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441649815) (lf 1044959919931719728) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089207) (lf 103366441533496) (lf 2089207) (lf 2089207))) (node (node (lf 10256777027746147745798) (lf 113254932398108) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 104466222637210) (lf 139652339056726) (lf 104466222637210) (lf 104466222637210)) (node (lf 15101272273) (lf 96766418878476) (lf 15101272273) (lf 15101272273)) (lf 3260685)) (node (node (lf 15033704592) (lf 1135030259721961500) (lf 15033704592) (lf 15033704592)) (node (lf 5436416069) (lf 1144052852273938516) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 6936696429023057936404) (lf 136904835899593) (lf 136904835899593)) (lf 3440973))) (node (node (node (lf 188423) (lf 113258757996572) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 8264979109117012951084) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192783) (lf 1022418280818081818) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506789224625) (lf 127553684439066) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 783705509597364358) (lf 112159246417996) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16443220153) (lf 7600977394952135344186) (lf 16443220153) (lf 16443220153)) (node (lf 66526963769417) (lf 1022425979815510078) (lf 66526963769417) (lf 66526963769417)) (node (lf 136904835801273) (lf 990906280384790596) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416393367) (lf 1135002771930857500) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705567) (lf 136355548954736) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280644) (lf 7010438366023221690382) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244315)) (node (node (lf 8412490009117514285188) (lf 11543085086) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262142083443769540) (lf 9372081023002843512934) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 614443) (lf 108861583835156) (lf 614443) (lf 614443)) (lf 3424599))) (node (node (node (lf 1187975) (lf 125353386082334) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 1144008871808499756) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353737) (lf 1022425977802244128) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023669) (lf 990899680899006496) (lf 2023669) (lf 2023669))) (node (node (lf 9731956877) (lf 117656804573268) (lf 9731956877) (lf 9731956877)) (node (lf 16577405079) (lf 113263388508236) (lf 16577405079) (lf 16577405079)) (node (lf 1810643) (lf 1859804) (lf 1810643) (lf 1810643)) (lf 139104664395965)) (node (node (lf 33537319477275) (lf 927853678659469340) (lf 33537319477275) (lf 33537319477275)) (node (lf 55531042021443) (lf 8855446073854818779212) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563297027211302) (lf 7674566188674247294990) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3309863)) (node (node (lf 3288670245) (lf 15033171998) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 1022431474018287628) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 6493974572352735019030) (lf 7584194637) (lf 7584194637)) (lf 3506533)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 3959775243) (lf 123151745450014) (lf 3959775243) (lf 3959775243)) (node (lf 8707854109071898132620) (lf 1022405086275698708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523751535) (lf 118757322850326) (lf 8523751535) (lf 8523751535))) (node (node (lf 10403029131) (lf 13691314252) (lf 10403029131) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 131953073193006) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12544308436063486509076) (lf 1022425978204897318) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023543) (lf 101166881374256) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 1035953267547095140) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 15301640276) (lf 16711622825) (lf 16711622825)) (node (lf 2089175) (lf 7010456379322219577356) (lf 2089175) (lf 2089175)) (lf 3449251)) (node (node (lf 10551816850933027094542) (lf 131948912214044) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 127008023044291) (lf 1080987063388209236) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642341) (lf 14765113358) (lf 66528037642341) (lf 66528037642341)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 59926672416781) (lf 1135032458745249822) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448463) (lf 1022413882503069718) (lf 14027448463) (lf 14027448463)) (node (lf 17114718415) (lf 7010609509406131847194) (lf 17114718415) (lf 17114718415))) (node (node (lf 112711552835723) (lf 15436144742) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030833321) (lf 9372080992216517935150) (lf 132503030833321) (lf 132503030833321)) (node (lf 16577650839) (lf 1022435875017654328) (lf 16577650839) (lf 16577650839)) (node (lf 2039929) (lf 107764756545596) (lf 2039929) (lf 2039929))) (node (node (lf 1677910037) (lf 125351036698652) (lf 1677910037) (lf 1677910037)) (node (lf 33539064438813) (lf 136354475212896) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890961569) (lf 990896381021896716) (lf 123709890961569) (lf 123709890961569)) (lf 3244303)) (node (node (lf 3422855203) (lf 1135032458745249820) (lf 3422855203) (lf 3422855203)) (node (lf 7047094345) (lf 9150666042126304673878) (lf 7047094345) (lf 7047094345)) (node (lf 9150666052579048063144) (lf 990879888884105236) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457359))) (node (node (node (lf 1237127) (lf 125353386082332) (lf 1237127) (lf 1237127)) (node (lf 103915460010125) (lf 11543412780) (lf 103915460010125) (lf 103915460010125)) (node (lf 101553310987325458780586000) (lf 1022431474957811738) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919390896) (lf 7305703374689027883040) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 927837190347636870) (lf 1026932874287022156) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12684927125) (lf 8265069188806141919290) (lf 12684927125) (lf 12684927125)) (node (lf 103972048137830297449857048) (lf 1022435875957178438) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9187586568371679461560) (lf 14765572166) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563877013) (lf 1080966172666970140) (lf 14563877013) (lf 14563877013)) (node (lf 140200551866543) (lf 139654620758136) (lf 140200551866543) (lf 140200551866543)) (node (lf 130307766132901) (lf 82472901722126) (lf 130307766132901) (lf 130307766132901)) (lf 3178785)) (node (node (lf 10847144904496058220550) (lf 927837185984806942) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5167996939) (lf 1022398488668962828) (lf 5167996939) (lf 5167996939)) (node (lf 1941707) (lf 1044956069761974292) (lf 1941707) (lf 1941707)) (lf 3277145))) (node (node (node (lf 1187973) (lf 11543814188) (lf 1187973) (lf 1187973)) (node (lf 91277957943850287122169870) (lf 9150666019036560490540) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8855378520966094717072) (lf 1044959918857977888) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2023635) (lf 7969930276531855818784) (lf 2023635) (lf 2023635))) (node (node (lf 10805715085) (lf 136348368306260) (lf 10805715085) (lf 10805715085)) (node (lf 16577257623) (lf 125358016593996) (lf 16577257623) (lf 16577257623)) (node (lf 1728715) (lf 6493893502061884063756) (lf 1728715) (lf 1728715)) (lf 139104597278908)) (node (node (lf 18143888187405) (lf 1026932871938015260) (lf 18143888187405) (lf 18143888187405)) (node (lf 97926090784102505085681668) (lf 9150611993433217990732) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288199) (lf 90169483231246) (lf 135805324288199) (lf 135805324288199)) (lf 3457327)) (node (node (lf 7046832169) (lf 16643981342) (lf 7046832169) (lf 7046832169)) (node (lf 12249124496039062568972) (lf 15234859020) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7315693613) (lf 7231844335302459260950) (lf 7315693613) (lf 7315693613)) (lf 3457383)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 11611234443) (lf 138546787287070) (lf 11611234443) (lf 11611234443)) (node (lf 44535523106831) (lf 1022418280415428628) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449927759) (lf 6936696432321592819738) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476787339) (lf 688133) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 8412634127599762243630) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12618104419557713788950) (lf 1044959919260631078) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800679) (lf 990899681972748336) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182728842672787832836) (lf 1135033558995271782) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638710399003) (lf 16912449620) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332287299617) (lf 6493974566855176880140) (lf 53332287299617) (lf 53332287299617)) (lf 3211529)) (node (node (lf 53328528793617) (lf 1026938369496236060) (lf 53328528793617) (lf 53328528793617)) (node (lf 8486466154191170060422) (lf 1080989262411497556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 82473304375316) (lf 66527500738601) (lf 66527500738601)) (lf 3260741))) (node (node (node (lf 172037) (lf 3506559) (lf 172037) (lf 172037)) (node (lf 97318390292645) (lf 1144046255204073502) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1022435872735952918) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 990896381961420826) (lf 1974385) (lf 1974385))) (node (node (lf 918828891447050372) (lf 16643981317) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080961229026328720) (lf 117660227125306) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287348821) (lf 1022424880169648188) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496543863466033208) (lf 118759872987196) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214797333) (lf 11543085084) (lf 2214797333) (lf 2214797333)) (node (lf 12685107373) (lf 131956697071716) (lf 12685107373) (lf 12685107373)) (node (lf 827491) (lf 118756651761676) (lf 827491) (lf 827491)) (lf 3293461)) (node (node (lf 1351717) (lf 1135033558256893980) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 8486529217773582450784) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052578913616040) (lf 96766955749396) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375445))) (node (node (node (lf 204807) (lf 245765) (lf 204807) (lf 204807)) (node (lf 8707709976289488486564) (lf 131952938975276) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132505178595533) (lf 15234973722) (lf 132505178595533) (lf 132505178595533)) (node (lf 958563) (lf 101165807632416) (lf 958563) (lf 958563))) (node (node (lf 3288473615) (lf 1026933973664432206) (lf 3288473615) (lf 3288473615)) (node (lf 134153036562596) (lf 8412679170193105797178) (lf 134153036562596) (lf 134153036562596)) (node (lf 136904298930377) (lf 1022435876628267088) (lf 136904298930377) (lf 136904298930377)) (node (lf 1040507) (lf 127557308317776) (lf 1040507) (lf 1040507))) (node (node (lf 1269787) (lf 14362001436) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 9371873843126332932172) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 7231817309306648477710) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326241)) (node (node (lf 15503515811) (lf 12482723870) (lf 15503515811) (lf 15503515811)) (node (lf 1679563) (lf 1022407284762116108) (lf 1679563) (lf 1679563)) (node (lf 1958059) (lf 6493947550754970746902) (lf 1958059) (lf 1958059)) (lf 3440993))) (node (node (node (lf 1253521) (lf 11678048302) (lf 1253521) (lf 1253521)) (node (lf 105015240155303) (lf 7600896323561772761134) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839167571) (lf 1022418281489170468) (lf 5839167571) (lf 5839167571)) (node (lf 8389599349) (lf 1044956070567280672) (lf 8389599349) (lf 8389599349))) (node (node (lf 14027071633) (lf 138546787287047) (lf 14027071633) (lf 14027071633)) (node (lf 135252279607446) (lf 139651667968076) (lf 135252279607446) (lf 135252279607446)) (node (lf 15101305037) (lf 5682263784414951669772) (lf 15101305037) (lf 15101305037)) (lf 1720444884832141422)) (node (node (lf 10478020865789331144716) (lf 1144026463994478620) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 125907840311491) (lf 9372026965513663807564) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 101164599672846) (lf 135805189808295) (lf 135805189808295)) (lf 3195187)) (node (node (lf 12416524455) (lf 963882476215304222) (lf 12416524455) (lf 12416524455)) (node (lf 121509793849485) (lf 1022405085873045518) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177957) (lf 87970996813846) (lf 16175177957) (lf 16175177957)) (lf 3359083)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 12550758563) (lf 1135024762163740702) (lf 12550758563) (lf 12550758563)) (node (lf 12322920481182758551566) (lf 1022435872601735188) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449731119) (lf 7969714100451206758426) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 15033475168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695688749) (lf 9371873826633658515502) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311441748119) (lf 1022425978875985968) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 990910677089189936) (lf 16712130791) (lf 16712130791))) (node (node (lf 83572884127876) (lf 1135043454465704056) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559963) (lf 126458199326806) (lf 105016045559963) (lf 105016045559963)) (node (lf 1585320401054597152) (lf 7674566187574735667212) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326217)) (node (node (lf 10625756950164750401552) (lf 1135024762163740700) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 4899528773) (lf 1135033558256894036) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 7674539170375017906196) (lf 136904835916005) (lf 136904835916005)) (lf 3260743))) (node (node (node (lf 1220741) (lf 1089564) (lf 1220741) (lf 1220741)) (node (lf 95119232770189) (lf 95669054717996) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1022405086678351898) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510795824) (lf 114359544709146) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 43433863667727) (lf 16912449543) (lf 43433863667727) (lf 43433863667727)) (node (lf 3959840787) (lf 131953878499386) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769431) (lf 1044959920737026108) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775325369) (lf 118760007204926) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972959257) (lf 1026915279751708700) (lf 5972959257) (lf 5972959257)) (node (lf 138551150198956) (lf 131956831289446) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859779) (lf 81373390077966) (lf 1859779) (lf 1859779)) (lf 3277079)) (node (node (lf 11611185315) (lf 1144046255204073500) (lf 11611185315) (lf 11611185315)) (node (lf 15638012101) (lf 9298240000213807661152) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 103364025614356) (lf 892971) (lf 892971)) (lf 3490133))) (node (node (node (lf 598033) (lf 112159246352414) (lf 598033) (lf 598033)) (node (lf 8707709976289488437388) (lf 9150503889449974857772) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 1022418281220735008) (lf 123709085556937) (lf 123709085556937)) (node (lf 974899) (lf 7969849211738563002400) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 1135020364721520718) (lf 5435957261) (lf 5435957261)) (node (lf 12819308711) (lf 8855464078357723643962) (lf 12819308711) (lf 12819308711)) (node (lf 1117015867454570648) (lf 124809335472216) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 1711436586065756220)) (node (node (lf 12550627467) (lf 16107044892) (lf 12550627467) (lf 12550627467)) (node (lf 13624729795) (lf 8486466156383682871372) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 84671925010446) (lf 1892455) (lf 1892455)) (lf 3162407)) (node (node (lf 2751782949) (lf 13690830878) (lf 2751782949) (lf 2751782949)) (node (lf 13893197963) (lf 1022420478901846028) (lf 13893197963) (lf 13893197963)) (node (lf 1071986468854513834) (lf 7674539171474529533974) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3375461))) (node (node (node (lf 1646745) (lf 1026916379263352839) (lf 1646745) (lf 1646745)) (node (lf 131404458762415) (lf 8486340039101441851438) (lf 131404458762415) (lf 131404458762415)) (node (lf 1728707) (lf 1022431475628900388) (lf 1728707) (lf 1728707)) (node (lf 8389566549) (lf 103365099356196) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812111379) (lf 1035945571099918422) (lf 1812111379) (lf 1812111379)) (node (lf 171531867463704) (lf 125358150811726) (lf 171531867463704) (lf 171531867463704)) (node (lf 138553499295948) (lf 7010429357724455305228) (lf 138553499295948) (lf 138553499295948)) (lf 14093884496544902529086)) (node (node (lf 18144022421519) (lf 1026933971449659420) (lf 18144022421519) (lf 18144022421519)) (node (lf 1026932878448541828) (lf 8412724217184495861838) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 7969876223440722624526) (lf 1908841) (lf 1908841)) (lf 3277113)) (node (node (lf 15637749925) (lf 1144026463994478622) (lf 15637749925) (lf 15637749925)) (node (lf 121510062301325) (lf 1022421578547707918) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484325) (lf 7969849206241004863510) (lf 16980484325) (lf 16980484325)) (lf 3285391))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 3154485291) (lf 1135020364117164062) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898132676) (lf 1044959917650018318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906480301) (lf 108861718052886) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812045835) (lf 1008908580172857402) (lf 1812045835) (lf 1812045835)) (node (lf 131404458746023) (lf 117659421818926) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544308436063486623764) (lf 1022413883576811558) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16980549861) (lf 108862791794726) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161191059) (lf 1035951068658057312) (lf 14161191059) (lf 14161191059)) (node (lf 2039993) (lf 139651802185806) (lf 2039993) (lf 2039993)) (node (lf 17114603735) (lf 82472767504396) (lf 17114603735) (lf 17114603735)) (lf 3195139)) (node (node (lf 34636696870927) (lf 123151745450012) (lf 34636696870927) (lf 34636696870927)) (node (lf 98531217785703672605851654) (lf 9372026966613175435342) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 990906276760911886) (lf 62129454243913) (lf 62129454243913)) (lf 3473723))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 1144037459110920222) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967751) (lf 1022405086409916438) (lf 131405666967751) (lf 131405666967751)) (node (lf 17114718439) (lf 990888685379911706) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000833945388945089052676) (lf 15301927012) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030849709) (lf 9372026949020989390894) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134423) (lf 15235153968) (lf 14430134423) (lf 14430134423)) (node (lf 16577781975) (lf 14765457464) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642899) (lf 5637390364) (lf 14429642899) (lf 14429642899)) (node (lf 103366643761306) (lf 125359358771296) (lf 103366643761306) (lf 103366643761306)) (node (lf 15101272225) (lf 101164465455116) (lf 15101272225) (lf 15101272225)) (lf 3326221)) (node (node (lf 123156108083344) (lf 1035953265466703900) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973286981) (lf 8486529212276024311894) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803273) (lf 7010483405318030360596) (lf 136905372803273) (lf 136905372803273)) (lf 3457357))) (node (node (node (lf 319495) (lf 5637373957) (lf 319495) (lf 319495)) (node (lf 103915728511117) (lf 8412553061706957799468) (lf 103915728511117) (lf 103915728511117)) (node (lf 62128917192781) (lf 1022420479841370138) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587536) (lf 7231862355198526914592) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 927820697673220230) (lf 963882479503720524) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12416491669) (lf 8265060181606887161914) (lf 12416491669) (lf 12416491669)) (node (lf 103971162662587912732344344) (lf 1044959920871243838) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121531563521933528) (lf 14765555780) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14563877015) (lf 12482723868) (lf 14563877015) (lf 14563877015)) (node (lf 69823216607263) (lf 138554572243056) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076773038304280612) (lf 7231799294908138962958) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522845)) (node (node (lf 1368103) (lf 1080958476085461022) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 9372081028500401651824) (lf 1663051) (lf 1663051)) (node (lf 109412288176133264657432618) (lf 990906277163565076) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3473751))) (node (node (node (lf 1253511) (lf 138547391594526) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 9371909854331165917228) (lf 34637904994319) (lf 34637904994319)) (node (lf 132506252353681) (lf 1022431475360464928) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007267) (lf 107762877497376) (lf 2007267) (lf 2007267))) (node (node (lf 10805715087) (lf 123154362794068) (lf 10805715087) (lf 10805715087)) (node (lf 12819161239) (lf 13690896460) (lf 12819161239) (lf 12819161239)) (node (lf 1810635) (lf 15571116136) (lf 1810635) (lf 1810635)) (lf 139104127525053)) (node (node (lf 15944730714125) (lf 112155823800348) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 9371954907919625748556) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726957799) (lf 7969714093854136991758) (lf 135805726957799) (lf 135805726957799)) (lf 3375405)) (node (node (lf 3825541157) (lf 15301640222) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386436) (lf 1022435872064864268) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584194605) (lf 6789122477532624715798) (lf 7584194605) (lf 7584194605)) (lf 3359079)))) (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 11745468587) (lf 126450682986526) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 1022407285298987028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 14765178902) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476770955) (lf 13825064965) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 136351119769646) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 1022431475763118118) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 103365904662576) (lf 8523817079) (lf 8523817079))) (node (node (lf 945840594210685075) (lf 1117018059967332359) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16711622809) (lf 15435874388) (lf 16711622809) (lf 16711622809)) (node (lf 2089167) (lf 7674539165976971395084) (lf 2089167) (lf 2089167)) (lf 3514795)) (node (node (lf 10551816850382935736334) (lf 136347495596060) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 127008023109831) (lf 1135030259721961556) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454227529) (lf 127552879132686) (lf 62129454227529) (lf 62129454227529)) (lf 3178821))) (node (node (node (lf 1597603) (lf 3408255) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 1080990361923141662) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967695) (lf 1022420479572934678) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718383) (lf 990895282449776666) (lf 17114718383) (lf 17114718383))) (node (node (lf 774698310208405636) (lf 16107044869) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030833297) (lf 112162668904506) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804116066455) (lf 124809335210040) (lf 135804116066455) (lf 135804116066455)) (node (lf 66527500640313) (lf 108864268189756) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214797335) (lf 131948911771676) (lf 2214797335) (lf 2214797335)) (node (lf 68723570860077) (lf 138553498501216) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890896033) (lf 108861046964236) (lf 123709890896033) (lf 123709890896033)) (lf 3260687)) (node (node (lf 11208532131) (lf 1144039658134208540) (lf 11208532131) (lf 11208532131)) (node (lf 7047159881) (lf 9372026971011221946454) (lf 7047159881) (lf 7047159881)) (node (lf 8855486620552901755048) (lf 87970862596116) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490127))) (node (node (node (lf 1368199) (lf 136347495137287) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 117659287601196) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461298454544) (lf 1022435873004388378) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1085498367650955440) (lf 7674638256163890004000) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1187857) (lf 1035940073407561804) (lf 1187857) (lf 1187857)) (node (lf 16443220133) (lf 8412643141396086767674) (lf 16443220133) (lf 16443220133)) (node (lf 136904298930391) (lf 124809335324742) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531562716496056) (lf 127556637229126) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12416458905) (lf 13690830876) (lf 12416458905) (lf 12416458905)) (node (lf 17114325167) (lf 139654889193596) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644037) (lf 5903651735997144842254) (lf 134705812644037) (lf 134705812644037)) (lf 3211553)) (node (node (lf 10847144907794660253702) (lf 95663149137950) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5302214667) (lf 1022399588180606988) (lf 5302214667) (lf 5302214667)) (node (lf 1941675) (lf 14765162516) (lf 1941675) (lf 1941675)) (lf 3318163))) (node (node (node (lf 1253509) (lf 1026915281966759980) (lf 1253509) (lf 1253509)) (node (lf 91277957943849737030778894) (lf 9372062976718496792620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855446076609906966672) (lf 15235022880) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1859795) (lf 990906277968871456) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 136347495596039) (lf 11879456909) (lf 11879456909)) (node (lf 104465954029718) (lf 131955086458956) (lf 104465954029718) (lf 104465954029718)) (node (lf 1728667) (lf 7674485122781442850828) (lf 1728667) (lf 1728667)) (lf 139104060407996)) (node (node (lf 33537319477269) (lf 1080976068271767580) (lf 33537319477269) (lf 33537319477269)) (node (lf 97926681079912863791333380) (lf 9371972922318135263308) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 91268994875406) (lf 135805324288167) (lf 135805324288167)) (lf 3211569)) (node (node (lf 7046897705) (lf 16912449566) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531337228) (lf 1022398488803180558) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8389501005) (lf 7674566193072293806102) (lf 8389501005) (lf 8389501005)) (lf 3506535)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 139646433132574) (lf 11745452195) (lf 11745452195)) (node (lf 43435743043599) (lf 1022420479438716948) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449927727) (lf 7010483408616565243930) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624270987) (lf 1089620) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 9371864819434403758126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511405016791359471638) (lf 15235072038) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800663) (lf 107763951239216) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980732527781374738436) (lf 1144040757645852679) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 94905178124558541550665770) (lf 17046683732) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520556769360) (lf 6936696424625011425292) (lf 193520556769360) (lf 193520556769360)) (lf 3227913)) (node (node (lf 10625473221738958618640) (lf 1035945568885194780) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8486466157489772093574) (lf 1117018059967332436) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807456308923179341512744) (lf 5903651739295679725588) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342661))) (node (node (node (lf 303109) (lf 3539327) (lf 303109) (lf 303109)) (node (lf 103915728511147) (lf 1135043453861691422) (lf 103915728511147) (lf 103915728511147)) (node (lf 13893165199) (lf 124809334931478) (lf 13893165199) (lf 13893165199)) (node (lf 62129454063665) (lf 104463939911706) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 918828891648401540) (lf 16644087928) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080961229026295952) (lf 123157785346106) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106603593) (lf 1022431477239513148) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872496542763149099064) (lf 14765490236) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 3825410069) (lf 918828887084204060) (lf 3825410069) (lf 3825410069)) (node (lf 16980091067) (lf 136354743648356) (lf 16980091067) (lf 16980091067)) (node (lf 843875) (lf 14765096972) (lf 843875) (lf 843875)) (lf 3162391)) (node (node (lf 10773096719422698307588) (lf 1144040757645852700) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15638012103) (lf 8855464099248444571744) (lf 15638012103) (lf 15638012103)) (node (lf 909421) (lf 101165002326036) (lf 909421) (lf 909421)) (lf 3391829))) (node (node (node (lf 335879) (lf 1089566) (lf 335879) (lf 335879)) (node (lf 8707655931444491223180) (lf 136350985551916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858316945) (lf 1022407286104293408) (lf 114912858316945) (lf 114912858316945)) (node (lf 958515) (lf 7010609512704666730528) (lf 958515) (lf 958515))) (node (node (lf 5435957263) (lf 1026933973798649934) (lf 5435957263) (lf 5435957263)) (node (lf 134153036562580) (lf 9298122885732774887482) (lf 134153036562580) (lf 134153036562580)) (node (lf 136904298930329) (lf 124809335406672) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007675) (lf 14765719640) (lf 1007675) (lf 1007675))) (node (node (lf 32437673631771) (lf 15033171996) (lf 32437673631771) (lf 32437673631771)) (node (lf 13356277955) (lf 1008918473160163404) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 7674539167076483022862) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3178789)) (node (node (lf 15503581351) (lf 927843783054671902) (lf 15503581351) (lf 15503581351)) (node (lf 13758980235) (lf 1022408384273760268) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 6936669408524805292054) (lf 1859787) (lf 1859787)) (lf 3473761))) (node (node (node (lf 1384593) (lf 927837189810274350) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 837765193840148526) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761491) (lf 1022420480512458788) (lf 1761491) (lf 1761491)) (node (lf 8121131109) (lf 14765260832) (lf 8121131109) (lf 8121131109))) (node (node (lf 14027202705) (lf 138547525812308) (lf 14027202705) (lf 14027202705)) (node (lf 135252682260630) (lf 13825114190) (lf 135252682260630) (lf 135252682260630)) (node (lf 16980386013) (lf 5903624713299868942348) (lf 16980386013) (lf 16980386013)) (lf 14093884496544902529086)) (node (node (lf 18144022454295) (lf 113255335444508) (lf 18144022454295) (lf 18144022454295)) (node (lf 918844288368394372) (lf 9372081008709192351820) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394310) (lf 103363622961166) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178809)) (node (node (lf 15637749927) (lf 1008918473160097822) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301381) (lf 1022407284896333838) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980517101) (lf 96767089967126) (lf 16980517101) (lf 16980517101)) (lf 3391851)))) (node (node (node (node (lf 1138823) (lf 3375485) (lf 1138823) (lf 1138823)) (node (lf 12550758539) (lf 1144031961552699422) (lf 12550758539) (lf 12550758539)) (node (lf 12322920480632667160590) (lf 124809334915092) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194343) (lf 990879889286758426) (lf 16175194343) (lf 16175194343))) (node (node (lf 1155085) (lf 15033491552) (lf 1155085) (lf 1155085)) (node (lf 62125695672361) (lf 1135002771931168814) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564384967) (lf 1022431476434206768) (lf 14564384967) (lf 14564384967)) (node (lf 16712130775) (lf 118759067680816) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 1144050653250650119) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 131955757547606) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101305049) (lf 990879888347234316) (lf 15101305049) (lf 15101305049)) (lf 3178765)) (node (node (lf 10805772432) (lf 1144031961552699420) (lf 10805772432) (lf 10805772432)) (node (lf 5436416071) (lf 1117024657037197396) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803303) (lf 990876590349172756) (lf 136905372803303) (lf 136905372803303)) (lf 3293511))) (node (node (node (lf 1351813) (lf 229383) (lf 1351813) (lf 1351813)) (node (lf 103915460059277) (lf 8412499018511429255212) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412365) (lf 1022407285701640218) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192074417) (lf 118757591285786) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 81604190059559036492267526) (lf 17046741118) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1378133375235407890) (lf 136351925076026) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 66526963769429) (lf 12617277500) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641238745) (lf 14765506622) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5973155865) (lf 1080958476085461020) (lf 5973155865) (lf 5973155865)) (node (lf 1564735) (lf 136354877866086) (lf 1564735) (lf 1564735)) (node (lf 1859747) (lf 5682272792713718054926) (lf 1859747) (lf 1859747)) (lf 3293463)) (node (node (lf 15369281699) (lf 1135043453861691420) (lf 15369281699) (lf 15369281699)) (node (lf 14564335817) (lf 9372026976508780085344) (lf 14564335817) (lf 14564335817)) (node (lf 909411) (lf 990896381558767636) (lf 909411) (lf 909411)) (lf 3539285))) (node (node (node (lf 335897) (lf 113258757996574) (lf 335897) (lf 335897)) (node (lf 1433647) (lf 9371864818334892130348) (lf 1433647) (lf 1433647)) (node (lf 132506252353741) (lf 1022420480244023328) (lf 132506252353741) (lf 132506252353741)) (node (lf 811059) (lf 990896382364074016) (lf 811059) (lf 811059))) (node (node (lf 3288604689) (lf 1135020364855738446) (lf 3288604689) (lf 3288604689)) (node (lf 12819308695) (lf 9298239979323086733370) (lf 12819308695) (lf 12819308695)) (node (lf 1117012018962432152) (lf 1044959922616074328) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 1711436586065690684)) (node (node (lf 102264984453258) (lf 16643981340) (lf 102264984453258) (lf 102264984453258)) (node (lf 14161600707) (lf 8855401037858544992332) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 6493974567954688507918) (lf 57731273252903) (lf 57731273252903)) (lf 3211559)) (node (node (lf 3288670247) (lf 13825064990) (lf 3288670247) (lf 3288670247)) (node (lf 1663171) (lf 1022421578413490188) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 7969687076654419230742) (lf 1941613) (lf 1941613)) (lf 3391845))) (node (node (node (lf 1646761) (lf 1116988373152940039) (lf 1646761) (lf 1646761)) (node (lf 131403519221903) (lf 9297996778346138517550) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728659) (lf 1022435873675477028) (lf 1728659) (lf 1728659)) (node (lf 7852564565) (lf 14765293604) (lf 7852564565) (lf 7852564565))) (node (node (lf 3422724115) (lf 1135024762768031830) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058262794264) (lf 126457662455886) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1843415) (lf 7674512144379207122956) (lf 1843415) (lf 1843415)) (lf 17114783983)) (node (node (lf 34636831121431) (lf 1080977167783411740) (lf 34636831121431) (lf 34636831121431)) (node (lf 1026932878649892996) (lf 8855446074954330406990) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243941) (lf 990899679691046926) (lf 62129454243941) (lf 62129454243941)) (lf 3309881)) (node (node (lf 12416589993) (lf 113255335444510) (lf 12416589993) (lf 12416589993)) (node (lf 130306155323533) (lf 1022425976594284558) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 990896381692985366) (lf 15906676941) (lf 15906676941)) (lf 3375473))))) (node (node (node (node (node (lf 155655) (lf 3359091) (lf 155655) (lf 155655)) (node (lf 3959791659) (lf 1144027563506122782) (lf 3959791659) (lf 3959791659)) (node (lf 8117504253868195217548) (lf 15234875406) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1957999) (lf 990906277297782806) (lf 1957999) (lf 1957999))) (node (node (lf 1812062219) (lf 13690830853) (lf 1812062219) (lf 1812062219)) (node (lf 131403384938639) (lf 123156980039726) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974708232082422267924) (lf 1022418281623388198) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2072821) (lf 14765309990) (lf 2072821) (lf 2072821))) (node (node (lf 10403111059) (lf 1080987064931844192) (lf 10403111059) (lf 10403111059)) (node (lf 16711622825) (lf 14362001492) (lf 16711622825) (lf 16711622825)) (node (lf 17114603727) (lf 5903651734897633214476) (lf 17114603727) (lf 17114603727)) (lf 3326211)) (node (node (lf 34636696838159) (lf 125351037141020) (lf 34636696838159) (lf 34636696838159)) (node (lf 98531217821732469624815622) (lf 9298276019115222040654) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755017) (lf 114358739402766) (lf 66527500755017) (lf 66527500755017)) (lf 3522875))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 1080989262411497502) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858267791) (lf 1022407285433204758) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040911055) (lf 96767358402586) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017446539126980612) (lf 15435874309) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030849705) (lf 9298276001523035996206) (lf 132503030849705) (lf 132503030849705)) (node (lf 118211661586583) (lf 1022425979412856888) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023655) (lf 990896384243122236) (lf 2023655) (lf 2023655))) (node (node (lf 963853893275631750) (lf 117653515780124) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 104466155389082) (lf 126458870415456) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101206689) (lf 990895281510252556) (lf 15101206689) (lf 15101206689)) (lf 3162383)) (node (node (lf 123156108083344) (lf 1080989262411497500) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047028805) (lf 9298194958719975735382) (lf 7047028805) (lf 7047028805)) (node (lf 136905372803241) (lf 7674566191972782178324) (lf 136905372803241) (lf 136905372803241)) (lf 3490125))) (node (node (node (lf 581639) (lf 5637373959) (lf 581639) (lf 581639)) (node (lf 130304812916909) (lf 112161729380396) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843418129) (lf 1022421579353014298) (lf 62127843418129) (lf 62127843418129)) (node (lf 1085498367919587504) (lf 91270202834976) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7600842263877932630150) (lf 1008918475777507404) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443187365) (lf 8412634134196832010298) (lf 16443187365) (lf 16443187365)) (node (lf 103972048106303450790821912) (lf 15235317828) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1121531563521933496) (lf 114362497499206) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805780629) (lf 102260219002908) (lf 10805780629) (lf 10805780629)) (node (lf 12819325103) (lf 139654083887216) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 7305586271203111387150) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3359007)) (node (node (lf 10846892702916925472774) (lf 1116987273641295902) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5302231115) (lf 9372081032898448162936) (lf 5302231115) (lf 5302231115)) (node (lf 1958125) (lf 114359142055956) (lf 1958125) (lf 1958125)) (lf 3178841))) (node (node (node (lf 1384583) (lf 139647037456414) (lf 1384583) (lf 1384583)) (node (lf 34637770711055) (lf 9298167914032467279916) (lf 34637770711055) (lf 34637770711055)) (node (lf 8855446076609906966728) (lf 1022435873407041568) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2007251) (lf 990900780410650656) (lf 2007251) (lf 2007251))) (node (node (lf 11879456911) (lf 125353251864660) (lf 11879456911) (lf 11879456911)) (node (lf 16577454247) (lf 117661435084876) (lf 16577454247) (lf 16577454247)) (node (lf 1810587) (lf 5682236762817187397644) (lf 1810587) (lf 1810587)) (lf 139104597410012)) (node (node (lf 33537051025429) (lf 963882476215304220) (lf 33537051025429) (lf 33537051025429)) (node (lf 55531042054213) (lf 8486529206778466173004) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 990879888481452046) (lf 131407277777095) (lf 131407277777095)) (lf 3440941)) (node (node (lf 7046766629) (lf 15435874334) (lf 7046766629) (lf 7046766629)) (node (lf 12248998395249496195084) (lf 124809334849548) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8389501029) (lf 6936696430122569564182) (lf 8389501029) (lf 8389501029)) (lf 3408231)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 131948912214046) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898083468) (lf 1022408384810631188) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 127553416003606) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624254603) (lf 13825515598) (lf 13624254603) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 138550143057966) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 1022435873809694758) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 7969849220534656024624) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 1135032459349426276) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 16107044948) (lf 1531963) (lf 1531963)) (node (lf 139653010866382) (lf 990876589812301836) (lf 139653010866382) (lf 139653010866382)) (lf 3383707)) (node (node (lf 1318945) (lf 138546787287068) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 1144037459110920276) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454227497) (lf 5903633724897170210836) (lf 62129454227497) (lf 62129454227497)) (lf 3195205))) (node (node (node (lf 7158066364012550996100) (lf 3441023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307651596) (lf 1135033558256893982) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893198023) (lf 1022425977131155478) (lf 13893198023) (lf 13893198023)) (node (lf 16040714415) (lf 103364428267546) (lf 16040714415) (lf 16040714415))) (node (node (lf 918813498284261508) (lf 16107217008) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 797232803100295312) (lf 113262180548666) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9076770979996205891734) (lf 1044959920468590648) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496543863466164312) (lf 114361826410556) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825410071) (lf 136347495153692) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860061) (lf 139653010145376) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709622460577) (lf 114358605185036) (lf 123709622460577) (lf 123709622460577)) (lf 3195157)) (node (node (lf 11476967587) (lf 1080990361923141660) (lf 11476967587) (lf 11476967587)) (node (lf 13490512069) (lf 9298276023513268551766) (lf 13490512069) (lf 13490512069)) (node (lf 9150634525732254580904) (lf 91269397528596) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244369))) (node (node (node (lf 1630343) (lf 138547391594524) (lf 1630343) (lf 1630343)) (node (lf 130304812884109) (lf 123156845821996) (lf 130304812884109) (lf 130304812884109)) (node (lf 101553901350691461164236816) (lf 124809334964250) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085497268139327664) (lf 990888685782564896) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1140973581) (lf 1035940073541779532) (lf 1140973581) (lf 1140973581)) (node (lf 16443023509) (lf 9371873833230728282170) (lf 16443023509) (lf 16443023509)) (node (lf 136903762043081) (lf 1044959921408114758) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121530463204868280) (lf 118761215164496) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 14563942553) (lf 13825064988) (lf 14563942553) (lf 14563942553)) (node (lf 139650796044462) (lf 8412643151291691417676) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108474179749) (lf 6493947546356924235790) (lf 128108474179749) (lf 128108474179749)) (lf 3244321)) (node (node (lf 11745419427) (lf 1008901980485435422) (lf 11745419427) (lf 11745419427)) (node (lf 13893214411) (lf 1022401787203895308) (lf 13893214411) (lf 13893214411)) (node (lf 1958115) (lf 127553281785876) (lf 1958115) (lf 1958115)) (lf 3375457))) (node (node (node (lf 1384581) (lf 1135001673023848492) (lf 1384581) (lf 1384581)) (node (lf 105015240155307) (lf 9372080991117006307372) (lf 105015240155307) (lf 105015240155307)) (node (lf 8855446076609906933904) (lf 1022408385884373028) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 135256306630866) (lf 114359947362336) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 14026940557) (lf 138546787287045) (lf 14026940557) (lf 14026940557)) (node (lf 135252682408102) (lf 136353133035596) (lf 135252682408102) (lf 135252682408102)) (node (lf 1663131) (lf 990869992742436876) (lf 1663131) (lf 1663131)) (lf 1139544861982818492)) (node (node (lf 33537319477261) (lf 1117004865827602460) (lf 33537319477261) (lf 33537319477261)) (node (lf 97926681115941660810297348) (lf 9150621000632472748108) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 7674638246268285353998) (lf 128108608413863) (lf 128108608413863)) (lf 3244337)) (node (node (lf 11342766245) (lf 17046683678) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301387) (lf 1022399588314824718) (lf 121510062301387) (lf 121510062301387)) (node (lf 8389500973) (lf 7969714098252183502870) (lf 8389500973) (lf 8389500973)) (lf 3309929)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 12550791339) (lf 1080981565829988382) (lf 12550791339) (lf 12550791339)) (node (lf 61028197523471) (lf 1022425976996937748) (lf 61028197523471) (lf 61028197523471)) (node (lf 8523735119) (lf 7231844337501482516506) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476885643) (lf 1106004) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 8265069182209072152622) (lf 1450033) (lf 1450033)) (node (lf 12618104419007622332438) (lf 1022418282294476848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 7986798679) (lf 108863462883376) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981044251920580612) (lf 1135039056419192944) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 123159664394326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556769312) (lf 7010483400919983849484) (lf 193520556769312) (lf 193520556769312)) (lf 3260681)) (node (node (lf 87046200935750735069642768) (lf 1080981565829988380) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486466157489704943750) (lf 1080990361923141716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205353373736) (lf 6936669407425293664276) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3162439))) (node (node (node (lf 565253) (lf 1105925) (lf 565253) (lf 565253)) (node (lf 97318390292621) (lf 1144050653250650142) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714383) (lf 1044959918186889238) (lf 16040714383) (lf 16040714383)) (node (lf 13577312605488510992464) (lf 108861986488346) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 16912449541) (lf 1171471) (lf 1171471)) (node (lf 1080961228892078224) (lf 125356808634426) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526426882133) (lf 1022435875286089788) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456473) (lf 127555966140476) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893717) (lf 94563637493788) (lf 5972893717) (lf 5972893717)) (node (lf 139100906021037) (lf 138553766936676) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876195) (lf 127552744914956) (lf 1876195) (lf 1876195)) (lf 3211543)) (node (node (lf 88255274378863047984037892) (lf 1117024657037197340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399365) (lf 9298185957018279116896) (lf 14027399365) (lf 14027399365)) (node (lf 893027) (lf 7010609506107596963860) (lf 893027) (lf 893027)) (lf 3424597))) (node (node (node (lf 204817) (lf 245767) (lf 204817) (lf 204817)) (node (lf 8707709976289488486540) (lf 138550008840236) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353743) (lf 1022408385615937568) (lf 132506252353743) (lf 132506252353743)) (node (lf 974947) (lf 990895282852429856) (lf 974947) (lf 974947))) (node (node (lf 2214731789) (lf 1035941172919189582) (lf 2214731789) (lf 2214731789)) (node (lf 134152767963284) (lf 9298167921729048674362) (lf 134152767963284) (lf 134152767963284)) (node (lf 1117015867454570696) (lf 1044959922079203408) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1711436586065756268) (lf 127557845188696) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10404098780955983101962) (lf 15301640220) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624713411) (lf 1135019264605585484) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 7969687072256372719630) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3195173)) (node (node (lf 8486285992611741450374) (lf 1026922976333217822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 1022413881831981068) (lf 13893198019) (lf 13893198019)) (node (lf 1859755) (lf 7010456384819777716246) (lf 1859755) (lf 1859755)) (lf 3490145))) (node (node (node (lf 1646737) (lf 95666437783598) (lf 1646737) (lf 1646737)) (node (lf 131403519221927) (lf 7896044228741662457902) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134467) (lf 1022421580024102948) (lf 14430134467) (lf 14430134467)) (node (lf 8121131093) (lf 127554087092256) (lf 8121131093) (lf 8121131093))) (node (node (lf 1204243) (lf 1026938371710943318) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 117661569302606) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 6051198665889813790732) (lf 16980353229) (lf 16980353229)) (lf 1720444884832141374)) (node (node (lf 18144022454287) (lf 963883575726948380) (lf 18144022454287) (lf 18144022454287)) (node (lf 8412634141899923931268) (lf 1135020364117213262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394278) (lf 990896381156114446) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211577)) (node (node (lf 11879653541) (lf 1080976068271767582) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 1022408384407977998) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175177933) (lf 7010609507207108591638) (lf 16175177933) (lf 16175177933)) (lf 3457387)))) (node (node (node (node (lf 1204359) (lf 3391869) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 1026943867054456862) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448523) (lf 1044959918052671508) (lf 14027448523) (lf 14027448523)) (node (lf 17114734831) (lf 87971265249306) (lf 17114734831) (lf 17114734831))) (node (node (lf 42333143965709) (lf 15301640197) (lf 42333143965709) (lf 42333143965709)) (node (lf 11215841098488869093392) (lf 1144009971320127534) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577667287) (lf 1022435874480783408) (lf 16577667287) (lf 16577667287)) (node (lf 2040055) (lf 14765391920) (lf 2040055) (lf 2040055))) (node (node (lf 10256524826167014998022) (lf 245788) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 105015911211163) (lf 136353804124246) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305041) (lf 87970325725196) (lf 15101305041) (lf 15101305041)) (lf 3195149)) (node (node (lf 123156108083344) (lf 1026943867054456860) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973286983) (lf 1135039055815114836) (lf 5973286983) (lf 5973286983)) (node (lf 136904835915977) (lf 84672327663636) (lf 136904835915977) (lf 136904835915977)) (lf 3342663))) (node (node (node (lf 1613957) (lf 1105948) (lf 1613957) (lf 1613957)) (node (lf 103915728511141) (lf 8855220876281263800364) (lf 103915728511141) (lf 103915728511141)) (node (lf 62127843434573) (lf 1022408385213284378) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 1044956070164627482) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370651179753903570950) (lf 17046757502) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12685090981) (lf 138550948364346) (lf 12685090981) (lf 12685090981)) (node (lf 66526426865737) (lf 15235252284) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641238713) (lf 127556100358206) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893333) (lf 11677319196) (lf 10268893333) (lf 10268893333)) (node (lf 34638576082975) (lf 138553901154406) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876069) (lf 5903633721598635327502) (lf 1876069) (lf 1876069)) (lf 3326231)) (node (node (lf 11611218085) (lf 1144050653250650140) (lf 11611218085) (lf 11611218085)) (node (lf 15638077641) (lf 9372063007504822370404) (lf 15638077641) (lf 15638077641)) (node (lf 909387) (lf 104463537258516) (lf 909387) (lf 909387)) (lf 3359063))) (node (node (node (lf 598057) (lf 9060384798) (lf 598057) (lf 598057)) (node (lf 26941189349391) (lf 8855364991469339918380) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085556881) (lf 1022421579755667488) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 104464342564896) (lf 679987) (lf 679987))) (node (node (lf 5436088337) (lf 1144027563506122759) (lf 5436088337) (lf 5436088337)) (node (lf 16577454265) (lf 9372026955618059157562) (lf 16577454265) (lf 16577454265)) (node (lf 9150593986187843141784) (lf 15235481688) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 14020088513050675347516)) (node (node (lf 18143888236565) (lf 16912449564) (lf 18143888236565) (lf 18143888236565)) (node (lf 8338874188302428700867) (lf 9371909871923351961676) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798918) (lf 7010483402019495477262) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227943)) (node (node (lf 3825541159) (lf 688158) (lf 3825541159) (lf 3825541159)) (node (lf 1663115) (lf 1022424876948422668) (lf 1663115) (lf 1663115)) (node (lf 7584194661) (lf 990876590483390486) (lf 7584194661) (lf 7584194661)) (lf 3424613))) (node (node (node (lf 7379454317793767374980) (lf 12482723845) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 96218744414351) (lf 112161863598126) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369477) (lf 124809335046180) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980582645) (lf 96768163708966) (lf 16980582645) (lf 16980582645))) (node (node (lf 1812127763) (lf 1135024762902249558) (lf 1812127763) (lf 1812127763)) (node (lf 1405189058262794264) (lf 131955220676686) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1843407) (lf 990873291277369356) (lf 1843407) (lf 1843407)) (lf 17114718399)) (node (node (lf 34636831121423) (lf 1117005965339246620) (lf 34636831121423) (lf 34636831121423)) (node (lf 1630279) (lf 9298167932724164952142) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 107761669537806) (lf 66527500755045) (lf 66527500755045)) (lf 3326265)) (node (node (lf 15637815465) (lf 1008919572671741982) (lf 15637815465) (lf 15637815465)) (node (lf 130306960629957) (lf 1022431474152505358) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676909) (lf 104463671476246) (lf 15906676909) (lf 15906676909)) (lf 3408241))))) (node (node (node (node (node (lf 548871) (lf 3424627) (lf 548871) (lf 548871)) (node (lf 3959808043) (lf 117653516222494) (lf 3959808043) (lf 3959808043)) (node (lf 8707800064226900869260) (lf 1022401787740766228) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211047) (lf 114359276273686) (lf 7584211047) (lf 7584211047))) (node (node (lf 9597722763) (lf 13691297868) (lf 9597722763) (lf 9597722763)) (node (lf 131404458745999) (lf 125356003328046) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308434414017740820) (lf 1022421580158320678) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007269) (lf 127554489745446) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 1135030260460388448) (lf 14161207443) (lf 14161207443)) (node (lf 16711622809) (lf 15033172052) (lf 16711622809) (lf 16711622809)) (node (lf 1761487) (lf 6936669403027247153164) (lf 1761487) (lf 1761487)) (lf 3416479)) (node (node (lf 10551816850933027127310) (lf 126450682986524) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 118211393151171) (lf 9372081009808703979598) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500754985) (lf 118756785979406) (lf 66527500754985) (lf 66527500754985)) (lf 3350935))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 1117018059967332382) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 1022408384944848918) (lf 16040730831) (lf 16040730831)) (node (lf 16040911023) (lf 101165404979226) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017453136398098436) (lf 15436128358) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 132503030849681) (lf 9372062977818008420398) (lf 132503030849681) (lf 132503030849681)) (node (lf 14430036119) (lf 1022431476971077688) (lf 14430036119) (lf 14430036119)) (node (lf 2023639) (lf 104466221613116) (lf 2023639) (lf 2023639))) (node (node (lf 1253401) (lf 123151745007644) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 131956428636256) (lf 1548349) (lf 1548349)) (node (lf 123709890961617) (lf 103363488743436) (lf 123709890961617) (lf 123709890961617)) (lf 3211535)) (node (node (lf 2617548835) (lf 1117018059967332380) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 9371981935014948159574) (lf 5973352521) (lf 5973352521)) (node (lf 9150666052579048063176) (lf 7969714097152671875092) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440975))) (node (node (node (lf 1171591) (lf 9060384796) (lf 1171591) (lf 1171591)) (node (lf 130304007577741) (lf 113261241024556) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192777) (lf 1022425977399590938) (lf 62128917192777) (lf 62128917192777)) (node (lf 8892402629997261095088) (lf 7231916398394055458848) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 927837190414786694) (lf 1026932874152804428) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 16443187349) (lf 9371864826031473524794) (lf 16443187349) (lf 16443187349)) (node (lf 103972048137830297584074776) (lf 1022431477910601798) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1121531563521802424) (lf 118760544075846) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12416393365) (lf 1008908577555300380) (lf 12416393365) (lf 12416393365)) (node (lf 17114325179) (lf 138555109113976) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132933) (lf 990874390923231246) (lf 130307766132933) (lf 130307766132933)) (lf 3490079)) (node (node (lf 88859811084653856798556166) (lf 11677319198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167996995) (lf 1022395190134030348) (lf 5167996995) (lf 5167996995)) (node (lf 1941731) (lf 118757188632596) (lf 1941731) (lf 1941731)) (lf 3211609))) (node (node (node (lf 1646727) (lf 11543085061) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169894) (lf 8855464070661142249516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8265082710607389065360) (lf 124809335013408) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023651) (lf 108862389141536) (lf 2023651) (lf 2023651))) (node (node (lf 14026940559) (lf 126452897726548) (lf 14026940559) (lf 14026940559)) (node (lf 16577454231) (lf 123158993305676) (lf 16577454231) (lf 16577454231)) (node (lf 14832787611) (lf 5903597691702104670220) (lf 14832787611) (lf 14832787611)) (lf 139104597409980)) (node (node (lf 33537051025421) (lf 1008918473160097820) (lf 33537051025421) (lf 33537051025421)) (node (lf 55531042086981) (lf 8855464088253328293964) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 87970459942926) (lf 131407277777063) (lf 131407277777063)) (lf 3457325)) (node (node (lf 3825606697) (lf 16107044894) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531386380) (lf 1044959917515800588) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7315693645) (lf 7010483406417541988374) (lf 7315693645) (lf 7315693645)) (lf 3424615)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 12550774955) (lf 136347495596062) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 1022413882368851988) (lf 1695823) (lf 1695823)) (node (lf 8523735143) (lf 6493974574551758274586) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403045515) (lf 13825064967) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 139649654702126) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419557713788998) (lf 124809335062566) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147479) (lf 104465416306736) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190542357) (lf 1080990363332509798) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638710399019) (lf 16643981396) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843297) (lf 84671790792716) (lf 1843297) (lf 1843297)) (lf 3178761)) (node (node (lf 53328528793629) (lf 139646433132572) (lf 53328528793629) (lf 53328528793629)) (node (lf 8486430125394151096454) (lf 1035953265466703956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 7969669061156398088212) (lf 66527500738633) (lf 66527500738633)) (lf 3227973))) (node (node (node (lf 106501) (lf 3473791) (lf 106501) (lf 106501)) (node (lf 90673421238057828838834188) (lf 1135039055815114782) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893197967) (lf 1022431474689376278) (lf 13893197967) (lf 13893197967)) (node (lf 9372026984762097385646) (lf 7969849208440028119066) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7527046280383705464964) (lf 16107233392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961229026328744) (lf 12482936890) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1777753) (lf 15235219512) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164280) (lf 990910677894496316) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972893719) (lf 138546786844700) (lf 5972893719) (lf 5972893719)) (node (lf 68723570745373) (lf 126459138850916) (lf 68723570745373) (lf 68723570745373)) (node (lf 1013430876934635680) (lf 990910674673270796) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3277077)) (node (node (lf 1017906985415508131) (lf 1117019159478976540) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14027399367) (lf 9372081014206750490710) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579047833768) (lf 990888684977258516) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342673))) (node (node (node (lf 139271) (lf 138547525812252) (lf 139271) (lf 139271)) (node (lf 6936768500368374268044) (lf 125355869110316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085573325) (lf 1044959918455324698) (lf 123709085573325) (lf 123709085573325)) (node (lf 974965) (lf 96767761055776) (lf 974965) (lf 974965))) (node (node (lf 2214731791) (lf 1008919575289135182) (lf 2214731791) (lf 2214731791)) (node (lf 103366442385556) (lf 1135009369000935482) (lf 103366442385556) (lf 103366442385556)) (node (lf 136903762043033) (lf 15235334214) (lf 136903762043033) (lf 136903762043033)) (node (lf 1024123) (lf 14765654096) (lf 1024123) (lf 1024123))) (node (node (lf 14564139161) (lf 688156) (lf 14564139161) (lf 14564139161)) (node (lf 1597507) (lf 9150512914241415659596) (lf 1597507) (lf 1597507)) (node (lf 9003074085041039229124) (lf 7010456380421731205134) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3277089)) (node (node (lf 127005338427555) (lf 1135002771930857502) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 1022405085738827788) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 5903651740395191353366) (lf 1958091) (lf 1958091)) (lf 3408225))) (node (node (node (lf 1646725) (lf 11678031918) (lf 1646725) (lf 1646725)) (node (lf 97318524510351) (lf 102266258800686) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855446076609772716176) (lf 1022413883442593828) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007157) (lf 118757993938976) (lf 2007157) (lf 2007157))) (node (node (lf 11879587985) (lf 138547391594580) (lf 11879587985) (lf 11879587985)) (node (lf 135252682408086) (lf 138552156323916) (lf 135252682408086) (lf 135252682408086)) (node (lf 120960373571738) (lf 78074720927756) (lf 120960373571738) (lf 120960373571738)) (lf 2089087)) (node (node (lf 33537050976269) (lf 1135019264605519900) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907571876035) (lf 9371981929517390020684) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 96766553096206) (lf 131407143297191) (lf 131407143297191)) (lf 3309873)) (node (node (lf 11879653543) (lf 927853678659469342) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 1022401787338113038) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 990879889018322966) (lf 7315497005) (lf 7315497005)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 11745452171) (lf 1117010363385823262) (lf 11745452171) (lf 11745452171)) (node (lf 12322920481182758551622) (lf 1022431474555158548) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735087) (lf 7674566195271317061658) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624369291) (lf 14362001413) (lf 13624369291) (lf 13624369291)) (node (lf 26941189365801) (lf 9298086850338686091310) (lf 26941189365801) (lf 26941189365801)) (node (lf 14564384979) (lf 1022424879364341808) (lf 14564384979) (lf 14564384979)) (node (lf 17114800375) (lf 114361021104176) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182981046451145187332) (lf 1144046255204073479) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 94905178124558541550600218) (lf 125358687682646) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 193520556703776) (lf 7231844329804901122060) (lf 193520556703776) (lf 193520556703776)) (lf 3293449)) (node (node (lf 10625756950164884619280) (lf 1117010363385823260) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1646665) (lf 1117019159478976596) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 7010456383720266088468) (lf 132506789404901) (lf 132506789404901)) (lf 3211591))) (node (node (node (lf 1155205) (lf 229381) (lf 1155205) (lf 1155205)) (node (lf 103915460059301) (lf 1144052852273938462) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781587041621250719886) (lf 15234940950) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 13577312605488510992432) (lf 990906277566218266) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 43433863553039) (lf 16912523388) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959840803) (lf 126456320278586) (lf 3959840803) (lf 3959840803)) (node (lf 48934106603545) (lf 124809335242812) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775456441) (lf 108864402407486) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825475609) (lf 1008900880973791260) (lf 3825475609) (lf 3825475609)) (node (lf 16980091053) (lf 139653278580836) (lf 16980091053) (lf 16980091053)) (node (lf 1892579) (lf 6493920524759159963662) (lf 1892579) (lf 1892579)) (lf 3227927)) (node (node (lf 10773348923201055662084) (lf 1135039055815114780) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 14564270277) (lf 9150666047623862812768) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 990895282047123476) (lf 893003) (lf 893003)) (lf 3473749))) (node (node (node (lf 335889) (lf 1105950) (lf 335889) (lf 335889)) (node (lf 8707709974640019669132) (lf 139649520484396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595473) (lf 1022413883174158368) (lf 132505178595473) (lf 132505178595473)) (node (lf 974931) (lf 103364830920736) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 1035941173053407310) (lf 3288473613) (lf 3288473613)) (node (lf 134153036398740) (lf 8486529196882861523002) (lf 134153036398740) (lf 134153036398740)) (node (lf 1008925627905540248) (lf 15235416144) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14020088513050675347516) (lf 15571058792) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12550627475) (lf 15435874332) (lf 12550627475) (lf 12550627475)) (node (lf 14161584323) (lf 1144026463994544204) (lf 14161584323) (lf 14161584323)) (node (lf 9003074083391570215076) (lf 990876589946519566) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309861)) (node (node (lf 1384489) (lf 1135009369000722462) (lf 1384489) (lf 1384489)) (node (lf 1695947) (lf 1022418279878557708) (lf 1695947) (lf 1695947)) (node (lf 1663147) (lf 7231817313704694988822) (lf 1663147) (lf 1663147)) (lf 3514795))) (node (node (node (lf 1384601) (lf 1008901983103090734) (lf 1384601) (lf 1384601)) (node (lf 105015240155279) (lf 8412553062806469427246) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 1022425978070679588) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 96768029491236) (lf 8389566565) (lf 8389566565))) (node (node (lf 1543675923) (lf 1035945570965700694) (lf 1543675923) (lf 1543675923)) (node (lf 171527639466008) (lf 123159127523406) (lf 171527639466008) (lf 171527639466008)) (node (lf 139103322218701) (lf 6936642381429482881036) (lf 139103322218701) (lf 139103322218701)) (lf 1720444884832075838)) (node (node (lf 34636831121435) (lf 1008919572671741980) (lf 34636831121435) (lf 34636831121435)) (node (lf 1026930679425286276) (lf 9371909873022863589454) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 104463134605326) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227961)) (node (node (lf 12416524453) (lf 1135019264605519902) (lf 12416524453) (lf 12416524453)) (node (lf 130306960662733) (lf 1022413881966198798) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175177901) (lf 103364159832086) (lf 16175177901) (lf 16175177901)) (lf 3506539)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 1080987063388209182) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 15234924564) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194319) (lf 90170288537626) (lf 16175194319) (lf 16175194319))) (node (node (lf 42334217805837) (lf 15301910628) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124826914795094032) (lf 9371909855430677545006) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384919) (lf 124809335144496) (lf 14564384919) (lf 14564384919)) (node (lf 17114783975) (lf 127555160834096) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517438318590189256710) (lf 112155286552604) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 104466222637226) (lf 138552827412566) (lf 104466222637226) (lf 104466222637226)) (node (lf 15101304993) (lf 7674638245168773726220) (lf 15101304993) (lf 15101304993)) (lf 3244301)) (node (node (lf 15033704600) (lf 1080987063388209180) (lf 15033704600) (lf 15033704600)) (node (lf 7047028807) (lf 1144046255204073556) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803301) (lf 6493974571253223391252) (lf 136905372803301) (lf 136905372803301)) (lf 3375437))) (node (node (node (lf 122887) (lf 112159246352412) (lf 122887) (lf 122887)) (node (lf 97318390243469) (lf 102266124582956) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843434569) (lf 1022413882771505178) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057660081) (lf 14765211674) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 81605370723237347941498886) (lf 927853682484691020) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12685090965) (lf 139650460008506) (lf 12685090965) (lf 12685090965)) (node (lf 66526426865689) (lf 12617474108) (lf 66526426865689) (lf 66526426865689)) (node (lf 136905641107641) (lf 990900782826569796) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10805780631) (lf 1026916379263352860) (lf 10805780631) (lf 10805780631)) (node (lf 69823216705583) (lf 139653412798566) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 6493929531958414721038) (lf 57731139018789) (lf 57731139018789)) (lf 3162395)) (node (node (lf 15369347237) (lf 1144052852273938460) (lf 15369347237) (lf 15369347237)) (node (lf 15638143177) (lf 9372026979807314968678) (lf 15638143177) (lf 15638143177)) (node (lf 909355) (lf 990900779605344276) (lf 909355) (lf 909355)) (lf 3408215))) (node (node (node (lf 79791760605869320014184452) (lf 123154362794014) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 1135001672419541036) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178579089) (lf 1022424878290599968) (lf 132505178579089) (lf 132505178579089)) (node (lf 111830139851395718072385586) (lf 7969876233336327274528) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5436219409) (lf 1144027564110495822) (lf 5436219409) (lf 5436219409)) (node (lf 12416508055) (lf 9298276008120105762874) (lf 12416508055) (lf 12416508055)) (node (lf 1117015867454455960) (lf 127558584336488) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 1711436585663037500)) (node (node (lf 18143888236557) (lf 17046683676) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 8412724216084984234060) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 7231844330904412749838) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260711)) (node (node (lf 7046766631) (lf 14362001438) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 1022425976460066828) (lf 1679437) (lf 1679437)) (node (lf 8389533805) (lf 84672461881366) (lf 8389533805) (lf 8389533805)) (lf 3457381))) (node (node (node (lf 1138699) (lf 12483338298) (lf 1138699) (lf 1138699)) (node (lf 105015105904783) (lf 113261375242286) (lf 105015105904783) (lf 105015105904783)) (node (lf 48933972254741) (lf 1044959919126413348) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114405) (lf 101166210285606) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 1144031961552699399) (lf 10134659219) (lf 10134659219)) (node (lf 1515689) (lf 136353267253326) (lf 1515689) (lf 1515689)) (node (lf 2089185) (lf 81373255860236) (lf 2089185) (lf 2089185)) (lf 140204243271870)) (node (node (lf 17044242358287) (lf 1135020364117164060) (lf 17044242358287) (lf 17044242358287)) (node (lf 56630687948871) (lf 9371954909019137376334) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498665) (lf 990900779202691086) (lf 57731273498665) (lf 57731273498665)) (lf 3359035)) (node (node (lf 15637881001) (lf 1080977167783411742) (lf 15637881001) (lf 15637881001)) (node (lf 121509793800333) (lf 1022435872199081998) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484301) (lf 7969876227838769135638) (lf 16980484301) (lf 16980484301)) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p28450 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40be7f5852ea05b05340d24feb89a23faa815c15d02d23432814c14302821b1a182c30500f9385659e837f163d37a634e85a5060a1b126afcd5f1bd205fc70a50279c3637bc0bf8d64a04b27ac595818f12b9408e30f84510c91115e30f84570c911b7636786dc8fb33b7c3ec4fa3840e0cfc811481d9f462072811c6171e931b3c7a450218cee179436bc6cf0dad406629b9018a03f1a5c7ff476790061d9a80ec1631871406e7078d9f02c6344236cc6cf0db140662cd86991ff9405e11985d8a02b36ac68e81631c39404e2cd861b0c8940461a188529e931b5c413cf49104d1ea640187a89a27341c68981631c21341e0ae81691a0d1dfe24d84d68dbb1b743bf500f8a523cf2806c03700760a8c1058252a0131a04804500b8ba21922804c03900760c0c16a50078a7e338a802c1d919213f9602f8fe5014d400e30f84550c854006034806d05593ffe30e86fe9ffb186c2ba4ffb8d36132c3614ff98a6a3fe23f3c7e710221e9a7fcc67f0b3e153a3efc8030fbd1c4e404871300bd1d463d781950f0e1d42225c44b1f933f2402f4ff782fa3fd64e3833f13a11c5602f871503653fce33b85e50a620b5416981b1064e150c36b8ff18fba2044410427184e207527f7cfd51fa61b1a7f6c7c50e67205c3994feb89a601f27e9c14b1fa53fa60ca8fd99fb21cda7f3c7c70e5b20643964fe59fae1c427f1c74d03313ce607b811e8edb1ddc3b6471d9e721c727f0c46300f93f7e19f8a8c9fbb012402582f2900f2044403865e9fb71d24392c8170e493f66404874c8df31a5424786f90ab93f5e40c871c9fab05347e9c0ef00f93f46024804b05e13f3e1dd86c29f9b1c7440c87349f97017c0da87158eaa1c42264c4c900be1c543e44fc98e2620243d64fc7855601f27e2c0e700f93f0e0a7807c9f832cd42f68a4e9f7f0a8c7dec621051d3eee239835b07193ee617982ed020a05040924fb79f3a13bc2ec847b08f20844106802c9f6b063c28b43498c560d227d9c69f0c461bfa3e0c8110f811eae3eb87aa9f63053c0fd8faf81e601f23c2c7890f091fa640187e8904f209c3bf86f38da21bcc32c83129f5b3c0440d4fab8c6e0a541454fa981e611bc7d3c07b05693e967b285d89f47207c3e745618a6615827d0c6910c1e1bc27cfc0e501853e762e9866b09dd3e6e1bf855c9f33027c1b383e89f2f129c1794f9588a210da7c9cedd06451cfe40b873e9f231c5402f4edd8bae086410d8edc9f1f1d343bbc8090eed1dee3e5877a9f1b15b42d64f8b8bea190a7c4c6090de11fd63fa85c29f0f17dc1ecc3d707b11c1e383881c9f0b10f431c4f83842a176237bc6d10ded3e0610d815906453dfe03a807903393df61c581a09eeb185437b47d58c3e3ca2385c70b0fa91366258849089ab17b47ba86f08563135403c84d8855f0ac403982ae87b3187c2ec43d587b20f540164f7b8da21b547a38f798da21a4430786f29eef0f347ab46df8bd619e436f4f759e8e1b6a1a4c3490dfd3dce1a586fe9ee307cc0f685508fe314dc29d81d48e1b1c343f885c29edf17dc7968251054607527b6c09702ae0f6c0164f6b87a60f3c0164f698af6157a7b3c7f310593d9629c853b00593d8e34986f09ec3208c3d1c8030f453d7e27b85ff0dd53d7631b8f5b903a207c3fe4f599dbe1fea7abc6031e513d563048f538da21bca7a8c5350d0617e42a84f4f842a0a3a7a6c5350bfa3ca27a3cf49104d1fce40887e68f871fcc2e1456186fe158237cc7e910061f0a2e0c0eb0565099e37c8f4704cd09762dc85c10c72097420c4f4b88e2123a378c6d10de11e7e41388290f3d3d26414881a8ed3200c3b4426b8da2081c19f826b0df23d1e3b48803105d3d1606480c7004201c40924f4385fa017c3bc87158ff21c527a0c66d020e0bba79fc353071d09d6025856704ea075279ec0ef034902ae01b824301553cee3968f3990321d2a79bc1030cd93cd635381249e67188405980ab0bea023410b85d883431a940d04f31892e1274336456f8a6e15bc2ec4f2f83560702796c1ef03da0942795c5fb0bea16aa216c42d06b20e3276dcedb1e560e4c1c8842106a6100a795c3ad075e100a76dc42d1db53ca610785d89e4f1894792c3cd0bb13c8e02581f100f93c860f382f69e3f13b42ec4f1d8416180c78dc3d10bb13c660a5819a9e2f39d43198e6c9e2b090c15a4f138a6e1a7c3364f1184923c3e01b80aa8eab20643aa4f0d8296068a000c00d0006000402f83810e1e1e5640b87948dbb1c3440d86dc9e1717e434186e69e130ef403e47658da20d047798eed0df11c261b3867b013e14c42a287dd0e121d943d08f07845e17041f44f0580e2135a781c4710962123a780c8290efd11ae777851288cb119403a846a845f17bc1174eff837e094a77ec4b10a253bee29a854e9df31cdc40487289def1a9c3364ef587a213ba779c6d10682054c1948205062d3bc61db86c29ddf3b7c3e64eeb8da2054c775870d10361b6432786530dea0c54776c82b0f03207c3c04eeb8da21dfc41383150cb21bd2117c09f045d3ba610a831e9dcf10ec2894ee5877216ba771c18f0a291fce40f87f29dc30d4c1d6867f06ed3b7e41488269dbb13bc23c847b0059068629b862703a615da0cfc19f00e2068276dc35907293b661e2837f082d16a603880770569169e2d3807b0b51) (ReplayFast.packedGroup 6 0xb287bc5ed0da943d634c8576a1e712d424850f1896a1202877c1bf0aa109a605c861904d137e60b981771bf116d62da86d4a1db19c433c8b9aa1d7197c40d50e98e261ca226cc47109b1439e3389060a1cb17ec0e050e380e601dc0ce4fa582b2055c18e8fa4a1c301d41ba50df80ea068a2ddc5bb0de120563858814a19b01c4237509188e24242778c6151eea10ec8668ef0a1bb1cb438750db837e17f42ab50d98bf60dda86bc3330dd9435631685d8a1a711c424050d1876e1372867c341100543360be8516a19719e425886d9103a1452864c7070da9431e2f290c58cee1b52861c09101914306107831ea17f022c78750bd8cf21a4c25890bba162145285cc35706e542de7a386f0a16b3bb437a50b389721452858c7cf0f9a1c1c76f90af8daa16cc37850ad86ce179c33d847109021edc3d887df0f32150424790ab8af20df42b950a99e8e1b5a853c6d70f731ee441250a581ce0a3a851c35307194286830843b207b40f4412509f82e6124218ac6d71f5a0c5284ec5e7096219ec238836709020f8c3d187b6a0bb054c82e509b89ee41b284cc6230d3e0ec41df85728b3b15dc2b981f30b611346268859d0d85425e0b98dfc9e6b041479a50958cf24182849c3690f0e017a848c4b5091d423e2fc86830dc9423640486ad0f7a202a763c3bf1d8d153e2d0854ea1170bd4168506f8bf241ba844c08f0181421e33e8fd3077e1b1a842c7071019420e0ff85aaa10319cc2be86ae8ec31d84388507f811e032283ece751cde1aac728507b8e221d8414f4f458bce3d1283cc1bf05a141de2f686d6a0eb0d9c76150738d020b4a838c1210e661c12837c6831df541b62ff86e4a0d7023c7cf5069811e030a833c54120cb1204831c7b90fc141862f586d4a0bf17fc27a86e4900310ec400505d840e0cb436b905b9f5a0c5a829c0e7018d41462ff86e6a07f03c40ce503d8e16144a7f9cd6702f635227f2c1e71e853f4e33e86c49f7307f42d54f9b8cea12ec3564f6f8e221d841504f4586ce150279cc4b90d593cce2468e0c9e2b07f42d747a78f4e1f042474eeb81ca031a76dc35307213b6625a86ac9a0f0114829444b808a112a414c02f1fc9207e3678ff284bb186412e42678da2099a40cc04720a11be629986f889ab1b3c26a48179fba3ee2408c04b1edd203e01b8f328a9f14d42a748098d2a3e6a135c61704d520160268eda8e1317bc3844803865a3baa400c6111db11fe61f6903e8fef14cc81e47f582d6341a3f7c0411e7109c602582708fdb07ec7e947e380923d123edc0eb1e290c5e36983168a8314c42a04111806204422aec5330ab906d601981b4836700cc0d9436b806a0daa1b4c03506d10db601a836c814b00bc05240a1805e0282051c02f0145029e01780a682430104090411f8082047a08ec041023904560188114817700fc05d40bf807e02fa05ec03f0179071e02181c68393010c0e441c58086071208bc031022d06de01981b68397010c0e541138062044a1c1c04507050e160228384870301141c046f58da21bd22afc5330abd1ece40f87b28faf207c3ed465f9052197a3dec8290fc51e6641487bc8e8b20a43a247918ff21e423afc7f90ebd1c863fc87208e571fe4395478f8ff21e623c4c8090f1d1d76404875c8e6f202439b47438f121d0a3dcc7d70f711e963eb87a48e8f1f5c3a347dd90061fd23e5c80310011ed6408880e8f5f20443da479390221f723c3c7870f251e763c387ee8f1b1e1c3d747718f0e1e723b7c7cb0fd91d863e5876e8eb31f2c3b047578f961d5a15dc81905751c0e40c87028e3320643c64701902e1c0238bc8170eb1197e402865e8b871fdc2e142bb8ee20aea02fc71900bd1c4638b805e8e1f1c4402f47058e1e017a009c70500251c0e3818012a0b30d9c2f3867b07d2026c12b81b10a893da630385331ed13dd63688f7486271b4c18943158da60c5236ac6cf0da91b6e36786da8a8714c42a145458a62151281bc047206d0c1e2fb83069f3f011c7cf4ffd8a6e3ff2811c5f520453eee0268fba9f7f082c7df4f3580923cd213ac1ef04e902ae07580aa9ee314d47b84f3f809a3cfa82bc6151ec510b6026842c9e5f07b4797505581123c420eac04b03a90e460268390872b01341ca438f809a0e3a1c6c04d07190e4e0268392838300ec0e040b1806e02c2056c037015906be29d81ae86bb14e41ae411980720462062c0470189032602380c88aef14dc2bb412580920492063c047018d030602380c08187011c06140af806e02ba059c0370165154629a85508aab14d42aa45758a6e15d22b9c5370ae50dd601e837486e700f41b94379807a0de21bbc03d06ed0dee01e837a8aa714d42a945578a6a155a81dc04720753fe62f88ff8a01b17dc80647f180961fc2770c03d1dc11c063808012a0a7037c225c39b089541460608091209f024c2ec504d9d3e3a6c3558e88a0972d0c546829914a941261c8853906b619b2820c66d02164102823c5d504360864336904588ea11dc01650439cae3ab42888eb0a08317542e980991ec940fe20e851d08cd40f6307855ea077039c20f9036a073198c33386c2a06f024c0615035842a0d141475033808e012c14650318cfe167c3614ef1878a10ec20c43078556115a182c3070609153e33f8ef10a9d1b36712815f1a411b2e36586610d99)) (q (ReplayFast.packedGroup 6 0x36141d7842122fe129c1c9835b0ae219b291ac0eb1e1d48ce2ab81f91df547ce33991f2a46303ac0798406a3cb12ec34591e50a2948be31f863d0bb148b6077902ca4570d9c8ff51e7a3ce202a914c615216d489e30d859b0c85489681e91dea44717cc1999118a4431a74177464da1521bc2325c64d0b8a192a90fc5f508b6190a404c5331011487630e912ea43704fc092521989c213ac76e8324a42f1b5484286ac8b0707942c152159eca19b2909c67d20bd423630585330b024232908c8230f9618d2907c1b923ed48362758f929fc71c4c7f1520b8d3a19b2904c5890d593c9e29b8f26a40f3b7c7d0476b83ea0ab214ec0d7053a02847eb876aa3e347c435652058b2e186c3215203a29a3d4a900c7e107d147fe2a083e30fc31e943f051fd87720dea8fdc37f20ae20bc3d48416a3f31a8433651e18c1217842218634a18b15e414a8636a1171824345858923c23d4a51cc5df218a28e2539c82f105a1f7c3da85430d5e06c48454a398bbe28e436d86d5065a19e453951eda3da20ba51cc5df14720c9c36d51f785ae0b448e3c147023128e62ef86db0daa0cbc337864f1472177c304820f063e0cec7a9882f0f96471c2bc8637052a2a1c8fac1bf0bfa09428e3d1c7037e2a1a8e3d1c7150d1f5e3eb87fca2d745ac41651f38b1215028f8c7d7101947be0a6903ea3db1f2c31b51eb82360bba8f4c69d06060bba8f3cedf0de1479677786f09eb33d6437851e38292135a877c5fd21dd47867ac8634a3bf19e436a51dba3b6050c092849923b147762d2900900f9476e08391d98d761ad433651d7820e19b28eac08701c23c3c05691790182474e1e6862d1f954746313828aa39f050c2508124a1eb03dc08a440d8b5643d42d84405881a172420251cd88020fc42ec475181ba1d4422451cb828a04628e4c55b038d471e2fe8550a38b03743d68449081e45e28e1c717038a096c06051c181f205740894547877217d42a351bf8be216b28dec5270c913cae34385569e4b0ecc2b68f2b1e4a0e3a39ec7710e79160e0218033034e160c0e387170ea61c142c581b4a37716bc03b84dca37303cc23751b780e213728dac3f908dd46ce076846ca36301ec03b84d6a28301dc8a051af823a003c0e251ad9ee60aba8d5c3b3072546a62e285cf08113f2e301910c8e7f03e439f45838066160c2bd8fcaa34f1b042d751a581fe04628d1c0e92059468608c84df233f1a0479b4f5d8bbe3d728cec39f0e25466e352862703a615d28ccc5c90bae09428cbc6010d0a1bb28cac3ef07f617628c9c1e3006601040968f908a8f151c1ba51918c4a1a942ba518f81ee044a8c6c52709ad462e08880090141462624584d6a30f040408c518585c219b28c1c54d06ed460607c8163022545fe21084a7071945f604480aca2f71c5c3a947318eae1cc28b0c3531db616641bb47279fae1c9a05fc081017d1d068b0872882ab03f40aa811f0e6e1d0239fc0830142055439f871aa2f3021c07080c28de73b7c78086f28cb7199c17846558da619543ee8783105e1bca32ac6550cb645de7a991759dda0c4a7aecf5d0da945ce0fb81c0a2e31a74176516f81de3c328b6c7b3101945ae3da86aea2d31964189516781a2033c7255165810a02f28b1c0dd01a6356a8b0c7370239457e1d38cd48edf1d5c38845958e221dbc2ca515d896212e45874edb875a3b6a8adc6911ef242048a6c7b5105944c6151834ca24b069c0d95105847e070286fc3770805339613b80e505592d6e1be849494d317b436d4a3d947a13948a64a5d829a437c26b4a3d89ca44c4534851f09e213f427d8b451686256452e8b1b0d2644fc672816d02c20cbc1938a3c94bb44fc52e832716b61a4c672cb0d151219e48ad911e96b72d6c2f591251e8e1b6a52ec3230642083c19d8a5d1cae0cbc5284a5d932a1a4c4b59105131128f61918f81041e03240588a5d147a02e46724a69a2ba2d0c593819f09c213948838c6b22be0c9c89f912510561c1c36d86d90bda19bc338866d0d3a0cc4534515f89ca441c8af8507163642f4586515fa20e067c70e832306423e04107821501920abc6b38e4f02fe37c41718e4504c22a228aed1311689456e7a386d8a2b303a4059515781c6031a8aac72d0e69454e31285d8a2a30384059514f8c2e3d4a6aec17f1ab9453634283330dce172c191513189ca44b226cc4b1226213628a5c6710db1452619791478cf241da896c347225a44ba8a2c3470641450e25885148a8b179c2a2514180e20aca89fc345042a0c9215dc2bb0e1d44ee7c8913aa27b1a2c37a513b8f92131289cc67d0d85445e34e9116a26f074c17951358bd61b6a899c105024944c628a87990f9909a61018268a0e70c0c839512f8d420d1c37f512d8ba20c92895c6010dcd445e3409116a25306c41af8556a24f1a2c8815125a23a2a22891c0710231099e30b8266a2431894351838b0ae5447e1a186f4a23b0d0c30b86f6a23719e436c51198d0a1b9a7b9c6a10c563dca88bc3030d8d16e62dc86d6a22b0c0c168511384160952888c20b051d443e343866ca21b082c2ec4a678bca17b4533454586ce1512885c1bf05ad442634086c6a20f063c4ac43d587aa1762882c6790bd6440a83cc68720f1440e36a8f470de944063d9882aa1ff411c19150fd8bf643ee3438efa8f7f1ecc3df50f9810e) (ReplayFast.packedGroup 6 0x1542084c1090cd94dae04080cd01454da611c85d8a6cf00440da5365a32a02b29b1c03507423e4238ec71d01454d861d8807ca6bf021497d4f37805e037409581730082096235cc6b90d7e3cda9aec3af084a0e329adc43322f14d661fa80aca6af143c0cf53558a3e067a94dc0ed25354d4e0ae817303294d461d8814d0936148c26b534f8a5206729a6c425018509667c887390239093e12785cb04b14d2e09093498e7a0e129a3c02923054d1620780c2832f065c0cc5343832e06529a0c16326554cfe1dc8376a67b0ffc056533b829e1b041df84daa67303a4056533782223cec0c9533581d23c3a999c66105c20b4a998c353075a0dca997c3b709ad4cb606c83e101454cae04180a2a6530e6c1c04fe9825605cc7f4811ea64f07fc03e52d18ef61cea95bc12925a24ada992c59f0be21912991d1d702494c86173866ca63f0ec41c6531d8e96066298dc08701c202b298cc0ff02494c5e16e866ca62b040496b519d808a467200bc017003a01f28cfd19f02314c4e79b8118a6230b14336518b9fae462a987c07100ea137a986c35506e94c2e00480a2a6130ffc1b953078d361a641c8530583fe16b2981c2c70cd9470609891c0a603022c04685d8a5ff127c97a52fd893e135a8c1c3b923054bee20880bca5f305fc8b252b180624ac297bc3510ab60e0a052c08107c20292926c5f724994bd60a19132a5e70384787442b806e03a403e441f883e10ac2ec479787320d441c083690e321e5a8cbc337232d4bc61ab8378a00717c4801426f84de09ec2ec52ef81f20442976c51f03394bae0a1849f02494ba602192e78e224b963bd82f6a5c71d640e452e1825603f40b98fe902393f9e0898fe709854b7e251810702494b762179036a5b7078c17b52d987260e5403a802501894b5e0a48118a5ab10cc1c64f0580ea3c12969c43320d14b468aa8112a59f0eb421990a29e1303cc78452cd84e6075401180c4a59700d41d18f9099e3021405d47f58fea33c40b08cf6a55f4abc0b6816117994b26128825701d602b2963c48d18693cb6796827105dd4b1608c82c302921b22961c08f1ec94b06625851118914afe2888ca8a57b033c5fe523988fe48e295dcc09026a31925c7c581171d4ae609492b781ee0472802c5350a6e2ccc9378b3096db15ec5b64c6d98da401463f52b5801e06ca959c13902623062958cf910e5e044a94ec0e12539498e9318192a55f310c0af8bd8a55b00ec01b8256a557175433182551ad20b4a954c6630dcd4a9e0a484dea54b046416952a381be03445fe51a5827a4692950c14503494a7e3008663066e1b9a94ec08701814a6e1fc80aca53314d429c928c98db07940ef8c6c8edf1dbc0db4715834e1c5294bd29702d605846035297982605746215295828e461a949c5350a720de2948c0d501ba2f828c5c72d23154a3e0108118a51b0ffc1bc528b81ca09dc159527fa4fe2f640b48c12a4ff05ac93f5289803601840565287935a313a92fd25f02314a1666a851119b54a0e04380c4a50345e4146527f82da2f22641cc831942076c6484c8383d2077c64152498762492293ecc190a22305a93dc3b109bd49e6631815d189149de4d68ce2a4eb3244650927384c2300a938c633193d49be2c08b2ea11717748454b97827e066a5c9cb930af62e5a936c11f1fda130a935c57b167549a62c08589134548f60668f90935b26b491e526582be4992933c94b129e0d9c4aa526581aa020c0b980a10e3b1c740ca52638e921ccc08e5261876a492a92fc0210159317e29f8c5e935b14dc4d6858112ad4976095811e985b01140208c2ca4b7199c33585370a7212b4210838ea4b333643558caaa4af338c66e86ab195d26b629a8537135a15f44d25107a20e279a92ac49f0cb5494e669851119b1419e2f3836720cd4946662847f19b9493e2149178a49b0aac324524b8a6a14e41bb52498a6e14e424d8390a48f3f5c050524599ba335c2888c6aa4870fcc920c3b506e948fe0a9818f18713f463338fd09ad300e46b4523d8a6a14dc91dc9a7136a15ec4d752398a6a14dc4c489870af6261291bc3b501da0fd423751b597ca05a460d50ef8a6a14e4824c3b706ed3f3e07691b49f1b0b643624f4181da119a6bec6670cc60ef47e74d71854619126b5c4111a0d35a608080891ec9246e29a853700f201dc2d5490b81e611b2475c6830dd921ee304868b1ea51dde34390ee89570ecc2554051808201446a4456d8e221dec79044a58b8a172c1474051808635ac0228d8100a20b7c6b886810d0e12846c3856d07660eb46c584a51af915b63438681008635ac0228d8106b635f42558d8b094b1aac25288eb1ad211fc1668d388943050c25083b109b512ae0f98f8c894b1aac29f890a86b70d4c1bb42fd8f221f22028c0431ad601146c08051028612841d884db00920ba416f86c50ada4122028c0431ad60b8c02882df1ae1014617a80511ace010c6b580451b02301409f82e91e820bf40924051808a3604602805105fb1294255866c832f1d2c396811080a3361c91b80431ad601146c0804f00a2014c1ad856d0ae2362c17182df03a635dc7d98d710d560bf443d891b0eee0d0c3a6819686b7010c6b580451b0230141ad82e305d20b7c7a0812486b701e41c8835b05d219b22b8c56d0ae21b0a91bc0431ad601146c08c050a22))) (q (q (ReplayFast.packedGroup 6 0x43ce23890f2a8e3085431082a3206640341a2913f051605640ab81cd1eca3db49e1546f88b617d4278946d87a21022a35c7af090111de0918477021551a62cb919aa8cf517424050478d4e411aa32d2f3086d45ce331853522e5518e98080b0a8371024a0d840aa85719e436784712855518608d81c305e543168d291e8839f073c862545f8d3a1a0418186c886d714fc1b5521582ae13ac90a545d8af20d7c77d545b8d3215caa2cc1330905515e1e287dca8ab15e48cd475f809601342bb41c5838a1d7c39c545383560752a28c34727f94d0e7ed81948e3b020c06a815f0e3929e607c8131268529d62c0868d0d5d29c65388a75224229e29ddc20f277550ae299942aa89f085c109802ca89b10f49c551158d024452a25c68d0ab9512630d939ea88f14cc30887dca88b11cc3364ed98cea3b62a21c33b279d388e33a8e22a1e311c4878542d8c1650b2a20c62d07ae1762a1fc36723e550f61bb8404a877074c176516d9e560d7c8b654398d4a074c17853d7a3364f5c0d0516d8cea154416a8579021a45b276cc68f1db150de06e8fe88f6719d417a82bd0d623cac406835f0f661202a1ac079286701dc2d8516da2da1212a18c2dd058d50be2ee85890c6950b621e86348faf182c2c485dd06ce10f48f987d70c6950ae34a8806a853070ca13c2f505d91a7e2bc87768aeb188c34f8574a84b12d4241542384021f72a10c3b706e5507e1ab9418849f00ec01b824ea83b0094014815aa1e71a3c879541b88b20ddaa0cd0db0eee505e1dc8372a82b0f34204510b8d0e442a78dc5f51e35504e19893eea823187c323540f813e17bc116540d80ee01c4156540b878a0fa2057c0eb015d50266db8d2502d23952a03c4b5175d50162f787dca80707ec156540182de39529ffc20f06620c8a9fec33121813e163058f84a7f74c0405653f9841e0c8a964d2c90112095a9fbc0eb01654fd62e285cf08050d561aa8378a7e7183431b53f18d3215d29f7c3451dd14fb602f878d08914fae03a80790335388e34784b50d6136be7268daf02ba388a1c4c04d071200b29f4c1f103a94f9e0769374a7cb469416a53e381de066a8e8c1d323a144de3529136a2db45b435653e185163e7c149523386e648cc2d78efaa7bf136c0a1814f05d53dc67b881d49dcb3dc42a88ee50aad4f7607282b4a7b719d48464e99a27e11cc0ac8479102e07340164e919d3236bc23f8e90a7b3022405852a58e1a1fea8b9d2a502020b5c8b982d2a54b47dc0e0807703ee4a929ebc1ff076616c29eac5f70c914f4e33082d0a7a306e49e553cf83a61a948cd82ed0af20bd435750c58c4e0a2c8628574a79b15e431b53cb842607340d753c9a33606841d9842d9f7610b427753c7852a192a2a1c5e50cee150a0e8c1d1035d3d5e1e88f56a78b16248b5887aa3db18242ee887b0b1247b2897d12f0ba24eea7d5c6272336074c2bc8faaa787082c2fb85d8a78306848cd838d87660e323eac5f707ae1f520c3c6170172061c7a950a9a1523d4a7f0c4611fc12e3e2c48b8ea3bb168c8ee4f2583e63c92955c5c725550bf61ce82fca7430eac9d050d38cf2434a3a0c17f0e813fa607e8fe8a5b704ac96d53738d164dca79bc0fd1e6d4d4e0959352a3f718548fd51bb877e46ea906c4e124194bbe09992eea6fb0fe49be535f81a64d7a97dc0d325f54bde1d292f6a21f14d488740a581a602929bcc3db26f149960959264a59b039496651c983be47229dfc1e30365469e0ff91a6a2c30ee48b044d18d321342840c68d21014dc62149052871f0ecc1c743d387a64dc298cc13d26314c261db9308a24b076489251f38bba47ca8b8c30322e120263088808a40b17c4902517f875e45fa05fc0cd017d44160fa9104a2cf034c8b3516381be458a533c5df14cd1fde34887f68fdf04a43f7427183de09c23edc1fb0fb54bce04392f2a77b05148c34051807e01421adc3ad06b54a0e0709282a1b71a1c86d50a3875a428a79fc3ad1e7d3cbe01d8f2ea7770d1c18f4fe7826a3f9a9dcc2a32225446619b9118a76f1a8437f53b587f219229d9c3bf09bd3e5e0d081d31f2d3f0e0fd8fc285fb04bc1a8848d06da0bf426242c7828e0b1a9d8c3a701be1c129d7c0ed01654eb61d7842107250b1e1639312a75741a43169088a75301ec03a82b2a1f743ec0e041b583be14fc0d381b4a74f19fc2a84285842e0a1482753a581ce10a483453a38c5a10da9d0c1eb02761c4a9cfc5f70c8d1e2608c8021002e06f47874007806a1e24389800706d14e760759374a73703b41fc917ca733007c1bb539782ea33c29cac35506e53c2679882b0812f07f47844095812e02542ec442387be4cc21c7c56508460e3a9acc0ed26b14e4e30f83cd272317d42ec538f84de4e360728818a7170f141f153898cfa426a9c3c3af071d46de0a2819a8e834be407e8740852301d48db42898522174414453858b32466a475c5f911d520ce41986f6a6fb0fec0448f9d26014dbe9b78402928f0cac4a34187a6fa061a9c1c0e320d14e0609f937fa5be44cc277537d8e8e20c29bdc1450232461c08184eea6f30094014847902b613ba9bbc0e926eb0224787508d8d2a12d484653738ce219329b8c0a9042202629b7c6031e1e101237cc37f0afa1be295bc0f7256d463e094918e894f129c09247c99f221f24263536d8be2) (ReplayFast.packedGroup 6 0x14dc3138f1ca907186ca4154c98bd617944b443d58c3e0f52936c12f24d9515e2f59456a98f14c42f387dd8da6185c10387dca98b1a143745129a25208ba904c67324112d362208443169952ce30a91e4a233180488c50dda1ba0452a4fc4432115526630a8f52952f185c54b547184160a32120c23104821762a32c1671a392a5e30a8a96a76318dc31a93b10d5909a614c8268a8bb080c14c940ea84b05ac8fa5419841e0ab2a02c32d12a54f1e1e693c6859f043416753c18c5a443299cc6dd06253d8e30d8f62a42b172427751f78c3652a21c4c3890aed47d633a9424a3e7177c36a51f185ae04048fb50eb8a6243ac8634387870e0d728e3c6090c2a2dea8b9c82d1ea54326013815aa1570f1431a90ab082d073e10981cea11b4324406505ba2f24e942044f638be247d27a6c20720b53c4e2c491f123e53a363698205152b0f14a0248998d163e223d9c6091ec5186630c87b322e6226458a86090d1616248f38ed891333d3454a86851132226c5968ab30666485254acf4d0da645cc3d98619165a2c5454a834b150a081c30685890bba14c476c88130fbe1f2c3ee943f23e618d41e18ae706be10e42ff8e8c952b45cc30c86310a1642347a6868522e63c4c23c84e1232e2a528b9c6190f66162429e86311e9a1aa4a4c90b58a6e169c6714e8d89ea100a3dbc08926711ece7a687b31646465c19b84f5238d1ece5918a4d12a63d342fc86830a6a1aa4a4c8b15056211c425a868f0f6e417c3d98ae6952b2c5425a86a90562293430c86310a1642349e08a85055e278414c833d1d191ede7858f4c8c3342d430c87b70d161b447a68b27156617cc8b9929f0faa0cd4a388af7150a2a544f0911f105e506457383c50fb150667a683350be613d437553c78c3e1144a32835b080545ce3458f4d0cea1a1419991730dd24fbc58a84f5150a11c425a8ae7297e0d9ca0c516d813e0d9c2f493c68f6f3d3459385f322323d342f989530a7a19d45268329040a17a482f8ae706ce027c8b69499162a11c425a84810f6e4f1e3ef87a30ece3d141f5940f0af210e49e3516d8a7217341bc949e9aab186c35294a88c3342d430c8b27165a487455946199e9a2c9c5968f730a1614245428af7162a186423884b50df22c9429b86851aa942d6a598f4d164642d41998ab2890b12d423886750f5e1ed4a2e8484a16b2c9c29a8f4d0d06355459690b509ea2b9c34585f312a61aa4a4c8337162a0ac45268471096a1ece04f87b29ee33dc417847b39a621ecc9ec915922da38ec73782c9298705746e35177867e185c1039176a16b254c29a8f4d0d063554596868b232e293485a89e0a8bb517476c50b5868242d47794d559e9a17cc4a986a90c3a3dcca4e850b0a122a1427284e315ee278458a82b10bb202e40a984b521863552a60c4731ded52fe30b86f0812b02540ad54b39e9a3c2c59154afa04613e28fac5970c89418e1b38f4520c6434a82dc619078a1c327a6cb2b20b619d4a57833b29660d145968a850d16185c7a9882b0e0e418457383d112a6452486386d50db2293459185df064e083c7a6877723ea18ec59354b3a9662782a5ec439083152bea5789e0a97717c477d54b98bee094aa5ac8210f5e120aa57d4b90d5252d415894af162a52ec25a83431da62a14272913ea9771aa415894b7162952e6a5794b50d520ac45598b15068252de25a8eb8a96b2784a5994af0d164ff452689532292206c76f94b10a0e2bdaa59cab3295e200e1a0880312a552c630a86f08fef15f43fb54afa0b62cb2a56c5f704a947ae19f914ea0b72cac350905b068e142c7ee88990a122c54a568af7243211c425a861d12a647ac59294a910424524a288a4ca3d71a8430886f9221e2c8a82dc67523d60cec1a58ab31656254c4f08a85065a054c103905b0db147ae595850923d62aca5d8c589176115b60f3856ca95b3ecc84651eb8d4219d44a98b15065a11c434791eb0db152ae19686d8a9531a3c25a84710f821ed424790ab1db1529e1959146a11b19d45938b15164a423457b54a58bba1f72966c1ef259951ae07180c294cf299c36a5419a8d620b28e3d41920f2442c01491c6a9473ac475a86ab1d41528605893d9011a13baa4fcbdd275e4fdc324549d8be61b92a4dc7af104241828f5d1eb104148567c091450d4248528b9d4990a7617548b98322a93311cc3539058a84700ec01c82d6a0b31a1433647d98f461f7c29885e72846416215cc87b0fb250fa15bc2b9056e1c043a981b2943b27cc1b38a1ca92f372c769847f1d8552560748f0ca89f3e74a2784eea8cb1144a329414a92739bc70481731c7552460f681d4952b185c54a548f8c12177c854548d8c423c7254ac61515293e0e3108f82a9173ac4754847f1b714f0e31093c2a9130edc26f548783de0ab20acc15902ae3d92a42ce731b9605a4699505f8d0a417aa41c5970c8d47ae3da87c1096a47aaa27c47908f6513c2ec51eba3d6388aa0ac5f508a250528f5c2f523d61242a40cd751bf605e472d547f88a20f34203547b823651eaa3ec3b506f551ee17a82eea8f30b4416382d69a0b05bc6825475a8ea1462a19d3b3077e50ca886c601253e4432a3bc3b706f551d63e587d2a0cb12ec33a943f0b1241943ef865710261ab2a39c03d0076155a832c67506ce4194a1f542588e2509253cc15d14f1)) (q (ReplayFast.packedGroup 6 0x3e220c8c5931142545418e861903221a1c33786630efa186c3ce909521ee20345488a3b1eae1362406d5150f3a19bc87b90950d0e198c406479d8cde2284345831d0c3212ec41087b50d623e6c3d792e7104a1c2c2c986870f3a21e4463c1eb0976144c1d48f1c8f3b2284345831d0c3220843da8f9b0af2466c0c8477d8d162a843be88210f6a51547cd477da12a299ca658b668b27228430b831d0c3212eca8a868b032215643378fb10de242c4416882b0a261ed43838f9b0d62477c0f583a9026e177c2c982f70f3a1df218ec31d10363b7c450868b297e2be453b431daa2a19bc463831d064e1b62463c687240e545218ed515212a0644343866f127e4ff49ff89791192231c36a85db0bbe0c7430d8b6692f31a1ca8a893f032219bc3318f570c361b542ef8b30927f5454450909515f21a1c56286030d0e54540c888a115f2425456284fb0cca13f44bc84f11dea0f449bc941b0112056c082893e92f319bc3308acb15a22ba430d8ad8927f1a2c33094ab125224fc4bc8991068602e47e0826b1c46070c8b54ac5958a25a44138a9095f354543438af9212a19bc3319207043e1b542ef880ca40f25548a48a4e9f83202c76f86f49f4b0d149f78f6d8582161257ccaf911421a2c0c8866f10421ed41a293ce95f30644450868b0cde2be4410881b0f6a3b7ca2186f495f322840c886270d0e198457c84fb09fa2b445748aca95f35454a55951895d3415ca54882c9143228430c84ff2a2d2b5e2ef91de914312ec0c895170c461a1c3308509114252a458b48a18fa22b5c28a431d863a3e9496481b91ed91616330943a832354640c885850c2e1a2c45086192a2a1a1c342866f0cc62cbc4138ab51ef6425436c86d515d2177c7e08b3127fe4ff4107815106764e4c7a98af9105a1ebc27d89e3162e50940c34f7ba40e206a413c617040e0cfc1968827295516162c29516914316143438b3703221a1ca8a8b2f0c261a347bd8ab5067e3d4c415870711413dee3438191165e3dec1a189e29ef7545433784bb28f61a1c34286631ef625545988fc10faa2be4a59818f13c52b6636a85df15b14b9e0188035091116162c28a8789fe18622c2d5150d0e2a1c5978585114352ac4aa45858d1a1a1c44e88a1097619bc41088250f6a1c2c7cd86b10b0e161478ec5150a2604dc06e92e6950f12eca8a86870cde2b5c54384bb2a2a1a1c3428663156a2cc430e85150f9e1c1c84a91df15d23d5c7e04ad78d0e278c0c78954950f51ec5974a43a10a42520c8c687150e3dcca8b8a7703220ceca8a8687068a25545218ab72956206c76f913c94873de4415870729562ad249cc4f11de9064653b951503221864343866f1e3a24e45218ee9064e1b6440d8edf1ef22cba521c66f0cc62b5c7bd85df0bd617b456c8ac50c42290a49cd5150d0e44f44158707294e52ac84a86632a3625a449c84fb291a474c4c889a527b625e2a8dc6871345546634389549e3b29dca8a8f1d2a323ba4193868b0cde48a436c55198d0e278c1a08ab49e3b1a1c57c819109fa186253bc687150d06463438191150d136653b94ab127d06460c884d91e3a545e3438b369e3b19bca8a84bb28f61a1c3318fa110561c1c84a90f71019290e78e8a42901b293c598948d15d106460c884d98d0e2cba0c8c687150e18aca8a86870d0a19bc3318191101a1c1c84a86d515d23c747e041918d0e2274450834b0d1a12ec33786611f361ac42c2858705ea0bbc08d84d9026e0bdc3bc8f910322278a26cc4d90a122c5aa3dc68d0bbe160490b44918cde19843e087b5092251ec35855158d0a1a1c59a516b85ea0bc25cac68b22d6226254cc60b0c1a2a622b6c0df0ad92e4e5c88b9b0afa2e525c7cb8f1725153e33f854eaa273b7ca4c55118b3e192a112c22507d1427621d83c52139153e30e86970a9d543e44c950d888611aa85dc17d1b113ec633c84bb0d1642ea145c3b10721084e0e682130515153e2f8859f264a40c42a786431f621b12a85c0ef056954262809318a64f0ef499355078882177c289881d0da9541638390c6a35f1a2c378475d9e8e425238ac1d90e291cde39b875d235d540e04080baaa03090c9ce54ff8cfa1b929a9c179019e4d4c7ed8cf0a9fb3a6c6d8847f1d2553ee7318e6f08fe36aa86ec13501f24372a7cc72f022953de27d899aa9eb15e42a954f381624f6410d8322a1ab12e48504f8b88a2187c7c54f07842a43522a8c09f0be21a1c2cb8efb0aa20d7c0d88f06a9e33fc486354ef8546094aa74c5f529d142d629a90b4a95719e4a55436b874a0daaa00c1692801520e2f89482a9331a4ca4c45458cf61512a3fc5f528fd3d1633d8f44a34f0efc8d34a738ce629ca974c03325d153b603985b0a56304c495854eb8bce4e2a90fc45b081210148d483cf267e487aa74c45b0c91539e342906ca9c301e4a704d878172361a249c0450082124aa6dd4db218d53962fc9472a7170d9c9c554e390461e8c9c554db8afa536a9c5c43b271553860388468a9bf182c2208634a9bb181c31a54dba10a3e6aa33c5f90d0612ec33a87af0f6a519a837c35f0af241baa33d4671f35536659b85891689535e10383129f0b17847c2542f8c161104a1754d5865a24c2a69c35306e935c62fb86211ae1534630f8436a99f110431c54cd8c1218d254ac61515292d56a638b54a997) (ReplayFast.packedGroup 6 0x1a1410083c7031618642b6868b056e09ac3a384fb17491d1e3da87f30402064433087f72852420215bc2010d161a143a381c30ada1ed43ce82b71ea620ac3c089eb151a081c18b815312b91e76100868b0cde4f3a3a3c6850402062c0e1856d0f6a0adc34586610b7e183c30b913d04d620ac3c083170e8e28644e78f9714591d1e30782010d161a1433781530e8e4f3c4d847478c2e25022b6c2b7105a44f226cc137033212467c782f684cf0f14a6341c38386099c19594d4856f0d044f542678d0a070c52a832912b9070e100818b03221a1433781c304ce1a2c4f588b511722d0c1a089cb23da4f1484584bd097e15b2135c201096a11c424842678d0a070c4f588b9116a0c9c10083c7031618640c8866f12ba099c577826b151a0adc255c4fb163d09ae1b385e70bee198c9e182a304160f0c8cc82550362026c900854484cf17dc3328663291a27ac1a0830d0dde2a341a6893907a213c427e905b1aea02e458041c384021a2c0c8866f0bca0cb488183411239062e100868b0322062c13381c30316099c196894e84cf136455741c3a042206c76f86f5068227720c5c4d90d0a2844567818b0d0a08041a08a5f0d161bd441587811de626320c5c685142213645678341040223b4478868b032219bc0c58b9d139647b49e2908b02760e9c2b6418b8d0a080426c8acf14220f1c5c5868b03221a1c34085f703162a6c88f882d0f6a070c1358b990afa080434586ef0cde1984133426b8d0a1a04343819104020f1c5c58a1109b22b3c2fb818b1536070c345911f105a1ed43308ffd0af21a2c377866f04cf0d34a1386ae83871a2c88f882f0fd2081c1a081c30fee09ac1338b99016a02e414a861b16ea115432384ab086e0f0c1e68b5483171a1410084d9159e28441a0868b0322062c0e9879d17321fcc30791728317082c342820109b22b3c1518663278618842fb8a1106821a2c3378661051a02d481d8647227a15e441688310f6a1d1c35782f505e2046c51d818a8f3b070c0e987f7173113663428b1104021a2c0c88a71218e206c76f8fa10de2185c26c43c7878e1e744638a0b14e3080434581910cde1794863910310360cec1a18edf1f422a047748f6d1615231e1e382010d16064433784bb14e21f747d890b11042063c3d787b525ce3e6c358883b118d29c60c882010976272c3ce850f0d0a198c5388ac5204a2a82562c50f204a2a3430b91e494e31a145a149cb8d1622648a692088f3b0f1c0c8879d10561c1c86389cb141528ee0a9898c94171a1458849cb878e1e74418870b10561c1c41681910fba08040c887b50d163e6c2c8858f0cde12ec35887af0d0a4b9c45c8f1c8f3b080434586850cc23e8437886f5223a52c42d9860506822abc55e879d1042477a3cecab70f6a52a47cd8579233629c226cca0b1f4a272a1e3c1910d0a0f1c415870713d617948ef89dc878f08043458fa10de21bd42d9861706760804342866f13ca27ac4ee89c709b2477a100c68114760f1c5658201219e27a2100c68113d21a0455d8681147608041e38acb0322431c40d8edf031e4474287879d0d0a198c5458aa18c4208540cf8e731e3613e243cc693132d0f1e1e388788fc313e476147dd8bca477a3ecc7e127151df619e831687d34524584882284031a041e38b490d022ba41008b2907d21a0427e8afe87d31a041f4879d0bea1a0433183d113d20d041a18abb1f062a2a1f4d49909f62c72100c68116521a045878191147608043be42258a3e13ba100c68115da2ba451d879d03221a0411287dd0fbe15140d883670f461794367853115fe294c30a83c50bee515c1f487d90402026ca778a8a8fbb1f7c0c88f450af21e74340861f08aa294c9cf82a315891f6630b85310fba1f62112c4fd032228ec2f283670fbe151429886cf044a2a823eec3310fba2aea112c7a3078a089454a4b09865e45b257cc341062d2ba641587070322431c51d44958dee1bd42df91688793518424a43c78d0227a434084ff165228ec58783c712b60cb40c7850921962c721e3c681078e142c57f43c78a121e7430e83c70d022c3c27f8b2903220ac458e84b10792427457643c9881e27a459486630bea0f4478d8f8312b6067c8618a8b031e02e46b143c78d022aea15bc6170da214c43498471223e1d94417882d0fbe531c40385451e8a0f241e381e5056d26d623889b495b320bc88e49b58962120218ac32d02a642a432c8314914311141f580d70c711e76342879d0d022d1a3cec191218e26d4450860910363b7c37b868113d20cec4da8fa10d0e1a0488e8a8b0f3a2cea464c5dd06ce232484a4ad1aa0a20aa565c68112b52b16545911d13d12a863408afe9523182437b49b5936a1a0457f850b10f126d634089e90d022a4443c84ff176e26d40c78681173628ec43c84ff176e064486388250e16450c2848ba89523064451d85e50d022a442208b0f12b6477c40e8fb4952321e434084ff165129de2bd880894cf11048ef881d1df928ee3408685168d25e60798468927f163414e48c99ec25132450c681168121e63408b48901b3d147f886d68f3b4f5c2c2477d9046431a2dcc0f902624cda2c9c7810e0e16e418b41918d021a1c0c88b3289b342149e7431d90421ed441187e90d1a19bc330855f28521aba0c8c68716125454450868b0322177c8ef881b1dbe)))) (q (q (q (ReplayFast.packedGroup 6 0x3b640d9860b0c1a0724167832705820d84283822086c3182c2df81910bca062c3378a9917023e942c28acd06764ce2110c18b0d0a198c5bb8ba7153e474c7d283388393182c0c584fb09fa2dda0d9c20110461f2c16281910bca06cca6f861910421ed476c88ec83670804002865703120b1441087b51db21ebc41187cb0fbe0f1c0c581910cde08840d988ff11ba072428081c28367179431b863501be150c0f0854106ca00cc16687130f5a112425d81b30d65088625f94590d6507260c586870d021984022891311fe23741c591210c4a3b1c2ce41b38bca18dc31a80df0a8607841e58540800b06442f282c50cde208c3ef854106c20d942a18033040220843da8ed90f96206c16686cf031614c435686af1f36070c25f847d061a43ac0d4855f03923d7431a80df000a06cc22482210f5a23fc38941b38d5a12fc0e18ed90d9e06cc27d88fe800b179431a830d000a0f2e9b187790ad908862808606836718d406f803327621c443808757079606cc110870c8c0f112446e8fc88abf080441087b50cde0b1435681c31db20f1c18e41c9878e208c3ef81910bca0b1433785410312080441087b50d5e1ab425f86cf08fa43ac0e482f508fe070c76c831d0c1a062c27d8ba7153e50e40e993191b590c760c5831c8393064416285430352080418681c90e2e1dcc2b6418983220b1410088210f6a3b641e3818b0e8e18640c48607063906263378191040220843da82c510461f7c2f2868d0a821ab425f87470c320d9476c87cb078e062c0c48635063b13ec5d5418984021a3416288230fd215741be855f10421ed433786ad095e06443ef9081061a150c40d87450316199433092e901a6037c06e8f5d14622eac256831d02360cec0c4457383221794162866f10461f7c2a083650a8620843da87cb0fd20b341e3818b04022dc445c8b6f0d1a181c7b490810d5a18dc31a81d9097e037c97443c7858a06444a082cd032225041e3818b040222e45b787470c3215cc40d90c68e8f1a34a6d45738f7a062c1e388b916de0b142b984fb16b915ce40484fd16a115be7a287df102612ec7cd865720cd0f1e4a082010e8e0d7c47881c30c3206442b985d70bea0b1433785e5059e477c412870b0ade100c1e384068e8f062c3428b4b058a064433789ce8ae715cc3319393058a062c10081910d0a19bc78d86050c361d1c5a582cf838618642f291df104620843ef87af0f6a150c7cd86b30362195c17a82cf09051d1e162818b04020644342866f09f623c41af8747139f1794a7885408e8f2e1c5e08747175d23c62fa88f08ae71a140c58b4b064e17d416281910cde179481088230fbe15041af857311e3116c3f0c3d109e2100a2b9c1910bca0b1433783272042208c3ef854106ca150c01988250e1620843da86630316080430c81c31f361acc346830d1e36186c4898f1c8adf10e428943c78ba217d404580ab27690b361e38f4485970cb44af42c5840206442c4818b058a25042b78b710afa2efc5cf85e50af242543dc882317561e8c8908b83271623c430c42c5832208042be818b167e0b1416682ca8a330cf482e42cd928215bc47888b88597062c58942c58fc208044a0856f1172062c5c690e7104a1c2c34386610c3615e42b9835b1ffa064434284f9131e3b0c29f8e7b058a0b2c1668f2f1d463acc6e585f70d5605ac28c864292cb190c32280f308cd1f8634386610c3615e42b9835b0ade22e40c886850fc1146621c85188adf0644100857d03162cfc33085790ade15cc30d89648adf15bc4b2c20103161a1ca6c481d8d1e42422b7c68706b60f442bc86610bea186c7fe856f103a191c20381d3246208d4a43481d9282062c0c8843908b625945c68a13131e20747da4965832217941008619038648924a0c68503162d2a478c19104021ee4476c18b09f62c8245cc68515de062c5788ae3040206443308623218e2084a548509117227c240ec81d218d231e0c790b29173188c28484ff0c32070c8638821104a52a43858ee312c9122625f810f09111fde43f886f104e20e23f0c3df06ce1f823dcc4b50f3b0d9c84a87b921a515b618682f6895750fc1e3cff121290c362c881e30a8509ae972873a838712ec30c418b861a09ac0e18201078e062c30c81910d0a12ac56d89cb096a13ec56944ab861a15b43ce430d861a12ac3cec26b04021a2c3428fa10de2185c59e8fa515191d1e25a84710df112ae0c88201105a09ac1e3818b0c321a1433087470afa12aa3a3c82d0f6a1fda2b6c685032208040c583c70c3209ac41687b5168616243fb44ab895647dc59e430d84d6070c3428abc856f2b447d0426b840206442f283c703161864345866f056e0c34863910310420cec13584fb16310c3610081910bca1a2c337830d1f421d1c41642b784021a2c0c885e50cde0adc186c33b22050ade0c582010d16070c1e3861903220adc410882d20421bc419386150c2e13f453f8ee915590ade0c582010d1606441e386190cde1ed413593cf056e2b4437842b78c2e13ec54141c384021a2c0c8866f03860adc2f290211f464dcc410881b0c1e1ed476f86f506760d044e393cf13c90ade100868b03161a141e386190ada1f04377830d056e0d343ce81a106fa4244255479d8d0a08041e3818b0c3215b43da81910f3a15f43fbced909551e763428b3c856f) (ReplayFast.packedGroup 6 0x704331830317860b52610c3bf17492f0e8d28b7497532ea45e0c16902be301a5dbc1ff14752e960fe8572970f14d429d8ac4967f2cfc54c85cd0b8e19242a1929f0a6a14ec59f8b870ac2199c51d81ff03e62e341784b87974a2a6259fca990b9a171c59f8b8701e6190a5c3cb3f0a8622ec45e8a990b9a171c3318b870dce1b943218acb0a4e0eec7e192a705a92e1e59f85370a6a2cdc5c38cdb169222ec45e8a990b9a171c321925703f60c047f081c316252cfe29a85430a6e171c33181fd0b5a28ec03c83bf0dca13cc5968f3d2489150e2a18303169614d459b86770bca14dc59f854305ea2d248469080975f17342e38648973b500c89f8338972f2f6465883e1196520362f2880c9703494460f4b6f83820af412a454393da2e7432d866705de257c2a1866305aa2e5c5d78fd117022a645db8339157e0d345b78153050235a45dfcc2117de05e461c4bb78cce14dc29d82ef0cb60c641a281d503e631a461a8173189d2ebe33182d0975340746044ba783de1fc25cec54317192e5e5cb8b75027e4f8a5cbcfd11532199c2e685c70c9203c45ce8b9705e12e762e385cd0c8a19241de86670a6a14dc3318b9d03e6053436385ac973b173429a85c70a6e192432283bd01e207cc8ee85ac8f27078c0f38c6e8a8700ec7e88a990cce14d429d8663173a0b4c2a18b7503ea03fc0e08f6505461fc41768f810699150e5ce81b11fa22e0454c85d50a6a14ec5d2856125560c8c29a8b3716962afc2a1879310420b2c8104ba58b9a171c3224b9d85922e0429a8663166e207c5a54b9b8a5a47ba5c5c6670cc61b1a5c0c6670cc615e45c086c517150fd61fa8374973314d429d803b03ea3f1c0e04b8d8cc64f925c0c5790b8e2a642e6864517022e2e29a8b370a6e2e1e59f857d16912e0645e88bb153215e45bbc5cd0b8e190c6be80f306092dd633385370a760bbc138865a96e7317c6294b6f8baa171c898825296bb17542e3825305460aa43f84acf877e103226cc0db09b12a6654c8b4506062b3a59dcc0f08fe325a56dd27119bd2a6633385350a6e198c56d85a712361b1c54c83bf05e22cec97e4b559902328c1138be8967714dc29a85a70cce198c36385c71676146ca7f4b3b8a6e14e429a85a70cce198c36384cb267e15e459d851b095e174c29a85c708062cdc5a58b1316422bc433b9062967714d429b85a70cce198c29086c6963307cc3f84b098a6a14dc03a80730b552ba629a8539267d2b6e5a286670cc61b145674ad38c66328a567c5350a6e2cdc59f857b21692b36333827704e60bb2565c5350a7608f4562c1f503812aa6204837895431b1c1df8fb8953704149614a998cce14d429b86630b4e07cc3638a87877e16aa538d273192129b69878a5f877611b205ac621016928ee1de85729373172c2e88644936726cc4de85811371282e310903493e30eec7f084de939f0eec7e249418c12177c9b949178c322ca2489ce731da6144476748ff8d7e3cc2476c8010fce202246ece7302d2057c6e591871c7d22e6033806309ad225630f804d008e0f347ca4815878a47ea409cd2d1c72058c6e247d98c2a46ba3dec67d20d91eb60bc8e65082239aa3ccc4111a8d1df62cd945a816b17dc1518fbf0c9202d4a5e47479eca00143368479241e00b23a2c26f1031061e1a181868e2b224c44a807c8e1b02b405985f726011c0602693608df34b7c27746d38c021bb2359c14122651a361958205067e1a1e30b856e8d0b17b419786d687230ebc1c846818d263d4a32bc6530dad0d9634a83648c0f00142e9866c8b3b531c417458f85323e122c2c53129490fae103877c87cb0fac2db83e48ae714dc29a85ac8a8b42547f885448adf3d242b7865322e915be7a9864f1e9115860fc81c08abf08641924541a60202aa25fcdf702f235ca249c349055d0d963088560863b1a4c326430d86624ffc885929520f10b16044802c8403001401d803905a90646a3c800584020c341b28005032219bc162831d150d0b161628685204a0d94100830d0d02122c15884b5033e39ba23ec18f22850f2e30886f8863b11c434784b50bca1f744118821104a1f7c3d787c10f6a1c2c18e92e709263b6471185911e390f1e2c4857d16710e2e021871486cb0014100830d150e1a141b2838b163e080418684bb03221f74412870b0a2a063c4a8438b8a1200121b2c00506c314244ef431d86ca163c2a0430d93ba0c7418682c5000a1a0428482b1033e39bc0c7894e863b080418684b9000a1424582430d858a2c1a167c7df0a850b1627f800485833eb4810418b8d1e3ce2002c18b000a2c4a110c35f11e107262f387d91e8906ce2fb93b883131b4c7a640058d0a062c00289bf040206240e18619078e1a140c8818b000a2f0c2ee8a37058a063c0d98baf0a0e2e1ca6f844128e906ce0c78ed9102a450a0c4c18903221a141e3818b000a2f0c2ee82c5040219bc27d84fd175e2e1c25a868f27b63b643058f131782204c405835f0f961e6431b8635212210e41be87e10342180c554829914d906260c88685078e062c0028bc3058a08043378b730ade1f5c30c84fd170d00160c890c7032217941e382c5031608043378823104220943ef87b50e16150c2a08ed900660d940028917063a2eec0e186b3061a3c72002c201000a19640c4857303220b1433788210f6a)) (q (ReplayFast.packedGroup 6 0x30467da8cc502d2057c60e8fb1189d212e7da8cc5109631340b4815f18223ec46204c4d998a02ac5d7884b15523ed406a802f21f22f748078ca514e301147f1484b95523ed406a802f0cce198c36490f9198a02ac29a85391096313460c924b06f20d6c03c83df1992461c8ce8c4b0e3e057c5384c4d998a1aac59485350a7213c41bc4c33982e461c624484b95523ed406a802f0cce198c36490f9198a02ac5d78bdd02d2403c61986ab10963f8a619cc4d19912aa67da90f9198a02ac5d78bdd0a6a4a14554927d186632a4626835b199131360f58fb502d203540178cc5008a467438f802f0e1e1cb429a853906f20f7c0518009022130ce7da8cc501562ebc9428aa924fa43e42888ca703d62ba62728ae897ff403c6624ae99f6a05a466280ab175e0354960905d010600bc29a8539233a1c7c84180a295533ed406a802f21f233140558baf0a6a14e4925837906b601e41ef91872582020c0af80a30e3e2aa48ce8cc90a22331a554c3f503d64afa055ccc524c202aa22fc45f161129c6051936b01062ffc64b8c4a932717342ea85370a7607c40ea8f2305b203cc8524991858631b463b848d05be30923e4cbd105862f5a055ccc50a6a14e42e380ab0ba62aa21fac1eb03ca329c1618c7881573ed466283f50156037466940ab95d202ac66f47519302261c1bf8972815729c429a8cc50cd602ac1ad8fb525660fd45748bdd24a6199c66c8c1b199600c40228751189a3f0425690350f911d4629a8cc501560d6c6658045183600c466c83f519a629c494983df1f6a4acc5748bdd24a630cc3a88c01238a46749d081df19560b7c647475182ea1d423e4c5350a6e264c3e48990986730cc81a8fe894e33314055853506b62ba41fa8fb514e22b6e626815d183529c633586671f8212b48818a708f9315fc2be87c894e3334c2e685c7183605ac65b95010c8e2b6c58d40ab9f92461c0558fb5057e29c45f6cc4d02c232da538c5c701560b0c66283f515d22f747da92530b9a29c43238fad17da46948854bed8b9a171c66283f50c8e03ac1618fb521962fb46368f85010e4bcc15180c09f0b2fcc7c28bf497db3d1416f92e117d93eb66278c4b187604e401981e51f0a30f47a28bef007e3f8a7c2c0331f5929c65748a711f0a313a7d6c0431fc529c605582c3198a0fd45748fb524a629c47c2d45f135931f60248f8494e333141fa8bdd1f6a00f429d853919b6452409c804901fe432c0168087180502ae66283f515d22f747da9253007a199c29a85370a7614e433186c921f202ac63e914d135a012407f8c4f005a021c60190b32196096c8828ca1292229c263eccc507ea173429a85c70a76198c63e40ab95d233141fa85cd0a6a171c29d8663015631f632391051f5a0b42055cfb521f233141fa8ae917ba31340b08cd319be32ac65b908b03d60b24055824318fa021c15780331802096c01f90e9272d3eb605580211f59453694389ad22933ed46628537186a42347f4848b1db53f267e48cc4a28705d49af513181b603545ea510b827204ac6184c89808a010c6445103a06a332a87cc13921c304dc65450cb807e3ed4662853702ea42cc0ca825b0e921d3c3929165081e3cfc3f88f91006631e49af8c768fe3075c3f88c6ca16705d49a19396a123037495e475188221d42846cc4f19aa30d4a1b8cdb258e3332845c6670cc61b2492c8adb16812ba65748cc4a10b03f4936508387be0de283ccf450cce0bca836c5cd0a6a171c29b85a7174a1922831c64324ed3ff60a28ffca0bb14d41ad8cc6a0b714d429b86411f7140d666c848d18651c9e19586d6890f11c424340a18102028439392faa03b03a48db4ff181d23fc2569cce315a6335a807c53506b53ff6292903e9fe3148c8164fef9df21fba7e4c07924950fd629a8539076a0fd27e3c13f22653f1629a853901120ffc870933c9f83012408282c49f6b3314635924b00ea01e49768ce09f6304047d6d24b1f4b01e408c4fa38cce19ac024804d09593e6e02390f89f2f077417d4f9587f213e27c7c3bb254d3e1607f8f649edb05149764f6987f24eba7a6d28f1e1d3d260a2903e992f011c64b43918a6e14e41c842c58a7614e401b82c49e8b07bc13987f09e73179c8ff4f1d8102028278dc27721113c4e0a593e2802347242ad801107093b8e3318acb05a53b1e09687409bd3021c0554dad819e036c5fb4d7d83e628ea658ccb102e605d45f64aa18cce14d429b866315421b126b1c077033532ce07191b69963308c0bf8bf0992f00e429d8539011e04040164c91829a403a62fc16917a12e365c68c6097bb2f741d583a919a12f768af8cda975f14d429c9242971b31542ad8c6896e72dcc6714b7797ba2f8c23f8bc896e7324c2ad8cce967f338c662853f19012cee5b98c6885972afc1658b4a94af0cbc52b480d8cf6203258ccb3b19392a660ff86670a6a14dc33190831fde2eba2a1c5431532199c2e685c7167e22f445d8b190c8a2ddc7e94b198a864a7c52b88bb117a14d429d8b3f1532198c6f481c10b9a171c2d18c5f0c922c6418280ed16a92c6654c8543167e4a7c29a853b0cc637a40e08b8d1532171c2a18663167e1b942e68c5f0cce1b1c8de8b2d253e14d429d8de903820bbc32d89ed16320d1455f82d512be067c98a923e98bf2a6459f85350a864a7c29d86631bd2) (ReplayFast.packedGroup 6 0x30e465885351451015601b853b0a723e6a007c31101ae1aac38987c90d920e440078c991852035c64e848d0156315c06592a101ae03345fb80cb00020d7c6078b191302058c04e8c3f0f2e103c834400f96ea1aac18880cd0156032c0078f451e1a2fc2007cb750f92112438986c907221aac055805500b2015c06580010e7a3c346328c55171a31841a8848d070a4d2c3cd800f25c51cf65ba86ab0156032c7868c228d93199c33586c909591c4e35580cb205a02ac63546ab86221aac290873c8d570c4406c86670cd61c4c25685010d56335a389c31101561c4c3e4899114e2212c2928c2294e31494632499180020d7c2e985c7081614ac635484b8a1e035c06680ab00aa016400085350a6e14945f88c5718c211247a28351091a2e341c28b5917461e541b387c509851f26188873d81b2335a389c311019a036429b853907220e542198bfc8d930ebc92d431181562f3c1888be101be2f5438986c90a3e2f92389c14b16e91b260558bcf01960672188c0ab179e14940cf40ab80b2000406a80cf01561b249488bc708923d145f38bd30e262f7c1a8855b06222f2c9d28bcd01fa05cc3e4884b070a1cf492e484b8e262f7c245848d17c614841dd91e28f931b2406a83111796016494880cf178e02ac7a28bd308922f9c3898bdf0ab64e945e681730f9200041a8804701962f24425848d17c60eec3a6484ba6921fba188c0d50d9202ac948844917ce033c5e38f4517a61c4c5ef855b0f92011c54d83108f93000429a85370076264448443118d92035405580cf178e3d145e9929108922f9c3898bdf0ab6175429b8bcd10962f641918ab706221f224c8c53f17a1212e36480d50156033c5e38f4517a64a442248be70e262f7c2ad80010a6a14dc5658bd10a7e2cba3e4cbdb04ee4dc2364c0ab0a6a14ec3318037220a1b248488de9010e1f2463e82d68f931b2405590911e8a032c33382f3010e160a3a9d1c30ea51b2606786c918091e3621086aa8e9b3f0c5ba4713884a1aaa364c087015610a47cf46ab8a6e14e49c3458384ee0302224c3bd20b50d6e1a88380838b071408e40ab81b603746d691311936021c94d8c9e80b70e7c7c84001998a43bc66285350a724cfc7da85350a6e14ec355800103ae0d6c02d8cdb089207a40f281df193a3234882874d0b06075202dccc5015614d429c928d00b50fd629a853b19064414636405b80020fd40ef835b0d5633140558baf1f6a1b24645851100b51b267da835b00020fd40f286ab03ae07a4389874d00ae0b7c364474da4fe2b2c62f8c0a8e27175429a85c70a762dbc63746c98a6e14ec0ea825b05b23ed47a2858318162f4463a8c2517e605eca818ef92571160e29a853b03822b2c18181b31359016e2c1805b00ae075c29a853b181a320c5e98c6d184e05a40e0821f231649943a58c3d032a05e40bd8bf5089a321a2c1c05b00ae075c29a853b05be30345e98c6d0382087c0b4858287eb0d6c000805b00ae075c3558cc501562ebc7da85350a764a1460e83f503820af410f8cb902d61b245f38583a3164c72226c0e51e350fd602b8fb5198a31b43f88c7f05b2096c0f082df1986328461a817b1e8a4ae4601873926a61cac62795031f8a2f9a1adc0010d5633140558baf1f6a14d429c928d0586051c1ad8c6d230e0b7c22483f5250a2f9c608908c87eb0b0c63682df00ae07941fa8bd11322309461d851102be3fa2224ccdb03ca31ea000c6ab198a02ac5d78bdd1f6a14d429c800119a21124946814717c6461c6258f37234a30c2224c00117fe33242268fb5198a02ac5d78cd101ba336c29a853925663064018919d0e9a0de41ff844917c5113666280ab175e3ed40c69244800333140558baf1f6a29c40008cc5109614d429c844d06f233140558baf1f6a144409c83ff15d22f82226cfb5000214443558cc501562ebc5ee8bff155204e417a85350a7249f4946814706f230cc3e48be107be1c3c7eb8bc28003331429a8539210633140558baf1f6a29c40558cc5175e2f74355884b17fe00045548fb502720bd43898c2d0f922fa4387805f1fae1e345e1844d182a4a54623444d975e301c1618147249630cc8c3807500f611342088c3b17de18c43198c3f056a3d14159821f187a096c2c14c07881e305c603844d082218cc5f5906b181d30b694c8cc48e2702ac6628baf17ba1aac5ff8aa91f6a04e429a853900621c4c3a68449251a2fa2224cfb502d20662000caa91f6a04e417a8cc5175e00f429a853924960de4033807907fe4a443e4870f00be3f5c3c68449198e2f845e18c33189205a4051936b00022ff42468a9b185d2f0e0af932a8f9300c4019802f0f922f22554cc8905be30b2538c0cb21224a44043933c9097331429a835b1f6a33140558baf19aa0374942813917ba14d429c8ccd008a1b245f3802f18221c3c02f8fd70f1a492c1bc807507be028c9b5844900fe4d1460146c9998a4a6405546ab998a02ac29a853914e2212c355928d17cd1aae66280ab14e2212c33386630d923ed45d785350a720de41ff8be317c22f5c355851109e22ca2538c6670baa14d42e385370a76075c53881e903d607940ef8c9518e232140e08acb1dc646947964a71995a079c0f18ca118fe2f0c771484b95523ed487c8cc501562ebc5ee884b18223ed406a802f198a14d41ad8a711999))) (q (q (ReplayFast.packedGroup 6 0xe401d82d70662400403480150f2e21bc41c850b018a22344298763017200da3b1c06900d6001401c803b05ae066c3cb86a109560cc480087628f2f0d1c3508005007200ec16b8331095621bc43482991ffe22b201bc039006e33a40b48d368ec7315c3cb866d09ce3932398cd8b1d7a099474345758bae101a1e1c4ab10de0cf44294019803222da10ed0190b361a747c6901e80331c4c1e184ab003200541998337043a400400287630e6201a4036806f201215cc2d885f30c3a1fdca4e43c3a0121d8c255833720020f0c2ba8731116621bc44f83c7115a21a414c8e9e8aeb3ecc2ba82d904011fde32487f90bb11e5e01c803720351d8e12788ba8de713cca7f45e9800a47e21e1c5f30c3a1912127d00911661a2c2f4882f0f960f0c440873110ea185c456889f0bba162431b8299049e21a22f4c8ef10e915563e5803b007a51cc2aa85db27990f0e3cb88b710da1fdc398889f0bd217cc3b1829510ea080c10f8617095600dc00a801900762d543898333043a21fc19f86f30caa202c1e190090bb222cc100861b05ea4204453476390da21d43fb82030c2e01ac034806d00de001444087310e260ccc44f883910fe0cfc379876310164024a0788b30402221c345867305ea426c38ac6b103861c523fbc7f70e2523a62f988938cfa1b9a3fbc7970fee22da440c797116d1fde19b8868849f12ac034806d066e0acc12747978fee1e5c318888111d21c4c804832711ea224a474c4ab00d200dc01d806d0c06083c1598252910321d480887972012220447b88e911aa21ea47bc8870f2e425440d8edf15212206338867911d121d6255886e8d0f0cfc34347f78fee1e5c2ef84ab10ea220419f886d0d0d23962218ece8efb186c3be4687840e1a1a2b7c32b0add1e5e3cb88ad11ca1fde25587f691cb23943898331064e23d633c84ab116621bc434868b0c2e17b480890a891df447c42948e5895623bc40d8edf11ca21ba477c03d1ff2431c44f48e5a23a214a46ccf8911ab3d1c8f948d19e023b7c1a084948957402425548cb8be653fa435c5ef1f31213634e919b0342074c36091cf05e11f2634c859b0d85140633b906089571e5c42687c90a0222cc01b803d09560adc40d8edf11321f6443585792336243c46a947f11960d9c3dc80010e7a23da435c7c90a0222cc34584ab10421ed433886af05ea0802426c7c90956206c76f8fa10956206c76f886b109a51a4453484d91661f24255881b1dbe226442685790fb220843da88e51212234476c8f7d11e912ae28084ab0bda22cc33886d710db0c9c389486b8f9222cc44c88ac909b00ec01e919b121e24242f88552895721a480688ad04161f2428088b30c12177c25592ad064e4dca255c7970a0222cc30185fd113e12ac4434501916e140444385ff006e00f442648639dbe1f62426c3d109ea102a280c50100de2134035806d00d21c52426c84d00d601bc27984df00d200e401b803d04023c34a7d8b8109c2139482c82e11166070c6e38e091a6238ec07b816901aa0212426cce1000a21aa280c86d123223bc431850111de246433a884d0f921a2c01d803d201a245444c89cb105a24343da85fd29ea1ab2436c5010f92246447789170386543c48a900d109b2134436450180d601bc48c88ef07be00dc28084df038613e46974501923223bc2808863896a13ec47d4501953601ac0348037002a01bc69784db0a461484280849b093e218c46c80c31a021eb46764a9b806e146c698484d813e2132538c04120e129be3ec8f4721cd299e7738eef0fb1205e89f8f7d03a61a9440b4a4388864842514c5f10aad27562ef86da9323384c6ae8de69307177c533486b80d600e401e806f292e3cc426d484b99ee36840af8d948f933dcc45d479b86fe3d2a3cbc06b00d201b403787148eb717942f6886a8ea719ec833474d94863b6239ec6a7000a5112398c68329c91c4e00294228e073d1c88d46c98096012433482f28d570d4402f877123120e022f3c53f26ce0daa26cc0e709b10eb61d694d289b30ebc2128468872300bc01f923c86234efc39892ee838f2a3c05bc34114dd02760029312810b05cc095926280b33f640c9405783ce136202ac9171305013e11a90be8027179c915400f986e004c0078525033e004a007c013001e015c02a80cb009d015e000835f0ba6171c201931b19a6034c600405596ea0164007866b00ae0154272810a80b3004c80e800e80af4a8c5fb80d31935013e28f8f0c8027003c05585350a7602740558311187203f402c800f0d5602ac61c800f006e032c29a853b00aa2fc4068808518ae44142248c53009e004c0268391075e1d34364404f8a7614d4882800106be112459d8c3900aa32c401b85cd0a72012c5d3802d227e2754494832d18b6090c9be93ae802700040558c6106a231a40278057006a31545c681a700261c0c3b8875b25ee02dc0e3431181561c4c6318311001d1c4e05580cb0e79016605580cb00b21c4c631873d81a6037c5f88c571e3641e2389c00f00b202ac188d39b18cd016600780ab00020d7c29a85c70a76198c188871300aa2fc40688c57220a112459d8059253e4ebc1fc86e48e270c44055800f0d57008494d8c66862302ac00785350a76027663180d301be2fc462b808725e6441410f80ab18a63d1462a81a700ae032c3a9912480b3) (ReplayFast.packedGroup 6 0x3e040ab869d0e8d05c645886f3112219e40b888850e1213f44454171912220dc33c88a5005e00d401884f109f6225c24387bb0f5e1d0c410817120421b5c0a8889d0bbe13f449c867f1156222c334847b110600dc2cf837f258a36fa384c5eb11ea3d8436b46f3916a22c438488670c021bca384c891271219f4019888509e6423c374889d064e1c2441b48fda34a0b5247dc8091ece415a47bc59f200523d60178035281521de0c0812d10ee4b4479048f38202056a00ac015132523be00a8c7c91cf00544e748e1802a2a6246fc01513e11d1e00a87468e030054380454f802a153a1eac01507a90e2600a838891b70054a2748d7802a411a469c0151d31233e00a8fe0919b00547e148c3802a4862460c015241922fe00a90fe917b005482248bb802a410245bc015205d0c1600a8304916700547f548ad802a3f523f6c0150fd9229e00a8edc913f00547db488d802a3e4a444c0151ed5221e00a8f64805b0054016407d802a01f2355c3990d55220e23c84730729188e315862303a9220600a83bb1f5d21fe7f9818502fa37c243bc12d0239021607e80848bcf07942f344898cea12221c5c0330715214e33b88528a3319e428c4875a472000205bc343016d1c9e2f6872690e704fc97646738cea43c2051c6730145001e0948006902f039c9a6435b87320d6a2c1c0e50b0511d61a28816870f11d41c3486f819a540a436c0050cd90b4600282d085af001416b42d3800a0b4a434c6630cca19849814865828e0524365485f800a29ca42ec5f5243d214e36790ea909f1a4c84f48398bea4f1a40fc005103d202e36794568e3f1b4454a4111800a47c2051c68b278900662f0944c801b00541df81fd1fa9001e07b811080070f84003871f0146000c00680188ff30d5c99f4797847e4e72327c9eb13a20cac4e0447d9652186458341a3869618ac8884159802a05647ce419d808e01340d183d7086e187c0ce88ae87d7054c1f5419d913606740d188bd0f2e0134023885707ae0dd400f80670ff23e8441588310e0e1c2c8f9880b0806193c47e884f08fa23ca405c8bd0f2e215c3fc8fa110621c2c40588c3107e11f446047f98346013402383d7086e1894454464f8ff21a0c1bb419d834622f4026804710ae0f5c21b86250cde193c0ce89031f1220ac41887070e1620e448887f91016233241ccad711cd06760d188bd009a011c1eb93a306ea067443b8839120e19e447148398ca6193c33786ed064e45dc1998882833b193c45e879710ae3e24418870b033a20e440588c29073193c45e8f8910561c1c33787970ff223f456b88e0833b193c45e8f8910621c2c42b819d1112202e2218852833b193c45e8f8910621c2c416866f10ae1fe4329806300c20674405804d0092063c7328def091a1452405c8472856213a3fcc1a3009a011c1eb837508124e8c00e801b20a21fe419a815b069a1b2427747f79c1636240bc8e728f5b382c0bf8d888f3305d46a347978a0e068a1bac5c50b9210da0d1c37511be21943d6837511be21940238799034636221bac7f70f2e007c033880b1072218442f885906ea10ec42e884186ce3b0241cc7f710720f444204839901621a441c8799809a011c02487991c0120e641c87971016018c0308047033a20fc0c781a31ac921a63d6880a90bf0f443fb884180c2006c00f806706ee4dba41cc797101610ec3d6c04700921eb2405c7f70f2e007c033885b11a6202c46d883906ea2102429c047009238146c181790a2d210645f885b00c601840ce88412512063c68d8e6b07c2398241cc01f00ce0f442ff90de90172b44026911d1f42235c0d088728f5b38146c181a380c6018402681a30f591fde29a87e78e7a14323cbc8cf0a1a238c239885f009a007c0248067122e1a6c25687e70f2e1fdc92583770cfe3cc23fcc06100363c3a3fbc3d100c2006c9b74797803e011c0248067118a0dcc3cb836712023fe4482843d1b0605e470247e790be018c030804d008e01240ce8d650f5a37ba3cbc04d008e3b046bd84111d7d1d8e031806103451d6e56b8f470f651c567c5902303fa11442fa861f079a505420180eb06be00047bb8f8305591c4e0a492a70e261a6c26b471382924682188c1a70621157621a842f0bb10b5600282d48aab15540e18b290962285a2aaca09140e12e450744ab82824b7c8c243c39dd610d49c64381a076031c061846d08ce0244310939086db005499340bd8e561e3c05e800d07010da61a8839906d90b0601780cd0e09093e03a80730b5d08062ae87e7082d0666018802f19e502760a4809c832f0c0c002907305aa0cc479740c58c161f2c3d4843d2155025e6dc81691a4d01be1d1836880db04d406e851102d6065a035cf3b033101a6097811e807b110c21e8ac88077005403e8fc303fa1b1201cc01501e6025c7e186c4806f17c42cf93a6803300d41f083a121250056100801510fe006432c83c30071006612788bb0e260c9c00c80370cee179436b88210f6a13fc80482f51166006401b867700d601a4036806f0e2900e63898327002a21fc255886f040e006401b82c1062500de00a887f007a00dc86d889e806f00ec01e80371e56227a01bc869006e402400c832b10ea0064002889f116617c433888ad0dae183414c8555104500de00c803b007a176c795875a802b093c45d84ab000a)) (q (ReplayFast.packedGroup 6 0x32a68778ca4991f323c692815f1c55323e0b08c8e994f05740b48d0a994b171c2e984028817171c2e9840a92ef36bc319897699430c6419c4c9f92620a6449e410b8cd6042a63cc1651c3527f698d888693df27bc63c843d13f932763188888993705a44b04c0b8082302a64cc07500e2136a64bca9b1bb9188e124809d05a906ae0d5862298f724844918925124e260c4974447848a405a21fc43f088e27f25e5d02b1b36057c67e484b828631ea3fac7f510962f2c6828d929783274419689ea97532ea45e78bc1179205745e64c8f82da3432646cd1b02ce386a645d2af18cd10de9248436990f247c2218926990b27942bd89e299070b241294c7f83d604dc7a142578b8e175412b4c7d846a091c2ec4b5f969a2de45a6843d16bd31ee09286a123ad31de9b780ac98c731dc6318da898ef50240b6816b19f9318ea008d1a96cb16242c08b64939f18c463149779ce238f40ae8dc892c318c44bb89cf08822582631d269247531861d88392971b058c68c438380022e345f88c6318c20e0c5e74c299852294a125c24b26d1291e53f8299148d2d3e5a78b28985f30bc63b4c0b808a302a63cc9ef13e531be637926f166530be06d8c2e98ef30bc06f80d71a3131d60188033005e33d25e3c9c7053227024c8c44108862b82443cbc71321042e085888698df16249354c6d8302384262acd5102f2375a5e1c03501ba31525d8c0db176126464c88bc31a9606146e74c6984de0aba60acbb101be305262fc0cb08de30ba62ac3a11fc502fe1608725017d314e7278d6f02f237ca627ce4f02e637ca43fc87f1aee39740bc8dfc989b376c0bd8e2e822f045c5944c4b8b9a1bfa624c72f0e424d02623c0dd1d2d31066968f1d1b092f1e5e18bc702fa05ec69d4c3d987a3b441cf8ec4987b0ea41cd8eca985f30bc06a80dd1a3d30be68880d91c952d666178d5b019a3442069cb5901a630f24f7c443088227ba069c0d901a6339a61ecd19019a35825acc0d501ba033c6754011873e004258ccb59163130ee70e8d6702fe37c261acddf1c0e35248a18e02922b1a7448a4c339b0a05e47034bb1a2ce458c6b641178b022ec2035c13100d6045a618c1f503f60b52617c0d5019e33a2616c9e90b12278a614c299151516e671c85b91cd9309e71c8e6d02e6381a5ffc13117fd309610b904f0519306621e8af6982b03446b041c5838a291421e8a46838b18c414c81c5087a29fa608cd5302f23762606c1310325302e01f8d44980f034406b8ce6980703dc0904c019c1a05e46c54bff826a04a46f64bfd825604e46c74bf78a76171c87d82d480b7011402d4a85949a0a645424bf580fe491a5f9c0ed08dd21de07e887697cf19fc77d4be5808200c4382873309ae122c3f74be38fde45548c74be1828613725efc035212523e624688f897bb1ccc95c4bdb8b8e174c2034baf800a2eba057c23f015d1dd673f81db1d1102ee0c98fdb01751dce0f192db0ee61dd43998755256a0472135c12904d64ae23fac84b02da1fd25a7cb41088611045a74bd58d4612b25e5c16502ce33ca425cd1310952f1e6ea8e1302f2353a5e1cbc3030605dc0c08d3c978726440ba81731a8100261308008975f12643364ba382be057467f4741825e1d025b7cecf1a660f847614b599a7210446e04b2f83c6079c73b40038742000a58ccdb31a7236747638d90911325344ac895312a2253c4c1895c8caf22241ae802c86270cac10285ed0cae0c4a1f1c5e10f961e8c1f1906f0c69239e00285370d4a19b23afc6990ebd0db60a580f106d917f610585350bfa17622b7c2050add1a362f6868c8e47011c473471781fa0e9c84281c300d110de2e985cd086d089e68b82271c85004638b879500210e0e1cc8351082202941c187710e4509d60798641077a11a2120c1ab04ea012c1dc854d1e5e0904444930c95d3053426b4ad1800a435a564cd4d1c1e05e46e8446b896211ac3d94ac3896254343d947658d261d92560cd971c2605a46844ab79cb636ec0ae8e309537046c813817302f2355a54cc16302be368a45acdab1b3a33fc45a8d90952b189421b4a7d91a21f3428a4a73809607cc03e4a079d5251f475649f1905e2a424e7c443087625ea4bbc99f12ce10f44bb49938d3216aa115c22b0a7e293a01ec03d1586110456049399c4a38e43198e4090df36144378d2c8b2b14fc1d28594923309fc81d85d8922f45c4797890c922b001418186c49223079c7f14317840e0cfc18b490f8a720e54660490d86060b523d2c7a507c51d4e23884b50ea524263138215068a074c89f847527c2023c149490780f24332482c1f903fe0b52481c5e10886537246ac8d50f6523d606a88b582be0212458c5f30c3a190a455d30126c91cde01780d71f21131e07192d280d304bc2638fed00d11ca606c9340838b2bac14c8a7c801714d433f866c8013076c39b87290176002400581c4914b0524997489d83ea0b4244bc6990b32224633f86c48ebf19f42cd9013244e1d7c7e986c30776053c01c488b96521864504448389061ac408682f505a522160f6945287cb0ef4237409f813e1e8c3b3912907c9220e14c93f290fb1ddc43383ff21f9219e05880b30042448a41ac59f0c851eee34b86c68e87167c3bb47098112056a379c3b508d105c645886f302e220dc193832d065e20d443e886727fe) (ReplayFast.packedGroup 6 0x103c6708ec31d0a3a7401a81db23aa00f41c78132838f18c428384650d36331ca2240b7838e02dc19e8abe807b4c0401e41338d56372c7518e9d1b123b240998ec28d57011401f8d7e826704cc06886aa99bf0cdc9794cd58db619e4a5a4cc7a1de102a658c2851d9d32ae0738a5e98931fbc39987491819136e1df86b509b52da606c8c48807b00f478746bfa11e0edc35f947696cb2d945b44c79a2f24a7498d92f3079a4f024c8c99118f236a40b08d9a98f326440b58c78932336dc72a815d1c550dd61e6837508050a164c88284994f00f49f34c9b9eb218e25b6ce731a66057c71f4b6996da2da2647c3bf1e29301e19c824905a9025e04b8e5695cf4054448cba315ce36721abc86d06ae41248c1889096b3301c5ac4c7b82da05ac67f4c53826204ac6c84c01887a25320b1ce3f1b96058c6994b8d971a36646538e16971b2e34653815f19f52e365c68da4811b18c4232819f1171005e0469315002d2396194832d14a912fe25f8e5690971bec33646fd980239d2046c4ff056213fc046462399823004629863318650e0e0a784d6811b18c4311808d002e18c41df84d7123613ac8ec42b382d23482138ce4f1ace37c40048e44811b005c2728f05236209c41e88017011a1a5c65484eb0cda19fc15986fd0706022463b941d20910e0e7ab9374856718c437f862b056509c600b8c7b011b1a5c00b82711096139465484eb000a0232138c19f002e4bfc78282710a1613948348c6311ca25846194271991e005c18c819f09d6142c2728f0520d2001478291b10d2e1b140a784d70e024264046853b0b8e2b4c13894ff0672087c1c191b512c2335a619cc331cd9323e34b80170c621bfc272862b23623c14159c2b312ed31ee782917c917339cc6998ecf1936372a425c6ff09ca46a235fc4050bfe423c20483cf06ed005e27f80170c62188e782850b14bd0bbe0ae816b1c5900f6301823b0bb1005e7b98f05205a0ac434b91b10c620acc0e2801726761afc4258c25013a323448e4017856200f49098c8f253a0ac434b91b10c623c1415981c5013a00f417786fd002e473485f862320e5005e01e83d10a160ac434b91b10c623c1415981c5013a40b445c8ef50cca005c2068c7b1b5e2f1c301889e85df46c43188f050566071464e8f050c6246c415982b10d2e00f477a8665002e0bba647d1b10c623c1415981c5007a323c64ec4e10bd1323e77a840528da11e41db90d88df31be474f4c8d998224e4663815d19bd3066331866b11752efe6588bbe980f036c6034c15808e4754043810a9763058c0b28d26916b22d40ae8ae782d2343a567ce0d1be618cc70346f99cfa156c74a46e9976230522dcc0d119550a1660c8ae6811b4c5c362403d89fe323401e8631056246c47828697056a023427c850b09c63c2c33e86e722560a1400b85c50b8e02cc37f809d0fea24742068c250186031c1408025263e2b3a046c50b011a00f415886e91939023615886971f3a027428586311e0a0ad4646803d18c6335498d80ad016616e44f786f90422023412386fd0bb11ba633e86e8991b148c52e4c879b0a38e40bf8e0692ff10f44bf47ad8f5a38fa13bc2771dd531567398eb302c238fa625cc8f191a3952425c84b05b6312a48fc0eb0075239648f88e5124d3096660893902e6309c62786331c1900f601e84ff056124b64968e1d1be2060472e4c119a4234d43198d2c925b24b4719817b1bbd24b60bb9096925324a4643892d0b123b423a2cc111b6110be2178744982337343198dc4979705d46bb4889815a0934980403d807a1a5c44481490a360afc26b908709f1222601e869711112b2600282bf0d8925de76788db9d3a18cc76b488999c20272303cd5f18aa05d40b98d42807b13fc01e446f84864fda206cc3b19d635640bc8dde807b142c01e42b5877611ba01ecf05236218c420684e3007a13e4142c2b5056618ac886403da36218c423281c5081a3c1427c867d0dc6005c01e80c7050a030a0e2c6310a6e14d45438ad2802f4bac0a1884b002e0efc569403d8d2e3c142068a5d09f219f4371803d0c6211940e2891d19ce33ac60841c58d2e3c142068a5d09f219f4371803d0c62119464b403d92c2071401e9179018e030c5d482858c560a1461241c5a5d6212c010929f01622ea201ec9ef159200f419a83490389103634b840d1e0a46c445c8631056a0acc122862b11b613a627486068df31bfc44385cf02861be22dcc97717961aec425440d94ba3e74444867d29fe212c2e484ef08f24c7ca7f85c51796423c300863108ca46c42dc83bf0d82103479782d48b7353fc3008f05016630bc6638c270b723712444ca5d1f3a33cc35d884b0c6211945e58cd511112f2e4f78961179645e43cc4cf394ba18c42328977198e22224bbc97712c133b62e784ee99d705d40b98d4895932b24675817502e634fa675cd5b02fe3782674c0e50075339e6f58d6102fe385a665c631221e21b429b8cca99bf36c43198dcc989f313c7124cd59c6e370c0ae8e6a982f49e460b403d93de00f40a98d591bbe05e470e4c979cda37140ae8e389537330c7274799992e2a6c3cc902697972f2c7394cd39b9639cc0ae8e3e99972b4c48285aa998f24e4660815d1b8933161928338998736c40ae8e2499833c5c7274cad9bde06146b24cab825a00222bac5cb0ae9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1922374c009164e1cf400486a3833e441c63546198f0a20ca2fdc9d913b607244f145a9854a0a9c03e443f86720aa4155807c886f27745578b11219e253a202c4052236208c40d88250f523b7c468870b155a3bc45554405957a2c04577843b0a2623443e64279864e12bc4f5911b104a1c2c13c89d90a0e3b9c4ed4279a236206c76f84af0bea09e47d08439080a2792211c3411579101630d859b0c8d0c4655c8b2713ce441c53e427b95720cfc5444279a07a446a138c5e50a31045e01190c8814f167c9cc91dc80b32b74518833d154500263188009014e14dc5658059191e00041af8631216a2cfc802405980b2029c000835f00122b2c318811715421f6c5ed41178a6a14dc3188cd704e2045c85a427199ae00041af86670a6a14dc3318631099a133c1e78fb9086e2cfc5af419997ae2f345e48bd106222f4a053c5070a1209e40538059001206641218405196106660048059014e09e4245849f093a027431885a904e21334157825b0cfa48b41e787bd08de52144b08c33033109e6053849d013a1b8c0048c91093e016424584f509ca138c2378423043e0cd4223827b01a609e444389ef171a3714696873f1c7109e613c834c884718c41578c6904b609b444389ef03310fc681b826e817b02f420443cf808e33a2053c507014d045e08b844316c9029e0048473079e090c91680590916127c24e849b013a029c27c88b8814f090c11e8245043e0a5419383df07a251b422384e50c0a09ec20680a707e210fc409427b84f63baa1f8cc7501a6302c211902518a61ccc2ef89d50e0a208c3e5863703ca2e8c70f43cf801218c4138869b10d909c62d4930f1f4e137a053c40d01a6108c62987330e521c6c0ca80a70e95071613881c508822d4205ec3cf2879029e62080a70736110467f8d03017a33ba136c26d04f21762046c69b099e00e202cc63100120eec283890a80130234004866707e22b4c1dd85fb0c623f3c5cd849f09ca01622fdcac9254d0166007848b175231446358c3702e60162212c5350a6e18c44e790b487e3002431883bf1612246c29b91a714e6495215acb55126109c622181c4833337144378fef1c0d00260cf800881b303640cc8181030635220cccd59030a377a06ccd771bfa05fc7194009856a18c406c83bf011a09c47e78199254e4ecc0a18c15081a1d1431880d903320efc9d980770b5e1a8c0468271254e050c60a840d00121b84a224009833209c4046930f0c6203641df93b300ee16bc20083f11f9e4a9c0a18c150dd2053c09384af0936141c493803d192e159c004427181b20efc0cc92a72766050c3c78271084a1d1461385fb088611f22fdcc270bf62ca430c8b528bf711042838ae0884b18c4a19930f0bf61094203854b1e6109c6245840d04e21d16283874484e31034617812707be09c4211478f8332234a138c8b504e11cce62987250e6630d408f87ef01fa36721c2c35107320e123a5ce351b824d0469542b3856636c2394c7490e961ccc7eb872926d62b3c6a4472999fe1fbc6814271985e09c421181930e921d2c3998fd70e5236445678cfe8e531fbc6ef87291a051d164f78c97123909c66178e071cda016471c400984e2330c58c815d1bbe35640048e20884b0f3481b44239b56347470e8a6d1be1066606c86bb0d36511206cc63101b2066445040d9893e108c8d1808d03321d14211930f016609248be849d013a12bc06c8c8d084a3d444944745893e023421191a301b21274257809d0e89036627280d88e8b13d4212c4e50a0e32344934423811a30440cc930f205a30bc27289388333067c0cc40bd8fde02f439c4199893e066415ac4e501190666046869b1592133c266863109161d146608df1033223cc61d41998c6233047e781991a22383c6cf87ef0e6a1ce47eb872b0f1e0ad40658b5918be297c1f9840f084a391c1ad8e48856b4d041ef82b508ca039c20792f91ab5066670e8d1d01ae066468e8dab1cea1fbc09481e90e6a1ce45f2805b1fae0e9473393410846398a3a2c69b159218c43a2889116c605cc0bc88f31ab12d8e3188ddf02ea23cc6a44891811a1a6c5648631099a1d147e78890959f1d243a587331fae4c2c08f4745991a1d1456780db188d2b3e567848b01b23122448c891123924e6660848b01b224e40af8acf00b304ac07e8059023d29b63f78fcd2681249e491892f124e248433c9506921f00041af91b30816119247fd1a5290923ce2148caa8d7f11cc77a44058d7e1012046c08d11e623fc0a493b312ed1546399855091ff23cc239849d19960efc4bb48f3811a234e31888a18a0e29b2441cebb1c1606146c440d9893e3092001c0d900051d7e29b890e8d5717cc3af46238bc6220a308c08f11e50b0601f82c08adb04a487a45518252300a24bc13117f90fa6334809c835707b40d5438f8bde154201cc3bb00710be62b682f8871319ec1f4431586820c521c3c03121b90d5e2f088a084030d1446941db8c2208020e3c6a3071107165bf843d16c504ce6c48e7302ea38fa046cce111fe338434d809d011a3fc4099869b092e127c2839179038e076c8be8ecf00e627bc0e286230d7619b20edcca90cda1aec4bb41c79dea10344f78ece811b141c0468133080a32a434d835705a904ce002869b099e133431886c5038e03b491b8bf307de46cc1fd8a73070e) (ReplayFast.packedGroup 6 0x530c71d4ac58b96402a472ce3b02be34c2455c0ed1155125e24b88e491e7174c4794ac1847609342ec4ab398522d02556c6010bfe4f62472cbff11ca04bc6c6485982722162469ce531c5205746da4729a55e316a38bc5110e2d07160e28728850b234c142404f81d6013c8e64aa387de329a54ccf49028a3cf43244965856205623cdc6950f35165e30d85f30b2e48143418965076a3bea542c44108d51aae30d86aa8c330cfc30c94d6950310ec40a4a7d8d1619c446c4a7b9c76530c7374a7388e2335241ac5f110690a6614c8a8094db4314486440988b617d4204436586fe208c1b2882094cf0a8c31094e894b329a48a5913514b1297e313945a94830a64541422d8bc60a64101822c947f1a4c58e4655840e0cfc32a4a399cae349c0af8e2c941300145044a1d9a663acc0b78dca94130c14363411b8342046c89b49ef8c4217dc1518d710c9215e421c8f388713080c1c4475d8eba415a4d0c7d91e8e452a18bc33f062d230e33f86c28d0f1a7488b809d20e50f2619685df1eaa1a1c415870714710d963f487c107920d92364c62527e1046e08d8b5a8cf71b2446140138cf6004a4c0c6990c4e03162f080c492c310f440a41db86fe076a4a4c57903b5251e10a94189277052493d4939829e434249bcadb18cd24a694b8c5a924f188415193d4923736e472b815d1c591b363668e4e921f2a1459346d3866a1b4a142c285164d0c5e18b949892171c1c4ea4895912a4a223eacac1153234540ae8cf8862f3bb418b42198faa3aca0d7c219035d02fe01f80be920323cc2774889a38e4dca01ec03d111202ca01ec401007923d66418cc490ef3aec7058ea31d3a21dc71f48f38b92173c1e893fa853b0204130829c914339bc4508e3a91cb125c5ff8da691c707740f38e7c91a70a1457e843b15d52346000835f17b5217e10d8098878f31bc59883c7168111b65c382d6830b01e4038846c830306046ba8dfb02fe38c20c0c1851aae06046a3463f90be386472c81811bd90a760f3829c835b06b4562463da07618fc31e938e918b03c478648b98d3a21b240bc26d0699190640b802526b90f96079864107c922d635e86b70cd9191e2e585d10c8d060e70e8d6703063972450ce0911ea34c242fcdf9189916262c4885e91232244450832f065a2902450ca6506522b52188c311195a520244dc67f23f922464d08947126d2236304876482f337fc0bc8d7890df12c44cb486190c2262a42cc12f10b112ee25d88618972260242dc24b106703b441993ae90b304ec6f14833a17e4652409ced31c1612347644803875a520c76d432b929226dc195893a8fdf39cc0b68d328fab39cc0b58dca8f7b17fca3641bb8a9206ec7b8478f8c5a17f23c2c0ed22f90f3e03a94ec838b07141e7405984f601623a5d3ef12791bb65ee8748886f3f7c21b89d68dd319c48934437868629ea183c68b23ce1aba0acc437060e198c2e386ed02b21ba221bc30702b2150c33185c70dda10dc65b8c6719b240942588ab1065a2542267d15d160a12ec58e445f8976299a229c69d20b10c1ea62830708a6117c58a8b2d164e1ecc41587071d662cac267830d218e2c8a22fc45308bd1ca60e28bba8dd32acc5968b2b10062782229c30712261d2c446850d084e108475984390e523d5c22993751ce634cc0b686e912bd1ca648993a5120e3b4c76491330e511d2e7598e7305961d2c0c78bc08e973b4c73985110dd11ca63fb8e0b091a277a183c3070e52133c75947298e521d2a326c6150cf219323a5c30708bf117c75947458bd64dca183ceb312261d14446850d060e11449ec874b1ce63b4c699816d12a212e44ad474b800a23049054745860e3acc39fc73f11ca28fc1978abc8e7f250c498832b12b90c1e18387298faa14322cac1e50b291ba64a7895d12a219e477e869321610c1e28685f707ae187c18393c30dd2227a106c20d00591c6e258879c8dd342241a68d891ce63aec05b8ff713d91a8e0f48f908bf706e40c844cf965629341978952899b06c401b40a78b46029a22fcab3280a2caa21fc5c90b9e1922202d1950c910f3e5b8843b17050e060738380830b060c0c28ddc874b0efc1dd864686230c440bd81791ae90c466fd817d1a8d09e60a49488833b0efc1dd864a811b00041d28399199900ee00484cd0d36133c39e803b011a142428382791196243c0ce4279803a046400d8061253e3c3c8168049000214d427a84e504f20c445d4871b108d0c46471890106ce2312046c03b0e7a002419384af011a232c0ac85090622150a046c73d0076067c94f80010b9a14d42e3853b0cc6133c34d84cd001213d413c808d0d8216942b08405079e0b548c391a5177e2874504408d8c8a023432144058b8e173429a853b0cc6133c34d84cd0af21b042d28561079e0b5429a9187234a141c5df85fb13b909e600085350d462e245d9836716c100ee13c889b00761ca213cc73d0d361cfc7ce8279003600740ad83191fb909e626684cf0dd21cfc39e8159087e141c2848543064e12bc22f8437080a09e239fc73d033e00ec399c049008e1394399403b89f21cf437484cd2496133c34d85d30b8e198c22f92310075117e2e685c70c8a192422f91dc8e672efc42b472999c21cf238dc5cd0cd614d42e3866312ca15e42d283cf177e22ec42d8861039221621e7c3cf0e46)) (q (ReplayFast.packedGroup 6 0x16413c80b1016600840388125081a02cc14888670cad09e611d800515ce4694784840d0aaa07120c1c08b04760164896833881171cf40c1823b00b20014286905f05421b8c13c91a509560b5457380b108de02cca3180250046022c20e807500e6189491981c084f3016411d818320be0a8437182b10a1a0ccc13c8867038a1554206892d0aba09fc1a6427995ce4bcc7b4840d192e11dc4454183800a060c13c84e11ded060e02c823b064e00140c1810d234a3c2417b85551cde40944e085ed13ba29cc4ef42f788fa133ca49418384f21384271850d00b20ce411d800515ce4bcc7b48c9705ee100456a82b11e0e0abc54d890f08ee2b24206932103050bde27c827980b20ce411d832719a62db415082790d7d0a861508cd284f31c5413c423b8e7a08ec98a84e508fa133c769423b89ca0bdc02c8005290a54049ec937527ce2d3c7b98e9d121e08ec48942f7800a0bdc3728aad29090bde17b805906720c6ca4292f32a024f649ba93e71d3a0cdc1938a2312262ca4526890f165a2cac59385e31e9e18b44444337800a17d41ec8f3114410bde02c8ca120be13aca50948484f3469497986bf16a610343a2891304f224ec1ba42a190ce2db214fc42908c9091661383a7292508f601285f10bea151c920864a84773cc414841c591ca39ba080c10103ce0a7c3b682f6820304dc50f4095893e0e9202cc19f00b232740808243049a08ec02c81c5066202545bf91d5234a103400285090a160fb444589131156061437d9312812b0014669809502121bec78f41c5880a246a02cc10106620cdc12282a1047a0cdc080823b049a0cc402c84e1000a19b4344873d07b21434a20877280b31cf4150823d066e040411d824d0492090c19883d90a1a0ffca208b89069a074402c8c8d180e46ec0e242a189ca08f619b8101066208f4122c0e9292a06940a28c06847b040411d824d04860cc411e82bf048a0a821f6c3e905222402150c73d0a1a4c64a20834d10ed091611e810106622dfa11ec101066e334c044823b049a0cc4193800502b64754082810909da3c7c603823305ba250439e850d084e244c5c18939080508ce39e83d88203040464e82328203067c11e824504660cc4002948516da040404ac09509d6212a11ec19f16da0cc41199485020208f4471850b0c0611941428ece847b18742fb80948467067c11e84570466091415083370662130430883ed09f246942718817080e24b413c88a10e7a15521f6c76107da176421387e68ec346e4232944127511846272823c898308f42728ae6847b115c11e84c11e7a45bc0a282d48983115c122823d06622db4a4282bf0c222db410f88ff09da205c2604457833e0cdc150876108ae0cc457382c915ce0014270866d0d121dcc10582530c0613e23b9d1a507930d3449689e713da27444e389eb067e0f223b0c4e5033e521416483310c220afc10f800511c623fc27585c50cda0c44260c87f09810c461a682e528e10a8615083110ec208cc2fb800509c219b435383d88ec32db479e814502c50c46272819f054208cc15185f7066e0cc419394850c220c42260cea31cf6382c739812b0ee50c460cf9485020200141a683d911fe13b404a887f1e620c42150cbd30bee18c4198821f033e2db43668ae7057e0b24271815f04a62d448d293c3165e2b1410883bd069a0f0c953892d00a22d6445089e110a227a4150885909821d825e9c5f7033e238e19884e5290a0b2408082530ba202523bac8e30ee911de1588476971b060c0be81771ab12d3e30e85f5106615043244ad58bea187c2a090228d7f1afc28644058c3a101254ac64927aa17d49ec4a7ba7ce1e14107919494474bfc148800910fe279a510c91308f91d163a28b2888af067c5b643c381920f0c22b80c0943f04b409d8dec87b30f6428643a5874a2f8220ec61f0bb2107432443c78a6a14dc2d383c719c505be93f8bcf18b605bc60449f38fde3aca188d22f122646a418849cda36a319a4a0cb2910fe1d1650f8a211282288a188cb29062227cc5108a230c2e1d12188c31113990f565ea8bd718da379200dc0230036008410883d4923717dc30e93fb01da49322abc24f0b4e02b42ab8025282d11de2aa847687ff0fe41ff466f89ca0862177c91b05de2b546d546578aaa29ea23bcac91cdd0ffe0768bd3084e4fea183c9a113fd074672e8dbd02ba38ca0e2d29d19a62e3464b84e30af242d42ec81c50c5e141c23e8ac90306155473741c589c61764302857909c20bd40e88b890aca143454a84770092461433781c507fe02a432b41c5838a0c1c5a74b8d89c22e325c1d17d26360a4443f8b8297af05ec0bb8dd297ab394c6fa81731c5119863308669242a1b925e9c3f908c92f461fc8f409777192c8df864887330e641d18cc8952b2f5454a850c97471924325861b0b5915ae2b585a6971b03b47ca8f9d12012e2629b83d722a52e0e489888a96ff04043844b658012005a5b1c16d14712d8635382f096bf091c07593fb07a231f25adcc0f18ae057461f4b53884e20ca358c68b24061ac25a8c9b929712c8e0ef805a91271a6c33e889300761b1a0b6c16d28ca38720b6c16102da343a0afce511c4e057c6914b19a7362b6a177c2ef02ca387256dc09718f634740b78daa95ab05846ce4acf9b9638fc0b28eb294e304b45384ac98a22) (ReplayFast.packedGroup 6 0x40e400a82a10cce198c1b686c6854340e433186670d8e0a8400a4407800231cc29f8cb8807331745fc8175188900561818fd1002a199c33183030d8a445c1df8aa100720b4c168814917310fe612b822b800214d465e8ce317d208ac64040158072445c000835f0e1a0fe4652840b077603b400a82d305a205243c440158e1a00041af83f9194a102c0769117077617342ea85350b8e14dc0a786c1002a19141848305115e228c4548723206615ec93a887087f300e420385d50b8e1c3422b83f904aa199c29a853b0cc61b142b082d0880f00e42ea85c70e1a115c1fc8255222e1b0420344578072445c18182d10cce173429a85c70a6e198c32484570d891846000835f0a6a149e59f89a489972b4c14544078c4a07f21c1c0010a6a184201cc03919c10a2e0008535131226941b3896a8073445c01c803b899600ea01cc039222e0afc0a486670cc6146c26b83bf0d8900e6333866300721b142bc801d0a6a14ec145856112aa4a7c40f895c85170b5401cd117003a199c331814f07060a2c203883d0071101e9cd86c1057a07f62ea85c704a600041af853503f90a2e1c191170d820af400e800106be17342e985350b8e14dc29d85390c860e9401d87290516149c4d189a516e62b4c9f48f452a024e8c2038b4d19ad149e0009007190103e607c8c6a8707445c38e852700760eec1c140f9983e314407c92b08e531b0415e801d0e511c761d285370a72445c01d828b0d8217342e38643057a0074000835f0a6a1c743ed840116e62cfc4d1472980020d7c29a8b3f13391c7688b86c10b9a171c321801d00020d7c29a8ad3133e26948838b3a807f00fc7a28c888e2b00041af85d30b8e101c4b38891172d1c3600e86568df702ac000803506be2aa41cc870f10521cb45bb8bc923822f3235fc0ab18ae035c5e74657800214d4933462580020d7c2e3853b03ee43ea308c849108e0d9c41f4399873200022f3cc5b188630ac0b9800106be316c5cb8bd90e3a310a0eccc8103b2324a2f1cc810716324a2b4c4f124bd151e65a8cb910ea304a213c4270f2607846384405a216101209dc13b21c2319201fc045007e2fea260c00107420e8c66844018cce012c7a282df18310fb695992ba866f0d0c48e416b947a24aa00ec4c1222e05ac2008337080205ac00e911707da127c98a85468803445c0b58149003a0eec1f682f78076135a0b5c01d05ee05bc1ff939b196e319c0b58c1a85ef445c1f6801d077600ec17b8383139a03b449b905505a90bde17b83ed093e007219bd31506e9007648a8401222e1b041f6800106be174c2e3801d080e15a4449803b09f20cdc6454569a22e10040a483bf07da135a00ed11702920efc36083ed0cce173429a85c70a6e198c00e84d7123e00ec32482d108af07e454344018802445c36085350a76115a2aac1f905a1151e5f68c6688af241416a845705a513061f6819e893f3e5494f8f6888ef2fbc5f8815d17d5115e12481c0827704ec09c8c58884f1e4c64a441d8eaa1c642f3440598ca04bc61144038a6a14ec2b082d488030bdc4e643ff92524a5c61c816518110fb667083a58a36445a1bad2af0e522f3c0b38c38866f199c331931506374a5436342ed84ae1cfa150c14b0b9a171c9f1819b0c922c22149d1a509560b4a121c1050e11013e149804f0c3a090c075870d0bea4c045af92348487013c14982ed000a016430e8243054217d432442a1854213e44c8891b10cd090e027829305da016430e80ed048620cc38689910bee0fbc00e889e85db016490e861d16fe13b416b879710b62a52119c23f0ed5056e31093c328c5007600e80630231013e149831b02b6013c2e285d10465013e075804f0e19056e0ad82ec86370a4c0ad82ed0e7a4754002850d09c6138430f824329a2192c1d994af0be613d4a31870d1006436c03985ad0ad219b2176c05918a9090e07683f90e19056e149815b000a530417684ed09ca475402c80050a1a187c44a8a7b04860562176c4e500b208620adc29301120164272815b003a1cf44b242a18be61b9a149c05916c6139402c89f285230ca419789d684873cc449d94d10a1907f659f8b55149d01660cf8059078e0a4402c85cd0baa090c94f82a1159607f466f80eb234a30c416a82ad05b60b7c14941fd86664a7c33385d30baa0c6c2728ba9057e23bc04c8f4501ca2b3417682ad26e20d340fe88b0854301641488243253e173429a85c70a76019c322856111f9090e14880590baa0a8456583370486540466282db11f90cde02c82a10522174c2ea831b06ea23bc15584e50132331419b8276855723bc2e985d505560a8c2728337018e02621bac2f706350cde283931885430a4402c82a1066e17342e38f950c910a8614880590b9a174c2e3837505422ea419c88ef10be192489f937086eb016414884e5066f0c6c7e091a5126d02562e685c701290c6e8d289cc8523016414883c685ef13945d4427f84863da2033c5cd0b8e09fc322406580ce01942b942a18baa171c12982c917510a4602c829105420afc0b4cc6b183e05740b48c512a022fa2150c05916ea0a4602c85cd0b8e19143248d7d176e196a13fcbb70c9101660cf8058847718745dd41838d4a093a045c027023101660c1805919be022c11d8c9d16d901660c1905f00b109e64f481c313b9016604585090476))) (q (q (ReplayFast.packedGroup 6 0x182430a897a81330ecc7dd409592de26344db85e1105e20ac3e587070c6a42544bf408d80021af4255406d800222d2033c33b1719019630b865480ab185c30c40158cd20052026c12d1f2d012e27a87bc807f08c40d64039819e02ea00ec0330b29005623d8200801b17b42b7400199c20004031801500c24d3c0068000802b1ccc000400d9f460034032804d0096012429b8cdd186e2dcc47c8cce801f10743874001803a00040778873002a45bc5ba400180ce0074036800d007200547c78055000200fc5c3800d1f1e00fc29a853b220a0034212925716820aac5ba400180ce0154036878d011a00740068039002a3e3c00782c301320b0c12b800d00020d7c29a8425012a149a04ccf69045501b602a827b00cf003c272828a8073003c2e386630dce003c169801d001e0054033806d01321e3402a803907da13e427283df0802324c1fc8b87043e31ac37d81df19c500e607980388133005424f406d803a003c02a827b00cf14d429d80f902dd003e00a819f003a0054006805900aa003c15f80671f1e2b2c01fc00d00020d7c29a9257167e269a01cc3bb1199003e00a800f001a016427a8656801f0074033827f00aa003c272800106be17546628c3100722fda007c4e500aa00745658015001a016403682a30fe2019c13f8b5d0552087c3c6808d007e000401a80991102049c0a1814f001e042c0cc8bf50e1d02661f684f907be31ac05586fb10520662033c015001a01640fe8055803a00540068ba500f23cf429b8535003a00342e3866300ce1b9c5d2807900ea112461085a7002a1754922805509ca0c8c04c8f4d06ea1c5204cd245098202541ba8952812b14d429d910505462e9c10f825080ab003427283ff00a9019e00e800d174a01e42248c21002a016479e924500a9007600a801d00ce028404a4067803a005403380958b8e4aa2033d29f0a6a003429b85a70b9a171c3248f69001a14d494f853b0ac2016415a401d8132007400685cd0b8e034c00685cd0a6a171c29b85a70c92019c2aa8a3a803b005400e8169001a01642e685c7012a192403382c91f1e35f43c68427191204ec000853512ba25548638c6b19ba32bc41180ab25961f7c3bc82f882d3003402c85350a6e169c04a401d803a00342e685c701a719141e340a1801a016404ac00d0b9a171c3229276803b003400e83bf0ae607cc00a85370a6a169c04a93050cb5026600a819e803b171c2e6801d002a171c00685cd0a6a14dc2d3864914761e3424f90e301310076322801c81331afc00685370a6a169c1f685cd0b8e192451d81f903ae35f43188001006a0e646448ca316aa3dba00ac51d002901b6006816924ed005628d8014803b0034000835f1702007485a403983f6199c335866305b6339445d401d801a14d429b8b8f03b10056279851f003a01b400a91a502de026427f84fd09ca13ec23685d5064614e429b839502de173410f82d302820b7c16d812500424f847cf80d3180a00e466b8be90142333a00ec4e5080a01b400a850f0baa0dd419185e7052200745ba85d50646143c2f382c305d9007600685cd0baa14d42e385370c9209542d3801c8523005403683750cce19ac33188bb01323d1427e827705e506965e0891c80db01b48d281a484a331ac66e8c81192602ac09c838a807302dc01c41a580da35a400a81a516ea00540368d69001a17342e382510c8649dc145cc6b197a05846284251802a01b46b481a501d6051c29a853b220a101400785d50982003429b85a71e9a087c40885e2834b1754191800d0b9a14d42e385370c9206942d382c315a609449798bbf051626b41958cb88517003429b85350b4e270c5128291080d01b600a806d1f820ffc29a853b01f2026213dc00d03fb17342e390628133003400085cd0a6a171c29b86490b4e26b45698cdb183a11fc4c4406d802a026416280f518d6337466b8cbd00da307a0ecc00d0a6a14dc5c94099802a17541ff8323021614d429d809901f3441416b4099801a173429a85c70a6e19240fe85a70a8e02a400ecad3065500562728015003a03e415f8b750ba61754477809901ca2b34a8480c681f30afc0d2401d91a200342e685c70a6e14e427e84e509f60e545d481fd007e418c4688ba903fa2b2c260800d00020d7c29a853720da169c03a801d05462d7406380d31702076407c41fd801a173429a85c70a6e19242d384ca802b005415f91a516ea069600685cd0a6a171c29b86490b4e2b4c92b8b40802b13c400a401d973a100a00ac3ed0a1e003400080350b9a175429a85c70a6e11bc98d864909fe13f427284fb0b4e150c5698b410516495c23b8c1716b600545df8a3d05be0b6c14683f504f635ac3af40158a6a14dc5158a2f056e2892006c00d002a0074000835f034a147c2928ca50705069600687630029003600a82a117360e940fe80150cce198c205800d074a115c0fe840b002a053433385cd0b8e198c362864916120692205c4570815003600686c4881700548b786c10b9a171c3218ad30b8e005400e85d50a6a14ec8d190e304aa070430843a5971633841d286670cc61b0c00a8f7f11c107f600a81fd17360a820fec40b03fa199c33186c483fb102c15082bd002a115c8d1922d03f9102e15080150b9a14d42e38537001a1924543840b19c1115e29180148817005429490e28543) (ReplayFast.packedGroup 6 0x2c04304842300321e7c3404101812a02841af8a3d09f613f45888aef163e2c0400c87a10f5e19cc88b8b46814304ec04a84e502e204040508ae7024e0bbc16d8c06820313ec1af815f168243b40b48101161a2bac1338b1a82d32e7c5b88add175617ac19690a70ce5057e8d284fd09ca057c0b44171812a04ec27e84e109ca05c40eb81d9161a2bac55c8afd0cf217ac30a831483b3076411541d7812a04ec27e835f16262c0c5a28af1059600647b086de82e313ec27291a5081a24b498d834d16c60a0434e82a082bf0ee41b980250052046403882908277025427d84e509c228f40af81d7027605a20afca3d09c2139427d815f02e2075e0eb81d9a3fa152c0cc417186be04345718af115ca19e424391010f65057e51e84fd09c213940af81d7113606620afc6a9234a09ec0ec840d184e313c122949323fa08042cc931b088a10f442c817102be223c7f2409589fe13ec04a82c4859f252c84a922912990b164af84e509fa2574162868b0ce20b3c1769095218e43dc4b490db12650bb6410881b0f823b7c3ec8975124211c425a8e6f109e38ea167c96312e652c47a39060858b445c4ad41ad859e20ba04ac4fb222e06b404a416d9466283c381816c816702cc4ee429393820cbc4f542678af21d320d6c00109ca138427e84e304ce27b40e885f7278627a41388327035a2f02138c271069a0bcc50c8437296e2842138c0011e52181417c89ea83a3074419381ad0c9d07460e8827113d626844ed4271946627145008a0f0bda1932133c001058a060c9e1834d04e2099c19382b7000a0a4c4434267816e436c176868b062e2a5c7a9882f16022a345778abd04ce2cd218bc2f90b661ba2176c2ed15be2a945d68b8502a60c5a176caff0c2a0bb2138c2cb21b62d245a5867104e217ac36b881b1e022a3c1f58abe83070ce439f8a3910ce060a162d3ff05890be69b989a10bd62b82176ca8b163a2bb4587834305da1a02162d13f058a0be419381ac85f30be45a3868b0da229545808a8d15de17bc101911f078a20bca2388e716790be617c89a114b2206c76f911d14fd0cae1a18a8a85f300140d68199000a0b245148a8b15da294c587838916650b165a58a57169200140d68199000a04341648a29058a20843d78b1323ea2c82179c9a113f6272441389d285db3d1c36f42a1a6320a82162d021058a293c2f78b6a858b1b5c810867117790ade98d90c31dd652b2138cb6b158e2d5c1388a92856b0d3405b83d5234a234a155c82305531e8c43542a1857e0bc20d6c1ad16c50a2e14082f084a30d2449e42319dd607e600080e507e10286573931b08190256118809503f20284118828b02022d040868b450a122d0c12888210f5e2c348fa8b1a82031bbc08684e509f613f413f8a3d02010a46061840c820300045a091a5125a0764206834d286241348ea825b20fa036c080815e84ff2d045178a0d13ea285413f9094851708c40fc80a102d109fe40d8edf10421ebc8fa905713f505b650b9057140105a68d284e509fe13ec27e816d04f627e451a8a1b140a05a4509416da34a05b413d8a331422286405d84b51d9905b630491a504f60744378882b0e0e27548f990c702da19c443e8a2684f7076461241f38c12074485b81f284a32c3484a8aea84630284a2f41f9a22e08c404ac4e1012a25620b4c4b5087a3b3204ac00109f613fc43688e70d1202544d98168812b13fc27d84fd04a2226404a882b0b021c1c0fc89b084a325b44de899712fa25844d74231a22e08c4002825084af301c16942519682139427084ff09fa06641778a31145e27fc19389a084630284115c4e503ad07ce8f9867913b9076620682771259075e64682ef08de2b9a0b5c9fd0fa90286050911702d507165208a4a82d715e427f84fb02d605a40f981df012905ae0b584e309fa13fc27084e5038a00040028b630cda000434491a50672436c2d383cf286a15ac2b18119088e00841e480c328e1071643390db079e50d42b4416b800213ec27f84e10af204ec0b5886d02d21a2404a416f90ce2d8a09dc00109c213948d2857910da4ffc433816d038a075c115813b02de28f41a281d883af24b419281d7042a2f1c15786cc845705b4344833b0dea20ac3838a59068a0abc82586cc8403000435b82c6814313ec05041fd9eb650b204ac60909fa1bc441580950e0e07e68f986790ce2262a0f9cb4112d626dc4c4874d1329077e345887883b3296441188210f961ed40ec862314b629ac530874d14c5076654e8aa71db22a7a0ebcb41142a28bc506874d13e907463458693142d06b69ff94f283330004573812726364c84206416f978a501c5d0412795ce074498d80668143445c05040b393d212d44ef40a18af2139427084ff09fa02cc0b480a102de04b40938183800200141699317230a24b20b7c00109c2139400282d3262e0c82050c16901420c9c0b7812d06721bdc86d882b012a1c1ca6486da82df000405084e102d621b434486f11056242c04a4169937a26fc4cd89710e9a263a059c4e109ca0bbc57380b306720934124800511ce155a059c00115ce21b49ff8183016504ee5788a3513ba28dc3a68a1a825b24741a08942824f06944928923125e24ac3498679291d042e000932081f30004a6040d38002482a05dca03087a27da055d11d1f4224f448489568143)) (q (ReplayFast.packedGroup 6 0x38ca064c2af001d030e00286970606245488b85a303a205ac17883f109ad01c63538fab03a6189c0e78217038e048c89b40438762146c3bf401d8a1e0d4401a804503ca017c3b8878706d6110c21d801d26521aa424582b0807b077c5b1400f801e0684727403382924bd479a8342801f102c01e8e9b05c2063407f8151018603240b086cd1986077c74592d700a20b2415f82cf004239dc7448075072e0edc1df80ad1e1e00cc0f18e931d3e0f7c10f800e807b03240c68e9d007a1394366403d9d3a12bc02180ff071238946618161234a3a2c6f9805905d23a5c38b848b091a3a5425782f900520acc27183b305ee4c1c01e807104550be627182bf0d960bdc891803c85ef159421891aa85d300041de82b3857e1b2a13ec6ed1819084e17b84de83e710a417c41cb8076137a0d0c0ff033d05f60f5805a81ff03fc2118e9a81ff03fc74e84af00350506012835918ed03fe28f8e9c81eb108485140c9923a010e74e8043031a139462740c381ba03540678e971a42493c6b740438086030625484a30501023e214851d076a0be2021c0c9024a01e40218e97018210a417c851d1d39010e0648125083e010c012808f018310646b7408f9d360e9c28880dd02823a2498c8db1006201c403b807905c20304061840f08663a540d08045011e09f4174830701ea07ac5978e9f000a152420085ac81eb03746d8803127da3f8c1ef931b0565023e74a80450342096c74d83a700ee01e473e87750e22112c3ac863103961be488b85ae8087032409280710092010c747817702fa38946b7808f27564224109802c8087107c74d83a70a220324092814126320b841718e7d0eea010c20e80dd1b6200c41598fe28193107c74d818d020a38940ba81771ade3a3c06484291d2e144416d82e707d603fc01481f3160e11f4a7e867f267e1b2a064c1051c4a05d46b7818d01fe2a6c6d8810701ea0084014841f1d36030c064807501ce3a5c28883a7084e122c2548fe71d3a53f400d8377001611f2213cf7307d6143220fc143083e3a3c96f842585ce0a02211c51b1d39107e0bb92ff1c490b8609c8137025604c474d8e891be636c498c82e110d212640af441d8832077c6b7441982ea102e712838989ca3a72000d29b1ed23f3c5e885f7000105b607b919329f102f602c8eae814f4f8c325401f803e24542d1859f08b617d49c480a7017a0062053c01f122a167c05340bd8a3e02f2053c51b10b9007e053845b003e13c4297401f82da007c48a859f209223c20b6c9152712116c05385a502da006435d80eb29d21a742cf838927ea1fe40af4389814e0fa200cc0190a5d05b69c488b711660062053c69d122a168c2d280e9014e22cc50440a78a3e2454031816d071253a4074845b014e4fd20b6c0e914ce05b21c4c9150c7603a42d282ad07a20e22119c0eb0465101e31586fe807305f41318038880b18b43138f3e880710849c34401a0520e021ffc4190f522b621fcc09d05a50fd648a9073222e168c8f143f18292221448643ed8076445a15bc69b056d0fae00d852e858b1a2c2c4887a8127430c04980c8842317cc84d8f5f09ee53a434182c510b90836108820c837719c490b419786061a740028915032e24341c0889703750fa628d801a832f1a740028303032e0e0417843d984da19221eac927054240ec7df4093812605a21e7cf55229e2a2200dc4f300350f2658c82ee862f265c4b6898b0eba25f2143c287062d006e28e80188003000400d43c780020f62027c001009d0f0e0008ac0807b000401e43b980021a1a1d2c0010c790e6600085fa871700042294389800231f21c1c0011f0d09b6000826c870300049914375800210ba1a4c0011545092e000824a868700045d7431780022462120c00104810c5600084aa860f00042ae42f980020e02179c00123090bb600083e8859f000438942c780021cf204ec00101390b160008540856f0004a2241918002064215ac00129190a8600093c2852300041634281800221b213fc001260109ee000841e84df0004137410980020422138c0012625095e0009310848b000498b423d80021ae2115c001233d07ce00091d683bf00048ea41d980023f2a0ebc0010bd1074600091da83330004792418380023bda0b8c001103105b6000880e82d700047984169800217620afc0010cd9056e2ef94cc816b02d4498401989e213fc00c4095800247e200cc4fb222e025400c895d09fa077c167894e812b445c04a801906be263c4b894f7137a19d44df949b0ce504ee33c894e821b172c2e88642803313fc00c410198624f7205dc0011171006600c84e5020204ec05d85f7124e445c27d84fd09c62f044f6827102d902ee88b84fb09c213f45e089ed02da043464b80bb03e60c1a086c10d04fe239c0f98a2d142228649ed8a0282770404093c4e527fd02ee05d8a2e8203139400c911709f613f40e889ec8033006404a810109ca138427e84e3024e04ec493834d016e1f540b58001000a12ac12b413b80021cfc19c8adb056a02c49fb823d02b5049e8d281830bee249c1a6888726360adc8618eeb11e9040600c8095000a1384272913f033204042f8812726da190c16485d10645049e00091a507720dcc01283c3081904061bc837b00523e92050c00109c222e200cc101012a02841af84fb09fa2d0c5778b4b163e) (ReplayFast.packedGroup 6 0x38600781e7026e036c248819281af3c2c27c40cd87460eac1ce81db1d523ad475583f3075a108420183e51ec61192057c0fd008205cc06e825880bf04bc2468ea91d6a0e7c017804101ae3a2c057836905fa1e2c3c38795070a0d6c2ac855b0b0e103c74080cd00bd02be0208eb51d52123409780d71d1612bc1cf802f06fa03843ca87c5098a528c2c8870501aa02bc72b40e181ae3a2c1cf802f070a0d6c2ac855b0afa15fc2078e812276033696680cd1ae5035e1cf802f01ae07a4387870522761c643ca83690afa0e12057c4af02f20f040e5916e810f454410f808701c202bc11a82471cf209ec941827504b60a8c1398eb50de613647408ea91d56069c0da917b2391077675081dd03ce07ac7408e8b1d6a4d1c12041ef85be3a020edc39d07463aac1a98ea8839714ac75941a196d24602022c045073a06820e4c1c90a5a05340e541c9877614b457441c78a462ba20adc51f12a503e61dd918c818b07bc1c44071874a0a7c9b8842907ee07e2030c02925a9004e64f8958801300244ae894d00c2004c038868b0c161bc2038c82b0e0e42544a7401392b600244a683c5180224740388061002626344218845042224f40628fa106a2261c4848944818b122c76f849b09f62c1a009c0c5129a018400483c5180203e40ad89a9002626c20adc6791192268c34888d881f301c434d84730015031603080710d362474004894d18020f14108893d0c4e0314411909512b90186030895e80e324744a6806100120f14600895f042224f407c8071133103e6600894d00c2257c1e2860b038e20bc41587a90f961c1c20b815b212a0df42bc80f8838f1ecc4a84071878a415c40a8211105e26c44c0893c80c300241ef8061039e13e2032c5e103fa4252030cc0107be18c427f84651d9d00264a68c0100120194038895509fe254c1e2860b07c61f4c4a781c30a250026030895b001225340e481cf11d6071a0e4c0091e16254c4a681c9130a117c4d541c9a0ca50bc4c788630ff50026004894d00ca1a0c0e3c95500e31f5c4a7400980120196030895a8013018460083df0c620194232807100123b340e1894e80cb073c032407192a612ec1588ecc80cb30044a68061064e01941ef863109fe11944a98b65033e244a032c95b12be1a2c1e285e10fb20dac41780650f9653342bc85810791018633e806100e21b92032cc9f127a1b4c032894281f3297c3a8407b88e60c54256407180e2073c4a9407180c219f44a683c50c163004038895500f6257c1f180f880f7143c33e86e716ca0be42bc859912ae23b4284895080e3143c030867d129a01c43738b6505f215e40e4894e80e3018433e894d078a182c600895f00e2250c0ed8205040e08240e3807b061e27c20edc6d10bc2111c4a741c792be0f142f0894300ca0814104807b025a071a03dc3c50bc21e8c3e583e723c224fc18340718da214c41e2860b0bc203e43d187cb0b0a01c41f38307066a088c498407180e201ec49840f9905e415c07c895080f70f1430587a90f96111412e893c80e301c4101874a80c3253430085f91262255429884a312be01c41028203128624f403086e327dd0186030895307be18c423285f912aa17144a68c01129e072442085790af60eb4a2d895680e31b441e2860b0bc21c7c3e1882f0ffa415c5488fa10b1e254419d807112ad01860e780610bf230044aa83df129e0d9c03d837b1d8101ee03a807b27d60872030c5f912aa18042e585c90b8a19f44a683c51802148403083bd09a23fec361895712a21a240ed40618a4214944aa894f06ce0f7ca3e93af0c6253844bc84690196039c27d8951129e143c48e937f0c0e461c030849709663a44498883b106e327c14d828d1fc63cbc11344a38c0218c48d68f73193e003a0edc57b03b50f268cd8956842705342918212843b0ecc00d83c88187001410e80c2893f11ec016449b94fa110c2f086090f9a1fec40d85130a2e18e431a9095075604e406d81e9227512564a6837f12ad11dea0693e285330a64524446d839e521222bc67121a9114e3458a3e889717744aa4449869a02dc72e421788fa085c430410982121c22179c88725be0bca223c53106ce1e942e144458f961e8c2f083e70c72026c14a9112887b02dc7fa89ec886f001498c9333070106f617f81bd05a110c63538280885f36148ab87e320fe309a185c77d0d32166c00287c90d8a126c8d88f0506161c020b8c5d10b96039c0b8407180e224f2106d0c520e5011e023820c86db011c1b64159808e0562215c0470b51109e02388808847011c46f441f808e1d1a20ec0470a9d106602388d6802b011c00a4413808e233a205c04708550ffe02388c087e3011c45f43cd808e22f21e4c047116d0c1602383048767011c4594389808e22b20bcc0470fd901f602388a6805b011c0164063808e01f2030c1791cbd01261e48218808f011c03180610335011e1c484e510ae011c02487f68713011c024840d10ad0dae3048c9a86b3104c952435186823dd21a1c5eb29c6477a183c60b299d0be634b913885d3256c5a3832d15750b86a0f90da859f0f3416740138af6004a167c60302d10ace55980c8842f070c43742118c2a02e41ff41e584160a8c0d991791f79074e12286c6839f147c1f441c78f0620bc24a41a1826e036c48841238c36084207fce5d1796)))) (q (q (q (ReplayFast.packedGroup 6 0x5a41fe93308053001c0018df7003636e40948ea929160f840d04021800210cc28780071d62000c6fb801b1b7203dc094848b09624b3c75481130e5e1c843c880211d5a410c9ad946b1a4e01fc996402181ce0ebc9ae8467069e0f7c0374001800e00040179042803b001c758801b000637dc0298029091a3aac00e804d004200be00d8db926b6131c0174001803601249d28525075e000200ec0071d62000c6fb848d1d56122c1d383a30039013602980290916001c001805b1ae63ac46fb848d1d56013400d8db9025200c402080571d4205b473c805d02fe38b49aa8a1d0f6e4ddc3cb83df0c0608e400788051e4e079c85184c91d52528c5ef834f0719017600d8db9000637dc0948029009a35cc029848b000e016c02b8ea102da39e4758848d1d5600c402089e1039e14945678a1d01d21edc9bb87970c0608e400788051e4e079c2dc90a309923a040a093f50332528a02dc01b000612fc10c83e913c1015e02e80528053014c0038eb1000637dc00d8db901ee04a402b802909861f1c39681148053016c0298057000e3ac40018df7003636e407b8eb3005201a40e781c28053000c02e8029097d017600d8db91d66147ca4a84e5005d016e0298057000637dc00d8db901ee00c47508a71000e3ac40018df7003636e4094808f2916130c2a887c480af001c75880031bee006c6dc80f7025201741d383ab1d5a3ad4024836d1d42048439d87350ef61cb42b684bd05f5014e759815b000e038200ec01d1d5901360038eb1000637dc2468eab0916006ca4584b5009a015c594404d839e3aca01ac1cf0431001e003851b1d6500a600d802183be025a003c0031bee001c0cf8e5702e6069a003c029000637dc00d8db9004201d403c83b1077e3aac75992b91d6a3ab40018df7003636e409480310e6a1ce4396803500b605f40f48ea11d1645bc003804389ca0bba01ac0dd25da395a010c0291d5a000c6fb801b1b7203dc0948031008200840a68ae909be122c354811f0e761ce43bd80351d42013474080c5001e037c0f38f9107364d447554035800637dc00d8db9025200c402081790d82003c75a80df07521a8a010c0351c5a006c33780291d5a395c06e8020806b395c00d8db902ba00a475680dd000602146fb4029832638b45cd8e57077600040018df7017e0212000ce2d003636e40008ace8043000c6fb801b04fa36e200dc01b00423ff475640218042006c0018df7005238b401a80cb01de038c074800f1ae6349c0bf80531d6204bc1d38061081e104475590a31d52010c39a87391fae1cac1c880a5052e33c2021c0291c5a00d400d80e31ae6014c75880031bee04bc021406180061d046fb4053803600d403a8021038d010e07e817f023900d67598f6d003500a69de801a8043006c8e581030861007607a8ea88037000c6fb8e570036064c716801d0a1e014c970401d832638b400d801d1d62395c0018df71d66254c82180291a4e0084245848d042e3aac9d6869905224422010c1730256020c0aa401b832600747168b631d66006c01080299f2a44647b440219cae3acc00d80031bee05cc82189e0803b395c0018df70082052400e8119262a0274759802900422d8c24e84db0a36010c984929b05623ad461e8ea90d5208f405f803518fe3a8200ec01d1cae014c28780031bee4c549708e2c803b254c7598e57017e05240018df702564c540218e2d1d56018426b88a501f20e5c1df8ea91d5a3ad401a801d1cf20b0c75081eb015d018624e809c80a703740298eac80af428c76d8ee122c215c4364405381b6035406780531d16349c6b9844f010d014e06d80d5019e3a2c6938d7326364a0c1f783fb04dd00be5d88e2c800300045d84003800600469aa8eb28007395c04080c100061acc0298e2c800700bc75984e501824c6472b80030a1e015c8218eb11d6603340408e2d02ea35cc92780711a4e20ec00840579cae02040a192ff1c5a4b7c48e8177084a3a9a029c139123900be040891c8007015c7558003027a0c0c250400380ae3aac0608e57017e0204750813700c23ac4017813108664b3c320917926323aa4a458ead1a4e01ac02980028263015c75580611d6200bc72b80c1017e0204028931900d5018672b8ea1026e015c75580c1017e020497f8e2d00c206543a48725026235cc8b2840f263e00a48e7413187624b5401492ea80c34bfc71683b10182395c0ba92eb00c235ca02bc0811cae04f497f8e2d02623a840da817502ee4bac6b98ea70042160c02b800e836b04f497f8e2d234a36e472b80bf14f104c609e92ff1c5a46946dc8e57026200c406080bf010204e40ca874f26763ad459181ee827b0204070413982ee04f2035cdb900d6522c09c808f9d42078c04741399d6236e40188e5702723f8a035c06b1cad023e0ee8e788023395c7588eb320863a846dc8139001e00440f38737011e4e94397948b230238b20d3ce2d03271394759413d85b63a9a070ceb30036254a05fc0dd01aa033c7568d27249e35ca040d1a5008b19bc1774039a34a0bba017c3a703b645fc75640119ae6014472b8ea1001e32fc65d80e102ea12fc716810525d63ac401c8e8100223aac253813d05a5004614e82290446098401781e7026e036c1ce8045058241ec05f8f4309720044a6f841506b100e672b800f026e020401c82e31d4d) (ReplayFast.packedGroup 6 0x232c270838a807714244ee89df0962143c02589d90a16276c01d843b13ce119400b8ecc8097012c03b809713c2026c4f689eb13ba19e41e880b313b6141c4ef84710962020c3498451011a023c4da87c106be123ca3f837d03be5342059c097013627b44f5804b13ba103c2868473016e02cc3ee830d13c502ce30a881b1dbe02cc37840b7812e026c207850d123a11cc4f6861513d6270414984d501671a24140409b8096025c4f089dd0a16276c04d89eb0a12277c4c180b28137012c03bc5ff09ea2b42025c09713c22774025809b016e417c4f589df0962279c05e82b11da624740cf8076817b27844ee84b1083a142c4f189db0fba20843e0879b0616279205bc50901370b1c4ee809713c2277c4f686930096279c04d89eb0cf2023404789b5010e1f041af8f031ff20df44f1877d0bca06944f2860f0639026e4f680970d26012c4f389d113ba13d4465809b105a47ac7d09057138e27944ed82b528d220e204dc9e913c21a4c23887b51aaa3b644f2857d28ce278a025c09713c2277405b89ed058e277c349875b0f6627ac417882d0bfe1d9c3e08f0306fa0f4427a86eb064e11ac21c91970096270404d8c79045a271c54293a313b502de4ee80970a1202dc05e84f5232d02f605b89e113be12c400b89d113822474194891d09ea484c05e40b793c2277c4f589830a16276a059d21d13cd02be197891c812f025c27f89ec812f13ec0578097016313f44ed40af89f6277c37789dd13d619e4057801f010d02be4f586ef13ba19e427d808313bd029e27d80a5810e277a04bc9df0d26277423885ff271227a40598675012e279c4e5889913c620b434187c10f6a12148798e230d5a07ac1354097a71227a484d868313c60f2c09189e4807700ec03dc4f3004d00ee4ed89dd13c200ec4f6850913be42744f1841d1e16016448e403b93b6278421d83c513ba1bbc22f850d13d21a6c474867d0d5600ec003807b13ca1b0c1be869112910246238880106fe12c43d3408f904220b4857408793da27ac04389e111aa42f44f3818d009e2472043c9ed13d61a4c04389e9096a278c2f287b9218e06ec4ec8821185a1ebc4f382210ce5021e04189ed0d26122c4f5808713d202344ee867306be23c44ec80b304ce11c4240835f000a52ea046c7b10f5e3b7c41090ae810f122c2cf8ff911ee02141af90a313b612bc3be89dd13ca434c3df879a810b01a4365408393da27ac46a89e681030cac5a4407f96de525c57140799c1639cc3fb817b089a3aea03bc1cf009d01b6034869d221101ae4f189eb13ba20344ec4069839e01ac03b807908c603bc07480e30c96023403684eb02c601a203ccf1900d501de03b806b80d60faa03bc14704020c2420980a680d7118c035407188c2007c13a842b09a61b2a037d325106a03cc035c461060901a63d6891c80c31a84128405f8d2e230a02ec36706c61dba02bc07700f2264c432402780ae009c02e80050dca17cca62833329ce465c8478aeb1662294455c84ff09f62d1458d89e71de61d9458687830b7a0aa202bc02700ba531419994e7232e13fc27d8057148a2aac5728af1111a276202bd4c50666539c847937906f2465c02b8a4f20ea292202bd4c50666017401380050dca13eca73908f26f20de427f85f3232e015c02f806116262cdc5a48b2129b21d4a030c60900c241d44f18765162d0186582876513b9017e55790751569015e0308056804f539c4a5805f298a0ccc8478955129e01a44af806b004e256a035c12d057101a68cb80050dca17cc7b9806880c30d3434e8303122a445c04e908703a22414a1c85aa80bb017400286e50be6465ca62802700c20d2c157800f00b2004a013c0050dca17cca739197298a423c34e8303122a445c04e8007120a2a1c48681c11e5e008c01382f10162213490d948500d30abc009800e80c3539c00286e50be6531402c894b12a601740cf833b211e39cc883895512be527c4ad405da98a539c8cb908f00ae017402c894a80bf001437285f312b10176030805f211e465c02b80050dca17cc2e585c5298a0ccca73805d123a13ac0eb88e712b2169c22189cf1d7a3b4405b8fa9053e0a3a030d08f232e015c02c94c480bf423c8cb805708f9017600286e50be6539c8cb94c500ba11bc0cf8b6d123a24b475d91a50202019a02ed4c500ba016402f80050dca17cc0cf94e7123a254c496866112260a0448392de80bf00140cf805f19a6247449681430cc20a0424c838080bf531415f91a510ed01768cb908f00af1a7402b405b800a09141694057a22e027448b4053881a2472026c1c51635007621a801c805f0cc420f40298d2a0d92010c3450235007607283748023077c008401b850e4dc2008c16319662db2003c69b00761b1a001c0731ac500060008011017e395a000c0070002007400890428003000400e850f000637dc00d8db9004200a425f8049256d00a69ab801c804310e40038eb1003636e4a45847f1d660fcc06b8a0680030074287800700023aac010819f208500860038eb1000637dc287801b085245e40f98d27076a0ef4a45805e800300742878007003636e40018df70866000401080291cae410c9d280e7075e119c7598e2d07e605cca458be280530074219850f01c64d6c263946b25ba349c8ab8e2d012200a41d781f280533ab47598029080a)) (q (ReplayFast.packedGroup 6 0xfe2328e68803300cc0298019158a0c8c01f83eb013d014e00c8033158a0c8c3258005262a0b4c0b5933a807f00cc00c864b222e1ad436083f88033014c03b803300320c8c2e8810d106a00fc10082d08033014c03b8083244600cc002931500324a543dd809a8107001434d815f07e20bb418d407780a6021c0028077262a0c8c4a38419193101de019807712260fac23e4077800a01dc272832109c2091203bc07709ca0c8a03bc03324460b4410a810d007e08cc2a6857507d613e2029d21d05ae0b4c03b832127fe0c8c041821504661fd416d805280ef0b5c0438033000a01dc9fe831f1dd20ab42e8803f00ea20d4902888508324f7c1f584e502b1027e2728a2080ef0b4c00284eb048900ce163921d07fe3e0400a843900661154231845b0a4a073c05689f3129a252c4af8951102a239c4ab4033858e48741ff8033000a143430f809b06420c8c08585cb00b62a6403b409b89ca067c0ac409782220c8a037c21b005900ce019907300660b4c0a782d703ee108a019c149012a108c0a48097006626e40ff855480670c8c019809b00e6052404a83bb00de148426e406f80de2d8204dc1f103da0b4204bc087084d025634e809c810f07ec44e408582920562041c1f519c901de191840d042a05c2037c2ff0602018a035c19f00f6067c377895d00de19c434582f500d601dc49e914f105a1ed4357857910561c1c41787690c2e1ac40a5818d01060b6448e93e31e3203c4042894d030e05449ff893120ee09a419389590c8e0c8a042d19112ae420453a895512b217c4a084083800a257433893fd126241dc193831f0832254425a894e80ef19c403b882b0e0e4fbc1939077282624c203bc68b1ef23d4c4ab861508ea2532037c6ef00d61a2c17a894300de24f437a8671105a20ac3da87810e0e1abc18985791262466c3bb895721022552037c6ef00d63c4c4a1867102961a2c17a914f0d1a20b449887b50d5e15e417f877712aa028c8ad895912ae104ca24406b92be04b40a593e3001e257c0358337127901ae14a895f000a0cec17a8ee906660af478c890901c60c0c505895912ba0a242528ee518de256c3388b9480cb0ce4000403d807a1032025c06701fd00ee8d28cd2802b277402589d9007627ac03589e5002a142c0374015802a0194006804b13b227744ed8077083a278c84e836080ef01ac4f2803b13d6012c4ec89dd00df27b47bd909480d70054032800d007627ac02589d913ba1df49988ff913c60d9c035834313b501ae032801500961df49988ff913c6166c00689dd007627ac4ec91210e36277a00ac00d007627ac02589d913ba279c56b88230f4601ac25889df00de278ca75801480df01bc03289dd001a01ac25889df0d3612bc33f85990d8501be03289dd001a01ac25889df0d3612bc01d89eb13ce2b5c41187cb009627644f289030af2230c642406b93ba00ec4f5800d13ce2b5c412870b00962764221851280cb003428789dd007627ac33c804b13b209e403290a113b50196285804b13b200ec4f589e913ba19e44f6808714de277c00ac50713b5003601d89eb13ba19e44f0800d00ca029a006c9e10162278400a84fb13be01944f68693001a278c02589dd13b201ac30d86990b3642b4257808480d727840e784fb13be103c02589d913ba00344f1836713ca0dfc48a91fd23563afa032c4ff13c1005602589d913ba00344f1803b13d6279c00a88c913b5005600a89c713ce183402589d913ba00344f1836713c200ec4f5867910aa214428289ed212a0b342a288231042206c2bc858b0b1a32143d187cb0f5e3b7c890835713be11c4349879d090e214c7aa84b7035203ec19f82ba802b012c4ec89dd001a278c1b3803b13d619e400a89db078a01944f789c1123a0aac3424065809627644ee800d13c600ec4f588c913cd005600689e313ba00ec4f5804b13b2005403289e7059a11d4642406593c2115449389c100ca0a9415383b3222d0196006804b007627ac3258579015e01aa00ac9e10c5a003400a8065054611549ea406593c600ec4f5804b13b227744f382cd0af2466c6424015801a278c4ee803b13d6012c4ec864f101a15e448a400d93c200ec4f58005002a274403b808300de279c03289db0a0a0f5c4f6878f0c122704006833b00e30b1c34e830308024882032c07700de279c01d89eb009627644ee80710eee15e40324071809627641e289d1007627ac2f589dd0cf21b3c4e082050e4e208ca23938513c901be2f886210b3e23dc037932500e2190a041c9e1002a274403b89dd007627ac33c80951382020c393841d09f623dc40d89ed087a277ca8989da812b01dc02582e10175020e4f389c7002a27444ee803b13d619e402589d91382193c39388230ece517448e407793ba00ec4f58679058e277c27f8086802b00144ee803b13d619e402589d910a20c3448e89c105261a1441188210f461d9c3f487af00ee27a400a89c704065174117940f13ce06c40f085f1071e3cac9b6809f13ca0d7c2bc85330c261224a25880b1a0d0056002830d00ee00144ee803b13d619e41638015012a029203bc91d0096277401d89eb0cf2270434288230ece0a4c4ec808300ee271a041c20328ba08bc26689e680ef0054069403b807601ec4f0403b858e00ec4f6850f033e012c4ec89dd123a277c56189e7009e) (ReplayFast.packedGroup 6 0x407c34b86ff0c521424583800b014619e4238802923e5028e2bc8b7b002e15ec02f8b7880171a5c37f8629203e13fc57b867910121f9438390c723e62ecc270800a812714240498097802e445a049c697080e407c5444071800a01c200ec01d046101be082812509ca0614489406990fe4bfc025405180a22b3a02dcb1b06fe2bf202bd16f0c9501563608068808f083c218809703720f32021c5a106de2f9a01bc5230031001e00389508027004c0028037033e016406980590cd21384200808a806f0adc02c4013a7fe0c9c01b913f002624f201bc00512be1a840af847b08f20d1c037401381ba44744158707223629a449a40078026250c06e895f000e24f401b868d126100de003893d12860374009895f0d2647ac4158707105a1ed486389550eee15e401b8953008623540c589590e86256a021c1bf01ba250c329867100aa256c1939114806f037409d80dd0026257c3498007127a250c8f5882b0e0e431c4aa90db20c21b644a5832706e200da01fc6510b6900de27e8007127a250c009895f0d2647ac41687c1129e00dc34e86a512b6125440e40378732064407c81bf0145001e009848b006e254c01f8065056a082c049838312b6016c34c8006807f004c4af80dd12b200fc03287b30c5a0f5c0ec85fd1056252c4aa87070a0100de009895f0d26037401b8959007e18b41eb894f008607642fe894b12aa1e7416684af0af2466ca2f8c6e808703744a7867912be02f4096948e807f2564009895f01ba250c4a680a920ae20ac383803f1262529c4a7403fa0ae20bc3f494cb12ae23ec53b80b4806f015c27e801312b6257c4a69057105a1f044a78d55096a00fa009c0470086004c4ac803712b60194049c0dd056a082c4a5838308ae2532021c01312b2122c27f8043006e0ac2021c91d0026256427f8953127a187401b895b097201942fb850b0126361c4a64013808e3dcc06e801312b619c425c850b2a0e2532009c0050916005c34b86c30af202ec49e860d0c6203742ef847b08f2253c33c898301a23d744a6894b0086004a05ac69f12a9011e27f89528087011c02140578d3a001a01bc697000f019401b800500ae445c181800707f100de06e84fd003e25344a584fb12a2250c002803712aa14c433b80b5128602f41e284ff01e604b400d86150d02167449e40b5878a17ac36b8823103613fc3d48edf0312257ca4c893d0c2a0cec74680b4806f007c7fc80370b3e40c41db86c52172095a07ec6a5000a09c2068ca4320c102064ad8a8b01a2005405085df01fa03fc04083310c6203fc5a4820f014243041918f8102ae00bc18686890d4a0b749e98b33079e31bc0d881ac81ff4eec27f805881fb028455d8519161d034631882b2815b3b2c7998ed4814b02946c44091867a2ae202ece7321763aea028d377143900c689f8090803718842fb82a104160a8c49383d507b60f7481d828d0036073407c402582c6334c07480ad004a4c6c0288acf22b2092410f846f001e38fc6e58d891cf600c406881e101fa01747698135070e1c44a4b875706f214f40db405d99a6372c567816322b2092473d846f001e078498d8d8901a200c407480ad004a0144126821f28423b0c07f83bb033a0efc76788db1dae154c29f8b9116ce043c02e40ff99a6084c56740fd872e0dcc76183a307423b3c0e48ed281e346940b140c981e2032207dc24b0786064207cc49f0501009e01382e881ef009c60340f5804e3282079c027059503c6013904a81df009c70a40e7804e2ed2072c0270671038601389ba81bf009c5dc40dd804e257206dc0271679035e01389be81ab009c5be40cf804e2c02066c027163d032e0138b42818b009c53240c1804e2c4203ec07d064902fe4c8810918c5006e00d8310812b0b6c98c82d280af0c0c04a80bf05a608dc02b85f7078d02fe04a82c907e902160a28084812b445c181809505a902f6013873e8143009c5a34091a0a6455c297408b80221e6203dc0110f590196013806480ef009c558832d163d016e4a8895f12a625344ab8a811295015e7b980c2809b0abc02640438c520b3a01fc79b12ad009e03d8043004e00fc28684730d360a02013c03f0d2e19f401384e102bd00fe03d847d033e417c00a8043058e0ac42678057031e013c142803e80af01ec054894d12b6253c4a8894b12b2427434789550122165c4ab4043808602840134043804e010c370807b033e015c28382b109c2016448e8217292639bc71d810b02ee3ae202bc4e5004d010e01384e500ae01ec01385070562010c8d2819f09ea016c48e82172925016e88c816e80af0c0c02d88e90cfa010c03b81191e16015c363407788f602ea02dc04300f64b5c0a4823d05a2446478585072362022a021c04300f641cc03b40438a0e41cc013804318f201ec0cf805b123a085c169800509ca138418a82450c7d016e03d819f15b5010e03d8027033e010c03d8027033e0b4c1808437017a138402d40bd923a1394443406f8abe01bc19240b790fe41fc49640b385322c32058c6d11dbe16ec32f40af8c420f62054c0091295029e34e81d2814b41fc00840a387a213c430180a92835027e9f580030b5d019639f80648117070404582d2809b0134007409b8ba206ac9668252810f4cd48ac802321ca09fa041c499086101de16382b080a738c469481671d49))) (q (q (ReplayFast.packedGroup 6 0x8419387b500ad00c62298031163a2bfc3ae8b0e806319c4047906110363b7c7d094b115e62bd406f8afa803300640e7801509f613f401880250a5e0104025906900b900c60128030806705149f140318032073c27d84fd0a5e012c0278007006600c40998014809f005401d878520d223fc3fb4019839e005427d84fd001a12bc29185210032134c0159179003a34cc9bf88dd0202035c4cd8971131e09dc3ce80b5135500662908523039e005427d84fd009e025c00c8069008241a4835807500e603248e880d0808301f401d80068033148402780db0a46073c00a84fd001a01048bc801d015e01bc00c803b00b62dbc4b8401980ca03d400c40418a42013c06d8523002a00340208064809f148c00a8063009e01a2031c4fb09fa3264063404f8a4200342918015069a010603c8019009e1032007c00f1ce63b3c7518e0b1d86079c0208bc280571fdc89981328013005427d84fd0a4a148c28f802500564e0c9de8fc70f6e018c03f90a31026220c5728319143a0022031d3eb0a4a148c28f802b0f6e4ef403f937906e500ae9f580830a3e148c292802b0296051403f82d505a609248ac402b8a46445c00193eb00c6038c292851f010600949f1840b001e13f427d842d0a46005403f8b6f009a03f45728c87013e18cc05640258056147c01285230a4a01b4017806b27d6456403f8083a1724e5411240258056149428f84fb000e0094035c14526f64f8c062405b86aa4bc4277402b89fa148c036851f09f613fc02d87b7277a28744af82d300d600aa02dc4fd09fe13ec292851f1f8e4e0c00a8883009f03d418c80db069900ee01d808a801b13fc006804789d6075a006c0a3001a016c081819f009e00143dd400d80b6445c04993b705b21a84023850b012623148b78f0d21c6003403a81d701a602642bb408188f203e2023c04f002a1424023800680b73dcc28480c3056100762e4801d00b501e60a1800501060b9c1c0405ba0760312026d21b020e00147e3804d02160c942eb8224809b04fc0cd80e91f8e001c28f80f0807f083c04880ca805f0cc4017803f1e264f8c0a282d2807f00bc001819f27d60c340e78525007e010e04880e6807f000c9f5805b12ed00be09383310032002c107831f06760c349f781bd005e077c05c809b010100be19881bd27de005400c800b041e0c7c19d830d27fe01e4040809b011200fc04a8157005e1a940268042813709544f985db12be0b144aa4079a7de005400c800b052a02cc04d89f3127a112c4af860d0dee20bc3e58637139e239c96f807880670c6401940bf8cca19a427380be8207142400341019ce6382c0bd8eba80af197432c8482801718c4005400d80ae0032061c0c30019015602a800c81ff07940064037806e003200dc01b0019027e318809e81cf2e8c006403380660032036c06d0019006600c800c81c351bc006401f803e003206fcd55001902be057800c81b7249c00640d588120032069c23b001903465dd800c81970f1c006404f809e0032064cac50019031621f800c817b0e0c00640b98c624a2a05bc6312a1502d6a88800c816718c42e040b18c62093a054c1b300190296150800c81474874006409b8c62450204bc6210019024e30e800c812317dc006406f8be20032033c6310c5d0186151800c80bf116c006405b8c6216c2026c6310b4d012e231800c8053192c006400b868e44bc27f802900160164030404780264512014c4ff0a12096ca28850b001a013401480c9001e243c52389830165010e63786fc807f0cc4023402b862e0382014c6a1092500360068b0c8043023c36780b1100e206c01f400d801a0b1c58d400d801a441c065800d096219e428a87d10f9e1ebc38389b50fba43dc1af8b3121b62942006c02b1636010c025800d168a032c33c84710d26023c3e0805b0052008459c405b819617b42f28a51061a2cc2021c05b1511003655c804b168a00ac00680cb0cf20d040218007065a054c2c9882b0d0216fc2d986dd15f1016e4ac800d164e13f457e80b9039e096c052404b89fe2c9a021cb1b005713ec593402981963dec36a400b8016142434b86ff0c52407c57a8029002e2c6a014c00b203e142458d800b0a121a5c2038a830016142434b86ff0c52101c80f84ff162a110400a8029017210ba014c4ff0dfe18a40c28407002a414c81f80b700de012a005d1170016005427f85090d2e19ec00b86ff0c52173c203901f147a13bc83f8a5d00d1002e00a901f0d2e1bfc31480930016142400b8fb318c2024402d8eb68017002c34b86ff0c52407c7d980db16722bec4c18b0a801713fc7d98b250126142434b86ff0c521814203901f1f6613fc00580df01aa005c1bf80291d6e00ac2bc88090fd61fcc3d587ff0c46031402186370b6e106c05c8014808718a42e2825f04c63a0c6c0929d013500ae765805f0af6039a014c509203e13fc06f80170d2e1bfc31485c5080e3ecc96c8395072646ac01580430d964fa4073857b0e61002e04985090d2e1bfc3148407203e3ecc27f800b1d7600a42bc80a306fe3b2496c839518c2362401586cb04ca4fa474240299dae46ac764837f012e2dea005c5090d2e1bfc3148407203e3ecc27f8b0708e2002c2bc80a306fe02a40148c611e0a3adc27289e114ba031c03340298d2e407c27f805f176600a486340a989fe) (ReplayFast.packedGroup 5 0x3400a81a30a1a073c00b8acf234a036200bc1cf034644fc00b866919da0c4200bd13f001a0b1c04a81cf26f24f4427480f907a603ec004828313220a4417840118416003403080a9012e004407f928105ca13a40524011841602f2006c017005e00540158011001a006c018803508fa063c2244035802e00ac0088031005e003400d834d002a006427e83eb20fe01a2018c02f001a006c1a682c7022e067c00193eb009a006401c86a503aa0bac78c8f1301d200c2008c02b002e00bc00a805909f6073c0068035009a149406d834d0022060201ac01700b200540e7803a8057005401581cf006a00ec01a802b039e13ec00a804d00f500d600b802f005600e400c941d0d4a00d49f5809f00121ddc30183770fc100d627e81170032073c27d801507d6326498a9069290a01a401a80f68057016400bc69d002e067c1988039060600dc015401f833e005400f803a802f005c01ec523222d005e19883ed0d3a005418191170a3600e400b803d19a60b2498c8a6d0516103201ec34d087a47a498c8ab6807313ac14040378d3a027488b40358112001416e8081048900c604880c91dfe010a016c4e5001500ae07b8ae6801f003c003401f89ca067c003801f001f00e4007401f89c2001c05d8058801f001c01e8014801727cc5bf8218800f037400f82c7000e003c193802b12a6002c017803700d900ae018850f058e001c377800b007e007e1638007006200b441587070055003e00782c7000e00c4016882b0e0e451c4a7400f806a24c41638007001600bc00f800e806b0b1c00380310dde002c01f89308063257c006800b81ba0b1c4a8800b0eb6253a005c2c7000e002c4af402d81560052015c94f0cf243dc49840178a06005c006402992ee00a200cc525039e00b400c802b290a02240768f110632045ca0e80f905ba0b52015c525039e469400a93a50fed006601680190a4200aa00cc525009214940e780010fde00643c2402d8a4a00b40248525274a00c400a402d802a4e94292802d0063469443f402d89fe13ec9d285210a4a00c43c2834927ce0924044935907de03b402f844f08b213ac01a804102ae012c36582f706ba00b40d785672796019a025c0150d6621fa020c30501ed00d600a887f005e090a018c52508d900ae2758005014d008601a801d839e4c542974019839e11744f98b7f005e4dd2007c1cf003201b40048e73002a13ec27e850f0a42134c0159179003a34cc9bf88dd0202382c13b812b016a00a4a3b8055001d006600c84fb09fa008406080cd019e028482b882d0f82037c077881c8043114c0188ae315da2b84572867508e212d44d0808f011a)) (q (ReplayFast.packedGroup 4 0xc00083eb09a6003407283b8801b1a7489f822b032d002601e8003839e00342928003028a066c9f18029001203f40584009839e00342928003028a4f8c80e80c501aa0092001c009001a149400181cf000200440b19159266a03a40118f1905aa021c0e093f50a9a00a2008cf1308ee0b4c89f80e4801b00240e78cd3001200540e784fb2632022a004c011001a055c0e780190002005c07a800907d64bac000801510fe4bcca42400989d6000447381cf0032000c9bb800901c202dc04f8976802f00440e7800100a2006a008c019277a0072006c0650003007c00b8011004e00bc27e82c7283a00e4352839509ca13b400693810a4600c404f80010eee01dc63780ac804f0044010c69d0071007e0088017001a006e00c8020802f006c00b80ba8037067c008800d005e00b200bc00d002e0ee40174017833e005c008800d017e0b1c2738085230d005e0238011801a0044007c19f001d004627f800d27f20034000800d00220d34106843d002a03cc01382c700ee005c0b08165227a20c438588c708fa073c0298dbb203a396a00bc011069a10f47194011802213f400f4011801a00447b982c7002e14340e78c4b279214941dc809f143a00cc4bb4017a2f200140068015002e03ac11f824711e60b441368f1906020bca00bc2c722f2) (q (ReplayFast.packedGroup 2 0xc0008015000a039416482bf11fa002c91083190025002e002800300b10016001819f000200540028b6325e646942064005800a1394001819f00160b1c0ac400b8006067c897800a800b00341768003000a060c158400d8042000c007400981ea01c2001c0030d3a00e400180090a42445a004c00909f6) (ReplayFast.packedGroup 0 0x38001000a000c0cf80448003000c000805901ca00240098014800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28450 : (runProg 6 (evenMask 217) (s28450,get4 s28450 0) p28450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4231 := (m.poolC true [22, 49] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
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
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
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
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h90 h91 h96 h106 h109 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u45 := (R u109 Z2295 109)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s28450 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R Z5009 u79 79),Z1023,Z1023⟩,⟨Z1970,(R Z6086 u46 46),Z1970,Z1970⟩,⟨(R u117 Z2788 117),(R Z7274 u46 46),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4382 u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1172,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1172,Z1172⟩,⟨(R Z2157 u46 46),(R (R Z6398 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u90 Z2976 90) 121),(R (R Z7596 u64 64) u128 128),(R u121 (R u90 Z2976 90) 121),(R u121 (R u90 Z2976 90) 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4652,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 (R u90 Z1423 90) 91),(R (R Z5606 u32 32) u96 96),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R u111 Z2432 111),(R Z6760 u46 46),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3317⟩,⟨⟨Z717,(R (R Z4859 u78 78) u106 106),Z717,Z717⟩,⟨Z1787,Z5746,Z1787,Z1787⟩,⟨Z2671,(R (R Z7021 u64 64) u128 128),Z2671,Z2671⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,(R Z5040 u79 79),Z1077,Z1077⟩,⟨(R u111 Z2008 111),Z6170,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2836 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z249,(R (R Z4447 u32 32) u96 96),Z249,Z249⟩,⟨(R Z1208 u32 32),Z5299,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2224,Z6486,Z2224,Z2224⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7696 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4740 u78 78) u79 79),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z5624 u32 32) u96 96),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u111 Z2485 111),(R (R Z6828 u64 64) u128 128),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3376⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4887 u78 78),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1831 4),(R Z5788 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2706,Z7072,Z2706,Z2706⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4008 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1115,Z5108,Z1115,Z1115⟩,⟨Z2038,Z6250,Z2038,Z2038⟩,⟨Z2904,(R (R Z7397 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R Z328 u79 79),(R Z4476 u106 106),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u90 Z1327 90),Z5521,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2259,Z6574,Z2259,Z2259⟩,⟨Z3098,(R Z7804 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R u68 Z580 68),(R Z4782 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1569,(R (R Z5647 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2581,Z6908,Z2581,Z2581⟩,Z3445⟩,⟨⟨Z913,(R (R (R Z4908 u32 32) u79 79) u96 96),Z913,Z913⟩,⟨Z1865,Z5868,Z1865,Z1865⟩,⟨(R u53 Z2735 53),(R (R Z7157 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4100 u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,(R Z5156 u106 106),Z1135,Z1135⟩,⟨Z2073,Z6322,Z2073,Z2073⟩,⟨(R u121 Z2930 121),(R Z7464 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4556 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1377 91),(R (R Z5587 u32 32) u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u111 (R u109 Z2322 109) 111),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,Z3203⟩,⟨⟨Z655,(R Z4838 u78 78),Z655,Z655⟩,⟨Z1720,Z5689,Z1720,Z1720⟩,⟨Z2639,Z6940,Z2639,Z2639⟩,Z3505⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4984 u32 32) u79 79) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1937,Z6006,Z1937,Z1937⟩,⟨(R u53 Z2756 53),Z7190,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1043 53),(R (R Z5014 u79 79) u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1974,Z6110,Z1974,Z1974⟩,⟨(R u53 Z2808 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4424 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1176,(R (R Z5243 u32 32) u96 96),Z1176,Z1176⟩,⟨(R Z2162 u46 46),Z6422,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2999,(R (R Z7642 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z431 65),Z4674,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u90 Z1435 90),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6770,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,Z3333⟩,⟨⟨(R Z730 u47 47),(R (R Z4864 u78 78) u106 106),(R Z730 u47 47),(R Z730 u47 47)⟩,⟨Z1805,(R Z5770 u106 106),Z1805,Z1805⟩,⟨Z2677,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2677,Z2677⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1092,(R Z5045 u79 79),Z1092,Z1092⟩,⟨(R u111 Z2012 111),Z6186,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2846 117),Z7353,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z264,(R (R Z4452 u32 32) u96 96),Z264,Z264⟩,⟨Z1221,Z5312,Z1221,Z1221⟩,⟨(R u111 Z2234 111),Z6514,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3052,(R (R Z7747 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4745 u78 78) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1508,(R (R Z5635 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2493,(R Z6852 u46 46),Z2493,Z2493⟩,Z3385⟩,⟨⟨(R u1 Z819 1),(R Z4892 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1837 4),Z5811,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2714,(R Z7078 u46 46),Z2714,Z2714⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4028 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1119,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1119,Z1119⟩,⟨Z2052,Z6270,Z2052,Z2052⟩,⟨(R Z2909 u128 128),Z7427,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R Z333 u79 79),Z4492,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u90 Z1331 90),Z5535,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2268,Z6634,Z2268,Z2268⟩,⟨Z3102,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u68 Z587 68),(R Z4822 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1594,(R (R Z5651 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2599,(R (R Z6916 u64 64) u128 128),Z2599,Z2599⟩,Z3469⟩,⟨⟨(R Z941 u27 27),(R Z4926 u79 79),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1881 53),Z5958,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2740 117),(R Z7168 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4138 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1153,Z5187,Z1153,Z1153⟩,⟨Z2079,Z6342,Z2079,Z2079⟩,⟨(R u121 Z2937 121),Z7474,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4578 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1387 91),(R (R Z5592 u32 32) u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u111 (R u109 Z2332 109) 111),Z6719,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨Z663,(R Z4843 u78 78),Z663,Z663⟩,⟨Z1734,Z5695,Z1734,Z1734⟩,⟨Z2647,(R (R Z6958 u64 64) u128 128),Z2647,Z2647⟩,Z3540⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1949 u46 46),(R (R Z6026 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2760 53),Z7194,(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1059 117),(R (R Z5019 u79 79) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1984,Z6126,Z1984,Z1984⟩,⟨(R u53 Z2818 53),Z7297,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1180,Z5252,Z1180,Z1180⟩,⟨(R Z2212 u47 47),Z6442,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3010 57),(R Z7663 u46 46),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z461 u26 26),Z4704,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1450,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1450,Z1450⟩,⟨Z2472,Z6781,Z2472,Z2472⟩,Z3352⟩,⟨⟨Z767,(R Z4870 u78 78),Z767,Z767⟩,⟨Z1815,(R Z5775 u106 106),Z1815,Z1815⟩,⟨Z2681,(R (R Z7052 u64 64) u128 128),Z2681,Z2681⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3885,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1103,(R Z5053 u79 79),Z1103,Z1103⟩,⟨(R u111 Z2020 111),Z6214,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z2859,(R Z7366 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4457 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1232 u96 96),(R (R Z5512 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2243,Z6538,Z2243,Z2243⟩,⟨(R Z3075 u64 64),(R (R Z7762 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u90 Z1531 90),(R (R Z5639 u32 32) u96 96),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6877 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3418⟩,⟨⟨Z864,(R Z4896 u78 78),Z864,Z864⟩,⟨(R u68 Z1853 68),Z5838,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2718,(R (R Z7117 u64 64) u128 128),Z2718,Z2718⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1124,(R (R Z5123 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2059,(R (R Z6290 u64 64) u128 128),Z2059,Z2059⟩,⟨(R u57 Z2916 57),(R (R Z7443 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4530,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u90 (R Z1336 u89 89) 90),Z5553,(R u90 (R Z1336 u89 89) 90),(R u90 (R Z1336 u89 89) 90)⟩,⟨Z2285,Z6654,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7842 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z599,(R (R (R Z4829 u32 32) u78 78) u96 96),Z599,Z599⟩,⟨(R u1 Z1663 1),Z5662,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z6924,Z2608,Z2608⟩,Z3475⟩,⟨⟨(R u91 Z958 91),(R (R (R Z4966 u32 32) u79 79) u96 96),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5974,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2745 117),Z7176,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4204 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1160,Z5224,Z1160,Z1160⟩,⟨(R u57 Z2086 57),Z6358,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),(R Z7484 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4583 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z5597 u32 32) u96 96),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u109 Z2376 109),Z6732,(R u109 Z2376 109),(R u109 Z2376 109)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z677 u46 46),(R Z4848 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1744,Z5704,Z1744,Z1744⟩,⟨Z2659,(R (R Z6991 u64 64) u128 128),Z2659,Z2659⟩,Z3555⟩,⟨⟨(R u68 Z1004 68),(R Z4993 u79 79),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1959,Z6042,Z1959,Z1959⟩,⟨(R u117 Z2780 117),(R (R Z7201 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),(R Z5027 u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z2001 u47 47),Z6150,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2822 53),Z7302,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z225,(R (R Z4442 u32 32) u96 96),Z225,Z225⟩,⟨Z1186,Z5267,Z1186,Z1186⟩,⟨Z2219,Z6466,Z2219,Z2219⟩,⟨(R u121 Z3027 121),(R Z7678 u46 46),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4722,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1476,(R (R Z5620 u32 32) u96 96),Z1476,Z1476⟩,⟨(R (R Z2480 u46 46) u64 64),Z6787,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3359⟩,⟨⟨(R Z784 u32 32),(R Z4874 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1822 4),(R Z5781 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,Z7062,Z2694,Z2694⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1108,(R (R Z5060 u32 32) u96 96),Z1108,Z1108⟩,⟨Z2030,Z6234,Z2030,Z2030⟩,⟨(R Z2883 u64 64),(R (R Z7387 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z301,(R (R Z4463 u32 32) u96 96),Z301,Z301⟩,⟨(R u57 Z1254 57),(R (R Z5517 u32 32) u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2248,Z6562,Z2248,Z2248⟩,⟨Z3088,(R (R Z7790 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z564 4),(R Z4762 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5643 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6900 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3427⟩,⟨⟨(R u90 Z895 90),(R Z4900 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u68 Z1860 68),Z5848,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),(R (R Z7136 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4076 u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1128,Z5135,Z1128,Z1128⟩,⟨Z2067,Z6306,Z2067,Z2067⟩,⟨(R u57 Z2922 57),Z7456,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4546,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1372 91),Z5573,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2291 u106 106),(R Z6674 u46 46),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u109 Z645 109),(R (R (R Z4834 u32 32) u78 78) u96 96),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u65 Z1698 65),Z5675,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,(R (R Z6931 u64 64) u128 128),Z2613,Z2613⟩,Z3498⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1913 117),Z5990,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R (R u117 Z2752 117) u125 125),Z7182,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4231,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1164,Z5230,Z1164,Z1164⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6378,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u57 Z2952 57),(R (R Z7530 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4604,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1417 u26 26) u27 27) u32 32),(R (R Z5602 u32 32) u96 96),(R (R (R Z1417 u26 26) u27 27) u32 32),(R (R (R Z1417 u26 26) u27 27) u32 32)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6739,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,(R Z3237 u47 47)⟩,⟨⟨Z710,(R Z4853 u78 78),Z710,Z710⟩,⟨(R Z1763 u106 106),Z5732,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,Z7011,Z2666,Z2666⟩,Z3585⟩,⟨⟨(R u68 Z1012 68),(R Z5001 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1965,Z6066,Z1965,Z1965⟩,⟨(R u117 Z2784 117),Z7260,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u53 Z1027 53),(R Z5010 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1971,Z6094,Z1971,Z1971⟩,⟨(R u117 Z2789 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4396,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1173,(R (R Z5238 u32 32) u96 96),Z1173,Z1173⟩,⟨(R Z2159 u46 46),Z6402,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2977 121),(R (R Z7617 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4656,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R (R Z5607 u32 32) u96 96),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R u111 Z2433 111),(R (R Z6763 u64 64) u128 128),(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3319⟩,⟨⟨Z719,(R (R Z4861 u78 78) u106 106),Z719,Z719⟩,⟨Z1788,Z5749,Z1788,Z1788⟩,⟨Z2672,(R Z7023 u46 46),Z2672,Z2672⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R Z5041 u79 79),Z1079,Z1079⟩,⟨Z2009,Z6174,Z2009,Z2009⟩,⟨(R u117 Z2843 117),(R Z7339 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z250,(R (R Z4448 u32 32) u96 96),Z250,Z250⟩,⟨Z1212,Z5309,Z1212,Z1212⟩,⟨(R u111 Z2228 111),(R (R Z6490 u64 64) u128 128),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u121 Z3039 121),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u91 Z535 91),(R (R (R Z4741 u78 78) u79 79) u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R Z5632 u32 32) u96 96),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u111 Z2487 111),(R (R Z6838 u64 64) u128 128),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3380⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4889 u78 78),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1833 4),Z5802,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2709,Z7073,Z2709,Z2709⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4009 u78 78) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1116,Z5109,Z1116,Z1116⟩,⟨Z2044,Z6254,Z2044,Z2044⟩,⟨(R Z2906 u128 128),Z7403,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z329 u79 79),Z4480,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u90 Z1328 90),Z5525,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2264,Z6594,Z2264,Z2264⟩,⟨(R Z3099 u128 128),(R (R (R Z7814 u46 46) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1573,(R (R Z5648 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2582,Z6909,Z2582,Z2582⟩,Z3458⟩,⟨⟨Z917,(R Z4917 u79 79),Z917,Z917⟩,⟨Z1871,Z5871,Z1871,Z1871⟩,⟨(R u53 Z2736 53),(R Z7159 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4114 u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,Z5164,Z1137,Z1137⟩,⟨Z2076,Z6326,Z2076,Z2076⟩,⟨(R u121 Z2932 121),(R (R Z7467 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4564 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1384 91),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u111 (R u109 Z2323 109) 111),(R (R Z6710 u64 64) u128 128),(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,Z3204⟩,⟨⟨Z657,(R (R Z4839 u78 78) u106 106),Z657,Z657⟩,⟨Z1723,Z5692,Z1723,Z1723⟩,⟨Z2644,Z6941,Z2644,Z2644⟩,Z3527⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1945 u46 46),Z6010,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2757 53),Z7191,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R (R Z5016 u79 79) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1975,Z6114,Z1975,Z1975⟩,⟨(R u53 Z2809 53),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4425 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1177,(R (R Z5244 u32 32) u96 96),Z1177,Z1177⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨(R u57 Z3000 57),(R (R Z7651 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z436 u89 89),Z4683,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u90 Z1436 90),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6773,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,Z3337⟩,⟨⟨(R Z731 u47 47),(R (R Z4865 u78 78) u106 106),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1808,(R Z5772 u106 106),Z1808,Z1808⟩,⟨Z2678,(R (R Z7036 u64 64) u128 128),Z2678,Z2678⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,(R Z5047 u79 79),Z1093,Z1093⟩,⟨Z2013,Z6194,Z2013,Z2013⟩,⟨(R u117 Z2847 117),(R Z7358 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4453 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1224,(R (R Z5509 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2235,(R Z6518 u46 46),Z2235,Z2235⟩,⟨Z3072,(R (R Z7753 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4747 u78 78) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1509,(R (R Z5636 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2495,(R (R Z6868 u64 64) u128 128),Z2495,Z2495⟩,Z3386⟩,⟨⟨(R u65 Z840 65),(R Z4893 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1838 4),Z5813,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2715,(R (R Z7081 u64 64) u128 128),Z2715,Z2715⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4039 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1121,(R (R Z5118 u32 32) u96 96),Z1121,Z1121⟩,⟨Z2055,Z6274,Z2055,Z2055⟩,⟨(R Z2910 u128 128),Z7428,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z334,Z4494,Z334,Z334⟩,⟨(R u90 Z1332 90),Z5536,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2274,(R Z6638 u46 46),Z2274,Z2274⟩,⟨(R Z3103 u128 128),(R (R Z7832 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1597 91),(R (R Z5652 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2600,Z6917,Z2600,Z2600⟩,Z3470⟩,⟨⟨(R Z942 u27 27),(R (R Z4927 u79 79) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1887 53),Z5962,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2741 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4166,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1155,Z5191,Z1155,Z1155⟩,⟨Z2080,(R (R Z6346 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u121 Z2942 121),(R Z7475 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4579 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z5594 u32 32) u96 96),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6725,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z664,(R Z4845 u78 78),Z664,Z664⟩,⟨Z1735,Z5697,Z1735,Z1735⟩,⟨Z2648,(R (R Z6970 u64 64) u128 128),Z2648,Z2648⟩,Z3546⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1950 u46 46),Z6030,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2761 53),Z7196,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R (R Z5020 u79 79) u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1990,Z6130,Z1990,Z1990⟩,⟨(R u53 Z2819 53),Z7298,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1181,Z5257,Z1181,Z1181⟩,⟨Z2213,(R (R Z6446 u64 64) u128 128),Z2213,Z2213⟩,⟨(R u57 Z3011 57),(R (R Z7666 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z462,Z4707,Z462,Z462⟩,⟨Z1469,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1469,Z1469⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6783,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3353⟩,⟨⟨(R Z779 u32 32),(R Z4871 u78 78),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1816,(R Z5776 u106 106),Z1816,Z1816⟩,⟨Z2689,Z7053,Z2689,Z2689⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3886,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1104,(R Z5054 u79 79),Z1104,Z1104⟩,⟨(R u111 Z2021 111),(R Z6218 u46 46),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2878,(R (R Z7369 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4458 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1233 u96 96),(R (R Z5514 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2244,Z6546,Z2244,Z2244⟩,⟨(R Z3078 u64 64),(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4756 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u90 Z1533 90),(R (R Z5640 u32 32) u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3422⟩,⟨⟨(R Z885 u26 26),(R Z4897 u78 78),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1854 68),Z5839,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2721 53),(R (R Z7127 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3708⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1125,(R (R Z5124 u32 32) u96 96),Z1125,Z1125⟩,⟨Z2060,Z6294,Z2060,Z2060⟩,⟨(R u57 Z2918 57),Z7444,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4532,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 (R Z1337 u89 89) 90),Z5557,(R u90 (R Z1337 u89 89) 90),(R u90 (R Z1337 u89 89) 90)⟩,⟨Z2287,(R Z6658 u46 46),Z2287,Z2287⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z602,(R (R (R Z4831 u32 32) u78 78) u96 96),Z602,Z602⟩,⟨(R u65 Z1689 65),(R Z5665 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,Z6926,Z2609,Z2609⟩,Z3488⟩,⟨⟨(R u91 Z961 91),(R Z4968 u79 79),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 Z1907 117),Z5978,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),Z7178,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4212,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,(R Z5225 u106 106),Z1161,Z1161⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6362,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2948 57),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4584 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R u109 Z2377 109),Z6733,(R u109 Z2377 109),(R u109 Z2377 109)⟩,(R Z3233 u64 64)⟩,⟨⟨Z706,(R (R Z4849 u78 78) u106 106),Z706,Z706⟩,⟨(R Z1760 u106 106),Z5707,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2660,(R (R Z7000 u64 64) u128 128),Z2660,Z2660⟩,Z3581⟩,⟨⟨(R u68 Z1006 68),(R Z4995 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1961,Z6046,Z1961,Z1961⟩,⟨(R u117 Z2781 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3873,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1069 117),(R Z5028 u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2003 u47 47),(R Z6154 u46 46),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2833 117),(R Z7303 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z228,(R (R Z4444 u32 32) u96 96),Z228,Z228⟩,⟨Z1195,(R Z5275 u106 106),Z1195,Z1195⟩,⟨(R u111 Z2220 111),Z6470,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3028 121),(R (R Z7681 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z493,Z4727,Z493,Z493⟩,⟨Z1481,(R (R Z5621 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u111 Z2481 111),(R Z6789 u46 46),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3372⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4875 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1825 4),(R Z5783 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2697,(R Z7064 u46 46),Z2697,Z2697⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1110,Z5067,Z1110,Z1110⟩,⟨Z2032,Z6238,Z2032,Z2032⟩,⟨Z2892,(R (R Z7391 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨Z302,(R (R Z4466 u32 32) u96 96),Z302,Z302⟩,⟨(R (R Z1256 u26 26) u27 27),(R (R Z5518 u32 32) u96 96),(R (R Z1256 u26 26) u27 27),(R (R Z1256 u26 26) u27 27)⟩,⟨Z2254,(R (R Z6565 u64 64) u128 128),Z2254,Z2254⟩,⟨Z3092,(R (R (R Z7793 u46 46) u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z566 4),(R Z4764 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1553,(R (R Z5644 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6901,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3428⟩,⟨⟨(R u90 Z899 90),(R Z4901 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1862 68),Z5849,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2726 53),(R Z7141 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3715⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4080 u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1129,Z5137,Z1129,Z1129⟩,⟨Z2070,Z6310,Z2070,Z2070⟩,⟨(R u57 Z2927 57),(R Z7457 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4548,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1373 91),Z5582,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2292 u106 106),Z6682,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R (R Z4835 u32 32) u78 78) u96 96),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1700 65),Z5676,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6934,Z2623,Z2623⟩,Z3500⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5994,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2753,Z7183,Z2753,Z2753⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4243,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1165,Z5233,Z1165,Z1165⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6382,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2954 57),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4614,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1418 u26 26) u27 27),(R (R Z5603 u32 32) u96 96),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6742,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,(R u111 Z3254 111)⟩,⟨⟨Z711,(R Z4855 u78 78),Z711,Z711⟩,⟨(R Z1764 u106 106),Z5734,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2667,(R Z7012 u46 46),Z2667,Z2667⟩,Z3586⟩,⟨⟨(R u68 Z1013 68),(R (R Z5002 u79 79) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1966,Z6074,Z1966,Z1966⟩,⟨(R u117 Z2785 117),(R Z7261 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3833,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),(R Z5011 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1972,(R (R Z6098 u64 64) u128 128),Z1972,Z1972⟩,⟨Z2806,(R Z7279 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4421 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1174,(R (R Z5240 u32 32) u96 96),Z1174,Z1174⟩,⟨Z2160,Z6406,Z2160,Z2160⟩,⟨(R u121 (R u90 Z2979 90) 121),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u121 (R u90 Z2979 90) 121),(R u121 (R u90 Z2979 90) 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4660,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1429 91),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u111 Z2435 111),Z6764,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3327⟩,⟨⟨Z722,(R (R Z4862 u78 78) u106 106),Z722,Z722⟩,⟨Z1789,Z5750,Z1789,Z1789⟩,⟨Z2674,(R (R Z7026 u64 64) u128 128),Z2674,Z2674⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R Z5043 u79 79),Z1082,Z1082⟩,⟨Z2010,Z6178,Z2010,Z2010⟩,⟨(R u117 Z2844 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z251,(R (R Z4449 u32 32) u96 96),Z251,Z251⟩,⟨Z1215,Z5310,Z1215,Z1215⟩,⟨Z2230,Z6506,Z2230,Z2230⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7737 u46 46),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4742 u78 78) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R Z5633 u32 32) u96 96),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u111 Z2489 111),(R Z6844 u46 46),(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3382⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4890 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u4 Z1834 4),Z5809,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2710,Z7076,Z2710,Z2710⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4011 u78 78) u106 106),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1117,(R (R Z5115 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2046,Z6258,Z2046,Z2046⟩,⟨(R Z2907 u128 128),(R (R Z7422 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z330,Z4488,Z330,Z330⟩,⟨(R u90 Z1329 90),Z5526,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2266,(R (R Z6626 u64 64) u128 128),Z2266,Z2266⟩,⟨(R Z3100 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4816 u78 78) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1590 91),(R (R Z5649 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,Z6910,Z2585,Z2585⟩,Z3460⟩,⟨⟨(R Z938 u27 27),(R Z4918 u79 79),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1874 53),Z5872,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2737 117),(R (R Z7162 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4120 u79 79),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1146,Z5176,Z1146,Z1146⟩,⟨Z2077,Z6330,Z2077,Z2077⟩,⟨(R u121 Z2933 121),(R Z7470 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4566 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1385 91),(R (R Z5589 u32 32) u96 96),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6715,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨Z658,(R Z4840 u78 78),Z658,Z658⟩,⟨Z1726,Z5693,Z1726,Z1726⟩,⟨Z2645,(R Z6942 u46 46),Z2645,Z2645⟩,Z3530⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1946 u46 46),(R Z6014 u46 46),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2758 53),Z7192,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R (R Z5017 u79 79) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1976,Z6118,Z1976,Z1976⟩,⟨(R u53 Z2810 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4426 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1178,(R (R Z5245 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2198,Z6430,Z2198,Z2198⟩,⟨(R u57 Z3001 57),Z7655,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z440,Z4686,Z440,Z440⟩,⟨Z1447,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1447,Z1447⟩,⟨(R u111 (R Z2452 u79 79) 111),(R Z6775 u46 46),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,Z3341⟩,⟨⟨Z758,(R (R Z4866 u78 78) u106 106),Z758,Z758⟩,⟨Z1813,(R Z5773 u106 106),Z1813,Z1813⟩,⟨Z2679,Z7038,Z2679,Z2679⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1100,(R Z5049 u79 79),Z1100,Z1100⟩,⟨(R u111 Z2014 111),Z6206,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u117 Z2848 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4454 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1229 u96 96),(R (R Z5510 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2239,Z6526,Z2239,Z2239⟩,⟨(R Z3073 u64 64),(R (R Z7758 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4748 u78 78) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1510,(R (R Z5637 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2498,(R (R Z6873 u64 64) u128 128),Z2498,Z2498⟩,Z3413⟩,⟨⟨(R u65 Z843 65),(R Z4894 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1848 68),Z5814,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2716,(R (R Z7106 u64 64) u128 128),Z2716,Z2716⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4042 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1122,(R (R Z5120 u32 32) u96 96),Z1122,Z1122⟩,⟨Z2056,(R Z6278 u46 46),Z2056,Z2056⟩,⟨(R Z2911 u128 128),(R Z7430 u46 46),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z335 4),Z4496,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u90 Z1334 90),Z5541,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2276,Z6646,Z2276,Z2276⟩,⟨(R Z3104 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5657,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2602,Z6920,Z2602,Z2602⟩,Z3471⟩,⟨⟨(R u91 Z954 91),(R Z4930 u79 79),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1900 117),Z5966,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2742 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4182,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1157,Z5192,Z1157,Z1157⟩,⟨Z2081,Z6350,Z2081,Z2081⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u125 125),(R (R Z7478 u64 64) u128 128),(R (R u121 (R Z2945 u89 89) 121) u125 125),(R (R u121 (R Z2945 u89 89) 121) u125 125)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4581 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5595 u32 32) u96 96),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u111 (R u109 Z2336 109) 111),(R Z6727 u46 46),(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,(R Z3209 u125 125)⟩,⟨⟨Z666,(R Z4846 u78 78),Z666,Z666⟩,⟨Z1736,Z5699,Z1736,Z1736⟩,⟨Z2649,Z6976,Z2649,Z2649⟩,Z3547⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1952,Z6034,Z1952,Z1952⟩,⟨(R u53 Z2762 53),Z7197,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R Z5025 u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1996,Z6142,Z1996,Z1996⟩,⟨(R u53 Z2820 53),Z7299,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,Z5261,Z1182,Z1182⟩,⟨(R Z2215 u47 47),Z6450,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3013 57),(R (R Z7672 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4714,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1470,(R (R Z5618 u32 32) u96 96),Z1470,Z1470⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6784,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3355⟩,⟨⟨Z780,(R Z4872 u78 78),Z780,Z780⟩,⟨Z1817,(R Z5779 u106 106),Z1817,Z1817⟩,⟨Z2692,Z7058,Z2692,Z2692⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3922 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1105,(R Z5055 u79 79),Z1105,Z1105⟩,⟨(R u111 Z2023 111),Z6226,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R Z2880 u64 64),(R (R Z7382 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z281,(R (R Z4461 u32 32) u96 96),Z281,Z281⟩,⟨(R Z1234 u96 96),(R (R Z5515 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2245,Z6550,Z2245,Z2245⟩,⟨Z3086,(R (R Z7768 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4758 u78 78) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1535,(R (R Z5641 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6883 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3424⟩,⟨⟨Z887,(R Z4898 u78 78),Z887,Z887⟩,⟨(R u68 Z1857 68),Z5841,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2722 53),Z7128,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4071 u32 32) u79 79) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1126,(R (R Z5125 u32 32) u96 96),Z1126,Z1126⟩,⟨Z2064,Z6298,Z2064,Z2064⟩,⟨(R u57 Z2920 57),(R Z7449 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4534,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u90 (R Z1338 u89 89) 90),Z5570,(R u90 (R Z1338 u89 89) 90),(R u90 (R Z1338 u89 89) 90)⟩,⟨(R Z2289 u106 106),Z6666,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7848 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1692 65),(R Z5670 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z6927,Z2610,Z2610⟩,Z3489⟩,⟨⟨Z966,(R Z4973 u79 79),Z966,Z966⟩,⟨(R u117 Z1909 117),Z5982,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2748 117),Z7179,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4214 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1162,Z5226,Z1162,Z1162⟩,⟨(R u121 Z2123 121),Z6366,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2949 57),(R (R Z7488 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z387,Z4598,Z387,Z387⟩,⟨Z1394,(R (R Z5599 u32 32) u96 96),Z1394,Z1394⟩,⟨(R u109 Z2382 109),Z6734,(R u109 Z2382 109),(R u109 Z2382 109)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z707,(R Z4850 u78 78),Z707,Z707⟩,⟨Z1761,(R Z5715 u106 106),Z1761,Z1761⟩,⟨Z2661,(R Z7005 u46 46),Z2661,Z2661⟩,Z3582⟩,⟨⟨(R u68 Z1008 68),(R Z4998 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1963,Z6050,Z1963,Z1963⟩,⟨(R u117 Z2782 117),Z7248,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3874,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R Z5036 u79 79),Z1070,Z1070⟩,⟨(R u111 Z2005 111),Z6162,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2834 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z243,(R (R Z4445 u32 32) u96 96),Z243,Z243⟩,⟨(R Z1203 u32 32),(R Z5276 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 Z2221 111),Z6474,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1487,(R (R Z5622 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u111 Z2482 111),(R (R Z6792 u64 64) u128 128),(R u111 Z2482 111),(R u111 Z2482 111)⟩,Z3373⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4883 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1827 4),(R Z5784 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2700,(R (R Z7067 u64 64) u128 128),Z2700,Z2700⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1113,Z5069,Z1113,Z1113⟩,⟨Z2033,Z6242,Z2033,Z2033⟩,⟨Z2895,(R Z7393 u46 46),Z2895,Z2895⟩⟩,⟨⟨Z303,(R (R Z4468 u32 32) u96 96),Z303,Z303⟩,⟨(R u90 Z1325 90),(R (R Z5519 u32 32) u96 96),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2256,(R (R Z6566 u64 64) u128 128),Z2256,Z2256⟩,⟨Z3093,(R (R Z7796 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1567,(R (R Z5645 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2560,Z6902,Z2560,Z2560⟩,Z3430⟩,⟨⟨(R u90 Z901 90),(R Z4902 u78 78),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u68 Z1863 68),Z5861,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2728 53),(R (R Z7144 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3716⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4084 u79 79) u106 106),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1132,Z5144,Z1132,Z1132⟩,⟨Z2071,Z6314,Z2071,Z2071⟩,⟨(R u57 Z2928 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4551,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1374 91),Z5583,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2293,(R (R Z6686 u64 64) u128 128),Z2293,Z2293⟩,(R Z3183 u46 46)⟩,⟨⟨Z653,(R (R (R Z4836 u32 32) u78 78) u96 96),Z653,Z653⟩,⟨Z1706,Z5679,Z1706,Z1706⟩,⟨Z2634,Z6937,Z2634,Z2634⟩,Z3501⟩,⟨⟨(R u4 Z978 4),(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5998,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2754 53),(R Z7184 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4369 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1167,(R (R Z5235 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2138,(R Z6386 u46 46),Z2138,Z2138⟩,⟨(R u121 Z2973 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4616,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1419 u27 27) u32 32),(R (R Z5604 u32 32) u96 96),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u111 (R u109 Z2429 109) 111),(R Z6744 u46 46),(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,(R u111 Z3257 111)⟩,⟨⟨Z713,(R Z4856 u78 78),Z713,Z713⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨Z2668,(R (R Z7015 u64 64) u128 128),Z2668,Z2668⟩,Z3587⟩,⟨⟨(R u68 Z1015 68),(R Z5005 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1967,Z6078,Z1967,Z1967⟩,⟨(R u117 Z2786 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3837,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1038 53),(R (R Z5012 u79 79) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1973,Z6106,Z1973,Z1973⟩,⟨(R u53 Z2807 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4422 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1175,(R (R Z5241 u32 32) u96 96),Z1175,Z1175⟩,⟨(R Z2161 u46 46),Z6414,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u90 Z2981 90) 121),(R (R Z7632 u64 64) u128 128),(R u121 (R u90 Z2981 90) 121),(R u121 (R u90 Z2981 90) 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4668,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1430 91),(R (R (R Z5610 u32 32) u96 96) u106 106),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u111 (R u109 Z2438 109) 111),Z6769,(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,Z3331⟩,⟨⟨(R Z729 u47 47),(R (R Z4863 u78 78) u106 106),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1802,Z5752,Z1802,Z1802⟩,⟨Z2675,(R (R Z7030 u64 64) u128 128),Z2675,Z2675⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5044 u79 79),Z1088,Z1088⟩,⟨(R u111 Z2011 111),Z6182,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2845 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z254,(R (R Z4450 u32 32) u96 96),Z254,Z254⟩,⟨Z1218,Z5311,Z1218,Z1218⟩,⟨(R u111 Z2233 111),Z6510,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7740 u64 64) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z546,(R (R Z4744 u78 78) u79 79),Z546,Z546⟩,⟨Z1500,(R (R Z5634 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2491,(R (R Z6847 u64 64) u128 128),Z2491,Z2491⟩,Z3384⟩,⟨⟨(R u1 Z814 1),(R Z4891 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),Z5810,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2713,Z7077,Z2713,Z2713⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4012 u78 78) u106 106),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1118,(R (R Z5116 u32 32) u96 96),Z1118,Z1118⟩,⟨Z2047,Z6266,Z2047,Z2047⟩,⟨Z2908,Z7426,Z2908,Z2908⟩⟩,⟨⟨(R Z332 u79 79),Z4490,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u90 Z1330 90),Z5531,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2267,Z6630,Z2267,Z2267⟩,⟨(R Z3101 u128 128),(R (R Z7826 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4819 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1592 91),(R (R Z5650 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2598,(R Z6913 u46 46),Z2598,Z2598⟩,Z3465⟩,⟨⟨Z940,(R (R (R Z4924 u32 32) u79 79) u96 96),Z940,Z940⟩,⟨(R u53 Z1877 53),Z5954,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2738 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4137 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1151,Z5179,Z1151,Z1151⟩,⟨Z2078,(R Z6334 u46 46),Z2078,Z2078⟩,⟨(R u121 Z2936 121),(R (R Z7473 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4572 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1386 91),(R (R Z5591 u32 32) u96 96),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u109 Z2328 109),Z6716,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨Z660,(R Z4842 u78 78),Z660,Z660⟩,⟨Z1729,Z5694,Z1729,Z1729⟩,⟨Z2646,(R (R Z6945 u64 64) u128 128),Z2646,Z2646⟩,Z3531⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1948 u46 46),Z6022,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2759 53),Z7193,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1058 117),(R (R Z5018 u79 79) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,Z6122,Z1977,Z1977⟩,⟨(R u53 Z2817 53),Z7295,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4427 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1179,(R (R Z5246 u32 32) u96 96),Z1179,Z1179⟩,⟨(R Z2210 u47 47),(R Z6434 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3002 57),(R (R Z7659 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z453,Z4694,Z453,Z453⟩,⟨Z1449,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1449,Z1449⟩,⟨Z2454,(R (R Z6778 u64 64) u128 128),Z2454,Z2454⟩,Z3351⟩,⟨⟨Z762,(R (R Z4867 u78 78) u106 106),Z762,Z762⟩,⟨Z1814,(R Z5774 u106 106),Z1814,Z1814⟩,⟨Z2680,Z7048,Z2680,Z2680⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3884,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1101,(R Z5052 u79 79),Z1101,Z1101⟩,⟨(R u111 Z2018 111),Z6210,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2857,Z7365,Z2857,Z2857⟩⟩,⟨⟨Z277,(R (R Z4456 u32 32) u96 96),Z277,Z277⟩,⟨(R Z1230 u96 96),(R (R (R Z5511 u32 32) u96 96) u106 106),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2242,(R (R Z6530 u64 64) u128 128),Z2242,Z2242⟩,⟨(R Z3074 u64 64),(R Z7759 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4749 u78 78) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1520,(R (R Z5638 u32 32) u96 96),Z1520,Z1520⟩,⟨(R Z2506 u128 128),(R Z6874 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3417⟩,⟨⟨(R Z859 u89 89),(R Z4895 u78 78),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u68 Z1851 68),Z5816,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2717,(R Z7114 u46 46),Z2717,Z2717⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4044 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1123,(R (R Z5121 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2058,Z6286,Z2058,Z2058⟩,⟨(R u57 Z2914 57),(R (R Z7433 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4528,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u90 (R Z1335 u89 89) 90),(R Z5549 u106 106),(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩,⟨Z2278,(R (R Z6650 u64 64) u128 128),Z2278,Z2278⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1659,Z5660,Z1659,Z1659⟩,⟨Z2607,Z6923,Z2607,Z2607⟩,Z3472⟩,⟨⟨Z956,(R Z4935 u79 79),Z956,Z956⟩,⟨(R u117 Z1903 117),Z5970,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z7173,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4202 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1158,(R (R Z5222 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2082,Z6354,Z2082,Z2082⟩,⟨Z2946,(R (R Z7482 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u68 Z377 68),(R Z4582 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5596 u32 32) u96 96),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z6730 u64 64) u128 128),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3211⟩,⟨⟨Z669,(R Z4847 u78 78),Z669,Z669⟩,⟨Z1741,Z5701,Z1741,Z1741⟩,⟨Z2658,(R (R Z6981 u64 64) u128 128),Z2658,Z2658⟩,Z3550⟩,⟨⟨(R u68 Z1002 68),(R Z4991 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,Z6038,Z1954,Z1954⟩,⟨(R u53 Z2763 53),(R Z7198 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),(R Z5026 u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1998 u47 47),Z6146,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2821 53),Z7301,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4433 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1183,Z5266,Z1183,Z1183⟩,⟨(R u111 Z2216 111),Z6462,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z3026 121),(R (R Z7677 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z466 u26 26),Z4719,(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1471,(R (R Z5619 u32 32) u96 96),Z1471,Z1471⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6785,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3357⟩,⟨⟨(R Z783 u32 32),(R Z4873 u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1818,(R Z5780 u106 106),Z1818,Z1818⟩,⟨Z2693,Z7059,Z2693,Z2693⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1107,(R Z5056 u79 79),Z1107,Z1107⟩,⟨Z2026,(R (R Z6230 u64 64) u128 128),Z2026,Z2026⟩,⟨(R Z2881 u64 64),(R Z7384 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z291,(R (R Z4462 u32 32) u96 96),Z291,Z291⟩,⟨(R u57 Z1253 57),(R (R Z5516 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2246,(R Z6554 u46 46),Z2246,Z2246⟩,⟨Z3087,(R (R Z7781 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z563 4),(R Z4761 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u90 Z1544 90),(R (R Z5642 u32 32) u96 96),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6889,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3425⟩,⟨⟨(R Z890 u26 26),(R Z4899 u78 78),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u68 Z1859 68),Z5847,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),(R Z7133 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1127,(R (R Z5126 u32 32) u96 96),Z1127,Z1127⟩,⟨Z2066,Z6302,Z2066,Z2066⟩,⟨(R u57 Z2921 57),(R (R Z7452 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4536,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u90 (R Z1339 u89 89) 90),Z5572,(R u90 (R Z1339 u89 89) 90),(R u90 (R Z1339 u89 89) 90)⟩,⟨(R Z2290 u106 106),(R (R Z6670 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3180 u64 64),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1694 65),(R Z5671 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2611,(R Z6928 u46 46),Z2611,Z2611⟩,Z3495⟩,⟨⟨Z970,(R Z4977 u79 79),Z970,Z970⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5986,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2751 117),Z7180,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4228,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1163,Z5229,Z1163,Z1163⟩,⟨(R u121 Z2125 121),Z6374,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2951 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4602,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R Z5601 u32 32) u96 96),(R (R (R Z1415 u26 26) u27 27) u32 32),(R (R (R Z1415 u26 26) u27 27) u32 32)⟩,⟨Z2388,Z6738,Z2388,Z2388⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z708,(R Z4852 u78 78),Z708,Z708⟩,⟨(R Z1762 u106 106),Z5724,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,(R (R Z7008 u64 64) u128 128),Z2665,Z2665⟩,Z3583⟩,⟨⟨(R u68 Z1010 68),(R Z5000 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1964,Z6054,Z1964,Z1964⟩,⟨(R u117 Z2783 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5038 u79 79),Z1076,Z1076⟩,⟨Z2007,(R (R Z6166 u64 64) u128 128),Z2007,Z2007⟩,⟨(R u117 Z2835 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z248,(R (R Z4446 u32 32) u96 96),Z248,Z248⟩,⟨(R Z1207 u32 32),Z5284,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u111 Z2222 111),(R Z6478 u46 46),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z3036 121),(R (R Z7687 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z515,(R (R Z4739 u78 78) u79 79),Z515,Z515⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z5623 u32 32) u96 96),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u111 Z2484 111),Z6823,(R u111 Z2484 111),(R u111 Z2484 111)⟩,Z3375⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4885 u78 78),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u4 Z1828 4),(R Z5785 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2703,Z7070,Z2703,Z2703⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4004 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,(R (R Z5102 u32 32) u96 96),Z1114,Z1114⟩,⟨Z2036,Z6246,Z2036,Z2036⟩,⟨Z2901,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z304,Z4472,Z304,Z304⟩,⟨(R u90 Z1326 90),(R (R Z5520 u32 32) u96 96),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2258,(R (R Z6567 u64 64) u128 128),Z2258,Z2258⟩,⟨Z3094,(R Z7799 u46 46),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z577 68),(R Z4778 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1568,(R (R Z5646 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2576,Z6905,Z2576,Z2576⟩,Z3441⟩,⟨⟨(R u90 Z908 90),(R Z4903 u78 78),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u68 Z1864 68),Z5865,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2729 53),(R Z7154 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4096 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,(R Z5155 u106 106),Z1134,Z1134⟩,⟨Z2072,Z6318,Z2072,Z2072⟩,⟨(R u57 Z2929 57),Z7463,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z353 4),Z4552,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1375 91),Z5584,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2294 u106 106),(R Z6694 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z654,(R (R (R Z4837 u32 32) u78 78) u96 96),Z654,Z654⟩,⟨Z1712,Z5687,Z1712,Z1712⟩,⟨Z2635,Z6938,Z2635,Z2635⟩,Z3503⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1924,Z6002,Z1924,Z1924⟩,⟨(R u53 Z2755 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3780⟩⟩,⟨⟨⟨Z175,(R (R Z4370 u32 32) u96 96),Z175,Z175⟩,⟨Z1169,(R (R Z5236 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2151,Z6394,Z2151,Z2151⟩,⟨(R u121 Z2974 121),(R (R Z7587 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4619,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 (R u90 Z1422 90) 91),(R (R Z5605 u32 32) u96 96),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R u111 (R u109 Z2430 109) 111),(R (R Z6747 u64 64) u128 128),(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z716,(R Z4857 u78 78),Z716,Z716⟩,⟨Z1782,Z5737,Z1782,Z1782⟩,⟨Z2670,(R Z7018 u46 46),Z2670,Z2670⟩,Z3589⟩,⟨⟨(R u68 Z1016 68),(R Z5008 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1968,Z6082,Z1968,Z1968⟩,⟨(R u117 Z2787 117),Z7267,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28450 ok28450)
