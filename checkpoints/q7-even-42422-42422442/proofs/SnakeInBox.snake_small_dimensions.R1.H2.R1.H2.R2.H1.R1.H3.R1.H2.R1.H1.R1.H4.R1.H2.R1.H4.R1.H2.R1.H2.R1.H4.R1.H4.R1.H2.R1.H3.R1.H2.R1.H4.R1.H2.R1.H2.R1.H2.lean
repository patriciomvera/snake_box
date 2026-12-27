import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s19738 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116971880478507024) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 918834387863830582) (lf 26941055131685) (lf 26941055131685)) (lf 103367511432038938879508502) (lf 3440913)) (node (node (lf 7379382255801213173892) (lf 83567179153432) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 65424767508531) (lf 1008918475039309900) (lf 65424767508531) (lf 65424767508531)) (lf 123709622460577) (lf 3260741)) (node (node (lf 46730922074117) (lf 9150485867354883948574) (lf 46730922074117) (lf 46730922074117)) (node (lf 97926681079912863791333380) (lf 96767761055756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15638012073) (lf 3187075)) (node (node (lf 855771900802154638) (lf 116553870213164) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 61028331806791) (lf 792727003643379754) (lf 61028331806791) (lf 61028331806791)) (lf 8121147447) (lf 113262784528442))) (node (node (node (lf 1409392645) (lf 900799095143661584) (lf 1409392645) (lf 1409392645)) (node (lf 34637904994343) (lf 109959484866618) (lf 34637904994343) (lf 34637904994343)) (lf 6510288921) (lf 3408159)) (node (node (lf 24740152582149) (lf 900803496679899160) (lf 24740152582149) (lf 24740152582149)) (node (lf 66524816023607) (lf 6493893499862860808200) (lf 66524816023607) (lf 66524816023607)) (lf 1990851) (lf 3440975)) (node (node (lf 2080579607) (lf 954855485616783400) (lf 2080579607) (lf 2080579607)) (node (lf 13893181639) (lf 855777391849848844) (lf 13893181639) (lf 13893181639)) (lf 1941613) (lf 1008913528579162128)) (node (node (lf 88255274378863047984037892) (lf 116556554731564) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 53331750412365) (lf 1071953479075741744) (lf 53331750412365) (lf 53331750412365)) (lf 113643491687329514818043960) (lf 13087244352))) (node (node (node (lf 2617368583) (lf 7822347307946563190800) (lf 2617368583) (lf 2617368583)) (node (lf 35737416622125) (lf 1008916274136809536) (lf 35737416622125) (lf 35737416622125)) (lf 761883) (lf 3457325)) (node (node (lf 113810124972175) (lf 756691607138664478) (lf 113810124972175) (lf 113810124972175)) (node (lf 16711622825) (lf 1098966279136378888) (lf 16711622825) (lf 16711622825)) (lf 15906676901) (lf 3359067)) (node (node (lf 119307817394313) (lf 954855485616947240) (lf 119307817394313) (lf 119307817394313)) (node (lf 128106595131529) (lf 7010510423617259749390) (lf 128106595131529) (lf 128106595131529)) (lf 16040960209) (lf 107212987432990)) (node (node (lf 126456052383911) (lf 116553870213166) (lf 126456052383911) (lf 126456052383911)) (node (lf 14027448465) (lf 1099005863165591656) (lf 14027448465) (lf 14027448465)) (lf 16577847487) (lf 1117015860944044067))) (node (node (node (lf 79791760605869319544422404) (lf 7822176175558769311768) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16308953267) (lf 123153624596544) (lf 16308953267) (lf 16308953267)) (lf 6510321741) (lf 3359035)) (node (node (lf 88520417992841) (lf 9150404802561591132190) (lf 88520417992841) (lf 88520417992841)) (node (lf 34638576148527) (lf 9002803816279254106120) (lf 34638576148527) (lf 34638576148527)) (lf 13282196222757368004680) (lf 3178857)) (node (node (lf 10671579275) (lf 123151745138732) (lf 10671579275) (lf 10671579275)) (node (lf 1679437) (lf 1044923084413141012) (lf 1679437) (lf 1679437)) (lf 2007157) (lf 4295327779)) (node (node (lf 97318121808009) (lf 136347764326446) (lf 97318121808009) (lf 97318121808009)) (node (lf 1744981) (lf 7010555472807673069606) (lf 1744981) (lf 1744981)) (lf 3252619) (lf 7600770206279531741200)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008885487811018768) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 9150593966940080570422) (lf 59926403964965) (lf 59926403964965)) (lf 1728711) (lf 3178773)) (node (node (lf 7379454317793767399556) (lf 83571205685272) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 105015777091735) (lf 1117005965608026190) (lf 105015777091735) (lf 105015777091735)) (lf 123709823778976) (lf 3408201)) (node (node (lf 10268876947) (lf 918821193724297246) (lf 10268876947) (lf 10268876947)) (node (lf 125907840344261) (lf 114359947362316) (lf 125907840344261) (lf 125907840344261)) (lf 7449960491) (lf 3416479)) (node (node (lf 15100813471) (lf 918844280247222316) (lf 15100813471) (lf 15100813471)) (node (lf 100949364644900102929465358) (lf 882798996190953514) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2023667) (lf 109964249595968))) (node (node (node (lf 4630683653) (lf 1008885487811166224) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060943) (lf 112158508154938) (lf 61026184060943) (lf 61026184060943)) (lf 15101272277) (lf 3522847)) (node (node (lf 9887797121270329483268) (lf 918817895189413912) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 35737953443865) (lf 720657313366704136) (lf 35737953443865) (lf 35737953443865)) (lf 7852597349) (lf 3375445)) (node (node (lf 10671562903) (lf 92363272077352) (lf 10671562903) (lf 10671562903)) (node (lf 1646665) (lf 1062946276330831884) (lf 1646665) (lf 1646665)) (lf 15906726093) (lf 107212584632344)) (node (node (lf 125355601207428) (lf 100059450884142) (lf 125355601207428) (lf 125355601207428)) (node (lf 53331750412305) (lf 1062947379332612146) (lf 53331750412305) (lf 53331750412305)) (lf 1121531563521802424) (lf 1117002671837872200))) (node (node (node (lf 11208417415) (lf 8265096187314162008080) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622097) (lf 954875276826345536) (lf 35737416622097) (lf 35737416622097)) (lf 1007643) (lf 3457327)) (node (node (lf 927828394321764490) (lf 1008893184392396830) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 34638576115755) (lf 7010510420318724866056) (lf 34638576115755) (lf 34638576115755)) (lf 1892455) (lf 3318163)) (node (node (lf 7969822186296669536392) (lf 7822320299542938452008) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8560262138234951729288) (lf 7010555459613533536270) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040730801) (lf 1008913529518686238)) (node (node (lf 22542605918217) (lf 1008916274136809518) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085556881) (lf 7010528450110397169700) (lf 123709085556881) (lf 123709085556881)) (lf 16510730430) (lf 123153624596547))) (node (node (node (lf 92918464454791) (lf 83565971079192) (lf 92918464454791) (lf 92918464454791)) (node (lf 1466533) (lf 9150503904843137646664) (lf 1466533) (lf 1466533)) (lf 8389369933) (lf 3506491)) (node (node (lf 114910844559503) (lf 1008893184392511518) (lf 114910844559503) (lf 114910844559503)) (node (lf 12819292319) (lf 7674701293364533772296) (lf 12819292319) (lf 12819292319)) (lf 13282196222757367775272) (lf 3342697)) (node (node (lf 120957017735316) (lf 927841584031383596) (lf 120957017735316) (lf 120957017735316)) (node (lf 100344237589254090412032012) (lf 765702107344224292) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13724936103172250681444) (lf 136352529055788)) (node (node (lf 101716705222793) (lf 100063880101942) (lf 101716705222793) (lf 101716705222793)) (node (lf 102762974726248130400632852) (lf 8707655929791062081578) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3326211) (lf 756683905188560912)))) (node (node (node (node (lf 1138823) (lf 8264961079325340647440) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 112155286831162) (lf 59926672416781) (lf 59926672416781)) (lf 1108004269683425430) (lf 3293461)) (node (node (lf 2885804043) (lf 954846689523925016) (lf 2885804043) (lf 2885804043)) (node (lf 135802505322663) (lf 1117015861212676192) (lf 135802505322663) (lf 135802505322663)) (lf 942183) (lf 3375437)) (node (node (lf 10268876933) (lf 954849990743326750) (lf 10268876933) (lf 10268876933)) (node (lf 8412634141899923931268) (lf 134151156957196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16846266603) (lf 3244417)) (node (node (lf 10805780625) (lf 1008918473160097836) (lf 10805780625) (lf 10805780625)) (node (lf 131405666967695) (lf 1071950180540858410) (lf 131405666967695) (lf 131405666967695)) (lf 16577781943) (lf 123151745286179))) (node (node (node (lf 13221568645) (lf 7822320286348798918672) (lf 13221568645) (lf 13221568645)) (node (lf 61026049810447) (lf 1008922871206674490) (lf 61026049810447) (lf 61026049810447)) (lf 15101272265) (lf 3326245)) (node (node (lf 43432789811215) (lf 8265096191712208519192) (lf 43432789811215) (lf 43432789811215)) (node (lf 11511308765289750265880) (lf 765699906710355976) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 7852564549) (lf 3490133)) (node (node (lf 10671546503) (lf 8264961092519480180776) (lf 10671546503) (lf 10671546503)) (node (lf 44535120437257) (lf 1044942872669356044) (lf 44535120437257) (lf 44535120437257)) (lf 61030076637231) (lf 918841536568459288)) (node (node (lf 56628540203047) (lf 100063880069166) (lf 56628540203047) (lf 56628540203047)) (node (lf 53331750363153) (lf 1062950677867495480) (lf 53331750363153) (lf 53331750363153)) (lf 2056315) (lf 1117004870861127756))) (node (node (node (lf 40133852209159) (lf 1008885489690476560) (lf 40133852209159) (lf 40133852209159)) (node (lf 11879653521) (lf 954876376337989696) (lf 11879653521) (lf 11879653521)) (lf 1810587) (lf 3195187)) (node (node (lf 9346855575561) (lf 86865311285278) (lf 9346855575561) (lf 9346855575561)) (node (lf 94905178124557991190806554) (lf 7010528434717234380808) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16040927463) (lf 3473761)) (node (node (lf 2080595979) (lf 1116985074887098408) (lf 2080595979) (lf 2080595979)) (node (lf 5302231115) (lf 7674728318260832927758) (lf 5302231115) (lf 5302231115)) (lf 15638077617) (lf 107213658472488)) (node (node (lf 57728186064937) (lf 1117004865827602478) (lf 57728186064937) (lf 57728186064937)) (node (lf 14027399313) (lf 8707655926492527198244) (lf 14027399313) (lf 14027399313)) (lf 8389402689) (lf 684626312492679184))) (node (node (node (lf 92918464454789) (lf 1116976278525018136) (lf 92918464454789) (lf 92918464454789)) (node (lf 1515669) (lf 9150593976835685220424) (lf 1515669) (lf 1515669)) (lf 14832804045) (lf 3408193)) (node (node (lf 936845489248256136) (lf 918821190502973470) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 565315) (lf 8781587002582412951560) (lf 565315) (lf 565315)) (lf 136904835915977) (lf 3482023)) (node (node (lf 10551960982613777399822) (lf 4295442476) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8707854109071898132676) (lf 882795697656070180) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16712114419) (lf 123158389325870)) (node (node (lf 8560118009301034107016) (lf 954863182198341686) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8117540287063797563540) (lf 8707718980185845383210) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3178761) (lf 756683910557270032)))) (node (node (node (node (lf 873778601320824964) (lf 954842291477364752) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 26941189349415) (lf 136347495432250) (lf 26941189349415) (lf 26941189349415)) (lf 8120901717) (lf 3473689)) (node (node (lf 11476885643) (lf 7527172385566955733016) (lf 11476885643) (lf 11476885643)) (node (lf 9076653868811560468630) (lf 828737101985054728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925351) (lf 3490125)) (node (node (lf 14295441557) (lf 92362064101416) (lf 14295441557) (lf 14295441557)) (node (lf 5302198343) (lf 855774093314916364) (lf 5302198343) (lf 5302198343)) (lf 16040943819) (lf 918841536031588368)) (node (node (lf 303139) (lf 1117005965339246636) (lf 303139) (lf 303139)) (node (lf 1071971074416623758) (lf 882802294725836848) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8121131113) (lf 136347495456832))) (node (node (node (lf 882795696851320965) (lf 7822338300747308433424) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 91277957943850287122169870) (lf 136347764326458) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 14564270233) (lf 3195179)) (node (node (lf 43433863667727) (lf 1008889887736987672) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107875993) (lf 882793497022201864) (lf 101717107875993) (lf 101717107875993)) (lf 15638241477) (lf 3424599)) (node (node (lf 31337759285257) (lf 92367298707496) (lf 31337759285257) (lf 31337759285257)) (node (lf 99135164195684672269221896) (lf 792721504877281294) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1958119) (lf 107212585271320)) (node (node (lf 100616656707719) (lf 8321974318) (lf 100616656707719) (lf 100616656707719)) (node (lf 123709085573321) (lf 1062957274937262148) (lf 123709085573321) (lf 123709085573321)) (lf 8389566573) (lf 113262784905294))) (node (node (node (lf 40133852274697) (lf 9150296712871999160344) (lf 40133852274697) (lf 40133852274697)) (node (lf 63225878470707) (lf 1008922871206674496) (lf 63225878470707) (lf 63225878470707)) (lf 1663131) (lf 3408183)) (node (node (lf 44531361882121) (lf 86869740470302) (lf 44531361882121) (lf 44531361882121)) (node (lf 35738356244511) (lf 9002776794681489833992) (lf 35738356244511) (lf 35738356244511)) (lf 15503777959) (lf 3162467)) (node (node (lf 1302683) (lf 109955994992684) (lf 1302683) (lf 1302683)) (node (lf 15772262603) (lf 792721505279934484) (lf 15772262603) (lf 15772262603)) (lf 130857723101360) (lf 927848736896958504)) (node (node (lf 92919941079177) (lf 1008922871206674478) (lf 92919941079177) (lf 92919941079177)) (node (lf 1745107) (lf 7010528451209908797478) (lf 1745107) (lf 1745107)) (lf 3187075) (lf 9150269686876188377104))) (node (node (node (lf 110511187435657) (lf 83571205586968) (lf 110511187435657) (lf 110511187435657)) (node (lf 2007189) (lf 8265096220299510841420) (lf 2007189) (lf 2007189)) (lf 778319) (lf 3522881)) (node (node (lf 10403094675) (lf 1116979577060065310) (lf 10403094675) (lf 10403094675)) (node (lf 1663171) (lf 87970862497804) (lf 1663171) (lf 1663171)) (lf 136904835899593) (lf 3309941)) (node (node (lf 105014032031887) (lf 8321974316) (lf 105014032031887) (lf 105014032031887)) (node (lf 1062970472097464516) (lf 1071946882005975076) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16712114389) (lf 107214598537270)) (node (node (lf 1917099) (lf 8265042165009354391606) (lf 1917099) (lf 1917099)) (lf 729111) (lf 3244301) (lf 900799095143497744))))) (node (node (node (node (node (lf 90119) (lf 79173159059472) (lf 90119) (lf 90119)) (node (lf 26941055131661) (lf 8265069186607118663734) (lf 26941055131661) (lf 26941055131661)) (lf 1777863) (lf 3457297)) (node (node (lf 7379454313395251101828) (lf 918817891968040984) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 93696104730989123407855638) (lf 1117004866096398412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 123709823844560) (lf 3293509)) (node (node (lf 1243006692703223812) (lf 900806795214782494) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 97926681115941660810297348) (lf 97867272699916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136904835670185) (lf 3219847)) (node (node (lf 855771350710796430) (lf 123151745286188) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 61028197556239) (lf 801734202898137130) (lf 61028197556239) (lf 61028197556239)) (lf 7986798647) (lf 123158389325882))) (node (node (node (lf 2483134469) (lf 918813493921579024) (lf 2483134469) (lf 2483134469)) (node (lf 26941189316623) (lf 954875276826345530) (lf 26941189316623) (lf 26941189316623)) (lf 8120901705) (lf 3440927)) (node (node (lf 42334217707533) (lf 7822338305145354944536) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772715033) (lf 6789041405042750504968) (lf 31339772715033) (lf 31339772715033)) (lf 1089999768121016514) (lf 3457359)) (node (node (lf 3691192343) (lf 1008898681950535720) (lf 3691192343) (lf 3691192343)) (node (lf 15503794375) (lf 882798990016725004) (lf 15503794375) (lf 15503794375)) (lf 68726792478765) (lf 1116999919636250640)) (node (node (lf 10773348921001831055364) (lf 1117015860944044076) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535523155985) (lf 1098975076840013872) (lf 44535523155985) (lf 44535523155985)) (lf 136905641238745) (lf 918844288233209928))) (node (node (node (lf 9597689991) (lf 8265069165716397735952) (lf 9597689991) (lf 9597689991)) (node (lf 26941189365777) (lf 1117002666804314176) (lf 26941189365777) (lf 26941189365777)) (lf 680011) (lf 3506477)) (node (node (lf 711647915559436422) (lf 86864505962526) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16711622809) (lf 7674584199774221926408) (lf 16711622809) (lf 16711622809)) (lf 16443547845) (lf 3391835)) (node (node (lf 6789122479188201341064) (lf 1008898681950699560) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8560262142083443769540) (lf 6494019603950962294798) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040960177) (lf 900827138461597726)) (node (node (lf 126455112851590) (lf 123151745286190) (lf 126455112851590) (lf 126455112851590)) (node (lf 123709085556937) (lf 1099008062188847212) (lf 123709085556937) (lf 123709085556937)) (lf 16779231470) (lf 1117015860944044099))) (node (node (node (lf 79791760605869320014209030) (lf 8264898033328603856920) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 133053122240658) (lf 136347764326464) (lf 133053122240658) (lf 133053122240658)) (lf 8389402717) (lf 3391803)) (node (node (lf 97316511015049) (lf 819742001921966110) (lf 97316511015049) (lf 97316511015049)) (node (lf 34638576148511) (lf 7674647250169005228040) (lf 34638576148511) (lf 34638576148511)) (lf 13282196222757368004648) (lf 3211625)) (node (node (lf 1319067) (lf 136347495284780) (lf 1319067) (lf 1319067)) (node (lf 44535388872717) (lf 1062937482922655764) (lf 44535388872717) (lf 44535388872717)) (lf 68727329415253) (lf 4496818220)) (node (node (lf 128104984289445) (lf 100059853570102) (lf 128104984289445) (lf 128104984289445)) (node (lf 64327135043605) (lf 7674638259462424887334) (lf 64327135043605) (lf 64327135043605)) (lf 3285391) (lf 7822131135164449013776)))) (node (node (node (node (lf 1106053) (lf 1116971880478523408) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 1008906380411404342) (lf 59926403964941) (lf 59926403964941)) (lf 2023623) (lf 3195157)) (node (node (lf 1138699) (lf 900803493190172696) (lf 1138699) (lf 1138699)) (node (lf 135802505339063) (lf 9150593983432754987092) (lf 135802505339063) (lf 135802505339063)) (lf 123709555343520) (lf 3424585)) (node (node (lf 10268876947) (lf 9150512888952648220702) (lf 10268876947) (lf 10268876947)) (node (lf 125908377247941) (lf 127554087092236) (lf 125908377247941) (lf 125908377247941)) (lf 8255266859) (lf 3473789)) (node (node (lf 88521357598865) (lf 1008916274136809516) (lf 88521357598865) (lf 88521357598865)) (node (lf 100949364644900102929432590) (lf 936842191719497770) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16577880247) (lf 112163272884288))) (node (node (node (lf 4630814725) (lf 1116971880478670864) (lf 4630814725) (lf 4630814725)) (node (lf 34637770743847) (lf 1008919572671742010) (lf 34637770743847) (lf 34637770743847)) (lf 14564368585) (lf 3195173)) (node (node (lf 1171471) (lf 8265069170114444247064) (lf 1171471) (lf 1171471)) (node (lf 66524816023593) (lf 7674512142180183867400) (lf 66524816023593) (lf 66524816023593)) (lf 7047258181) (lf 3391829)) (node (node (lf 12282175639) (lf 1008898681950552104) (lf 12282175639) (lf 12282175639)) (node (lf 40136939708425) (lf 936849882931986444) (lf 40136939708425) (lf 40136939708425)) (lf 15906676941) (lf 107212584730648)) (node (node (lf 1368103) (lf 100059853537326) (lf 1368103) (lf 1368103)) (node (lf 53331750395977) (lf 882806692772347960) (lf 53331750395977) (lf 53331750395977)) (lf 9187586568371679461560) (lf 109964250021960))) (node (node (node (lf 7305658333200028598407) (lf 9150539902853831098384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416605737) (lf 1008918473160097856) (lf 35737416605737) (lf 35737416605737)) (lf 104576584825608356753915930) (lf 3506479)) (node (node (lf 927828394321764486) (lf 1116979577059901470) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11584834533905444192282) (lf 7674593206973476683784) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 7449944167) (lf 3375457)) (node (node (lf 7969822190145161576584) (lf 8265042157312772997160) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8560262142083443769480) (lf 8781442890692871716878) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906709713) (lf 1116999920575774750)) (node (node (lf 57728185999399) (lf 1117002666804314158) (lf 57728185999399) (lf 57728185999399)) (node (lf 14027432081) (lf 8707628904894762926116) (lf 14027432081) (lf 14027432081)) (lf 137455464202430) (lf 123158389555296))) (node (node (node (lf 92919001325703) (lf 83567179038744) (lf 92919001325703) (lf 92919001325703)) (node (lf 2007219) (lf 918844283468480584) (lf 2007219) (lf 2007219)) (lf 15101305045) (lf 3522875)) (node (node (lf 97317584773257) (lf 1116979577060016158) (lf 97317584773257) (lf 97317584773257)) (node (lf 12819284126) (lf 7674728314962298044424) (lf 12819284126) (lf 12819284126)) (lf 13282196222757233557544) (lf 3162479)) (node (node (lf 1302559) (lf 1008906378532012076) (lf 1302559) (lf 1302559)) (node (lf 100344827885064449117683724) (lf 792723705108496420) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 13724918087124272316500) (lf 13087244332)) (node (node (lf 128104984289417) (lf 900819985864589366) (lf 128104984289417) (lf 128104984289417)) (node (lf 121510330671253) (lf 7231952432688632627242) (lf 121510330671253) (lf 121510330671253)) (lf 3350935) (lf 756683906530738192)))) (node (node (node (node (lf 1597575) (lf 819734305340571664) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 113254932676666) (lf 59926403915789) (lf 59926403915789)) (lf 1777753) (lf 3375385)) (node (node (lf 5033517067) (lf 1008889885857677336) (lf 5033517067) (lf 5033517067)) (node (lf 9076653869361651925142) (lf 116009483894820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 106994141370981130044981282) (lf 3391821)) (node (node (lf 1253525) (lf 9150593953745941037086) (lf 1253525) (lf 1253525)) (node (lf 8412670170696942895236) (lf 765702099425329164) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726091) (lf 878288798419763216)) (node (node (lf 15100813465) (lf 1117004865827602476) (lf 15100813465) (lf 15100813465)) (node (lf 1071971074416656582) (lf 1098971778305130538) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 2039929) (lf 123151745310784))) (node (node (node (lf 11074183301) (lf 8265042144118633463824) (lf 11074183301) (lf 11074183301)) (node (lf 91276186993368266130636814) (lf 116556554731578) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 16711950553) (lf 3162407)) (node (node (lf 43433863553039) (lf 9150539907251877609496) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639145) (lf 792721504474628104) (lf 12416639145) (lf 12416639145)) (lf 7852564517) (lf 3539285)) (node (node (lf 12282224791) (lf 819747499480105000) (lf 12282224791) (lf 12282224791)) (node (lf 57729259970569) (lf 1098986069003108364) (lf 57729259970569) (lf 57729259970569)) (lf 13503516619794991923246) (lf 927848735823216664)) (node (node (lf 88858040197222780681601030) (lf 4295442478) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 123709085573325) (lf 1098979474886524984) (lf 123709085573325) (lf 123709085573325)) (lf 8389615675) (lf 112163273277516))) (node (node (node (lf 13745036271621) (lf 1116971880747565072) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879645328) (lf 1008919572671742016) (lf 11879645328) (lf 11879645328)) (lf 2056403) (lf 3227955)) (node (node (lf 26939175854093) (lf 86865713938462) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564735) (lf 7674611221371986198536) (lf 1564735) (lf 1564735)) (lf 15638257831) (lf 3490145)) (node (node (lf 3959676955) (lf 100059182383148) (lf 3959676955) (lf 3959676955)) (node (lf 5302214667) (lf 9002947934765865107470) (lf 5302214667) (lf 5302214667)) (lf 130857723298000) (lf 92363272028195)) (node (node (lf 57728185999369) (lf 1008919572671741998) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101206673) (lf 8707718976887310499876) (lf 15101206673) (lf 15101206673)) (lf 8120967233) (lf 7526956208386795044880))) (node (node (node (lf 92919001325701) (lf 83571205570584) (lf 92919001325701) (lf 92919001325701)) (node (lf 2007225) (lf 1008916276016054344) (lf 2007225) (lf 2007225)) (lf 1810645) (lf 3440961)) (node (node (lf 936845490254913678) (lf 927828389891932190) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 614467) (lf 9002947931467330224136) (lf 614467) (lf 614467)) (lf 16712016101) (lf 3178869)) (node (node (lf 10551960982613777367054) (lf 112155286781996) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 990906280989769924) (lf 936838893184614436) (lf 990906280989769924) (lf 990906280989769924)) (lf 16443662549) (lf 107214597996598)) (node (node (lf 32438747504683) (lf 1008906378532094006) (lf 32438747504683) (lf 32438747504683)) (node (lf 9003002018649834406036) (lf 7674674293757002055728) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211529) (lf 79167924568080)))) (node (node (node (node (lf 872488965) (lf 1008885487811117072) (lf 872488965) (lf 872488965)) (node (lf 34637904994347) (lf 8322023482) (lf 34637904994347) (lf 34637904994347)) (lf 5973385241) (lf 3490073)) (node (node (lf 13624500363) (lf 7822320290746845429784) (lf 13624500363) (lf 13624500363)) (node (lf 1515577) (lf 936823494652559368) (lf 1515577) (lf 1515577)) (lf 1892547) (lf 3539277)) (node (node (lf 1220741) (lf 92363272060968) (lf 1220741) (lf 1220741)) (node (lf 4899528711) (lf 1062939679260966924) (lf 4899528711) (lf 4899528711)) (lf 16040943787) (lf 927848735286345744)) (node (node (lf 319523) (lf 113258019799084) (lf 319523) (lf 319523)) (node (lf 1071970524325265550) (lf 936845490254381104) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8121131065) (lf 136352529055808))) (node (node (node (lf 1105927) (lf 8265060158517142978576) (lf 1105927) (lf 1105927)) (node (lf 91277957943849737030778894) (lf 918844280247222336) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 16711884953) (lf 3244331)) (node (node (lf 87420906365067) (lf 1116976278794076184) (lf 87420906365067) (lf 87420906365067)) (node (lf 136901614297257) (lf 936836692550746120) (lf 136901614297257) (lf 136901614297257)) (lf 15638241445) (lf 3473751)) (node (node (lf 10330573011789929414664) (lf 900812289283194920) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 99135754527523827993837576) (lf 936836692953399310) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16040911055) (lf 878294296917508126)) (node (node (lf 127005875314855) (lf 109955995140142) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027448521) (lf 1098986071956291652) (lf 14027448521) (lf 14027448521)) (lf 14020088513050675347548) (lf 1008922877850550356))) (node (node (node (lf 40134926016521) (lf 711652312329994264) (lf 40134926016521) (lf 40134926016521)) (node (lf 11289668611578869858322) (lf 1117009263874179136) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 2056347) (lf 3424567)) (node (node (lf 10035389090457605750796) (lf 819741997492781086) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 35738356211759) (lf 7010555456314998652936) (lf 35738356211759) (lf 35738356211759)) (lf 9076870068535266164902) (lf 3195235)) (node (node (lf 1269907) (lf 112155286683692) (lf 1269907) (lf 1269907)) (node (lf 13758980235) (lf 828750302298963988) (lf 13758980235) (lf 13758980235)) (lf 130857454665904) (lf 1008913530189774888)) (node (node (lf 128104447402149) (lf 116556554731566) (lf 128104447402149) (lf 128104447402149)) (node (lf 1728707) (lf 7231889380094826070054) (lf 1728707) (lf 1728707)) (lf 3195139) (lf 684626316519211024))) (node (node (node (lf 110512261177481) (lf 819738699360550936) (lf 110512261177481) (lf 110512261177481)) (node (lf 1499191) (lf 9150539935839179931724) (lf 1499191) (lf 1499191)) (lf 778271) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 86869740617758) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 90170691190796) (lf 1613893) (lf 1613893)) (lf 136904835899561) (lf 3252619)) (node (node (lf 720663361889681550) (lf 109955995140140) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1062970472298815684) (lf 1098968479770247204) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 16443547861) (lf 13086752826)) (node (node (lf 15704875146) (lf 9150485880549023481910) (lf 15704875146) (lf 15704875146)) (lf 680007) (lf 3293453) (lf 927820693310373904))))) (node (node (node (node (node (lf 155655) (lf 79169132544016) (lf 155655) (lf 155655)) (node (lf 59926672416811) (lf 927841587118587958) (lf 59926672416811) (lf 59926672416811)) (lf 2023641) (lf 3490065)) (node (node (lf 7379454317793297612932) (lf 1008889885857628184) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 93696104730989123407757334) (lf 9150593980134220103758) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1013430876934635680) (lf 3342661)) (node (node (lf 10182981044251920580612) (lf 7822338308443889827870) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97926681115943859833552900) (lf 101165807632396) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925227) (lf 3375485)) (node (node (lf 10805829785) (lf 136347495432236) (lf 10805829785) (lf 10805829785)) (node (lf 100949364644900102929465414) (lf 828755800662409258) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 2040055) (lf 136352529055802))) (node (node (node (lf 4630618117) (lf 927820693310537744) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060967) (lf 1008918473160097850) (lf 61026184060967) (lf 61026184060967)) (lf 5973286937) (lf 3473695)) (node (node (lf 9887797105876965343236) (lf 8265060162915189489688) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524279136297) (lf 7010402333927667777544) (lf 66524279136297) (lf 66524279136297)) (lf 1876069) (lf 3490127)) (node (node (lf 3691241495) (lf 1116985074618040360) (lf 3691241495) (lf 3691241495)) (node (lf 15503843527) (lf 1062942977795899404) (lf 15503843527) (lf 15503843527)) (lf 68726792429613) (lf 107212048400400)) (node (node (lf 11342749829) (lf 123153624596524) (lf 11342749829) (lf 11342749829)) (node (lf 53331750412361) (lf 828760198708920370) (lf 53331750412361) (lf 53331750412361)) (lf 1121531563521933528) (lf 927851487487967304))) (node (node (node (lf 11208351879) (lf 9150512881256066826256) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 109959484866624) (lf 35737416622121) (lf 35737416622121)) (lf 1007691) (lf 3359023)) (node (node (lf 7600770206283894702214) (lf 86865713922078) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 136901614182553) (lf 6272640657369000624136) (lf 136901614182553) (lf 136901614182553)) (lf 16443547813) (lf 3490139)) (node (node (lf 7969714099905612644488) (lf 1116985074618204200) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7969930299079227113608) (lf 7674611224670521081870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040927441) (lf 918841536971112478)) (node (node (lf 126456052375686) (lf 136347495432238) (lf 126456052375686) (lf 126456052375686)) (node (lf 14027432137) (lf 6494019616045590200356) (lf 14027432137) (lf 14027432137)) (lf 16779231422) (lf 1117015865977405536))) (node (node (node (lf 79791760605869320014209028) (lf 9150341748868272947224) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1515699) (lf 7822338331533634011208) (lf 1515699) (lf 1515699)) (lf 6241820749) (lf 3440955)) (node (node (lf 114908697059465) (lf 86865714036766) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638576082975) (lf 7674674271766769500168) (lf 34638576082975) (lf 34638576082975)) (lf 13282128667113555558440) (lf 3228009)) (node (node (lf 1319061) (lf 8321876012) (lf 1319061) (lf 1319061)) (node (lf 59928551661581) (lf 1098966279941685268) (lf 59928551661581) (lf 59928551661581)) (lf 68727597867093) (lf 13086752812)) (node (node (lf 128105521160357) (lf 1008906378532044854) (lf 128105521160357) (lf 128105521160357)) (node (lf 102762974726248130400632900) (lf 6789194546121779052586) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3293443) (lf 9150296708473952649232)))) (node (node (node (node (lf 1138821) (lf 79173159075856) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 1116992771468492854) (lf 26941055082509) (lf 26941055082509)) (lf 1630359) (lf 3227925)) (node (node (lf 1006739467) (lf 918817891968090136) (lf 1006739467) (lf 1006739467)) (node (lf 105015642841255) (lf 1008922873085821012) (lf 105015642841255) (lf 105015642841255)) (lf 843877) (lf 3457353)) (node (node (lf 1220755) (lf 927828392979054622) (lf 1220755) (lf 1220755)) (node (lf 8412670172896167502018) (lf 129753110380556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7181262891) (lf 3506557)) (node (node (lf 123705863954585) (lf 1117002666804314156) (lf 123705863954585) (lf 123705863954585)) (node (lf 100949364644899552838074382) (lf 1044928582776586282) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2023655) (lf 113262784528448))) (node (node (node (lf 10000343173) (lf 79173159223312) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 1117005965339246650) (lf 61026049810471) (lf 61026049810471)) (lf 16711885013) (lf 3227941)) (node (node (lf 25839664226315) (lf 9150512885654113337368) (lf 25839664226315) (lf 25839664226315)) (node (lf 66524816023577) (lf 738678308946083848) (lf 66524816023577) (lf 66524816023577)) (lf 7047258149) (lf 3424597)) (node (node (lf 10671546515) (lf 92367298609192) (lf 10671546515) (lf 10671546515)) (node (lf 44535120453641) (lf 1062953972912341004) (lf 44535120453641) (lf 44535120453641)) (lf 130307833233612) (lf 107212584779800)) (node (node (lf 30239724216359) (lf 1008906378532012078) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535388905489) (lf 936849888300892216) (lf 44535388905489) (lf 44535388905489)) (lf 1121531562716496056) (lf 954875284275494988))) (node (node (node (lf 1122313) (lf 954842294161932304) (lf 1122313) (lf 1122313)) (node (lf 35737416605713) (lf 1117004865827602496) (lf 35737416605713) (lf 35737416605713)) (lf 1810635) (lf 3522863)) (node (node (lf 927828394254614662) (lf 86869740453918) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11585104751532957909034) (lf 6494019600652427411464) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7047274535) (lf 3408225)) (node (node (lf 7969822190145161560200) (lf 9150593959243499175976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8560262142083443753096) (lf 7010564466812788293646) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 15906709681) (lf 107212987924510)) (node (node (lf 57728185999397) (lf 109959484866606) (lf 57728185999397) (lf 57728185999397)) (node (lf 15101206729) (lf 6789194542823244169252) (lf 15101206729) (lf 15101206729)) (lf 8389599329) (lf 136352529088632))) (node (node (node (lf 110512261111943) (lf 900803493190008856) (lf 110512261111943) (lf 110512261111943)) (node (lf 16443138213) (lf 9150512912042392404040) (lf 16443138213) (lf 16443138213)) (lf 15101305037) (lf 3350935)) (node (node (lf 114910844559497) (lf 86869740568606) (lf 114910844559497) (lf 114910844559497)) (node (lf 4362543153) (lf 8560226073697495678984) (lf 4362543153) (lf 4362543153)) (lf 16712016103) (lf 3211631)) (node (node (lf 10551960965571011592206) (lf 1116992771199516716) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 100344827939109294114947084) (lf 801730904363253796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13724936101522781798484) (lf 13086703662)) (node (node (lf 8560118005452542083208) (lf 918834384642506806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 134704470204565) (lf 8560118005998136262698) (lf 134704470204565) (lf 134704470204565)) (lf 3514795) (lf 7822176171160722800656)))) (node (node (node (node (lf 1597579) (lf 79169132642320) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786292772) (lf 116553870213178) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 6510288981) (lf 3408153)) (node (node (lf 10403045515) (lf 1116976278525181976) (lf 10403045515) (lf 10403045515)) (node (lf 9076626847213796245654) (lf 93469226459178) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1892581) (lf 3440973)) (node (node (lf 14295441557) (lf 1008893186271871006) (lf 14295441557) (lf 14295441557)) (node (lf 8412670172895966150788) (lf 792723697592205324) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906726059) (lf 79169334018064)) (node (node (lf 15100813457) (lf 112158508154924) (lf 15100813457) (lf 15100813457)) (node (lf 936862535504150670) (lf 801737501433020464) (lf 936862535504150670) (lf 936862535504150670)) (lf 8121147509) (lf 123158389325888))) (node (node (node (lf 13221666949) (lf 9150485859658302554128) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943850287122169894) (lf 1117015860944044090) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 15101272217) (lf 3211559)) (node (node (lf 43432789794827) (lf 954846692208443416) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416639129) (lf 801728703729385480) (lf 12416639129) (lf 12416639129)) (lf 6778560549) (lf 3359063)) (node (node (lf 6715326495144419672198) (lf 92363272175656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 57729796874249) (lf 1062963868517138444) (lf 57729796874249) (lf 57729796874249)) (lf 1958123) (lf 1008913529116033048)) (node (node (lf 88859811120685952419553314) (lf 123151745237038) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14027448525) (lf 936856485370658884) (lf 14027448525) (lf 14027448525)) (lf 2056435) (lf 1008919579315667022))) (node (node (node (lf 40133852209157) (lf 711652308303462424) (lf 40133852209157) (lf 40133852209157)) (node (lf 1466419) (lf 1117005965339246656) (lf 1466419) (lf 1466419)) (lf 1728667) (lf 3326259)) (node (node (lf 44531361898509) (lf 1008893184392413214) (lf 44531361898509) (lf 44531361898509)) (node (lf 35738356244535) (lf 8560054936911655288840) (lf 35738356244535) (lf 35738356244535)) (lf 16040911015) (lf 3514795)) (node (node (lf 3959644179) (lf 3892690988) (lf 3959644179) (lf 3959644179)) (node (lf 99740291179273090748661770) (lf 738678309751390228) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 130857723297968) (lf 92363473551400)) (node (node (lf 97318121824421) (lf 1117005965339246638) (lf 97318121824421) (lf 97318121824421)) (node (lf 8265082710607389065360) (lf 6494019617145101828134) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 211114286383168) (lf 7822104113566684741648))) (node (node (node (lf 110512261111941) (lf 83567179055128) (lf 110512261111941) (lf 110512261111941)) (node (lf 1351829) (lf 1117002667073142856) (lf 1351829) (lf 1351829)) (lf 1810637) (lf 3473729)) (node (node (lf 936845490254913672) (lf 954849988058808350) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1614019) (lf 765690004797243404) (lf 1614019) (lf 1614019)) (lf 15638241481) (lf 3195253)) (node (node (lf 86441664369572064459407374) (lf 123151745237036) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1062963875027697860) (lf 1044925284241702948) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 136905641205973) (lf 107214598045750)) (node (node (lf 90068884478223274941366282) (lf 1116992771199598646) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9002984002601856041108) (lf 8707718983484380266544) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293449) (lf 79168729874448)))) (node (node (node (node (lf 1409359877) (lf 1116971880478621712) (lf 1409359877) (lf 1409359877)) (node (lf 26941189349391) (lf 1008916274136809530) (lf 26941189349391) (lf 26941189349391)) (lf 6510288969) (lf 3522841)) (node (node (lf 909820593553129611) (lf 8265042148516679974936) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 35737953558569) (lf 1098953083653816328) (lf 35737953558569) (lf 35737953558569)) (lf 1990891) (lf 3359055)) (node (node (lf 1745045) (lf 900812289283031080) (lf 1745045) (lf 1745045)) (node (lf 6912860231) (lf 792726996127137804) (lf 6912860231) (lf 6912860231)) (lf 16846250155) (lf 954870333050617872)) (node (node (lf 352291) (lf 1008922871206674476) (lf 352291) (lf 352291)) (node (lf 1712209) (lf 1044931881311469616) (lf 1712209) (lf 1712209)) (lf 66528306077753) (lf 8322023459))) (node (node (node (lf 1006706695) (lf 9150503874056812068880) (lf 1006706695) (lf 1006706695)) (node (lf 1450033) (lf 927851479636181056) (lf 1450033) (lf 1450033)) (lf 761939) (lf 3375405)) (node (node (lf 113809185431691) (lf 756691603112132638) (lf 113809185431691) (lf 113809185431691)) (node (lf 136901614297241) (lf 1044923083607834632) (lf 136901614297241) (lf 136901614297241)) (lf 16443613413) (lf 3490135)) (node (node (lf 10330573028832560988180) (lf 918826688061112360) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 99135754527527676485877768) (lf 6272631653468280750094) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1958095) (lf 107212987285534)) (node (node (lf 127004935774343) (lf 112155286831150) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912858284177) (lf 1098992669026058320) (lf 114912858284177) (lf 114912858284177)) (lf 16846348479) (lf 1117009268907638868))) (node (node (node (lf 40134926082057) (lf 756688303235072024) (lf 40134926082057) (lf 40134926082057)) (node (lf 11289920813158002606098) (lf 116556554731584) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1126020867216195738) (lf 3506487)) (node (node (lf 10035389090457605750792) (lf 819741997895434270) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35738356211743) (lf 7674638242969750470664) (lf 35738356211743) (lf 35738356211743)) (lf 1908841) (lf 3309923)) (node (node (lf 1269899) (lf 113254932529196) (lf 1269899) (lf 1269899)) (node (lf 15772278987) (lf 882793497827508244) (lf 15772278987) (lf 15772278987)) (lf 7852679219) (lf 107213659013160)) (node (node (lf 97318121824393) (lf 1117015860944044078) (lf 97318121824393) (lf 97318121824393)) (node (lf 1990867) (lf 7674611237864660615206) (lf 1990867) (lf 1990867)) (lf 3219847) (lf 711647908914774032))) (node (node (node (lf 110512261243017) (lf 8264961083723387158552) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638441930803) (lf 954875279510765644) (lf 34638441930803) (lf 34638441930803)) (lf 1843297) (lf 3178821)) (node (node (lf 1220629) (lf 7527172388865490616350) (lf 1220629) (lf 1220629)) (node (lf 46734412161093) (lf 91270202834956) (lf 46734412161093) (lf 46734412161093)) (lf 16712016073) (lf 3408249)) (node (node (lf 855771900802187414) (lf 112155286831148) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1695823) (lf 765703206855852070) (lf 1695823) (lf 1695823)) (lf 1117027414004498644) (lf 109964249595962)) (node (node (lf 15704875146) (lf 900819989354315830) (lf 15704875146) (lf 15704875146)) (lf 679959) (lf 3375377) (lf 954842291477250064))))) (node (node (node (node (node (lf 548875) (lf 954842291477266448) (lf 548875) (lf 548875)) (node (lf 24741897609229) (lf 954863184882860086) (lf 24741897609229) (lf 24741897609229)) (lf 1777815) (lf 3522833)) (node (node (lf 7379454317793767399558) (lf 1116976278525132824) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 105015777091751) (lf 1008919574550937678) (lf 105015777091751) (lf 105015777091751)) (lf 123709823844512) (lf 3375433)) (node (node (lf 1243039678052057092) (lf 9150503881753393463326) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 117111747322053) (lf 107762877497356) (lf 117111747322053) (lf 117111747322053)) (lf 7315742763) (lf 3391869)) (node (node (lf 10805829777) (lf 8322023468) (lf 10805829777) (lf 10805829777)) (node (lf 100948774286038799349235726) (lf 855777398426681386) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16712130743) (lf 13087244346))) (node (node (node (lf 2483200005) (lf 954842291477413904) (lf 2483200005) (lf 2483200005)) (node (lf 34637904994319) (lf 1117004865827602490) (lf 34637904994319) (lf 34637904994319)) (lf 8120901657) (lf 3490079)) (node (node (lf 9887797121270128132100) (lf 9150503878454858579992) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 66524279136281) (lf 7674485120582419595272) (lf 66524279136281) (lf 66524279136281)) (lf 7315726437) (lf 3539279)) (node (node (lf 3691175943) (lf 92367298592808) (lf 3691175943) (lf 3691175943)) (node (lf 13893165191) (lf 828759092217905164) (lf 13893165191) (lf 13893165191)) (lf 68726792233005) (lf 878288798956634136)) (node (node (lf 15369314469) (lf 136347764326444) (lf 15369314469) (lf 15369314469)) (node (lf 44535523123217) (lf 1044932980823097394) (lf 44535523123217) (lf 44535523123217)) (lf 1121531563521933496) (lf 1008916280780783688))) (node (node (node (lf 13355835527) (lf 927820696397660176) (lf 13355835527) (lf 13355835527)) (node (lf 26941189333009) (lf 927853678659469376) (lf 26941189333009) (lf 26941189333009)) (lf 614427) (lf 3408175)) (node (node (lf 927820697673220230) (lf 927828389891768350) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1116994424628641944) (lf 6494001586253917896712) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 15369543845) (lf 3539291)) (node (node (lf 7969822190145161576596) (lf 92367298756648) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8560226109437932765320) (lf 8707628892800135020558) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040927409) (lf 927848736225869854)) (node (node (lf 1384489) (lf 8322023470) (lf 1384489) (lf 1384489)) (node (lf 15101206733) (lf 6789167521225479897124) (lf 15101206733) (lf 15101206733)) (lf 16779165886) (lf 123153624596515))) (node (node (node (lf 84122371432583) (lf 756688308603781144) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416606373) (lf 8265060189303468556360) (lf 12416606373) (lf 12416606373)) (lf 8389369941) (lf 3473723)) (node (node (lf 97317584773263) (lf 918821190502924318) (lf 97317584773263) (lf 97317584773263)) (node (lf 34638307647519) (lf 8781478916191355863048) (lf 34638307647519) (lf 34638307647519)) (lf 108807751456828358694338600) (lf 3309929)) (node (node (lf 1810593) (lf 100059853537324) (lf 1810593) (lf 1810593)) (node (lf 100344827939109294114947140) (lf 6789167512429386874900) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 68727329300565) (lf 123158389325868)) (node (node (lf 128104447385737) (lf 1116992771199549494) (lf 128104447385737) (lf 128104447385737)) (node (lf 102762089264516544363790356) (lf 7010555475006696325162) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3318163) (lf 711647914283483152)))) (node (node (node (node (lf 1597573) (lf 819734301314039824) (lf 1597573) (lf 1597573)) (node (lf 59926672416805) (lf 109955995140154) (lf 59926672416805) (lf 59926672416805)) (lf 2023575) (lf 3277077)) (node (node (lf 2885787659) (lf 927825091357048856) (lf 2885787659) (lf 2885787659)) (node (lf 105015642742935) (lf 1117009264142909524) (lf 105015642742935) (lf 105015642742935)) (lf 876647) (lf 3342667)) (node (node (lf 14295408787) (lf 9150539910550412492830) (lf 14295408787) (lf 14295408787)) (node (lf 7822338331541218279556) (lf 130852622024716) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040960235) (lf 3383707)) (node (node (lf 123705863954577) (lf 109959484866604) (lf 123705863954577) (lf 123705863954577)) (node (lf 114912858267791) (lf 1062942981286101034) (lf 114912858267791) (lf 114912858267791)) (lf 2023607) (lf 116561319460928))) (node (node (node (lf 11074084997) (lf 7527172381168909221904) (lf 11074084997) (lf 11074084997)) (node (lf 34637770743823) (lf 113258019799098) (lf 34637770743823) (lf 34637770743823)) (lf 14564368537) (lf 3309861)) (node (node (lf 25840603766799) (lf 927825094444171288) (lf 25840603766799) (lf 25840603766799)) (node (lf 66524279021593) (lf 747685508200841224) (lf 66524279021593) (lf 66524279021593)) (lf 7315693637) (lf 3473749)) (node (node (lf 12282159251) (lf 819747495453573160) (lf 12282159251) (lf 12282159251)) (node (lf 57729796874309) (lf 936856480001851404) (lf 57729796874309) (lf 57729796874309)) (lf 1957999) (lf 900827138058944536)) (node (node (lf 30239724199943) (lf 1116992771199516718) (lf 30239724199943) (lf 30239724199943)) (node (lf 53331750395921) (lf 1044936279357980728) (lf 53331750395921) (lf 53331750395921)) (lf 1121530463204868280) (lf 1008918479804039244))) (node (node (node (lf 13745036271623) (lf 9150593946049359642640) (lf 13745036271623) (lf 13745036271623)) (node (lf 35737416572945) (lf 112158508154944) (lf 35737416572945) (lf 35737416572945)) (lf 2056413) (lf 3162419)) (node (node (lf 1187857) (lf 819741997224280094) (lf 1187857) (lf 1187857)) (node (lf 11585104751532957843482) (lf 6789167505832317108232) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7449927719) (lf 3440993)) (node (node (lf 1269787) (lf 1008898683830009896) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 7010591488410552565774) (lf 1663051) (lf 1663051)) (lf 15906513073) (lf 107213658357800)) (node (node (lf 57727112224777) (lf 1008918473160097838) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085524113) (lf 7010555471708161441828) (lf 123709085524113) (lf 123709085524113)) (lf 8389599297) (lf 684626311150501904))) (node (node (node (lf 84122371432581) (lf 1008889885857513496) (lf 84122371432581) (lf 84122371432581)) (node (lf 1515685) (lf 927851482723237960) (lf 1515685) (lf 1515685)) (lf 1843421) (lf 3375425)) (node (node (lf 936836693155233928) (lf 900806791725056030) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1441187619047669808) (lf 8707800026287440527368) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15638257833) (lf 3285391)) (node (node (lf 10551960982613777399830) (lf 100063880069164) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100344827939109294114897932) (lf 828752502127525924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136905641320661) (lf 13086752814)) (node (node (lf 8560118009301034123400) (lf 927841584031465526) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9003002018649834406084) (lf 9002839863767970807850) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3547567) (lf 8264898028930557345808)))) (node (node (node (node (lf 1597587) (lf 918813493921529872) (lf 1597587) (lf 1597587)) (node (lf 11068532859376786292748) (lf 123151745286202) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 5973385289) (lf 3424537)) (node (node (lf 11476787339) (lf 83571205734424) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 87970057125896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925349) (lf 3457357)) (node (node (lf 10268876933) (lf 1116979577328959518) (lf 10268876933) (lf 10268876933)) (node (lf 1630279) (lf 828752495148040204) (lf 1630279) (lf 1630279)) (lf 16846282987) (lf 107212047908880)) (node (node (lf 1008894837821472912) (lf 1008919572671741996) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1071971074416656526) (lf 828759099197292592) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8121147497) (lf 136347495432227))) (node (node (node (lf 13221798021) (lf 900799098633388048) (lf 13221798021) (lf 13221798021)) (node (lf 91277957880799342247591950) (lf 123153624596538) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 16711885001) (lf 3162411)) (node (node (lf 43432789794823) (lf 9150593950447406153752) (lf 43432789794823) (lf 43432789794823)) (node (lf 16711622839) (lf 828750301493657608) (lf 16711622839) (lf 16711622839)) (lf 15906709733) (lf 3408215)) (node (node (lf 1253401) (lf 1008898681950650408) (lf 1253401) (lf 1253401)) (node (lf 99135754527527676485877828) (lf 738678309348737038) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040943823) (lf 1116999920173121560)) (node (node (lf 88859811120682653817520134) (lf 136347495383086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912858316945) (lf 1044942876427747396) (lf 114912858316945) (lf 114912858316945)) (lf 2056427) (lf 1117005970372755534))) (node (node (node (lf 22541666230281) (lf 8264852997332330070040) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439284424723) (lf 113258019799104) (lf 32439284424723) (lf 32439284424723)) (lf 2056395) (lf 3359031)) (node (node (lf 26939175837705) (lf 1116979577059917854) (lf 26939175837705) (lf 26939175837705)) (node (lf 35738356244527) (lf 8707628889501600137224) (lf 35738356244527) (lf 35738356244527)) (lf 16577781927) (lf 3539297)) (node (node (lf 3959644171) (lf 4295344172) (lf 3959644171) (lf 3959644171)) (node (lf 13893214411) (lf 765699907515662356) (lf 13893214411) (lf 13893214411)) (lf 1071986469257216176) (lf 107213658521640)) (node (node (lf 101716168335525) (lf 113258019799086) (lf 101716168335525) (lf 101716168335525)) (node (lf 696403) (lf 6789167522324991524902) (lf 696403) (lf 696403)) (lf 3162371) (lf 8264825971336519286800))) (node (node (node (lf 92919001391241) (lf 1008889885857529880) (lf 92919001391241) (lf 92919001391241)) (node (lf 2007205) (lf 7822347340931912024140) (lf 2007205) (lf 2007205)) (lf 794719) (lf 3506497)) (node (node (lf 3422724115) (lf 1008893184392560670) (lf 3422724115) (lf 3422724115)) (node (lf 1630403) (lf 936826793187459084) (lf 1630403) (lf 1630403)) (lf 15638241449) (lf 3277173)) (node (node (lf 105014166282383) (lf 136347495383084) (lf 105014166282383) (lf 105014166282383)) (node (lf 1062970472298815690) (lf 1062939682751217700) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16712114405) (lf 1008913531129298998)) (node (node (lf 1400970) (lf 100063880151094) (lf 1400970) (lf 1400970)) (node (lf 9003002017000365523092) (lf 7674728336952530599984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3195149) (lf 79169132527632)))) (node (node (node (node (lf 4630585349) (lf 79173159174160) (lf 4630585349) (lf 4630585349)) (node (lf 61026184060971) (lf 1117002666804314170) (lf 61026184060971) (lf 61026184060971)) (lf 8120967257) (lf 3359007)) (node (node (lf 24740152582155) (lf 9150485864056349065240) (lf 24740152582155) (lf 24740152582155)) (node (lf 35737953558553) (lf 6272532570977943535624) (lf 35737953558553) (lf 35737953558553)) (lf 1925315) (lf 3408207)) (node (node (lf 1237015) (lf 927833887449907240) (lf 1237015) (lf 1237015)) (node (lf 5302181895) (lf 828755793682972684) (lf 5302181895) (lf 5302181895)) (lf 15772246187) (lf 1008885487811190800)) (node (node (lf 417827) (lf 1117009263874179116) (lf 417827) (lf 417827)) (node (lf 44535523156041) (lf 1062946279820984368) (lf 44535523156041) (lf 44535523156041)) (lf 8121032761) (lf 8322048064))) (node (node (node (lf 2617319431) (lf 918813497142902800) (lf 2617319431) (lf 2617319431)) (node (lf 26941189365801) (lf 954873077803057216) (lf 26941189365801) (lf 26941189365801)) (lf 761931) (lf 3391789)) (node (node (lf 87420906365063) (lf 8264898036627138740254) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416524441) (lf 1062937482117349384) (lf 12416524441) (lf 12416524441)) (lf 15906676933) (lf 3539287)) (node (node (lf 10330573028832560988168) (lf 927833887450071080) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 99135754527527676485861384) (lf 6494001589552452780046) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040960233) (lf 107212987383838)) (node (node (lf 100066833784966) (lf 113254932676654) (lf 100066833784966) (lf 100066833784966)) (node (lf 15101206735) (lf 1062977066146562152) (lf 15101206735) (lf 15101206735)) (lf 16846282943) (lf 116561319788628))) (node (node (node (lf 79791760605864921497911300) (lf 756688304577249304) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282388627) (lf 1117015860944044096) (lf 12282388627) (lf 12282388627)) (lf 6510321749) (lf 3178809)) (node (node (lf 10035389090457605734408) (lf 8264961087021922041886) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35738356146207) (lf 8707655911099364409352) (lf 35738356146207) (lf 35738356146207)) (lf 66527500509225) (lf 3342691)) (node (node (lf 10671579283) (lf 116553870065708) (lf 10671579283) (lf 10671579283)) (node (lf 13893197963) (lf 936836693356052500) (lf 13893197963) (lf 13893197963)) (lf 9224480056519836713138) (lf 13086605356)) (node (node (lf 101716705222821) (lf 123153624596526) (lf 101716705222821) (lf 101716705222821)) (node (lf 1728659) (lf 8707628905994274553894) (lf 1728659) (lf 1728659)) (lf 3227907) (lf 711647910256951312))) (node (node (node (lf 6198790635083801870468) (lf 819738703387082776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339772796967) (lf 9150593979034708475980) (lf 31339772796967) (lf 31339772796967)) (lf 12986944728738600517712) (lf 3195205)) (node (node (lf 46730922074131) (lf 8265042151815214858270) (lf 46730922074131) (lf 46730922074131)) (node (lf 46734143692805) (lf 93469226123276) (lf 46734143692805) (lf 46734143692805)) (lf 16712016041) (lf 3449251)) (node (node (lf 855771900802187406) (lf 113254932676652) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 44535523139655) (lf 882796797167697958) (lf 44535523139655) (lf 44535523139655)) (lf 2023543) (lf 112163272884282)) (node (node (lf 15704875146) (lf 9150503894947532996662) (lf 15704875146) (lf 15704875146)) (lf 581655) (lf 3408145) (lf 1008885487811002384))))))
set_option maxRecDepth 524288 in
private def p19738 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11fa0d0c16102f900ae01581a0891f11c418383f0891b0ab4213813e86f7136426b8410869b163c2e2430389521664271421b8daa186a0fac4bd0a59075e13581fa838714540fc41b588d60fca048c2f106ca0c12045c6c90d05010617883e30605001e01a85188007000c24780410122022c0da827b043607d45714003800e124424681c30006076c57681d715ca0104569819d038e09a413a827715c62aac57980f70b3a022c0da827b04ba193c2ec86e10de60d34274408b8386000c0eb8ae503b62bb413b8af30b3a022c4b181fb8b4e10142d7400784d22b8c00381b504f607d60208ad3033a09d413b8aab15e603dc2ae81fb06f5001e1348ae30386000c0ed8aed00822b4c0ce808b04ea09dc5558af30aba12a41bd85d90c6e1b640fa800709250dee0e1800303ae2b940ed8aed0b3a12a40e386e10de6139c1a6c56b0652307a0f2c6fb0dc906d6001804115a6024456e821f043a2bc455381b389aa01140e2400384de01040488c1315962b4c0ce81c3038e2b94001826915c609fc0da86350bba19440208ad3033a09d455580f704ba157461240038922070c048804118262b2c569819d038e0794134827515c62aac0d980f700060d320f2cae5159609fc61041b3808202446098acb15a6067404581c3038e123c24884cd03ea2bb431c863b03ca17742f08ae50c6a194c13f837b03650d3612e834d0365088e2eb80088083070c0e385db15ca09d413b826915562bcc57180f70aba067c28d8acb044609fc12e86510bba18d40da81b3099e0104563451b8122070c0ed81f90a2a146c2ab45db8bb617de28d81f88bb7070c0f2809103f214542ab40d38bb60022045c09115ba1b7c13a8aab0116008454d408b81222b74319808b1535029617884b107c60c12045c275155630940488add04062b4c28a81c3038e09a41378ae315ca03dc296836103fa022c04b8aa701a6029430685f7183e177419485010dc62bb42ce84e88c1b041c052860d0df617e20fdc5d90c9e09720e1c09115ba070c37b81a9001a2a6c101821103f62b4a37bc1c301222b7436fc4c10c672bbc1088a9a8c3b1c0432745ef8bde1872308c56d0bd7041c2f3c5e70df10c5617a83148bc716d42af44d38d021bbc37b41c384de2b941348ae304ea2aac13b8af3153600845648aeb05e212c41f18511060a0d840e1836515de130428a852c83872a6c5648aeb04ee2bcc13a8aab00420f8c1348ae301ee2b4c26985eb098206a40058c27011e09d4555826915c603dc13b8af30aba067c1378ae50c6e193c0fa825d0a1209fc5788acb09aa070a288c0f70aba067c33e86810bb2178c327860f0dee144412e45eb95d62a6c577837506ca256a288c56b054e0412112c0450385088e0488add044a088c56344d395a6024456e8c13043a134c0228aa689a72b4c0488add1826087c0e184d515e10b26380863284fb124c2f586de84b71444289845c84372b4c56e8c1304360a3457441fb983a2bba048c275155609bc572861103aa2b245758c2f03f62ba404881a90016070c0df84d304f60a345768ae3095603dc13b8af307c616742ae8c2b04b907ee3088c2f185a09f2048c27515561314579861103aa2b2425d8347183e09bc5728aed0b3a129424a81fb15a630bc575802905e207040e1803b008a2a9c048825b05922ba41468ae301ee1574004856b1852175a12dc27b04ea2aac2628af30c22075456484bb068e307c1378ae515da16742528c2f04fa2ba4146825a83f707540fd4c2f83aa067456981fb83f606a424b81f883f7002c00681c3093207ea616c1d505922b4c0fc81f7092e00340d442c98592308212dcae30aba096c615c56b0c9e30a638086f284fb09bc5728c2904fa3082614c2750c2207545648aeb04ee09a45558af307c600a457180f704b6193c613c5d90c12041a308c611184b09dc579425b81ee096a32fc64f0e02197a611c2f5006e131c1884c1f87c20f8c57582f5006e131c1894611983e2b2a2f3c5e70c21307e60f8c2184d22b8a60fc19b04ea2aac1378ae501ee157413f825d0c9e17643798c1f15922bac25883e30b3615aa60fc26f15ca09fc0cd855d04ea2aac07b825d0c9e176437081c703c62bb4254859d099a138a1a6c6350e0619420e5c19f039609fc1a6837b800a09721bac37b089a0dd260dc35b06ed17ee36485fa980310ac568c47307e52b2601b84c7035118b604b81f68a3f1bec316409b8a3e026c0fe4ac7954e2bc404b8c00954b11ac2148484845f0b4c2e4422b880a100c60d40cb8e1e187a064c0c90022032a110c2a5055e21ea10cc219158a2b341108ad084330864564821b158d0866115821915b5089e117822715a208745524227844e086c54f422f95b62a841178acc983b14540ff4c1b890230662e18c1788ae0e4a60ac6f10d19304e5658add04322b4a1e7c431079e1212608c0bf1811303e2198486981b0ecc605c357072930260ac817a980f058400c434d899a06da1a3c34d08060d1a28cc2f507da130c18a45178a32145c22e46a5887205220aec15b02ba0062275c7090d5513a6275848d09d10da61a883688bdb17b43524c0586420e621e1c3c308da120a601cab7155e09fc55a4c018a3607fa5ffc13f029b187c38786128287053420381428a67132c284853297fb01f41a44bfb82b205f25fcc12502dd) (ReplayFast.packedGroup 6 0xcec3fb84cf0546259c1f985871302117c634843712e225ec1d8868b193317142e485b70b6a14e428d86f903f51a2e21082e919322312267c98310d602243fb8057193625ec04383b1156e065c2c28c9b12f6108423b876519062b2c26783ff02461b3c4b386ff0d160cf426e81fb0aee15c417486df0b91320e23189868677260c044833b0546259c64d897b130e118c2c384210eca186c462897118d2100c6418c998d12255a19dcc9b12f6017419d8c7b13010cee64d897b08be10842c28c99027e2b2c30c83ab074a320c378897d12fe100c18b868d0da616b417d84dd0675326e21b84fd192f16142d64c8b824223121f9c42d07e531d663a813c87e711cc1ec811d07e532266408983130e118c14d886b0112322c3fb8057192e25ec1d88c88992f21ac044805705362bcc6444c8b8b0a322c4c38463053621ac04487651932325c4bd805d15960e741d583a5190625f44bf832508ea0d5c29e837706e6170c25f891e9933048409188c50c36259a64bc58509fa325613985a499270f041e5897f12fa0c6417e8338992303f4647c47502d132360b68447070d0ef619083bd06950fce2bc83f29917261c231886b0112100c21b897b00ba320c14d8c89856e321e4b38c8582462b2e2108477027e2b2c2674c83873a0eac1d2897d124225fa30dc2e90c35320663e89828d070ba43414c7d98fa261263fc123050931f62e6898698f710b43b285850b5216b42b7851a98f3198c3104c7785f614841ba4c758246259a639c70d0d331b5434c4c718ac207ea637c31906d231b619c85d78bae1a4a635c585058631a62d485ad0ae2146a633c0bb017e0062632c98718c717344c14c2d856a30b2630c47b024205ba62fc05d17fd0ede30b813e86e30edc1b84c5d8dfe1a2a31ccbe1027d189e313863905dd316e094818b00f2051262cc39f13210af62c382bd0b59063e0c78aee988f016c6234c578172255a62ac53d18a7170c2e38c518b1e0baa627c4df00b60bf419f434d85d20d32626c53d0182170c205839898970d441d0841f08ee137c17e8319066e0e1c624c86d0d0d0f9e1eb83e6988f2b6c06e868b0dfe1802622c3190679310e43685fc986b0e7423d891b077e0f1c620897b12fe25f434380b106320d443878c349883246c1df897b15b625fa61fc5850b5130f6311865b0509179600486c90bc913d627a834695e70e741d483af12fe2bcc4be4bf988f60b9c5fc4c3b86422172358c6d50d61181e33d86069873185c3004c37808e031a61ac69d070d21b6387869c8ff3015c02d886c8f9f1fe402e87ce986716942f1851a97c3185c33943ef87b20fba247c3d9091d2b6e26f842300b60c641d3833c83932b6c5f081c9179d193633d864c986306b41424c0587763012324c6f10c912bb61ec8aec985f043408d8018985b04540958c2b885e051a614c13305d22fea613c12b056a044c0a3439187220322341c4510d0530960ae8168984301bc033801898030f6460046638e12198a60fc3d705fa0f9232bc70f0cad307621a84868ca7194c0a14ad186321ad638786b50801249e2c4858d094524961ec8ad092370f3421884828cf319ec33c46a38de21a8a044c089124a249c48d4c1380b204fa493c5cf124d304602c8a9895e714f41908af186ae0e4a577c3d309112bb608c83f287330f041cc4aeb88da0f1c2414ae987fe04ea572c05902752b8e17e8bb495bb10741d8847e836b0f640da46298cf618a232dc6ff0cb52b2e36786178dfe185a491c10f00310226044891a92430d5c42ec53d07251aae09182e310b91a2623b815308fe1b2c387812105ca1a2230fc6ab0c3d2176210847702a621740b7491f8b6e16d425145e387ba178a48ec3d908e20fca3a7c3d907e50fbe18383ee8da711d41db835706e518de09285e08c3704cc30d44d18daa1b4a044c5850c6e13442d2874f0b8602242a289270ba2248c0ca848a8e9f161431b84d10b4a1d3c2da851a9233065424344d18866134242ec14d02791fa609085e08c37061c5fd44d18c36248a044c7e90b0a18dc3a784d10e1e1a7448c808915ba170a044c5850c6e14bc29e891f08f202cc42e85a509fa24741d3808890bb11e42198437124624741d8808986320e2a043c08700160222268c5850fd22b2c31b874f0cde1b2c42e85a50b520a6c17782d30b8a17242db85b509a213cc251485d887610b4219843710ba2484491891d08ee117c1d884ce95bb16d449385d1124610cc2d2851b89e6146a565c24912312b1e05580dc95571374372c29b0b5918de3728923086618dc2c2874f031215c42bb86df0a3617242d682b705d51c1e29a86f98ae215dc25146378dca18da37bc5710aee1b7a372c61b12351b7e29a853909451ab621d81468d571c3c36546898c3e05ba341c13302f9194e033806f02b919460988c1082c3058405d817a8c9f064c31a45a788360f5c2d3463b8da618e636a8676822310dc27e85ac8213044408480188c6f248c31ac46f181d18ce190834a8c371744493460d8e121c1a2f0c47b05b2054c0b745dd88de121a2edc059152d176635585d78e121a222d7c6ff0d59169e1f4813d0d561c2430a45758d561c2431045578252051a28dc58509da128c2db85350b85145e1ec85750a2e128a28cc6d50c4d145630f870f0cdd139e2c2857909b310b42d444cf8842)) (q (ReplayFast.packedGroup 6 0x13fc1de897b075625f40d2886b08420d5c0e884ff077a0944003839d08ea1b4c1bb852b011a0bec0e883e107ce0c4c35980370bde1bac0f841a5800e0e740e8876501fa13fc1de897b075625f41ab84750da606941bb80e100d201c42958395072e05741898403064a145c48e41a586ae074427f83bd04a203f4003839d0eca11d436983770a5614a40d28981085a24742b784a30a76156a0d2c1d107c20c4c0d282c103e10ef603d84370779175e00381d1074a25ec12881d100f6001c1ce8503086e0b04378827703e10cae17e83e706ce014634b86ae800f001c1e98050836f0cdc2eb836681cb10cc05bc46f123102a6096801880a331944c1898500a221ac00386f50d9e185c21080a9016e013407281b7027502de05b8b2b10d6108400381d108be1d8c23f86cd09d60f941f3856105f60cac4bd82fd0e0102de05481d10eca02dc034807100f605744bd8169191e11cc4be8981061e0bf45ae40b7811a1d8c054886b0842074422f847f0d9a13ac1f283e70ac20bec195897b05fa25f405b8c8e865710dc28186ef069101464c18985011a21ac4c2805102721084003845f08fe1b3c62e83d1192625ea028c08d000e02a4435845f0ec6014455b8acb01ca06de08f812118122312028c86b08be1d8c1f080fd00a202de0ac89710df62312028c04d000e02a40e88c8f09fe0f441288baf12f602dc1998baa800f02a40288aa513022b8c5af8c0b130a06dc236898712fa15945de8007176a0bf44bd825f8862122a0dbc0a9091201460db80a916be014459541b780a226044358ac3015207443b280fd02722aec034807108e6309207dc25f01f503be261831080a3260c435842115c60144561845f08fe1b3427586fe80a3260c4c2805115c6117c435842115860a6c05481d1157611fc03d86cd0d9e25ec2758c5d0c2e0f9409d856107fe0caa028c9851306117c435842108fe07440268ae30d9a13ac1f381b712fa1b2c43680cb015203bc02888c495c70f8456180a903a221ac3b280fd02722aec034807100f605744bd8c8f12fa0c3c5714c0b8866122a561c0a915862eb62378488965704744c04add888e0e1a561c983158631f256dc12d01f517e62ec833881df1b2c366886d09d60f9c17d81b702a225f44bd84750da60dcc2fc80ef12fe0d3c0558386958702a40e882c117591d8e16081d08e1f179435e470988d610a424147038b9a2612380c3cb12f91bfe2cd83e48df719ec4ab46f59906157a054c0a9130a0654632438586a20e12378c07b0a060d2c377c40b0b551bae0e8886b05360aec63a468b881616b22fcc317063225fc0608c0a8be70c1c0a8432b8d160cf20dbc2fb05fa25ec0a8c503068d02de0e882c1016e07c4281810f89720c3205bc1a7034a0c52054c3f3015102d61b9810f06b60062054c86b032a260c0c388c51302117c4ab867b12e102361f9898080a321ac05a897b00aa014409080cf06c202341f382fb06561b4c4bf8c570d8d0236435812103a21d8c3b0813901fe0b0459580a90bf206dc0a8808d02d902d6026886b0242033c0e881c70ec61d8419484370a060ef41a5834712fe0c5c17d86c707ce02d405b80d3803a03fc02f80d30be51ba623584868dbb0a8c64246db8a7a0e5a36cc02d00620fc236ac4bd097e169420583428d930d9c1c2886d0d21145e2b785168d8f11e464646c5887631aa361c3a7188d1a266268c548cf7108434444b5877630ea1f4c47715b900ae25a802a812312bc0484221855608820b8c47b02e109760cf825c86030bc4180430585e20c121c3c479070d0f961eb83e8871b0f5c1f2417588f605d20b6c47b02d905ce23d8172871711e41c6438988f20e2a1c2c4790709068e23c8388833306640d1466b8cf619aa35cc6d50d7117a636a85e88c0b1b5430241b78df606da35dc7030d75034e38180d28d6f1c0c37a467f8e0619fa305c7030c1518ae381862a8d2f1bc434b46418de21902301c6f10c051a3637f868c8d3b1c2434e46938e121a4a31fc7090c7d19b638786b68cc31c3c33046458e1e19121aac66d06a91b0633686e88d0b19b434245f58d9217d2307c6ef0c1d124e380849284471c0411146bf8e021baa249c6d909251af636e84928d771b6c249444b8d8e112a35cc6c508951ade360844a8d3b1b0c22544018d761002347c6bf08011a3635c84008bd31af420045df8d6e10021aac68f06a900262f48008836f177c004419b833606da2f1c12502df11ec0b7455f884211fe23b847e87df10ac23883ee857b10ec15e43df8872316a052c02901490c3617a830c86270bd418943dd87ba157a07dc3df01f50fde1ec83f687e30f641f843f587b20fd2187c2f5061d0c4617a83108787000c561433b8b12178a157c43107850746044886b067611bc0e88985123625ec57787f7055e121c2448407073a31041df83c7186a1a1c4bf897d118a1c3c23c831906a2302434e80ab070d0abe57787f708de246c4bd805d084e0abc0c48967118a186461a86f109061a34201842915b626044bf892112fa0eb46274aef88de065457741d188de21ac04484331232121c24187f703120e7402b88c508f6246c57583bf12f625f44bf842506320d4405883870d3a1c3c34385fd0c260cf406e81d112cf0624645813e8d1713740fd44cf81fa05a219dcc891902260c43580890eca) (ReplayFast.packedGroup 6 0x2a2a028c46506da01441f2413d824604f21b4c2fd06d1248e1df8488923b0f1c24447638ec60d0a30fc61f0df5246621b84fd068523162c28c9890d70034040432b882e0caa13ec27d009e00223fbc3b5072d1d962a681fa8ec700c418a476186ae12d2381c05b01b906960d2838c8e030c6437fc0b307111bee22f847e8deb032c36583e889f713ec0fd46f185ce02bc0b946ef923e170a375c1530dd30b940b845dd8d7a022c18041d1816207440d145d98a0616b2001c5d9000610d42ee800303261762188c4bf062118a62e185c50a5e0b4c31483888db702c405646d3871a01441b7436988ca0da4028838c8d8f16cc33646298d4e18a40b84323864605b2359c0cb02e11a86261830c8c5f0c841c945fb86a219b22fcc3cb06ed17ce20781468bc7130c18945d99306000c3b289870b9a1b144c245d786320e122d5c43b09fe0b142d64597862612fc1bb45918b3a2ec22c5c58518d1145e03b8142821304a40b086510211133e2c285c286ab0d540044401898e0c521f3c3e509d61b3423f432387fe0e1a130c2e302a6178a0e8c44702d905f621486e880eb0ba40be400789d6133c1f3400383a20e740018007175a260a003c00700ea1fda0e8c00310d60744209841b08422604374898283a3261c00181d1130211cc13089830852121a117c121016204ec038c61700e107464c3840108ce000c28b822f12f607442378489078e0efc4be897f05fa0c642fc838c83a3261c117897b03a223140ac851708ce000c4c1847f0d9a13ac1c683e505fa03f4647897c845f000c19141d18802119c1eb8003000e1fdc435847b0242145c0e8898308de097c607897b130a12241e383bf12fa25fc17e8319016203cc03885970d190746233840108fe1c0c36580cb10d604842338acb053607443b284ff12e207ec0a985710aee161436f822f18c115be21b8c968a2f07442b08565130a0f7627f83dc8803000c00387f710d601644bd832384be0c8a1eec2c103f5097e1e6825e877b0c64058807118ba0cf219fc33f067a0f8c57443b78862121a149c3b700e1000e0018986816b04cc2c782e90525000e43583bd12f6109400387f700b2000c1ce80b5130211cc1ee898309020efc0c4897f118a0c64058812100e2317430b833902760bec07e83f087bb02d44c0826187e61c0a05ac467016a26142b28c6310d60ef44bd842500060e7400387f7078e0efc0c4897d12fe231417e8319016204841c685af00e102d6233886b077a25ec2128003073a074427f80b5130611fc3b183dd0d9a07ec23a84eb0ac2307c4be40b583a213fc1eb886b077a25ec2128003073a001c3fb8481077e0624130897f118a15fc23c83190162048405a43dd83a213fc233886b077a25ec2128003073a1d9423f87630d9a07ec275860d0ac20e3417d82fd0ae215dc4be89710b6616ec2c286df0a42170c22b8378878706ec2c884da877b261c00183cd0647260c381843703a2140419143618b1e0ba42e543238b0a0982183c6a30c4909863b185ac82a3162c13083dc81f7100460a833c8007261c00180070fee21ac2378069130a109c0a8897b00b203ec4be83ad08d2120c21489810aca0bf4079838d0b3e1acc2f7896681f721ac00387f7000611bc0348985084e0624462812108f6261c241842901f626041eb84670aca25c42d9815302da0bfe31084eb0d3a0e341a781a585f60dca0a8c003025f11bc48d402d805a020207dc0af12ad03ce19f80e18bb20e3205ec12f01f502d634680718c461a84363406d88de01a2001c983130e1c0c4c1898708c621ac00387f7000625f41d780b5130210b403881d109fe118c4358421000e1fdc1d7847f0d9a1a4c365886d017a01b464b40bd800e1fdc0e8804d02a20d2c17d8317064225fc1a8836901a20e1a05ac1d109fe118c4358421000e1fdc4be83af08fe1b342758763016a25ec17e8c71071902d600387f712fa0ebc3b181d109fe21ac21b8463084211fc36684eb03f615841c682fb0d160d0a001c983000e1fdc001807587622bcc4bd40039306261c00187028057048c153813e8007001c0cb80031302260c4c3846310d61fdc0e88765005601c64bd805918f601b60e8886b05360aec643402b885a11d418385f3091e01d403680b48007260c4c3870308c621ac210847f0dae181c365886d08ea056400387f703a213fc3b1802b015601c44bd805901ba08f40018043010200c41b9834f06ae25fc056c319070d000e00181f080e31d8c0e884ff08c621ac210847f0d9a13ac23a807080571d8c0e884ff08c621ac210847f0dae181c36684eb06c2001c3fb8765017a25ec02c81fb0ac20e3417f802b0ae215dc2c286df18d2156c2e1840303ba136c48f40a789c61aec371402b800e1fdc0e881c70ec20f0c0018aa70056255c0f8862f015a08f42fd80a701bd02f60e884ff0d9a13ac231886b084201c2046c031061d01c621b87650b0a16ac2b0838d05f60d0c20483230aee1be448f835908b9001e577800680d310cc24140079902261c0e88007130609441ce8765011a0384034807100f625ec1d283ab12fe25f41ab84750da605741bb80f302d214ac05e8923062503d623a8c2481c307440038251073a03d2046c983000e0e740e885d712fe13fc1de897b075625f41ab808d01c21b6a046c98308c6175c4bf800703a2))) (q (q (ReplayFast.packedGroup 6 0x54c1e5859318fa11ec0b583d708be05bc346837f065a291465f807b128e2fe44e345958782217227ac1910ba6173420f8cdd0b1e225c50d8a4f138e0b9462386210c4a032c33186a30d9613d408e8a1b05ca054c0bf8a450b2a16c464f80028b2b170c344852f14ae02e41d2848e89eb17342e98a1b138e0b9462386230c42054c090859318fa107c23d8a5d08be05bc27a837f87ae13ac1e584750b62115c2db85b50d3a130c1b9852b05f6128c1c6853b0b2a295c1bf868c89eb17342e98a1b02a6271c172812102de117c62386250c92188c30b862109d60f2c2c98c7d0b1e107c2e186890a5e295c05c83a5148a13d41c682fb12fe000c4a381f3047e08e227ac58f0b8615842cd8151027e1b7c026830909e9337623081910ba6173444b8a1b138e19ec1d583a1148a295c3448457096901ce15f80728b1316242e24cdb8cc60b3a66cc3ab1375335e25f83148e9f0bf445842cd806a0b322bdc2dd0af503be1f880ef0e9d33560898c8c83670acc0d94c3d86320e7c19c4c31824a0b9c6184bf9824a0b9c5fc81ad187901ee20584050a0201ea329c653191d334e63c82ce984b188431286630c920b2c119825503560a52035c47502260afc0a1807300d63092668c121024a21fa667c84d106e0bf441f45978b2e0dca08bc241049a2032039c073022e050a379c4930de533361d880dc93af275c058880c9353092406e457b85be26a21fbc57b06160fda600c11d1801011602280c2999708ac29e83bf089a332622783930816170a2ebc39f0bad331e204845c8d671acc3374cc585fa1064232838c998712fc1864cc182560ae40a44cbf85d6171228bc2b90a2d32f6211846505fa0e342ce833687fb02c41a8846908f6054c16c85b302e205b431083fd0d3932ee1d183868db70eb41a886da836b10a40da40df875a037a65cc5fd01b908ae29e83bf124608ac241416d88f605b265bc58f0b8505b61a880b1074612340b683fb196b1a743104cb3823a19b2658c92b04820222069c1ad01a519b62bd892480f701ec1a5438586a221b433683fb070932be16f82d9136921860e2832509aa0e6a3eac043018510fe430805b0fa90dee01b840086df30e406e42d1833a067c1684049837e0704024837a86d70dac21f836e8373101c20281b905292ec66578bb0892f125c24e857c995f2d8c09c8abe995b163c2e446c788f61b1a651c4731802328a655c5650da506e60dc8018995311cc1fb415b85ca311a05ec15b0179329e29380a306d9329608483de92fb12fc4be4ca398460fda643c42f190d32860578170993f07cc1674c9d8016003406146ed8d761bb2246c351016205b41838386829b0b640908c47029a1232640c46f0852320227bc4ef09ee247a64dc1131915326617b83db0821324e56d842f01de321a2f9c4050be50386227845b02d101961eb84650d39018e07083368003018c00080648d8f054c363414b825601dc15c814a991b0afc28b4c8b80fa322615f8142990f0454492414782260afc0a34c8588de10a408e874e95d3140403d82b303dd255e0c88ae88213061c08446d5896e1b521f3c45f07cd1bc64b889568bf3049437844c388ea17e2015c42700550b3626182cc958711b45614075826601d2048c02501210f3e23783ce87db10a41f64651832631522c6c1870ca116262c68589123e1b7c2e345e1819611ec2d985e102a60ff433643cf832a0f3a2abc1850aad1b261a886c899070bd42398c81823a0fc263ecc7d0ba217343cd4c7d8f42174c3e64c7b87b60bdc21d8585082131d63c785d10f7d31c617a82f908ea31ae1e5837295b711cc56d47bd882e108c3de4c6985ea0be41bc4c6783c206a2632c1f3168901e61e8807897fb10e417a82f70a022ff2631c3db05ee187e2c7861e95b710bc56d407985ea0bdc03c843906892cce1e08c5a96632ccc2cc8b3098b70be417b885c810b003c009808507a201fa48cc2f505ee246262bc43b07b60bdc2c3861f825610420b7c61f02dd0a5e099829688d71e2c17e878e87db11ac1f842cd87da0c4a165c2cd08920b2a62ac46f18391fee62a895d015e1fea62ac0b901621fca4c3c4cb130d313e07380c8989b03ac0cb4c4782a631820f3c4bb03ce00bc0d44027804e261e27189870331311647a82fd11dd310662e8c44987713540e04981808a06fa286c9bf01622012285c50b0a1a26042dd419b807e066a37dc4150df530d64a1893f074224f2603c4d504492ed621d85ac96570c641d283868a7714ec192839286830d0425c803106252bce0c9825e8da7105c36940f981f2025400c4ae9822a2b8e239816895b704541f843e7882a0f9a568c6070dad187e20a861e95870ecc2414aa583e62f62247c1a3088710fc23f442b8b8e17242c6891e84530ed4552421d8c4a1a8c311847b01620c643468443070d05fe215848e826308741148b90825b04b4633812d030205fc0988c069577249c2e44aa58a7a0d5c2ad839309de13dc20586ee92f70ec44bd49878d8218c24c2c20f179125fe03d897e82bf057c56d412d825a2fea054c13101510f2623683c8930711e4568491d88da247207dc479063203ea1e4c3c909111b4e23282fd0da5260635c870c92ff14041e8834692e3107c4b8497d806a0c524bdc059159525c620c84271161259e20a841b082e22724abc8b30842) (ReplayFast.packedGroup 6 0x1a9a468c0b313510da6211856506d1233e18c80ab0d3e0e1a461c2df194121a617785150fd1213602c8c1305da0372425c2fd17ed1ab60c286ac9093047449245ef82420aa42f744ab98f20e2a084c47502b204240b4430189560c02420c18518110fe6205840307f120e6553833316a1209e67485528aaf0eac37d41458252155c0f48144903316cc475480782263222068cb0101a22aca3f9c469194d15ee2bd87f311b60b5c46747f385aa0b6c46847e382b21d040ae475f85fa290a2bdc2d90af51bce04a815901891a3e3478b6a8d5f082c5e2468f9702081c5804635845a2d0a2d4c9b311a60b8c4d5448b825604a417540f392c203cc4348193091503ce4b0848b0c6a258c21981950312230c079895300060b7414f87f307e6257c2d489548bc316142a285350a7217822d4c1210ebe17bc04482c10b1503ce31a89630b0e122c0c488c3024206543f9806d073a11bc21983f3056e257c4b285a90b5a106c233856109ba246c4ac8059077a03cc4ad83b312b918d600185cf12c9175e02c814c8917247431a817d12be256c12f895905fa3154434841b12ca159466286a90d5e21b460a86f3089e1a3c24584050b8614bc29e85d712b91a3e1df868e8de705f44af895b04be256417e8c5510d2106c24489230d1f0f4c4ae87f300b230f231ac63512c51a0e0fc85f70b85197e2a38ce88bdf015c20d8bff188d03ce1d682fd01e514de29b862e8a8b1514674448582ee313a158c2b10cbe097207dc319084e03ec347859f0bde304a22acc730b7501a60348826871716cc64f41a18de615aa034c06910921744426406983421f8c23d881902a621342d985cf109610cc0348aeb0a5e14f441c8807108211a405c835109e21884312869d0d460fec1c541a18ffa339c425418d831a10d4099858f05d201d43418bf9034211542428411071e30da673c5cf10991c76237871c8ffb11bc219871d8312121a2f0c6f90b4901a638e8ce9099e20c44268819089e0b4c3fe8ce70866303c1158069078e325c420883905360d4423482ef0cde17840c487e28ffb201c12087fc99d3146c2da84ce99cf174442446ad8252044c16186ac99cb10cc2c285a48db314ac25140ef8db203ba44dc577096e07ea2eec2f10bb920c62c285c888571da421546dd8ba6133c4d3443f887e1b7402e8057106110fe21f889a89a70f8c02084d30ad518462ae80f70c21338e63e8ce18f2a1f2c2e787c499bf337c67089dd0b9e270a670c5d10b9a271266fc9e113be174c4e3456d95f215b4581410581ee041212ec55d04b933762568198833709fc0cd4cd188b6060a09ec29f0279304e2128c12998f11841d7855e9983061c60445e782b2060a2b6c0f707c6157408285e70ad919b6082866d060932d607b810299630d4465a4ad195a2036a637ccb1048a092c4b0419b859218740cd849104b9318e33182ca807b00f400d80d100bd00360218081001a031a2d0c5650b412bb62178aec89f313e44b14c31873a05ba193c393072e0c9c061451d887616a20fcc51d03f10dfe1d8837e854b16041528c30881b10340bd4bfb8d9605ca5fcc129031a0602578c18917f52b7600d84a706ca0c0619983008b5716142d544f98b9a2592278c15305b205c21fcc2c30b590cb627c84f1123d05ce0b9817107f20cb2381c24f0e05074605880cb10da1e7c16985c90a5e074236ac5d114710876057821c8a9310dc36a450b882a1522003c465000d0cfe212833e8a0f141c28540f3882e03ca4bfc39f18dd25262d985ba883b10741d880b11291140e28183488d17100c345494986320d4a42ec3a90f3d1fde27f85ac8fdb02040f746dd8fda01644a446bd80ae1af209dc05d0db9015602a810102751af6151813e8acf158c2b386bc872b004c00a82f701860e523cfc86d019602c41ffc17302e20ffc56e479d824205ca03ec2bf00f91ba621c8c628d570b944f14247848e03721b6c52706d91a9629e84428d1b093406d466d8c1e1a022a4c45f071913d61ab83b506ed01f603e86a4868714041a1444386ae1fda220c54902190f6605c8846821b115c2278376817b043405e41d183a20ffc1c4411582a604521bfc05901b90d4e31280cb0d461b2c2218386843b0b9410e433782e208e4324862484470ea4230847f0d96032c4368222865b110423f432386ae331c078422386a202c4191421d848607cc11c40f186ae0ed442e407b80f6174c2e6841f08fa05ac41681971436054c0788a4f075e118423f86cb0196271c08ac0af0dd103c60a985cd0ba6107c07889f70256163c4e380af05ca05c431180cb18ba1b2c10e8a5d07b210bc56d811502fe104417d8a45062e0ec419b833909be01346608946843b117c37d83e9075229143b08a5681e3054c2e685d30b2631f420f847b024a160413082e30c46032c08986cb01e229742178c8702fe19b42b98a450dbe0fa41d8843d043a1a3452b8317076a2bc2078c47b07ae05bc346839d07520c5c4908a5680f7174c2e6819109ea337452785d30b9a0f2c4fb8581112e0a9c668879d0f3e164c63e841f1436098417186ab0c46189407e86170cb61a8c09f8283050a013400e8257007e01ec52e810702fe1824522822300ba251c128822901e2295c0558353165501ee20f85cd0ba6225c4fb82a719a2286c13086230c2e04fc2c082e30c42)) (q (ReplayFast.packedGroup 6 0x2bfc56e8ac9171200be13b8b9307c609a41378b830a222e12012c52112a9008e290895500422da40f38b8d094e006c26284c717262e2457f826904ea09bc01240218412084c57f400984fe0ac2002c061000a040a000c0210012081c0688213171e008c2a68b8d000212b41398b850a8607342cf8987172100060108009040e03440008ab104262e3c2a68b8d00462e4c259802f03d209c41328b571706150c2a7855d17222e2c265803d00be00ec194832f010e2e2401883fe80bf03dc37086e30c3a182c12e8cb504f604dc163403d8b320b0c04383290a92134c01d8b890dc600c435b831507c215aa017c0210012081c0688213171e2e4c5c284b300462e340e681990c621b042a1830309962e42010c00101a2008401e81e703c2006c13b8ac904ea09a413784a5005e082c5c98b89004b2d5c5c18b8507c600942888090805f2ee45e18b631752041c012802e807b2afc1058ab08043000406884c1003609bc55b802103aa078c55b8abd155e133401081c704ea2aa413b826915822ad460180f704ba19543608302804309d4554802115922ae413b826915822ad4258859b005f0f8c2ae80f70bd615aa00dc02f18cd002600080d1155a2da41058b77001215345ba400984162ddc004854f16e500261058b7700120ca41978b7100620c42004c4dd04162ddc00d8b6f0b3e00f4004836316e200c466b817d00be214c42785d11055017e2bc81fa807b082c5bb839d0146035459b805f04be00f40fd8a4d1506174453f403d897a14b428982790079017e5348a6b1476302c2e88a66807b127402185370de62b8c2be8111086e102c3b1401b83d2094a004c83f105e208c12f85d1107500060688009011e082c1038b770a9a2dd42a78b7301b20cd40008b6f040e2dd41058b770a862de4265801b0dc600ec1398b7a807712a42cc84e08037081c1058b7716ea150c5bc84cb0a12153c0ce803b04e62dd45bd8599095211bc35b826500362db201dc6b7099614240ce848904e609945bd8b6d0952166400dc55d0ad21aec38f85d10e29000619a80d91526006c2cf81d309d21b8c373867f0bea017c000803d007604e459b8b55033e2dc417a84bf006a25f429680f907d6096a0cfc01b06c60c02047c009003603445b48213171e15342a1854f171a2e445c584ad039e132c19a84e50dc618ac66e400985e2023c0cf80d104ea002413782770ec9002613b820b16c60dec5dc800917850bc613a826f170a067c1bd8b89009a2d5c0a1813904ee0f545c9408f833e03441be808f06f62e242a68b8d009a09d4137827716ae050c5c28b9307c604e42ce88b2811f03441be854d033e0dec0268277011e2eec5db827504de2d740a18bab02721674178408f81a20df40cf82750a9a0dec026808f16ca09bc5ad859b16c20ccc2a7834716be0d8c53442f1914e028c3ec408f809a00241378143176604e41788363011d0bc63e980d9011f153c5de400985e2023c0ce801b009a0f8c03480a3014a1a1413781431146013c09c800901ee09a45d2437d833e0dec026827704ea09bc0a1837d04162f0c5d88bb916c60f561f180690146228a1bec04d02862e3c5ab8b93170a2e2409c836507c6228a0cfc277033d087e5c6859f1709067e08e8ca2820f2f0c2c88bbe81af035c5d9859f1781035e2cd8599175d034606881a1020e09d401b802f033e080c5ab8b891562035c13b8b9307c6328c034419f81a206840cf82771621067e06881a1020e00dc4aa8aff0ac2067a0d0c1a115fe080457d41a1841a080c5b4410792aa13040d481c701a209dc134826f020e2c145888b0315fe15740cf8c2308020ca41f08501161612a42ce867d09d1067e5888269160615740cf84c104ea2be41378b05160e00a41f184b10a220294020852d06522c4458384b115f20f8c17885050a1e144c587821f03420fb41fa840306fa0e4c58483ad073e0eac421437d87aa152c1be8b0b0a66132c37641a18a1e2c3c2828069075a2c242a58b0b0b36132c0d0410792aa130413a8277035203441018b9316ae124c2878b91020e0f841f1895a89271304296410784de03441018b8504d22e0c4aa827516ae2e4c07b855d033e0084260852d0a0a183c6118b8905e212c428880a506c6041c5c586090a96124c2658b8c8c1f071c1948501171a12a4265859d0cfa1392068c95517022c041038b6b09820344296850f174209dc5d1860f18462b2401b8401065214040e383e1173a09a413784a909962e545cb84e50aba167433ec6e30d6e15aa307c20716d609d45ac802104ee2e8c5cc83e308e601a405180a50d02183c134810701ee2e52068cb01040e2dac260827502d214b42878ba104ee2c041038b6b04ea2d640108ca317460344200826904de2e645ca8b9707c612c4288806901460292068cba31602081c5b5827519462d640058037005e2e6455983e300d2028c06880d9014a288c59c8b9b0cfa07cc379854b0d7e0df42998b9c92ab25644aa495b88022e22308c3e3005218424acc9590422082c5c04959971e080c5cf495596022c341028afe8bb32f8417743ff99260c3a1b0c69f0c420ffa13ec4370b0e0aec2ec405380a609f2016c02d02d101d603a845b06c1189e16c82a10c4e09821b5c0a30a4e0daa4a9c453099d24961a88ca691b7161461946a78b0a33a42d2464d8c9a) (q (ReplayFast.packedGroup 6 0x117c2b885770dbe1b7422b845b0b2a266c1d283e70df619ec07e86cd119a13ac0c3850b191e0bf44ca4033803a268401983f3134d00ce01485d3000500a64d2801d8066007401440918026005c09a8c988053007c06881fb09fe022400f80d1187e10dc0fd858509b20244079876719d214f42a285470a7e265c0148245000500a6437898b011201744ce80f906820dd44c88029109503e657085b915bd034606887670ded035602c831901660e9c06e8c43071103463b380d101e6024443780d50ffe20c42c28975003e1d9c26780f913160b4c27685ad080610b44ce8003049203ec46482e912d6048c14f81038bb2304a07dc2d302d617bc17583c3011103e62c28437065a16b206ac0d509321254048886f01e6161400f8003022213b429c898b099e07e407c808904a215542ad83cb0a5903e600f82a900ba03e42aa855b079607d207cc0f904f2038207cc0eb01ce2b9c5678231154503563b380d18aee247c38384ce812300cc00e803d8ece1b12011c58519d22ed200fc03d00060b0c00f8433004601b405b871d04a60126044847d01e609141df80c901221fec3ee80b3118d007e01e82b7007a012421d8003003e21cc2e8886e803f008c0448049003e00f4001842d086e104c201829b01a217444b5898b00ba035207bc2fd12fd035609182db048a176409f40d1934a25bc4c789a108be04ec1ce83a50756266c4908994809300f4011804901a2007a024cc3b12a60122068c03d00460224001824501a217444b781ad01aa14f44cd85390a6a1dac2c286f90bc2169427e8547131e0e945f140d5800617443b580d5007903463b380d101ab09cc35340d18ece14d429c86f904ca236a01ac035061d0296210803f82461af201ec03f007a008c32882c6806700cc00140418d660bba01ec003007a163c3418023011211f4079824500820a1c174808b15de02941298cb7089e08ac06487fb167e18d45a540a580820ba40458aef0046022423e80f3048a14f404a80b904a603243288091811211bc48d808715421fe43e740418046022423e80f3048a32b429e804101160b7c5778090812b266c2e789988123032412987fb169101062c785c5089e246c22d8cad0a7a022423e80f3048a1a0c099818f0306094c0c6800d180e0a6410c82670ff2072416b87f480470acc02086510045022e46585cf1199008e16080410536008c23780030b9e25bc43985810246109c577891b0456200c4c7899b00b2304c23c8319074e03ec30c83d7182a268419c82fb1901008e4b688710246022c4cf83d708360104011829b08de2bbc48d822b100226344cc8c1308f20c641d386130d6a21b42bf85c90a5e1bfc00f408b8ed201040118429109232cc2b986df0855017e2e7800280470b040118041057e0acc001805f01160baa047c479074e016407d408b8b9e0a6c0c4871d02b2101c209827302f62bbc4018249019e02ac2378489073a0edc2e78923001a263c439805900c2037456081230c021664620896880c301641b78c1280bf000c14d896d10e2048c2378aef1002092448d898d00b2304c30986190196180c2fc88cb03121c740ac8489080e05ec1ce8ac680830b0401fc003007b00cc018403b875200de177863b0df500ce2e885cf134500c64d285d3134d00be02c8c13049202cc1b7402980520e9462c402993160e844c4402588c211fa011c2c109f203ca010c71d1199007e4b280f3003b1744001401b82f2025419380c8801324b449485d112550016010800504162bec004800504162c1c00e80050416081458084c704d22b240e3827704ea082c00d81e303aa2a5c5828b0b16222be45818afd04fe167409c80f705610076002820b004200a2004c005041600840148021003a002400f84af000a082c13a8b0515f204e413b826916222c0c1f1856d01ee149c33640098012001410580210052008c54b81e7175e09dc5e0827504d22d840178ba6801300141058021004a0024014c26f15f5009613a8afa801300141058af9000a082c0108afb000a082c13b8b11000a082c58283e304d200a4004832f06660ca425780050416009454b8b09160607840768511010e0c1409b85270ad900be1f18029095e144418285270c2100260028023041609d413b826f15f22c440048b048047008400ec00504162bea004c59d005212bc00484d30116124437384e0800b00140178b88801300a4020400580120ca40108b691592071c00e8b85000a2ac40f381d9171a2df425384cd09ca1b8413b8269059218745c98b830aba072a002c01d170a00845b4800504ee2e4a00ec02104de2da2002c02116d22b240e380090652008c5be81db171a167427482750dc61b9c5ab860b0bea007409c8004804700845b48ac9038e0024194803f00462d5c00e813900c217c40188269170500c607b819a8047008413a8b68801300845b480231562009401881c703c607540ef8b8d16fa2e140178b8904ea00cc5c9859d16ae04e41348b8301ee0022019c037098e0c4c1f082cd04da2d5c5c1801d027203dc082819b0c1100be012802116d200c40f18b8d0046129c5588333003e09d413b8b57172600bc020403180462ac40108b6915922e24257801f00622e3425d81a915fe00cc13b836516ae2e4c01780a4806300845b4827500462ac40108b6915922e2400f84af16ae) (ReplayFast.packedGroup 6 0x1e220ccc72d026a0ea42af86d70c0e1d5c02b876f0166091a017c02f00521e520c6c73900b21eaa0c1c319074a0d4a0bac0290e2e31c401780290f2a1e2c230813503361e241d280d70e5a11e43d085b302ea1d040a9855f0d96032c1c28c610a5e0b4c418417580521e8401787950f16118409a819b0f120e9424f80150936004c30d81870ede07fc0e281750a4e000a0bac78b06320bd41f9846b0d922e241168b7e824b04a400a80130305035e0ba80d7005e00a409a801500261c5c09287410252060a092c79507520bd40a9812505c605bc56d878e82eb10ec01483db05ee187c3ba40d7805e00a406b813482db06b455240d78f42035c638878a81af0d443ca83a105ea2b6c3c78c7b025201e43a081990f1100be3288029005e1ff43a0402f805204d406b802e81cb0e7c0cc40d78f42054c39685b308d20194072871680cb04840b6402f805206743c54029805e10cc06b8065005204d40c6817501231614048417582a60b640c7811f033a0124398872f0e520d4418c839f01720e1c1838174831b1944017c0d700ca00bc014813505ea1cd40c683510f960ff439080790f4e0e7c0cc8adb0f75066623483d705fa105c36386910d520d9c2dc838c831b00a4017873501ae019409a87af18e21c84058843b02a60b641ed82f70b56187c3ad8777053a093c02040d7805e00a435687fd0e690196017874900521944393402f805e17443a680d70ba20b640a98065031a05bc08f8c7a831b0bd456d87be81af17440148738805f17440148739025231ea014c02f0ba2126c0148137002616140328199038a1de4091829f07e631d422f8acb009a02143d5897b02761c943ae84ff04a2035a017c0290ffa00bc1f987ba816f031c604402f826a00a43fe81990eee0a7c09187fd0b0a127c3b8801503fe04dc042802f0f4d021617a82f7086e13f448c811106920b04042402f85ea00bc390818718e21ebc17e8b8903e60072017c3a7005d019609a83a5073a24643d54049879a2462014c1350052174403287490b0a04dc21980910e7a022c39d82450552063408f846f00da02dc48d839d0e2601243a140658052174409a8065033e0e7448c87a7074e0e7c3908c710f5d067e01485d1026a01943f486250c061a8c31186170c42054c2d98137002a004c0d487af18e2031439081970162067c59d83c50f4d06a623c835108d21a741fd838701721dc2032c7e90c4a180c31186170c42054c2d98479086611bc03680b7073a07241a88065035107260e4819f033a246c3d141c9833a1c620d4c3fd07e601a2014c74d0fd2032c365815305b206a409b8135002a004c3e58421004a1ecc63880c50e4a02c4014402587420092014c7cb019e0ea41118029032e1ecc3d583c5167506a63a687e90c4a180c3118617026a10cc237806d016e0e74392819f12361eaa0cfc121016221320cec43315d5066e1e8891883330ba400a80130266186c06385e6831f161c0c641358f1a04d40cc87b4826b1e3409a87b70b9e1ee209ac46f031e1ccc3c68017002610cc2c28c990e3a02dc08f87810e8e04d438d87e90c46185c48d808b0f4a1d641548c12831f063c3c681998ba21ee20c7c6510f6906362198c988307031c420417988a6104209ccad108fd0186090806082332c9c58b8201163d00d601a8168820f0c6417e8351187a31241c34105823230aa045c5870576022a07dc52106f103e60c88cd481af0b040f7409581823302045c4330fed0226094884080c701642118121077a167c0384033953602345974021884a2b9200fc033000600746658095020a246c00f84890906101421a810701ae03e4010898d074e01640c4808b016201c40e882ed1971008600e80330006041448d85cf131e007c2418435020e0ab42448ccb012a01c40c488cc803f00740198003020a246c6658095073a0f4c1e380f901f6007c24080890b9e263c0318107055a01c401040d185d232b2044c033003a02240198003003a332c04a891b131a0c64212805901a20bec17e899f07e203f4117871d0115034602c84250066000c00e8ccb012a0c6419c868710da1b6c0c4808a803f00cc001801d199602541e380fb06a20f4c07c839d020a246c0be8c1d090e101c2098107003e269c4cf898d12ee0bf418c805907fa0ce40458687181221b40558cba803f00740be80fb0006007c2e782ad01a1041e001803310e2173c439410588de0072068c0d113420bf44c740fb800600cc4c985cf132903e600180331002173c40140f38d6a1aa4662407181620e9c18c812100e2304a06bcaef003903465d586a1061a12e406b40898ca221c2031c6510039018621280590779012605980608067000c00e84330e3a007421980b700da194400f85850b5a154427f80488063105c17e839f0632018a014c0b1083a21745fd40238dea045200ec0290066117c00e801f0ed6000c01885850222263c044856101a2200c1f483b10d961b3436b886d09d6181c28582fd132a03cc0118ce910e616b402c840301e2266c468896481e714bc29e899b0e022592044c585003e04444c7876b03f614742a28ce909fe197c439853d01120aa44cd8965048a03ca068c01d000600c400f876b01a2168c2c540f3874a2fca068c01d005200cc001803112f22594001801f0b0a2ed443985ad08061584088898f0ed6))))) (q (q (q (ReplayFast.packedGroup 6 0x1aba0facb1504122c720f7cbcf17ea08245f341e782a6334c13041e383c62f4c1008bf083c708144c2413586a204d203ac075180e06020edc4570b7e0e6a0e5c18702b216340b08c2f02d107261ab83708367006c5e88be9040e2ca20c9c5cf121505e62bd81c902f20b8417388e482f31aac46e4141828205e45e4820b163105e61098209164105065968bd3040e2fc2092cbef0b322fb2073c111086e3252061c005161a2e3c1038b76812f1bc44b88415083622da041c5b50b6e1b7c55d4047874a04ea022c40b0b91008e16f82d711d9007626a81b30449006e00d820d0422080c5e5401b80362c6c1008b24803708141078b12802b05dc17580e702ee011c1c88cb701ce094c2428047071e05dc0738391002a006c1e1801d034e247a00ac013002a030a00ec485008e0e3c00d8125003a020c0f6828f052205e200ec125003605dc0738047090a008c64e8481032e0ae421c842f03da011404b83b5032e164c1ff801d0396088a00ec59319be174c2e7801d10a22a0451b81db014604be0f98b22824b011c0bb80e7193a12140218125028205dc0738485193a011c021812508a60e3c30f4125832e0ee40404023890a011c1c7817701ce0e441ce801b0156078c2e182eb077e114c0cb82bd0c3e04bc21781250326008c5214193832627740fa89a28327064c36580cb09e21b520f1c17718a1064e2e886fb151d052620b8c1e824b23e4063c9130ba2245a041c289051605e2023c17701ce011c0f38196808f05dc24280470b7e07ba023c485008e100c2028c18808f05dc073801b0292064c0238125193a121410c8223044e020c1c985c3064a113c48f8023018e072e0e5807b03c5072e50b882911ee270c53081150aea072a063c3730616031a0e5cc931496072c52c402394be23e44e28a63105628642318022844f05dc242845703dd088e5208a4300f623ba10cc62f0c660d7c3ea41ff94ea1744538414980da065c15e82ea818f11d42cb4083881617041c9404781ce05dc092801b193a121411e82d30156079c0cb811303de113c22b85bf0b7a0e4c31782eb0916100c192804707f20ad40a4891f0106077465982950b2e09ac1ff801d19be07fc0fa85d11506214c48b80a3018d07d648981f5146907fe2e985cf150221440ed80a3166107d654880d7109d07be29e81d483cf332c242401b82ee151c00d845703a9078e2e688fa818f0ebc06380da83c329fc54085cf1495006e0bb80e70aa204942a3848500360e4c20481e108ba13dc12941e1890a151c2a88cc883bf240448185cf11dd076e0ed82fd19962a320edcccb14e507665268a4b0b9a293a0eaccb705d5046608c81d5179a080c5e341d5841a081c5f241a183421a3a0e9c9d7015e0f620e7c017031a0f0417c82f7002a004c061853d0735072e2b28cc4839315ec2d44145830a05120cdc4190b41024623480908063119401841998b1e1a0a0c7c35d0a6d049617c8124831b316c00b41759666005a0b9c2490486000a0b8c25115d1053e234836c80ab106c02a413588ca0caa092c395002d03ce59c862d1701035e0a98115019b0b9425540c78bfa180c06586d102e502461d18924811723ec042c8f50aca23e203fc0b905be05c2014c41907ae11e418c80f2802f005c014877b0b9e1e1a024c58102461ad200bc0c700521cfc00b80290ef5005e042807f005204d400b818f18ae047c395819d0092022c3bf877d0eda1d4418c839f084a02e4154805d0525005e0148773002e00a43b640178026126c0e28015018e033416e807f010a10cc01481350942005c05c826305d62d345a0827f035a2d3c3a882c50121021604280290f05031e042807f00521ff43c140b789a2157a042c0290ef617443c3407f80521e1203cc1ad047e2f52014c0c701ae174c05b807900fe00a4670407980f21ba405b407981ae02dc0638085029e2bcc5fe80790eee1d6c390824f024a189c3a4414f80fe173c3e5407f879e0bd400782f7002610c40a783cd00fd04be21c861e81af00a40cc812f016d031616c81530162010205bc0c7005204d400a80130336072457780b7018a19440e581750f7a003c009865101020bd40c687230e96035c1d38059024202c41e388390779063615685cf031902de00a801303121c7420380b6831b003c009865101020bd439287bf031a01c43a68189123a2ae417e87b281af0c643d887230e960e7c06b41cb8e6e173c39c41c980521ea406385cf0f5506a608e8ca8833f0b5c64f419b8052066401480c70ba633820cccc7d0f8901fe03f8344818f031c38b802918fa2bbc3ca41758852320a0a7c2f505ee053a063c085018e1e520a7c431079a0d0a063c0290f3604d4328846f0e5a246c3c483a7018e1e2c48e818900c61d02063c13508de246c3c483a70632194439687a10b66033c0078015002611a40a780d70e821c740c48407018e05ea06bc15301ad053e0a780650fc5035e090848c810b00a463e402f85d20d340998cd0805304d4007849f002a004c01480d702ea033c2c2802f07521cb43d084630abe1b5c30381990ede07fc06380b30cf61d040cd80dd047a021413e82e90102089a042c72d0336126c0098775038a02120cdc059033610dc3c4408589fe1cb4091855f0dae181c067800f00262b2c06e829b047a02143f6419b85ea0bdc02680590a06) (ReplayFast.packedGroup 6 0x1e7c2fe820381461a320cec46908aa0d9a032ca0f147a0194477403388de246c522842500b200ca0c6c3190d9103961a880e48067297417e846f1236022c07b8a57077e00ca06fc05901bd0006126871d0002101c3018af10cea0b4c1774001819e080c38e8189073a101c60480ab0c5a0002045c65105320674045818d10561f444168815064e1f7c0a9847b0b660abc410842508da0f1c384806907ae119c2b2822305fe311a111c2e5100906360ce808b04c6007c0458327031a173c40e87e50fd2054c16c86210cc60e2c405418d90a61f9c40f82ad0fd20b64065866f05de0904406408b833a0abc045818d111611b41e38aeb0e12080c20288550626223c44b83a703a21c143548891112a108c13d8467071a0bec1b9837508ae148411184490b75082e57b820b16890636045819d055e0f1c575818d1996080c202825b05160cac4568887074e02c40a981d1044617f42da810d0e0614ac102886504da13bc0ddc1bb052d0cae57584051996173c4578889074e02c40a982d906c2088c33185b110f2067c00f428b9142173c44f425b90b2173c42d41fd8b0a10cc67282730b5901c60598b4280c301c4555806081170c9c157819d078e2bac202825b00231c24665801f065a016419480110116284c06b89be8117018c195817313890046479808b11ca0e9c064828b11a62d4c55381f3092e00440fe8b44865b23bc5228a0f01ae26ea12dcaeb080a0f1c0ce8327055e064e665801f049a064c0628059065605342e78a2d01ae27520a6ca89029a28ba062c24d199603142e78a1f01ae272a062ca7514de288415680c48327007c1268ccb065a064c1d3832f0b9e23ac18088e10192066446b825b18c90cbe1d3824d199623b418088e30192066446c80b318c9064e0c9890c865b24042e78902865702c41d381d10bfa01da194ca6314ae018c47d4327878e080a18ac1b509cd0c4e5618403181a0ecc384846d06ae0abc64e859686030a7c09182d502050a3e52e8a4514ae041c5274091949a024452a404388ce0c02016c7e71222240c484890d0832028c07b400b82b2002c009802c8017056401680110016010c147406582a60192110c13704420a8c4fa4311920201643f2430f8b0231fa186c11b02d1098e13187d886170b5416d89b8860f01640b98acc81ef119407b430583e62b32181c901143e29a41fe8a6c860311a40fb42f98172295217bc75f03b107b625b852903d90b9e17383ab074228f217ac9bd19b2270a178c893054e27ca008c01110d50b9e520839f14a50a56493829485bf201440485d1101907b649384f70b85020604081ec859b08b416683b1074e0ae454385cf14a50b360ff8a3d075229020ffc1ff0ba6173c53942c994d629a42e78a3a83f307e42e142c583f2171a15ec861038a115c26b85c285772a0c53a8a8f020e2a2215cca8914aa174454242b18b0e0adc088428f81523022116c22d051d0a6e14889430522251c2e68944853306541e441bb8b6e247c55d81bb05d50a5e2018405052b136c377429382ee065a148c28d129a17444a8422d845a214c2e98850845b173c116428f905a20ac2e68828851b173c2e9894e850f27cc4e181ad12850a165258a5905fa290202bc28700ae0a120dcc53d03710a2e145850d015e02e4412428b8fbe23cc05988d2851322943a7889c850f20cc02e87ee850b01644a5427f8fae016c44e4231920e08c44874247946a091c4ee427d988a23c213dc8910aca225213ac2750fd60174410427580b2015c49d41db82660ba42c781da84bb07cc5be41af85fa2a02093c1af024e0a12112c521042d076e11281da80ff01fc05c825d0c49063e1dd818e84db14e429a853d002e128a134c1910ca5078e0f188268093109c0244267873e0da2084c185021101861d3806084c7173c3ed410595da09cc082417f82fe09e41f7425d8d46091212dc8d70166242a0dac27104e606d2020c0af0081093e1e58c1a848b0d44122424991760a7c506424783e6268a122c39f015904ee1d5813a83170a7c1548930820f105c1cf8106830311e42fd410b8a2a042a060c8670496007a03ac85b05522302025c12b056a0ba40ed818b030201d406080170095090e29e8c0484630bf4480410b8496042a117c0ab0465089e11389e705b626da116c5d1109d08ae1158249049a258a115c80b04822002113c2d705aa26ba112c2650531076e2c782e9052d06e60ed85c28307315c3624151986206320a5c0b9030601fa096c2b703f613b4279851b123e0542085c29d05dd02fe48f84ce80ef01641d380dc8097062c0a584030a2e0ae403b812b02c201cc085812d0372006414680bf0095088e0588319074e18a210cc063151d020e0418588842307e4267420f803e0264106c1f302f5082617480830699081e13781a0840b14a436c41f783ee2922101c46f03121222031c3a700c5000600080da83ef07dc482820314f211bc0c48c0f14fa173c53d41f783ee080c53c41f78f5a07dc53d8433040e1614577806d00d215143728204840f07dc3278a7a840b228c6658a7700e229941e6806c8407174453e41f78b9e29f20fac53d030e03041e083970732116420641ef889a114404e41e385ee0be41c98016829311940a441b383c607ba0bdc005171d006e00d81b2813307dc316809902f506ce0d981f50426)) (q (ReplayFast.packedGroup 6 0x96403085dd063a06c42f4865d061d01860918581011d017e05984790bfe191c2ef80db070208e202ac0d1069a08240cc852b08822c72028c001142e16cc29384690146270c0f98173042e190c32086050e16037c2dd8a410ac215946008a58808b173c2e68001045a285c47b803581ae270a019ca550ec2290a016c1f305ca0052010c2e50715005e0a980cd02b500560218b86802311c41fb40078a7a0114078400195de007c23780210022121c2098c0f02fa246c6658651011600542348001000e296c52a8a43112a20ac17e8059014625fa003c52700222eb41ce817d08de246c665800700d2208440a88250aca0bf407240078a4e00445d6839d08de303c0be891b19961944051800700c2005c03180c4802f021436988f4800f11bc008848708262eb41ce817d1236332c3288159001605a407e827104f2001c00b8059111e099c44840179532166c54e4007947a28fc1a8856500a10006234846f181e05f448d8ccb0ca200040b5847b0b9e03bc0a6806901ee2072000c52708d211bc2438413080e2eb41ce8c0f02fa246c66585cf000201a43f28835108a0bf40ac8c0906a2001c467400188de121c2098c0f02fa194405180010462240442c890b062225fa000c0a3175a0e742378c0f02fa19446148159001605a407e80010bb622cc09a88ac8003194444f89fb053e000200ac02100222eb41ce817d0ca200544168897014600ca00ac02100222eb41ce846f181e05f448d8ccb0ca2022c00a802d1996005c41b807f108d005e66580930162032200ac46f0022121c2038c0f02fa246c6658651011605646048099006a02ac0b48271002a214c45d8a7500b20aea00ac651002a333c3ed881f101a0ab40f98bea802b19440518055116a0a2c444887905fa04ba008cccb002e0abc00f805f002a0624665801708de246c328808b0a4e00443848429190a32cc640839d0ac20bec04182d300ca173c077814d103a039442240658a4e019440a882501cb16cc1a8819c80cb149c234836b0d221a5c3cf870b1292284a008c05f08f60054234818908de246c6658651011600441ce806501de043c0a68a5b14aa039450c414d814609340a6888707fa22b20a6c0df0bfa032c43687e90db628b2077c8350606290a032c5cf00c2031407780638b9e149c051806319562942030c4691042283c44585b300c9004602f847b002a11a4665865100220184087c069103a20ac07bc8450fb20f5c0a985b319621fa2030c08b0ca2332c237891b0312005400880610906101429380a3075a2cd46618b2f05fa22cc0c98a5a80c320d41818060802311bc241840500be00540c4891b199619442e78061018a0044077c069102a039441240c59102223c072889080c30cb4410405f802a0624665805f0e123214640839d0ac20bec00f84690a4e031434b870b0b76018440c40c58a4e11a41b5836706a21f82030c5bb0b9e16cc472405f8ca211bc48d8189002a077c665806100be232a030c0610fca2164485890f01460c4421280f680c3173c3ef88f500c223ca00ac1650312332c00b846f12361944045801f002a1c2421481b5196603bc1ce808305a6053406280c9021e088c03f414d90b623ec3f38903122e0ab40518c10802b007c0c4846f1236332c328808b002a0e7401680c5019202c4087c82d0652225a058c07f0db602c4621820280ff207c0a9807f1019031641b8a4501270314450402d90b61f9c481891700b200b200ac18908de246c66586510116120c202841301260634064801500d2086445a401586320d440ca846505fa00540368367036e14bc34886950d3613742e4855b03a231742d7867905a608f4429882d197a0bba064ca57115e211c02c814c802b148406485590b92154c00a810f03a62d42064c01f0192074c2fb820a832b0eb41cf8846831b11bc24184050312246c3288837148a064c450409388de120c20281891236194442d88fb03261f9a036c2fd08ca0632030c0a304cd010e2fb82c48043022c0108bad00860f4c2378c0f04be19440308823062628ea030c0610b9e09ec41e4061907e0bfc535404395de11bc2438407181e097c328808b02fa07dc0218061104628ec4468003142223c452680591852002c04c856513da26f415381f3159e09cc56c406188de303c328806100da007c2e7883d120e229c1268c29060227fa036c25f0ca220bc47e801f1132015453440618ca2289c4738817110625cc02ac2ad0001010e527883f121228a400f88a914d630a41268301140100860ca829901160b243288327086607f4036839d00421c64132402181160cac01080031422035c4de402181160cac0fe843300421cc41324021862a022c02181f7082e0f5c0fe84dd0b0a10cc23d812100b2018419781530b660b643f486210c46198c34e8c5d0c2e0b3c16882f3067a0cfc01080550a0e024c18d80ff06a90cbe0fe843301161dfc132432b83fa10cc04587b304c90c9e1898823107a173c41f43138ca20c4c4468a4d00c6332c52343138ca20bfc13dc27b0b9e289c06b89d085ff2a0c5278a290bae22a2164c08b0312242447887450b9e241c157c43303fa09962c5851b04e6099419d429981160a640fe806d09fa1e8c2a24299811611bc48d82c884f7000c2e7899284c7251c15189f684b70d4418c839f0d6a1a441b342238162) (q (ReplayFast.packedGroup 6 0x23ec416807b143600cc44b89c703e60b940b980af022a00b462882eb0916014615a8c24806723ec50d8153138e07cc0ad82e502e602bc0168621066e3144331852f0b8616c4167402584862912008c00100220094049806300a2022401981290132044c6148159004a0044000809b0b1a03e41ef8c8f012a06fc2e88cdf052207fc0f082b91412091c0d68079073e02860748bdc8137018c0288033004a0044000822b0252026404481131852174466f8a09048e019464d82bf028e17cc2018096804f12b4013409799be083c5c0854f0a862e2c2e18c1705990146012801100020144049c5d114690146028802500c600cc61480110002174466f8045141222dc1238241053e02465c08b8504a20b1a028c063006630a40128011000217441168045141222dc126824713ba089c002820d053e2e041778b8504a6153c33881e9171618fc55880d9042d009603180110f3601440128129194a04240448095149a02ac52a852701210096000801114be225421080630066286402889c50f3601140fa803514aa00940ec4091800207641a88a5f074228642d984631486091434f86930c1a0d9c04885ba81170a6c16381bf044206b45eb402586a20e840f9820d004a2e2c36583d10a9e15044368a43170204c405640518022018c02880890c5a02ac01980010116297a032c0650535023e0f985270146085c31e86430cc21a641c584470fe5022e41589c502e628640f9820d01e6094c2a78c9b17160ec452140518002004452f882b112a286403181590f3600cc0288475138a01140f98173000e08345c08a550a9e0ea45c5406380c617440088a190b6623e4031846308ee00cc045882b011e27d417181e703e62712047c5b302a627140cc81f3002e0b941c58a95112a19a4335844b184e14641a784030dd6165417c408b8022022a031c0010022018c489408585d6010e0d6804301062f6424a81c080ff06640a18be500ef019c03780e3184205740f7816880c700040088a3514be0b642d9803300c6282412381e680c7000451a815314be0b642d9824713ba0664167824101ae001410686670cc62e04116854d0c8219c41288b8d042a0bbc0e6829a809f14ec102403380fe061c0c28011000208b401985d1049a22dc51a87c10f8616cc0318a0905aa0a7c091830105de07fc33786710ce61914330863f09d6185c03b8a7f02fe0f143b0809715160ae401f813d027e119c07f8291020201340278501048e27741a382cf01660bec0ab823304720e342f281b10a62159a03bc0010a4e028c123821680c7000451a8ce305d2076c104802f01a218b466f8c07048e0b5c0d38be70a860502019c00100fe061c1168ce302ce058c0c2801114be1e5c3cc8a19112a118c210808f13ea014401986cb0d9e1b5c322866110da185c30380a5128a02144e281f302e6001c1c582cb14aa111c0ab815504b20ea40598077070e04e40d180dd0466290c18b831d063e02842978531009a06ac1e2850100c61c3a042c2e1138900ce2af83e9075200ca028c011143216cc0008a5f03b20ebc66386cd0d2618341b5808500a2024617d82f70ac206a452d408f8002297c0ed802f01a206ac055852f19be14f40f9817314aa08dc1d480b70c9501fe03f819100220004116808f0ba2031c51a80d719bd023e47c8a190117035c4e2408594be076404883af014612d41a7814e80ff0044000807f0ba2031c45b8a35002e337a03fc01111f2286444a8017138901964c0825300f1017e40a89b3141e05cc0578ccc80ab11cc08240458bee026420781f880630c3400c402989ea31a44e08a5103e605cc1d480b306fe28fc1e2837706ea04341a7835901360c240d18927168a14bc14985ca802300042e785cd19c6004401480f9008a0a6c4e1805511ee05640fa8109194a255c5298a4b1482296426f803080ab00040228113142e16cc0a982e507161994330865b0e0a0a9402889f314960ad413440298b9a173c014403582b211d464781cb023602a405d824f06b6070c04e40298002224c0678a170f221e4c01a88f702b2186c0c381f513e60bc44e18a530246015452c856508ce00a42d38c91149501560c38159023a2b8a014c46905c2048c2c085b307ae159401485a700a21c1438686570302086c093830f02ae034c01540358002224c00b89c28023000411685cd0b9e285c0088045006a23dc0c281290112026405589c3041a07cc0b98b9301e609cc2a6821e806b00042e785cd0069014629384690b7501162b08565190e2962008c001045a17342e78a1719c6224c022815900a2292c23a89c302e6001c52980b30022296423380548023000408e817f00222904104805900ee27cc61c802a80ab173c00085cd138605cc0f98a4b08ea224c21385b30f221e4c1eb856500aa027c02f89f305e2048c03085a7148203fc1e2806509d618341c68c770b75019617081230b020f5c0598479084e1bf430a86470cb2177c0cd802b047208cc1418317063a1374026852f0a6206ac12c805300c70d2c252829680bf03441a682090a5e115c29580d506f20c2452040558b9e00042e689c302e607cc52588930f2201544f982f100bd001e29e8007088603c4191862d05260c942da82050419017e09185650b4e0404170858107ae07cc213847900be18fc33184eb042e0b2c1c685250a46) (ReplayFast.packedGroup 6 0x16456b8ad50a4a138a009c001001a004427f8a5e801b003400a82c109ce161450a8a1b1102105422f84ff07ba04442b085710aee09dc507826d099e113c2d88457042200a412888150762157c36684eb0c1a0e340a485bb05f603ec508400d802a161400683dd0ae215dc13682eb0b91003600f80150582139c2c2800d112e1cb444885b309fe0f7408888c50b161a2c2b085710aee09dc445887505a609b40f98211052e06ac014823d04a21f441d8808f111a03c444780b30466191c32586630bda0e2c2238b2a801b007c00a82c109ce16141ee85610ae215dc13c826b04ee057c27f8111192e09b426782110b6e009400780bf052e00ac0de8a45138e07cc006825103ba20b400c83b100b2153c569400d938e007c0f8801b0a5a0074114882d001a295c0b98070801f004c24d800f02ea0714040402b88be133c2db84570b62113c10884ff192e108400f80bf052e06f4014825103ba0064290854f0a5a16ec38686b10349006622f84cf08ae113c2c285c9022210840ac81e3073a00ac0f9817b08fe05dc366809d09d600641c682fb007100ae22f842100020b7c4dd83e90d9a13ac1c6814905f60de44de402988be007c2ad801b073a14842dd870d09a21bea012c5850b920b4c26785b1089e084427f8111192e007c0008a5d0f1e28fc4e08463052e07cc012823d04a2077403483e90762016404786cb0dae2b4c55881f710da181c2a78028804b118c00f855b00360e7429085bb016e1c3200ac007003d00462c98025003d001e01280111472001c00a89e103e6298c120861b141a061c2c687cd00022a440fa8045006a2a2454183a1005603e40448951037e06b405080788057298c1248090802b00940088a39122e27840f98a6304820b6400387cd0056044c0c8801505d602f415a8199028601dc5c0402b947227840f98a630482245c16c815311761fa443486210c4a092415486630c9206644a8819f04a216c45f381d50d1214bc54480b9047100761e5855b03da1562003c025002228e40008a6310a609340038113003a04a40c280890132278461480ab03e628340798065028a01f42018405012d0076008802514c6214c1268a39122e054c16c89e103e602bc08a83370c4214bc331819f0b62314a003c025002228e453188530056278416b81f302b222ec126800115221f3400e8249141a0bbc180867703fe13446638a8308ea001c0bf8a8900762a3a00ec033003a191c12a8c62805722ec5318853000228e448b81970fd2054c31086250cc619244f0802d033e08742d8852f03a9009601285d3005500fe1258241125900ae01f802b004a004400087cb13be03e41208a37129e0b5c0f980410252012c0448109194a025450580ab150229cc54381ad04661934122404181f2253c15589df146e0b5c3e5804105d6010c50540418322044c05e82b500fd00fe01285d30022000445c802500560ab44ef8241146e0b5c43489150c36061c0f98045012100ae01285d30022009408b802b000221444ef8a3703e600fc48a8129030a022404c8c2900aa282c1508001151a282c4ef8a3703e6044c3e58065057e01cc645880717ca29cc0f581250bc601ac0d78bea807f000451b82d70c4e02bc08a8a0b0b1e04ac028403385d204cc0ed85e7035608ba015c025006600440008ce30ba608b466f88b9146e093416b81f3084e0ab4177866f0ce219cc33a86450cae198431f86170c060b2c12a801d14160c0401f813d00560c3c12b825903fe0a3407e804d035606c42808041150e14f40c783bb06420d1c2a984bf052901060008a3703e60b5c12680b3047214bc2988041073a036411285528083093400087c90f8e056410180db1502027c23a83c502d2014c2a984a50386020c0bb8b44803b076c068802f003a02d2019c025002200042e9822d117228dc48a824d13be32bc156815300810096008800114c21e840198159004a061c0248113025202246468109194a255c04a80ab128e293c5228a5d1896295a024c0110066009430d89f7112e0a9c50d89c703e616340c38001008a022c1288187040e2e12012c03302b2004450d8001004a044c0c28129011230a40228055138e27dc0f98065057e322c40385f3009214f42e1844f02d1012602680ab191e0a3a012c001002220b401981591436298420f87a1112e271c0f9817300c627dc15381230092295c0128a4f08ea001a012c461075e019c4bd80ab00490126008800114c200cc4168897138e286c20f81f302e6018c4fb82e102460a9c1d480b300ce293c0378049148a018421e897a8093048c153800114c211dc3d0817f078a140452e83d708be1bec56586cb009a19140248347046608e418b8309035614bc14b834a80df20b44e380b3112e27dc1538173128e0b1c12986c317e60f14522406788c2028c09c4063800229840ed802f01a206ac055852f0a7a08dc52b864b075213442f6848e8067004450d87a10002298447d807b0066018c0898c8d128e271c0f982e500ce02144fb406782261e8405e8c27056a30b40cc843902860134033806f1842057407a80e102d21a240f780ab051d018e50d88fb02a60004530807b112e271c0f9815b05ca00b4310862518a20bac33186a30c920b3c22285b10d12170c52b852f01722cac19b823b148a08fc0d58171128d00ce008800114c2)))) (q (q (ReplayFast.packedGroup 6 0x161416083dd0222158451083310a15004e160825117c9001e00180150ba2007c356801310f20904006887f07e622d400385850032219c00e829d114200dc1d883a50fb607d44574019800600542e8801f0d5a004c43c824103e60fcc45a845f0e720034003858505820f7427f81110d16325c46285710aee09e413588a1080e09b414b80bf02be133c0d581bd089e009c3ed83e90d96191411980ab016606e44574013800600541f986ad005200342e8801f000e1614009801903e600bc00e8031140e27f449982a9006e0ec41d2881303ea2812018c01f03e61084091829f05de19cc30b813d027e03f4018818704a610fc58e803701b220dc02e87f0806307cc1068b810a860384267402f8032000c00a85d1001a00a435683f30b0a00440e382c107ba13fc0888c970ae215dc13c826b04ee003c203826d052e057c26780bf0356113c26481bd004a0a7c50389fd08be009c40983e90d96191411980ab01660af4502402782b2061c0b08030804b2fb45b38027178d00662108003002a174400683f30b0a276c4d8845f02460a7c17780370ce219cc2758617027e006400e892d00ba273200cc58505820f740888561139a0cc41c64013800600542e8801f00520bb401f811705820f740c38b8504ee08045b7400d856e02d4012826b07b9001e18582d71361001627f80128007001400180070d5a073c3624005801a000400c800514c2224c50b8025138623dc00b8002800b00642c7800d08ee000c00382b707e6044401281cf025a15842b88577000a225c42f88811122215443a888b08c616cc2c5851b04da0f5c20a8153003607cc11f82e5196e0a5c33286670cd2198422781ab0b5e192426886b90e0a0e340a48233046a0fa41c185bb05f622343e8888f0a420722002c003000e00640068025039e04b42bb85710b1e0adc08883f3000a24d450a8a0f11ca23142c5826d00ba0b4c2018cb7017e115c01786fb073a0e9429d8a12805f26cc36586d70196181c3ce805f0172165450940058032000c003800d004a073c09685770ae2001447d89c704da054c0f9815b05ca32dc31085b119b500162108025039e04b42bb85710b1e0adc08883f3000600140908153002e27044dd88c504da0b4c65b80bf02de115c1ce83a50a7626fa002c5b308c600940e7812d0aee15c42b081990b1e0adc08883f3000622f447a88d311de23142c5851b04da07cc11f82d3196e0a5c22b81ab000a191c36682330df6155c05583a511e21a94479400591ea0004275860d071a16ec13e8521000a130c0cb402583b60344603802e803300340008019004a27cc01c88f70006285c17182eb13860a1c0148033106100e60008025142e00040128893001a250c00c858507e6007452089c300ba00e404380030052094c01d40398002250c520805d050e270c3ca858d0042000c01481bf050a07cc562802b811a2f6a012c019001a0094015887b11022154171885f00060bac43a8029106200d60d6803383e630ec5ec402b80320094440800d10be225c0018585003a222c43a802900561f44043825300b600ea015c003110221d40f9885f047e21ec0d6872d0b1a07d401081bf111e22345ea83a50a4e00e2012c0190b0a0034012801d197e115c2da802b143623944f189350ef6283c2318121054601744bd8acb027620541ce83a51422284c02784c28057003400c8585004a0074210803304c6251c4fb88fb148a048c0154033804a000c01988dd002e26aa019c0190b0a00340128cbf0b6a115c00e800300660a8c020817505d620c429c853d008600d447780171375010e10284c28083000413a8197010e2adc13880e0806b118c09d8047148d00ce45e8017125100ae62f8260804b000c00c83f30b0a003400e8029004a098c4a389f71436297452289c70246117c02e81ad03e625ec416858d03ea06fc52b8079158a0e940768bdc804b00640068585003a108400183f308c6009450a89e3126a1dec5078123054601744bd881503ea00845098033142100962318019001a00a42c2801d0842000c1f984770022009401a89f113d626ac02e81f3008200ac40740418eea118c00181f5004227bc4f68033874a00ca01ac011001a11dc00c83f30842161400e802908c60094001800102460a8c01a8275010e094c01d89bb12f60b7a01dc23f060900d6001800102ea16340fa8187037e008401a8a3b1376149c17381ad03e601e401ccbdf0a9e2f7201ac4630842017401a81ad04b900d64e082f5137e26f4019c31906a20bf4016c52718da0d9a012c5b300062504497893b1252048c01281f30fd600ae0438253060d00a62fb8210804b0f5c49487530eaa1d5c001800103ea008461a893f127a0c641a882fd0a4e06dc0ce825b00da12a42b185830a62029a010c1870069007627e80e68037054c010400d801a006c00c801d00270acc1ee8c970ae215dc0e78012803b006400d800d0566075c05a401b89fe00660038002802709b40dd84ce801b0004006801114be0b04009856f148216142d681fb04ee15dc2b885610d16224c2738a590836298423383d713e6048c3ca81c7142e270c2d982e1003e07cc13685d5099e084405f82970e2216dc264851f03ca0064290852d0b7603c4382870d14a61984358898305960f941408101178e33745f64019838e155412881dd1052) (ReplayFast.packedGroup 5 0x15c42bb889d02a6119c4b3801b04da199433484cf0b5e1464227845702920e3446188a505f631ac3eb4023800a1614000817905d620c461d8023058614745da82770a8e14fc0d9402390c621f40b68876802f00f4437400f800a000409b81cf005231bc00782b7025a0ac42b8857704f2007c00b82a9006e23fc46a826d00ba07cc2678acf17ca113c22d808701d605a200bc8bf002e24aa007c00118de062c00f817905d621a441888df117e00d446a4005839e0012005c01507e61614003800300021ab4006802900160074007887710de218c0f9802304a6021c13f803a80470004431887710fa06b443787350b1a00840df8289114a2f6c2938cc317bd003e00686ad0b0a00740008c6f0052007c0078253010e008c0f980571599008e0008809005e26b2008c2fd073e0c641a8802c801f00342c681bf03ea05d40c38585003a00a41f980010042003c2c58407198202ac00881f3041a2e042a1889b0a9a0a5a008c92b13b227244e989cf00ba041a007c18704de09c406180e10342150c267400b8002000c0038015001a00a4356858500220b041ee84ff0012044464b857104f209ac13b800f04da020c05f8407052e057c26784c9037a113c013800b10ee21bc44e824103e6038400087d710ee0a4c15e88ab01660e9c59e8af5168a2d0c109854f168d002e267844f0b0a044427f81c70052000400f8023004a26b440889f903e60164018817700162ac2018c9ad057a280c0598a9f03ba2d0a012c001053e00940f98809005f0c044e44023847a0bb408c4009858215dc27d4007800600542c283f3000e174400f8009146623b43c38005082a1b1449c888904960aa4090802305de19cc30b802f027d008e01189b88013000c00a80070ba20fcc01882d902a6002401c86c518f6047c019403982a60b6400f85850e7222d4002841510ce030401c887f056e0ac42c588c510f22284201840703e6052c45781b901563094278403985b2042c31b40098006005400385d1003e00c401b83f305b2054c0908033000a1fa43108663000200e409680090ae215dc0cf826d0b62133a01cc1530b0a32fc2d8819f125900de16c824b055221a2019c1510f7d00c60018015000e174400f83f30b0a0004488874d082a001436280751182216c1258031056e0ac40cc88d9120607cc02e8b8517ca3134567403190b6230403a88e3003a0b54091890300330bbc02e8638800b1614160800507ba13fc65f8577192e020c2df81ba800f00541f9858500061ab400685d1003e001c4448a33137227a421082db0482048c14f82ef006e19c433984eb0c2e04fc00c8939005f007402e8a208033)) (q (ReplayFast.packedGroup 3 0xc045394009802a161400380030002002c00783f30f0628c436288850836002400288e9126e048412582a9002e0ac46578010802f00044428937055204844f2801d05ba004600c8a1c801300041f98a310f061b14442841b001e161400689b513ca090416d8123053e002449b801d143a017400b846700021e0c0fa802114560044512400980021e0c3628885001a279414f8123136a0b6c00782410b0a0b041ee84ff001204442c5857104f209ac50e840704da057c26780bf052e113c0de8027002f040c40d400f800225d2005c015000e000c00083f30016003c00b81cf0052008c0c1812d0562215c45888770ac2) (q (ReplayFast.packedGroup 2 0x1b1445c8003146e007c0028915006e253a005c001000e002450580150f961b1445c800307e62a3451b801f0b0a00a44ef824103e6002c4a7801d035a29cc02e830110a2163401081bf15022b1417e802a8017002400080070006007c51b89df03e6090400a80290f961b1445c829f0b0a0b04009811110a2) (ReplayFast.packedGroup 0 0x150002003400540018002001c00480150f96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19738 : (runProg 6 (evenMask 217) (s19738,get4 s19738 0) p19738).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  intro h16 h64 h70 h78 h81 h87 h90 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19738 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4810 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1096,(R Z5685 u126 126),Z1096,Z1096⟩,(R u43 Z2225 43),Z3394⟩,⟨⟨Z189,(R (R Z5002 u93 93) u96 96),Z189,Z189⟩,⟨Z1364,(R Z5830 u126 126),Z1364,Z1364⟩,Z2479,Z3637⟩,⟨⟨Z474,Z5282,Z474,Z474⟩,⟨Z1754,(R (R Z6920 u16 16) u70 70),Z1754,Z1754⟩,(R u120 Z2673 120),Z3866⟩,⟨⟨(R Z775 u111 111),(R (R Z5467 u86 86) u96 96),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z2002,(R Z7320 u16 16),Z2002,Z2002⟩,(R u43 Z3009 43),(R Z4528 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4859 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1153,(R (R Z5723 u93 93) u126 126),Z1153,Z1153⟩,(R u43 Z2249 43),Z3462⟩,⟨⟨Z259,(R Z5027 u126 126),Z259,Z259⟩,⟨Z1420,Z6736,Z1420,Z1420⟩,(R u113 Z2518 113),Z3683⟩,⟨⟨(R u43 Z519 43),(R Z5321 u86 86),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u107 Z1815 107),(R Z6963 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2734,Z4032⟩,⟨⟨Z906,(R (R Z5497 u86 86) u126 126),Z906,Z906⟩,⟨Z2051,(R Z7340 u16 16),Z2051,Z2051⟩,Z3076,(R (R Z4584 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4883,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1203,(R Z5756 u96 96),Z1203,Z1203⟩,(R u45 Z2301 45),Z3531⟩,⟨⟨Z335,(R Z5206 u126 126),Z335,Z335⟩,⟨(R u90 Z1454 90),(R Z6777 u16 16),(R u90 Z1454 90),(R u90 Z1454 90)⟩,(R u113 Z2555 113),Z3733⟩,⟨⟨Z609,(R Z5376 u96 96),Z609,Z609⟩,⟨Z1879,Z7087,Z1879,Z1879⟩,(R u120 Z2869 120),(R Z4216 u96 96)⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z5545 u87 87) u96 96),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u120 Z2085 120),(R Z7390 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u127 Z3255 127),Z4697⟩⟩,⟨⟨⟨Z165,Z4946,Z165,Z165⟩,⟨(R u90 Z1284 90),(R (R Z5781 u96 96) u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u45 Z2331 45),Z3589⟩,⟨⟨Z384,Z5255,Z384,Z384⟩,⟨Z1583,Z6827,Z1583,Z1583⟩,(R Z2649 u56 56),Z3793⟩,⟨⟨(R u109 Z659 109),(R (R Z5426 u86 86) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1943,(R Z7183 u16 16),Z1943,Z1943⟩,Z2946,(R (R Z4329 u86 86) u96 96)⟩,⟨⟨Z1027,(R (R Z5584 u87 87) u126 126),Z1027,Z1027⟩,⟨Z2155,Z7504,Z2155,Z2155⟩,Z3322,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4821 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1102,Z5699,Z1102,Z1102⟩,(R u107 Z2232 107),Z3412⟩,⟨⟨Z193,(R (R Z5010 u93 93) u126 126),Z193,Z193⟩,⟨Z1392,(R Z5850 u126 126),Z1392,Z1392⟩,(R (R Z2485 u111 111) u128 128),Z3653⟩,⟨⟨(R u78 Z486 78),(R Z5290 u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1769,(R (R Z6926 u16 16) u70 70),Z1769,Z1769⟩,(R u49 Z2694 49),Z3875⟩,⟨⟨(R u78 Z807 78),(R Z5473 u86 86),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z2020,(R Z7325 u16 16),Z2020,Z2020⟩,(R u127 (R u107 Z3037 107) 127),(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4863 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1158,(R (R Z5730 u93 93) u126 126),Z1158,Z1158⟩,(R u107 Z2269 107),Z3467⟩,⟨⟨(R Z273 u14 14),(R Z5034 u126 126),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1430,(R Z6748 u16 16),Z1430,Z1430⟩,(R u49 Z2524 49),Z3707⟩,⟨⟨(R u107 Z545 107),(R (R Z5330 u87 87) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1837,(R Z6978 u70 70),Z1837,Z1837⟩,(R u120 Z2763 120),(R Z4068 u87 87)⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R (R Z5521 u87 87) u93 93),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z2058,(R Z7349 u16 16),Z2058,Z2058⟩,(R Z3101 u128 128),Z4612⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4889,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1209,(R Z5762 u96 96),Z1209,Z1209⟩,(R u45 Z2311 45),Z3540⟩,⟨⟨(R Z350 u87 87),(R Z5217 u86 86),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1477,Z6798,Z1477,Z1477⟩,Z2575,Z3756⟩,⟨⟨Z615,Z5384,Z615,Z615⟩,⟨Z1887,Z7110,Z1887,Z1887⟩,(R u120 Z2876 120),Z4236⟩,⟨⟨Z992,(R Z5554 u87 87),Z992,Z992⟩,⟨Z2090,Z7415,Z2090,Z2090⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128),(R Z4703 u126 126)⟩⟩,⟨⟨⟨Z173,(R (R Z4952 u86 86) u87 87),Z173,Z173⟩,⟨(R u94 (R u90 Z1338 90) 94),Z5793,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,(R u45 Z2337 45),Z3595⟩,⟨⟨Z389,(R Z5263 u93 93),Z389,Z389⟩,⟨(R u127 Z1617 127),Z6857,(R u127 Z1617 127),(R u127 Z1617 127)⟩,(R Z2653 u56 56),Z3800⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z5447 u86 86),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1965,(R Z7294 u16 16),Z1965,Z1965⟩,(R Z2968 u26 26),(R Z4360 u86 86)⟩,⟨⟨Z1032,(R (R Z5661 u93 93) u126 126),Z1032,Z1032⟩,⟨Z2178,Z7574,Z2178,Z2178⟩,Z3327,(R Z4784 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4844,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1111,(R (R Z5709 u93 93) u96 96),Z1111,Z1111⟩,(R (R u107 Z2241 107) u111 111),Z3418⟩,⟨⟨(R u1 Z206 1),(R Z5015 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1404,(R Z5866 u126 126),Z1404,Z1404⟩,(R u49 Z2496 49),Z3671⟩,⟨⟨(R u78 Z496 78),(R Z5301 u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1780,(R (R Z6930 u16 16) u70 70),Z1780,Z1780⟩,(R u113 Z2712 113),Z3889⟩,⟨⟨(R u78 Z814 78),(R Z5483 u86 86),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z2032,(R Z7329 u16 16),Z2032,Z2032⟩,(R u107 Z3045 107),(R Z4569 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4870,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1164,(R Z5738 u93 93),Z1164,Z1164⟩,(R u107 Z2273 107),Z3496⟩,⟨⟨Z309,Z5042,Z309,Z309⟩,⟨(R Z1437 u26 26),(R Z6766 u16 16),(R Z1437 u26 26),(R Z1437 u26 26)⟩,(R u49 Z2530 49),Z3713⟩,⟨⟨(R u107 Z556 107),Z5358,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1850,(R Z7017 u70 70),Z1850,Z1850⟩,Z2803,Z4092⟩,⟨⟨Z954,(R (R Z5530 u87 87) u126 126),Z954,Z954⟩,⟨Z2067,(R Z7358 u16 16),Z2067,Z2067⟩,Z3105,Z4640⟩⟩,⟨⟨⟨Z150,(R Z4896 u126 126),Z150,Z150⟩,⟨(R u120 Z1246 120),(R Z5768 u96 96),(R u120 Z1246 120),(R u120 Z1246 120)⟩,(R u109 Z2317 109),Z3555⟩,⟨⟨Z354,(R (R Z5224 u87 87) u93 93),Z354,Z354⟩,⟨Z1492,Z6810,Z1492,Z1492⟩,(R u113 Z2602 113),Z3761⟩,⟨⟨(R u45 Z633 45),(R Z5415 u126 126),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u45 Z1892 45),Z7152,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u120 Z2885 120),(R Z4272 u93 93)⟩,⟨⟨Z1007,(R Z5563 u87 87),Z1007,Z1007⟩,⟨(R u120 Z2094 120),Z7430,(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R u64 Z3280 64),(R Z4741 u96 96)⟩⟩,⟨⟨⟨Z179,(R Z4963 u86 86),Z179,Z179⟩,⟨(R u94 (R u90 Z1345 90) 94),Z5808,(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,(R u109 Z2360 109),Z3615⟩,⟨⟨(R Z402 u70 70),(R Z5269 u96 96),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6871,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2662,Z3830⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5454 u86 86) u93 93) u96 96),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1990,(R Z7300 u16 16),Z1990,Z1990⟩,(R u90 Z2976 90),(R Z4404 u87 87)⟩,⟨⟨Z1041,(R Z5666 u96 96),Z1041,Z1041⟩,⟨Z2203,Z7608,Z2203,Z2203⟩,Z3351,(R Z4797 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4853 u93 93),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1149,(R (R Z5714 u93 93) u96 96),Z1149,Z1149⟩,(R u43 Z2245 43),Z3436⟩,⟨⟨(R u65 Z237 65),Z5021,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1412,(R Z6721 u70 70),Z1412,Z1412⟩,(R u113 Z2511 113),Z3677⟩,⟨⟨(R u90 Z501 90),(R (R Z5313 u86 86) u87 87),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u43 Z1789 43),(R Z6938 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2719 113),Z4020⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5491 u86 86),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z2047 u111 111),(R Z7336 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u64 Z3063 64),(R Z4579 u96 96)⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4877,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1172,(R (R Z5750 u93 93) u126 126),Z1172,Z1172⟩,(R u107 Z2277 107),Z3519⟩,⟨⟨Z320,(R Z5049 u126 126),Z320,Z320⟩,⟨Z1447,(R Z6772 u16 16),Z1447,Z1447⟩,(R u113 Z2551 113),Z3719⟩,⟨⟨Z579,(R (R Z5371 u93 93) u126 126),Z579,Z579⟩,⟨Z1859,(R Z7056 u16 16),Z1859,Z1859⟩,(R u127 (R u120 Z2818 120) 127),(R Z4116 u126 126)⟩,⟨⟨Z970,(R (R (R Z5540 u87 87) u93 93) u126 126),Z970,Z970⟩,⟨Z2080,(R Z7379 u16 16),Z2080,Z2080⟩,(R u64 Z3169 64),(R Z4668 u126 126)⟩⟩,⟨⟨⟨Z159,Z4934,Z159,Z159⟩,⟨Z1267,(R Z5774 u96 96),Z1267,Z1267⟩,(R u109 Z2326 109),Z3574⟩,⟨⟨Z366,(R (R Z5233 u87 87) u126 126),Z366,Z366⟩,⟨Z1575,Z6816,Z1575,Z1575⟩,(R u113 Z2617 113),Z3765⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z5422 u86 86) u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u109 Z1924 109),(R Z7176 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R u120 Z2890 120) u128 128),Z4288⟩,⟨⟨Z1018,(R Z5572 u87 87),Z1018,Z1018⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7493,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3318,Z4748⟩⟩,⟨⟨⟨Z185,(R (R Z4977 u87 87) u126 126),Z185,Z185⟩,⟨(R u94 (R u90 Z1352 90) 94),Z5823,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3619⟩,⟨⟨(R u65 Z437 65),(R Z5274 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6901 u16 16) u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2668,Z3848⟩,⟨⟨Z764,(R (R (R Z5462 u86 86) u93 93) u126 126),Z764,Z764⟩,⟨(R Z1994 u70 70),(R Z7304 u16 16),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R u90 Z2988 90),(R Z4508 u126 126)⟩,⟨⟨(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),Z5675,(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93)⟩,(R u43 Z2214 43),Z3375,(R Z4804 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4811 u86 86) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1098,Z5688,Z1098,Z1098⟩,(R u107 Z2228 107),Z3395⟩,⟨⟨Z190,(R Z5004 u93 93),Z190,Z190⟩,⟨Z1383,(R Z5835 u126 126),Z1383,Z1383⟩,(R (R Z2482 u111 111) u128 128),Z3639⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z5283 u126 126),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1755,(R (R Z6921 u16 16) u70 70),Z1755,Z1755⟩,Z2674,Z3868⟩,⟨⟨(R Z776 u111 111),(R (R Z5468 u86 86) u96 96),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z2012,(R Z7321 u16 16),Z2012,Z2012⟩,(R u43 Z3019 43),(R Z4536 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4860 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1154,(R Z5726 u93 93),Z1154,Z1154⟩,(R u43 Z2250 43),Z3463⟩,⟨⟨Z263,Z5030,Z263,Z263⟩,⟨Z1421,Z6738,Z1421,Z1421⟩,(R u113 (R Z2521 u81 81) 113),Z3684⟩,⟨⟨(R u43 Z522 43),(R Z5322 u86 86),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u107 Z1818 107),(R Z6964 u70 70),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2743,Z4040⟩,⟨⟨(R Z907 u26 26),(R Z5500 u86 86),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2053,(R Z7341 u16 16),Z2053,Z2053⟩,Z3092,Z4592⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4884,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1204,(R Z5758 u96 96),Z1204,Z1204⟩,(R u45 Z2306 45),Z3533⟩,⟨⟨(R Z347 u87 87),(R (R Z5208 u86 86) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u90 Z1455 90),Z6787,(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u113 Z2556 113),Z3735⟩,⟨⟨Z612,(R Z5377 u96 96),Z612,Z612⟩,⟨Z1884,Z7095,Z1884,Z1884⟩,(R u120 Z2870 120),Z4220⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z5546 u87 87) u96 96),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z2086,(R Z7393 u16 16),Z2086,Z2086⟩,(R (R u127 (R Z3258 u111 111) 127) u128 128),Z4699⟩⟩,⟨⟨⟨Z166,Z4947,Z166,Z166⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5786 u96 96) u126 126),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,(R u45 Z2332 45),Z3591⟩,⟨⟨Z385,(R Z5256 u126 126),Z385,Z385⟩,⟨Z1584,Z6833,Z1584,Z1584⟩,(R Z2650 u56 56),Z3794⟩,⟨⟨(R u94 (R u78 Z700 78) 94),(R (R Z5428 u86 86) u87 87),(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1956,(R Z7184 u16 16),Z1956,Z1956⟩,Z2952,(R (R Z4331 u86 86) u96 96)⟩,⟨⟨Z1028,(R (R Z5653 u93 93) u96 96),Z1028,Z1028⟩,⟨Z2175,Z7506,Z2175,Z2175⟩,Z3324,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4823 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,(R Z5700 u126 126),Z1105,Z1105⟩,(R u107 Z2238 107),Z3413⟩,⟨⟨Z194,(R Z5012 u96 96),Z194,Z194⟩,⟨Z1393,Z5854,Z1393,Z1393⟩,(R (R Z2486 u111 111) u128 128),Z3654⟩,⟨⟨(R u90 Z488 90),Z5295,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1774,(R (R Z6927 u16 16) u70 70),Z1774,Z1774⟩,(R u49 Z2699 49),Z3877⟩,⟨⟨Z808,(R Z5476 u86 86),Z808,Z808⟩,⟨Z2021,(R Z7326 u16 16),Z2021,Z2021⟩,(R u107 Z3041 107),(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4865 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1159,(R Z5733 u93 93),Z1159,Z1159⟩,(R u107 Z2270 107),Z3489⟩,⟨⟨Z300,Z5037,Z300,Z300⟩,⟨Z1431,Z6758,Z1431,Z1431⟩,(R u49 Z2525 49),Z3708⟩,⟨⟨(R u107 Z548 107),(R Z5335 u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1841,(R Z6995 u70 70),Z1841,Z1841⟩,(R u120 Z2772 120),(R Z4080 u93 93)⟩,⟨⟨Z936,(R (R Z5522 u87 87) u96 96),Z936,Z936⟩,⟨Z2060,(R Z7355 u16 16),Z2060,Z2060⟩,Z3102,(R Z4616 u126 126)⟩⟩,⟨⟨⟨Z139,Z4891,Z139,Z139⟩,⟨Z1212,(R Z5763 u96 96),Z1212,Z1212⟩,(R u45 Z2312 45),Z3542⟩,⟨⟨(R Z351 u87 87),(R Z5219 u86 86),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1487 u30 30),Z6800,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u49 Z2576 49),Z3758⟩,⟨⟨Z616,Z5385,Z616,Z616⟩,⟨Z1888,Z7115,Z1888,Z1888⟩,(R u120 Z2878 120),Z4244⟩,⟨⟨Z998,(R Z5556 u87 87),Z998,Z998⟩,⟨(R u120 Z2091 120),Z7419,(R u120 Z2091 120),(R u120 Z2091 120)⟩,(R u127 (R Z3263 u111 111) 127),(R Z4704 u126 126)⟩⟩,⟨⟨⟨Z175,(R (R Z4956 u86 86) u96 96),Z175,Z175⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z5794 u126 126),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,(R u109 Z2356 109),Z3596⟩,⟨⟨Z396,(R Z5265 u93 93),Z396,Z396⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),Z6863,(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,(R Z2654 u56 56),Z3818⟩,⟨⟨Z724,(R Z5449 u86 86),Z724,Z724⟩,⟨Z1966,(R Z7295 u16 16),Z1966,Z1966⟩,(R Z2970 u26 26),(R (R Z4364 u86 86) u126 126)⟩,⟨⟨Z1034,(R Z5663 u96 96),Z1034,Z1034⟩,⟨Z2199,Z7590,Z2199,Z2199⟩,Z3328,(R Z4789 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4847 u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R (R Z5710 u93 93) u96 96),Z1114,Z1114⟩,Z2242,Z3432⟩,⟨⟨(R u1 Z213 1),(R Z5016 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1409,(R Z6234 u16 16),Z1409,Z1409⟩,(R u49 Z2505 49),Z3672⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5304,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1781,(R Z6933 u70 70),Z1781,Z1781⟩,(R u113 Z2713 113),Z3984⟩,⟨⟨(R u78 Z816 78),(R Z5485 u86 86),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z2043 u111 111),(R Z7330 u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z3052,(R Z4571 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4871,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1169,(R (R Z5741 u93 93) u126 126),Z1169,Z1169⟩,(R u107 Z2274 107),Z3498⟩,⟨⟨Z310,Z5044,Z310,Z310⟩,⟨(R u90 Z1441 90),(R Z6767 u16 16),(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u49 Z2531 49),Z3715⟩,⟨⟨(R u107 Z557 107),(R Z5361 u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1853,(R Z7020 u70 70),Z1853,Z1853⟩,(R Z2810 u56 56),Z4096⟩,⟨⟨Z957,(R (R (R Z5532 u87 87) u93 93) u96 96),Z957,Z957⟩,⟨Z2077,(R Z7360 u16 16),Z2077,Z2077⟩,(R u45 Z3115 45),(R Z4644 u126 126)⟩⟩,⟨⟨⟨Z152,(R Z4901 u126 126),Z152,Z152⟩,⟨(R (R (R Z1248 u86 86) u87 87) u96 96),(R Z5769 u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96),(R (R (R Z1248 u86 86) u87 87) u96 96)⟩,(R u109 Z2323 109),Z3557⟩,⟨⟨Z356,(R (R Z5225 u87 87) u96 96),Z356,Z356⟩,⟨Z1572,Z6812,Z1572,Z1572⟩,(R u113 Z2605 113),Z3762⟩,⟨⟨(R u45 Z634 45),(R (R Z5419 u86 86) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u45 Z1905 45),Z7161,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R (R u120 Z2887 120) u128 128),(R Z4273 u96 96)⟩,⟨⟨Z1009,(R Z5567 u87 87),Z1009,Z1009⟩,⟨(R u120 Z2095 120),Z7464,(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u64 Z3283 64),Z4743⟩⟩,⟨⟨⟨Z181,(R (R Z4964 u86 86) u126 126),Z181,Z181⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z5809 u126 126),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,(R u109 (R u78 Z2362 78) 109),Z3616⟩,⟨⟨(R Z403 u70 70),(R Z5270 u96 96),(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6872,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u120 Z2665 120),Z3842⟩,⟨⟨(R Z749 u16 16),(R (R Z5456 u86 86) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1991 u70 70),(R Z7301 u16 16),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R u90 Z2982 90),(R Z4472 u93 93)⟩,⟨⟨Z1044,(R Z5667 u96 96),Z1044,Z1044⟩,⟨Z2204,Z7646,Z2204,Z2204⟩,Z3352,(R (R Z4799 u86 86) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4854 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1150,(R (R (R Z5715 u93 93) u96 96) u126 126),Z1150,Z1150⟩,(R u43 Z2246 43),Z3437⟩,⟨⟨(R u65 Z239 65),Z5023,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1413,(R Z6725 u70 70),Z1413,Z1413⟩,(R u113 Z2513 113),Z3679⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z5317 u86 86) u96 96),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u43 Z1793 43),(R Z6942 u70 70),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2720 113),Z4024⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5492 u86 86) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z2048 u111 111),(R Z7337 u16 16),(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u64 Z3065 64),(R Z4580 u96 96)⟩⟩,⟨⟨⟨Z88,Z4878,Z88,Z88⟩,⟨Z1174,(R Z5753 u96 96),Z1174,Z1174⟩,(R u107 Z2278 107),Z3521⟩,⟨⟨Z328,(R Z5054 u126 126),Z328,Z328⟩,⟨Z1448,(R Z6773 u16 16),Z1448,Z1448⟩,(R u113 Z2552 113),Z3721⟩,⟨⟨(R Z587 u16 16),(R Z5373 u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1861,(R Z7062 u16 16),Z1861,Z1861⟩,(R u120 Z2819 120),Z4192⟩,⟨⟨Z971,(R (R Z5542 u87 87) u96 96),Z971,Z971⟩,⟨(R u120 Z2081 120),(R Z7381 u16 16),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R Z3183 u30 30),Z4676⟩⟩,⟨⟨⟨Z160,(R Z4935 u126 126),Z160,Z160⟩,⟨(R Z1275 u26 26),(R Z5776 u96 96),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u109 Z2327 109),Z3575⟩,⟨⟨(R Z377 u16 16),(R Z5247 u93 93),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1577,Z6821,Z1577,Z1577⟩,Z2626,Z3767⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5423 u86 86) u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u109 Z1925 109),(R Z7178 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R u120 Z2891 120) u128 128),Z4296⟩,⟨⟨Z1019,(R (R Z5575 u87 87) u126 126),Z1019,Z1019⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7494,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3319,(R Z4749 u126 126)⟩⟩,⟨⟨⟨Z186,(R Z4992 u96 96),Z186,Z186⟩,⟨Z1360,Z5825,Z1360,Z1360⟩,(R u45 (R u43 Z2395 43) 45),Z3620⟩,⟨⟨Z455,(R (R Z5275 u96 96) u126 126),Z455,Z455⟩,⟨Z1731,(R (R Z6917 u16 16) u70 70),Z1731,Z1731⟩,Z2669,Z3854⟩,⟨⟨(R Z772 u111 111),(R (R Z5464 u86 86) u96 96),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R Z1995 u70 70),(R Z7305 u16 16),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R u90 Z2992 90),(R (R Z4516 u93 93) u96 96)⟩,⟨⟨(R (R (R Z1091 u81 81) u86 86) u87 87),Z5677,(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,(R u43 Z2216 43),Z3378,(R Z4806 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4816 u87 87) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1099,(R Z5691 u126 126),Z1099,Z1099⟩,(R u107 Z2229 107),Z3397⟩,⟨⟨Z191,(R Z5007 u93 93),Z191,Z191⟩,⟨Z1385,Z5844,Z1385,Z1385⟩,(R Z2483 u111 111),Z3641⟩,⟨⟨(R Z483 u26 26),Z5286,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1756,(R (R Z6922 u16 16) u70 70),Z1756,Z1756⟩,Z2681,Z3873⟩,⟨⟨(R u78 Z804 78),(R (R Z5470 u86 86) u96 96),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z2017,(R Z7322 u16 16),Z2017,Z2017⟩,(R u127 (R u107 Z3031 107) 127),(R Z4544 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4861 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1155,(R Z5727 u93 93),Z1155,Z1155⟩,(R u43 Z2251 43),Z3464⟩,⟨⟨(R Z269 u14 14),Z5031,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1422,Z6740,Z1422,Z1422⟩,Z2522,Z3686⟩,⟨⟨(R u43 Z531 43),(R Z5324 u86 86),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u107 Z1827 107),(R Z6967 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2752,(R Z4044 u126 126)⟩,⟨⟨(R u90 Z923 90),(R (R Z5501 u86 86) u126 126),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z2054,(R Z7343 u16 16),Z2054,Z2054⟩,(R Z3099 u128 128),Z4596⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1206,(R (R Z5759 u96 96) u126 126),Z1206,Z1206⟩,(R u45 Z2309 45),Z3536⟩,⟨⟨Z348,(R (R Z5212 u86 86) u96 96),Z348,Z348⟩,⟨Z1459,Z6793,Z1459,Z1459⟩,(R u113 Z2557 113),Z3739⟩,⟨⟨Z613,(R Z5379 u96 96),Z613,Z613⟩,⟨Z1885,Z7101,Z1885,Z1885⟩,(R u120 Z2872 120),Z4224⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z5548 u87 87) u96 96),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u120 Z2087 120),Z7411,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R (R u127 (R Z3260 u111 111) 127) u128 128),Z4700⟩⟩,⟨⟨⟨Z167,Z4949,Z167,Z167⟩,⟨(R u94 (R u90 Z1334 90) 94),Z5790,(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,(R u45 Z2334 45),Z3593⟩,⟨⟨Z386,(R (R Z5258 u93 93) u96 96),Z386,Z386⟩,⟨Z1586,Z6842,Z1586,Z1586⟩,(R Z2651 u56 56),Z3795⟩,⟨⟨(R u94 (R u78 Z709 78) 94),(R (R (R Z5429 u86 86) u87 87) u126 126),(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1962,(R Z7186 u16 16),Z1962,Z1962⟩,Z2958,(R (R Z4332 u86 86) u96 96)⟩,⟨⟨Z1030,(R Z5658 u93 93),Z1030,Z1030⟩,⟨Z2176,Z7568,Z2176,Z2176⟩,Z3325,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4824 u87 87) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,(R Z5705 u126 126),Z1107,Z1107⟩,(R u107 Z2239 107),Z3415⟩,⟨⟨(R u1 Z195 1),(R Z5013 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1397,(R Z5855 u126 126),Z1397,Z1397⟩,(R u49 Z2490 49),Z3656⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5296 u126 126),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1778,(R (R Z6928 u16 16) u70 70),Z1778,Z1778⟩,(R u49 Z2700 49),Z3878⟩,⟨⟨Z810,(R Z5478 u86 86),Z810,Z810⟩,⟨Z2022,(R Z7327 u16 16),Z2022,Z2022⟩,(R u127 (R u107 Z3042 107) 127),(R Z4564 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4866 u96 96) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1161,(R Z5735 u93 93),Z1161,Z1161⟩,(R u107 Z2271 107),Z3491⟩,⟨⟨Z303,Z5039,Z303,Z303⟩,⟨Z1432,(R Z6764 u16 16),Z1432,Z1432⟩,(R u49 Z2526 49),Z3710⟩,⟨⟨(R u107 Z551 107),(R (R Z5338 u87 87) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1844,(R Z7012 u70 70),Z1844,Z1844⟩,(R (R Z2785 u86 86) u126 126),(R Z4084 u96 96)⟩,⟨⟨Z941,(R Z5527 u87 87),Z941,Z941⟩,⟨Z2062,(R Z7356 u16 16),Z2062,Z2062⟩,(R Z3103 u128 128),Z4628⟩⟩,⟨⟨⟨Z141,(R Z4892 u126 126),Z141,Z141⟩,⟨Z1215,(R Z5765 u96 96),Z1215,Z1215⟩,(R u109 Z2315 109),Z3543⟩,⟨⟨(R Z352 u87 87),(R (R Z5220 u86 86) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1488 u30 30),Z6806,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u49 Z2579 49),Z3759⟩,⟨⟨Z617,Z5409,Z617,Z617⟩,⟨Z1889,Z7120,Z1889,Z1889⟩,(R u120 Z2879 120),(R Z4248 u126 126)⟩,⟨⟨Z1004,(R (R Z5557 u87 87) u126 126),Z1004,Z1004⟩,⟨(R u120 Z2092 120),Z7424,(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R u64 Z3276 64),(R Z4724 u126 126)⟩⟩,⟨⟨⟨Z177,(R Z4957 u86 86),Z177,Z177⟩,⟨(R u90 Z1342 90),Z5799,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u109 Z2357 109),Z3613⟩,⟨⟨Z398,(R (R Z5266 u93 93) u126 126),Z398,Z398⟩,⟨(R u64 Z1643 64),Z6869,(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u120 Z2659 120),Z3820⟩,⟨⟨(R Z746 u16 16),(R Z5451 u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1967,(R Z7296 u16 16),Z1967,Z1967⟩,(R Z2971 u26 26),(R (R Z4380 u87 87) u93 93)⟩,⟨⟨Z1039,(R Z5664 u96 96),Z1039,Z1039⟩,⟨Z2201,Z7592,Z2201,Z2201⟩,Z3337,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4849 u93 93) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1117 u30 30),(R (R Z5711 u93 93) u96 96),(R Z1117 u30 30),(R Z1117 u30 30)⟩,(R u43 Z2243 43),Z3433⟩,⟨⟨(R u65 Z231 65),(R Z5018 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1410,(R Z6241 u16 16),Z1410,Z1410⟩,(R u113 Z2506 113),Z3674⟩,⟨⟨(R u78 Z498 78),(R Z5305 u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1782,(R Z6934 u70 70),Z1782,Z1782⟩,(R u113 Z2714 113),(R Z4011 u96 96)⟩,⟨⟨(R u78 Z818 78),(R (R Z5486 u86 86) u126 126),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R Z2044 u111 111),(R Z7332 u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u64 Z3053 64),(R Z4572 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1170,(R Z5744 u93 93),Z1170,Z1170⟩,(R u107 Z2275 107),Z3500⟩,⟨⟨Z315,(R Z5045 u126 126),Z315,Z315⟩,⟨(R u90 Z1442 90),(R Z6768 u16 16),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u49 Z2532 49),Z3716⟩,⟨⟨Z559,(R (R Z5363 u93 93) u96 96),Z559,Z559⟩,⟨Z1856,(R Z7023 u70 70),Z1856,Z1856⟩,(R u127 (R u120 Z2815 120) 127),Z4104⟩,⟨⟨Z958,(R (R Z5537 u87 87) u93 93),Z958,Z958⟩,⟨(R u120 Z2078 120),(R Z7377 u16 16),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u127 (R u109 Z3143 109) 127),Z4656⟩⟩,⟨⟨⟨Z156,(R Z4927 u96 96),Z156,Z156⟩,⟨Z1254,(R Z5771 u96 96),Z1254,Z1254⟩,(R u109 Z2324 109),Z3561⟩,⟨⟨Z357,(R Z5230 u87 87),Z357,Z357⟩,⟨Z1573,Z6813,Z1573,Z1573⟩,(R u113 Z2614 113),Z3763⟩,⟨⟨(R u45 Z637 45),(R (R (R Z5420 u86 86) u87 87) u93 93),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1913,(R Z7173 u16 16),Z1913,Z1913⟩,(R (R u120 Z2888 120) u128 128),(R Z4275 u96 96)⟩,⟨⟨Z1016,(R Z5569 u87 87),Z1016,Z1016⟩,⟨Z2097,Z7489,Z2097,Z2097⟩,(R u64 (R (R Z3289 u56 56) u63 63) 64),Z4745⟩⟩,⟨⟨⟨Z183,(R (R Z4969 u87 87) u96 96),Z183,Z183⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z5814 u126 126),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,(R u109 (R u78 Z2364 78) 109),Z3617⟩,⟨⟨(R Z405 u70 70),(R Z5271 u96 96),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6888 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u120 Z2666 120),Z3843⟩,⟨⟨Z750,(R (R Z5459 u86 86) u93 93),Z750,Z750⟩,⟨(R Z1992 u70 70),(R Z7302 u16 16),(R Z1992 u70 70),(R Z1992 u70 70)⟩,Z2986,(R Z4476 u96 96)⟩,⟨⟨Z1065,(R Z5669 u96 96),Z1065,Z1065⟩,⟨Z2205,Z7663,Z2205,Z2205⟩,Z3357,(R (R Z4802 u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4856 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1151,(R Z5720 u93 93),Z1151,Z1151⟩,(R u43 Z2247 43),Z3439⟩,⟨⟨(R Z244 u70 70),Z5024,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1418,(R Z6729 u70 70),Z1418,Z1418⟩,(R u113 Z2515 113),Z3680⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z5318 u86 86),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u43 Z1801 43),(R Z6959 u70 70),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2725 113),Z4028⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5494 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2049,(R Z7338 u16 16),Z2049,Z2049⟩,Z3067,(R (R Z4581 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1201,(R Z5754 u96 96),Z1201,Z1201⟩,(R u45 Z2298 45),Z3527⟩,⟨⟨Z330,(R Z5198 u96 96),Z330,Z330⟩,⟨Z1449,(R Z6774 u16 16),Z1449,Z1449⟩,(R u113 Z2553 113),Z3722⟩,⟨⟨(R Z588 u16 16),(R Z5374 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1862,Z7069,Z1862,Z1862⟩,(R u127 (R u120 Z2821 120) 127),(R Z4200 u87 87)⟩,⟨⟨Z972,(R (R Z5543 u87 87) u96 96),Z972,Z972⟩,⟨Z2082,(R Z7386 u16 16),Z2082,Z2082⟩,(R u127 Z3250 127),Z4684⟩⟩,⟨⟨⟨Z161,(R Z4937 u86 86),Z161,Z161⟩,⟨(R Z1278 u26 26),(R (R Z5777 u96 96) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R (R u109 Z2328 109) u111 111),Z3578⟩,⟨⟨(R Z378 u16 16),(R Z5248 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1578,Z6823,Z1578,Z1578⟩,Z2628,Z3773⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5424 u86 86) u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u109 Z1930 109),(R Z7181 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u49 Z2902 49),(R Z4308 u126 126)⟩,⟨⟨Z1021,(R Z5578 u87 87),Z1021,Z1021⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7495,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3320,(R Z4769 u86 86)⟩⟩,⟨⟨⟨Z187,Z4997,Z187,Z187⟩,⟨Z1361,(R Z5826 u126 126),Z1361,Z1361⟩,Z2435,Z3632⟩,⟨⟨Z459,Z5277,Z459,Z459⟩,⟨Z1742,(R (R Z6918 u16 16) u70 70),Z1742,Z1742⟩,(R u120 Z2671 120),Z3859⟩,⟨⟨(R Z773 u111 111),(R (R Z5465 u86 86) u96 96),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1996,(R Z7307 u16 16),Z1996,Z1996⟩,(R Z2993 u126 126),(R Z4520 u93 93)⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R Z5678 u126 126),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,(R u43 Z2218 43),Z3392,(R Z4807 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4820 u87 87),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1101,(R Z5696 u126 126),Z1101,Z1101⟩,(R u107 Z2230 107),Z3399⟩,⟨⟨Z192,(R Z5009 u93 93),Z192,Z192⟩,⟨Z1391,(R Z5845 u126 126),Z1391,Z1391⟩,(R (R Z2484 u111 111) u128 128),Z3652⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5289,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1768,(R (R Z6925 u16 16) u70 70),Z1768,Z1768⟩,(R u49 Z2688 49),Z3874⟩,⟨⟨(R u78 Z805 78),(R (R (R Z5471 u86 86) u96 96) u126 126),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z2018,(R Z7324 u16 16),Z2018,Z2018⟩,(R u107 Z3035 107),(R (R Z4548 u93 93) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4862 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1156,(R Z5729 u93 93),Z1156,Z1156⟩,(R u43 Z2252 43),Z3465⟩,⟨⟨(R Z272 u14 14),Z5033,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1423,Z6742,Z1423,Z1423⟩,(R u49 Z2523 49),Z3688⟩,⟨⟨(R u43 Z532 43),(R (R Z5325 u86 86) u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u107 Z1828 107),(R Z6972 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2754,Z4056⟩,⟨⟨(R u90 Z924 90),(R (R Z5506 u86 86) u126 126),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z2056,(R Z7348 u16 16),Z2056,Z2056⟩,(R Z3100 u128 128),Z4604⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4887 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1207,(R Z5761 u96 96),Z1207,Z1207⟩,(R u45 Z2310 45),Z3538⟩,⟨⟨(R Z349 u87 87),(R Z5215 u86 86),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1464 u96 96),Z6794,(R Z1464 u96 96),(R Z1464 u96 96)⟩,(R u113 Z2558 113),Z3741⟩,⟨⟨Z614,(R (R Z5380 u96 96) u126 126),Z614,Z614⟩,⟨Z1886,Z7103,Z1886,Z1886⟩,(R u120 Z2873 120),Z4228⟩,⟨⟨Z989,(R (R (R Z5549 u87 87) u96 96) u126 126),Z989,Z989⟩,⟨(R u120 Z2089 120),Z7413,(R u120 Z2089 120),(R u120 Z2089 120)⟩,(R (R u127 (R Z3261 u111 111) 127) u128 128),(R Z4701 u126 126)⟩⟩,⟨⟨⟨Z172,(R Z4950 u126 126),Z172,Z172⟩,⟨(R u90 Z1335 90),Z5791,(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u45 Z2335 45),Z3594⟩,⟨⟨Z387,(R Z5260 u93 93),Z387,Z387⟩,⟨Z1589,Z6845,Z1589,Z1589⟩,Z2652,Z3799⟩,⟨⟨(R u94 (R u78 Z713 78) 94),(R (R Z5444 u86 86) u96 96),(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨Z1964,Z7217,Z1964,Z1964⟩,Z2963,(R Z4352 u86 86)⟩,⟨⟨Z1031,(R Z5660 u93 93),Z1031,Z1031⟩,⟨Z2177,Z7570,Z2177,Z2177⟩,Z3326,(R Z4782 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4839 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1108,(R (R Z5708 u93 93) u96 96),Z1108,Z1108⟩,(R u107 Z2240 107),Z3417⟩,⟨⟨(R u1 Z200 1),(R Z5014 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1403,(R Z5860 u126 126),Z1403,Z1403⟩,(R u49 Z2495 49),Z3670⟩,⟨⟨(R u78 Z492 78),Z5300,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1779,(R (R Z6929 u16 16) u70 70),Z1779,Z1779⟩,(R u113 Z2708 113),Z3881⟩,⟨⟨Z812,(R (R Z5479 u86 86) u126 126),Z812,Z812⟩,⟨Z2029,(R Z7328 u16 16),Z2029,Z2029⟩,(R u127 (R u107 Z3044 107) 127),(R Z4568 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4868,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1162,(R (R Z5736 u93 93) u126 126),Z1162,Z1162⟩,(R u107 Z2272 107),Z3495⟩,⟨⟨Z308,(R Z5040 u126 126),Z308,Z308⟩,⟨Z1433,(R Z6765 u16 16),Z1433,Z1433⟩,(R u49 Z2528 49),Z3712⟩,⟨⟨(R u107 Z554 107),(R Z5353 u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1849,(R Z7016 u70 70),Z1849,Z1849⟩,Z2787,Z4088⟩,⟨⟨Z953,(R Z5529 u87 87),Z953,Z953⟩,⟨Z2064,(R Z7357 u16 16),Z2064,Z2064⟩,(R Z3104 u128 128),Z4632⟩⟩,⟨⟨⟨Z146,Z4895,Z146,Z146⟩,⟨Z1218,(R (R Z5766 u96 96) u126 126),Z1218,Z1218⟩,(R u109 Z2316 109),Z3553⟩,⟨⟨Z353,(R Z5223 u87 87),Z353,Z353⟩,⟨(R Z1490 u30 30),Z6808,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u49 Z2588 49),Z3760⟩,⟨⟨Z618,(R Z5410 u126 126),Z618,Z618⟩,⟨Z1890,Z7129,Z1890,Z1890⟩,(R u120 Z2882 120),(R Z4256 u86 86)⟩,⟨⟨Z1005,(R Z5561 u87 87),Z1005,Z1005⟩,⟨Z2093,Z7426,Z2093,Z2093⟩,(R u64 Z3277 64),(R Z4736 u86 86)⟩⟩,⟨⟨⟨Z178,(R Z4961 u86 86),Z178,Z178⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z5800 u126 126),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,(R u109 (R u78 Z2359 78) 109),Z3614⟩,⟨⟨(R Z401 u70 70),(R Z5268 u96 96),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R (R Z1646 u16 16) u30 30),Z6870,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u120 Z2661 120),Z3823⟩,⟨⟨(R Z747 u16 16),(R (R Z5452 u86 86) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1969,(R Z7297 u16 16),Z1969,Z1969⟩,Z2975,(R (R Z4384 u87 87) u96 96)⟩,⟨⟨Z1040,(R Z5665 u96 96),Z1040,Z1040⟩,⟨Z2202,Z7595,Z2202,Z2202⟩,Z3339,Z4794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4851 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1119 u30 30),(R (R Z5712 u93 93) u96 96),(R Z1119 u30 30),(R Z1119 u30 30)⟩,(R u43 Z2244 43),Z3434⟩,⟨⟨(R u65 Z232 65),(R (R Z5019 u96 96) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1411,(R (R Z6715 u16 16) u70 70),Z1411,Z1411⟩,(R u113 Z2507 113),Z3675⟩,⟨⟨(R u90 Z499 90),(R Z5310 u126 126),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1784,(R Z6936 u70 70),Z1784,Z1784⟩,(R u113 Z2718 113),(R Z4012 u96 96)⟩,⟨⟨(R Z828 u96 96),(R Z5489 u86 86),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R Z2046 u111 111),(R Z7333 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u64 Z3057 64),(R Z4577 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4874 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1171,(R (R Z5745 u93 93) u126 126),Z1171,Z1171⟩,(R u107 Z2276 107),Z3517⟩,⟨⟨Z318,Z5048,Z318,Z318⟩,⟨(R u90 Z1443 90),(R Z6769 u16 16),(R u90 Z1443 90),(R u90 Z1443 90)⟩,(R u113 Z2549 113),Z3718⟩,⟨⟨Z565,(R Z5368 u93 93),Z565,Z565⟩,⟨Z1858,(R Z7053 u16 16),Z1858,Z1858⟩,(R u120 Z2816 120),Z4112⟩,⟨⟨Z960,(R (R Z5539 u87 87) u93 93),Z960,Z960⟩,⟨Z2079,(R Z7378 u16 16),Z2079,Z2079⟩,(R u127 (R u109 Z3145 109) 127),Z4664⟩⟩,⟨⟨⟨Z158,Z4932,Z158,Z158⟩,⟨Z1266,(R (R Z5772 u96 96) u126 126),Z1266,Z1266⟩,(R u109 Z2325 109),Z3572⟩,⟨⟨Z365,(R Z5232 u87 87),Z365,Z365⟩,⟨Z1574,Z6814,Z1574,Z1574⟩,(R u113 Z2616 113),Z3764⟩,⟨⟨(R u45 Z638 45),(R (R (R Z5421 u86 86) u87 87) u96 96),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u109 Z1918 109),(R Z7175 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2889 120),(R Z4276 u96 96)⟩,⟨⟨Z1017,(R (R Z5570 u87 87) u126 126),Z1017,Z1017⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7491,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3317,Z4746⟩⟩,⟨⟨⟨Z184,(R Z4974 u87 87),Z184,Z184⟩,⟨(R u94 (R u90 Z1351 90) 94),Z5817,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,(R u45 (R u43 Z2383 43) 45),Z3618⟩,⟨⟨(R u1 Z414 1),(R Z5272 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6895 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u120 Z2667 120),Z3847⟩,⟨⟨Z758,(R (R Z5461 u86 86) u93 93),Z758,Z758⟩,⟨(R Z1993 u70 70),(R Z7303 u16 16),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R u90 Z2987 90),Z4496⟩,⟨⟨(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R (R Z5670 u96 96) u126 126),(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93)⟩,⟨Z2206,Z7667,Z2206,Z2206⟩,Z3373,(R (R Z4803 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4857 u93 93) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1152,(R Z5722 u93 93),Z1152,Z1152⟩,(R u43 Z2248 43),Z3460⟩,⟨⟨Z250,Z5026,Z250,Z250⟩,⟨Z1419,Z6735,Z1419,Z1419⟩,(R u113 Z2516 113),Z3682⟩,⟨⟨Z512,(R Z5320 u86 86),Z512,Z512⟩,⟨(R u43 Z1802 43),(R Z6961 u70 70),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2726 113),Z4031⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5496 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z2050,(R Z7339 u16 16),Z2050,Z2050⟩,(R u64 Z3070 64),(R (R Z4583 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4881 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1202,(R Z5755 u96 96),Z1202,Z1202⟩,(R u45 Z2299 45),Z3528⟩,⟨⟨Z331,Z5203,Z331,Z331⟩,⟨(R u90 Z1453 90),(R Z6775 u16 16),(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u113 Z2554 113),Z3724⟩,⟨⟨(R Z590 u16 16),(R Z5375 u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1863,Z7083,Z1863,Z1863⟩,(R u120 Z2867 120),(R Z4212 u93 93)⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5544 u87 87) u96 96),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u120 Z2083 120),(R Z7388 u16 16),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u127 Z3252 127),(R Z4688 u126 126)⟩⟩,⟨⟨⟨Z164,(R Z4942 u96 96),Z164,Z164⟩,⟨(R u90 Z1283 90),(R Z5780 u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u45 Z2330 45),Z3581⟩,⟨⟨(R Z379 u16 16),Z5253,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1580,Z6825,Z1580,Z1580⟩,Z2648,Z3774⟩,⟨⟨(R u109 Z657 109),(R (R Z5425 u86 86) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u109 Z1931 109),(R Z7182 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2942,(R (R Z4316 u86 86) u87 87)⟩,⟨⟨Z1026,(R (R Z5579 u87 87) u126 126),Z1026,Z1026⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7497,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3321,(R Z4774 u96 96)⟩⟩,⟨⟨⟨Z188,(R Z5000 u126 126),Z188,Z188⟩,⟨Z1362,Z5829,Z1362,Z1362⟩,(R Z2457 u16 16),Z3633⟩,⟨⟨Z463,Z5280,Z463,Z463⟩,⟨Z1746,(R (R Z6919 u16 16) u70 70),Z1746,Z1746⟩,(R u120 Z2672 120),Z3861⟩,⟨⟨(R Z774 u111 111),(R (R Z5466 u86 86) u96 96),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1997,(R Z7313 u16 16),Z1997,Z1997⟩,Z2999,(R Z4524 u93 93)⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z5684,(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,(R u43 Z2223 43),Z3393,(R Z4808 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19738 ok19738)
