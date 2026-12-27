import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s31579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195173) (lf 738667308729532428) (lf 57349)) (node (lf 125905692598437) (lf 684626316250775568) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 900822184887795740) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 9371783757939645825076) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605864921497911300) (lf 3473751) (lf 738671706776043540) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 8855247882485865283600) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028331806735) (lf 8264952079822667284510) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726059) (lf 9372026955618059157562) (lf 15906726059) (lf 15906726059))) (node (node (lf 113810124972175) (lf 107212584484888) (lf 747687702123823140) (lf 113810124972175)) (node (lf 6863008549520194945170) (lf 7822176175558769311768) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 696403) (lf 810740299956912168) (lf 696403) (lf 696403)) (node (lf 7584194665) (lf 116007872364556) (lf 7584194665) (lf 7584194665))) (node (node (lf 2080579607) (lf 107214464286772) (lf 1062977062656868400) (lf 2080579607)) (node (lf 4094124085) (lf 783713199668314140) (lf 4094124085) (lf 4094124085)) (node (lf 1007709) (lf 8265069181109560524844) (lf 1007709) (lf 1007709)) (node (lf 1007677) (lf 1099005867393450088) (lf 1007677) (lf 1007677)))) (node (node (node (lf 1597579) (lf 3178801) (lf 936825693676208140) (lf 1597579)) (node (lf 8486322024707362447522) (lf 6198817656675055681552) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107668906121) (lf 954875276826345500) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443580645) (lf 8855392017465150701620) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3178857) (lf 9002947938064399990804) (lf 1138699)) (node (lf 95119232770189) (lf 900799098364952592) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092016033906830) (lf 9371783745845017919518) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130307900154029) (lf 1144024264971583560) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361898505) (lf 112163272884252) (lf 801730897652367396) (lf 44531361898505)) (node (lf 11363716799950764785684) (lf 783709906099617816) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9003002018649834406036) (lf 837761897721184296) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124990160) (lf 778300) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1261056275853262856) (lf 107214866939962) (lf 1071971067906097212) (lf 1261056275853262856)) (node (lf 1433759) (lf 837761893560287260) (lf 1433759) (lf 1433759)) (node (lf 2056403) (lf 7600869301964008489006) (lf 2056403) (lf 2056403)) (node (lf 1040481) (lf 9127297032) (lf 1040481) (lf 1040481)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 127552879132686) (lf 11074084997)) (node (lf 11342766245) (lf 6862945479326081286160) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1144037459110920220) (lf 1679437) (lf 1679437)) (node (lf 15638257863) (lf 918834387595395126) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957921293) (lf 3408249) (lf 11408900138) (lf 24740957921293)) (node (lf 25841409253391) (lf 9372026932528314974224) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395921) (lf 9371954882630858309662) (lf 53331750395921) (lf 53331750395921)) (node (lf 110621361578709332567834702) (lf 1080977168320561230) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 114358941237388) (lf 1008895937332641822) (lf 7674647266661679644710) (lf 114358941237388)) (node (lf 1499315) (lf 8855256894083166552088) (lf 1499315) (lf 1499315)) (node (lf 1777863) (lf 9371900844932887904296) (lf 1777863) (lf 1777863)) (node (lf 134705544077493) (lf 1004396186532397094) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12550627475) (lf 1008919579315667022) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 1080958476085461020) (lf 1613893) (lf 1613893)) (node (lf 15101305037) (lf 837765196256067630) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 765686707470549000) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3457357) (lf 1062927584633257998) (lf 13355786375)) (node (lf 96218878664843) (lf 6862972500923845558288) (lf 96218878664843) (lf 96218878664843)) (node (lf 130306155323589) (lf 6420241643651337650206) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404841) (lf 8855337977568157040698) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828891447050372) (lf 3473791) (lf 15570108476) (lf 918828891447050372)) (node (lf 26941189365777) (lf 6862900447727854010392) (lf 26941189365777) (lf 26941189365777)) (node (lf 123709085556937) (lf 6862972514117985091624) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203773255855) (lf 9127583752) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46731190542357) (lf 954870335063883822) (lf 936842186350624810) (lf 46731190542357)) (node (lf 1531963) (lf 918817894920978456) (lf 1531963) (lf 1531963)) (node (lf 8120901717) (lf 7527082324569524437036) (lf 8120901717) (lf 8120901717)) (node (lf 1144050111280365750) (lf 122607492366386) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10671546511) (lf 1144037461594194016) (lf 10671546511) (lf 10671546511)) (node (lf 8412670172895966150788) (lf 918833285130780700) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958095064) (lf 8855446057362144362542) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473689) (lf 666609713886167052) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 747674507984289804) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 783705503086903312) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99135164195684672269221896) (lf 1008908577555300380) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990819) (lf 900818889574252596) (lf 1990819) (lf 1990819))) (node (node (lf 84122371432581) (lf 3391835) (lf 765693304540315668) (lf 84122371432581)) (node (lf 59926403964941) (lf 7822239221555506102288) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929432590) (lf 6863008537417445982238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 8855355999663247949896) (lf 16846250155) (lf 16846250155))) (node (node (lf 113811198697607) (lf 927848735823216664) (lf 765702099828031524) (lf 113811198697607)) (node (lf 8929061901273685835922) (lf 9371702677753190219800) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990867) (lf 7527091329569755938856) (lf 1990867) (lf 1990867)) (node (lf 7584194609) (lf 78070896099342) (lf 7584194609) (lf 7584194609))) (node (node (lf 10671562903) (lf 1008913531129298998) (lf 1062947375842558002) (lf 10671562903)) (node (lf 33538661785629) (lf 900806791724777500) (lf 33538661785629) (lf 33538661785629)) (node (lf 1007691) (lf 954857687056285740) (lf 1007691) (lf 1007691)) (node (lf 892989) (lf 7674476113383164837896) (lf 892989) (lf 892989)))) (node (node (node (lf 1089541) (lf 3309875) (lf 1098955282677465100) (lf 1089541)) (node (lf 1384489) (lf 6862900443329807499280) (lf 1384489) (lf 1384489)) (node (lf 8560262138234951729288) (lf 1144026463994478620) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 1008905280631341108) (lf 15906676933) (lf 15906676933))) (node (node (lf 80396297311661228071944203) (lf 3342697) (lf 97867541135396) (lf 80396297311661228071944203)) (node (lf 95119165653132) (lf 8855355968876922372112) (lf 95119165653132) (lf 95119165653132)) (node (lf 62127843434573) (lf 9371846796239801221150) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080994218402152652) (lf 9371900864724097204300) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 44533509398541) (lf 123156241842204) (lf 1044925280483246116) (lf 44533509398541)) (node (lf 16443154611) (lf 7379508360984463310872) (lf 16443154611) (lf 16443154611)) (node (lf 778329) (lf 900812292504485928) (lf 778329) (lf 778329)) (node (lf 16577896691) (lf 13959323728) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893321) (lf 954873085252239432) (lf 1099005860212703292) (lf 10268893321)) (node (lf 12550856863) (lf 1008898681950502940) (lf 12550856863) (lf 12550856863)) (node (lf 1810525) (lf 810743598491795502) (lf 1810525) (lf 1810525)) (node (lf 991345) (lf 129751499767816) (lf 991345) (lf 991345)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 738668407435853838) (lf 13221601413)) (node (lf 15637749927) (lf 756683910288834576) (lf 15637749927) (lf 15637749927)) (node (lf 44535388872717) (lf 6346436652957855711262) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 927841586850152502) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 130853293113386) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 810731499300290584) (lf 11745452199) (lf 11745452199)) (node (lf 62127843385361) (lf 6641602578033813061672) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192090831) (lf 1008922872817385556) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3422724115) (lf 107212987891742) (lf 1062940778772791334) (lf 3422724115)) (node (lf 16577388711) (lf 7527109335172172431384) (lf 16577388711) (lf 16577388711)) (node (lf 2023635) (lf 1080956277599633448) (lf 2023635) (lf 2023635)) (node (lf 1103514964915290292) (lf 122606687060006) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10478020865789331144716) (lf 1144027568137027662) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 97926681115941660810297348) (lf 837765192095219740) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 778319) (lf 7822338317239982850094) (lf 778319) (lf 778319)) (node (lf 3457291) (lf 1062924286098276360) (lf 3457291) (lf 3457291)))) (node (node (node (lf 11208417415) (lf 3457359) (lf 9002947934765865107470) (lf 11208417415)) (node (lf 129205167022219) (lf 7822203192758487072784) (lf 129205167022219) (lf 129205167022219)) (node (lf 130306155323533) (lf 8855211861385427648542) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992019110461640) (lf 918836586618650682) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 43432789811215) (lf 107212047613968) (lf 114362363281476) (lf 43432789811215)) (node (lf 62125695688721) (lf 8264852997332330070040) (lf 62125695688721) (lf 62125695688721)) (node (lf 123709085556881) (lf 8264925063722461151272) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762365821102) (lf 122604673695752) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 83418980732527781374738436) (lf 107214061633582) (lf 1098971775351881770) (lf 83418980732527781374738436)) (node (lf 11585104750433446281242) (lf 9371873814539030609944) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6510288921) (lf 7527091331768779194412) (lf 6510288921) (lf 6510288921)) (node (lf 2056315) (lf 116012436029500) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 139646433427523) (lf 352291) (lf 352291)) (node (lf 13893181639) (lf 1080962874132037660) (lf 13893181639) (lf 13893181639)) (node (lf 876645) (lf 9372026949020989390894) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 91268860657676) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3309863) (lf 9002776796880513089548) (lf 1335429)) (node (lf 8412526040113556504708) (lf 900799095143366672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614601) (lf 918844280247222300) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315726437) (lf 918833288083767348) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 3375457) (lf 801722101559345172) (lf 110511187435657)) (node (lf 33538393350157) (lf 8264979093723850162192) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858267791) (lf 819742001653530654) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194637) (lf 8855365006862502707272) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600842271574581174410) (lf 107212585238552) (lf 8707628904894762926116) (lf 7600842271574581174410)) (node (lf 64325524299827) (lf 8855211858086892765208) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632900) (lf 819747499211669544) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7583965233) (lf 1004393986301149204) (lf 7583965233) (lf 7583965233))) (node (node (lf 10671546503) (lf 900827140340645946) (lf 9003074055346641010738) (lf 10671546503)) (node (lf 11658617006051033448476) (lf 1008893184392282140) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1827037) (lf 9371954890327439704108) (lf 1827037) (lf 1827037)) (node (lf 8523833455) (lf 8559928836122088685576) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 666610814203101198) (lf 4630585349)) (node (lf 26940786663433) (lf 7822131135164449013776) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302231115) (lf 113257751363612) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 1144013269855305780) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 3342701) (lf 129753378816036) (lf 13624254603)) (node (lf 129753983254668) (lf 9371873810140984098832) (lf 129753983254668) (lf 129753983254668)) (node (lf 44535523123217) (lf 7822347315643144585246) (lf 44535523123217) (lf 44535523123217)) (node (lf 1067481769849749676) (lf 1080976068808933452) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10035389090457605750792) (lf 13087211548) (lf 8707908128071660404772) (lf 10035389090457605750792)) (node (lf 16443154581) (lf 8855247886883911794712) (lf 16443154581) (lf 16443154581)) (node (lf 974931) (lf 8855355982071061905448) (lf 974931) (lf 974931)) (node (lf 2007157) (lf 116009482977316) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 927853686511222860) (lf 9002947964452679057476) (lf 1269787)) (node (lf 17114292383) (lf 783720896249823260) (lf 17114292383) (lf 17114292383)) (node (lf 6510321693) (lf 8264961095818015064110) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 738665109706276872) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 9002758783581515202574) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 7379472327789397770256) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344237589254090412032012) (lf 6862945487022662680606) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500754985) (lf 9371900852629469298742) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95117487743109) (lf 3391869) (lf 15570108464) (lf 95117487743109)) (node (lf 16040452267) (lf 918817891967795224) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595533) (lf 7527046293573482151976) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192058031) (lf 1144030862041350228) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013723795) (lf 1008913530189774888) (lf 93462515286058) (lf 12013723795)) (node (lf 12282290327) (lf 8855274908481676066840) (lf 12282290327) (lf 12282290327)) (node (lf 1826967) (lf 7527055302971760164908) (lf 1826967) (lf 1826967)) (node (lf 8523817079) (lf 1099000915765919782) (lf 8523817079) (lf 8523817079))) (node (node (lf 85837127663780156267462668) (lf 116556286296099) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125908377215173) (lf 954858784151683100) (lf 125908377215173) (lf 125908377215173)) (node (lf 1827023) (lf 9371864819434403758126) (lf 1827023) (lf 1827023)) (node (lf 3440913) (lf 1044909887320457224) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13745036271623) (lf 3391829) (lf 97866467393556) (lf 13745036271623)) (node (lf 8633913990596238000266) (lf 9371729694952907980816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854109071898132676) (lf 6862972508620426952734) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992018976014504) (lf 8265096210403906191418) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 43433863667727) (lf 878304191582781456) (lf 129756331606096) (lf 43433863667727)) (node (lf 11216124826914795126824) (lf 6346436649659320827928) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132505178546321) (lf 6715425583125804515368) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856946281) (lf 1044957718224109576) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136316053) (lf 954870335466537012) (lf 114354578489392) (lf 117110136316053)) (node (lf 16845856947) (lf 9371900836136794882072) (lf 16845856947) (lf 16845856947)) (node (lf 15101272277) (lf 8264979109117012951084) (lf 15101272277) (lf 15101272277)) (node (lf 8523833403) (lf 129757338239036) (lf 8523833403) (lf 8523833403))) (node (node (lf 1400995) (lf 6420151563962208682000) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 900819985864507420) (lf 13893165191) (lf 13893165191)) (node (lf 1925349) (lf 8264961099116549947444) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 9395732492) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1062926485121531916) (lf 1335431)) (node (lf 56628540203047) (lf 1008885487810871312) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595131529) (lf 1080973869248479260) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 8855364995867386429492) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454313395251101828) (lf 3539297) (lf 1062930883168141332) (lf 7379454313395251101828)) (node (lf 59927477723173) (lf 7600959357463881646096) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125297862) (lf 7822257243650597011486) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315497005) (lf 954873080219074632) (lf 7315497005) (lf 7315497005))) (node (node (lf 9346855575561) (lf 107212987154460) (lf 936838887815643172) (lf 9346855575561)) (node (lf 33538661720085) (lf 6862972505321892069400) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206597) (lf 7600896320263237877800) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856721) (lf 679984) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261021641035644936) (lf 1008908582051905594) (lf 1071964470836232252) (lf 1261021641035644936)) (node (lf 2089147) (lf 774711497837576220) (lf 2089147) (lf 2089147)) (node (lf 1810587) (lf 6715425586424339398702) (lf 1810587) (lf 1810587)) (node (lf 17114783983) (lf 91268592222216) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 9529851918) (lf 4630683653)) (node (lf 57727649128485) (lf 6346436645261274316816) (lf 57727649128485) (lf 57727649128485)) (node (lf 13758980235) (lf 116556286296092) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 9371783759039157452854) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3342703) (lf 114360350015526) (lf 11476885643)) (node (lf 61026184060971) (lf 8855446040869469945872) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750395977) (lf 954849990474891294) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856700463) (lf 8855392031758801862734) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697059465) (lf 900827138461597726) (lf 936839987327270950) (lf 114908697059465)) (node (lf 1396146124410372118) (lf 7379517368183718068248) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 974871) (lf 927833890268758056) (lf 974871) (lf 974871)) (node (lf 8121131061) (lf 122606552842276) (lf 8121131061) (lf 8121131061))) (node (node (lf 2080595979) (lf 112161125761100) (lf 9003083094431732973676) (lf 2080595979)) (node (lf 565315) (lf 918828887084204060) (lf 565315) (lf 565315)) (node (lf 761933) (lf 7379535394676855488558) (lf 761933) (lf 761933)) (node (lf 3326211) (lf 747672308961034248) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 801718803024461838) (lf 2617368583)) (node (lf 32438747504683) (lf 774698308798349328) (lf 32438747504683) (lf 32438747504683)) (node (lf 130306155323595) (lf 8264898036627138740254) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500509225) (lf 1080963974181027894) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 774698310208405636) (lf 3359103) (lf 11945869362) (lf 774698310208405636)) (node (lf 131403384938639) (lf 1080947480969052184) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912858284177) (lf 774711502937882664) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773485263) (lf 1144046255204139120) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15944596496403) (lf 918841537910636588) (lf 1062942977795948586) (lf 15944596496403)) (node (lf 1482921) (lf 8855337958876459368472) (lf 1482921) (lf 1482921)) (node (lf 9076798002143725928598) (lf 8855220876281263800364) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114783987) (lf 14965768240) (lf 17114783987) (lf 17114783987))) (node (node (lf 1288081172555055126) (lf 1144030866671910996) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 8412670172896167502018) (lf 1144009971319816220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 12986944728738600517712) (lf 8265096203806836424750) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277077) (lf 78074720927756) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852274697) (lf 3539285) (lf 127553281785876) (lf 40133852274697)) (node (lf 33538393350187) (lf 7527082309176361648144) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854107422429315212) (lf 6862999530218191224862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960491) (lf 8855446063959214129210) (lf 7449960491) (lf 7449960491))) (node (node (lf 87420906365063) (lf 1008913528579162128) (lf 134155988795496) (lf 87420906365063)) (node (lf 1466419) (lf 6862945483724127797272) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 7600869298665473605672) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584211049) (lf 9395920908) (lf 7584211049) (lf 7584211049))) (node (node (lf 954862087250813074) (lf 1008913530995081268) (lf 134148203708464) (lf 954862087250813074)) (node (lf 138001260109995) (lf 1080947481506611224) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272217) (lf 900814491527741484) (lf 15101272217) (lf 15101272217)) (node (lf 16846315707) (lf 134155384815676) (lf 16846315707) (lf 16846315707))) (node (node (lf 88255274414894044227608610) (lf 7600743184681767469072) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 40136939708425) (lf 1008906378532012060) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 7822257255745224917044) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 129751768203276) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90117) (lf 3227941) (lf 8560027917512914272268) (lf 90117)) (node (lf 99517413499013) (lf 9371630615761105649680) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259970569) (lf 918836583665713180) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925315) (lf 7822320306140008218676) (lf 1925315) (lf 1925315))) (node (node (lf 84122371432583) (lf 3490135) (lf 9002749779680795328532) (lf 84122371432583)) (node (lf 59926403964965) (lf 810727105817378832) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465414) (lf 8855247890182446678046) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 1144016568390189114) (lf 16846282987) (lf 16846282987))) (node (node (lf 113811198713999) (lf 878288798956634136) (lf 7674593222366639472676) (lf 113811198713999)) (node (lf 8929061901273753084066) (lf 8264898033328603856920) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 942163) (lf 9371756729744811786280) (lf 942163) (lf 942163)) (node (lf 62129722695761) (lf 116007872462860) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3691192343) (lf 918841538581725238) (lf 1099005860212703280) (lf 3691192343)) (node (lf 33539064438813) (lf 810734797835190300) (lf 33539064438813) (lf 33539064438813)) (node (lf 761883) (lf 8855364991469339918380) (lf 761883) (lf 761883)) (node (lf 8255283261) (lf 1099008066416705644) (lf 8255283261) (lf 8255283261)))) (node (node (node (lf 1335443) (lf 3211569) (lf 1044912086343712780) (lf 1335443)) (node (lf 8486285992611741450374) (lf 6420178585559972954128) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8560262142083443769540) (lf 1008918473160097820) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 954862085102796852) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3211625) (lf 9003056024455457079316) (lf 1006739467)) (node (lf 130303739125925) (lf 9371846788543219826704) (lf 130303739125925) (lf 130303739125925)) (node (lf 1712209) (lf 7822320294045380313118) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 8855365009061525962828) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 44533509398543) (lf 113262784528412) (lf 9002812838871671652388) (lf 44533509398543)) (node (lf 11363716799950764670996) (lf 9371729699350954491928) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 9002984002601856041108) (lf 9371783751342576058408) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507124957392) (lf 1826876) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1261056275853246472) (lf 1144021520219095098) (lf 1098992666072973372) (lf 1261056275853246472)) (node (lf 2089135) (lf 900812289282998300) (lf 2089135) (lf 2089135)) (node (lf 2056395) (lf 7822230230848925761582) (lf 2056395) (lf 2056395)) (node (lf 8523817073) (lf 107761266884616) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 13221568645) (lf 3178813) (lf 129751902421006) (lf 13221568645)) (node (lf 92919941079177) (lf 7822176171160722800656) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921869) (lf 131949449314332) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257831) (lf 9371864823832450269238) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143965709) (lf 3424633) (lf 11408998442) (lf 42333143965709)) (node (lf 61026049810471) (lf 1143993478646005776) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843418129) (lf 1080950780041494558) (lf 62127843418129) (lf 62127843418129)) (node (lf 110621361578709332567834670) (lf 9372026966613175435342) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 114358941237384) (lf 1008913529518686238) (lf 882796790993616934) (lf 114358941237384)) (node (lf 12282388647) (lf 819738703118647320) (lf 12282388647) (lf 12282388647)) (node (lf 2023641) (lf 8855446054063609479208) (lf 2023641) (lf 2023641)) (node (lf 134706416615636) (lf 122606686961702) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12550627467) (lf 1080977173353726030) (lf 12550627467) (lf 12550627467)) (node (lf 46734412161093) (lf 94566053412892) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832804045) (lf 9371783754641110941742) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 74770817613832) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10134610055) (lf 3359055) (lf 1071934784022216718) (lf 10134610055)) (node (lf 129204361732267) (lf 7379481334988652527632) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724033677) (lf 7379472335485979164702) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 900822188109135930) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 918828891648401540) (lf 3506559) (lf 15838576700) (lf 918828891648401540)) (node (lf 62125695688749) (lf 7379409281792660979736) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579145) (lf 7379481348182792060968) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762366017742) (lf 1004392885984198664) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801155093) (lf 1008901984982138926) (lf 1044928579018129450) (lf 46732801155093)) (node (lf 33539064487979) (lf 9371864807339775852568) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973385241) (lf 8264952087519248678956) (lf 5973385241) (lf 5973385241)) (node (lf 8121131113) (lf 1099000916571226162) (lf 8121131113) (lf 8121131113))) (node (node (lf 999886538786652302) (lf 1144037463741677664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 927840484519739420) (lf 1630279) (lf 1630279)) (node (lf 123709958095056) (lf 1008901982096457774) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490073) (lf 666609714691473420) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 765688905688498188) (lf 1106053)) (node (lf 8412526040113757855906) (lf 810727101253779472) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135754527527676485877768) (lf 1080966172666970140) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1597603) (lf 7822338320538517733428) (lf 1597603) (lf 1597603))) (node (node (lf 92918464454789) (lf 3440987) (lf 81367887380500) (lf 92918464454789)) (node (lf 33538393350181) (lf 819734305072136208) (lf 33538393350181) (lf 33538393350181)) (node (lf 100949364644899552838074382) (lf 7822239229252087496734) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 918844283200045128) (lf 15772246187) (lf 15772246187))) (node (node (lf 6420178585566483398790) (lf 954870333587488792) (lf 765702100633337892) (lf 6420178585566483398790)) (node (lf 1482805) (lf 6420241640352802766872) (lf 1482805) (lf 1482805)) (node (lf 1728659) (lf 7600878305864728363048) (lf 1728659) (lf 1728659)) (node (lf 7584161873) (lf 116008006680590) (lf 7584161873) (lf 7584161873))) (node (node (lf 10268893319) (lf 1080971125167358006) (lf 1071954575231516722) (lf 10268893319)) (node (lf 4094074925) (lf 918821190502694940) (lf 4094074925) (lf 4094074925)) (node (lf 614427) (lf 9371900847131911159852) (lf 614427) (lf 614427)) (node (lf 7852630077) (lf 78074452492296) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 872488965) (lf 3375413) (lf 8707745985290935238668) (lf 872488965)) (node (lf 26940786663461) (lf 7379409277394614468624) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 954876376337989660) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 9371954894725486215220) (lf 15906676901) (lf 15906676901))) (node (node (lf 9597722763) (lf 3178861) (lf 11006345252) (lf 9597722763)) (node (lf 129753983303844) (lf 918813496874467344) (lf 129753983303844) (lf 129753983303844)) (node (lf 44535523155985) (lf 7822338308443889827870) (lf 44535523155985) (lf 44535523155985)) (node (lf 1080994218402152620) (lf 8855446073854818779212) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 44533509398537) (lf 123158389325852) (lf 1062939679261163556) (lf 44533509398537)) (node (lf 134702322573477) (lf 7527082313574408159256) (lf 134702322573477) (lf 134702322573477)) (node (lf 974937) (lf 9371846801737359360040) (lf 974937) (lf 974937)) (node (lf 16846332147) (lf 15571083368) (lf 16846332147) (lf 16846332147))) (node (node (lf 10268876937) (lf 1008916280780783688) (lf 1071986461069115452) (lf 10268876937)) (node (lf 17114292407) (lf 1080956277062172700) (lf 17114292407) (lf 17114292407)) (node (lf 6510321749) (lf 9371756733043346669614) (lf 6510321749) (lf 6510321749)) (node (lf 991329) (lf 134149546344456) (lf 991329) (lf 991329)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 738668408241160206) (lf 11074183301)) (node (lf 128104447402121) (lf 9371702673355143708688) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162573) (lf 6420223629252828135454) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 8265096208204882935862) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 491568) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 819738698689249304) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192721) (lf 6715389554328785485864) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090799) (lf 9371954912317672259668) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10134659219) (lf 1144021518340046878) (lf 1071947978161750054) (lf 10134659219)) (node (lf 12282388647) (lf 7600896311467144855576) (lf 12282388647) (lf 12282388647)) (node (lf 1728663) (lf 9372026945722454507560) (lf 1728663) (lf 1728663)) (node (lf 1103514964915290292) (lf 1044926379995062310) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10478164980977407000588) (lf 1008922875703066708) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115943859833552900) (lf 900815587817930780) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1040479) (lf 8265060175009817395246) (lf 1040479) (lf 1040479)) (node (lf 3195149) (lf 801715504489578504) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 90169885884436) (lf 13356032135)) (node (lf 6862972516324592599178) (lf 8264925050528321617936) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793800333) (lf 774706005379743774) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461608) (lf 7822347331036307374138) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 43433863553039) (lf 878288798419763216) (lf 127556503011396) (lf 43433863553039)) (node (lf 62125695672361) (lf 8855148807692109463576) (lf 62125695672361) (lf 62125695672361)) (node (lf 132505178579089) (lf 8855220874082240544808) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762097385646) (lf 1004400582565707784) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83418980840616371454885892) (lf 900827139937992756) (lf 9003074050948594499626) (lf 83418980840616371454885892)) (node (lf 11585104750433446215706) (lf 8265096191712208519192) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 8120901705) (lf 7822239236948668891180) (lf 8120901705) (lf 8120901705)) (node (lf 1040507) (lf 127557509644348) (lf 1040507) (lf 1040507))) (node (node (lf 417827) (lf 139651063988344) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 98964099989532) (lf 15503794375) (lf 15503794375)) (node (lf 876647) (lf 1144009971320422446) (lf 876647) (lf 876647)) (node (lf 3440925) (lf 93467883945996) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3326247) (lf 76969840869388) (lf 1597573)) (node (lf 1368103) (lf 918813493921284112) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 927851479636181020) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852597349) (lf 9371864822732938641460) (lf 7852597349) (lf 7852597349))) (node (node (lf 110512261177481) (lf 3408225) (lf 9002812830075578630164) (lf 110512261177481)) (node (lf 59927477755949) (lf 837748703581650960) (lf 59927477755949) (lf 59927477755949)) (node (lf 131405666967695) (lf 9371765731446508404766) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194605) (lf 927851482454802504) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600842271574581174406) (lf 1143997876691820568) (lf 801730896981262372) (lf 7600842271574581174406)) (node (lf 29140480991253) (lf 774702706844860440) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 9371765736944066543656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 116008409333780) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159239) (lf 918841538850160698) (lf 936856480001851452) (lf 12282159239)) (node (lf 1532087) (lf 1080950779503951900) (lf 1532087) (lf 1532087)) (node (lf 1810643) (lf 1080958476622889004) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 81372987424776) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 90169483231246) (lf 2483134469)) (node (lf 57727649128487) (lf 8855148803294062952464) (lf 57727649128487) (lf 57727649128487)) (node (lf 5167996939) (lf 1144027563506122780) (lf 5167996939) (lf 5167996939)) (node (lf 9003074085041038983332) (lf 8264979114614571089974) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10403045515) (lf 3162479) (lf 134151425392676) (lf 10403045515)) (node (lf 1433647) (lf 8265096187314162008080) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 927828392710619166) (lf 62128917192783) (lf 62128917192783)) (node (lf 1080994217999302828) (lf 9372026965513663807564) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10035389090457605734408) (lf 139651063988252) (lf 765703199339659302) (lf 10035389090457605734408)) (node (lf 134702322458773) (lf 810731503863889944) (lf 134702322458773) (lf 134702322458773)) (node (lf 679959) (lf 918826691014000680) (lf 679959) (lf 679959)) (node (lf 7852679221) (lf 122606552743972) (lf 7852679221) (lf 7852679221))) (node (node (lf 2080612379) (lf 954875284275494988) (lf 9003074065242245660740) (lf 2080612379)) (node (lf 17114259631) (lf 810742494416699420) (lf 17114259631) (lf 17114259631)) (node (lf 6241820749) (lf 8855256906177794457646) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 8560027915313891016712) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 765690006005432334) (lf 1006706695)) (node (lf 15637749897) (lf 7527046280379342618640) (lf 15637749897) (lf 15637749897)) (node (lf 100344827939109294114947084) (lf 7379454321087469649950) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642313) (lf 8855446061760190873654) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112709673787525) (lf 3416479) (lf 15838576688) (lf 112709673787525)) (node (lf 131403384971407) (lf 927825091356753944) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858316945) (lf 7822194198753371848744) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735759) (lf 1080987063925211232) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12013756563) (lf 1080956280485314600) (lf 882798990016774186) (lf 12013756563)) (node (lf 1499317) (lf 837753101628162072) (lf 1499317) (lf 1499317)) (node (lf 2023623) (lf 7600842279266732589100) (lf 2023623) (lf 2023623)) (node (lf 8121147447) (lf 122606955397162) (lf 8121147447) (lf 8121147447))) (node (node (lf 10478164998020038557708) (lf 116559172272212) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 117111478853765) (lf 1008901980485435420) (lf 117111478853765) (lf 117111478853765)) (node (lf 2089183) (lf 7822347324439237607470) (lf 2089183) (lf 2089183)) (node (lf 3457297) (lf 1062924286098374664) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541666164743) (lf 3424597) (lf 9932603412) (lf 22541666164743)) (node (lf 8633913991695749628042) (lf 6715425569931664982032) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8117504253868195217548) (lf 7822203200455068467230) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 8855392020763685584954) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365067) (lf 900827137522073616) (lf 134154378182736) (lf 87420906365067)) (node (lf 91882494582086001678942224) (lf 6420223625954293252120) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132506252353681) (lf 6862999535715749363752) (lf 132506252353681) (lf 132506252353681)) (node (lf 7584211053) (lf 1062972116733624328) (lf 7584211053) (lf 7584211053))) (node (node (lf 117110136283269) (lf 1008905279020367907) (lf 127550328635440) (lf 117110136283269)) (node (lf 12550758555) (lf 8855446045267516456984) (lf 12550758555) (lf 12550758555)) (node (lf 14564368585) (lf 837764096744439852) (lf 14564368585) (lf 14564368585)) (node (lf 17114816755) (lf 130856044576828) (lf 17114816755) (lf 17114816755))) (node (node (lf 1466531) (lf 6641512492847125954576) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 918834384642424860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990885) (lf 8855256909476329340980) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 107761535320076) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1098955282677366796) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 1080943082922541072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668971721) (lf 109959216431132) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693605) (lf 927840487338524724) (lf 7315693605) (lf 7315693605))) (node (node (lf 7379454317793297612932) (lf 3162467) (lf 1098959680723976212) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 7822320286348798918672) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 8264979101420431556638) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016382146554406048989228) (lf 9371900862525073948744) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175854093) (lf 98966985670684) (lf 1044925280483147812) (lf 26939175854093)) (node (lf 64325524299813) (lf 7379481339386699038744) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470204565) (lf 7822257249148155150376) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587536) (lf 778288) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330573011789929414664) (lf 1008913531397734458) (lf 1098986069003108412) (lf 10330573011789929414664)) (node (lf 1499311) (lf 783718697226534940) (lf 1499311) (lf 1499311)) (node (lf 1827019) (lf 6862999539014284247086) (lf 1827019) (lf 1827019)) (node (lf 1148555360443678942) (lf 93467615510536) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 9529950222) (lf 4630814725)) (node (lf 57727112224777) (lf 6420223621556246741008) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 1144030862041055260) (lf 15772278987) (lf 15772278987)) (node (lf 7449927719) (lf 900819989085880374) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624500363) (lf 3482023) (lf 129753513033766) (lf 13624500363)) (node (lf 26941189316623) (lf 1008885489422041104) (lf 26941189316623) (lf 26941189316623)) (node (lf 62127843418185) (lf 9371900839435329765406) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324303) (lf 954876378753957966) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114908697043081) (lf 918841536971112478) (lf 1044926379994775590) (lf 114908697043081)) (node (lf 1396180759362289702) (lf 7527091320773662916632) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 103367511432038938879508502) (lf 8265096200508301541416) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 66528305913909) (lf 1044957720103157796) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3959676955) (lf 112163273244748) (lf 3959676955) (lf 3959676955)) (node (lf 1614019) (lf 927836086473162780) (lf 1614019) (lf 1614019)) (node (lf 6241755165) (lf 7527109347266800336942) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 7674593206973476683784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3457353) (lf 882783596854083598) (lf 9597689991)) (node (lf 90067113590792198824411146) (lf 9371720687753653223440) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 8855193846986918133790) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205487820840) (lf 9372026953419035902006) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 918813498284261508) (lf 3383707) (lf 134152364916786) (lf 918813498284261508)) (node (lf 16040452239) (lf 83570937004056) (lf 16040452239) (lf 16040452239)) (node (lf 132506252353743) (lf 9371720700947792756776) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773485231) (lf 1004379691844468744) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190509587) (lf 1008913530458210348) (lf 1098971775351783466) (lf 46731190509587)) (node (lf 1482905) (lf 900803496411463704) (lf 1482905) (lf 1482905)) (node (lf 1777753) (lf 783720901215895596) (lf 1777753) (lf 1777753)) (node (lf 16577880247) (lf 127558314950704) (lf 16577880247) (lf 16577880247))) (node (node (lf 1288081172555055118) (lf 1080987068958376032) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 7822338331541218279556) (lf 819754091852234780) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 123709890961617) (lf 8855392014166615818286) (lf 123709890961617) (lf 123709890961617)) (node (lf 3375385) (lf 639588116927201292) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 134150351650836) (lf 40134926016521)) (node (lf 26941055131661) (lf 7600869285471334072336) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898083468) (lf 7379508364282998194206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 1008908579166224442) (lf 16040960235) (lf 16040960235))) (node (node (lf 96216999387271) (lf 1080971122617221136) (lf 130857722298476) (lf 96216999387271)) (node (lf 32439284441139) (lf 7379454317788934766616) (lf 32439284441139) (lf 32439284441139)) (node (lf 8855446076609906966672) (lf 7822230227550390878248) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856913489) (lf 14966423564) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087049461892) (lf 98964099989539) (lf 1044942872669356080) (lf 954862087049461892)) (node (lf 1126002723126591642) (lf 9372026936926361485336) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564270233) (lf 9371846803936382615596) (lf 14564270233) (lf 14564270233)) (node (lf 16846250171) (lf 1098986069003329604) (lf 16846250171) (lf 16846250171))) (node (node (lf 88255274378863047984037892) (lf 7822104113566684741648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 1080963973643681820) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990887) (lf 8264979113515059462196) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 134149814779916) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548869) (lf 3260709) (lf 8707601870102859120652) (lf 548869)) (node (lf 125906229502117) (lf 711647907975233552) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874249) (lf 927843783054671900) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925283) (lf 8265042163909842763828) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370119) (lf 3539287) (lf 747678906030800916) (lf 110511187370119)) (node (lf 33538124898317) (lf 9371756716550672252944) (lf 33538124898317) (lf 33538124898317)) (node (lf 100948774286038799349235726) (lf 810734802398773278) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 7600977402648716738632) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124955787) (lf 900827138058944536) (lf 8560036937906308562980) (lf 113810124955787)) (node (lf 8929043885775664726162) (lf 8855193843688383250456) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1745107) (lf 6863008542915004121128) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 765690007548936206) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691241495) (lf 927848737836482614) (lf 1071986461069115440) (lf 3691241495)) (node (lf 4094124077) (lf 819741997224149020) (lf 4094124077) (lf 4094124077)) (node (lf 680011) (lf 927836089292013612) (lf 680011) (lf 680011)) (node (lf 958573) (lf 76974940848136) (lf 958573) (lf 958573)))) (node (node (node (lf 1597587) (lf 3244337) (lf 1062926485121630220) (lf 1597587)) (node (lf 8486322021408760414342) (lf 6641539514444890226704) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7969930299079227113608) (lf 1080976068271767580) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 9371900851529957670964) (lf 15638241445) (lf 15638241445))) (node (node (lf 2885787659) (lf 3228009) (lf 93469494558756) (lf 2885787659)) (node (lf 130303739125901) (lf 7600977371862391160848) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523156041) (lf 8855337962174994251806) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057823917) (lf 8265096220299510841420) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26939175837705) (lf 116559171977244) (lf 882795691481989156) (lf 26939175837705)) (node (lf 12148170917) (lf 6715425574329711493144) (lf 12148170917) (lf 12148170917)) (node (lf 9003002017000365523092) (lf 7527172394363048755240) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132506990739664) (lf 13154017348) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 84122774184073) (lf 918844288233209928) (lf 1062977062656868412) (lf 84122774184073)) (node (lf 2089119) (lf 918826688060915740) (lf 2089119) (lf 2089119)) (node (lf 1663131) (lf 8264952088618760306734) (lf 1663131) (lf 1663131)) (node (lf 8523817057) (lf 114358336749576) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 130851414065166) (lf 10000375941)) (node (lf 128104447402149) (lf 8264898028930557345808) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 1144046255204073500) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577847527) (lf 7822347328837284118582) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 3449251) (lf 114360618450986) (lf 42334217707533)) (node (lf 61026049810447) (lf 711652306021744664) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192777) (lf 9372026940224896368670) (lf 62128917192777) (lf 62128917192777)) (node (lf 110620845065368920025317422) (lf 1144027563506466894) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 114358941221000) (lf 1080971123556745246) (lf 936839987327369254) (lf 114358941221000)) (node (lf 12282388631) (lf 9371765728147973521432) (lf 12282388631) (lf 12282388631)) (node (lf 1777815) (lf 1008898683561574440) (lf 1777815) (lf 1777815)) (node (lf 134706416615604) (lf 1004400584578973734) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 837756402512576650) (lf 113260637388878) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926090784102505085681668) (lf 810743593928343580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123160135106764) (lf 900815591039369262) (lf 123160135106764) (lf 123160135106764)) (node (lf 3293449) (lf 882780298319101960) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3408207) (lf 1098956382189092878) (lf 11208351879)) (node (lf 129205167038635) (lf 7527055287578597376016) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306960662733) (lf 7822194193255813709854) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388457) (lf 9371846811632964010042) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171471) (lf 3539327) (lf 15972810812) (lf 1171471)) (node (lf 26941189333009) (lf 7526983234382605828120) (lf 26941189333009) (lf 26941189333009)) (node (lf 114912724066449) (lf 7527055300772736909352) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372026984762366017710) (lf 1004393985495842824) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46731190509573) (lf 1008913530592428078) (lf 1062942977796046890) (lf 46731190509573)) (node (lf 33539064487963) (lf 7822347312344609701912) (lf 33539064487963) (lf 33539064487963)) (node (lf 6510288969) (lf 8855247897879028072492) (lf 6510288969) (lf 6510288969)) (node (lf 8121032793) (lf 116011630624828) (lf 8121032793) (lf 8121032793))) (node (node (lf 303139) (lf 131954482544752) (lf 303139) (lf 303139)) (node (lf 5302198343) (lf 954862082686615580) (lf 5302198343) (lf 5302198343)) (node (lf 123709958062288) (lf 9371954891426951331886) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522841) (lf 8707529812508821061644) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 765688906493804556) (lf 1138821)) (node (lf 8412490009117514285188) (lf 819734300642738192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485861384) (lf 102262634922012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 8265060178308352278580) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110511187370117) (lf 3490139) (lf 1044916484390125588) (lf 110511187370117)) (node (lf 26941055082509) (lf 9371765723749927010320) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912858300559) (lf 8264961087021922041886) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023324234301610) (lf 9371864833728054919240) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7600770206283894702214) (lf 1008913529116033048) (lf 7674611236765148987428) (lf 7600770206283894702214)) (node (lf 33538661834789) (lf 7379472332187444281368) (lf 33538661834789) (lf 33538661834789)) (node (lf 1744981) (lf 7822239234749645635624) (lf 1744981) (lf 1744981)) (node (lf 7584161841) (lf 122605076447246) (lf 7584161841) (lf 7584161841))) (node (node (lf 12282175639) (lf 100066497855542) (lf 1098976173398392882) (lf 12282175639)) (node (lf 4094074909) (lf 927828389891653660) (lf 4094074909) (lf 4094074909)) (node (lf 1007643) (lf 8855446056262632734764) (lf 1007643) (lf 1007643)) (node (lf 14020074998952721350716) (lf 6124958618387998687240) (lf 14020074998952721350716) (lf 14020074998952721350716)))) (node (node (node (lf 1409359877) (lf 3506485) (lf 8707908114877520871436) (lf 1409359877)) (node (lf 22542605918217) (lf 7526983229984559317008) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 1008919572671741980) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 1080962874669400116) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403029131) (lf 3195245) (lf 114360215797796) (lf 10403029131)) (node (lf 1062944631225090188) (lf 9371864802941729341456) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412361) (lf 8265060166213724373022) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855504637150434525356) (lf 1008918474770874444) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10035389073414974177288) (lf 131954482479132) (lf 1071946878650122276) (lf 10035389073414974177288)) (node (lf 12148056213) (lf 7822230218754297856024) (lf 12148056213) (lf 12148056213)) (node (lf 729111) (lf 7822338313941447966760) (lf 729111) (lf 729111)) (node (lf 16443662515) (lf 1004393987374891044) (lf 16443662515) (lf 16443662515))) (node (node (lf 14563877001) (lf 1080973874818842696) (lf 1099008059235991612) (lf 14563877001)) (node (lf 12550791327) (lf 92367030124572) (lf 12550791327) (lf 12550791327)) (node (lf 6510321741) (lf 6863008546213539004462) (lf 6510321741) (lf 6510321741)) (node (lf 925793) (lf 6125057697579801018376) (lf 925793) (lf 925793)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 747675607495917582) (lf 13221666949)) (node (lf 11342749833) (lf 6420241635954756255760) (lf 11342749833) (lf 11342749833)) (node (lf 59928551661581) (lf 6641584558137745408030) (lf 59928551661581) (lf 59928551661581)) (node (lf 9076870068535266164902) (lf 8855392018564662329398) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743115) (lf 3219847) (lf 13153894448) (lf 95117487743115)) (node (lf 131403384971431) (lf 837753097467166744) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858317001) (lf 6862963506918730334248) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735783) (lf 1080980466855444564) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403094675) (lf 878296496611885096) (lf 1098969576328626214) (lf 10403094675)) (node (lf 12282388631) (lf 7822257240352062128152) (lf 12282388631) (lf 12282388631)) (node (lf 1827015) (lf 1144006672785539112) (lf 1827015) (lf 1827015)) (node (lf 134705476960436) (lf 1044957720237375526) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 10478164998020038606868) (lf 1008922877850550356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 117111747322053) (lf 918829986595848220) (lf 117111747322053) (lf 117111747322053)) (node (lf 778271) (lf 8855355985369596788782) (lf 778271) (lf 778271)) (node (lf 3244301) (lf 882780298319200264) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 91269397528596) (lf 7305658333200028598407)) (node (lf 8633913991695816810658) (lf 8855220860888101011472) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 130305886822541) (lf 9371720695450234617886) (lf 130305886822541) (lf 130305886822541)) (node (lf 1049465172316979368) (lf 927843785873408058) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 25840603750411) (lf 878297594512916496) (lf 129755526299716) (lf 25840603750411)) (node (lf 62125695672337) (lf 711652312061558808) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353737) (lf 783718702192640040) (lf 132506252353737) (lf 132506252353737)) (node (lf 9372022478413690945710) (lf 116007604027400) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117108257235091) (lf 918841538447507508) (lf 97860561813552) (lf 117108257235091)) (node (lf 12550824107) (lf 8855392002071987912728) (lf 12550824107) (lf 12550824107)) (node (lf 5973286937) (lf 8264961094718503436332) (lf 5973286937) (lf 5973286937)) (node (lf 1007675) (lf 127558314950716) (lf 1007675) (lf 1007675))) (node (node (lf 1351843) (lf 5829855753602429288464) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 1144013269854748700) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 6863008549512073887796) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 9395634188) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3457321) (lf 882782497342357516) (lf 1138823)) (node (lf 30239724216359) (lf 927820693310242832) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 954873077803057180) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258181) (lf 7822347327737772490804) (lf 7047258181) (lf 7047258181))) (node (node (lf 6198790635083801870468) (lf 3440993) (lf 882786895388966932) (lf 6198790635083801870468)) (node (lf 59926672416781) (lf 9371783738148436525072) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405532717199) (lf 7379535385880762466334) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722466349) (lf 8265096218100487585864) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7600842271574514024582) (lf 1143997876692082712) (lf 90163980402724) (lf 7600842271574514024582)) (node (lf 64324987412517) (lf 9371720692151699734552) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 7379535391378320605224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107217) (lf 14966620196) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6715326495144419672198) (lf 927848738104918074) (lf 1044942872669356092) (lf 6715326495144419672198)) (node (lf 1532079) (lf 86869471903772) (lf 1532079) (lf 1532079)) (node (lf 1810635) (lf 9372026947921477763116) (lf 1810635) (lf 1810635)) (node (lf 17114816759) (lf 666607515668217864) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 91268994875406) (lf 4630618117)) (node (lf 57727112241161) (lf 711647914015047696) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893214411) (lf 1008922871206674460) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 8855274924974350483510) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3211631) (lf 11140464678) (lf 11476787339)) (node (lf 26941189349415) (lf 954842293893496848) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412305) (lf 8265096195010743402526) (lf 53331750412305) (lf 53331750412305)) (node (lf 1957999) (lf 1144026463994839116) (lf 1957999) (lf 1957999))) (node (node (lf 79724190736521) (lf 878300893987373086) (lf 765703200144965670) (lf 79724190736521)) (node (lf 1098977826827436180) (lf 9371756720948718764056) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 778311) (lf 9371864816135868874792) (lf 778311) (lf 778311)) (node (lf 64329148440629) (lf 1004400584444756004) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3959660571) (lf 1008918479804039244) (lf 9003074085033454960744) (lf 3959660571)) (node (lf 17114259615) (lf 819749693805658140) (lf 17114259615) (lf 17114259615)) (node (lf 761941) (lf 819750797746552878) (lf 761941) (lf 761941)) (node (lf 3260675) (lf 8707601867903835865096) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617319431) (lf 3375433) (lf 78069352497166) (lf 2617319431)) (node (lf 1044928033423917192) (lf 8264916043329066860560) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939107644646129676) (lf 7600815249972386922526) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 66528037642281) (lf 1008906380142968886) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112711552868493) (lf 3441021) (lf 15972810800) (lf 112711552868493)) (node (lf 11745419407) (lf 954846689523630104) (lf 11745419407) (lf 11745419407)) (node (lf 123709085573321) (lf 8264916056523206393896) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203907735727) (lf 9372026976508780085344) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7748434236364146507923) (lf 92369916461096) (lf 936842186350526506) (lf 7748434236364146507923)) (node (lf 1499305) (lf 9371783742546483036184) (lf 1499305) (lf 1499305)) (node (lf 1630359) (lf 7822203208151649861676) (lf 1630359) (lf 1630359)) (node (lf 7986896951) (lf 122606955495466) (lf 7986896951) (lf 7986896951))) (node (node (lf 1302559) (lf 116556286296131) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 1080959575597105180) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826975) (lf 927837188803641390) (lf 1826975) (lf 1826975)) (node (lf 3490065) (lf 1071931485487333384) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13745036271621) (lf 3473749) (lf 107762072190996) (lf 13745036271621)) (node (lf 1417261) (lf 6862999522521609830416) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 8264925058224903012382) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 954865383637680186) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387275) (lf 918841536031588368) (lf 129757942218856) (lf 96216999387275)) (node (lf 11216124826914795094032) (lf 6641584554839210524696) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855446076609906966728) (lf 7379508369780556333096) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946257) (lf 1099000913752653832) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 810731505810817156) (lf 1008905283517022260) (lf 129749620326448) (lf 810731505810817156)) (node (lf 16845856939) (lf 1008889887468552216) (lf 16845856939) (lf 16845856939)) (node (lf 14564368537) (lf 7822320301741961707564) (lf 14564368537) (lf 14564368537)) (node (lf 17114816747) (lf 130856849883196) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351717) (lf 6715299469142098378768) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 927841584031383580) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 819754096281436212) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 114358605185036) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3326251) (lf 9002812825677532119052) (lf 1204363)) (node (lf 127005338427527) (lf 79172890492944) (lf 127005338427527) (lf 127005338427527)) (node (lf 119311039013001) (lf 1144024264971190300) (lf 119311039013001) (lf 119311039013001)) (node (lf 6778560549) (lf 9371873829932193398836) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454317793767399558) (lf 3195235) (lf 7674728321559367811092) (lf 7379454317793767399558)) (node (lf 59927477723149) (lf 8265042144118633463824) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125297806) (lf 8855274911780210950174) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873101) (lf 1080973869785677896) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898509) (lf 107214866432028) (lf 1062939679261065252) (lf 44531361898509)) (node (lf 64325524299797) (lf 7822203197156533583896) (lf 64325524299797) (lf 64325524299797)) (node (lf 9003002018649834406084) (lf 8264979106917989695528) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124990184) (lf 1826864) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1261056275853262868) (lf 1080971125435793466) (lf 1044949469739221052) (lf 1261056275853262868)) (node (lf 1499295) (lf 810740295393411100) (lf 1499295) (lf 1499295)) (node (lf 2056415) (lf 7379508373079091216430) (lf 2056415) (lf 2056415)) (node (lf 1040505) (lf 9127198728) (lf 1040505) (lf 1040505)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 107761669537806) (lf 9463472261)) (node (lf 57727649128457) (lf 6641584550441164013584) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893197963) (lf 1080987063388209180) (lf 13893197963) (lf 13893197963)) (node (lf 16040927463) (lf 7822338321638029361206) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 130853024677926) (lf 7453250302387237781643)) (node (lf 61026184060967) (lf 9371954874934276915216) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388905489) (lf 8855446048566051340318) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438291535) (lf 9371900865823608832078) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 79724123619464) (lf 927848736225869854) (lf 1098969576328527910) (lf 79724123619464)) (node (lf 1396180759362289686) (lf 7822239225953552613400) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1777875) (lf 8855392010868080934952) (lf 1777875) (lf 1777875)) (node (lf 7852433461) (lf 1062972118612672548) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671579275) (lf 1144026468625399884) (lf 10671579275) (lf 10671579275)) (node (lf 1630403) (lf 954857684640038940) (lf 1630403) (lf 1630403)) (node (lf 761885) (lf 7822257252446690033710) (lf 761885) (lf 761885)) (node (lf 3514795) (lf 8560036922513145774088) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3375437) (lf 936826793187835918) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 6641611572038928285712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 756691606870229022) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807456308923179341512744) (lf 1144014369366933558) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 13153894460) (lf 7527046280383705464964)) (node (lf 1071952929991475342) (lf 1143997876691763224) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085573265) (lf 6641611585233067819048) (lf 123709085573265) (lf 123709085573265)) (node (lf 140203773452495) (lf 1004384089891045384) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 15944596496389) (lf 1080971124496269356) (lf 801734196187250730) (lf 15944596496389)) (node (lf 1384601) (lf 9371846792941266337816) (lf 1384601) (lf 1384601)) (node (lf 6510288981) (lf 9371729710346070769708) (lf 6510288981) (lf 6510288981)) (node (lf 17114783975) (lf 129757338239024) (lf 17114783975) (lf 17114783975))) (node (node (lf 1288081172555022350) (lf 123156242038880) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8412634141899923931268) (lf 837768490630152220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764496) (lf 954858786567913518) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408153) (lf 81373255860236) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40134926082057) (lf 3408215) (lf 738671705970737172) (lf 40134926082057)) (node (lf 59926672416811) (lf 7822230214356251344912) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695823) (lf 7527082316872943042590) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 9371954898024021098554) (lf 16846266603) (lf 16846266603))) (node (node (lf 113809185431687) (lf 107212048367632) (lf 6272640672762163413028) (lf 113809185431687)) (node (lf 92487031319405306755432466) (lf 7527028270378879615000) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8855446076609906933904) (lf 8264952085320225423400) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856913457) (lf 950349690724188172) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087250813060) (lf 98966986227764) (lf 1062957271447273520) (lf 954862087250813060)) (node (lf 33539064504365) (lf 1143997876692516888) (lf 33539064504365) (lf 33539064504365)) (node (lf 778333) (lf 8855355984270085161004) (lf 778333) (lf 778333)) (node (lf 1144052310303654074) (lf 1044957723055947856) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 88255274414891845003001860) (lf 8264825971336519286800) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 100063611633692) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892547) (lf 8855274923874838855732) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 6272631652368769122316) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3309861) (lf 9002749775282748817420) (lf 90119)) (node (lf 125905692565637) (lf 756683904920027152) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485877828) (lf 954865381221548060) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990851) (lf 8855337974269622157364) (lf 1990851) (lf 1990851))) (node (node (lf 110512261111943) (lf 3359067) (lf 765693303735009300) (lf 110512261111943)) (node (lf 59927477723179) (lf 6863008529720864587792) (lf 59927477723179) (lf 59927477723179)) (node (lf 100949364644900102929465358) (lf 9371756724247253647390) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 8265060189303468556360) (lf 16040943787) (lf 16040943787))) (node (node (lf 113810124955783) (lf 918841536568459288) (lf 9002758795676143108132) (lf 113810124955783)) (node (lf 8929061900174174208146) (lf 756688308335345688) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728707) (lf 7379517376979811090472) (lf 1728707) (lf 1728707)) (node (lf 7584194641) (lf 78070896001038) (lf 7584194641) (lf 7584194641))) (node (node (lf 10268893331) (lf 1008906383028650038) (lf 1099008059235991600) (lf 10268893331)) (node (lf 4094124061) (lf 837756396002066460) (lf 4094124061) (lf 4094124061)) (node (lf 679963) (lf 8855392013067104190508) (lf 679963) (lf 679963)) (node (lf 958525) (lf 630578718649188360) (lf 958525) (lf 958525)))) (node (node (node (lf 7158066364012550996100) (lf 3326257) (lf 1071933684510588940) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 6715326490739862650896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560226109437932765320) (lf 112158239719452) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 8855446060660679245876) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3309929) (lf 11006246948) (lf 2885804043)) (node (lf 130303739076749) (lf 8265060158517142978576) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 900806794946347038) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 954875279242330188) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361882121) (lf 116561319460892) (lf 936838887815741476) (lf 44531361882121)) (node (lf 12148170901) (lf 6862999526919656341528) (lf 12148170901) (lf 12148170901)) (node (lf 729171) (lf 7822320299542938452008) (lf 729171) (lf 729171)) (node (lf 1990771) (lf 13154115652) (lf 1990771) (lf 1990771))) (node (node (lf 10268893333) (lf 927851487487967304) (lf 1071984262045827132) (lf 10268893333)) (node (lf 12550856879) (lf 927833887449874460) (lf 12550856879) (lf 12550856879)) (node (lf 9224371956932425629850) (lf 8855247898978539700270) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523751521) (lf 127552476479496) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 11074117765) (lf 3547567) (lf 134149948997646) (lf 11074117765)) (node (lf 11342766217) (lf 8855193839290336739344) (lf 11342766217) (lf 11342766217)) (node (lf 59928820162629) (lf 139646433427484) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911015) (lf 8265069186607118663734) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 3473785) (lf 129753781469226) (lf 42334217805837)) (node (lf 61026049777679) (lf 756688302966538264) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 1144001175227400222) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735787) (lf 8855446078252865290324) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1204243) (lf 89620801847326) (lf 1044926379994873894) (lf 1204243)) (node (lf 1499303) (lf 7379535382582227583000) (lf 1499303) (lf 1499303)) (node (lf 1728711) (lf 9371954888128416448552) (lf 1728711) (lf 1728711)) (node (lf 134706416484532) (lf 116009617293350) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 33537050976269) (lf 113262784872526) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681079912863791333380) (lf 819750793317302300) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 794719) (lf 9371846805035894243374) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 1044909887320358920) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3440975) (lf 8781587005880947834894) (lf 13355835527)) (node (lf 129205167055019) (lf 7600842263873569800208) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510062301325) (lf 8264916051025648255006) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789159081) (lf 8265060181606887161914) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 25840603766799) (lf 878285499884830736) (lf 16375513148) (lf 25840603766799)) (node (lf 62125695688745) (lf 7822131139562495524888) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353741) (lf 7600842277067709333544) (lf 132506252353741) (lf 132506252353741)) (node (lf 8855513644349823500462) (lf 1004396184519131144) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801187861) (lf 95668451344430) (lf 1071950177185005610) (lf 46732801187861)) (node (lf 67624059232307) (lf 927825094175735832) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120967257) (lf 810742498980167724) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466164312) (lf 114354779979836) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 319523) (lf 139646433427491) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 1008905279020367900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 1080959576134516782) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 90169349013516) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3227943) (lf 7231889365801174908940) (lf 1204357)) (node (lf 8412526037914533249156) (lf 837748699420655632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107132035271) (lf 1144016568389681180) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876069) (lf 8855355988668131672116) (lf 1876069) (lf 1876069))) (node (node (lf 92919001391241) (lf 3318163) (lf 1062930883168043028) (lf 92919001391241)) (node (lf 59926672416805) (lf 7822257235954015617040) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405666967751) (lf 8855256897381701435422) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 7822347338732888768584) (lf 1941613) (lf 1941613))) (node (node (lf 7600842263877932630150) (lf 1080971123154092056) (lf 8560054952304818077732) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 7527046284777389129752) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135043605) (lf 8264961092519480180776) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 9932791828) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546515) (lf 107214598504502) (lf 9002893911361545863218) (lf 10671546515)) (node (lf 4094009373) (lf 954849988058529820) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608356753915930) (lf 1008900882584829996) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 639585917903945736) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 9003074034455920082956) (lf 2483101701)) (node (lf 57727112241189) (lf 7600770206279531741200) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 1080977167783411740) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 9372026952319524274228) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476770955) (lf 3244397) (lf 127554355527716) (lf 11476770955)) (node (lf 129753983303820) (lf 8855364976076177129488) (lf 129753983303820) (lf 129753983303820)) (node (lf 62127843434569) (lf 918821193455861790) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218401956012) (lf 9371954907919625748556) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 10035389090457605750796) (lf 10939727900) (lf 1098968476816998436) (lf 10035389090457605750796)) (node (lf 16443154597) (lf 8264952076524132401176) (lf 16443154597) (lf 16443154597)) (node (lf 680007) (lf 8265060171711282511912) (lf 680007) (lf 680007)) (node (lf 9224480056519836713138) (lf 1004396186398179364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 972861642219094152) (lf 109964249989192) (lf 1099009158747635772) (lf 972861642219094152)) (node (lf 17114292399) (lf 1144006672784883740) (lf 17114292399) (lf 17114292399)) (node (lf 794717) (lf 7822239238048180518958) (lf 794717) (lf 794717)) (node (lf 8121098337) (lf 738665108900970504) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 8560036925811680657422) (lf 13221798021)) (node (lf 15637749925) (lf 6715389541134645952528) (lf 15637749925) (lf 15637749925)) (node (lf 100344827939109294114947140) (lf 6715371534432717832222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 954863184614424630) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787531) (lf 3375485) (lf 13959299120) (lf 112709673787531)) (node (lf 11745452175) (lf 900803493189877784) (lf 11745452175) (lf 11745452175)) (node (lf 123709085573325) (lf 7379472340983537303592) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192058063) (lf 9372026969911710318676) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12013707411) (lf 1008898686447255592) (lf 9002947947960004640806) (lf 12013707411)) (node (lf 16577388723) (lf 8264979098121896673304) (lf 16577388723) (lf 16577388723)) (node (lf 2023647) (lf 7379481350381815316524) (lf 2023647) (lf 2023647)) (node (lf 2023543) (lf 1062972118746890278) (lf 2023543) (lf 2023543))) (node (node (lf 10478164998020038606860) (lf 1080980471888609364) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125907840344261) (lf 927837185984806940) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843423) (lf 918829989548884014) (lf 1843423) (lf 1843423)) (node (lf 3375377) (lf 936823494652952584) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1122313) (lf 3375445) (lf 9932505108) (lf 1122313)) (node (lf 8633859947400709554314) (lf 783705508053106704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629901) (lf 6641611579735509680158) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080992019110232232) (lf 9371873833230728282170) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 25840603750407) (lf 878301992559493136) (lf 134153572876356) (lf 25840603750407)) (node (lf 62125695639569) (lf 9371657641756916432920) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085524113) (lf 9371729708147047514152) (lf 123709085524113) (lf 123709085524113)) (node (lf 1974385) (lf 122604673794056) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235077) (lf 927848737702264884) (lf 107756703416368) (lf 117108257235077)) (node (lf 12550824091) (lf 954846691940007960) (lf 12550824091) (lf 12550824091)) (node (lf 8120901657) (lf 819749698234925100) (lf 8120901657) (lf 8120901657)) (node (lf 8523833459) (lf 129756532932668) (lf 8523833459) (lf 8523833459))) (node (node (lf 1368227) (lf 6198790635077291409424) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 837769590141796380) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 7822239241346715402292) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 97865930522636) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1044912086343614476) (lf 1204359)) (node (lf 30239724199943) (lf 954842291477118992) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912455598217) (lf 1008916274136809500) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047258149) (lf 8265069185507607035956) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379382255801213173892) (lf 3514795) (lf 936830091722719252) (lf 7379382255801213173892)) (node (lf 33538124849165) (lf 7527172381168909221904) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532684431) (lf 7600896314765679738910) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315693645) (lf 8855392028460266979400) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187857) (lf 1144021517937393688) (lf 882795691481890852) (lf 1187857)) (node (lf 64324987412501) (lf 6641611576436974796824) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007239381) (lf 7527109343968265453608) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192074449) (lf 14966636582) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1253401) (lf 954870335869190202) (lf 1062957271447273532) (lf 1253401)) (node (lf 1532063) (lf 1144001175226662940) (lf 1532063) (lf 1532063)) (node (lf 2056413) (lf 1144008871808794668) (lf 2056413) (lf 2056413)) (node (lf 17114816751) (lf 90169080578056) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 2483200005) (lf 3506487) (lf 93468018163726) (lf 2483200005)) (node (lf 26940786647049) (lf 9371657637358869921808) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772262603) (lf 1080980466318344220) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 837769594302578742) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3285391) (lf 11140562982) (lf 13624270987)) (node (lf 26941189349391) (lf 9371900831738748370960) (lf 26941189349391) (lf 26941189349391)) (node (lf 62127843434513) (lf 8855392005370522796062) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826572574799) (lf 8265096221399022469198) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114908697059469) (lf 878304192522305566) (lf 91263492030502) (lf 114908697059469)) (node (lf 1499191) (lf 6863008534118911098904) (lf 1499191) (lf 1499191)) (node (lf 581655) (lf 7822347321140702724136) (lf 581655) (lf 581655)) (node (lf 8121131093) (lf 116009483075620) (lf 8121131093) (lf 8121131093))) (node (node (lf 2080595987) (lf 1080976073842098252) (lf 9003083092232709718120) (lf 2080595987)) (node (lf 1144016572148727966) (lf 900814488306286620) (lf 1144016572148727966) (lf 1144016572148727966)) (node (lf 6241820701) (lf 9371765740242601426990) (lf 6241820701) (lf 6241820701)) (node (lf 3293443) (lf 747672308155727880) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764803079) (lf 3408201) (lf 1098956382188994574) (lf 4764803079)) (node (lf 1400875) (lf 8855211853688846254096) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114897932) (lf 7822176178857304195102) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129453998121) (lf 9371954895824997842998) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112711552835717) (lf 3506557) (lf 16375513136) (lf 112711552835717)) (node (lf 16040452263) (lf 1008889885857382424) (lf 16040452263) (lf 16040452263)) (node (lf 132505178595529) (lf 8855211866882985787432) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507191861423) (lf 1144037459111116896) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1220629) (lf 107213658980392) (lf 1044928579018031146) (lf 1220629)) (node (lf 1499289) (lf 7822320290746845429784) (lf 1499289) (lf 1499289)) (node (lf 2023575) (lf 8264925065921484406828) (lf 2023575) (lf 2023575)) (node (lf 8523800631) (lf 14160461872) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960965571011592206) (lf 116561319755860) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 117111747289221) (lf 95665565057052) (lf 117111747289221) (lf 117111747289221)) (node (lf 1843297) (lf 9371873826633658515502) (lf 1843297) (lf 1843297)) (node (lf 3178773) (lf 1098953083654209544) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3490133) (lf 114359142055956) (lf 22541666230281)) (node (lf 26941055131685) (lf 7379508356586416799760) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 783713204634501150) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742763) (lf 9371900854828492554298) (lf 7315742763) (lf 7315742763))) (node (node (lf 113809185431691) (lf 927848735286345744) (lf 130857453863016) (lf 113809185431691)) (node (lf 11216124826914660876304) (lf 6715371531134182948888) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8265082710607389065360) (lf 7527082322370501181480) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856946225) (lf 639588118470705164) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954846693886673028) (lf 1008905279020490804) (lf 130849266171952) (lf 954846693886673028)) (node (lf 102816351084699) (lf 9371954879332323426328) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 8855337969871575646252) (lf 15101272265) (lf 15101272265)) (node (lf 17114816699) (lf 134154579509308) (lf 17114816699) (lf 17114816699))) (node (node (lf 29140078370853) (lf 6862873421732043227152) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 954863182198259740) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876131) (lf 7527109350565335220276) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 127552744914956) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335435) (lf 3506477) (lf 882782497342455820) (lf 1335435)) (node (lf 6715398561535624495238) (lf 1143993478645252112) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107132035209) (lf 927853678659469340) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906709733) (lf 8265096207105371308084) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793767399556) (lf 3342691) (lf 9002893894868871446548) (lf 7379454317793767399556)) (node (lf 90673421238059478307651596) (lf 8855337954478412857360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8781650092566125265038) (lf 837756400163045406) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873069) (lf 9372026963314640552008) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175854089) (lf 109964249595932) (lf 1098968476816900132) (lf 26939175854089)) (node (lf 64324987297813) (lf 8855220865286147522584) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 8855274917277769089064) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919587536) (lf 679996) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10330573011789929414664) (lf 102265521111098) (lf 1062963868517138492) (lf 10330573011789929414664)) (node (lf 2089143) (lf 819747494782369820) (lf 2089143) (lf 2089143)) (node (lf 1826971) (lf 7527082325669036064814) (lf 1826971) (lf 1826971)) (node (lf 1040497) (lf 97865662087176) (lf 1040497) (lf 1040497)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 114358739402766) (lf 10000343173)) (node (lf 10920940892388331929608) (lf 6715371526736136437776) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8634004080183119200394) (lf 123153356161052) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577798375) (lf 8265060179407863906358) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3375481) (lf 134151559610406) (lf 1155085)) (node (lf 61026184060943) (lf 1080943083460100112) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192781) (lf 1008893186003435550) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438094895) (lf 1008919574282502222) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 936828446616682632) (lf 954870333990141982) (lf 801731997163995174) (lf 936828446616682632)) (node (lf 1396180759362191382) (lf 8264961083723387158552) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1827033) (lf 954855488033030184) (lf 1827033) (lf 1827033)) (node (lf 134706483601589) (lf 1099000915631702052) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12550660251) (lf 954876383787122766) (lf 12550660251) (lf 12550660251)) (node (lf 1663171) (lf 1008900880973791260) (lf 1663171) (lf 1663171)) (node (lf 15101305045) (lf 8264979110216524578862) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 9002758780282980319240) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3391821) (lf 1044913185855340558) (lf 11208302727)) (node (lf 102816082665643) (lf 6715398548333900709904) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871693) (lf 9371702681051725103134) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404873) (lf 7822320309438543102010) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891648401546) (lf 3441023) (lf 13959299132) (lf 918828891648401546)) (node (lf 26941189365801) (lf 6198817661073102192664) (lf 26941189365801) (lf 26941189365801)) (node (lf 132505178595473) (lf 6715398561528040243240) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203773452463) (lf 9127485448) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004497941) (lf 107213927415852) (lf 882798990016872490) (lf 29139004497941)) (node (lf 100067639099544) (lf 8855355973274968883224) (lf 100067639099544) (lf 100067639099544)) (node (lf 5973385289) (lf 7379508371979579588652) (lf 5973385289) (lf 5973385289)) (node (lf 17114783927) (lf 134155384815664) (lf 17114783927) (lf 17114783927))) (node (node (lf 10671579279) (lf 123158389522528) (lf 10671579279) (lf 10671579279)) (node (lf 8412670170696942895236) (lf 900818886352863260) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714764496) (lf 9371900848231422787630) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424537) (lf 6272559594774731063308) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 6567779561946705330196) (lf 79790579942186610048679940)) (node (lf 33538124898341) (lf 8264952072126085890064) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535523139599) (lf 7822230222052832739358) (lf 44535523139599) (lf 44535523139599)) (node (lf 15906726091) (lf 1080966173204283450) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938927759) (lf 1144021517400522768) (lf 747687701318516772) (lf 96217938927759)) (node (lf 133603213615283) (lf 7600815246673852039192) (lf 133603213615283) (lf 133603213615283)) (node (lf 8855446076609772716176) (lf 8855247895680004816936) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584210993) (lf 1004393985764278284) (lf 7584210993) (lf 7584210993))) (node (node (lf 1237015) (lf 98964100112436) (lf 1098986069003108400) (lf 1237015)) (node (lf 33539064504349) (lf 756691601501437980) (lf 33539064504349) (lf 33539064504349)) (node (lf 761931) (lf 918828890037256236) (lf 761931) (lf 761931)) (node (lf 1007725) (lf 1098992666072997968) (lf 1007725) (lf 1007725))) (node (node (lf 99517413531813) (lf 8855121781696298680336) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 1144014369366392860) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 837768494790950964) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 738667307924226060) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p31579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x336e2e78cdaa59f194c34890f4a59b124c08852b38b9e4aca965d1e511814b260448083004d4b1e0dd92c2a58b1db4961c33d25830da495fc833107b234c41e52bd8a020f0c288483191b620c266dc5790bc1335e1f2887b91b621ec29d4cd18eb21d743064ccf8b9e13b42bb85dc99972384434c8bb10d1312603c81a094732e646658cd919b631240c28a39256a33542bc857115e24adc6694aaf82c2067251cd2b519aa25362e78b9919b225343d485e10bca335c2df85c109e613b46698cd101be28e4667873701860f0c7fd8aaf1fe54aee0618ff8a38f1d4c8e352b983064ade2db81610e6e49c2959c4f30bc5336e95983a519b54ad63d58cd8a5671e7466c51cb85f6472a958c6530d224692957c6af21a54ab628485a6a557137c24f52a98b82139c2ee52a782be0e340e652a580f2066a874c3c321d14a8e312820aa543159426385d8a48b141492247fd908e1ff22efc5c109d2177a41ac8c510694a7e44a87df918a1f7a94ec73d24e14a6e29d87db11b621ea941c6d309314a062e381bb0bb2224446d818125011fce94187f2a5331dd43b9860ca52f01140ba9295803a0382949c5090ee61cba162c2c522ed148628285c30a414a4628285208a3b0f3428e528f8a0a1472946c14f06014a2e0e692898fd21f7236fc1b30302499c0ec409fa39a067204ec09d0016027a36dc6db0dbe1832943c16124db1404936474b8c421d2a942c6c70d9a1832941c8db11214a063f981d8a4e3158c28092709073211c41c527f8d0209ba46cc8db11b149f608c81caa4f706ec3b685cd030a0bec1b4883d11a61fd40ec527987d210aa468c8d311a149de17d8320a4eb030c03c8f84881b1034939c87110af234c42b4873918a21ca938c515033a49be43888d30fb949b628a8873118a1fac0e6526b8c7a1e6a934c0e902611fee44b87fa8fd3234c3f45267839a49963f988db0fcd1ace2e786b2a4c715a42ec41fb807607ea930c5c3079a147a8fac0af059a47d2405c0811016232c3e0525f8c9619242ac525d8d0e1b9292dc6130ec6196a912c1ef0c96489292cc04501c1495e19887448fc7225c3f15255815e036228dc62d0a35494e30f866aa4a31884335524f84ea1aaa926c681015e0a94138520da41a2002925c6270d6148ae05c85a681c707cc91540df81be003407152498c5a1d12921c7a319dd206633c82c5014e09722f4c059058207942f4821b0bce17ac0fc9243248d17a60f2880b101a232c46687ff103207e42f49247814e0b0412e52458b7e1482921c8170ffd4906005810a865307cc194872d06092136447884ca47f187c354523da4121ffa91dc5f30c021ac291cc0e1246f117c23785a6a46b01140ba523387da009a918c3b90a1e0f22917c1f30bf218041138017061148b6400920d05e148ae00a801d044e17ec1845229829e05ea913c5730ab1489603582248d0b013434248a5917a22920e1c67b0d5507060e181c1004d1f2e46687caa447206c3d991b6a4430e7c37247b18f62002290fc2cb00ca09bc2fc8226a43b18ac355521b83c2042a90cc6890b4d485e45e88ae8fcb210c17a43e1877611b41f047bf8f7e1f9290ac3bb07c1484e0358558a42318f4335520f80ca088a906c8cd1045482e10f8221002a17e413948b18c5e07b4197820a8f771eec45852099196202a903c1ed009e18c4107480f888222ac34d451b8a361d323d9c7b3101d227e40e85ed0f76227a902c2f11087202c46588208723233440c425b838e0294142839104b6205c42152038776013c31883dca4030eec027863107bd205e465881688f71a04356447588f6165423a51ff8f9a47f645e884aa3f707b40278631041947e64578803917a200a8fbc68b017609c28fac68704dd1ace2df85710bbd1abe35785f10d6546de0f480590582086a751c7cf1d23236c3f94e858c4619a2557c62d07b12a660ee81138a761fdc462887e8223044400a8112952f2a647518a97097612945574a999d0a2a5c54f84a915313a167428e8909563a42742c4c3096e3a128dad1b5236d46e6541873d15693a8e26484bd09623a8a8dad1b90de646d28dbd1b9236d2a965418b3300f2382254bcaa5155212bc54b51f380aa18e410d51f199b2195c6bc51b98e021be48dc4ca5816a1a0413946718ce2314c6538655194947be45d885a98b7173c2bb84ef0bbd19c63388c5d0ca6316a338c6570cb2330a337c6710bde19ba8f6c5cf0a0a15c42ac4fb3846608ac7d951eb8b9e133c21a849aa3b317448ec51e983ce07940f490fca3cf1a1c373477b8ef61de4306442d87d60fb41134427885a150421346858776146c31683e08d071a1434185a6a3cb234c43851e38b6e144c0e591e190e623143f551df8b62072c2ec91dd8fd2234c44951db8d22394a435c43108a11e562e985590f2a169a3dec7bd10d5475e2bb85cf09aa475c2ca85dc899b17441f48435099a126a8ecc3e9093d475e1f485cf09aa126a8eac5cf09c217042ee51d3886a11c28e8c35d18b91bae34382728dd31bac2fc86e8a39f06848e6c7f311b61f6a8e5c1b506fe0da216cc2d9044d47263108668a38f0bec19e51c58306058c0cf46fb930225f4306457d8df61bd48d245298a0214a42be8514a38706140ec40b1815a02c42d351c18c0a17c40258210a37f053c18251bd83ca07ea8ddc04501b5) (ReplayFast.packedGroup 6 0x75a9b8c1bb23854dbe1f484fa91a715c4469536d8aee13b42f2536b879a236a206c3c30b661034289536980920f729b3c7df2695102e1f280e908164d2a9b2d2830a29102e42c840aa6c715dc2f053618b6a058c39e8514a6bf114c9aec8610fd94d6e0c0858b81d2162a9acc09726af005c0ba535590d21fe29a9c04501b11b2621d86c909314d4634d888d11454d3e00e8174a69b17ec3a15273a4e614429a5c7f710ce162a9a4ccd10f351a0e3418495087d4d1e21c8472a68b060c0d0534387ca12129a0c04307b54cfe05580e0a67b06040d981d6a677224474881d6a67349940eb4ccb9996120a99bc3c30a26113c99ac86110e94cce1098254a62716cc1e193130a254cc631683dca65f1a3c3c6509d878642723a6c43509311d1e3a685f30e8d4aae8de920d05ed0d9e1b38844955f16ec0b08aaea54f188c1ee52a18de2120a943c56f02c23324941d26f03351f5e05780e08f631ec43eb5281809e18c4108526d8862120a923c5b12659487e02683dc955f0f0c28988790f7e2aba905c4590b4d47ce0c18aaea3c716dc996889523bf1f7c55751c58d1e1c727d9c62307b1236e1f4842291a716fc2f048cd807e010c28f41938326232e03085588b1717242c548c58b6e49b236fc5cd0dbd096e2db928683d307a412d48c38a02478a45ec5c723bd22ee3ab92b4917315a494048b78b7a4a9a459c563238922b626b928291531744955489d8b8e4a820fdc61d03f5226e0f8920a912f07c490f488f83ce491a423c2311f650bf611a91f283b717340ed42d983de0b620f5c1eb05f9086e0f3821a84bb07a412e43c787720f1a1e4c3b907910f161dc83c487970ee41e541f983ca07e2242c5c90909145628085148a23140428841d78b9a075a0eec5cd03b91e4e2e587928917172424544898b921222241c5c90905121e2e4848683fb07940fe4841908e2102417c847105d220e44b888290a3225c42847d5912e1f523f7c8970fdd1f0e45e87c2910b23344424849919a2122400c8cd1001223646688ac815322ec0544861917621823e9c8bb0fa5205645d881490a723144294881918a230a43fc8d310fd217e469885e908b236c440483b91b620ea3dcc8450f71222e42288b891132114454484f908a213a3e2c88f0f891f6645b87d88bdb232c2f643e791960f9a3d8c8cb0f61221e46588b28bdb226c2f64885913a17b22c7c88b0b1d220e446858e9103221c2c7487f9112163a29dc8810a7521f6442853a90a721fc29d4851910614ea3e4c87d0a750f9e42883e68f73214c1f340a98f9202a2004c7b900111ed63da800883b317340ec532d8ad217662e385d8868b05441a283048a3b15cc2e1851ca4d7174c93545df8b9e177a97dc57b25f54a360f9928c903307a440c520f83de483a8fac1f123e932960f88ca4885b07bc21646eb83e21baa108c1ed0421083e0f6820e87b30eec1ec43df87760f7a397c5090e5d05562858154841707b4105420d83da0832104c1ed041108960f78224844f07bc113426b83e209aa2f1c5cf0bc517862e785e08bbb173c2ee422383de088a110c1ef0441087e0f7821e8a4b1414292451f8a0a147a291c5050a4510fe1df843e87b70eec1ed532b815a46ea1eec3bb07b9126e2e8849a8bcb173c2f243f3877a0fca139c1f104e509b60f8826c84e307c4138426f83e209ba24ec5d1093912662e88498893f174424f44a18ba212823cdc5d30f350c1e0f98306861307cc184430583e60c12180c1f306010c0e0f98302a37f07cc8df41e38baa078a949c759252549360f8924ca3ef07c48fb51d58aee4752994c187035d4c9e08191ea8b17075c2c58484a53f060c931c5690b8e068494f9262a64b10d423b5323807a0252990c6210e864c7e2fd866aa63b060c19f526b8eba49aa98dc63f0cd94c667c39009046a408a98bc83d0fe9485e0c1927090971a6c90b884aa62b16f40da83870399216e42d88bb0fc20662438c87111a61f740cc530d8e7a4c32954c5cf2551215e1f2886b0812215c42f5313a4e6101a988c56f0e6e3324987d2cb0ecd33262b785bd19914c362de838d24d94c2e9458198a61310d4983c5c1099e11c2982c5cd03020762951c1ed25454c0e10a9136a603104404e52ff89a611c242cc8c510b11fc642387f0a5fb01f452852fb831202440d752f98fd61f7c0cc52f78ee2472a97ac0c31fe94bce06980268a27140428952f18186073a977c16124e135de32a86591aed4bb61f2840aa4db059c93652eb82ce0732414c7f7106a0cfa3dbc8290012223c3db52e983020672973c09109e2050a972c0770341470e2e691c2a5070fa494152e38af602440a28143015603840248045084a4b862aa81ae90ef225c43b486391b6218a96fc03f01294b7603b807b161949fe01e80d8834707c493f4199834614b40cc52db8a0215840b3873b0b6e145228ec5050a394b6606184ab025d49862829260a5a719642b5807b07ca12c42054aaf8ac62aba95ac215067d336626b91d899ab05840e64cd38b7a057c9538ccda5120672664c50102c24b4a5ccc1b506fe057c0e64af1886a169a51cc1670b6e1cec936494d97324ad46668a3906a633241bf835715e206d466a8cd9129a4b442b88cd2a5af16dc0b0818124e14ad61c98a3899ab4ad466a52d58a024b4e39b8514a5a316f42b78737250d)) (q (ReplayFast.packedGroup 6 0x1c8c3699386a8070e949c3c79d15b9335e1ae84830f522b62241d38719ae120c3d48c36970b060c0c08b84a4e34d8c2d492708ea31d4c3a88bfea70f500c9c38483074a51a63d4879d1d9d519e0d9856f0302334aa01d387164a120c2b7940328cb06040d98cd2a8071ea465b53f382be4e6a9c3cb250e76057ca2583590e8e4e6a7bfc79d15831ea45604ab18b961724558486782be2cb2241cb250906057ca25835910ce2cb27bdd09f1f66428a787c18302be4fac787929a90cf1ce45924483964a0d641aa8cd717ee4fcc2ca85970e8e1ce49b68c1509060f8c1f28c2b09b64e1a241c1830ea64db460a945b184215bc7bd8a1709e617942a08543270e30ac2e484a508623dfc429879d10ce30ec24186b50f353dee9b6945b18423dec61584db0bca15049c3c79d09321b4c61d4f7b982a01e425e8431270e219c7bd8484a70f15bc9c353f3a6da3054a2d8c210ade178c9598f630946285c615807907ca10c47bd848510ce4e1e3ef93449ef703ac0748bd107422e3a66bcb2502c61cec5f0d44b06b22cb63a3907a964b0d741ac8355165a14042b093f326da516c5928be117b62b245ef85b307861d4c0c187470e6e144443791e511821d9c3ce864f17da51947bd887b07ca0feca018be2964b2cb4a258359164a05843a393869657172466b4b25965a16dc9f9945b26da15841ae835906aa2c94594875316560f0c3a387370a22479446087670c9e1e7459a90ef28cb0f6c90183d90016010c12a85ef0c52089c36a871ca8b71704a0253f3965a512c1ae83590e8e382c9f9945aa8c741e41298f92a8bf1d4c98853f382c24e1e39b907aa61f15dc70ac4ef0bc9382e3d48be89c07158498785149bdf16dc0c192ee965b0d645968df907324fca5f2c1b326092cb61ac835d165a2f941aa8def28be1f7c3d48e21070e1bbc9b68e0328ba29f495984f30b2e17042f28e0b0a861e749c38e15094a437aa2fc35906ba2cb45f287f7036a517c9f9546189d2178aa2fc3a5260a31faa2ec56f00f24d12a2dc7a91661471e0c291c6a8b320dc1f28850a8af1ea46fe5455887e169aa29c7fb106d5146078944fa7b6075a22bc5b30786115aa26d073061a41aaa25c35d06b205e2a24c7ab1919511e2da9270813f061404f91c2a80f1454190d4070641511640187cca883199c2788426a0171ce439b8e1e9ffb1e743d58e7c85033ff4a20828122a20a5c805544184ee0a34145900c850309fc14090129ffb3ff488a8fff050a44227fed4411ffa0a44885544384ee0a3c1459164850709fc1419174a88309ec13c90008297052c0ca515ba2f2406c142915aa87f012ca1ec62f042138d671c87a31c6950ee6d38dfd04b23592a16c567285950e60c0809f260950de0269214a86b040c0a1543380f2498aa18c757168550be0c2818315d950b62b0856f16d550ae2d98514a853106c2078558a817190431f8558881b12ec20650db96de15a47644f61a1b63d84188940aa84b18aca125427907221e2a12c2a704214e1e71293871c41508ea1187af0f4a38baa11ce270f4638aaa06c1830339436e873940d21b550861e18512a83f1d443a98e50a83b1d443a98b44a8371d443a98e56a83303a49f854179d921e747655415801a09baa09c87311aa1e32a08c1811921503e1e193a8a81b0c34859540b863642a27b0cf6121b13d8e26d85e29ec30c548554f359e6a3de479c83151ec13cd6a058f6306363cd2a05c311061a3cfaa04c2a50345501e43b882ca80b139c2f15277870249daa01c4db2361500639b8df4a7ff2dbc9fec79d16e14fee5aa879d16a54fe60c192bf85f61d5c97b92bf06790e461c88822a3e72ccc8f98df4a7ef06d49fac5bd070e073a9f9ce230f3a38929f8cfd91f16049481c53ef87d2135c21553ed8ace22f29e9d3d308454fae0af819c82fb1fcc9e5417982fa003c0bc52fd80ee4bf294ec18325394fa6275813ea7cf47349b85365801a025a93ec1810366158c0b085b726ca145443788791d221fc493e81d6a7cb157c99b53e38f0e4a2a9e1d3c30fcd4f8602380d8a7bf02d40134897816a225a90ec68124394f7626d86d70e454f6e9aa8488a7b316542ee53d78fbe066a9eac0af04dd4f4e0219214a7a30efc2d34d97977e1eac5e14d919b2e36429e7c62f0e8536466c8879d1b1d365e3d587a11b2d4f3621a88aca79716ac2ec53c98da612629e3ce91112222729e2c3c323254f0e7489370a783039c0ee53bfa5321e6a9dec1bb03b51ee6023821080131ee400453bb8c4e19ec30653b981d204b29dbc0e903ad4ed60dd9304a53f01dc94f53b3909e202236cc6dd0db218329d8c62907b94ebe3a98766a7471e6c35a93a309114eb60d991c2a75706cc0ec43f387e6156299ac0e92685115e288933508ad4ea62d9886b266a14429d3c84510b94e963b68844a74721b43fe81daa7431d1c9cfc73d273b059c9cdc38d21354e663f38e9110c614de29b81d6a72f4b6437b8452a72b18848e493938bf61d129c8c62d07b14e3e2b0930c8e571cac3a2538d81d240fa9c5c0ab01b14e260d981cca3cf0b4c8f353878da61e6a9c2c43110894e0e02483daa703012431683dea6ff0f94936537d87be18a423b42d980ca0b622c5c3e50b15474e26891d2a6f71fcc2ec53798c6248529bbc51523ca4dd644985d88a6f14dc242537381e2) (ReplayFast.packedGroup 6 0x67419e8c8102ae0be407c81e103be055401343fda1963c6478d840507fa21444648f258f0e1d9a54ccf191e36060c3a9856f00de094c049934521a238143ed83fb10f51a5613786870d021c821fbc08b00520034159835906ba2cbc1aa8df1030638a43a9856f09061434114948101a6011c06880491c1a358c34a814301ca40cc1718e2720e2381481e84a51c2e04041fb8c811e4e3e8c79283fd15310fde0c187530ade10041fb93451dc23b7c94d503da15a0a3c13b90f128124312819cf9d219e429c86684010c3a0f249d981fc8d2b03446b180d31c1a0124023808b001a002c09b9487206613c4713869505c64aba819cd630566381427a903304aa089c32390410bf209bc81e90431f3a100c866503d9f16100c81e5043856e0afc8645041a082434415f90f6a067092438c87172912522c819828f2085522e15f90bd857642f2a44d039216a0b1c86a54879ac6383471484d909be381471386530d2a0b8c86990d10c3e1ab42fc8668a903003400582b3027a0514a40811509be52163d48e26a9070e947155481874a51fe3ce8e2a99970114024851e91c31afc1f2843119961e4a079c18312f225d407280f9020203cc0f081df1c2e009c35f879311be23843ef883510d20cf417c815502ae067c0378145094651fc244843107ca38342728e04a8ff128c24384850d720f9471384f11c0951f635f84df1c2d51360a182530e45509646e88df107a20d41b5833f056a0b0482a52ef836a1dc405f897912ea02ac07c810103c2077c0138e170d7e1e4c46e87e9107a0da41b582f904b205546b1815701aa07442dd8e0ca53b187c12a51e381ea03ec0134529808e5092241c52909060d648f1929d1c52387c1aa8df10b6a1cdc0c192ef17cd512e055810ea3c714a41ac87ab23c647ce3d08e30a3c74a741ac852906aa1eac6fa81831c4647cc8f18beaa3e714a41ac87ab23e62a0c9e593cd8f5a38b29e5c4a306b225f44c093cb1c1212b425c8e1b1c221b4c21a8723093219843328553277d4f2e2518359012641c433394410e4a386c2538e1108da05128f9c5d30f5614a41ac91f30996131c26084b51c5a382470893cd1c3547ce94e83590a521eac71183550ad24f2c44a87df06ba47cc5f55433898e50caa20c4d70da61c8a999c88910114a761ac852909060d7459987ab165d1f062a2855508510f9e1f387c1010143661f880fd093542a60c187df106a068419f806f266541c6049944097c32f84a268313061e42aa5f0d07121b20c6485445298a521eaca25452997c214a461c527b870249ea294c35d17c22b6c1aa8bfd0a52512c2d5929ca8f71e845be547985f6327aa25cbe10906512c61f5477a7660f1aa3ac4f1028951ce3ce8c40a8e306148e381bb106e1fec0eb544b97c2120c1ae8ad717c2120c1aa8c350e762da40c18bf8a84f4b6ca1391c697c3512c5f0835d0a520e34839546d8e764b6c0b3837f05f60c82a31c65d0102511e3e288a6a4e31e7472b4ccd82be16c46668b9897c3120c1ae8be11ef60d64a25838d24e1504624984faa80b02bc9f1c03d01b54cde2188486a4e3057c3a3873921353dee3d58b6a9e1f06cc9c74cd7a38e514c9b84b6982c6511a569c79d17d922ce3d18bec90cf1e7459a47dd83065042294c529187215fe0b18ada8a53057c0b38b6e89070d541ac835d2896120c569886718722fac5fe873d18722fac0b185630a522874a30930f184e306c2d9942b10de21e443187bf116615fc3ee84a309e613749898c43254230c23eeccd70e8e3dea2bfd30f18360f941fe8f0f186114a60c18c3917d6058c2b1850124e2306c03c819f0fb61f743df886323ca14a428a942b0b5215fc61385e30946133c61883e510fa12143ab80e916d149c661c8beb02c649c25b4cc47165b0e945ca486786b20d74a25848315a62da4433816116593dee1e184051ef54a8625d843125424cda433cb6906b20d74a25848310ce2b4a787c4dd19ad219e4338e2296d30d641ae944b09062b4c5b48e2302be3c3c2e091d5280a518474c8ecd156a01e4a31870d20dd3c3e1aa835906ba512c2418ad316d2393c0c18e2302be3a9c2dd8f0f156a030c837946d0366072c3f387eb1d221f7c0eb811f03313c3e2dd947102be13742778ebb1d320f942b68f0f1da20e949f18cb89e1f3aec2e487571e1d51c60c1815f0bca156c9f1946d99720e941cb8ed1257e39d25b4c35506b20d74a25848315a616dc2b1816116d2060c39e93e3190a0e94a368e30a8c31704a30546d8ac61e7c716936d28b638245578e10a7c706cc9f192e896d31cf46fa4b2582c2158c0d9809e95a72dbc599873d15b62ccc5b781671659120e1ac874715a62c941aa835d09062da4a36873b28964e72a37c3c3213d4ea61e180c3275151b65a68b3d06fe06d43b6946d28070bec96091c696d3120c1ae8b69280651b657383a527fd2da65b4848306ba500c3d48b6ca8d713742f1540395a62c945f0c1670e722f825b4cad309062c94a25835d06b20d543ce839916d142862b0856b16ad2da6a0e936d0b9a2d145b88b5d030a14042b0873b0b6e059c96d8e0310de21ec1f283fb16d2136c66bc74721412b4e2418b2506ba0d5456a8acb0a02158439d875319ae4db4a2d8acf15a216cc1e1851110de479446087670c9e500c56285cd030a21ec1f28ad309b6))) (q (q (ReplayFast.packedGroup 6 0x19643b353758aea02240b781aea6d7404c88a829b22e94c161368273015e0ac287dc0430c4610641ee50f78d0218ac15186ac8e0b43ec86a870521ed4bbe150804701c1262e4e7898b121e37bc49649538f5e254a957cc190caa2e8a7dbcbab0ca62e8a7d6ccff0ca633d254cca99047208cc11e8fac95332a6411d822f1f6d2a6654c8faea483447c14b901aa2af490406d510fa21e458c894827722e5443e8ab82790516443a8abd11b04fe455a8f8c68727a9405e80b912920460a348b95017a3e2405c1459002a3e30a5c148911a9b9b29b40618dcc9aef25346bb91f11b254a6e01f809aa4c7003400e8176a4c3002c00b8176a19308bc1199114a1531c4c92950438032006c66850418c56083281ec55d26ed40ce166822082fb15740be4f27899e1772792c62f0415333639d8ccc9e37011c1044f1989060d7a706c05706bd381608d812926f6075a6d9c561118936c68ee81ce9ac71fa49ba4ccda5b6059c43c882f06452cbe343826c953308d487f4a39990a51e4648497f9c5239ec17d8e5492f7060c4bbc569199925ce00e817a91cb059c70148d98162332c06c48c99b661ebc6d847e18ac228e23dec73b1c051ed6315820a85b316ec06381d083a7191c16c41c98392160c0e9476f8c7e1d822c2c78f283a50c2038c42304a6109202bc071042e015c1ac85850b131eac64245858b0a0d6410b8057074a47ca2c2c2170f56015a265c7ab1be9131602484bf8156036a244c0af01b510b639284930e3906e60258524836f012c027851e833b17f430186e6813f17c43734071842e015c3d5807080eb0e3c0e74071842e015c1ac835d16660d546fa848300ea027c0ab93051d2222440dc8071033a38b2038c071042e015c1ac835d166601d49828e91112206dc0dcd24717d506de9e591f2833b131425f8e090152384204fc569013d01d61ac81b317d501c610b805706b20d74599856906aa07543ee897b12fe37d4241850d1506122421684cb0b0a470c2c181b9036e1764931889500ea01c43ef87b5033a1f640b545858ae615a43fb8e910fbe22440ce932d02ae16b49308e1089972ccc2b48aa524c606842c1833d0fb5122625184c10996131c25a8e111c5a382470d86670ae64daa216c21706ba06cc02b85b106b22ccc2b483551bea0fee2ec8891067b3a448e1429f8ff221a43fb85cd01d20f9442985850909085e469848284270bb4349829e83bb189c3a240f384be0aaa02bc35900ae369471483a328fd015e1ac835d165e0d546f881831c521d4c2b7848300ae29fc1fd8e050ae6084c1748e270cce07743ed819d0342055c03780f327de385a0eece91106223649e0833f19020af40ee40f381d615cc93082171c1a10c419e88e3106e0cfc15e80f310da1ff49e08c8103bb0e941cb8e2b03ba1e4a19ec0eb0ff61ef49e0848719021afca41421389060d641fd8e050ae6015c53f82b306ba2cbc1aa8df1030638a43a98213067e42d441b8249048e10b43fd87d508524f041e68c8109123832109d0cb09060d641fd8e050ae6015c1ae8b2f06aa37c40c18e290ea615bc19e88bf0f9e1f6c0ce81a102ae01bc9308e0d0426193c792421394fe0acc10990d509123204073903902220fa4249842a89130e94a1193ef1c2e03ac96c8be68427434415986b50df20b0c1098e2721824fbc38e8111072e329219ed0cb06b20fec702805714fe0acc1ae8b2f06aa37c40c18e290ea63a4441888d927820cf464083a5072e38aca118dfb03ba199c1b1879321821ad41098ca50e390fee1ac805714fe0d7459783551be2060c71487530ade01e49a287db0fc23a4441888d90fa64f0419f8c81074a0e5c71581dd0b961e4c15e82c71e323e74098887b04a60fec868443d89fa02a427d43fd8d4e0aba1fbc3871bf50f9e21e802681e7122424383e5086203ca10bc4ab096203ce7068e05015315cc930405780ae0d641ae8b2f06aa37c40c18e290ea602a464080f31c560e646fd937103761fd43fb883d106a0cfc0ee82170433432c15a836a842f0e1c5f341dd8eda37ea079cc811be21dac3c781dd11c61fec9d68be68153015c25183f706b20d7459783551be2060c71487530ade0e941cb8e2b1bf61dc405480f3042e04f45f381dd284a0e0c6b180d51c1a508c27884df1c0a238470b421384261ad415e948883bb38ac3a981dc842f38ac3a9856f049a094c85488df03bb508ca3e879281e704dc079405787ee0d641ae8b2f06aa37c471487530ade015c64083a5072e38ac6fd877103ba03cc1cb8dfb074a38ac5f3838725dd077671587530ade050c12682532152237ca1187930d6a5132054c1b517cd015e02b83591c520d546f8875306ba2cbc2b780a90286093412990a90fee2f945f340a99be2060c3a9856f12ee25cc07281dd0fea1fdc3fc87fd0fbe20d4472819d03420cfc19e802d00de085c15e82b50292051405f821906c20e6471587930b1a16243b780a90f6e07aa10cc7e91bf606ec5f38dfb017e4fd20f0c5730855015e1ac835d165e38a41aa8df100ae051454c90ce80af0fdc08b835906ba2cbc1aa8df1030638a43a9856f12ee120c1148f1b1e32433c54c81431f3a02ac1fe8e050ae607841f1805708561094124824f0cce0f3485a90a71c4e383410c802f09520f9a0f0c0e5030625e44ba885310fa1fdc3df883903ba) (ReplayFast.packedGroup 6 0x1a644ae4959936e1a4c4ac4f7987760efc9834f5f8ae216fc9474f45877e180c1de85fd09ba3d1424d4f5d87760efc2e084e908e13d561dd83bd0bfa17d42bb84ef08461094049866a9ea70f0c34c902a9ea317042f04f4f89ca3c8a7a4c3bb0c0e17d42ba851f251e05c43a24f4582061b9424c4eff89e23c8a423ca991dfe211c88282371f793d061dd83bd0af610a279fc71902762a648874f3d86e6169a79dc7f103a13cce98282aa9e5f174c28383bd1deb1d7c77a4f2ba2de416c15b915e934f3cac25384b9134d3cae4d884ad13493c8e1dd83bd1e3b02442bd84249e2f137c7884f15894a4f12788c3bf077a4f2277fca991f8e446c116913a9de71eb47794ef5831a15625ccd24723ba2e620bec17d03b13bce30687a913bd236e1f285bb0ada0f0c0b08513262621bc43192a089af135c46d4ef18b7e147a12dc56304b5213e05a8687109d3b6e7788edb1eaa0a2c7974edb84f23b6a778cf591e6609fc7a94eef815e50241ca924c9dcb3b9405e85d30b9e3642499c9331dde0a2c14c8f5c9ddf3ccc1498f3c87c3012431483e08da31b44365860c8d4309ac136800d0d413bae7698ed98f423b62774c0af28113b9e397860c9dcb3c74791828b1e290bf60f382fc9dc7017c04a459b8b363ba276ec1f104e2180c0134edb84ee3ce254bc01101c124ce7b88f59051e3ce23c5c04720811a862f8820c8b3f02bc135454f8c4a011c106453f868e13d6321822084c7189412880410419098612594c8843b02040f4c7c5100d03d62fc86ac814b09ec05240bda95e02f419780f51e3a3b9411483530b36190c1128065002a002c310866b29620b2415582a90d4e1c640a180da817b3d7c07a94b1295e24cc05e82a905923b9205ec93301ea0d4ca5894af0452167c2ce854f0aa2164429f81ed04060814192832d0e5e055494880bd1dde08c411e8f491eda08743218261055d02f62cf859112660cb429f92910aa20c940aa854f0b3a1cbc102820303da03d41a994b1056652bc114830b03d20874157826105aa02f2130c2290ba215342e7853f044a006c032860d0d3e1a849299215085204f427a8a971f4a08f47be421d84c6098410e8ee283d307a4151878b04623d3a0f4cef104623b6c7738eeb03d23b72778cf411dfe3d140f48f10926724cc7bc4ee3a94e08923c5cef50f163bca499c0f506a652bc114859d0a9e164429f82a71dca07bc2cd86430c3e0894335800b0036533c34f86a70c1a485439783272521166e2cd8ef1046e3cea2cdc2391dc503d6a6a8f5f29aa0d6c1a9859f29620e54a5782290aa23d442cd8f791e7e525c0f68203064a0cb4151815529a6533404a80f5004e24cc79185d30b9e0e1c7fe89a09267174c2e7892b0f4224ca2cdd4af0452535478b835300be0894a5882d51f023d447bc8f3f065a02f60f794b10b3e166c2a88203064a0a9c0aa80bd04393c5ea578f1704663caa7c0d4b1295e0b247a682a31ef13d46a6a94af04723e04a57835303ea08e4a5b822b29aa08a4a6487871ea152de11494b729923db2a6ac32f06a652bc78e82291e2a08ac11c8f1729923caa7adc41f013108762fe821d004d3ba67998ee904763d6a79fcf390f0e3cfaa69d497299a0b74a68c6430449533e2a6853f0c861c64212866ca99b017c02d82dca99706d496854c98c86531e02f8224a98b19dc12e54c38236071c5044ee3847a3b8aa60c64704413d0e032821e9e5b3b947a18ee9045a3cca772cee5045608c47714ee59dca08dc79654bf8cea1a6aa5dd4bb1bca52f63d58deaa9771e84a5cc79d1bc552de79c8f5904563d227a7cf4f0f163d42a5ac05f044552c6a5894af06a63c7478a8229045608e411b8f170442087c321805f1de152ce02f821ea963167c2ce85d30baa52c41a9832506f60eda0f4c36303d152c615194b09f07190c1114f799f063de43c28f70a96352c47b88785065e3de2a58c32f1f071e243c38f829ebf3d7c7ac4f819eda1e1c7c04f4da96252cc79682391e9952ce119822b1e7552c67998f5b045e3d0a7afc7871ebd52be1ac94ad8b9e52bc3d0879d1a89522ea56948a80ff0464029807ea95f174c2e78d470f563532a56c5d10baa315607580e718a952ae6a287a11a9952a6689879d1a210d9e91e949a86cb0d941b354a780361832a52c05529290ce62e885d501560ce2a49c2cd2925528e1678110a94319e412e4339826a0ce2a4fc6fd293b18dc32e549b80b20b1ca4a549980b25252a4bc63d0ba2174c33d87130dc5525631d821aa92717442e986870c8e1bb2a48c5d10ba61a1c31e86eca91f02d4375548d836616c40e5548b8ba2175462580e919cd522652587a11489521e3e1882486772224409433980b604320d2c33b0a720ce20a5c1a5029547fe05a82cb04dd032601a83c723fe0322a41c02f237952060358065093551368fc869a814b0294a26547d806646f2a3cc4172405513633c82b905e60e4412e484380b2210a427c2d304dd210e31c82bb05e6210c10d45e78bce17ac34d47c78102213c3e354318eda16f40d991c30fea1fa441e88d1039e0dac144878ca84b15e42ef455787ca12b424244b38d7212cc24343518aae1e6c32382d706a2089a9fac72d060912fe01e8135097d4fbe36783ef09314f562e1843509a21a8c9e5c3d508e14ee625593b888af157c22b53778ea6)) (q (ReplayFast.packedGroup 6 0x10d426893ef23a61a8c34e92acabcf02743378846abcb11a422f8498aae3212445141db8376076a9eac4b50b5a17644488e9110c6578a364d3d52ae10f3e268843527de17441f486c9255a1a8c1e791d2a55b18343bd92acabc710c429bc0e90a6d5786327903ca79310d426893c883b7039c0ed55df886a22b2aeec4df2791576ea05866aabb34a4c94255d782c21452ae4c0bf2b91575605880e0aba74a4429285732405574641e836aab9f18a490a488b9116204a998c51f26624a42ae6c04b041122d644688b4aa7f54fc5a455cb827a051426c8114ab9304f40a280e509461212ae3c2030551529611894a4ab8b2fb40b18c3aab231394ac855c382061b5c45455c18d4e0ac2204c3e5094a1022adfc06504494ad60c292b4ab7b18a4313928e905306148e18215105121b602281768ffb21b43fe81d6ab6f12bc1f280f12b6d3ca6794858eab7702a4198851cab7317e435555b78d72513aadac181239e075aad9d31706d556c602d8026ab5f0344a1055ad89e21092ad5c4eb028956a612f82a8ab4f06cc461537d87e247aa875d37d08e541e633790f921c241e40e3850f1fee43ac2319382ab4b13a435955a38b76031c0e7412f825e076aad0c4eb08e90f561ea8524ab3f13ac0a0559d8896437aacdc0c1039d566660a84a51855565e032810aaab30f0caac8e88ab2b332c06d559387a6233466581b700a14dfe7b186d309b616542cb849925ab154c3cd4e89894a4dfa228c43126ba1142698c5b525a934966928e890cb234c2692c6550ca63492ac8c0d50289563e27786b2ab1b0f547af558b81560512ac4c7470b46165c39583d50c4e11c2ac3c18116d1492628f9249252156160c081d6ab0713c4392539981d210c49cc81ceaaff13cc2f2535f81864d7c9785559aab255faac0c3c32afd55be218956e9cc3345432a8e60aaff15842d98510aafb0a84a7a557b8c520f62abcc3e909b25082abbc4db0d654e8e07893a2aacb15dcab255758d1610faab9c4ab10d555c63bd85a6aadf12ac2425335897a10c499a45498a921e6aa6bc7390e6e368a922c571248948ce1de9232a7a715c4665952c9d4713541f4857727a6535a097cea3025d55ae2e6956aaadb1d7c3cd556b886203a425594d503ae14bcab4c87f0fe9559e26e90d8aacb13542ee55638c3e19a2ab0c43124e5202e17e80551015557e26c91d8a66f12a40789336aabb095c154555b895203c40eb9355266d55664348874a4db10c443188450a5e49b2a75c6d329d5555e0a2849302794e4e2f79392aaab3a440ec55538bea181c3a25551844e0fbc32384a0aa9f497c112554d8ab254043b095138bde544a957c5fd0c0e1d84957554b8bea17f433455498bde50daaa3c2a106f5551666b8e4aaa87016c0855475812251d2580cb0100f627ea9bcc04f26f155063408272aa7f0f0c5a6553d88620f942c7c8530b1d54ee2f885f90cd554e6196804b041d50d626c9434aa6f0b3c65255358156042aa99c5f10be61df2a98d40b24a554be10f822100d2497aa96c571248a4cc477843dd882e23341ee552b8ade06040cf5529817609caa93c3ed0d0554963408270aa470db4155552183fe0ac2a8fc6ef0caa3eb2953c415254d4b562b092d4aa3b0db4154551b8c56083aa8cc6810d51545e31093930cd5545630f86692a2717e4354408787da021c214551180fa067aa87c5f10c021d12a86d50103b9542e02d8094aa132dc41e18b5caa0f17c43008742aa0b5404a74434f83024eda1a6c34f069a1562a81c72d29b554062f986010d514e962e693a4a9ff15842b58e94a9fb335c68e54fb8d0209b2a7cc62b042153de07e8142a9eb02bc06e54f390e6163aa78d207084d53be317820ea9db07dc19154eb89be1272a74c6270e8510ee369843aa7cf4f9c98354e78dae040c24e534987ca53528e2c64f238910ee45694410b4610ec3319348a9cb129c43554e38d3e1832a70c699018a114a9b7c42926de109aa6fc3e1084d537602f8098a9b718bc3a254d98e6e1ce4710425984b20daa99bc6b9266d535e2bb84d524f1535621880e903ae4d5424254d38cc2199494c5159a23a0a0c8ac52af877a141c2ac4fb7a55e19647db54cf819a034401353298aea05b499454c9a4a6187c07a501b8a7a152c0d74fe1a036143c7f054b78be217e433654b1830e0552a57d16f222e0a648be406d831601b2a53c4df2869525e8b791790a1e422aa1fd16f22e2111c8ba52e18a824b827c0c3ed00d93d060488f811e81508621584250c464852a04c05b007a0262939c5010b6621fa492c925124e009a203d273080d4e960dd93a4a807062c04281aea7d71e7454653c589ba17742a08545093616940f153898b6650829b0c6550ca62bea421c23310852da639e8b68a68b06eca0152f18b764bc2989c18327d54c1e2b792e4881b157c20640b78b2a02da977c55f262540f62b793ae8b5716ac81e428384ee0a0a86dd42d21b54a860c293c0a44f15bc9a251dd8b624e22854c63d215140ce32390329e4f1704793435180d20d420a5c05d0295441605792eea14315bc85050418ac64d82456c5d3115907ee0f281fa9de315c47784fc7866650fa1f3c49f093a0fc41f346838a0a489a05bc0b70d053ef60df81e29f0317f42fa866d1dfe19aa7bec4eb08e525768cd91ad089a40a24acc9590d22) (ReplayFast.packedGroup 6 0xd6c304860503de17fc2fb81f3072e0e8408087ab131a1bec4cf8955137227144b382fb094e08548a043d187824b9c072806d06ba07bc0f9958f13ba253c494835b06ae25d44c383d112820e5c1d0899912c61dfe1bf82fb0e9f085489f43d1a8e206cc0c2899907320e544f081d712c6514c45d43c1812201b41ae958f078207b40f785ff0bee253c3358846878301b40f681ef0bfe17dc048835d0cd6211c4a9895480db01b41ae8f4083d3266c4c489df12f2335c4a140fd83d207ea036c09126520f44a67835706ba48bc0b880d1019a48ccac795910af603f4036874f0f560f045fc8be71752335c39c8c09072a2f4cb27821509e24b9c21280650d0a453a1e0c09107a24ca4a6780fd00da034406692330e9e1eac0d9835706ba563c0489591078238fc697875310521e746e583a31d5d0f060d980911f020d5c9178157017e563c2dd81cb0fce1fb47488861238602442bd8e47086221ac22983c12b5a476a3a7c06d01fa024499483d1299e3e042bd922f02e20344066923303160d74b28835702ae02fcac795910946050c215842501ca478c03283c10d0a1eac3a7476783664ce4a46474f8e9e343c67e8ba9030a06cc2de838d03ae49940e8474f8c9e173479695270e9e22f45fc8e471be238fc0d985bd071a10c439c81d10fce1fac3f6888110c21d9c22a85270efe211245ec8bd17a636941c68739229a3f5c1189178917b0614b0b88370ff6075c3ce81b318820e64b23406d81fa024499483d1299e15ec917817101a20334919835d2ca20d5cac785052b2222f40368fbb0946050c21280650d0a1eac6468c8118ea316410a8739227a441c11b8fbe9f770244917857b2c9213c4973842500ca1a143d58c8d190231d462c8739042a453a7c0c4d929ed22f604883a123c6050c97384ef2c9103f62bd809126520f44a67922f02e20344066923306ba59440ab959101fa0e84a1a91e302864b9c25184ef2caa02fc45e8ebf187e3ab47148ed3036616f4218838d0d22114c9ae81d0917b22f4659c7ad188522f605f81b30b37523445e87e70a5a55522c1ce491cda49ec70d44519a921eb46a240fd86ae0d74917817102ae02fc28280910af601b465980fd29820194a9782212abe16442e7864327264a3c2cd83c108a103f60c5922f02e2055c05f80910af63e04072813701fa109435983c108a23eec79695ef0b053eee7208e551c92129c85690cf046e3e922c1c1850b063eea228cd011a6634e45d68d450b72129c1c6845123b93eee6f18bd71b5206cc1c6933923b9160e0c292b5106620dc42f87fb03ae160c0d98c31187e5394613406d8baa03e4a97806c9967062c1ab835d0a0a02442bd91d1192232bc63b8215196654bc11086430b3532ce7c0813701fa1acc6598cbf094e3eec881823722710f4604893292b2215eca3a813d06b60d749ba83d0acab32fcb29c7ad19850f46afe80b52466594415886810d520f44a89925308515946903820f0c4a10a2b27c7a91879545e05a8272a6eb02442bd83d326ea05bc29195170f8159363d587a91ca5592e0d9955aac931eac3d48cbcac8f2f9ca388c088f4f1e9c6a65645ac86351c3d18d42ac871e943d78d4aaa633cb4a9888469dab1eac3ce87a91da95906a8d82af041158fe2b085671c3d4f369e68e28ac7b0104b1dc625041d58e602b8cfcac6f0e943ce87ab1c5558d605a826aaa3f019416a821e9f5b547c7d686591c0d58ce0dd818503ad358e2dc80c31ac64fdab18c6110c721014381865cac5f185417e962d878e21244065537ac5a0ac4a9b82a8ac5b012ca8d820f055e17c405a82cf04e558ae0928fa0a00b00340874fffa00a3ffab14c7370ecd589e1d2879d1ab9564e2b99592ac4b355c3d58d5aac471a241385621893212741f8810aa9df0cbca77547d847251f2b0fc44d2bf7028c065536b80b20aec10d501980be090c04d5005a00a4064145828d204940668029019052e4daa802c29905360a3c8094fffa00a57ec7ff829d26d557ee14995faa00b447480282912255497e92f83f2ac3b1a2413647b182be1b7a0b4c7b102d1586e2e485ad27095426a848b62ac3305340ba56178ea64ad23afc3ab0ebe09cc344879aa78b04049e285950b32126c2aa81e2ac2b187c33656138dae57b29cbc431095603a42dd80c30366075c24387f50ff2217c3e99396ac231ddc3cd560b868e582ab07c403078d58361b686eaac170b54120821eac130c0418180170bf6089ab03c6b52ab11a2e345826eac0b0584a1c5603a6da58063d48d58abff037c95d552982c21b7aa7fc01504e5006600c801f021550c677989e4a6ef15ac9bb40b78b4a02daa04c56729fd4e262af9388a80704d4a04522f8af6500a1a5c68b2a51038e1a582c906da038c917827291b3141446c4cd3871e50c214fc4b1053d238625288e0955f060c669458b8962162a46dc563155d215e2528856895312a446d47fd8f5a39fa346c4370d19121e07487fd090d57f6157951b055157ee14a9000abf3290c03c8d2687ab50f41ea8210abef0efc1dd8478abeb292403c8d28abe31eb455f4ed98f5a3b62356c62b03fe1ab2331c6632be157ce023957cabe3197c30653d18a0e4f42af7c74f2a4d57b608184d32bd710d424e44238cce108a364c5050ba210d426893ef0d912bc62e88af087af0f5c28f55e98ba2)))) (q (q (q (ReplayFast.packedGroup 6 0x4e2221fc0e529d510a63cf8d4887a321c49c443c182c621c482042ad90c63a440d995e2840f13749e241f386820c020a8c021002603720a7c62d26d1053631087448203005c00e810e80db1c3c2028a9e80a30244036835b06ba01441cb8395020204f4089814f2b95044e0068608820301441cc8395261e0404089839706ba3d041ab835b016e07cc03680912b2215ec06880cd0e9e55e40bd814f034e0454285814d25ce081c0a8837b0b3a1d1c1568cbf1caa3afc7568c3f1bc63b4c0c2964a855b402cb27838d0ecd05461328375220a10fc2e28150840f59146a241518b4e1d1c79a414f8016005c0bd922e820301441ae8f4106ae0d6c0f9806d012256442bd8151029e48bc0d78187060a17cc2fd86010202481c90a82a92b5200341e8414f812201b40f9835b06ba3d040a8814509b204f4a3a8051072e0d5cac8857b029e46fc2f985fb0cd650dc21483ed02f6003402595a90229054606892290e9d044e028839706ae0d741ad80b700da0244ac8857b261e33f46f88e291c3e58fc640839507321d4c28085cd030a3694b0b883710a20f8ca1184f12b5e51d2028c35b016e05449878e2900a258dc640405186b6054405b80912b2201b402880d1261e0d5c6f88e290ea658fca428df1030a387c28080910af655e470b85c909e24b9ca1080e507c6044c15641518af60244ac8806d06ba0d5c0f98f4100a21d3c068835b02f6005c1e08157016e02fc1038151261e197c1d0877f0aa2395473d897f187e13bc6f1477f9c7e308c733877f1b95197e9878357016e01b404895910cbe3ab471f8c23195a399ca138ea48cbf4c3c02880d106b601b40f9835d1e821d3c0ab80912b2202dc05f82070af655e41ab865f197e3afc73d8ec9187e06ec21885010b660dfc0e893a50fcd197e9878157017e197c65a8e4b186a39c40dd91c70b760dfc0e887ef106d197e048959101a2055c066865e8e9f02442bd922f035e061ca67465f8e761584a1591e5118221bc43188310b664c3c048857b2af205ec00b83c10e9e0e8ca0d8e030c9e195454c865f2a36560a3a7c11525ce197c32a93af191a391c99b88c88cbf32f473c91c71ca515462bd809102a24bec0c483a1074a05eca0d8017029a0f040f181370aa216cc39d8e030c9e53c454c45519c9630d4738877f1bb113be1bf874e840f15ec1ad835d1c2a34ec6978d45175233f468e85b302ce4b6c1bf81b51e7621e20a8c301251a05440d740518122051426c84ef027a0394a3a835d1e820d5c1ad80b703e601b4ac8857b0f2a4bec91792e1035e406c2e28551030e197c02892072ca2081c0068101038a572c2fc85fb087e169c1d1877c855b37c4b198dfa80a301444238225043e0b2ca8982ac80a310542cd805127be0ab232fcc590cbe35123d3cd430f5235123cac09106b604f41ae95368edf166c15843c1844a55241e047679eee3f5c8bc823d046246a48a6940b044919f60a681c48cbf343c67e94711a3915563d489da816f01b424181f300da0244ac88f41016e061c0c594cf28ea04f40a284d90312063407285c70f5616bc76c965307321eb47668e7f1cb23b04758850103761db4079d633086255a205bc06d012256442bd81af06b60d5c05b800b001a003c068804b009a51d409e814509b2155407983010f561d1c3d68e2d1d9a39fc72c8eb105f61cf48c7901d089a46422aac091016e0344a3a95910aaa166ea8992528aab15ec0488357016e002c0d7804d07820344a3a804b108e103e3d5855487a30244ae5839704e50f0691282250c8610a205bc35706b601b404895910af602dc1e0840f0b36573ca8d86a50852151c912953107a1182605a95fc8b37103c1e095830c11103e1e080b70be217bc048857b00da06bc0ab835706b605ec00b801d0a16089420787ab0cbe560cb298ed90aaa06cc4239207084e128c1d195cb017e166a32fd51b0d4a54c42aa440f829a0e5c0f1840f2a6e04dca6f440f829a00741cb83a103c654dc139813729e20aaa1e0c35b06ae02442bd81af016e17cc2f885ef2b2201b4abc86250c3e05ec00b801d0a160534112843f0782197c207814301e6050c21f85d70b8a169c33e877c8df7175c33fd64d1cb103ce1cb80f3022919f61d283a30229197e2bd81af029a142c1ab85d70ab21dbc2e287948c131eac65945558f5a35221e0cf2d295902de1ad80910af606bc0369591286e083c05b83eb0852190c32f83c10a1605ea1e0d40b0ba63cb4b2187a71a9102de1ad820f016e0aac7a081f3012215ec0d7806d02f605340a79591286e142c2eb85c50e8e0f0434f860d252615522ffc7a1188d15563d587471ec247ca2a6c7a1198d0f0633586a9085219fc33e854d0b4d02de1ad80912b2215ec0d7806d02f60074285814d07820d5c00b8225041e3d042eb81f3054a155427892e7284215342e287210d0e0b6c05b92ad04e5155605f80912b2215ec0d7806d286e055c2eb866b108e109c251813703c60f4422885d72c9206cc9f643d1975a1ebc5d543c1841e0244ac8947505625464afe41f380da0244ac8857b0bee17fc008802306ba48541ad810102f606ba080c0910af615543e095ad0cd501b61e883c125ce0394a3a80bf09e20244036835d2b220d6c1ab81010f56182430281ed0bfe17dc0f9898d0df6251c49781850ece055c5f0410186ae) (ReplayFast.packedGroup 6 0x1f40b092830a25361627984db14b23614061807b10ad361e6c390d58f522c426c3d2fd1f4d2ef66c487a91b0d2ede6b78bb58f5219fa58ac3c11ae225345e18bb511a62ef458a873726da516c5db8bb9217b4ddc965958098db35bc3d58d6c9767130494f4b158f522f0252dc07726151ef62db87bc878342f42eb83c107361c0a1e0c35707822c4c3ce839f16290f0685e83531ae225345d98a5b1ace296403b88d30782362252dcbb3073a31b41cf81811ae2253452d93070fb631ae74893c0976742f41a9839d11a631ac5d98c6d8f3a0e7c6364bb3a61e234c1a98d71129a1e7486a873725ae2edc03e8bb302c64104937952a98d7359c6c48c6b0e7a4b5c5e150d5873e362a856c0772159296e3ce8a5aa17b0e7c6c850ad837656d284ac4e70d65424e2db95289b072f0452b8d7d1b0642462dd8d58a1070bec9634bbf83662efa6b8c05706aa085c6c88399074a35c46b78d7324f631aa6b8c7ab1ae141fe0d99438a0df060455e4bfb8d7e2fea835c52b258540762d685d89ae335b46338cd71ae1406e30f87130d553fa6b1081109f7b118c9534fbb8c464da27c0c5590692553a7b0c34729813d067a0827d050e432a7a0d0c30526430279dc03924613cd6025832d0411017602e81a90129396605880d885130a2472c4f2d8c720cea021c04327612aa655480c714353bd679680c1018a309a757cead1dea3aba796caab018e287277acebf05223b0613d90c29d7f3fc413c8fea9d5f3ab48608fed050a432a756c27501bd0a26756829505124302756d0c704f6434a72ccfed1ff209f47f54e4d817e0ac26e5c61d0792323e9d981fa97f73ab49c441b9809e06e2435c3e5086257244354b41a9ae36a237dc43129c1144e0b085128cff39646e5867f1c9a2fec37d8b410e6e0e9496b8c8e9d5b21bc4318e8891b7060446d4ea582be4be40e4487190e2575a733c0c3055a1f3c9dc467f91a619fa72dc03d012e394e00a80da9c8f17042678472839716dc0b081ca9c7f1afc3c94e158b76030cab94e039d224eaa6f9c1891f79372e3ce8e5a8df71bec72d879d1cb135762b58737281d1bee1d286fa9ab306cc06184ab27311bee37d8e5317f6323c0d988d31c9a0d6c6f9938f1cb1355e0ed926527ed01d606080749aab0a547e94a8f83022a3a6a9d1df0fd5354635f87710f25131623184c49a9f1894aed4d2f8c2a583a12ec63b0cf20b0c12e488fa412205c8db85eb111d0cee10d833b0cb533060d980e92b6932b62e183cd08e131fe56187a1157531ee03282cb043d2ec663387ab18d502b605680da956f2ec455b4c7598f60f0c63f4c618ad603a40dd829f03ad31266428bb18e721cf465c4b0b9fda04647ce4ab78e6e31fa55ac5d31de9232e0c588ca819311340644ab38bde56e254dd1b90e6e27ea526d4d91c5a1cf4766487588220262381cd570e062c2c43a91d50b82353c2b68a9b1ab251842f18a4d0946133c03c8d5b1aa6194c1f292ed10aa3a44431935b2c4e318254dd45b10eb356c4698d551aa22a6c9b68d4f07861c0c58585630f3a357439b958110de21d443191ef156a165c55985e50a861e6c35a86d31d12354a559c4db15652ad64698d551aa22a6c9b68d4f07861c0c58585630bc63d8c559c4f31aa6293403c8408953758046ad47039ab658042bc85e10af216fc6aa87370ac22ec49548d511282580c25184db09e6353c6a993a9149915f6381857d233a1bc48cf4703a342469c38191aa85072a6ca21828322a12a6e88a912b04fa442a547c0770ac6473c9da440d80fa1032544c083012206a41f94a698b6e4baa521c24929a128c615e86c493f727741cc89fa942f0e3cad149dd93ba27ee55b879d156927860da838727ee0dac05f955c93bb120c4ee8597073e0e8c52189e1298208843ae879a93c30e7c5448a8f142e0e1c1d18a69042a42da4eec9dd074629a24eec9e11566336c4fd83a514622774547835914864ed43fb8835156a2774b0b8a9a96ef1d4c4144b01a7ee0dac05f8257055d2af61f29450953f4ed498b825895370d4c5444a7d907a27124f0c7ab156927764ee8ab50f3a0e7c55b49dd93ba28c455a83a50f3a2ada4eeca89151e29f466b8ab484b306d41c18258938b1db41c2825886d31db41c381b506d126e6351860c93330bc441287b3293525fe137839504e125d6911888e92cf0b2c321920e92c7258cafc807d00ee2a6a4b1cb0116ad0f7e31183de92a7111c20083c6928315e42f244758d4e11d2494c1b31051106620c855086cf33b43d58ce883fb0d9c0fe48c99192435485e90449193232415f82c72169232681c82bd20690c6e00a800d01310c661518262862f0c5c837906b045641b218bc3172156071c7f343178622071c7f6822b1fd10c46865822b216d0c361888319063e0c6c186909286230c44464912f062e4482464c30f063a448a188d07f21020c44841431f8632424418a909a86330c7c18c8313231922f665f879d198120765bb879d16e9204e3d5947a8f831eac3ce8abc8f2b005400680948eff1bdca5f47678dea52fa3a7c74f006e00ec84a474fa10200e4892465f835a108404e441b883619ba07ec03101fa0202316c61703f91826409881d04bb086c003825c8b3b131425f8424816f02dc97145518c4619b2277c56d189102162bd9233004e021421244d990de)) (q (ReplayFast.packedGroup 6 0x7b4192820306c60554013885f11d906f61558713108d063e676879d19dd02b619691bb0551013629d821726da10241d08ab1013a234ca2d86ef073a0e940268599037a077c2f089630ab6297c0568f9d1f164cac0bfc11b1f0902b64b1809d1aee35cc7ce80ad0016011c10f8f9719c63e64115818319bd013629d821726da10241d08ab1013a234ca2d86ef073a0e942ea8d7b03c615140bf854b031e1784a9789630b520134671800d07b602741af830b1f3a3e646bc8f8b01be02bc13a83631f360c947cb822b0bd101360ab8179009a05dc19380451aee29947c28edf1dc23e840cc8fa31f3e1f6c222836499c7258c04e8ce31f0a3e747d08f9329863e2a671c0df01b609d40238ce3214235dc2b18ddc99c7258c04e8d771f3a3e647c581a11f2e1f6c115886319ca338c67389991d1135ee29d821726da10241d08ab1013a234ca2d839d074a258c6be8d7b001a02ac1ed8d789af735ec0874d7d8202498480281769af7234c00583db013a498406d89631af33e8c7c28fa11f26071c6bacbcb179a0f0c5e84d739f0a3e847c981c71ae335d45eb43639f363e7c1b18fa092c7217c4b189f10ac6297a558c8d326da06244a08cdb0af20d6c26d859903c6040453381af14e305ec005900494cf016c18d810e94cb37443ce8dce94bf297c5388a0913e227ec5318a651562299c0c187710eae06d428085b72a79217e42f8af300f2338a42fc07700f62c6a42acfa90f0a3eaa29dc3a1074a52ea204c3a11ae610246f183a5074235cc204879d1bc910266b8839d07420e94103853b10aa36d40c18de709e64db4a2d8deb1baa234c2f28dc51b9e172c3ab8ddd0ab6102242ac2071ae20e741d083a510aa1e746db48558ade060c3a988d3261e51843ce8dd71bbe371c6e887c98b92102229dc3a1074a1ea43cf8dea881312941f285010b660f0c3e4887b0a76217c42a8869081135c61d283a11ae235de591879d164135ce1d083a51ae535c61ad839707420e946b88dc30f3a37026b8c39d07420e946b88db70f3a36d26b8c3a11aee36a41d283a11bd635c43de8bd69aef0e841d28d770f3a36aa6bbcd7107420e94a368d758f3a2f626b8c3a5074235c46b9c7a1297935c61d083a51ae252e46f24d7187420e944698d6f9bba1e746ef4d6d9f6208c488048cd85ce44ea0c9c193119a0252247c48f0dd135ae2558e669ad321742294d65a47a520a438c045252a05da435c4db0bc91026204806f10d5216e0b085b70ad6216c976876310e135863b58d5f8eae2382429c3e50d6e03a49ed93b6853f0a7c4298587276d1366218884509b11e462c38852890f16ec0d985cb086212aca6a93b7090e14bc3fa879110fd356e2b692a49a5f21ec437958098db03a425883e503024d9c27747898b7210c425582ad0186356442e878898d3030c6ae40f3837603ca633c185289d31962e08cda98c7030c7ec4bc389ba25025dfc1b72879102e03c840a86a30d44909925e880f157c1e184a507ca101a5dec1172bfd2ede0618d56825f06cc073812e8f131e24229425b8366096a5d8c1b323ba49940ec489f830a227a58ac39b29692c4e39293bb0e45066e944819a9177060c45d403f807e4d62190d2db06fe059c1904b11a3f207ea1fdc5b103660fea587c0311a5d04be17480c3025d2c3627586b0858344dc82a82c122a1215e1e1885694b30b5ca60404d809a0f6a529c1b30ac65812527c569262522a60c192e48d93170c364489f85f606ec1c092c2903316f41c687b08ecb227c40c43c18eca36441d18a530eca35c44a68a4f1b1e19546c683c11ada1c0c5868c67030a585c41b87fb14b222a45df81d6961b0e9452cc7651b21294e3b28a531b2102de27880b694a71eac5294a55a5820692529c3a3178635c41e08a4f129a35bc6ad8215073235cc1c390b7219652cc11e8fa09153039407380f114aa360436994eb1152168c96a4a4f949e294a52bc7fb26e1294e3b28d96949f1d946c883a307821d946368d911ae20e641d296251762253410a81b310521d4c6b98387216e13d48704929804200940e293d091cb1d4c49447bda5ee06d41bf883f0fde29a23b2cb1514b223943b288d3078235c44a6879d0f7a35ac6c5875311a60e9463281b30bae0e8c41487028f7b516c9b688d30e6e293c279894d0f7a295c5288a5321e605147fd9341089243ba52bd0f90e4a541c9254a538a9e294485990d7045608dc85f82611f55293e4a680df149e1ef40618ff71ff6294631087430bf619b23decd690ea637bc3de8b0f06b63582527ca4f14a642f45284765a6da234c6b8894d0eca19643b18d750f3a35ec1d28c6303664b5c586835b261a357a472ca59162a234c1e08d71129a2edc5de8b130d5e3594987857701be179426a88e50caa35f452b879d018636541d28c691b061e247fc48e58ea61ea498888e506b62c426b2ca5907822edc3a988d3177a2c546b88d771af20d6c47247bd82ce1ef2472c5b70f521cdc4728d649af335c46bb8a5907822edc3a988d3177a2c5498890d4962725342e091d528c2336c3378d77013a361a52ccd71129a2c4ca2d85c123aa518466d866f1aee296404e92dd1f4d2c4e58a85bd078235bc6b8894d1afe2c4c6c986af0d2235e498780df257629626bcc66f1aee43d2589c8d31b124db46bc855f078636144a08b130306) (ReplayFast.packedGroup 6 0x10c40da85c90eda0e1c9fb935f0fce1fac347926d108a1f7c35a85330e3a4c1c333895086cb23e448680130036025c27b89ab00f23e221a6c4b10f5624ac0da81b1121a0d84222876d0b7a0e1c96889cd069a250c0c0879d13c64ed43fa87e927ee02fc12c89b508620e8c245425987760efc12c434d874a1df212cc5c31ef906c63d581b109620d84222892b04b20d5c1ad81e884b30d5c1d08965074a26243a98eff13560eec4f187711aa2238446e89b5107a11d412c83c0836306c4010801b09621eac47c83a5069a0e84087434d86c2111430180210bfa006c1d082730dda25941ce80eb044e0d320d8c4b10f5624ac0d889b511f21114010801b021a250c07483648efb1e744f1456799ca25421b2c6070bea29944e68743070e1cdc832434da06a40dc1619044836312c422281b10af60d340dd83650ace1e949ea88c511fe224479788ee86cb24ac47c85bb1ab20dfc1ad8978869b12c447a81b10af612c41a6836512850d360d8857b0026008422080db088a10c42e486070a0e00941de85670b5a231444888930fd20d3448c83658baa23da1a6c361036a030c9788efb1df20d947f7834d061112161ad89348363110425884f7088a0eec010801b11d206c40ea810d130623e447984a721d106c625888e9088a258422084f711ea12ac286843106c2172430186070bea17143a189010eda1df42ea93d1036249cc4328485004e03ac39b9068890b12c422280e5090a0f943d589aa92c3111447a84ab074a240247ac7ab11f123a622084b109ee11144b088f5088a008400d81d5021a260c47488f90b62159c25387a50bb223fc4488a6111df3a449b888ee930712ac9c648f5888a12c447a49618026008422080db139a249c4fd84a725e923d647a8f490aea16444758939128612ac2b58d63123116462c888f7874a260a47ad409139a249c4fd84a71ac512c62228013004212c44a088d328b64db427980db11ea258449389fb036a1db41c388f693070e745cc49619282128c2bc85cf088a0d5c4b08901074a2e624b0c4450862008400d81d5021a2584484891e92c310c44b7890911e5240648c88eb18d224e247ac8d3136624841ab898328da0d6c4b644b1888a181c2fa89dd09624c3ca3092b309e6234c2d4874311ea240449d83a5122f1e744de4901920224fc4d483a507420e743b689d912c2507c47049018862172428088e7123e1db466481b529e5239e1dd88e691eb0eec48389051216239e2528737078646c2258c9dd088a172421189b1096224044818907120a239c0da85bb074a10c448b88d30ee2242c28083c3137d12c621180131362008406d84450962216e009801b012e0eec012802111a605dc42d891f124a23a41e180791f45216e42d89fb24ea26a242dc3bb02c241d47ee83c3018623ca258c921134a23d403c84b111a6216c4d94cef924e27ec4d480791ad527766778013004a234c0bb936d28b607541b084450776008400d8d77021a025ca0c88e911ce23d447989dd0786058483a4d7799de4db44698013003613cc0a28483013533be00988d326da516c0ea802101b613cc6774d73890619b2677c013004217f42fa801b090619b404d872302860b6c08a4ce78e6e43e2245c1d5088a17243018021003609cc08a896501e2075c3fa87f910fe21a42978f051e0e0ae42454ce586aa2622671c737139d0c9e3ce832699bf45848aa828b2219318e35c9044884b23ec7aa89da88470eec00983bd003615dc21184ed08492e660c492ae956316ec9af447589d6035423a4a658b863d22530c507077a15d455a4425812a109252fc4e30d4e32b24e4c56f2159271e05f93f693873bc47e38f5e938306ecadb49bfa74e3852211c3bb077a15dc276842293630eec00983bf0042170495491d509ce15c487584710d4e03624d3c1b50b62491c06083831b6126560dd834e930b4dec9d5496f81d2318a49ecd532629248e0c0956a921316e428083c30abe4e9442e886f089e1e1428848f7822e172422084310b764bc406180db0fce3be442248c5894e4072381c1b325164ba2222c9c70e06248c4e38013004a23dc4848445118a25bcaa981750e724e6a462c8c5127a0e4c4c2493d877624f44b1cef106623d7a49ec8f71212060c4e392b7137d23de1ad88ed0c0e17d43a189c7137e1cdc009802512de05ec9ce48ed8b7e3d22462c9c7132a248c2de8387118a24f43d589c111ee23b448448f7888a1b7a476c9c70f52270c49187ab1382004c30380210bea234c66d8579137e1d0c2e0957f0e6e26c447b80db01863fea462c9c70f3a0e944e447038f5627022f4c2512c79152e2af873d118914ee2518f23134d11161dd815702c23bc44df425b8e6e096a204c3832b350d8e2d88b98864f1eac4f1418f818e030455641718d4a538a0aac61308063cea083c24d29dd04160b880a8809b172421888451ad1009e1d083a5009a37ac1d083a5004e01343d48de8809b009c1d0879f0f3a379a013c53b042e009c29d8409072e0e84670804d15622c62026c409072e0e840138a610a764db46dc807b11a636f4a2d8dbb073a36b40c1804d015b157c9419388809b05845e440278a76516c9b685d708120e5c1ce83a1074a085c558809d009a3d8c26d85950b3217949f7835f0a821514110849b0932041408386eb1d5e1c0c056818f037a))) (q (q (ReplayFast.packedGroup 6 0x1ea449641b1833a06c424287ab13351216242819d0362111430385f526da264425488d328c213cc4cb89930e86239a254c48505c606c422288f1123a0ea43c48992890b06c44ce87a903390b8e24281b1033a0b8c1d2879d1345122e2518c68890b0e5c171447f8ea6060c43d4333a51e0ccc28f44258e6e26ca211c73713510eb63d5819c85c7067417187ab12850b8e171893f069b0eec7af8ef10c0e17d492b42e385c60d341d4c5c1256626c21a6c19d0f522512171c50d123206c449b819d088a004c3018607004217d449d834d075224e49b689451eaa23ac06d80c30d520b8c3a18737205d0ea639b9558869b0e644a586b7069a25149b68938869b12941f286b5086216dc35b8945069a05840b3848512050d369f291c525dd09667ae834d04b10e9e7a090d285c71a4449d419d874e108c1dd86030c0e182c2fe85f5033a11d406a89e51de609661dd83bf09d21704239419d83622684212894908460e9c0ce825928c2277a12cc3ad0042180c137895f003617f41d4822712d206fc2ea8f4104b2431c85d82b521a50966283847f246d067621181b1134210944a483ad0042180c137801b0bfa0ea4113898f12d20e9c49883bf088a0eec0098025033a13ac12c847313ae17044ef82e3095a15544d7891102ee41c40b08957042a41b2171d0b9218a0ad4867419d836226842128949075a180c4af8969088a17d44f286ab033a1ae434982e3230910964988425122206041d384230776004c1df80250366122c4ef84e90bbe1704ad291d50ab611cc4eb8177135e02fc0b088c3039641dc3f5840127ad122e0d884d91341109621183a7284a277c7a789af0aca24c40d98a6513ae4c3424543a7884606c44d086030c0e182c2fe85f5074e109425483ad129213844d78eff286113862548445074e10944dd83a313be27ac2b283e50b92231444888951d220d5c4c781850eae1e448e144a9874e108c0d889a1073227ac3cf84b313c910961d389bb084606c44d084450952277c2e7857909c226bc2528425129206241d483b1255d10962118445036226844b484250c0600842fe801b03aa045481f84f313ca1b9c63144e19dfe3d52259c4f3128112a649881b113420e5c4a481b3088a06c44d0842313760e9c4b48397129214ec212843106ae25a42fe801b131e089c8e193550965109607280f11be625221d3c4451376108c0d889a1122210944ef84a71262491c4488e91074e25a4254859089670eec2ab84b3135e27942789071217208544ab44a9830206cc9b943a792620eb44a483a7131e26ec253924711223a449d64425926224444dd842513ca3d544d784a911a6275a212c4f326da234c4d784a512220eec009802513ae05dc0b0909c8847109448885670026008427089b1084626ec06d885a89c3006c01084e1021a0e944f5879f13c9138622281b1134223f42b3877d084a24444988397129206040d981d70ff221a442984e1073227aa429c8fd1362108c4dd9335135d13863c7893103661094488818111fa159c22286030bfa279437184b7272e1adc429906709c226ea3bec0e90b230e5c4a4447f8eee11fa2b3c1b11342159c4a483a9131e277c49884251222111447e84b5248e22543ef8a4f0b624a7c02b89568acf23f4212891113be111425a80e9030224c40d9933b248d10960d889a1084a277c26cc39908fd109622284d91292006c010810d18ca24c447e8013004210944dd44e189c226ba26cc1b1072e2682245c35b130111fe3d089ea884b036c4b741b18362122c4f28931070e16f40da8445084a11fc48884d911fa234c4ef87a113d60e944a485671376096405f81cf0fce3a449da4567894e22e226cc4d911a6277a26cc5bd07760efc2b484b5134e4cb46b1895f112626ec35387e90b86271c23c447f884a06c424589e512620e1c0da876d088a004c010801b11da29944ef89bb0f4227ac1d1896908fe23f406d810f25e2030c0758ef72c361f9a23fc8ed13be15542de8eff074a26bc4a4856508fd10960d8848b13ca24c41c385bd036a1db422289d709b2277c2ae87a113d610942aa847f074a25222aac4b5095a23f477f89ae88ff17644488e9126e20d5c4c744258f4227ac4eb8501126216f42e48911084a1f9c3f48e91108a224c923847f074a56144a444d98a0216f40da876d0b921554488816128b64db44dd84d9135d155666d85790b8216449b68941137625244d784a308622422245c1b1126216f40da876d088a172430186070a0e182c1de85fd0bea3bcc3cf89eb074a252446989d70a02122c4888cdb0af2170455a89bb131e10c4ab49370891714042de81b50eda17240b093150fce3a444228995086223f4a3089ba83631eac0d844258b6233520d8c1b1088a122c21287a9125a243c0da838725a2234c4e744258af2234c66d89410b82164425187a9125a273c4db894508621e244848425135912c63f79314891706c42aa43658e6e27321a6c0d50d5506c60d884b10f5624ac222801300420d341b289b50916036424580bf11f224340da83bf070e4b449fb89cd0fd6297c42c87df13564b4ca2e8566891723e40da890d0776004c1df801b070e4b444e685c308e657dc27186a7012e26ac4ad807901823e121b2c7ab09620d3447c892b0362243422280130042110406184ab01b60d9425580c30b76) (ReplayFast.packedGroup 6 0x2d320e6c739071a16f43bb8597074a336c64d81b3039a36cc73841cd8eee0e942cb8cdb19361dcc4b6815706ae38cc0d981cd067a1f9a28ac7770b2e2d4c66d8e7a889715fc4d2838d089614543d587730eee165c2d58b53036625b40ab91dd06ae1f9c19e8e368a2b26942bf87770ad21eaca32851493530e7c1af49a7877a043438289030da612822d5c7770a2b0e9464f444b934a15fc3b487ab071a16f43bb85a30b2e269c39e81670aba14542d5887910e6128c3f888d503921e3405f868f089611dc73449a78eee39d24d2c7770b2e37fc4d28b2719b6269a4d2c7771bfe26946fc88d3134f1eac6fd49a58eee37fc4d18dfd0afe165c39b87ab1bf60e949598c7924fa29d24d1c77713461ea46ff49a38afe1ddc2cb87ad1346336c3d48e7a93471eb43d488b691f70e9457048b78eee2d4c73d83a5193e06cc45b87eb10e641044698e748aff1ddc47d857f18121ddc4cec7ab1819264693d8b9493170d54563457f8afe23ec4c88be68aff262c47d927b0afe266e5fe87ab17f115fe1ab857e932f310c4c9c7ab1879262e1d288fb17221eac5ca457f8afe23ec56b87ab15b523ee2bf859719b62b6c2bf87770b2e336c5668ac9074a2b1466b839f159515fe2bf899317ce2fac2cb8e0b074a2e0c667937f25662f7c5f18c6d141515fe1d2857f13261ddc6048c3f1722335c1cf8bf88aff1ddc469857f180e561c5c3457f91a61d1c0cb8179070215fc39c88fb13162e3a47dc597030223ec5b489fb0f5230dc667937f182a31b461548fb8e724acc62d946b28c21ea42418c37184a30646178fb7080d15fe1c088d30e8e065c61c88fb0afd26563d48c0a932726443d5839f0eee30345fe927b165926463d58bea931f0e044c5c163213525868c5916d05720afc4b049898c461884947483f907e472a4c2c00f0131260e2d8889c8677016431c82bb067515fe28681792136059c2bf497995da1eac57449718ae249224b7c7ab186925b62ba924892d744dc163917692d30aa414083c0913318ac94e4841908222624b2c2ab05060f024b0d0592a2e457241fca57107d257e3488bb892b70b3cb1a4953859658d24a5c4172681252615f82f2928b0a8c1e049438dee19d4226869a927f3cdc11c8f6a927708cc48c4939848221a249bc0150dd524d61a3951e925b191c16b82268a9316842a4492b86b6542a493c2b9294124861c783c0923f1cdc61b491d868e534248cc63926d5244631c865c921f0af4a5248ef880623ba486cbe902c23882485c053023e0202283c03d0a0e142c05595b09213170c23b49078c76526c44586c4920b17bc2f886e49207006c010810a9203157c95e47f38fe6076a261c5530f321262097c4c3025d23fe2ca849891f71cf461c448597d612147168e111b522a0c0978c8491ef07ec257919691eb0dd479e48f3a19e433486890a71fda11241ff84e091e33f8480a43c988060f22036c12b00d923be018962e822702ac08948ed8ac258a2475c4c11ac5138601d84e080ff00ac03f48e98ade5032205c5b90815101e2d984068b5b16b45d948e78076372a289c5630a2522e630c8952912b0a34a3e45918c3a1642254c27d0951224e151921c90d30b5c7b0485b8cf6406a262c1370989197e129865e8e53010480c453f849214fa0a6c72902992166168960c90a73d1408641078082041a3c5c2a70f151e4605d95748d1702ec345477d9e220432382cf1702191bf67bc810c8df70b2c90785f923fd1ae62e4926c87ab170c1ea46b781aa5702329c5bf27a5164601d83ca8b03499497845678c86092c58a82608aaf16c44c24075836601d22aac03d271514ee59a816117d913f67ff82b1078113e601e80af02760362270c61d28ee07ea1f0c027076d078602483e108da07849d844af8c3646f2254c2b7014e5312242ce111c5a130c54143d78b860f5a222c4f91ea213f2212c20b041217c400682708847186ca41440b89561bea1d6c705075a1bdc37e90f4875b434c37890d086630b4ca4742e3973a08545ed41b18be64c7a0cec7ab1c9d05de1bf82fb037606143d8907f0b0241aa086c19d021a0c9c1cc81b0821b181c2fa810d0e8a0eec1988742821b11140ce82e302ee0eb400d81d500424db47aa810d0e6e102c074904688171ea447d43ada6da0eec7af84a882ef0eec7af81b1033a05dc3ce839913b105de0ce82e3075a11140bb83bb081615840d98737261a43bc1e1835b18ca25b2205c56103664c341ad896a82ef0eec7af8013004a05dc2058905084615544d4440b87763d7c24284e108160ea4212440ba142338c32984af0e6e26cc485818104b2102c4fd42598c0617d412c44e189c2155c1d4853a8aaf004c1dd8f5f004a05dc483855582c241ea29dc01307763d7c01281772a961ea4487818102c24a1c84f8403214513861dd8f5f13660ea4254c7a9139d12161dd8f5f094a1214254890b28ce33bc4b8835321e613cc3d4898a89530eec1e190ee890b1cdc25284410c0617d44858cef090a1aa4671954b259d1216279878721bd0eb60ce83bb075a24ac24287310e6e3d7c4934485890a247c25483ad125624841dd80130c0e009401085f5003613847af90ef07862492270c7430e8a0cc61988ef0890b0eb4495819d26da121226cc5610a0217241f28d2e8953067425487ab125512a60ce83a9090b)) (q (ReplayFast.packedGroup 6 0x48e251fc01d001e03624b9c00d12e5278e0dd95b326e1277631787b893b3010410449cfa1ea43b41ff90f0939317bc9a649c7839a5864a2a49c58f160d6429449bf86b2083212fc25f078126f6312866a936706042b48556936301e462949ad8dd2241475149578f5629224aaca470f46292a4a8c1852ab5253e469817a91a334d43488d4a8eef17cc107475d84b6352c3d48d4c8e7334fc3ce8d408e5f33ac9218cec8b5f33ac3d68ce888a3114420787768b03103c6a1452786160d6c02b809c8a43168c3cb84a085ff0bfc39744298b024eb217ccc571a1a27ec6938d2d1a6e06149a4425b8f3a10a20bec17d18b21eac62e417d82fa34743d58d2082fb26b40c281d50eda06ec0be894f12a22ea46a2838704b61d4c3d4879d1a86351c290815706b62c0c9da90930fea34ec96187e9107a234417c93f706d602fc12b85270e624a4c2d7894d13c20abc10286a702e24a14ae9875d0b2e1e6a2d7c1bb138a0e8c6744527870e16f43b685268a430e1c2de86df06b62c0a0bec40f0b5e26b40dd876d030a173429087390a021eac5d6838726e21e840be87f51a9a1fa441e887f039e0dac22180bf04ae34cc1d18ced138a0ff44a647398f5634fa290c5af0eda06143d093710fea3a4446888910f562eb46a683870a421cc4293d32f0e7114861c38bb102ae1eac2d781bb0eda1734293855712aa34cc28e85211a52150425693c91a7125563d5895512ae231425c8d39087634a2293c55b0a4e1594948852110fe34a42ca8d33115a10c469c49ad9a1e1eac6884739870e1db40d9937119a61fd44a687e9107a2c02190c7a1175d096e12d89b11365096e1908c4d173a33cc67881bb030a0e1c3a988d304b633ec2bc873719b617042f28cf70e7226b4978926527551ce698784dd19ea136467c448b8f3a340a190c32118a22e840d9838d11a61f8468d432186422e7c627946715ee15e43d4879d0cfe344c469945b09664dfc9b685e51a1a34244d68d0b0916341a190c73919ae0bec5bf832111a6315a4d9c9b319f926c63d589b09367343ca7e8c58936331746808d2124f634424d6ca41147e28f45248cd714412426353847501aa13ac35b82af24020d2c48444198e421c9436684188203040453849a5886a4bfa4d1cf5f243e49124c4d1e12711261e169805b092604e44c143c78c3200d41e34983816a043a4bcc979024604ac7c549799f3a048481c4977a19e3e940928ff492db185c11d91bc81eb17bc07a4961846a0b0c405c02b101523ee0f888591dcd22de2e1932480c7018c90d43918f5636a213ec27d023e0adc254839105e520b61c394ca90571d04948455da1b650b42ae856316e91fce2d1859727951dde3d48d428ed31da45b645878f5a161a3b4c7a916dd16ae57587a915d91686871878521cd16267eb87851fa515fe46987468a2b1eb433f4199874a0662258d38b0016512a0edc7e70a5a380a0ccc39f03b63c6446981db073e38341cf81db033215fc258815f0a2a519c0bb818112ee395228ac5152892324228ac387036a1da417d897b030632fc3a992c2896325e493d8b430f562cfa23fc2fb08fd11de08f884284b733ec6268d0104b62bd2225c00b26ad0c0e7bd8b6e83eb039c4e441e982be296a0edc3570afe06641c381f5089607a423b82fb0eee1dcc18181db0f560e941d18c770eea1e5c4b0447f842a295223bc1db074a22da0edc387036a16f43b987690b2e20fc3d5833d1c9e25b40ab91dd0fce3a440ed83a31b69076e3bb85a303b64ef454580e501e253ac2c143238fe6260a0fac57f03320e9422581e906ae16242e38387036a16f43b985a30ed2165c2659371030a1eac3fa8bb10fd220f40ab93f712da02fc711850102fa21fc25184431c2211dc1d186a71b5227146b341e9874607a42cb8cdb1c520e94640844b0afe06641c385bd0b4636940fa815706ae37c40ed8a7f064658cc3fb88352c2e58e20edc1b524ce076a191c0e501e253ac70b41f583320e942cb8cdb03d23204714857f070e06d43b9876912da1d1c80583570f2e37c46d2917900ae33f48d796170572574441941e98b2e336c1d281990afe1dcc0f4815702ce25b41ab88fa83d306642bf81e90b2e336c1d28cbf03ea0d5c64641f58e721da493b882b1076472a0f4c19924f60d5c2cb8cdb0afe06641c38e550e7207a423f85151c960c8c2cb8cdb0ee625b40fa835d1a1d11fe258882c83eb08a42ba85a10ba607d41d1952f0356211a0f4c59719b639544c38777074a07a428a847f1c9514561c381b50fc111fe3b985a10b2e174c2ba896d13124a640d3940a8897066422585ab08fe165c66d83a506ae145247dcec92a8a32d223fc59719b60e941ab847e8b57112c1d281990b561eb43d58cc2916f1eac64845aba4f61eb41ab867e8b0f1eac716454b8f562a0a28ac7a9197e49ec72a447f9da619fc66b8cbc8897165c66d93cd0f56521219ec55d26190736006934e833306643bb89a3039a39e43d58e7e839b268c3bb8199134a15fc2cb83a519b632745a894671cfd0666225857f134a1ddc0e68197116e519c2de838d02be06641d28c9a833315bc3bb8597074a4acc667937f1452325464b80790b920f9498581990b0e1f6c23f839f191107361c685bd0eee165c28a81cd169e23ec9598ccf26fe06cc4fb8b47169635642a58b49212a) (q (ReplayFast.packedGroup 6 0x4f0c9fb4b6b818627842dd8c991cd610c4255892321220ab43c18d68956b39149b88cb093c306cc0da8c988f631e743d88e228aaf355c6ed430386060ed669c8c3486070c0c1da8ab50aae0ec46104557956a27840ce84550ad2274c6108d0d0302155c3d58418956b272c1da49e1995635ea1dac19d08aa0ed444189d3184232ac68187ab1872106492388911d2227841b18e2293c330844418353074a350a20cc9d70972129c74c843b1d750ed60ce8455186a2dac764879d1d96106470f9467196a0ed478c44199d921e747658e711afa1e7476583531c961db40da93710fea1fdc3f4883d106a285c1e089e103fe34ecb0b83a31bb10676220819d083231944e5841918ca2ad2675c3571c952ad6220819d1ce23b243ce8ecb1afa11040ce841906ae392c66b855386b6387a20cc55328b6106454fc3991ac510662a9946113f6516c8ea8d63074a35643d484188aa711040ce8553139735e47644553888206745b585531d2a11040ce8c350e363b1c764879d1d96577c1d18d7d1bb23adc764879d1d9639c41c3876d0e363b1c0ea9467153e03c470f83c1156a044481d471b8f523b222a9c441033a30d46bd8ec9139a272c3ce8ecb19d610d436993c909a24fbc2a9879b0b2e1dcc94c89b923a6188c38d4ceb9d921e747658b6b1af63adc6758d7d874a32d2675cec90f3a3b2c738876d28ce31b470f89fb156a0f041d18cea9af73b243d48ec69af31e741cc8eca9aef1e747644d679d361e7474c4d63a8d23b443cf8ecc883339d43b48e99197215b41cf8e4f0aba1fdc3ef88a91a7e0d6420c4d59a3aa17042f1946128b6133c4fd8b6d196e3a5c6368eb89aa7392c1d98dd899d72a7c6ec4a7d997607663ce8cb8833b34e40ce8ceb03b2115220cce4f24f6388a0ecccab18420e941ad8c21073e0d846108d430fea1fa41c387470b62120c20c89fb14fa07641e04d438f56157253ec6a7070e168220cc3a308320354069859f078208245ed441989d60504ad58419078258d44ec8280883313ac353841908e9157672793711971102633f9371196d07660da8408839f060c983419d833a0e8c610419d833a0e7c610419d995633ac22a81cf184206743d58d03030637741d283870bae15744fd81b50b6234346ab8e052195073e2eb855d036a0d846818c211e322ad41e083a51a1a06040ec81cf0fea29f46d749d38f56274a0e7c18307820e0c0da85b126e21fd43fb87e90fbe073c05f84eb034201bc0a24ab589d61a9c23a80d52a420abc20c8ab49a731eac61c49b98d3a26e2697c757105134b6250810c9a4f480435b4d2581ae571a68dc399184134363d58cb898431e846104d0b819e4bca683c4630561340e3d58b6e99f71e841d28c2099d71e846108399110532ae3d687ab1d9930863d58ed091071eac73a4455910632ac1d284549107120c6968ea70f3a3aa4610839f074606cc71e8b771b9114d63b689e088ab3aa43ce8ea688a7114c754945b1d9e1ea476844539da2110c2298f6308a9110e22184558f523b3a221c4311d7a10bc9b684db1d3617942a0849b01ca115422184bd27ee27ec3f382071d2233aa22ac38721bd114e2e08ea9036a0e1c3b685bd1da2114c6c58d0319f614d42978883108a1ea446b87e71d9e1e340e784db2b39114e768856f036a16f434c80c7142e1fac3f687a90fbe2184767845308aa4db474d84bd080227ec0d08207030232ea681c5c11d520e1c2b78cfb19de341c79083531a063942683c1970e8e38940bc93f29a0706d41c3876d0b7a060c67ecf1f0b1d33ee2ca83870f521e143b18ecf26da438c87084831d361a9438c866d21be4fbc2528ebc99df30eca0f839d1976519c1a98e2499d74cf465d429b99d60a6c894829d20050a6e14c829b204533b634c86931a4a3ac2675d02d22620a5c8d24ce98f2223d2647c579031206ba578c5c115e11646647859099cb3bc423186b299bf0c14186494d85020aa44a64cd5808e58ea669c143007a050265ec59906f52fce5f98cbd05160a348144cbda48245e25f9d12f223e0a44803431da0fa0c7488f427799be2fcc13f827697e72fcc8934a89835a2a2264ecf43296604f248cc2bb0fca2462640c22518d3002c00a80e08c27015431c94628677184c3b1833a98c7459c15f9052962b0efc58a4c5b9f82459c62cc90f2269314e7c39027121e40225fac2450c8656fa5f9ccdf04f2446213bd16104ee45c25f1cbdb17bf2f7c13f828b21812f7e853827921492f6e85590c304ee432a5dfc3bd077e1264086428787820a0e1418bbf050e09e41499110850f44741439108977f0a0ca21829922b1153e127854e97730a241e04a55815e2952138c0af04e12ece24c884f0dae1a2c24d440797e62fc45fa840717ed2ec6057897e920316cc48046d18da21c825ccd53f168d2e0e390863d0e492cb687e90ff04f24402593cb27226a09dc89b4b27851609fc8994b15877a295c08646d18dae043436841cb836606046a981ca952f007c54b4b038b925582580c4b90aad2b268ad8ac9205209ec8b44ac9852209e48084ac5958a413c11e8f8c958b08cc1188f90956b04fc198872094e3007400780e094c30aec89a4a5b808204f252bc4df093505de0af817682f7005c005817a94ab00f40704a4f9e82431a523cda3178a058458b4a41977e4a3a0a9c00f02a6) (ReplayFast.packedGroup 6 0x301c3b6833f17ee1d4c4b780fb01860be45c7819d08aa0e949b68c3b1282305401384db11c230aa17cc2f901860c0a17cc0c3180e0be44fd81d9018630e419f8bf7030a1d4c3d5879d186a30ec9b6937f182a3184615433f818630e43ce839f18750be606180fb03b212cc1da41d9867e030e0618d1b081603ec20c936d1282136c279835703b2030c1cb8a7d033a27ec0618397097604446b780e7090640e417282f889770e5406144199396030a205c1d91ac50ece24482aa86d7562c0a141d98732030e0ec8cfb0185076607d81d901860e940c4836b282e4db44a08cdb09b616640f184f309060d6c0808a67191d0dae15980268187076407d819d08aa030c64c88831ce2250427984db13f61e2473540c383b227841b580c3033a115407d8a7d070e250427989fb09b61e241ab84291c89030e07d894109e627ec26d84a326da067422a83a30222030c2dd83870eda102c6ab8ca31962172421880eb26862194784887e86d727840ce845501f60dac4fd83b318420e1c65a842919d50ece1b589fb033a115406184191a1a1eac0ce845501864fdc3f38e911aae350c1d98ddc88334fdc3f38e91196a355c9b88d5286d70dac20c87a11aed110e26f94e688333084765436b86d6343465a436b81f6076422187ab01f60d5c0ce845513a602dc7278e9908320daa221c76d070e0d5c7258ec9268a154a205cc732122374a1b5c56507f507661b581d9033a115407d840b13f6110c7398c99025e36f2221c4550186110c2ab8cb6888711541ab84bb018604bc6818dae881707646b180fb0ba6102c65b8ddb0b9a32ac7638579261e336c1ae8e971d9a164c4a083571a7a19bc2b5952f09ba19fc32c82152c2e3ae40c287531e965162205c0fb13c2067422a840b12820d5c26e844309771ea465c44438f52377475d89511c9d102e655871a83b30e8c6b140fb81f607641d2844283b303ec0ec8c0706070e6422141d981f62e3c0dd876d033a11542dc8ad50606102c4fd89231856076461b937f088730ec3ce8c3883b303ec0ec440b81f62e3c0dd8ad503020c0c0ce845508164acc279936d0bca165c61c8c150a861e7461d937f07461e6c615959917a21ad455e440b81f60cfe61b81d98f5230e207dc1d901f62dbc1cc93fc83b303ec1cb840b067e0c0c9b680fb033a0e644fd84551ace12f403c844309b6076425d440b8a5e0c0c19f84f30bca150495985950a06295c07280fb07261264ab3892d0ab60e649b6840b033a11546b784830aba12fc94d809b00820c5c62b81b32b6915760a28f9d1f4a3e649c182b51f463e6c2238eef1f5114be19f830326da03ec1cc84831ace01f439c450381f60e4c181833f09e617942ad839926da102c0ce84550a5e06045f287f70fbe06840ce84550906140a297ccbb194632c46398d611915140e6b78d6700fa350469b8c570d7e12940d9906e85f311544fd852f18ae06cc17c41d98a0635ac0ec452f895612f474745038f3a3aea26ac00b1ca512ee2dd8cbb1d7a06cc255892321221e0c229c0c30b7610c41568d6888170e5407d440989aa179219fca9f01f504b63fc87d3025903ee07d83a506d60cfc73b879d1ce90cfe1d293ff0606067422a84090f3a1db40da830326da067422a89d113aa3a6420589fb097a01e419f8ebb09b6110e97a8e5b1f49102e9b68e99040e3aec1ce83a11c9e357c6ee4409a6da0e9474d84531d7a129421885c907ca1db41c381b50b763b4420489fb25e21f9c78f884488134db41d28e9b0ada13cc1ce941f1ca2060c2ae436b874a358a10cc4830cdd03ee181819d08aa03ec10c433f870e4bc43f688610fce218c41d876b0b9616ec21884ab0ed2102c35d86bd1562211434b852f0a060dac3b2956e81f70cfc3ce876b13c216ec73a8b6f19720e1c9da87b10fea1fdc3f4883d106a120c1a992f127ee285c1b58d3f1c9e27ec05f83c104ae22ec279930f028205146ee80fb01360104154433f8f1e358a10cc9e10606067422a8409043227845a68c991cee4dfc5b58e6b13f64acc987957f0b2e397c2a183a307ca12949d18dbc843308644fd833f15ce2dc43c4937f16c90cfe1c392f10fce3a4419f93b519750cfe1c392f10fce3a44061876d26fe0cfc55a8cb10766355c6e9433fa5e21fac44087e70b7610c449184ab0ed22ac465c86b50d1e1e141cf871d2bc2322a10cd2b309e64c3c2cb85e50a8608645738b7116ae4dfc1d1839f0f362d9458e8b3d0d6a0f9425280f118cd086627985e50ab64c3c3b685bb043232ec2298d671da217340c08ebd07ca12942218cef1e51086627985e50ab64c3c3b6838726fe0e8c1cf84bb1d762ad46588e451ba61fd43fb81810ea620f441a8219067d12ee3b683870b76172421884bb1972322c65181830ea60f94252855d9ece163a25dc4310b921db41c385bb276a1fd478f887e8813102473987a91ce910261c389e1033a115425d89fb25e21f9c74889c10aba1ea420449c1873e358a3b4c4ab0d7112ee6b18769070e0c0c0ce8455261e0e7c67e89c11a723b3475d84bb09ba437a69cc7a9196e3ae433f84dd28d64dc42f285970fea1fdc2a1879b0fd21f7c9fb9227017e01bcaab49c18b7610c44e04cfd9d2e1ea474c49c18b92358c2b683e519fa3b3465c87dd13820e8c6ee4cfd8eda0e1c3d48cb70cfe06043a98cfc9a07)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2041fa84011f76465a3b3c2bd12ca1b061678bd48983015439084fd04ea322c8b8911522ea45dc37a802f084619d430d863b0ffe201c4048785110e21343e287bb22f222e43b3862122de01247dd921507ea1acc04084c109561b043ce8ed2991701546158c7523564684896812b005e108c403884d0f8a22e4040919907ea3eea63ac90f057a2034904880110420bcc09591270846467a5dec4fd06921c844b280af177a45c488a917522ee44dc37a8c7504ea31f60708c250092111c8b74c75805e45c42118807109a1f1445c916f1f760fd4633905500a604840404c7384922eaa636c12b023e4172633c24912cd2ef661584fd06921c845de8baa98c31e746214c5792d6183c61d4bf7a3560a3c896434986922fdc624cc3b21951dee0f8877b2c4530ee87183c1051e42aa445c3c112ca30ec8d5888b0ce60b3c1374c3b851e44b461ac67511152fde4b590cb0c1f09d45fb87090c1d2fde8d5912b121e00bc91e88f68c1f09d4307912d1783243c15e92048c1f09d401788f70ffe482448790e486930d243078bc122ea45dc3798baa978330ac30783491755183e30783c104921bde5fb91008c1f0d2413a8bbd1782183c32186f722ea1e1492891788def30ac5d5460fa26e45248a586f70c1d30ae38486ff23550d268558349219630861e08c15851e438a603d055051e41825fbd137051e45221a4c6ef04ea2ef45e083490c1d187601788f710121eec5b7811f22de45d48bb861d297d2dbe82d905520c6418430e877e8c1f44dc880914922964134211920d12910d264b282c906924454896904b057e2e6a1a4c2750dde259401783490c1e18845e78b6f17ed0d2627a83490c86088c03480af0ebe3054603866d09da13c4a444c07823e522c7ab8c06982b3c347858c07a85219b25fbd17517a31e148bc4bcfa0c21e148324489891225925e0c96512ce42da5dec249216d2dbe08f92aa8077187401d822d00aa1004b1694948da3046c421441380b62dba0c6c05f0496190c13094b5013202542098421031a1564335875b0da12eee323868723ea0b34799822707561b925c7c22b051e186c3b382bd115622bc9048803292a00042574b7183564a6a125c05f04962dc2587cb0f2ae21bc25c5c84b161d249e20a92028007249c00191bc8c2b00c430a890b288e527a20ec05d0132104420e8f8096e300f409d8f5a8f8f111c270465d80621f1c45c4609856a18e432e88890c11222e487888b1311252608f89488de31bc4a4e4b6f827202625b5c62926d12d962408c2e96af2f3460f80f117152d360628c24967b282450a86bf143d2cee5098ba500f63042571ca1b183201e456c47c98abe1f22531d1e5120124de24991e6925b03ac60f80c51775140e49b892c88131b4c28141898aee102207dc18901f51a263449516936326c4571807b15bd28ee531807d147527e64f880f113f126c603b89b096731e746134b1da70e2b6a585ca07158e2e9c6368ba295e32b9c50a80f114112b9e07380e9179d2b965c58b8907862e3a2ddccaf0b7632e256acc290786307255ec68106962ade9158272956b2b9457383c315c514de218853692bf257c5e086991849257e349895e95630aac799834b24312a7e34986991d6521b67ee8ff30a1e3fea432ca3f10d914de2e6887f0fea219429b4a7d9e82438a21bc43712fd299e14690aa8e7301e439c4a578f3a28d223dc27508f528c634c889e942f1a4c34c8b5e88f73ffc14095bd08f505b60b7816c88af1a6422b49e181aa567a4ead62b1fe11f863f080c293a7439416190c28fcf10d426990d90fcd27467e19171080245ba08ccfc30232415233cc67900aa18ec16189cb8436222c36148d981be170c46c49c381aa56aa4e0cb3907862cea07dc0fb19b5269e2b885bf251e268c901862304a9266603c807b1611194e2b885bf1996036c0e68652931318ec518496f956e31221f3cbbf07cd0f2630a83c892db08d4b1842ad89560ab23bcc02f12d90f1e22683c685ff1de417f4555826a1552195c32b2a05144e2db8512917300c445c489580ca582a2bac617112905be2ba816e92d701247de49238d9a1b1c369810d0c19241e2869078913f11045de48838eda227a430c2bb133121162528d5c80eb16f403a417fa7e22c2c08f817e907716fc2b882b1055602bcaca47f989020b1c48347eda502270a3f5c2b105521a7c13947e79a1604fa3e9c89d1cc505b62718cad010b10e405483cd09c605b404247b1877a0efc69646bd8d7a070457844d7879a135a1ebc10d09be2efa0b7c16f07ad1e2616686ec832714140c943d387a6148a3c1c32505f11da66f68d9b042a33ca3b2c47523aa349a39cc4c9026517262e493848393031c0b081c88e3711348a141c993120722383c015044d1b6e63a8c7c8db3133c3a646bd82124df229dc1670a751aee33395828d2f1b4c66c45bb8786329a2c7c5c1099e4c922aec26f001a08322abc05b1305154e83990dd0a1e439a297c40121b9027e31e809f2421140e290879a858b41541629150897b25ac82a44bb989a28f467b8cf908a712ac2294419a16a434411a8f9c881700f418d80da87e70aac66a82ae876b005c0c383f2850f0aac143433f877e269a181c70722e10be6982896483b31b8408686da833b1b6408840fb8b32078a061c1d9018630e417c8b8f072e) (ReplayFast.packedGroup 6 0x301a0dfc2750aaa13f2000d0ab21ca038c3908c2b006e13f41e080d514362eac01d8fa1088206fc0ef861b0efe22ac4579209100612bc000824b048e4134091914483bf467c0919060837f13f41e080d50882259405781f1037e0ce4260845d08d623d40ef4037806e3054855403781c61c84615803b09fa259401b912b225a449c7d88675280a04d48258bab0ff2091c8804037a1ca038c0f282bf0e4230ac0fc8117184a2eac0498c19048e094c25884ad05e6209441087b3110e00dc8a4949920c100de2588675006e129436241f989fa00f424440378c3612c48a2905d00b248b40fd84af232600dc87d81f8857f12fc27e41f9a33a451484b8f2d0d0a1d8c8d141e580763e820a7c61b0cea079431d82bd171e48b422384af03f23f340008005006e52547ca880d0d0a22143998fd681c7439427e803b12ca038c13a814f09f23ec20a7c27509fa259414784f91fa5038e27e80e308ce116c2318441185600ec4b280af078203540a78f391e6e44ac7d891250cea186434d87bb104e23d40ef904b057e0bc20efc2cf03be550a0a7c0e309fa118c2208c2b007625940a7816b1756130412383df20c20f2c8a444c19756091c1ef9149057a1b021efc4c1115622bc904880303f612bc8a1800104970af4a4a416b888213f4231814f18561c74271824b02d612c485b83df098248b445581fb2412526c82d416b84a6500a0a7cfd31f9a2c4426040e38076259427e80af01c63f540a4c03d0276036a071c03b09fa038c09d8fa081c730ac01d896509fa02bc283827501b600a4022803d00923ec47e98f951f9a23dc30d8805101220043ec87bb1112208c260814f1f72038c7e58313029205ac1e186f10afb07f47e84507878253d401e84c59f620a3c7e944b1857a0afc82644ad8c6e18ec8a343dfa0c20f2e8cb8315a93648f40fd41fd859214fa0dfc5071dd9053e15e82f08077432c0df8721029e13f4615803b23422fdc09583c101aa286a01dcc2b037e1c840a784fd12ca07f41e08315007644ac89386751756092488082bd0ff22f54167904a8077259427e814f037e1c8461581fd07820c54220802f051e467c09583cb01a62eac124914900aa243c15e803b10222f548cb87c52bda020461783f5095a0f7c3598c3c879706fc27e814f0e4230ac0fe83c1051e467c0958a1a83fb110413a80d5143604ac893919f0cea0d220dfc14f088213f423181bf222a45d48bb916f0c3607f48b98403161d07f60df84fd029e116c2339177088244548ba86750de60d24262905508c645bc1dc861b005e079425891370c76526c0fe880d0616212444283cb0e4e1cd4286874b22f112c64b284fd029e116c23381bf1eb23d5c220911522ea45dc33a86f3069209d416484b089c30ef469644c584ea3d5c7ac896509fa0b3c258c8f50b3d0d2630d944d084506fe0a784fd08ce116c23184b1098a0f040df8bf709c244a48928349209513861478c07234a0d248cb44c589fa119c22d8463088209d406a84c5234e44b48cc840309c112c6615814f09fa119c22d857d07822fdc0df8c212096047c15f84b1220218563f2890e896318b42758c72837f0f044998c2b12ca13f405781370c2a3cdc0df84b1220118561e089331856259427e80af051e3dbc0df91490963222c23e82cf096106fe4a991ff0cb606fc90c457d9856053c27e846708b6118c2208965015e09d406a84c5235644b430d84230ffe202490487bb0bce1a6c3398615229615f430e862d8492281a30acf731eea015410d82b311ea09ca2becc6712c9131613a8c2b12ca13f4057857d1e723cdc89591250cea186434d88ab0f764824413890f12924404262904a8afb09d4615896509fa02bc01788f70ffe202440092090f76208c487894916de13047b78f712292131632d82cb11ea077e0ef8ab08983186c3bf414f829e312218ac57d17ee0c548959129224e19d43088637080a527c4509209110e243c37b84c120960afc24086c489830d1c44b4315805e0a3c8cf91a50256101430b949f0c26228c45386f710021f14316890b0616301c8ff889706864624a87831523590d262018614829f0d2438e84fd12ca09d40a78c2b098213148d591a1225a186c095802f25551316615827518ea1314361912b2252449c308812b080a527c444882705ed1b0e61582750d86467c8d284050c2e1de4999949e8d8709d4057861b0846202444486c3059601946308c450ebe089c2fc86492c2209ca361d147228a1014378465b8596565a260c34904ea13040a7c4fd222a45d48bb91730c36108c3c2880922f2222437883f50806053c8b744c184ea0d2427e84c121ca131661584c5225641848d28949241a1de2262cc2b0cea1314894904b0c2218dc15f8949104a208445288870cb61e7436144c59856186c211880910022224411894920be2f3c37883f50806053c82d44c1985609d41a4871d09fa13048d3912d098a2eac8cc840311ce143424144c1985609d41a4871d09fa42ac26091a50c2e18dc3bc88091112527c92d83f5080646b40a79196898313f409b82750c36108c404888917560d7457183f5293e43821a4c96509fa02bc1a48721177a13043b3917122ea45dc37a8c7c8ecf13f41a48bbd09820f0402a872118562fdc48788110f8a32641478675224e1fe43b3904a9933467c895812b005e)) (q (ReplayFast.packedGroup 6 0xb4c4c186f10dda064404385d50c8a549c9bc46c58d8a4652378c2d325991b1682d884322851b0e15091f08d831b4c08686cd0d8e334447d43518da6043436686c70ba6248c66892990a120d421d8c11107620cc234dd0e1046642da344d6510af60d7a335c66b20a60ad48264609a0be414c830904d0cee1844304466b856e298232dcf8f056e3f02326c12b024a4082320c63d0c4a19b231dd04b20b20c4c818463798da3f3c0918f8e84fb09f481d462d927644a2195c6870c8e1e22163c0411dc502f619794da80030b1c05e9175000245dc3798c430f0a1e748bc8c4506560e7c1cc916d0cfe302c17d832f17d117fe75887ab1d550b1e000871d0c4a1c8405e91770bfe139c26884e309d6093c3368643226e11f41d183a502224154163861d97022b9c50445ff8e3a1c8405e917500021874493916f0bfe404c226862d184613cc2768b3b1f86149c2f4462d8f56309a30ec001049e1c722ffc04729de2f4220dc63b139502f62ff80bd1856310c3d58c3d0b82475463294610bc2178c571821708363edc04e8fd08c331b642a08f268bff000438e8625017a1c8427584e309a2139c127866d0c8611f41d183a5022212a42c4cbd30afb1eac5eb45559efe2afa256c66d24d6092a244ca6f0f5629aa05ec001017a0f1e08385a08597061484140bd878e1c7405e8c2b000212b41658bab184a122461e88d3261e4de4061813d183222541e184811f99122661587ab18850b2e25683c70e3a02f41578c2b1756286c172811f17aa0b2c24444ad878e12b2040c02b0101130681382bd201112c694c956c895f15042a1841d8c9a4efa204c0b50cb50f1e05e8c2b00020f1c87d8409184a0944312866f18861084083953912ba148c48f440980020f1c2f48251008202f41578721083e1024279835b08fa026ca5b8399074653fa204c41f0a4d0f1e2048c2b000202f431284af184a2eac337866b18860fd432183c70a0e264a1e3c3c70462402438d9148881312bc2048001017a0abc39084f109e6189433694b708fa190c1cc83a324d61a84a8b8199040612a420e8b9a895312c48a582bb20c511f623e85ff187d11f63d5947288130004615840908fa10542838721132d11f6257840907ea02f41578c2b078e13040fe84a9140d10260008625095e54e490180bd055e19bc336931b0e4217ec320864308fa102427b8ef113f64f3c28b85890462281a204c4db081252242548f871fa63f342268aa715561e9455644a9846240248a49143089a284a23ed203185612a423e84f71de24f3c2608588895312a47c38fd31faa0f9c7e68fb90cea18644c488b51285145e8a691430a1e4212283d379082a1aca1e3cf871fa63f541f38fcd078e19d42268619109513060928ff088131e6c2049611059e1a22257c24f000112ae7c381291f4912a60929027204a30d4804411f823e3e1c08d8f8e891b28743d58a18831b174405a8491059e063403185170ab10abe1578bb887cf35547c3424b8f8231fa08fc11f024a3f6a0c6c5d1059e123447a9516817b30ac000824b017a1c740c68135220a06fc5ea83a304873184622418d817a1c741258001008e30acabe80db097e00540df8bd505ba090c3ca839b044a17bc1ad820e817b092c615800104c60a8405e813b026a1c840df8bd5299a0b741a38a42817b092c00082630bd202f4150862504a2011c61581ed01b612fc205801d037e107c1f38721185e286c6128bd509560b747b4818c849700040238c2b04961c742568bab29de12a42c4823d235112b638e8c2b0906234c4cb44a98b121e1411e91a48497092c000804718564414254824f1756107400084a9049e1894321866a895300040238721026e06fc12784a9083a0b745cd44a98e4213c400086250c8619b2125c001008e30acabe824b01b602ac16e81bf17aa1c7420e824f173512262408fd104663ee2240c23d0462451a20ec229083a53bc2c4441d845208c48a494ef0f0a45321efcde10f56379a1e5ced51dd50ce655c87ab157d0c467bb8f650a1e3c4a12ecfc11faa3ee415a82f1104a20843d9881704b9092e00080471856092c06d801501560c4438e82bf04fa286a188c22912390afe7c7823d20bd09f608f8fa0849700040238c2b01b600541258bab123a1c72125c241000107967e08fd309523e3a0dfcc6305720adc8314095a2c63f448d2827d20bd00068658001012a06fc1148965215608ac12581e50ded092e11c8149851e469204acc2b000213f44b283c10292035406b81bf012a07e618890aa812b08a402f809503f21c7450d82e505922f520fcc35704c105260df90ab185600044b284fd015e08e411581f9228e452487d914302921c848a28447184907e627e8001185612fc11c803d0452017c0fc871d234e417c49f8f6d234a092c8ce8481184a30bc223849f093a47648ca85410b2a4e0c5b893308497017c01e813b083907e6000822912ca079632182c92969077e0ef8fb1047a44a20efc239046e3f420dfc001006e08a40df81df22563ec411e91290c861e14928912e83bf000401b8965047208dc2be41bf8e3a000401b80e383fa259201dca1b05ca2f5201bcd6d046e08ac7dc4001a19600ec61580e30e4200dc7d0800117ee077c89381bf2bd62d9482541df80022fdc01d80e30e4200dc7d08c2b051e467c0df95eb16ca) (ReplayFast.packedGroup 6 0xd46110821f0bde002c10641fda04e4024161900c836f1e6cb08961c80c313dc04c80610a4105561618fb88193274c85b40b1808e441406f80db22a209d4055867712ea4152000c00103fa45d43c2917901920286197857e8003032405880a103fa45d4000896502aa45cc380877f048505568ea863d23922f42058c1fd22ea02c48b98701014203244af89650002310c0aa930f11a6120c7db415589fa02bc06d883b001600f42418bbb108e1e92058c0010c7a02c44b286870142055416886e682ab0004370874a816307f4050917504861a4432240a18002028436a80c907d21c9426d84e709da13cc0fe91750f3205542e2920322de02c480982af089a0ec460f8bcd142603ac82a40b189da139c901916f0d9a136c08692990daa13cc7ab8f59008e441406d80ab0162234c2ed8d7506a20b020aac6cd0daa45cc4b284fd0f0647c405783ab1076036c9c1800b007a45bc1138fc304aa211c2018ba2814303241f4872509ce136c27684f303fa45d48b98001088e1714901916f0c8a1134809804701be441406d827522a2028424682b30d9653140db953929de206c205908b22f247f40aa8fc2891b19346b880470d86211406d444792ca13f43fc832b0ebe102c54c43e980020324223848d00021d9c1f44447800207f406483e90e2e1acc8b891750cce141c900825122de3f0c223840128b63042283c7990cca1c5c3be866729a608a436a917122ea259427e9115015e1b048f8938104ea45bc3e3840104a63f0a1f4c00103fa03248ba850712ca0b441f445078e2e1acc8b886310c824754283916f088e1916613879d185118c6333825124023f0c8b78401183a16763ce8c1a87d300040fe80c90e2e1acc31e896509fa085c34386ed0c6247542bb930f23ae0fa42ce4631a2ea29445e845898b82474a064c589000207f40649175132e1c048b9824f0c891626000896505a22032116c22d1f850c0638091728193000440880c88233046480940c9819207f4000847d0e6a16241cf94c1226e08544cd40c980022044000847d0da6209c0fe8f5722ea3d643cc85890f76404c15787d907624154402872501920c042e2c62f17a10c06369810d0d9a1b1c94c839f073209cc1a58b2f003a02e40ff83010b4e57642e1874681931b4c1d89055100a45cc30880a309ee0fd42e28631040245bc49680c88b8b1b4c08686cd0d8e3d5c7ac9299073e0e641d2831104e62cbc5ab85c5003a07fc226830122de1464aec48058da61c5c8b883a5023a28140788a148f77093c39287bb048220123ddc6c30f7609041604845802a02ac82a82c115ce03ac3238227073a2e32413c001101a204636a847c901b00043c18809873211f2402c6c3026e0b02090c12120a90c4e189908a90033a1c3d58e8a8ff3259427e832b015e4f8c12a47c592e609ca3ccc1ed03e225923c8d0e321ba111c86f478392ca1a1c17c46f7a40622dc9004653864a5762188c79119d22ada15fcb0b16fd07f600081fd057e0c4432287a50baa310c12189970ca6286c4699461261e30dc9008c2518323edc1e191948ca70b941d18bd48623085c15f81fd132e093c2ea42bf83fa000432982bf062213cc392848da6da1902188c2bf0ca607f4000847d0e6a174c36386d50da61b342c482df07821234157879907320cc4139813d0282278400a800d020e51e4278809b16e22a240d685230622030a246c7050daa1b1c0f680470d8653bc1cf94c1073219ac09b87250c4a33543c195d8857f194c0fe8001091a0afc36a875f26da190437b42bf8002194c24686ef03fa1f1436386d3074a044415f82af28b60e7c469936d2982030c9008641073209cc597831b04ea047c3628a110786284a15fc3a500021b4c08886c328b60e7c9b6840b298219043358b9b0c3a0afa3e2c75f0c9a0b946b8448d88fa1cd436a858905ca1232329c1fd0002194c36b86d50d9611f40dbc5cf0482093c126848306ba0d6439285050b7e15c43f684ed09ce06dc10089a70f8a54b23e0c79d143d194e0fe80010ca60abc3e087d9042e11f23ecc24d07320cc409e47c18002194c157868703fa1f042e7824f09060d741ac87250a0a16fc2b881b70fda136c27684e704024cc44d187c58e56271a326ca1f0f3a2872255c64d09551f060008653055e07f423e86d30762093408f848c8ca707f400086c30ca61f0410b85888f830904127866b026e1c92329c00103fa1b0c329847d0482093c39285890cd61eee1d292cc8ca707f4127848306ba0d6439284ed09ce194a3d2cbab0f522eb20fec1fd00021e264b2877f85a21d2e4b286870e951d9e4b286870daa1d2e1cc82f88e6b2eb43d58ba883fb00044b2868709fa11f40fe82430baa1bd431e896b126e1b8c39a91d71ebe08620fec96500020b44000847d042e1d7c4b2868709fa47c43a592b309e603444a085950e4a2e0c9b686ed03fa559c04d80368e97000427e896523e211f410b875f015e1a1c3a5872517061bb43b380db23aa17042a891d28ecf002c01e8223006d1d7e5d6879d175d1d2e05f84e709da136c41d840b0656030c01b8ba5175a2e8c4228ba68e6b18f437191d723911c9e393822b046644a2393d1010472451a38dc39906611c261d183de8def0b5c34d46f58e121c448cf46458c4a48422eac7090e1a46920c8d0e1216e210c81d40878d0e))) (q (q (ReplayFast.packedGroup 6 0x4dc12780950d9601b404bc0d500a901b612780950d96015c1ac835512d6045c114806d04ea432c17b860f104a200c32f409592ca18f4168874b24b901b64b280af14e249644bf8601060a30ec189402f878e093c01740558796035c1cc83a30b3e0b02017c007022e00fc1e3896509060d6401780d50b860f2c0cc926b08ba11c434583af23ed00be181822900da09d433a862326d20fd404b9175222a3f0c017842300aa0872036c965015e0c0c11483c101c213140248055029e0d245fb82bd0c29001e01f83c70452025418082550162011c0f2848306ba0d6422083e704ea001c03684630bcd01b62208301029a0f340c6821b056a458c0369160831b45d48b9917122a218444b6867726a1053622083010c12086c0c68338812b0f1c127809481af1c241e54095807e0f1c114896509060d741ac8505012a09d40a685c301ae0aec4b5845b08020f2c2e981990e96169c3709619087913e688a859122dd100622d85c30a0a259405783cb0ba606643cd83990b4e150c1d2867d0a3d0aee2e1896506060aec31e845d080211c421a91e70c6e0ce222ec3cd1d090aee18185c321960aec2388cad1d0a18fc1e5832983321e6a15dc43507960ce41d283a3022218da0a6c965012a09d405780db0092011415d84ff2b2615cc2cb8523079605343c4879a8577012411483030802025e04b814f8f120f2a04bcc8b1faa3f4c7e7814f1f61025605780df01b24d4c2e180492b264e54292403f878e025401f813b04a61c9201fc3c7012a05ac392871d049a00f4377822912ca02bc27c898709060d741aa835900ae4f8c13a85c309c6118c04b803f002e1d3c2928329062618ec15d82f1104a200c3d988f70c5905ae12983c6812b0f1c1148095088205ac392825509d6118c023848306ba0d641f3827505421bbc2f3800687cf011c51f817507a905ae1e3824f02d50d268ba917122de274432e41e5815e0a849f0418d82560f9a0b5c3c7012a2594057816b01aa13ac39082d10d2905ae24185c30a0a14341ac896508821bbc114818d04ea035c1a481e50e2e25ac0b58bc12332164489641e592ca1984114872103ca11743c4824b0c6e0b4c198949111e90d261a48fc283cb2594390868723a610043c4824b0dda0b4c31b418d815e03649a980490a4a543c4bf40958dde0f1c114818d0e4a095488280b1022e1aec09b920305821ebc17a8095104a20843d9881705fa0792058d105008e037c06d8275015602c20c6c3c7049e0632332c565160117aea69879a831b0f1c1148965015e063433287170dea09d406885ea8ccb063408b83c712ca199c7dd86ef04521c8434386650e5609d417b8825100647f432f80550cd61bca395c9650d0e2ec2332d43f13a220020c6c3c700ae0d642418965015e199c33280db001e01143fc871709ee0634186836d03e50636282872b2a1e05343cd824b031a09f23fcc965015e0f1c390805706b20d544b287f910b20c323fcd3f517c11f2e12783008f33169c47a80b90dd50f9e15a9160806b1e641f386c505ee00d441288230f861f2c3fc808108064694b0f905e8ff33f443688f8e87cf0f9c14a80c7234a41848cb82bb11dd1e6681190251f0e1e6480f47e589821f947c3890f204d1f1e08d903a8eff0f1c12784fc8837015420d467588020bdc412880323fa1f0c32f8055193219ae21191271172449232fc65f1f6110068ba91151f8645c48b784010f8d17ae39085eb0cea19ac7d845eba22a17ac7e146f5878208a426286752195179e304821b056a430a10dc05505e2209441187b3111a0bf410d85e7234918268ba915122e645bc3088677171502c60238007058218248ba905522a245cc0588611111e19dc40746098efe0252058c0b122e911de04a84770c1102c6058863922e51a363cd868d19a1001e7e18fd31f820ad417888251042208c3d98817111a0794a6280ab000e036c10d84410bcd04860909170862745b418991148cd71bbc38b896b1faa3f3415e922d03f509f613e90ca898b13147e1465f83f63f322eac2bb240a24ea25ec65f00ba502a181c6f5060645d2160c66b058112a625484bc860317541809174878f0f1c3c287bb873e0e941cc817c8f5f45d47e1917322de1e6630884030062184a3c2d4ab0f56186a3bfd20505f91d9e1ca839b02f91b2e61586cb22e91c064ab8a448de7045c05786ef12fe270c13a8c99290e0bda33ac4fd18ae1c8230dc79d1a8d17ae8ba861b22ee1c84275813701c2415413a8d6529350d268ba91150c3601547ab8f5909fa259405786ef01b6036422082750692520c2f586750ffe201c8bb9209109a1c5c10d9171056622e43c1916f08ba11ac47a416b9f621c840b58fd48d971bcc8bb43c7a16e1b2c1e387008e0f52c49644701a19608c47d046cba15608ac865422d806e08b488a408180aa0202361c3a502211b0611a90b68c8b148c318c5530185141e10582090be2505211ad0e1046a3e82246c48d07bd0f2e28383ca8b8b1924383826a8757191c8198223002a0eac375452196f21eac5b945078f523b643cf8ed689c3181c1df81d909c113b63d495f1157512363d487ad1bc5113653787af14d5111e8a29161058646821ffc43529010fa61f483fe82ab3f040aa8fd487b70f6c1ec800b0bde088a202c85f147627c21ffc4051f990fa61ff84011fa1) (ReplayFast.packedGroup 6 0x44e28002814b1bbc00181b7022e05540df8723026e04e427884eb240607f411480c9007e020417b825d104a1ecc052914b22ce469c15a82fc807f44dc8a891771f8645cc01f896083fb1b043c241bf836e055400080030c5606fc0fe82510082098c2f4805b0d4e0d6c87d809b2a72041c210864484033f8c80f850f205107f638c8144814b029462c408181020bd441287b318a609ec62d41bf854e153a0dbc003037e09340db41e7818211f20dbc1b7012e092a0dfc1b7000605540df87850496077c020950b06b659020efc23526323ee40929136837f00040018155036e1c641258127008224ac2f4412789563f0c809812722e106de0008003054e011c9c5815482d71a7c6688328823f03fc07e83c10d62020413d8673023d0466114878f0dde18ac0f68251023203f4339869f0782020407f827b023f44d48b3841b1f8103fe8139009201a19e47c340fd823e44da067c62b03da1a9c34f8cd102421e6c248929907d613da040c08103fa09ec0b540c9a0261f9480440678932130c1f793be800703f41d1800300c70324246402385821232001c06312d2019c07e8359074a0e642a485d300020f5c07f800309d61a7422f80cf08de1c8c08c81990b4e008c0e240038002018c4b4806701fe1bbc07e839f06ba0d6402b8003035903fe44c861f02761c8a07ec3cb00ce03fc07e416ba26a0af48b340fd82d603f20d6c9690d621804a87818da52e29c466f416b92d2019c0aa839500c6015c1ac835506ba000409a88990dde000c358929714e21804a8783090619055616082dd297503fe35b80e280cf019c07f896900020e8c0aa845f08d2123416080ab074a3fa20aac0ff0746019c4b4848d058202ac1d29156829f1134536414d897e0952090ccd10839047e8a891770cf23f0a08cccd10bd503fe03383ca81fb0324a5d40678002019c35380e397b60f02033c06312d21bbc06f800384ea08a486590e5216e42ac8618bc100063e8430b825321c1018e03181f900ce03241b3406785ba03fc3b3406380c607e4228406392d207e4071800101fa0f0434f86a50e020d9c3c294ad058202042a480ab074a550c0858063067e00640aa80672086156409584af0e32111a07ec36701020b8438040e383f203361ca839b0566009c0be40b182f218c2040d13722a20b0c8bb406d8e4e44dc8649172806f08b401b913680070ae417888251042200c40b8002800b017c0d48357035a553a000c001000a02c403686cb0602191c12289bc80db02c40008081019a090403640e18592140a06bc5c5036d03360588005000224e444a809501ad032e7a194c1012902c64b28001010201b41ae835506b2015c1d1874b03320e8c1cc879b05f2582432487590be2089c22587450619028e1cc839f1135025e4ea90ca812b06fc162408786b20662040c005079500ae0ef91151f8608ec8b940058056001400080810482259416682490e4a137c3a5832a80570004015824101030004434800480570004002864709fa259416694930f0600ac392808109060d54282822709aa116c23388f481030b34323822307561354268832a80571c5c12482cd1f060eac26a83ff06550016000871d0e42190c04082450c4a00ac00284f10cd900ae122896717ea0abc1a98cd4800b000438e8721010200ac3128245010e00140f280070495021e38e80810c4a000412286430e420abc66a835329a219b427184d481031c74071800080db0e641cf83a31135015688a8fc322de03f401fd16f080645ca01ac65b1f8500b631b81211f8500ae122841f00825372002c9670f62190c0f792992ada0b2427a4001a16e001427e83c7049a00ac00282af078e00fc1808001005a432c1e580d707320af419890e4805b001409e802a80030d64180811709fa0abc00082290e4a1c7427584df0d0e00b402a82d3109e1f6413a86ed05ee18d49c98825114a438492d90e68057001427e83c70f96001427e83c7049a001401590cb13aa0ce2015c03f000a0abc392871d00561bc41cb83308057001427e83c7049a00fc0368441000a13f400083c70452001c1ac8057005600d49408275032101fe0138a228057001c27e8fc322e6404c3d790550c7200ac94080a304ea032c3e688a50f86496c03f917902be146c845406d800a0abc01f871d0e4a13f41e3806d085a0b4c27b83b1090615cc043406d807e001427e8001078e0934016c229000e0d6402a803524064a041fa827505ee209445287c3005a02047ed8843204501568ba8fc322e6404c3d786110056480c1fa8612807f00143bf4007823e0462002c03f000a001c180806f00020f1c1ae8057005f02fc7528520800f05ac002c03f000e00bc1808005026e025c0038005026e0f1c0178255060200fc88282c101ad00161e3802f06b2120c12a80470602001c01f800501aa0f542e187b913ba4a048e089a5079617bc3f9928f0a861e6c37382db00a900161e3802f00ae120c12a8301000e045c01f8229220a01b413a80cd040202c49b483f50ae610ac93c83ed000a0bdc41288a5005a2f0423b809505b60f2c1d28114805b3f4c7e88611122100160f391751f8645cc8b891510c2218e44b686770c262284002802d0bda422c399868522f102c601f802f06021e442ff4095a34e46844b691aa80db011c99f8054805f001c01f83c7005e)) (q (ReplayFast.packedGroup 6 0x40018029019202f4234846508b2120c282809712d2047e2e987970f31025e1268097007d008e4498022817b02cc00080030052032407f867b09fe50441ac835d090615cc05e8255082e540424681dd0582148c0e680fd87321baa05ec24d01f902ce0008003019203fc05980bd019f01b422840bd8166000c000867b0192033c26986e70bf617bc232846101fe54e444980bd091a149416080c30272525c360811f0b0102ce01480030002032406784d30732116423284690ba6120c2828797157a169c4b483a5049a04f40598115002e071208fc70d228e0ad48b140cf8002000c064867b019e00040018029019203fc36e811f00cf019c00081070005047e0838255011e022c09d835900ae25a41cc86eb003a07cc0ba9501023b077418641078cf618ac35440ff8cf618f4ab186e70926133491f40fd8d5a43dc29482c1000e053a067d5130dcd03261d18028810f1c348704071aac6125c2b980708067010c019808681330324870870d2195010e02187110e1645ca021d1710e1a4672014c3cb0132000401480030e2a033c07e80ff008601861268144808703fc08b8001000600a404c80cf01fa08a435382750e2a1c4c37782550126120c021850d00c20bdc4128803020e046c2ba90aa823744a40fd9194820f40040fd901e80c3018427c40ff8002000c0148099019e03f438a824b024e0934067800100061c54014809901fa092c093805b05520b4c19880b5072e042a07ec6a70e260a9c0a6403380660bdc3628825100607ec88091291232412a01bc03701fe0472067c09904520004014827500061c4c37780c9a1c240ec86585d5216d026600080030e261e14040c69b219500a60008029010218ac02089bf29f1021e8099009019e408a040c3c10002000c38a80870502213c0a080990002000c389848306ba0f040438281109e00a438a86ef0cf602042e180c90d1609bc23983cd0235032600183c105a20a02040c24b07821ac431381e70101021e00080870781026600080030e2603f2043ceef17b500a61e0800100061c5438986ef0cf6021c31589c5024e1ac4220809904960d6424193e904224a0428685c30372213c01484732726125437682b30192274408383e922c209ec8104107a2c609ec81140c98d82032417a88250f6647f41e28fcd22860bf48ca40c98d8244dc809917310163f0a04cc00100061c4c0fe40878002000c389825503f901860309012810301b40649016806f041c7ed40038002000c0408399010e00da033c45124a601b201bc037010212a40334037800600040408399006e021e1d18ca4806f0004001868101020e6408f86a503e21ec4668879b010e0004001868101020e640f8811f0d4a1ec41d18273001a0054668879b0ee60e94151924d073e00dc036817c806f1ec438c86630282026401b80070e01047e1d1826c823b415408e9170820f404c09190208193047c5f940818796020400080030d02032431582a30e462c3404087230002000c34080c9054618ac08386b108d2092c1268096820f0204001800101920a8c315820d008207f2064c0810002000c34080c90d4e1c8c27584e3020e09541ae897f023700549b240c98dde0204000872300da041c12a811b04ea032408b84f10272010c0c89137222a45dc82a831522dd0326000811b00060a9413a8081020e0954377824b000600040648121016a0b3c65283972a8504863e390ca8193032480984c1059e52ea08dc11b020d047e809900906763f6a08dc00300021a0435886270be60d641ae805706aa25fc006801d060a05d41864107810203f60368784819f24647ed40818002000c04080cf1126000418c82a30d021c644e2812704964fa405a897e819f000c00080810546187c06740818102094c07e4033a22a018482a916f006607eca2295fa81ff04a408d905c8193404c8139009019221847ed40fd83f21e12067c6810d610326809900904564002052cf371eae0a34781408187960004001871901020a94093814504950206001800101023bbc0a240818002000c12586811dde25fc05a800680c702040524061a2de11248b8400380c20e8c0018062814b45dc37c917281031bfc38691a680cf0e8c246406180060f2a01fc4ed0671000e00080030c5607b405283a300c20f5c01f80670e4612bc09c84eb058251e412681072a720d9c29180c321c2432c119851680cf000c01f804103da0294000862b00c20f5c38c825104c617a43c5869f06b633443cd87730cc6026c02d8140807f000c0f680a5000218ac03083d70f1e1bbc033872309d600fc11483590a5205ac08f403f80c2019c39184f1000613ac90180a500020e9408b839f07321e2c0be9319046a00fc2408fb880cf00040018719049e000c00080610f160512030c001000602940338081049a1c8c020862b03da0834353869f00c2104c0679441021901863d88cd102421e6c2088060810301042a485d30c5607b438c825104c62efc34f8cd10f3612f494c4067819202941d1878f0dde019c0aa80ff01fa02040928fc104f60972040c6ef014a1e3c1d1800100060324033815501fa0464391808107820e9419f80ce82ab08d40ef914b226a44dc15c848882330b04003848880cf032405283a30002000c31581ed0e322efc093811909120e9416081110876019c2d184ac8193) (q (ReplayFast.packedGroup 6 0x4dc08b802900023ba401182290006019412483550906010c113850d0c9607845ed8031104a0bdc88a89d111ce45ba017c023005200540008969194a00b61cc83ca8053000c16a8015800600540298029296a191ca59802f00020e7ca5d8785049602541728ee90242404a014c003048e0056014801500a6000401f8035000e00b4774878b0e3202540454035800200bc029802900aa0054001803509110156a5d8055049500fe014801500a6000c24683cb006b028c04a40338bde0202014c01500a600bc00180010c8e53041cf8028802b014c0178001002a3ba4019809504fa1222019c05300020054774802f000619ec32380330e261c540168489006a01841aa822700d607842138f2b08062a743d58aa0806700fc016846900661aa491f862926de15cc24140298cf61b94125871500590056029802f000607bc000800700521ec4125803f09120e7c1cc85d3012a017c1a5868101ae09cc39186a50d4e005400e8cd12aa2089c1d2835d090613dc32581950d0500a6003802f0006092c1cf839901c200a2030c06122e5017e3218245044e25a400a954080ab001c774809480a701b4029802f00060004033805f01261e2c01e932329ba01742bd83a307361e1402a80992a9d024e001806700da00bc0008093058e01041ad951a813324fc7ab40978c560a9c358406d8006091c033c02f074609f412540559eda3d6411c8f3880a700040298719000600bc1d1824b0ace00b2029c00100a6000c321925280a70924001403388d213fa017c001006601543c58053005e01b4774809500ce1c8c09d808b80560d9a033c06d005e014c58a8033000607bc00086430c3e13d4258802f00aa00040368ee900cd01b60178053000200cc02a878b00da1c8c09d802b019901b61cd80530002000c38c8261028500be0298001006601543c580030c8e1c4c01794c1296a00ac1cf878480a7000402a806d1dd2014c04a848c810317e43584055800600cc02a83471939019e04a94ba80ab019c04080550066000c000808b0e4613ac049862b0f6a08343588353001617e411240678102015401980030002022c39184f100ce024e164896880cf0a8c033835b0e5204f2045c7190ace04fa040c033000601b41e5839f193901c634082a30c561572036c3a30795019e4b48a5b2c81018e8ca82392249015601980030002191c0298715027e017ca5a8225059a25a4315804106a6083a029c0030066000433d864714b20b5c910403380a600cc02a800304921c8c275824100020d541ac835d00ae018c777806d0359014e13a803300aa000c124872309e213ac12382410dde08a408b80010906143403182a516d6025402940638006091c09e40558066000c0008715048e050a029c031104a0bcc82a8fc300a60152018c80323fa197c08d8779224a00c41e44061a0be0adc8b14033800600041e580330492091c03183a307be0254774813c8067000c00082470482191c33d81ef06b20d7402b8355005e1b9c113801700361f9ca80950d060a112c186402f85ae000a014c24112d1008e12080038052000c01186d30daa00cc01786c280670004011803300c2000c03380290daa3ba4071406d8be6189c351818c80cf000c011800104ea1c4c030806d01310186014800300460004019802f0e2a1df436685d30cf607b43158047054e248c94c86b10a1211bc72c4033805e00a400180230da61b54030808112d2155c0008003004602044b480290daa19ec019839904d900ce001800100461c4c040806d12d21c5401b807103e200a43be86cd0da61b542e9867b04ea1a94353806725320c444b481f10efa00dc03686d507320d6424180330dd6146400e81f32bb1020601780230052000c36986d50d8600a40018023000218ac38a8061008200bc36a80370102083415182c10911020612680618046000400187150e26049c360806104aa01c6017870080c3000c011802f00521b4c36a86c3000600040118029005e1b541cc811905462cba017c0290006008c000871300c200bc3c5806d0f7500be0388061004600a400080030e2a1df401781ed0c560104a778653041d01c601480030046000403087130d821eea030c22900060004011871300c2271412a81350002000c0118713138a00a436a8ee9020e038a030c02300520004001871500c200ba033cf471e163d5c7818f6b0e1a1b42017c0bd12d1008e01780230002000c854804301021602017c0670046032401480030002123404b803f011602cc1ae80570906024c236807100860954037802f132d01c633d863d00e21b9a059c0010cf618ac35582a7049a049a04bc09701663ba405ec71b028102ce1608969026a035442d8254812f19ec31586ab01aa0182033c0230002000c33d80672152010c35485810c5601b2033c067004603240148001000619ec354848d007e18ac44c808b097e024e38d896881170b04774803680cf000c0008067215202f40674067822e008c06480290002000c33d822900ce02f412a808b01264ec4a8986af091a1b9c13a8097026a03dc07e8968812f0b04774803280cf0004001867b247d008e06480290002000c059809700ce1164232846901fe0e94966802300da25342d7811f007e16041748f5680cf025c0598001000600a427d86dd00cd041e13a8098817b041c00040978166) (ReplayFast.packedGroup 6 0x43c0839500e6092ca1983991d4256ec0f34073830215a418581b3010a0d8412985b10bae171c0ff8399275641fc12094bb0f0a27a44f38eb50fea1fdc0ae8159105208543ef88350a621d540d081a510fe01cc0f584330f6d00b604285d7005902de15482b104ca1aa2054c10d02060952042c1d303c2094404280a902421eac0b68199038a49ec12283a31b6a02dc5db8a8a816f04840b687ab038a49ec0548105048a02140cc81390eda06cc2d880b7023e159425c86650bb214cc44893a52c363a442178583087e4ef20e2c085015204843d5816d0332041409c83870366132c9b881850fea19943f4811f25e202dc2a541999c2249ec720416d86ae04e609081390f5605b493d81e882db048405481050f5604e4042821d12fa132c7088981166606144d98665094e047c21d8582827302a41cf881310320872090c0a90366021412381210f5607746ff8e69073e0e3471b8185275a19943fa8e630fd202dc9788a92824302a40d987ab04d902a61ad85d7036e077c0428353038a02a4090856903021eac4cf89a11c6e0fec33284a71cc610ec73640a98f5639a201ac0351c2502160f082530b8604e42e981fd033224a4054808503f616c42eb81bf0f56091c1cf86a7133e37fc71b83a31b82206495081211d2205b444887d282730774054c08503fa07ec12985d70eda06fc3d581050d4e02a4532813907460e7c146883f131a36d40b683231c750a364be8da902da0c8c08f41398eda087441f8357048902a60fe8085020a1eac3b681fb04a604e41d1839f015220fc0f4c819168502a61c385b1166636a436f832302ae02a408f413983fa07ec10e81e9102504163b685d70796161c41f839f0a2902160f0825103fa07ec08b825303c216c408287ad0f56093c4a38cc30ba60e7c0428a39194e04e444e410583fa0784127839f020907f60fd81c50bae00040f082530b6206fc3d087ab070e267c4d08e83193e0d4c1d18e371b8207f495093c71cc509ce32c8e6084db37fc0ee8b53073e15a45578e3683f707140fd85d700021eac1c38a9283ff13ac35b86a708ea07fc3928b83079a15420fdc5d70002094c0df838703f60e8c0ee411f823e382200bc01713090936126800084bb0e64409425381860974136825303c20e64127426d83660cf212ec2530732097410e424b8732092a12ec25301860d6c1cc825c84c32c845838829168509762eb800103c2204c12e824e84ab17d427042538186074c129825503660cf43d58dfe84bb1e1c96b42558186074c129835b0bae00043d5878725ae2d4a129c1e104a31eac64f41058f560412127c7ab0a9909361c483c0820b07846428aed12f63242042c1050af6138c2e183cd0a3a0214239958914be2362124c3b30561091e3d587fc83bb175c0ee42458f5609063d08e5c847f4fac545423b842a453211aca930f3a2a52116ce370f3a38e2115c39f1c1907a61c687ab0f4215a42d885d71d0606d41b188eb067a07a426384b51d6a030c3c28ea11d8a199c2b984d6844f0dfc00041dd9ffa0772111c38d000108763d591f284371d5c71f41fd8d4e147452f873f0e82168c1a589230d1907ee23a83cd121107ce2f882050d4a3cca0f7d4c109ea1c720f3cac31a9a39742d68eb483c30e5c1d281df8bae00043d587a1070e3a0a0eec7a11d05073e6e08ce1039e36b20e9c5d7036d032e44d80ca838b1eb42eb80010f560e1c73f41bf924200020b5c2e902d506de1c38000835b175c1e5400586ba00120cdc439086d02161df808482df0f744a5415388da2daa00ec01d02a502160b78084832b142c1da4191ab4a1d920c6cb27165905d63108d7282e716fc4b8416b85de2bca0aac3830001053e2e896132b86137c22181030a8e16542d1814119a657520a6c8dd1aa104fe26f95c30206529c66983f1013504ee16f8215047d04e64208368826f423c8be850f230d04d62878fa28233046498a41258d3216e43c64075a78601d2091c1730ae60f4a090c7ab16a5047e93d8e3a81b71d4c06d411b8f52280208cd28911d104563a9818509b1041e7058bea81ff234c06140fd8f52287207bc5cd18722b6c6188c1b0a0216cc2b181810786036a071c7e900e903867d9957b0e49036e21883e5094a21ec42e844e8063157c01840d79d421e7c74e40cf8f3e3ac2066ce2f09b63872064c1b3085102f6062845681670f942b585cd030a1d4c14f934a815b02b4051879f16f902b60518b7880db01b466140ab8306014a051c7a90f3a2dea04cc79f157d0256526873d01271e7c718408b99861e7c66340818f3a1ea4761406d8f3a3312035cc430f3e311a033c4b724d101862b1816103364c5202fc07d015901567ce90d10476429a029c1611279010e3a9931c807f1cdc22a4035a4f6390a018c5b310ad00be06081ca805300a403b807b16b500a6550807d1401008e60d807d15b50056afa8b068007266469540018006005449a8003048e00c401780230052000c00a8065000200d4055824906aa0d6402b81d3044e1c8c2fd84692726036c007804519bd00d601880230052000c00a800112d232941cb8408806300bc0118029002a000c000803512d204dc018403580ca329405a8397022a137c018c24906aa074c391402f805e000c00a8065005200c4a25800106aa089c32581d32bca544a018c015005e))))) (q (q (q (ReplayFast.packedGroup 6 0xb41cc88d30b9e04e41af874700a212cc2bc866f026201cc09a8ce70f3e38b209ace2f0f5238c2098c38d0e7a4e7c7bb9179235206aca978233047a3efa035c06b06ae2c72035c8d301862c741ad805109665094083873d00d616d42b0806911824794288812b8f3a2b52094ca8528ce2b0a08fc64d023e2e5c3ce8b94823f047c06186b3094635c40c0807705ca039c0988c6b0f9d041617280e71f3a041481c411f83022da404040178726005a059c0b301fb030c0bc93a081672cd404fc79d166502363af810b14a631743ce8c5e80ff05ac1728b1e80d31d444768655048501762308d06802f00b409c839911a6030c00b835b00d20cb41978325040a017403f936d2402027c059808d0a860bfc07e816114a626c47c940fd81fa042e583879d161103f69b681ed01fa042c088890309b610b439186cf02e1042e0bf82a703de106442a82e510bd03f69b6853f0c8219b407e811109b63d8c2ca93ee81fb05fc46482a7080a2152046c5e110d6023205bcaef0f3a2bb2059c12102c2154c3c3907a813f2c7404f875e80ff234c061839902f6234c58e875f00fe4de404fc64d00ee3e4c09a8faa811b04442cb85992a8e05fa03fc5c10bc607ec2678077022205fc153885480bb005c0348203064a0cbc196835b005a234c06183990b9e04e429387952966542c02e936d23aa06249b1857727c64de437485930b2e16646a7837b054607a40c486e923aa052c1d68bd480d3005c1ad802d11a6030c1cc8139011a027c0ab806924c2498c08580b326da516c8dd80b70562048407e819514a6211c03f90a9119103f63af8a1114262e1402f40b391a6498c93080b303d602dc42381950ebd02de08591bb02fd02ce8ea85c10cde178c42384cf0ebe047c08886e91191027e46980c30732173c04f936d28b602cc29e8541030e03f405b811f03160db419a939114a2065409485db09b633a2094c2750e4a0a944798977025204ac7c2419593de294c510418b85520aac05f84d52a6a232438a85e30b2a126c0c5897918aa40fa0c5c9ef0396288205bc187108e0c5c52884d5066a54d41b681bd016d03f6469818701fa1d7a0c3c221043e272426a951d066903f6469884714a20cd41b682a9037a1354a9a80b783f223243c384051f5502ce04f936d11a6030c1cc85cf0bca17844358593022254bc05988470ebe047c4648715055609941b686ed13920cd2059c71914a202ca04fc8d301860e6404f80fd030e088410f85ef09aa02da0c3c8470ebe05ee0368a530159052e4698189135a0444464411f9896294c57940fda642166c059d5230669027e46980c30732173c8ea85c10cde17842f1853d099e0444374809f066a1cc44e48221108e0afc4648c4b25ae2bca04fc37106de0db42d3845b055102361ad802d11a60e642e781390a4e1e549b691d526c615dc9f185930bca0aa4158930106da5404a899505066a1d840a58558802f00b446983990b9e04e41af87470af2336c4a08c650b26005c046809f034e25cc0bd91bb2a72012c0e9817f0bde17cc3158625129e2a6c3b0855901664db443581948167123c8da8554813f04e401685cf07320d7c2bc894119b6164c00b808d0b32165c2ca8c6511a61d1c06181af0316061c0e9809f26da21ac07e817f1536047c05940fd8542011c0d2837a81672a6c5088a13167a2874aac8a14813f0d7c97089410af2234c3a3809f01fa111425089050166083a07ec35f25c2234c3a386890167011c0bf8a9b023d027e1af89410af2027c22280fd094205fc4828047041d027e344804702fe07ea046c35f0352010410785ef0be61d8446588750ab1005e09c802d06be15e42e78cdb0b2654bc632894111a61d1c0618399002e4db44358111011a027c4b991bb02fe0ac438c884714921e74525409f8222128c3a3809f0ebe4e7c67c8cf11a02313451e8cf501d202ca04fc747108e1c6438b83f306da0c344648dab0f3a36a2046c1ab08160aa4158836d0d1e0c340408317097502065698bea802f0d7c2bc85cf2a5e234c00b81ab12e605ec8dd81eb03a605fc42389551491005e1af85790b9e54bc4a088d30e8e005c0d7818b03a60234040806d0e5e096c5258d4b025e34d2040c8d30e8e211c33781b103120d1404f830d090a01b47bf808101d223245a09046811b1d7c3a3884703620d1418681de802f0d7c0d4808d0816005c0e281e6811b0234208954d049107fe12181fd8f3e1ea462340fd81fa286a0fdcf7f143901a6110821f244a1924930806923d907ae33791d523761dba0f4c8c9075a373443641e780e6241c08341df97d222cc5f541d38226042a0e2c2b1061a540418241a58eee0c12082c7952a8500b61cb8395073204e401681050f0a00040d28353117a52ec0d981d30f3a34bc72a4105805a0e640e2402d90120e64082802d049d071e2b492a1239a22a20d2c1c70f3a0692082c399020a11f20e9c1b31cae37945bb8ed6838f0e3471541c5a8e630fa0d2c38d1c5105b602a8239046e3e9a0aecbf91722585c5e94139842e04e20accccf0fbe13bc60d413982722022045c7ab2c9d01b603687a9011504e602b821704450486501879d1401047e83d90e7038e3fea082c223043901ce7d68d011c5a195c704402d86b600b412e8084805b175c0df8359030200b41a9808504a616c42eb87ab0f42) (ReplayFast.packedGroup 6 0x1d1c54d90e680ff005c2de8061020a173c114800900fe0d4c1ab80cb036a0e1c1ce80e7016601dc985815702c2030c2b885bf0d6605cc77886010eb6481c799819300ba540438c802a8167234c05940e78242039c3ce8a83103228d2073c129146d032e46980fd1c021e746ff407f80c2005c082800900fe0d6c06580e7070e0f8417290ca81d72d143ce8b4281cf16f41f088d305ca030c9fd816121961e1c90b822c819701fc1ad8229046a0e1c1f088d30196030c0908161047e085489b9085065a4984880823725be3ee203fc5cf04520d7c2bc8cdb11a6164c061874707c254bc03f83870eda039c172913722f2085439e940081cf06d411f847f022901fe1168215046a0b9489e8787226d01861cf83a301ce0d6c08283a5002e0024030937f022201fc1c388d328b64db4061852704fa03ac51389ed146a28bc5168a2b03061d4c39b84d881d708a452989f113ea27e40658215209901fe1d2937f022201fc6388a29192e0b94075903880ff0e940d988d301860404529811f166d01861ad8113070e0e9446980c300fe046c2d5882d0fba01dc030411b9466289c4f68a350caa517a03fc2292126046c03f90ca8237046c4ff4113874a044c07f411f8452470c3fb87df106a047c0e788a90a5620a208fcb532c2e2c62089c113023e06cc5928b5316ee2c6208fcc9f25722b82089c67f0f5238da080ca2913ee2c9454340e7845204142e7835f0af2336c2c9952f11a61d1c061894118ca0e9400b800902024dfc9b681110226039c1c3811504fa06ac9a08552822b1d1c5398a5d153608ea073cc791bfe1da46cd8a750e6e039c828411384520d7c098939f0e3252dc3e283f2820308a41af803b090a040439b8387229a1ea433f82151b4d040663c8d9b14ea37f40978df6807708a41c6873d026245348bc866f083e08c47eb4017820a002400b81fd048600ec1ad835302022ff46068a1d15b6060c08983a1172a2a3c9da80c30fee16fc0ac4113943a0d6c56d8077001207cc5eb82e528b6234c9b68c270186149c60d83d907863f12080c03b06a60d6c00b800902f6044c1d081008227005c3e0803b06a60d6c0fe8243020a00240f9945b11a64db406183e10a4e0f6458e82e500ee04ac7e241018f3a06945cb403b802e08a4004803b074204041cd835e82030d5c0c4808102022ff46238b950eae220a080c7510eda1e741c08bff05962e5a01dc017020a08a401d811f073a0d7a01dc017020a173c114800906ae15e466d88d30b26030c3a383b72a5e03ec01d811310d6043c080805b191d005e1d18105074a08a4004811506b6052c5eb8a1d15b6005c5ca414b82960024082811506b60e943d4815b26fe07cc0b2818b06a6044411488d326da030c2938737208e27240ba82211589062e578861d05ca28120b2d37f074a0d4c114945b11a64db4061852707b21cdc0b2832f139205d4110884682cb04448bf819520ad056e50d8ad9172607d45ea414b8012041408a835b074a062a08ac3a50b9e08a41cf835f0af2319466d88d30b26030c3a3952f00764dfc9b6815b022a2fac606873d0295045608a87370295056e0b2815a829744f48bc814b07020b8a08acbef170e300c6028c010e6e045201dc03b034e06a45f58bfd17ae0e0498141a98e6e1ea489e867f042a2f520d3c9951819069650f8bff15ba06149f3419595e22b920c5c229159a283c5e48017170d0626606817b8f3a303a08fc11f163905b6a3f8e28820b05ec0b68009020a061e0db813482f711f4082c3a3020905b600481050746021423e4105801204140bd816d06a603ba0bdc009020a05b461f839f28e505b6042839f08f904160b68009020a0004076835b02f60e1c6df417b830e0e940bd4187870e08a45a78c9b002e2a420bdc387026b39f43ce8e7a820b08a450c8bd3187e000409a835b15ae1e7403b8c41074a04145c8416d80120004042847d133a0e940b5835b02da05c63d58bfc82db1eac5eb8a1d15b6071c5ca416b8f560e045f5416582ca0b945e48bc51702335c5eb4165940a28745078cd71415056e50682e5178d052e5e48381178904e661e879f1881022e0458cb2826b30241c08be681ef022c61f40ef81da000204fcb9117f230245f38cd7187d00ee04f803a81db0e341fb40b797fa309c623875701ed015602a816d1f2e08f4857409f85ce0bbc5044009872a0022046c25b1a9900b63ce87a91c5e03f46224009872e002200bc077020900260168139002e0e6400488d3013e030c0cb808c813f042c259875c80130e4c016801711a6030c004839900d205842b18501013e172c529879d0fba324463b8757117620cc41b91e50fc621449878513033e0fe4653409f94a6324c663945f0cb24c3c6544069970a234c06180690ed6172c46980c30ac614043ce8bfd17ae1d5c45d8837106a1e7c42888df18860f8c10d8793256613cc61886b511fd01a66238bd9172e2ffc39b9617106222fc034937726da3072004c393001101ae07e809e801304e401680170732234c00480b706b60144259874712de19c433790f8801304e40168017073201ac0d988d3018604d41ad80090b0a1e741304009836617342808b7d164624544898b45283a1cdc2b092b5030a20cc41b8831107221f48f287fb117e34c40eb88ed26ee05940ad80f101de03b43288008826b)) (q (ReplayFast.packedGroup 6 0x427a016c35f073e234c016408b86fe1cec84d408180fe0d7c1cf88d302f2030c3a3834110ce0dfc18f8ccc80ff0d7c1cf88d302f2030c03f8adb17d6058c0ff946109e64db43a38c2701c2306c39e946e80ff0d7c1cf88d302f2030c9c3874701021cec4c740518076005c01188d301860144259874700fe06d404580ab0e8e0e1c04a90e68157234c3a384b30cde50942bc83570b9e0e945e183a3026232146fa8e2d1c22386c4a88da88117234c3a384b30cde022c39b838723521e74051c7a90cb23a7a045c8d30e8e12cc2bc83570b9e0e8c3378737070e04c403991a880ff19bc083807f1886306c39e83810cae46a203fcfb70e760e048d4406194c6230201dc0170046234c061800900760d6c1a9807f00c22d4c71b81610306028c0458e7e814751849b68e6900be398a045c00901161e7c741408b874a294c64f406186a60d6c004808b00c24db49fd822d0f3a517c32c8e6480c34c3c03080a328be38d2051c79d16a9022e2b085b706a60d6c28088d300120e9498794610746022c95984f326fe55fc0f985970a861e6c366866d0e4a1a3c0518a531912325432c945e81472b8459b8b4917322d1c5a585cd030a036a045c0610116294ca2f8c8881171ea45a8407f959a2fbc0c18c0d0ea6234c0618737034e4acca3084f326da165460185e5180213642a081892bba301201dc0170046234c061800900fe00ec1af839f019500ee469800900a212cc33787470076022c741879f1cfd022e0308ce68077234c3a3857909660d5c2e78cdb1282164c1d1952f011600ec6ff408b8076515a03fc0230012303403f835f073e05ea03fc009002e12cc0d3406f97ae306c62182150cae2332029c07d00fd008e004802300a601ba03fc4a50ada1afc47086b90a721f6c0cf406f810a061a029c00900a60e941cf817c80a70e9402983530012008c042807f00020e1c1d1806e80ff06dc73d406f9c66326c4728dbe80a70024011808501dd008e011847c806b003410180d10fd5008e1d2847d00a60d4c004817d06b600d40008787004630fc07b83a317222fe45e9815d106e20c43fd88bf2c664ddc07280f10145008e00b808b0f561c144978adb17fa2e5403f8b8526e21fdc74887df112206840378023087630c44629591184d028e60b86971859014e23e89a908fa0e9401a800906ae027c0b8800906ae027c05187ab17d62e543b68381037611fc1d1857c806b002460480091339005e0668217006a005c055805306a652a2029c0cd11a602ac08280cd002e002401a8053070e03240cb80c302f20584849874706be426c1ce896e819303241ad835315ed0326469810101fa0d5c064879d1a2502ae0828009002e033401a8053036a0e941cf8c4f070e02ac57b909301fd02ae1ad80c911a61f8467840539a0a0e7c08c4035819a085c08280cd002e044c01a805306b602ac07f410b86b6042a055c0ab0215014e07f8037806e34043de8d4c806f51b424540358226041406680350306014c07f4035819a0e940828113036a005c01a835b13de2b7c583838726e21fd43d487e9160a4fdc978937f074602fc57e811109ce00da01ac0cd074a041408981b5066e005c1af88d318ca030c1d1811b28da0dfc01a91d0823728f46268cf7176e3372089c0170012044c08ccd230f3a3482089c009002e033408283a518a206cc08981851a424adc07f411395f234841ad88d319e64e3c0614105819a085c00b8105173e0e7c3af4105802e00245d080e70f4a1d7c0668017074a4dfc5bf936d1615039e1ad8b9d175a335c5bf83a50ebd033600b80cd01ce0414089800906aa38cc11380568227343c1cf861b1a89041608280e7819a005c0738ba906aa2fe2073c0cd01ce0d540b840e7819a005c5cf839f0641033600b8009019a044c07381b71a39044e066810580120212066c017001204145d48057181230fc08a80cc820b04141ac8009022504561d2847c822726740b58000820b005c004833702fa0e94190410195ea0d5c67840e786b203ba066ccd7172103261ab8d1081671eac04f40a386ba1cd204cc357131501fe2b4856f187d0186114827280bb01743ce809880bb2b045614035a61a076c534401780fe0e6c03f80170b7a01840828009006a02cc06681b5070e0e8405180772616055c0b080c30ae216fc3598963248a20ac197805d02de20ec01584150e325452051c38706b6028c3ce80ad15da2d0c064945b16c1028e3b68387036a2df45a28aef26e2278c3fa825701461fa49fb92f1017e0ff45b140cd81660024082801700c201fc01a835b07424fec066879d1c6e327ca1793ad14a61fdc3cf80c30fbe39fc2df84ef199e398a066c0771d0638e4650856f030a330495b87a91cde030cabb8e8081670024082801700c201fc01a82350742033452b838706b616f43ce8a0114a61b7c0598be4819b0e1c0da835b15862a345018a3725a204649b880b38186055c3fa92450fd220f41978534806b16f4114835f0166039c1c38c6511a625041d080c30e8e00d43ce80cd192232144b78a39257e059c2969406819b0e1c87381990e7a0324a004035806a324c643946d198d00d628084a30eda0e1c0da85bd006a432c873853705de1cf406640e798ca234c1d080c3045a039c3ce8dff193e39a41c680c881cf3a0c7008f0f194102ce11a838711a6) (ReplayFast.packedGroup 6 0x234c779403f8012043400983bf0c0600941de80210bea006c01f89df0f4227ac043d5dd2792054435883991dba0aba01fc0192aee043200cc019010e027c3d480090782027c34986030bea1aac04c810d077617f401f84dd1eaa19a44e789ae807f026437e803f00120f040a888fd018a1e1c812408781320ea400c86070bea1d0c30180a300120f04358838f0b4100660458099010e025400c89bb0f5226da00cc09904b20e9400c40958132021c30185f5012a002435586fc810f0434009802126fe002404a80870153518406c4095922e26ea045c0990c0e17d43a1810d077e180c1de84410116136c00483c10d622ecc34c916b012a46b2045c5f50882180c35486070e86008400483c112b246b4045826f22d6025613c9186811717d422086030d520264305808b0152214a045c009088217d40098151012a022a01fc03f1375028e00980250042006c49887371249027e67189e4813300241e086070bea180c30585fd1de6026400483c1021a0eec00983bf0c060ef401085f50f561e844eb89e513d6577445693c911fa26bc06e89bb0d6203147a940998bfa182c30385f50c063bcc08683bf077a277c4e6836513b60c9caee88ad27921df447c89ab136a128c05e4019821a181c30583bd0bea1b648f581d9003102564df821080d701ac53e408b9ffe0f02043c10d07760efc7234085854a1f5a03fc2791fbe143c807406f85220a14843850f22a501ae1d38279149d01868bd908d0a1e460a02fc05f05160a64869405fa14e0a4c858405b871207dc85540539fda3fc41458fe680a33ffc2cf828280870e2c1c28bdc8077063c81440379ffe49541414035a3f60cca016d2811481000e0018a4a80330064481819c8047008c3d08138804731043d68c44802f077409a40098012005c241835506b2015c1ae88d3004602142de80ed005a0e9409a881d006a39549fc8ed6806b06d4a0d927105f600ea016c08501da00d40da803702be00b42b78703191a0bec3a9803b83064b1201bcae9167e335c5ba4035993639eca338b4e8047234c08a8022805b39540bb8cbe8047027c4ce80b313222ff200bc0170046234c0618009005a00d45d68d2111a60e1c86580371a6600ec25984f326da2c1c07090df1a52058429783d0807734cc6a4869121c6166c0434037832213a48ea866f1a92437c38790e0806b005c011802d006a00ec01b88d3018651849878a53008613cc045404391a6030c98780430f3a234403f4043874a0e7c037403ba61e2e8c46980c30e6e51845d287a917564acc27985950b2e17942a085430ebe57743cd9607174d00de01d88d30186010c064810b006d010e01d930f11a6030c1d2839f28c2010c028835b15f62b7c57b87a9030a1d4c58287c926fe2bfa028c35f09660144a368bb480a31ea467f40439a122bf4a36835b19ed00ee04c8b9f01ce2b1a01ac02d002e008c46980c300122e8401a8af902c24c3ca308d151a2e236c62883a5040e009c6918bfb1a3100d625987a91a3d00b600b802311a6030c004803b005a0d6c1a980430b6e06d4028806102c2016c959946109e64db42cc85e50a8a294c02f83a5040e0e8401381e3006a3d0c07c809b012a01ac72e8e3b1c921dc402940959c823a2c1c3821500fa3ee202fc7dd194e017c657406b8306017c6538ea11d26009c3b887571606053202dc06100a20d4c1ad930f00b601ac04a8161036a16dc280876d01ae017c9c487dd030621bc10385c91c9102560678eb480d705841d28a53194e32bc338840d19850186028835306b6234c004806128c213cc9b68b6101c22d6c1c38f1516ce4dfc035406186b601445bc835311a60e1c987866f16b6016c32b8b610d220f0c8d2957b23290146028806109e64db4045c161036a16dc664838700fe21e434787f10e4a1c840e886411c9901fe2db8cc90e6e1db41c3941280c301441a9807f261e018202dc4e901aa05040a2805b16e2026c1018d2518f60c5a030c79d0146018203fc3a5261e294c037c67100c101a60c1805e80c3517c5da405186a60d6c469800900a24acca3084f326da165c07085e50a860184034406b827e081c1db40698e6e0e1c3ce950916ba466c32c8a51232901861d283a30f3607cc366866d0e4a1a3c2b085b70e6e1db41c3878d119e235c46a883110ee22042888ab51382585c9bb8b1a80a34c3ca308bb50e6e1ea45ac90bd16bd010e016835306b600ec00b802300862b6c5fe818311a6030c02892b328c213cc9b685e50b2e309c60d854300c2311c3ab87c9186204fc103806880c30e949bf83a3172a30c45eb81bb07ca12949d1405183fe310c46980c3261e51843378c1b184e0e8c32b83c317ae01bc17383db22f5010e016835306b600ec00b802311a6030c028806128c24db402187370f3a2ffc61490bd1839010e95985a926da518446980c3074a4dfc1d185010e6e1db4021865917e230445c48c131796173407880f280871584203903d117e230441891e50086144410a8d7480c3014446980c3261e51847db87370f5219fc6128c1900c240f2028c8d301862b2c39b87a915b251849b68ad1217a2b3a016c03b002e008c469805106be0e7c03f802d01860e7403580fd0103294c642406b80d62df2016c07f11a605e41af80c301020584016946109e64db43a3839d01c2022c529896f0db6))) (q (q (ReplayFast.packedGroup 6 0x465c28791ac804b00941cc808e804b015c01283a3011d009600480510a0e0092034c05f21c642ac14790ca80c7004476b80110f3e3b4a00dc79d0035004e00984ae80b7004c3bd405980261af202ac0131371010e00995e8807f004c1e7403980261b22018c01303810086009860c80371eac008801d1881004646980c30a02001400483c10906006c0088add175e158c623802106a61d445ff818300624c3c60e807d0cb24ddc45f88c1118e2cac8f288151866240409d8c2917b2177c2a093268063004400d8c4711a61cdc06140218036004462388d309062ebc0028add018600241e0817917da57140fb873b00424204792909a8043006c0088bed11a6001478c800907820df41c98c0e8023006c46984830ebe4c3c00d88d30906001400483c10042516c2798011163a00c416f879d004e516c469800500120f046138bd7172a1a640a7839b016d00c600980c30b3a038400480310c9e19643928c27006648ec1e18b1322de1e1c8bf4031818601f401883c3167100c600483c122f63f1404f8263295d008600d802111a6120c33790d1003600241e082eb0485006e46980c3000a00241e0838f003600fca3080430e6e00c429d816106a62d145b1930f217a2d72018c7370ac200241e0838f1a6221e4439882f0f7e1fc446a94ed00622d8c70983531c8600e43d48e8d26da3aca021c8d30186001400483c116fa3ad40b09093018e331c1d08deb05be422c4389012807f00241e088d30906030c0028b0902c2353439b8cc910f221cc3f888d50062518469a4031871e0b642c68124803700241e0838f11a6120c06180050f3a4c3ca30801b160e34a40e48d328037234c061879d0906001400d8353073a03f40408b3280375184987800907821e74002801b01d6390471d8a5300fa031c6488031040e392200dd461261e1e7c004879d0ed6234c0028757003613cc2f280e10ab600fc47187930d6a1c8404f8722807f00241e0838f0fde1f8c43b803f16b63a2c52981610a2616ec16c8397036a398a01fc38f00722d8406386990786465c8b7901f013e1e2c031403982c2060ca88401b96f2035c758816100d100161ae8039003600142074039803600143d2835b0086234c3a380c30012006ca1286af261e19bc00283c100aa33d467b803f0072340202ac66f07121cf48d68ced2351010e00d80050f4d00e61c792b08037006c259801d801206fa00dc4b30e6a00160218229001200143378091003600e4a6484e50289006e004801b06b608a400292a307823ffc021953b0145001600d835b045200240028425072a141a002c01300360d6c0328043045200241e08059015e0074499805501224b242858005010601cc0fb805b21924402041c083225205248b9408381060a2c14c9180810744c4149911a80b708a403983890041016600d835b008608a400483c1202e016442386fb02790166114809100e6016c010c2291f6e310c32b8c1a803b004c00d835b00ca0d5c0218009249a02bc010808301124b240e0850b012a0de402c8f4d003901661ab80430452002455994c6804308a400488470df6050c23480f51901006e1ad80430452002401282870d5e08a41ad8009004a0f0414082871db6006c02c835708d2008416a814280b3004c1ad806506ae010c114800901060014a63850b1a1603d200dc009078208a41ad802500860a041438039221e0634119801a8073494ca64866f07d611b42348f1c803708a41ad8009004a0f040c691e9050e0a041ab8043032e443c423822f219202440d5801b280644241c4815320fa02648249117061e00e43138059014e0ee488993f50e5a051c3a4850d02d1028e0048bb0804352cc010404386b6010c1cc84b30012023c126847c813f00ccb0a4099863a445204ac01303561c1a021c4b300120f04000838f0085014600480510781023e10e816c811700243574087955203045a64065802200241e08065003f0e2c000401180120f0430281f103da004400f85f705020a0c05486b080cb00241e0860503e207b42fb806505061ac4a3081bf1235019600483c103e207b4008801f01b20a02026c5871c4e234c00483c1007f00fc5988be902f224341c79072807f00fc64185871c4e2fa463280fb00120f041cb8e0f12b60e843578699071e50ec8b2403f807e38bc2c38e2717d206cc0268b310302019454080870b7e022c703956523aa38642438e0e8117021c2c38e2717d21acc25185710b7e002401683c10366013459880651502030403c808b1c323c9c06f847a811703a4096834e810f2fa400483c1036601345988065150203040e58e2080cb2fa400483c10b0e389c469930f1c422434a308e070ac6383c1e180c7118501360d98009078200fc71785871c4e336c4a088d318ca1abc2d484a31c42383c34c876b0a02031c44f804d15022f0c70c403f8b0e389c01f8a8100120f045f4822b18ca1abc5188e0e807f161c71380090782234c9878e2128c2381c70783c30d5e1d1c52680570d3246cc039866f2706480414d40258f6a082402382ae8043087c64e835100ca31a414184690285006e048808f13b201cc337910e8033110406286990d5e037c8124013821a004c1df8603004a0ef401085f5003600fc3d587a90032276c1938009010d00661a68018807f006430186070c1617f42fa803f13ca) (ReplayFast.packedGroup 6 0x25e00489c517c50086004803301ea02a41a982251d5a01ec08c89c501ee1a041cc80210c3e025a05ac07b000a0d7c1cf8007001202ce000838908f902a60048119138a3ab400280f906b2015c1aa80d1060a0472051c2770e16443a01cc0a306a600e2051c007060e0c3204bc8470f0901be03780c280ff18ac02580bc80b300240088eac806b3ab47ff403181c223d401a402791a6516c00484830152009c2798011256612cc2f2839f0732165c4d485430f360e8c06c86c7008203e40808031066a0c2408c82868063025c0798724804f009c46980c30152120ca2d80091d5a00c41cc83a30e6e2fcc06d8ac880772fcc3b190168063002475680c30c9a1cdc1c7879d0075009e054945b0012045c75680310742516c03383970146009a018d45b0012045c75688d3018602a4241936d00620d6c003873b00b22fcc07580d700fd00c6a2d8009022e3ab405488d3016600c402040b3a6da045c4698483013a516c0048ead00ce528c0bf40a991a6516c05080092a0e02a41438fff28b60024756807b023d02a608c94e88147002401680c326f2120c075807f011f1a0403cc62b014d00b600485710b7e03fc1ac802c80cf516c4b482af0c56028402085bf199e268a020c9690012030c9bc848301d601ba01ac0e101ca48ac059400d8226558a003c009000e015c06b80b70192045400685f100b60a22003c02528b6002400381171d5a001c012936d022e25a427e8057006a02d418d817e806b1a0402d402580020094004806b006a0a441458279214a14a47f54035a1820a1413f8fed0a52429a012c02500ae002406b8681014600fc0044027801203740284007800e009c002822b011d009e002822b0021001e004800728b6234c53c8a0b1d5a27ec9b680c714ee0f0c34c838f204a55ec80f4007800e289453f81e11415001e00383a3004d001e2a58a7f28b629e40048a0b1d5a0e3c063800726fe009e542879d1505001e00381d514f604440788fda803302d407e400780322c5c003800514b900660038a5d032e0e446d2800911a600446d183a50ac631bc98794611b3a367c1e18bc5148e031cad340078012001c0138c6e800f006402682ed0152001c05f803523aa31946ce8b17099201e40c0813300ce1f446d087df1e4e356c2b88a46806b001c08b8eac803302a4003811728b63ab2003cbc50032366c1c180071b3e03147f84007800e366c00cc39301c5001e01a8da500320abc4b480df0082002c006800707062f12003c117024e001c267810e81530e446d24019978a006402680270151006600c82ed072236940608257071e084c63291d5103e2c5c6ce87d50e71006601380a9178a00646cf40a9872236946378bc528b600c46cf80a91b41038e0138c6f1b3206145e2802718de4eac07187f4806b175c0aa8bc4805b00d401640e7820e002203dc3990021016e073800880b355ec9bc938309f9014e2cb8cbc809302741c7804902c22ccc4f98af516521cdc03d8fd680933e5484d8737154900c601884db00120384077854110d500c626d86d7006204b2021c04900a6010c7d74053851e0a4c7d840499f923ed41458fd280870a647e1403f8092014c1488a668063040c018800900861a0436b803f0c3e4f72024c05321960a5c85340439ffe00dc75680490b1100fe26d8619014e1c8201cc309066900c605a86d709b600c439080ed128900c626d86d7007e040c08480b504be099c0188039014e136c36b8720807f18ac094403983e21d342e0858f086a151c1f7862b08e6016c0278058806307c402395f30062170401c803f2402010a096c49f093a15049ec406780ce1f3c74888630b1504ae232920a812b025400441298c4a1c7a03ac07515d604a41d28b7a80eb01d44ff800915b20e3c29088d328c24c3c5b68b5f0156285c5ac80c7078640949c1919680eb04a45bd8075073e19fa03ac12916f6002456c807507322d42094c78f024b06b400e401984ea0062090c2751161047e13a8270823709d40e1411984ea48ea08ac2751e35027e13a809e806b09d401a402d84ea00b201bc275006d002600483c0806709d4019411384ea2aca086c27524fd042e13a8a54820f09d40cd410584ea573202dc27500b5040613a887081ff09d43f640fd84ea068a07dc275267d03e613a8a7081ef09d454b40f584ea31a2079c2750a9d03be13a8bb281db09d4a9240eb84ea3cd2074c2752501039e13a897e81cb09d4b0e40e184ea1a2a06fc27529f1037613a94fa81b709d435040d984ea2cba06bc2750f69035613a869481a309d494b40cf84ea4962066c27523f5032e13a8210819309d410540bd84ea083205bc275041102ce13a826a815709d435740a784ea1ac2043c27504dd006608b80190781007600e80110012029c06f83c1010e02ac35790250d322a7c3ce8eb0815700241e0838f03fd00661c7801881530ab4229909101d21f3c14992d8814f31940568009078207fc05380c118ca004446980c302c20e3c83988651fe1029e008805c803b007461e4099865a0cbc291409586b2120c02b82750fda007a048ca4905da3522014cfed05263fe200ac02900290206061807f810201fc1488293205640bc2878fe480df2b240379497040209ec844850f22bd01fe09b829d11e101be037807f11e1022600887848103525c10082952132)) (q (ReplayFast.packedGroup 5 0x1b8c8da80c30e7a1cdc049400f801a18bc00480ff005a0044a2d8027000e00240748483020a04540618ef507160802006c00f0016189cac68c65001a3c62007c039005a004400480350b82516c0074039805a0044004857f0c6613f4756846b08c6178a007c8d326c60862006c5f30bde0194313804f0016187c314958d00163194016801106aa475404e85c10bae007400485cf001a1774051803902f2030c29e80ed00920c341a18377008a579c007808c809301cc024806105da282a027c055001500c62f8805b017202ec004803111ea169c1d19532809749140258081001100de004838f070a00da026c04d009e0a4414290c0809f3b04865404d9d7e3fb2014c02921c6434c1488ff88053013414e8028809b432c14a8ff080974de48ea9200808b49341bc9236807302bc9a34037981a062401687ab181100ce003804c8007000c0198aa300ee2d72019c003133201f4019402d80120114016848301d600dc9bc80a10072020402280370072011c2f8803d001201ec0254045806e00e427e803d00f60e8c028403d9d5a002201bc039074a015c0278047007a518402b804f008e00e401b8008807b02fc8ea945b18ca0024069803d008a010c67280c3090619bc00a80831f6e19c40e5936100e9011e023807880af47542e0803909fa0abc016920101ce11e2027c5f1007200241cc804b823e01aa015c5c10bc50036004800d001611a40078bf3002a1e1c01580911f8500e6005945b001217042f085e30a7a150c23480390c5600242e983a3006225a2020c01510a900ee6328eac8073493c08d87750f35004e00980a505220a5c798403394021ea43d58075004e27f2010c78f0f46009c00e40138026029200bc0090166015a009cf0105163bf2007c03b0011002e00586810012029c3158021007d002e0108009007218ac04a807901ae033403f81210016048c037400b801200cc01c800f012a035c1a9862b00f2002c1128121019a07b4027808b0042027c0338041000202640098016807300e4004400f801200841408021001204643158079001e012c1978744801f18ac03c800f00120c94182835501ad012e029804a80f3002406583590179013e33d8021001201e44b4404b92d200240dc804f009601ba01cc281004300240558009004200f4756810b000a03d44e280a901364db45ef8000804300240108627014e1a0404b4021811602a400480331d5a001407c80f50042040491a8045019e234c1a980fb010a089401c8088802f11f41c180168113271400481431e7e022201cc9c500120e941cc817d1e7e0daa010c08b0152002408c8ead138a03e401c80b50042) (q (ReplayFast.packedGroup 4 0x244b4801309fa0dcc1ba8019001604ac0a04005802a0024012800d17c60e540018005001203f41b681cd17c100360348008800700840048003001a0e5400a945b001600d2006c00f11a6030c006835b005a000c00483a10055003e01980038012000c010803e800700840018009005e0004774805e800700bc0108009001a0d641ad800f1dd200740018042801f173c0178021001200dc005945b0b82003c0098030806f008427e402f80422f8c004402b80ba07fc036802f01590086010802b009a0022010c02b012a0084014c02900110086004802100e200ce1ca80148057079400480950f1601aa013c02d0732005200fc325000f00240008027003e001c2c3401f803e0022013c38b071e2f9a010c08f28b6224a00ac0370001000e001803b0011000e0048ead005a175c8ea8003004200f463291d5002900763ca810c801b0034019802d0f52024a006c0090716234c00688d30e8e007400585c10bc6118463288d3016100760048fff11a600742bf8483004e00b400891d518ca027442a80410f3a000a013c02d00b10076005846900550036006800909060322007c681249d0036004800d01fe003c2418104801f00b4006862f0c560024008800f1d5a012a007c02d0bae003c00e800d0c5e18ac312800901d203fc2f885ef2612) (ReplayFast.packedGroup 3 0x800b001a00a2000c0050002007c00a80030b461694073837a8007003c0028007000613ac1ac8011000a00541ca8001001a007c00480cd00e2014c2394011800a00541ca8027001a00040018009055e0044066800f09d6035439086bb170609a437b86ec801f009c001801b024a1eb40074011800a003401380030036568400784790b86094c011400d800a00541ca80010012003405780870be2011a007c06300050036004800f000a003401394bb0f0a0b7c1d3400f800a009c00b400d938a00060008005800600b40084001801200541ca800500023ba45f140018012017c0004005802a0e540028ee50006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31579 : (runProg 6 (evenMask 217) (s31579,get4 s31579 0) p31579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 15] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [40] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6267 := (m.poolC false [15, 33] [46] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [18, 51] [40] 0 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h92 h95 h96 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u31 := (R u95 Z1572 95)
  have u32 := (R u96 Z1625 96)
  have u94 := (R u96 (R u95 (R u92 Z1652 92) 95) 96)
  have u88 := (R u96 (R u95 (R u92 Z1656 92) 95) 96)
  have u80 := (R u96 (R u95 (R u92 Z1657 92) 95) 96)
  have u128 := (R u96 (R u95 (R u92 Z1658 92) 95) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3489,(R Z6937 u94 94),(R u1 Z3 1)⟩,⟨Z922,(R Z4748 u124 124),Z922,Z922⟩,⟨Z1850,(R Z5139 u78 78),Z1850,Z1850⟩,⟨(R u113 Z2515 113),Z5607,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z164,Z3721,(R Z7193 u94 94),Z164⟩,⟨Z1101,Z4834,Z1101,Z1101⟩,⟨Z2006,Z5242,Z2006,Z2006⟩,⟨(R u113 Z2714 113),Z5749,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z335,(R Z4052 u78 78),(R Z7402 u94 94),Z335⟩,⟨Z1301,Z4946,Z1301,Z1301⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5349 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u64 Z2851 64),(R Z6054 u88 88),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4460 u124 124),(R Z7678 u88 88),(R u43 Z519 43)⟩,⟨(R u62 Z1526 62),(R Z5059 u78 78),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u45 Z2300 45),Z5489,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u62 Z3162 62) 64),Z6684,(R u64 (R u62 Z3162 62) 64),(R u64 (R u62 Z3162 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,(R Z7003 u94 94),(R u65 Z30 65)⟩,⟨Z984,Z4768,Z984,Z984⟩,⟨Z1883,(R Z5166 u78 78),Z1883,Z1883⟩,⟨(R u113 Z2550 113),Z5639,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z194,Z3793,Z7281,Z194⟩,⟨Z1127,(R Z4873 u124 124),Z1127,Z1127⟩,⟨Z2048,Z5267,Z2048,Z2048⟩,⟨Z2770,(R Z5815 u124 124),Z2770,Z2770⟩⟩,⟨⟨Z360,(R Z4160 u78 78),(R Z7435 u94 94),Z360⟩,⟨(R Z1330 u28 28),(R Z4976 u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2204,(R Z5370 u124 124),Z2204,Z2204⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R (R Z6259 u16 16) u80 80) u94 94),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4544 u124 124),(R Z7784 u94 94),(R (R Z590 u16 16) u28 28)⟩,⟨(R u96 (R u95 Z1606 95) 96),(R Z5077 u78 78),(R u96 (R u95 Z1606 95) 96),(R u96 (R u95 Z1606 95) 96)⟩,⟨(R u109 Z2323 109),Z5514,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R (R Z7063 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u92 Z1017 92),Z4788,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1943,(R Z5186 u78 78),Z1943,Z1943⟩,⟨(R u113 Z2604 113),(R Z5684 u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z261,Z3859,(R (R (R Z7320 u16 16) u80 80) u88 88),Z261⟩,⟨Z1160,Z4900,Z1160,Z1160⟩,⟨Z2064,Z5306,Z2064,Z2064⟩,⟨Z2808,(R Z5847 u124 124),Z2808,Z2808⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4234,Z7516,(R (R Z403 u80 80) u88 88)⟩,⟨(R u95 (R u92 Z1387 92) 95),Z4998,(R u95 (R u92 Z1387 92) 95),(R u95 (R u92 Z1387 92) 95)⟩,⟨(R u107 Z2228 107),Z5407,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2992,Z6352,Z2992,Z2992⟩⟩,⟨⟨(R u109 Z663 109),Z4656,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1731,(R Z5098 u78 78),Z1731,Z1731⟩,⟨(R u109 Z2357 109),(R Z5539 u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3351,(R Z6809 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R Z7141 u94 94),(R u65 Z118 65)⟩,⟨Z1071,Z4815,Z1071,Z1071⟩,⟨Z1981,Z5208,Z1981,Z1981⟩,⟨Z2661,Z5721,Z2661,Z2661⟩⟩,⟨⟨(R Z298 u78 78),Z3884,(R (R (R Z7365 u16 16) u80 80) u94 94),(R Z298 u78 78)⟩,⟨Z1204,Z4926,Z1204,Z1204⟩,⟨Z2086,Z5329,Z2086,Z2086⟩,⟨Z2833,(R (R Z5967 u16 16) u80 80),Z2833,Z2833⟩⟩,⟨⟨Z472,Z4400,(R Z7599 u94 94),Z472⟩,⟨Z1466,(R Z5033 u124 124),Z1466,Z1466⟩,⟨(R u43 Z2245 43),Z5435,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z3047 u124 124),(R Z6500 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u95 Z767 95),Z4706,(R u95 Z767 95),(R u95 Z767 95)⟩,⟨Z1782,(R Z5119 u78 78),Z1782,Z1782⟩,⟨(R (R Z2484 u80 80) u128 128),Z5577,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3436,(R Z6905 u88 88),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z6950 u94 94),(R u1 Z18 1)⟩,⟨Z930,(R Z4754 u78 78),Z930,Z930⟩,⟨Z1859,(R Z5143 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2519 113),(R Z5622 u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z178,Z3735,(R Z7218 u94 94),Z178⟩,⟨Z1105,Z4843,Z1105,Z1105⟩,⟨Z2021,Z5247,Z2021,Z2021⟩,⟨(R u113 Z2725 113),Z5792,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z345,Z4096,(R Z7411 u88 88),Z345⟩,⟨Z1306,Z4951,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5355,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z2855 64),(R Z6133 u94 94),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4496,(R Z7701 u94 94),(R u107 Z545 107)⟩,⟨Z1536,(R Z5064 u78 78),Z1536,Z1536⟩,⟨(R u45 Z2309 45),(R Z5496 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 (R u62 Z3173 62) 64),Z6725,(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3560,(R Z7007 u94 94),Z35⟩,⟨Z989,Z4773,Z989,Z989⟩,⟨Z1887,(R Z5171 u78 78),Z1887,Z1887⟩,⟨(R u113 Z2554 113),(R Z5644 u124 124),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z218,Z3800,(R (R Z7296 u16 16) u80 80),Z218⟩,⟨(R (R Z1142 u88 88) u94 94),Z4879,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2052,Z5284,Z2052,Z2052⟩,⟨(R Z2781 u126 126),Z5827,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z369,(R Z4170 u78 78),(R Z7456 u94 94),Z369⟩,⟨(R u92 Z1337 92),Z4982,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u43 Z2211 43),(R Z5387 u124 124),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u113 Z2921 113),(R (R Z6269 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u92 Z599 92),Z4600,(R Z7789 u94 94),(R u92 Z599 92)⟩,⟨(R u95 Z1610 95),(R Z5083 u78 78),(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨Z2329,(R Z5518 u124 124),Z2329,Z2329⟩,⟨(R u64 (R u62 Z3275 62) 64),(R (R Z6775 u16 16) u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R Z7070 u88 88),(R u65 Z68 65)⟩,⟨(R u92 Z1024 92),(R Z4796 u124 124),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1956,Z5193,Z1956,Z1956⟩,⟨(R u113 Z2616 113),(R Z5690 u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z269,Z3863,(R (R Z7329 u16 16) u80 80),Z269⟩,⟨(R u95 Z1185 95),(R Z4908 u78 78),(R u95 Z1185 95),(R u95 Z1185 95)⟩,⟨Z2068,Z5314,Z2068,Z2068⟩,⟨Z2816,(R Z5854 u124 124),Z2816,Z2816⟩⟩,⟨⟨(R u1 Z414 1),(R Z4244 u124 124),(R Z7535 u94 94),(R u1 Z414 1)⟩,⟨(R u92 Z1395 92),Z5004,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2233 107),(R Z5412 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2996 u124 124),(R Z6368 u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4672,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1755,(R Z5104 u78 78),Z1755,Z1755⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5560,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3366,(R Z6825 u88 88),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3684,Z7161,(R u65 Z128 65)⟩,⟨Z1088,Z4820,Z1088,Z1088⟩,⟨Z1985,Z5218,Z1985,Z1985⟩,⟨(R Z2675 u124 124),(R Z5729 u124 124),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z309,(R Z3980 u78 78),(R (R Z7377 u16 16) u80 80),Z309⟩,⟨Z1211,Z4932,Z1211,Z1211⟩,⟨Z2090,Z5335,Z2090,Z2090⟩,⟨Z2837,(R Z5984 u88 88),Z2837,Z2837⟩⟩,⟨⟨Z481,(R Z4412 u124 124),(R Z7603 u94 94),Z481⟩,⟨(R Z1489 u31 31),Z5041,(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u43 Z2249 43),Z5446,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3105,(R Z6578 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4727 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),(R Z5123 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2491 49),Z5583,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3452,(R (R Z6918 u16 16) u80 80),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3505,Z6969,(R u65 Z22 65)⟩,⟨Z934,(R Z4759 u78 78),Z934,Z934⟩,⟨Z1870,(R Z5157 u78 78),Z1870,Z1870⟩,⟨(R u49 Z2523 49),(R Z5629 u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z185,Z3758,(R Z7239 u94 94),Z185⟩,⟨Z1109,Z4854,Z1109,Z1109⟩,⟨Z2029,(R Z5255 u124 124),Z2029,Z2029⟩,⟨(R u62 Z2748 62),Z5798,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨Z350,(R Z4112 u124 124),Z7419,Z350⟩,⟨Z1314,Z4962,Z1314,Z1314⟩,⟨Z2176,(R Z5360 u124 124),Z2176,Z2176⟩,⟨(R u64 Z2860 64),Z6180,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4520,Z7728,(R u107 Z556 107)⟩,⟨(R Z1540 u32 32),(R Z5068 u78 78),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u109 Z2313 109),Z5502,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3213 64),Z6743,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R Z7044 u94 94),(R u1 Z39 1)⟩,⟨Z995,Z4778,Z995,Z995⟩,⟨(R u45 Z1892 45),(R (R Z5175 u78 78) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2558 113),(R Z5651 u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3817,(R (R Z7303 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z4888,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2056,Z5292,Z2056,Z2056⟩,⟨(R Z2785 u126 126),(R Z5832 u124 124),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4180 u78 78) u124 124),Z7479,(R Z378 u16 16)⟩,⟨(R u92 Z1349 92),Z4987,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2217 43),Z5393,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2946,(R Z6302 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4624,Z7821,Z618⟩,⟨(R u95 Z1614 95),(R Z5088 u78 78),(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨(R u45 Z2333 45),Z5527,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,(R Z6784 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z87,Z3642,Z7093,Z87⟩,⟨Z1031,Z4804,Z1031,Z1031⟩,⟨Z1965,Z5197,Z1965,Z1965⟩,⟨Z2637,Z5697,Z2637,Z2637⟩⟩,⟨⟨Z285,Z3874,(R (R (R Z7338 u16 16) u80 80) u88 88),Z285⟩,⟨(R u95 Z1189 95),(R Z4913 u78 78),(R u95 Z1189 95),(R u95 Z1189 95)⟩,⟨Z2078,Z5319,Z2078,Z2078⟩,⟨Z2820,(R Z5861 u124 124),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z446 65),Z4296,(R (R Z7569 u88 88) u94 94),(R u65 Z446 65)⟩,⟨(R u95 Z1403 95),Z5008,(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u107 Z2237 107),Z5423,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u43 Z3005 43),Z6396,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z696,(R Z4681 u124 124),Z696,Z696⟩,⟨Z1771,(R Z5109 u78 78),Z1771,Z1771⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5565,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3394,(R Z6851 u94 94),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z146,Z3708,(R (R Z7177 u16 16) u80 80),Z146⟩,⟨Z1093,Z4825,Z1093,Z1093⟩,⟨Z1990,Z5224,Z1990,Z1990⟩,⟨(R Z2680 u124 124),Z5738,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z320,Z4008,(R (R Z7384 u16 16) u80 80),Z320⟩,⟨(R Z1223 u32 32),Z4937,(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2094,Z5340,Z2094,Z2094⟩,⟨Z2841,Z6012,Z2841,Z2841⟩⟩,⟨⟨Z501,Z4448,(R (R Z7654 u88 88) u94 94),Z501⟩,⟨(R u95 Z1505 95),Z5046,(R u95 Z1505 95),(R u95 Z1505 95)⟩,⟨(R u107 Z2269 107),Z5459,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3121 45),(R Z6588 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4737,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),(R Z5129 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2507 113),Z5593,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,(R (R (R Z6923 u16 16) u80 80) u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R Z6978 u88 88),(R u65 Z26 65)⟩,⟨Z954,(R Z4763 u78 78),Z954,Z954⟩,⟨Z1879,(R Z5161 u78 78),Z1879,Z1879⟩,⟨(R u49 Z2528 49),Z5634,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z190,Z3764,(R Z7261 u94 94),Z190⟩,⟨Z1113,Z4869,Z1113,Z1113⟩,⟨Z2043,Z5262,Z2043,Z2043⟩,⟨(R u62 Z2754 62),(R Z5804 u124 124),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z354,(R Z4124 u78 78),(R Z7428 u88 88),Z354⟩,⟨Z1324,Z4968,Z1324,Z1324⟩,⟨Z2198,Z5366,Z2198,Z2198⟩,⟨Z2878,(R (R (R Z6245 u16 16) u80 80) u88 88),Z2878,Z2878⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4534,(R Z7779 u94 94),(R (R Z586 u16 16) u28 28)⟩,⟨(R u96 (R u95 Z1602 95) 96),(R Z5073 u78 78),(R u96 (R u95 Z1602 95) 96),(R u96 (R u95 Z1602 95) 96)⟩,⟨(R u109 Z2317 109),Z5509,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u95 Z3255 95),(R (R Z6765 u16 16) u80 80),(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R (R (R Z7056 u16 16) u80 80) u88 88),(R u1 Z44 1)⟩,⟨Z1002,Z4784,Z1002,Z1002⟩,⟨(R u109 Z1925 109),(R (R Z5180 u78 78) u124 124),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2579 49),Z5662,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3825,(R (R Z7314 u16 16) u80 80),(R u65 Z237 65)⟩,⟨Z1152,Z4894,Z1152,Z1152⟩,⟨Z2060,(R Z5300 u124 124),Z2060,Z2060⟩,⟨Z2797,Z5839,Z2797,Z2797⟩⟩,⟨⟨Z386,Z4220,(R Z7506 u88 88),Z386⟩,⟨(R (R Z1381 u28 28) u31 31),Z4993,(R (R Z1381 u28 28) u31 31),(R (R Z1381 u28 28) u31 31)⟩,⟨(R u43 Z2224 43),(R Z5400 u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 Z2959 62),(R Z6316 u94 94),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4638 u124 124),Z7849,(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5094 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5533,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3327,(R Z6797 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R Z7119 u94 94),(R u1 Z100 1)⟩,⟨Z1044,(R Z4810 u124 124),Z1044,Z1044⟩,⟨Z1972,Z5203,Z1972,Z1972⟩,⟨Z2648,(R Z5702 u124 124),Z2648,Z2648⟩⟩,⟨⟨(R Z294 u78 78),Z3880,(R (R (R Z7344 u16 16) u80 80) u94 94),(R Z294 u78 78)⟩,⟨Z1193,(R Z4917 u78 78),Z1193,Z1193⟩,⟨Z2082,(R Z5324 u124 124),Z2082,Z2082⟩,⟨Z2827,(R Z5870 u124 124),Z2827,Z2827⟩⟩,⟨⟨Z460,Z4340,(R Z7574 u88 88),Z460⟩,⟨(R u96 (R u92 Z1450 92) 96),Z5025,(R u96 (R u92 Z1450 92) 96),(R u96 (R u92 Z1450 92) 96)⟩,⟨(R u107 Z2241 107),Z5427,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3037 107),(R (R Z6460 u88 88) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z747 u16 16) u31 31),Z4692,(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1778,(R Z5114 u78 78),Z1778,Z1778⟩,⟨(R Z2457 u16 16),Z5572,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3417,(R (R Z6885 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z159,Z3715,(R (R Z7183 u16 16) u80 80),Z159⟩,⟨Z1097,Z4830,Z1097,Z1097⟩,⟨Z1994,Z5236,Z1994,Z1994⟩,⟨(R u49 Z2694 49),Z5743,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z331,Z4032,(R (R Z7390 u16 16) u80 80),Z331⟩,⟨Z1254,Z4941,Z1254,Z1254⟩,⟨Z2098,Z5345,Z2098,Z2098⟩,⟨(R u64 Z2845 64),(R (R Z6037 u16 16) u80 80),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z508 u78 78),Z4452,(R (R Z7658 u88 88) u94 94),(R Z508 u78 78)⟩,⟨Z1510,(R Z5051 u124 124),Z1510,Z1510⟩,⟨(R u107 Z2275 107),(R Z5478 u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3150 109),(R Z6596 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z905,Z4744,Z905,Z905⟩,⟨Z1841,(R Z5133 u78 78),Z1841,Z1841⟩,⟨(R u113 Z2511 113),Z5602,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,(R (R Z6928 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3491,Z6941,(R u1 Z4 1)⟩,⟨Z926,Z4750,Z926,Z926⟩,⟨Z1853,(R Z5140 u78 78),Z1853,Z1853⟩,⟨(R u113 Z2516 113),Z5619,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z172,Z3722,Z7200,Z172⟩,⟨Z1102,(R Z4835 u124 124),Z1102,Z1102⟩,⟨Z2017,Z5243,Z2017,Z2017⟩,⟨(R u113 Z2718 113),(R Z5751 u124 124),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z336,Z4056,Z7405,Z336⟩,⟨Z1302,Z4947,Z1302,Z1302⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5351,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2852,(R Z6066 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z522 43),Z4484,(R Z7680 u88 88),(R u43 Z522 43)⟩,⟨Z1527,(R Z5060 u78 78),Z1527,Z1527⟩,⟨(R u45 Z2301 45),Z5490,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u62 Z3167 62),Z6696,(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R Z7004 u94 94),(R u65 Z31 65)⟩,⟨Z985,Z4770,Z985,Z985⟩,⟨Z1884,(R Z5167 u78 78),Z1884,Z1884⟩,⟨(R u113 Z2551 113),(R Z5640 u124 124),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3794,Z7285,(R u1 Z195 1)⟩,⟨Z1128,Z4875,Z1128,Z1128⟩,⟨Z2049,Z5279,Z2049,Z2049⟩,⟨Z2772,Z5819,Z2772,Z2772⟩⟩,⟨⟨Z363,(R Z4164 u78 78),Z7442,Z363⟩,⟨(R Z1333 u28 28),Z4978,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2205,Z5372,Z2205,Z2205⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R (R Z6260 u16 16) u80 80) u94 94),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4552,(R Z7785 u94 94),(R (R Z591 u16 16) u28 28)⟩,⟨(R u96 (R u95 Z1607 95) 96),(R Z5079 u78 78),(R u96 (R u95 Z1607 95) 96),(R u96 (R u95 Z1607 95) 96)⟩,⟨(R u109 Z2325 109),Z5515,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3269 64),(R (R Z6772 u16 16) u80 80),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R (R Z7064 u16 16) u80 80),(R u65 Z65 65)⟩,⟨Z1018,Z4793,Z1018,Z1018⟩,⟨Z1947,(R (R Z5187 u78 78) u124 124),Z1947,Z1947⟩,⟨(R u113 Z2605 113),Z5686,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z262,Z3860,(R (R (R Z7323 u16 16) u80 80) u94 94),Z262⟩,⟨Z1161,(R Z4902 u124 124),Z1161,Z1161⟩,⟨Z2065,(R Z5307 u124 124),Z2065,Z2065⟩,⟨Z2809,Z5849,Z2809,Z2809⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4236,(R Z7532 u94 94),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 Z1388 92),(R Z4999 u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2229 107),Z5408,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6356 u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u109 Z664 109),Z4660,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1742,(R (R Z5099 u78 78) u124 124),Z1742,Z1742⟩,⟨(R u109 Z2360 109),Z5541,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3353,(R (R Z6820 u88 88) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3680,(R Z7142 u94 94),(R u65 Z125 65)⟩,⟨Z1072,Z4817,Z1072,Z1072⟩,⟨Z1982,Z5213,Z1982,Z1982⟩,⟨Z2666,(R Z5722 u124 124),Z2666,Z2666⟩⟩,⟨⟨(R Z299 u78 78),Z3885,(R (R (R Z7366 u16 16) u80 80) u94 94),(R Z299 u78 78)⟩,⟨Z1205,Z4928,Z1205,Z1205⟩,⟨Z2087,Z5331,Z2087,Z2087⟩,⟨Z2834,Z5972,Z2834,Z2834⟩⟩,⟨⟨Z475,Z4402,(R Z7600 u94 94),Z475⟩,⟨Z1471,Z5035,Z1471,Z1471⟩,⟨(R u43 Z2246 43),Z5438,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3063 64),Z6528,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4708,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1784,(R Z5120 u78 78),Z1784,Z1784⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z5578 u124 124),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3437,(R Z6908 u94 94),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z6959 u88 88),(R u65 Z19 65)⟩,⟨Z931,(R Z4755 u78 78),Z931,Z931⟩,⟨Z1862,(R Z5144 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2520 113),Z5626,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z179,Z3737,(R (R Z7229 u88 88) u94 94),Z179⟩,⟨Z1106,(R Z4846 u124 124),Z1106,Z1106⟩,⟨Z2022,Z5252,Z2022,Z2022⟩,⟨(R u113 Z2726 113),(R Z5793 u124 124),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z347,Z4100,(R Z7414 u94 94),Z347⟩,⟨Z1307,Z4952,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5356,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u64 Z2857 64),(R Z6134 u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4500,(R Z7702 u94 94),(R u107 Z547 107)⟩,⟨(R u62 Z1537 62),(R Z5065 u78 78),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u45 Z2310 45),Z5498,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u62 Z3176 62),(R (R Z6732 u16 16) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,Z7018,(R u1 Z36 1)⟩,⟨Z990,Z4775,Z990,Z990⟩,⟨Z1888,(R Z5172 u78 78),Z1888,Z1888⟩,⟨(R u113 Z2555 113),Z5646,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3810,(R (R (R Z7298 u16 16) u80 80) u94 94),(R u65 Z221 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z4880 u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2053,Z5286,Z2053,Z2053⟩,⟨(R Z2782 u126 126),Z5828,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z372,(R Z4172 u78 78),(R Z7457 u94 94),Z372⟩,⟨Z1342,Z4983,Z1342,Z1342⟩,⟨(R u43 Z2213 43),Z5389,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2924 113),(R (R Z6276 u16 16) u80 80),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u92 Z605 92),Z4604,(R Z7791 u94 94),(R u92 Z605 92)⟩,⟨(R u95 Z1611 95),(R Z5084 u78 78),(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u45 Z2330 45),Z5520,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R (R Z6777 u16 16) u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R Z7073 u94 94),(R u65 Z69 65)⟩,⟨Z1025,Z4798,Z1025,Z1025⟩,⟨Z1959,Z5194,Z1959,Z1959⟩,⟨(R u113 Z2617 113),Z5693,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z270,Z3866,(R (R (R (R Z7334 u16 16) u80 80) u88 88) u94 94),Z270⟩,⟨Z1186,(R Z4909 u78 78),Z1186,Z1186⟩,⟨Z2069,Z5315,Z2069,Z2069⟩,⟨Z2817,Z5856,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z434 65),Z4252,(R Z7536 u94 94),(R u65 Z434 65)⟩,⟨(R u95 Z1397 95),Z5005,(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2234 107),Z5414,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2997 u126 126),Z6381,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z693 u16 16),Z4674,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1756,(R Z5106 u78 78),Z1756,Z1756⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5561,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3373,(R Z6830 u94 94),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,(R (R Z7173 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z1089,Z4821,Z1089,Z1089⟩,⟨Z1987,(R Z5219 u124 124),Z1987,Z1987⟩,⟨(R Z2676 u124 124),Z5732,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z310,Z3984,(R (R Z7378 u16 16) u80 80),Z310⟩,⟨Z1214,Z4933,Z1214,Z1214⟩,⟨Z2091,Z5336,Z2091,Z2091⟩,⟨Z2838,Z5988,Z2838,Z2838⟩⟩,⟨⟨Z484,Z4436,Z7628,Z484⟩,⟨(R Z1490 u31 31),Z5042,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u43 Z2250 43),Z5448,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z6582 u94 94),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4728 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),(R (R Z5124 u78 78) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2495 49),(R Z5585 u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3454,(R (R Z6919 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3506,(R (R Z6973 u88 88) u94 94),(R u65 Z23 65)⟩,⟨Z936,(R Z4760 u78 78),Z936,Z936⟩,⟨Z1873,(R Z5158 u78 78),Z1873,Z1873⟩,⟨(R u49 Z2524 49),Z5631,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z186,Z3759,Z7246,Z186⟩,⟨Z1110,(R Z4856 u124 124),Z1110,Z1110⟩,⟨Z2032,Z5257,Z2032,Z2032⟩,⟨(R u62 Z2749 62),(R Z5799 u124 124),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z351,Z4117,(R Z7423 u88 88),Z351⟩,⟨Z1315,(R Z4963 u124 124),Z1315,Z1315⟩,⟨Z2177,Z5362,Z2177,Z2177⟩,⟨Z2867,(R Z6198 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z558 107),Z4524,(R Z7776 u94 94),(R u107 Z558 107)⟩,⟨(R u96 (R u95 Z1599 95) 96),(R Z5069 u78 78),(R u96 (R u95 Z1599 95) 96),(R u96 (R u95 Z1599 95) 96)⟩,⟨(R u109 Z2314 109),(R Z5503 u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3237 u31 31),(R (R Z6748 u16 16) u80 80),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R (R Z7053 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z996,Z4780,Z996,Z996⟩,⟨(R u45 Z1899 45),(R Z5177 u78 78),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2574,Z5658,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z231 65),Z3818,(R (R Z7305 u16 16) u80 80),(R u65 Z231 65)⟩,⟨Z1148,Z4889,Z1148,Z1148⟩,⟨Z2057,(R Z5295 u124 124),Z2057,Z2057⟩,⟨(R Z2786 u126 126),Z5834,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4188 u78 78),(R Z7489 u88 88),(R Z379 u16 16)⟩,⟨Z1353,(R Z4988 u124 124),Z1353,Z1353⟩,⟨(R u43 Z2218 43),(R Z5394 u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u62 Z2953 62),(R Z6304 u88 88),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R u45 Z622 45),Z4628,Z7828,(R u45 Z622 45)⟩,⟨(R u95 Z1616 95),(R Z5089 u78 78),(R u95 Z1616 95),(R u95 Z1616 95)⟩,⟨(R u45 Z2334 45),Z5528,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3322,Z6788,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R Z7098 u94 94),(R u1 Z89 1)⟩,⟨(R u92 Z1035 92),Z4805,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1967,Z5199,Z1967,Z1967⟩,⟨Z2645,Z5698,Z2645,Z2645⟩⟩,⟨⟨Z286,Z3875,(R (R (R Z7339 u16 16) u80 80) u88 88),Z286⟩,⟨Z1190,(R Z4914 u78 78),Z1190,Z1190⟩,⟨Z2079,Z5321,Z2079,Z2079⟩,⟨Z2821,(R Z5863 u124 124),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z449 65),Z4298,(R Z7571 u88 88),(R u65 Z449 65)⟩,⟨(R u96 (R u92 Z1440 92) 96),(R Z5009 u124 124),(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨(R u107 Z2238 107),Z5424,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3009 43),(R Z6404 u88 88),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4682 u124 124),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1772,(R Z5110 u78 78),Z1772,Z1772⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5566,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3395,(R Z6852 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z149,Z3710,(R (R (R Z7179 u16 16) u80 80) u94 94),Z149⟩,⟨Z1094,Z4826,Z1094,Z1094⟩,⟨Z1991,Z5229,Z1991,Z1991⟩,⟨Z2681,Z5739,Z2681,Z2681⟩⟩,⟨⟨Z328,Z4016,(R (R Z7386 u16 16) u80 80),Z328⟩,⟨Z1224,Z4938,Z1224,Z1224⟩,⟨Z2095,Z5341,Z2095,Z2095⟩,⟨(R u64 Z2842 64),Z6016,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z505,Z4449,(R (R Z7655 u88 88) u94 94),Z505⟩,⟨(R u95 Z1506 95),Z5047,(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u107 Z2270 107),(R Z5461 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3143 109),(R Z6590 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4738,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1833,(R Z5130 u78 78),Z1833,Z1833⟩,⟨(R u113 Z2508 113),Z5594,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,(R (R Z6925 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R Z6980 u88 88),(R u65 Z27 65)⟩,⟨Z959,(R Z4764 u78 78),Z959,Z959⟩,⟨Z1880,(R (R Z5162 u78 78) u124 124),Z1880,Z1880⟩,⟨(R u49 Z2529 49),(R Z5635 u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z191,Z3765,(R Z7263 u94 94),Z191⟩,⟨Z1114,Z4870,Z1114,Z1114⟩,⟨Z2044,Z5263,Z2044,Z2044⟩,⟨Z2757,Z5806,Z2757,Z2757⟩⟩,⟨⟨Z356,(R Z4138 u78 78),(R Z7429 u88 88),Z356⟩,⟨Z1325,Z4970,Z1325,Z1325⟩,⟨Z2201,Z5367,Z2201,Z2201⟩,⟨(R Z2887 u128 128),(R (R (R Z6247 u16 16) u80 80) u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4536,(R Z7780 u94 94),(R Z587 u16 16)⟩,⟨(R u96 (R u95 Z1603 95) 96),(R Z5074 u78 78),(R u96 (R u95 Z1603 95) 96),(R u96 (R u95 Z1603 95) 96)⟩,⟨(R u109 Z2319 109),Z5510,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3258 u128 128),(R (R Z6766 u16 16) u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R (R (R Z7059 u16 16) u80 80) u94 94),(R u1 Z45 1)⟩,⟨Z1005,Z4785,Z1005,Z1005⟩,⟨(R u109 Z1930 109),(R Z5182 u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2588 49),(R Z5677 u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R (R Z7316 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1154,(R Z4895 u124 124),Z1154,Z1154⟩,⟨Z2061,Z5302,Z2061,Z2061⟩,⟨Z2801,(R Z5840 u124 124),Z2801,Z2801⟩⟩,⟨⟨Z392,Z4224,(R Z7507 u88 88),Z392⟩,⟨(R (R Z1382 u28 28) u31 31),Z4994,(R (R Z1382 u28 28) u31 31),(R (R Z1382 u28 28) u31 31)⟩,⟨(R u43 Z2225 43),Z5403,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2962,Z6332,Z2962,Z2962⟩⟩,⟨⟨(R u45 Z634 45),(R Z4640 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5095 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2338 45),Z5534,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3328,Z6800,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3656,(R Z7138 u94 94),(R u65 Z115 65)⟩,⟨Z1063,Z4812,Z1063,Z1063⟩,⟨Z1973,Z5204,Z1973,Z1973⟩,⟨Z2650,Z5704,Z2650,Z2650⟩⟩,⟨⟨(R Z295 u78 78),Z3881,(R (R Z7351 u16 16) u80 80),(R Z295 u78 78)⟩,⟨(R u95 Z1194 95),(R (R Z4918 u78 78) u124 124),(R u95 Z1194 95),(R u95 Z1194 95)⟩,⟨Z2083,Z5326,Z2083,Z2083⟩,⟨Z2828,Z5956,Z2828,Z2828⟩⟩,⟨⟨Z466,Z4352,(R Z7576 u88 88),Z466⟩,⟨(R u96 (R u92 Z1451 92) 96),(R Z5026 u124 124),(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨Z2242,(R Z5428 u124 124),Z2242,Z2242⟩,⟨(R u107 Z3041 107),(R Z6476 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R (R Z748 u16 16) u31 31),Z4696,(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1779,(R Z5115 u78 78),Z1779,Z1779⟩,⟨Z2472,Z5573,Z2472,Z2472⟩,⟨Z3432,(R Z6892 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z160,Z3716,(R (R Z7186 u16 16) u80 80),Z160⟩,⟨Z1098,Z4831,Z1098,Z1098⟩,⟨Z1995,Z5238,Z1995,Z1995⟩,⟨(R u113 Z2708 113),(R Z5744 u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z332,Z4036,(R (R Z7392 u16 16) u80 80),Z332⟩,⟨Z1255,Z4943,Z1255,Z1255⟩,⟨Z2099,Z5346,Z2099,Z2099⟩,⟨Z2846,(R (R Z6040 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R Z510 u78 78),(R Z4457 u124 124),(R Z7668 u88 88),(R Z510 u78 78)⟩,⟨(R Z1517 u94 94),Z5053,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2277 107),Z5480,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3151 109),Z6647,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z906,Z4745,Z906,Z906⟩,⟨Z1843,(R Z5134 u78 78),Z1843,Z1843⟩,⟨(R u113 Z2512 113),Z5603,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R (R Z6930 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3493,Z6942,(R u1 Z7 1)⟩,⟨Z927,(R Z4751 u78 78),Z927,Z927⟩,⟨Z1856,(R Z5141 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2517 113),Z5620,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z176,Z3724,(R Z7206 u94 94),Z176⟩,⟨Z1103,Z4837,Z1103,Z1103⟩,⟨Z2018,(R Z5244 u124 124),Z2018,Z2018⟩,⟨(R u113 Z2719 113),Z5789,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z341,Z4088,Z7406,Z341⟩,⟨Z1304,Z4948,Z1304,Z1304⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5352,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,Z6117,Z2853,Z2853⟩⟩,⟨⟨(R u43 Z531 43),Z4488,(R Z7682 u88 88),(R u43 Z531 43)⟩,⟨(R u62 Z1528 62),(R Z5061 u78 78),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2306 45),(R Z5491 u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 (R u62 Z3169 62) 64),(R (R Z6715 u16 16) u80 80),(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R Z7005 u94 94),(R u65 Z32 65)⟩,⟨Z986,Z4771,Z986,Z986⟩,⟨Z1885,(R Z5168 u78 78),Z1885,Z1885⟩,⟨(R u113 Z2552 113),Z5642,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3795,(R (R Z7294 u16 16) u80 80),(R u1 Z200 1)⟩,⟨Z1131,Z4876,Z1131,Z1131⟩,⟨Z2050,Z5281,Z2050,Z2050⟩,⟨Z2773,Z5823,Z2773,Z2773⟩⟩,⟨⟨Z365,(R Z4166 u78 78),(R Z7454 u94 94),Z365⟩,⟨(R u92 Z1335 92),Z4979,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2206,Z5382,Z2206,Z2206⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z6265 u16 16) u80 80),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z593,Z4592,(R Z7787 u94 94),Z593⟩,⟨(R u96 (R u95 Z1608 95) 96),(R Z5080 u78 78),(R u96 (R u95 Z1608 95) 96),(R u96 (R u95 Z1608 95) 96)⟩,⟨(R u109 Z2326 109),Z5516,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3270 64),(R (R Z6773 u16 16) u80 80),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R (R Z7065 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z1019,Z4794,Z1019,Z1019⟩,⟨Z1950,(R Z5189 u78 78),Z1950,Z1950⟩,⟨(R u113 Z2612 113),Z5687,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,Z3861,(R (R Z7326 u16 16) u80 80),Z263⟩,⟨Z1164,(R Z4904 u78 78),Z1164,Z1164⟩,⟨Z2066,Z5309,Z2066,Z2066⟩,⟨Z2810,(R Z5851 u124 124),Z2810,Z2810⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4240,(R Z7533 u94 94),(R (R Z405 u80 80) u88 88)⟩,⟨(R u92 Z1389 92),Z5001,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2230 107),(R Z5409 u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6360,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4662 u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1753,(R Z5102 u78 78),Z1753,Z1753⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z5556 u124 124),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3357,(R Z6822 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3682,(R Z7143 u94 94),(R u65 Z126 65)⟩,⟨Z1077,Z4818,Z1077,Z1077⟩,⟨Z1983,Z5216,Z1983,Z1983⟩,⟨Z2667,Z5724,Z2667,Z2667⟩⟩,⟨⟨Z300,Z3886,(R (R (R Z7367 u16 16) u80 80) u94 94),Z300⟩,⟨Z1207,Z4929,Z1207,Z1207⟩,⟨Z2088,Z5332,Z2088,Z2088⟩,⟨Z2835,Z5976,Z2835,Z2835⟩⟩,⟨⟨Z477,Z4404,(R Z7601 u94 94),Z477⟩,⟨Z1472,Z5036,Z1472,Z1472⟩,⟨(R u43 Z2247 43),Z5439,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3069 64),(R Z6574 u94 94),(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4712 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1789 43),(R Z5121 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2486 u80 80) u128 128),Z5580,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3439,Z6913,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z6962 u94 94),(R u65 Z20 65)⟩,⟨Z932,(R Z4756 u78 78),Z932,Z932⟩,⟨Z1863,(R (R Z5145 u78 78) u124 124),Z1863,Z1863⟩,⟨(R u113 Z2521 113),Z5627,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z182,Z3739,(R Z7233 u88 88),Z182⟩,⟨Z1107,Z4848,Z1107,Z1107⟩,⟨Z2026,Z5253,Z2026,Z2026⟩,⟨Z2731,Z5795,Z2731,Z2731⟩⟩,⟨⟨Z348,Z4104,Z7417,Z348⟩,⟨Z1312,Z4957,Z1312,Z1312⟩,⟨Z2155,Z5357,Z2155,Z2155⟩,⟨(R u64 Z2858 64),(R Z6136 u94 94),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4502 u124 124),(R Z7703 u94 94),(R u107 Z548 107)⟩,⟨(R u62 Z1538 62),(R Z5066 u78 78),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u45 Z2311 45),Z5499,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u62 Z3183 62),Z6734,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3569,Z7027,(R u1 Z37 1)⟩,⟨Z992,Z4776,Z992,Z992⟩,⟨Z1889,(R Z5173 u78 78),Z1889,Z1889⟩,⟨(R u113 Z2556 113),(R Z5647 u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3811,(R (R Z7301 u16 16) u80 80),(R u65 Z225 65)⟩,⟨(R Z1144 u88 88),Z4882,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2054,Z5287,Z2054,Z2054⟩,⟨Z2783,(R Z5829 u124 124),Z2783,Z2783⟩⟩,⟨⟨(R Z375 u16 16),(R Z4176 u78 78),(R Z7458 u94 94),(R Z375 u16 16)⟩,⟨(R u92 Z1347 92),Z4985,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u43 Z2214 43),Z5391,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2928 113),Z6296,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u92 Z611 92),Z4608,(R Z7792 u94 94),(R u92 Z611 92)⟩,⟨(R u95 Z1612 95),(R (R Z5085 u78 78) u124 124),(R u95 Z1612 95),(R u95 Z1612 95)⟩,⟨(R u45 Z2331 45),Z5521,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6779,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R Z7086 u94 94),(R u65 Z70 65)⟩,⟨(R u92 Z1029 92),Z4799,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1962,Z5195,Z1962,Z1962⟩,⟨Z2626,Z5694,Z2626,Z2626⟩⟩,⟨⟨Z276,Z3868,(R (R (R Z7336 u16 16) u80 80) u88 88),Z276⟩,⟨Z1187,(R Z4910 u78 78),Z1187,Z1187⟩,⟨Z2076,Z5316,Z2076,Z2076⟩,⟨Z2818,(R Z5857 u124 124),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z437 65),Z4256,(R Z7537 u94 94),(R u65 Z437 65)⟩,⟨(R u95 Z1398 95),Z5006,(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨(R u107 Z2235 107),(R Z5416 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z2998 u124 124) u126 126),Z6384,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z694 u16 16),Z4676,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1768,(R Z5107 u78 78),Z1768,Z1768⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5562,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3375,(R Z6849 u94 94),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3688,(R (R Z7174 u16 16) u80 80),Z139⟩,⟨Z1090,Z4822,Z1090,Z1090⟩,⟨Z1988,Z5221,Z1988,Z1988⟩,⟨(R Z2678 u124 124),(R Z5735 u124 124),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z314,Z3996,(R (R Z7379 u16 16) u80 80),Z314⟩,⟨Z1217,(R Z4934 u124 124),Z1217,Z1217⟩,⟨Z2092,(R Z5337 u124 124),Z2092,Z2092⟩,⟨Z2839,(R Z5994 u94 94),Z2839,Z2839⟩⟩,⟨⟨Z489,Z4440,(R (R Z7634 u88 88) u94 94),Z489⟩,⟨(R u95 Z1503 95),Z5043,(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u43 Z2251 43),Z5449,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z6584 u94 94),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4734,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),(R Z5126 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2505 49),Z5587,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,(R (R (R Z6920 u16 16) u80 80) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R Z6975 u88 88),(R u65 Z24 65)⟩,⟨Z941,(R Z4761 u78 78),Z941,Z941⟩,⟨Z1875,(R Z5159 u78 78),Z1875,Z1875⟩,⟨(R u49 Z2525 49),Z5632,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z188,Z3760,(R Z7258 u94 94),Z188⟩,⟨Z1111,Z4858,Z1111,Z1111⟩,⟨Z2038,Z5259,Z2038,Z2038⟩,⟨Z2750,Z5802,Z2750,Z2750⟩⟩,⟨⟨Z352,Z4119,(R (R Z7425 u88 88) u94 94),Z352⟩,⟨Z1316,Z4965,Z1316,Z1316⟩,⟨Z2178,Z5364,Z2178,Z2178⟩,⟨Z2869,(R (R Z6236 u16 16) u80 80),Z2869,Z2869⟩⟩,⟨⟨Z559,Z4528,(R Z7777 u94 94),Z559⟩,⟨(R u96 (R u95 Z1600 95) 96),(R (R Z5070 u78 78) u124 124),(R u96 (R u95 Z1600 95) 96),(R u96 (R u95 Z1600 95) 96)⟩,⟨(R u109 Z2315 109),Z5505,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u95 Z3250 95),(R Z6755 u94 94),(R u95 Z3250 95),(R u95 Z3250 95)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R (R Z7054 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z999,(R Z4781 u124 124),Z999,Z999⟩,⟨(R u109 Z1918 109),(R Z5178 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2575,Z5659,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3820,(R (R (R Z7308 u16 16) u80 80) u88 88),(R u65 Z232 65)⟩,⟨Z1149,(R Z4891 u124 124),Z1149,Z1149⟩,⟨Z2058,Z5298,Z2058,Z2058⟩,⟨Z2787,(R Z5836 u124 124),Z2787,Z2787⟩⟩,⟨⟨Z380,Z4204,(R Z7492 u94 94),Z380⟩,⟨(R Z1358 u94 94),Z4990,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2219 43),Z5396,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2956,Z6308,Z2956,Z2956⟩⟩,⟨⟨(R u45 Z628 45),Z4632,Z7844,(R u45 Z628 45)⟩,⟨(R u95 Z1617 95),(R Z5090 u78 78),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z5529 u124 124),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3323,Z6789,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3652,(R (R Z7109 u88 88) u94 94),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),Z4808,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1968,Z5201,Z1968,Z1968⟩,⟨Z2646,(R Z5699 u124 124),Z2646,Z2646⟩⟩,⟨⟨Z289,Z3876,(R (R (R Z7340 u16 16) u80 80) u88 88),Z289⟩,⟨(R u95 Z1191 95),(R Z4915 u78 78),(R u95 Z1191 95),(R u95 Z1191 95)⟩,⟨Z2080,Z5322,Z2080,Z2080⟩,⟨Z2822,Z5865,Z2822,Z2822⟩⟩,⟨⟨Z455,(R Z4302 u124 124),(R Z7572 u88 88),Z455⟩,⟨(R u96 (R u92 Z1444 92) 96),Z5011,(R u96 (R u92 Z1444 92) 96),(R u96 (R u92 Z1444 92) 96)⟩,⟨(R u107 Z2239 107),Z5425,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3015 43),(R Z6416 u94 94),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z724,(R Z4683 u124 124),Z724,Z724⟩,⟨Z1774,(R Z5111 u78 78),Z1774,Z1774⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5569 u124 124),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3397,(R Z6853 u94 94),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z152,Z3712,(R (R Z7181 u16 16) u80 80),Z152⟩,⟨Z1095,Z4827,Z1095,Z1095⟩,⟨Z1992,Z5230,Z1992,Z1992⟩,⟨(R u49 Z2682 49),(R Z5740 u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z329,Z4020,(R (R Z7388 u16 16) u80 80),Z329⟩,⟨(R Z1226 u32 32),Z4939,(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2096,Z5343,Z2096,Z2096⟩,⟨Z2843,Z6024,Z2843,Z2843⟩⟩,⟨⟨(R Z506 u78 78),Z4450,(R (R Z7656 u88 88) u94 94),(R Z506 u78 78)⟩,⟨(R u95 Z1507 95),(R Z5048 u124 124),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u107 Z2272 107),Z5475,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3145 109),(R Z6592 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z883,Z4739,Z883,Z883⟩,⟨Z1837,(R Z5131 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2509 113),(R Z5595 u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,(R (R Z6926 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3525,Z6990,(R u65 Z28 65)⟩,⟨Z981,(R (R Z4765 u78 78) u124 124),Z981,Z981⟩,⟨Z1881,(R Z5164 u78 78),Z1881,Z1881⟩,⟨(R u49 Z2532 49),Z5637,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z192,Z3767,Z7272,Z192⟩,⟨Z1115,Z4871,Z1115,Z1115⟩,⟨Z2046,Z5264,Z2046,Z2046⟩,⟨Z2763,(R Z5811 u124 124),Z2763,Z2763⟩⟩,⟨⟨Z357,(R Z4148 u78 78),(R Z7430 u88 88),Z357⟩,⟨Z1326,Z4973,Z1326,Z1326⟩,⟨Z2202,Z5368,Z2202,Z2202⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R (R Z6248 u16 16) u80 80) u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4540,(R Z7782 u94 94),(R (R Z588 u16 16) u28 28)⟩,⟨(R u96 (R u95 Z1604 95) 96),(R Z5075 u78 78),(R u96 (R u95 Z1604 95) 96),(R u96 (R u95 Z1604 95) 96)⟩,⟨(R u109 Z2320 109),Z5512,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R (R Z6767 u16 16) u80 80) u88 88),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R (R Z7061 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z1008,Z4786,Z1008,Z1008⟩,⟨(R u109 Z1931 109),(R Z5183 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2602 113),Z5681,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z244,Z3854,(R (R Z7317 u16 16) u80 80),Z244⟩,⟨Z1155,Z4897,Z1155,Z1155⟩,⟨Z2062,Z5303,Z2062,Z2062⟩,⟨Z2804,Z5842,Z2804,Z2804⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4228,(R Z7510 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1383 u28 28) u31 31),Z4996,(R (R Z1383 u28 28) u31 31),(R (R Z1383 u28 28) u31 31)⟩,⟨(R u107 Z2226 107),Z5404,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z2965 62),Z6336,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R u109 Z659 109),Z4648,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5096 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5536,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3337,Z6801,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3671,(R Z7139 u94 94),(R u65 Z116 65)⟩,⟨Z1065,Z4813,Z1065,Z1065⟩,⟨Z1976,(R Z5205 u124 124),Z1976,Z1976⟩,⟨Z2651,(R Z5706 u124 124),Z2651,Z2651⟩⟩,⟨⟨Z296,Z3882,(R (R (R Z7363 u16 16) u80 80) u94 94),Z296⟩,⟨(R Z1197 u88 88),(R Z4920 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2084,Z5327,Z2084,Z2084⟩,⟨Z2830,Z5964,Z2830,Z2830⟩⟩,⟨⟨Z470,Z4356,(R Z7579 u94 94),Z470⟩,⟨(R u96 (R u92 Z1456 92) 96),Z5028,(R u96 (R u92 Z1456 92) 96),(R u96 (R u92 Z1456 92) 96)⟩,⟨(R u43 Z2243 43),Z5430,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3042 107),(R Z6480 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z4698 u124 124),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1780,(R Z5116 u78 78),Z1780,Z1780⟩,⟨(R Z2482 u128 128),(R Z5574 u124 124),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3433,(R (R Z6901 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z161,Z3718,(R Z7190 u88 88),Z161⟩,⟨Z1099,Z4832,Z1099,Z1099⟩,⟨Z1996,Z5239,Z1996,Z1996⟩,⟨(R u113 Z2712 113),Z5746,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z333,(R Z4040 u124 124),Z7398,Z333⟩,⟨Z1279,Z4944,Z1279,Z1279⟩,⟨Z2100,Z5347,Z2100,Z2100⟩,⟨Z2847,Z6042,Z2847,Z2847⟩⟩,⟨⟨(R Z511 u78 78),(R Z4458 u124 124),(R Z7669 u88 88),(R Z511 u78 78)⟩,⟨Z1524,(R Z5055 u124 124),Z1524,Z1524⟩,⟨(R u45 Z2297 45),Z5484,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3153 u126 126),Z6656,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z907,Z4746,Z907,Z907⟩,⟨Z1844,(R (R Z5135 u78 78) u124 124),Z1844,Z1844⟩,⟨(R u113 Z2513 113),Z5604,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,Z6933,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3495,Z6944,(R u1 Z8 1)⟩,⟨Z928,(R Z4752 u78 78),Z928,Z928⟩,⟨Z1858,(R Z5142 u78 78),Z1858,Z1858⟩,⟨(R u113 Z2518 113),Z5621,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z177,Z3733,(R Z7215 u88 88),Z177⟩,⟨Z1104,Z4838,Z1104,Z1104⟩,⟨Z2020,Z5246,Z2020,Z2020⟩,⟨(R u113 Z2720 113),Z5791,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z344,Z4092,Z7409,Z344⟩,⟨Z1305,(R Z4949 u124 124),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5354,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2854 64),(R Z6121 u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4494,(R Z7683 u88 88),(R u107 Z542 107)⟩,⟨(R u62 Z1529 62),(R Z5062 u78 78),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u45 Z2308 45),Z5495,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 (R u62 Z3171 62) 64),(R Z6722 u94 94),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3551,(R Z7006 u94 94),(R u65 Z34 65)⟩,⟨Z988,Z4772,Z988,Z988⟩,⟨Z1886,(R (R Z5169 u78 78) u124 124),Z1886,Z1886⟩,⟨(R u113 Z2553 113),Z5643,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3799,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u1 Z206 1)⟩,⟨Z1140,Z4878,Z1140,Z1140⟩,⟨Z2051,(R Z5282 u124 124),Z2051,Z2051⟩,⟨Z2776,(R Z5825 u124 124),Z2776,Z2776⟩⟩,⟨⟨Z366,(R Z4168 u78 78),(R Z7455 u94 94),Z366⟩,⟨(R u92 Z1336 92),Z4980,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u43 Z2210 43),Z5384,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2893,(R (R Z6267 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u92 Z594 92),Z4596,(R Z7788 u94 94),(R u92 Z594 92)⟩,⟨(R u95 Z1609 95),(R Z5081 u78 78),(R u95 Z1609 95),(R u95 Z1609 95)⟩,⟨(R u109 Z2328 109),Z5517,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3272 64),(R (R Z6774 u16 16) u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3620,(R (R Z7066 u16 16) u80 80),(R u65 Z67 65)⟩,⟨(R u92 Z1023 92),Z4795,(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1955,(R (R Z5191 u78 78) u124 124),Z1955,Z1955⟩,⟨(R u113 Z2614 113),Z5688,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,Z3862,(R (R Z7328 u16 16) u80 80),Z267⟩,⟨Z1167,(R Z4905 u78 78),Z1167,Z1167⟩,⟨Z2067,(R Z5311 u124 124),Z2067,Z2067⟩,⟨Z2815,Z5853,Z2815,Z2815⟩⟩,⟨⟨Z406,(R Z4242 u124 124),(R Z7534 u94 94),Z406⟩,⟨(R u95 (R u92 Z1391 92) 95),Z5003,(R u95 (R u92 Z1391 92) 95),(R u95 (R u92 Z1391 92) 95)⟩,⟨(R u107 Z2232 107),Z5411,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6366 u94 94),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z688,(R Z4664 u124 124),Z688,Z688⟩,⟨Z1754,(R Z5103 u78 78),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5558,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3359,(R Z6824 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3683,Z7160,(R u65 Z127 65)⟩,⟨Z1083,Z4819,Z1083,Z1083⟩,⟨Z1984,Z5217,Z1984,Z1984⟩,⟨Z2673,Z5727,Z2673,Z2673⟩⟩,⟨⟨Z308,Z3976,(R (R (R Z7368 u16 16) u80 80) u94 94),Z308⟩,⟨Z1208,Z4931,Z1208,Z1208⟩,⟨Z2089,Z5333,Z2089,Z2089⟩,⟨Z2836,Z5980,Z2836,Z2836⟩⟩,⟨⟨Z478,(R Z4410 u124 124),(R Z7602 u94 94),Z478⟩,⟨Z1473,(R Z5039 u124 124),Z1473,Z1473⟩,⟨(R u43 Z2248 43),(R Z5440 u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3076 u28 28),(R Z6577 u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4725 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1807,(R Z5122 u78 78),Z1807,Z1807⟩,⟨(R u49 Z2490 49),(R Z5581 u124 124),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3451,(R (R Z6917 u16 16) u80 80),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3501,Z6964,(R u65 Z21 65)⟩,⟨Z933,(R Z4757 u78 78),Z933,Z933⟩,⟨Z1869,(R Z5147 u78 78),Z1869,Z1869⟩,⟨Z2522,Z5628,Z2522,Z2522⟩⟩,⟨⟨Z184,Z3756,(R Z7234 u88 88),Z184⟩,⟨Z1108,Z4853,Z1108,Z1108⟩,⟨Z2028,Z5254,Z2028,Z2028⟩,⟨Z2734,Z5796,Z2734,Z2734⟩⟩,⟨⟨Z349,Z4108,Z7418,Z349⟩,⟨Z1313,Z4958,Z1313,Z1313⟩,⟨Z2175,Z5358,Z2175,Z2175⟩,⟨Z2859,(R (R Z6169 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z551 107),(R Z4504 u124 124),Z7716,(R u107 Z551 107)⟩,⟨(R u62 Z1539 62),(R Z5067 u78 78),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u45 Z2312 45),(R Z5500 u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,(R Z6739 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,Z7032,(R u1 Z38 1)⟩,⟨Z993,Z4777,Z993,Z993⟩,⟨Z1890,(R Z5174 u78 78),Z1890,Z1890⟩,⟨(R u113 Z2557 113),Z5649,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3813,(R (R Z7302 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z4885,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2055,(R Z5289 u124 124),Z2055,Z2055⟩,⟨(R Z2784 u126 126),Z5831,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4178 u78 78) u124 124),(R Z7459 u94 94),(R Z377 u16 16)⟩,⟨(R u92 Z1348 92),Z4986,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u43 Z2216 43),Z5392,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2942,Z6300,Z2942,Z2942⟩⟩,⟨⟨(R Z613 u80 80),(R Z4612 u124 124),(R Z7794 u94 94),(R Z613 u80 80)⟩,⟨(R u95 Z1613 95),(R Z5087 u78 78),(R u95 Z1613 95),(R u95 Z1613 95)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5526,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u64 Z3281 64),(R Z6781 u88 88),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,Z7090,(R u65 Z71 65)⟩,⟨(R u92 Z1030 92),Z4801,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1964,Z5196,Z1964,Z1964⟩,⟨Z2628,(R Z5695 u124 124),Z2628,Z2628⟩⟩,⟨⟨Z277,Z3873,(R (R (R Z7337 u16 16) u80 80) u88 88),Z277⟩,⟨(R u95 Z1188 95),(R Z4912 u78 78),(R u95 Z1188 95),(R u95 Z1188 95)⟩,⟨Z2077,Z5318,Z2077,Z2077⟩,⟨Z2819,Z5859,Z2819,Z2819⟩⟩,⟨⟨(R u65 Z440 65),Z4294,Z7555,(R u65 Z440 65)⟩,⟨(R u95 Z1399 95),Z5007,(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨(R u107 Z2236 107),Z5422,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2999,Z6388,Z2999,Z2999⟩⟩,⟨⟨(R Z695 u16 16),Z4680,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1769,(R Z5108 u78 78),Z1769,Z1769⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5563 u124 124),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3392,(R Z6850 u94 94),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z141,Z3707,(R (R (R Z7176 u16 16) u80 80) u88 88),Z141⟩,⟨Z1091,(R Z4823 u124 124),Z1091,Z1091⟩,⟨Z1989,Z5222,Z1989,Z1989⟩,⟨(R Z2679 u124 124),Z5737,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z317,Z4004,(R (R Z7381 u16 16) u80 80),Z317⟩,⟨Z1220,Z4936,Z1220,Z1220⟩,⟨Z2093,Z5339,Z2093,Z2093⟩,⟨Z2840,(R Z5996 u94 94),Z2840,Z2840⟩⟩,⟨⟨Z500,Z4444,(R (R Z7653 u88 88) u94 94),Z500⟩,⟨(R u95 Z1504 95),(R Z5044 u124 124),(R u95 Z1504 95),(R u95 Z1504 95)⟩,⟨(R u43 Z2252 43),(R Z5451 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u45 Z3117 45),(R Z6586 u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4735,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1827 107),(R Z5127 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2506 113),Z5592,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,(R (R Z6921 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R Z6977 u88 88),(R u65 Z25 65)⟩,⟨Z953,(R Z4762 u78 78),Z953,Z953⟩,⟨Z1876,(R Z5160 u78 78),Z1876,Z1876⟩,⟨(R u49 Z2526 49),Z5633,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z189,Z3763,(R Z7259 u94 94),Z189⟩,⟨Z1112,Z4868,Z1112,Z1112⟩,⟨Z2041,Z5261,Z2041,Z2041⟩,⟨(R u62 Z2751 62),Z5803,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z353,Z4120,(R Z7427 u88 88),Z353⟩,⟨Z1317,Z4966,Z1317,Z1317⟩,⟨Z2193,Z5365,Z2193,Z2193⟩,⟨Z2872,(R (R Z6240 u16 16) u80 80),Z2872,Z2872⟩⟩,⟨⟨Z565,Z4532,(R Z7778 u94 94),Z565⟩,⟨(R u96 (R u95 Z1601 95) 96),(R Z5072 u78 78),(R u96 (R u95 Z1601 95) 96),(R u96 (R u95 Z1601 95) 96)⟩,⟨(R u109 Z2316 109),(R Z5507 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u95 Z3252 95),(R (R Z6764 u16 16) u80 80),(R u95 Z3252 95),(R u95 Z3252 95)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3578,(R (R Z7055 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z1001,Z4783,Z1001,Z1001⟩,⟨(R u109 Z1924 109),(R Z5179 u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2576 49),(R Z5660 u124 124),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R (R (R Z7311 u16 16) u80 80) u94 94),(R u65 Z233 65)⟩,⟨Z1151,Z4893,Z1151,Z1151⟩,⟨Z2059,Z5299,Z2059,Z2059⟩,⟨Z2795,Z5838,Z2795,Z2795⟩⟩,⟨⟨Z383,Z4212,(R (R Z7503 u88 88) u94 94),Z383⟩,⟨Z1360,Z4991,Z1360,Z1360⟩,⟨(R u43 Z2223 43),Z5397,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 Z2958 62),(R Z6314 u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u45 Z631 45),Z4636,Z7846,(R u45 Z631 45)⟩,⟨(R u95 Z1624 95),(R Z5093 u78 78),(R u95 Z1624 95),(R u95 Z1624 95)⟩,⟨(R u45 Z2336 45),Z5531,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3325,(R Z6794 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3653,(R Z7116 u88 88),(R u1 Z92 1)⟩,⟨Z1042,Z4809,Z1042,Z1042⟩,⟨Z1969,Z5202,Z1969,Z1969⟩,⟨Z2647,Z5701,Z2647,Z2647⟩⟩,⟨⟨Z292,Z3878,(R (R (R Z7341 u16 16) u80 80) u88 88),Z292⟩,⟨(R u95 Z1192 95),(R Z4916 u78 78),(R u95 Z1192 95),(R u95 Z1192 95)⟩,⟨Z2081,Z5323,Z2081,Z2081⟩,⟨Z2823,(R Z5867 u124 124),Z2823,Z2823⟩⟩,⟨⟨Z459,(R Z4304 u124 124),(R Z7573 u88 88),Z459⟩,⟨(R u96 (R u92 Z1445 92) 96),Z5023,(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u107 Z2240 107),Z5426,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3018 43),(R (R Z6458 u88 88) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4684 u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1775,(R (R Z5112 u78 78) u124 124),Z1775,Z1775⟩,⟨Z2435,Z5571,Z2435,Z2435⟩,⟨Z3412,(R Z6854 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3713,(R (R Z7182 u16 16) u80 80),Z158⟩,⟨Z1096,Z4829,Z1096,Z1096⟩,⟨Z1993,(R Z5232 u124 124),Z1993,Z1993⟩,⟨(R u49 Z2688 49),Z5742,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z330,Z4024,(R (R Z7389 u16 16) u80 80),Z330⟩,⟨(R Z1227 u32 32),Z4940,(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2097,Z5344,Z2097,Z2097⟩,⟨Z2844,Z6029,Z2844,Z2844⟩⟩,⟨⟨(R Z507 u78 78),Z4451,(R (R Z7657 u88 88) u94 94),(R Z507 u78 78)⟩,⟨Z1509,Z5050,Z1509,Z1509⟩,⟨(R u107 Z2273 107),Z5477,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3147 109),(R Z6594 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z894,Z4740,Z894,Z894⟩,⟨Z1838,(R Z5132 u78 78),Z1838,Z1838⟩,⟨(R u113 Z2510 113),Z5600,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,(R (R Z6927 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3533,(R Z7002 u94 94),(R u65 Z29 65)⟩,⟨Z983,(R Z4767 u78 78),Z983,Z983⟩,⟨Z1882,(R Z5165 u78 78),Z1882,Z1882⟩,⟨(R u113 Z2549 113),Z5638,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z193,Z3774,Z7276,Z193⟩,⟨Z1119,Z4872,Z1119,Z1119⟩,⟨Z2047,(R Z5265 u124 124),Z2047,Z2047⟩,⟨Z2764,Z5813,Z2764,Z2764⟩⟩,⟨⟨Z359,(R Z4156 u78 78),(R Z7432 u88 88),Z359⟩,⟨Z1327,Z4975,Z1327,Z1327⟩,⟨Z2203,Z5369,Z2203,Z2203⟩,⟨(R Z2889 u88 88),(R (R (R Z6257 u16 16) u80 80) u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4542 u124 124),(R Z7783 u94 94),(R Z589 u28 28)⟩,⟨(R u96 (R u95 Z1605 95) 96),(R Z5076 u78 78),(R u96 (R u95 Z1605 95) 96),(R u96 (R u95 Z1605 95) 96)⟩,⟨(R u109 Z2321 109),Z5513,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z6768 u16 16) u80 80),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R (R Z7062 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z1014 u28 28),Z4787,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1939,(R (R Z5184 u78 78) u124 124),Z1939,Z1939⟩,⟨(R u113 Z2603 113),Z5682,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z247,Z3858,(R (R Z7318 u16 16) u80 80),Z247⟩,⟨Z1158,(R Z4898 u124 124),Z1158,Z1158⟩,⟨Z2063,(R Z5304 u124 124),Z2063,Z2063⟩,⟨Z2807,(R Z5844 u124 124),Z2807,Z2807⟩⟩,⟨⟨(R Z402 u88 88),Z4232,(R Z7513 u94 94),(R Z402 u88 88)⟩,⟨(R (R Z1385 u28 28) u31 31),Z4997,(R (R Z1385 u28 28) u31 31),(R (R Z1385 u28 28) u31 31)⟩,⟨(R u107 Z2227 107),(R Z5405 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2982,Z6344,Z2982,Z2982⟩⟩,⟨⟨(R u109 Z660 109),Z4652,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5097 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 Z2356 109),Z5537,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3339,Z6804,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3672,(R Z7140 u94 94),(R u65 Z117 65)⟩,⟨Z1070,Z4814,Z1070,Z1070⟩,⟨Z1979,Z5207,Z1979,Z1979⟩,⟨Z2660,Z5719,Z2660,Z2660⟩⟩,⟨⟨(R Z297 u78 78),Z3883,(R (R (R Z7364 u16 16) u80 80) u94 94),(R Z297 u78 78)⟩,⟨Z1202,Z4921,Z1202,Z1202⟩,⟨Z2085,Z5328,Z2085,Z2085⟩,⟨Z2831,(R (R Z5965 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z471,(R Z4360 u124 124),(R Z7598 u94 94),Z471⟩,⟨(R (R u92 Z1463 92) u124 124),Z5032,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨(R u43 Z2244 43),Z5434,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3044 107),(R Z6488 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u95 Z764 95),(R Z4700 u124 124),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1781,(R Z5118 u78 78),Z1781,Z1781⟩,⟨(R Z2483 u80 80),Z5576,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3434,Z6904,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z162,Z3719,Z7191,Z162⟩,⟨Z1100,Z4833,Z1100,Z1100⟩,⟨Z2000,Z5241,Z2000,Z2000⟩,⟨(R u113 Z2713 113),(R Z5747 u124 124),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z334,Z4048,(R Z7399 u88 88),Z334⟩,⟨Z1287,Z4945,Z1287,Z1287⟩,⟨Z2101,Z5348,Z2101,Z2101⟩,⟨(R u64 Z2849 64),Z6048,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z512,(R Z4459 u124 124),(R Z7671 u88 88),Z512⟩,⟨Z1525,(R Z5057 u78 78),Z1525,Z1525⟩,⟨(R u45 Z2299 45),(R Z5485 u124 124),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 (R u62 Z3160 62) 64),Z6665,(R u64 (R u62 Z3160 62) 64),(R u64 (R u62 Z3160 62) 64)⟩⟩,⟨⟨Z920,Z4747,Z920,Z920⟩,⟨Z1849,(R Z5137 u78 78),Z1849,Z1849⟩,⟨(R u113 Z2514 113),(R Z5605 u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,(R Z6934 u88 88),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31579 ok31579)
