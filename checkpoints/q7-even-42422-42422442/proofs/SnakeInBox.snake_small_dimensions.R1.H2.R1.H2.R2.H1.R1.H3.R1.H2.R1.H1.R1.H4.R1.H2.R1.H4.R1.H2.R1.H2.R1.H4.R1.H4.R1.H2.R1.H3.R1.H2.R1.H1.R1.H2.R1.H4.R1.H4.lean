import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s40289 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 8559928838321111941132) (lf 57349)) (node (lf 90068884532266470469812234) (lf 711652306961285144) (lf 7231970443788607258660) (lf 90068884532266470469812234)) (node (lf 51132458639373) (lf 112155286667304) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943819) (lf 9371954912317672259668) (lf 16040943819) (lf 16040943819))) (node (node (lf 109961364447366) (lf 1008913529116033048) (lf 7231970430594467725324) (lf 109961364447366)) (node (lf 33538661720085) (lf 9150422813661565763608) (lf 855787287454646328) (lf 33538661720085)) (node (lf 1744981) (lf 819754091852234796) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 950350790772703252) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108257235077) (lf 113262784528424) (lf 9002947934765865107470) (lf 117108257235077)) (node (lf 94905178115550791936065562) (lf 123151745138716) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 680011) (lf 1008908577555300398) (lf 680011) (lf 680011)) (node (lf 8523817057) (lf 116011093688376) (lf 8523817057) (lf 8523817057))) (node (node (lf 10551960982613777399830) (lf 1008906383028650038) (lf 93469226237994) (lf 10551960982613777399830)) (node (lf 1663171) (lf 927828389891768350) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 9150485880549023481910) (lf 1990891) (lf 1990891)) (node (lf 3375413) (lf 87970057486344) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1335443) (lf 3482023) (lf 801728703997820940) (lf 1335443)) (node (lf 59926403915789) (lf 837753097467265048) (lf 6936777503711955402790) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 837768490630152232) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538450182190) (lf 122604673761288) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3020136461) (lf 102265520603164) (lf 9003074034455920082956) (lf 3020136461)) (node (lf 134702322458773) (lf 8265096191712208519192) (lf 8781505966376422457404) (lf 134702322458773)) (node (lf 729111) (lf 1144014369366392876) (lf 729111) (lf 729111)) (node (lf 66528440295481) (lf 14966587448) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10268893319) (lf 109964249595948) (lf 6936714443421567451156) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 954863182198259740) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056395) (lf 1144027563506122798) (lf 2056395) (lf 2056395)) (node (lf 3408145) (lf 1098994320172548156) (lf 3408145) (lf 3408145))) (node (node (lf 319523) (lf 1144021520219095098) (lf 104464342564920) (lf 319523)) (node (lf 8412670172895966150788) (lf 7379508364282998194206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443580645) (lf 8265042167208377647162) (lf 16443580645) (lf 16443580645)) (node (lf 3506491) (lf 8781388844198808289288) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 7674584201973245181964) (lf 11074084997)) (node (lf 1466419) (lf 1143997876691894296) (lf 9003074048749571244070) (lf 1466419)) (node (lf 8781650092566125297806) (lf 954865381221548072) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941713) (lf 87970326241292) (lf 1941713) (lf 1941713))) (node (node (lf 86871016292486) (lf 107212987269150) (lf 6936714440123032567822) (lf 86871016292486)) (node (lf 105015642841255) (lf 1008893184392282140) (lf 9003056050843736145988) (lf 105015642841255)) (node (lf 2023623) (lf 1008918473160097836) (lf 2023623) (lf 2023623)) (node (lf 2056315) (lf 1062972118612672548) (lf 2056315) (lf 2056315))) (node (node (lf 88520954929301) (lf 100066497314862) (lf 936830091722686484) (lf 88520954929301)) (node (lf 1564735) (lf 927853678659469340) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 7822257255745224917044) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 720652915320127496) (lf 3473693) (lf 3473693))) (node (node (lf 98967120789636) (lf 1144026468625399884) (lf 1098986071956291652) (lf 98967120789636)) (node (lf 99135164195684672269221896) (lf 7527109338470707314718) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 9372062984415078187066) (lf 16577798375) (lf 16577798375)) (node (lf 3457353) (lf 855758700152291336) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208351879) (lf 89620398587928) (lf 7674611223571009454092) (lf 11208351879)) (node (lf 33538930286643) (lf 7822230218754297856024) (lf 9002857878166480322602) (lf 33538930286643)) (node (lf 14027448525) (lf 1008922871206674472) (lf 14027448525) (lf 14027448525)) (node (lf 7852433461) (lf 1062972117002059788) (lf 7852433461) (lf 7852433461))) (node (node (lf 82814444134824463330082835) (lf 954849988058832926) (lf 1062927584633225230) (lf 82814444134824463330082835)) (node (lf 66524279119897) (lf 100059182366748) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564368585) (lf 918833285130780718) (lf 14564368585) (lf 14564368585)) (node (lf 14020074998952721350716) (lf 1004406082405629994) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 10671579275) (lf 954870335466537012) (lf 855774099891798052) (lf 10671579275)) (node (lf 17114325175) (lf 86864505929758) (lf 17114325175) (lf 17114325175)) (node (lf 1013431976714764496) (lf 9371873829932193398836) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260711) (lf 6567680476157833232392) (lf 3260711) (lf 3260711))) (node (node (lf 31338833174565) (lf 1144050657881211000) (lf 8560054952304818077732) (lf 31338833174565)) (node (lf 8560262142083443769480) (lf 9371864810638310735902) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257865) (lf 7822347340931912024140) (lf 15638257865) (lf 15638257865)) (node (lf 3490133) (lf 8781505937789120135176) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 720657313635139596) (lf 1106053)) (node (lf 128655344099490) (lf 6862900447727854010392) (lf 8781496945983028166692) (lf 128655344099490)) (node (lf 100344827885064449117683724) (lf 136347495268392) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023324234301610) (lf 950336496316022792) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 89620801110044) (lf 8781496932788888633356) (lf 2885804043)) (node (lf 93091568025198314593337364) (lf 7822320290746845429784) (lf 1062952873400696888) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632852) (lf 927840484519739436) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114800375) (lf 950367283447365652) (lf 17114800375) (lf 17114800375))) (node (node (lf 954846693886673028) (lf 136350381572136) (lf 738678309751390228) (lf 954846693886673028)) (node (lf 103916399648923) (lf 837768490630152220) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608356753915930) (lf 954873077803057198) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3187075) (lf 127558314950712) (lf 3187075) (lf 3187075))) (node (node (lf 88521357615247) (lf 1144021519950659638) (lf 936842191719497770) (lf 88521357615247)) (node (lf 97926681079912863791333380) (lf 1144001175226777630) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 9150503894947532996662) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 936836692550746120) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3252619) (lf 882793497290637324) (lf 872488965)) (node (lf 34637770743847) (lf 1116976278524985368) (lf 936839987327336486) (lf 34637770743847)) (node (lf 8707854109071898083468) (lf 1008905279020367912) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 936823494854443016) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017453136196747268) (lf 113262784528412) (lf 747685508603494414) (lf 81000834017453136196747268)) (node (lf 1098977826827436180) (lf 9371954879332323426328) (lf 8781532987974186729532) (lf 1098977826827436180)) (node (lf 974871) (lf 954865381221548076) (lf 974871) (lf 974871)) (node (lf 66528305946681) (lf 129756533358700) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10671546503) (lf 113262784528428) (lf 6936723450620822208532) (lf 10671546503)) (node (lf 33539064504349) (lf 900822184887795740) (lf 33539064504349) (lf 33539064504349)) (node (lf 1810525) (lf 1117015860944044078) (lf 1810525) (lf 1810525)) (node (lf 3358995) (lf 1071979319612260414) (lf 3358995) (lf 3358995))) (node (node (lf 1368227) (lf 954873085252239432) (lf 134151156957240) (lf 1368227)) (node (lf 13893181639) (lf 8264952079822667284510) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 7822338323837052616762) (lf 15906676933) (lf 15906676933)) (node (lf 3350935) (lf 7674593206973476683784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 9002749775282748817420) (lf 13221601413)) (node (lf 92487031319406406334308386) (lf 900803493190025240) (lf 846770192461004842) (lf 92487031319406406334308386)) (node (lf 44535523156041) (lf 918844280247222312) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852679219) (lf 950350790235832332) (lf 7852679219) (lf 7852679219))) (node (node (lf 113260302033030) (lf 819744752982736926) (lf 6936723447322287325198) (lf 113260302033030)) (node (lf 1107989974220161190) (lf 3087335452) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1777753) (lf 1008919572671741996) (lf 1777753) (lf 1777753)) (node (lf 17114816755) (lf 122606687027238) (lf 17114816755) (lf 17114816755))) (node (node (lf 7969714099905612644488) (lf 113262784528430) (lf 7674692292762348781588) (lf 7969714099905612644488)) (node (lf 34638576082975) (lf 1144026463994478620) (lf 34638576082975) (lf 34638576082975)) (node (lf 778319) (lf 7527172400960118521908) (lf 778319) (lf 778319)) (node (lf 3408159) (lf 6567671468958578475016) (lf 3408159) (lf 3408159))) (node (node (lf 1026919682161262724) (lf 1144027568137027662) (lf 1099008062188847212) (lf 1026919682161262724)) (node (lf 128106595147913) (lf 9150422816960100646942) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577781927) (lf 9150503904843137646664) (lf 16577781927) (lf 16577781927)) (node (lf 3457357) (lf 1062924286098341896) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7305658333200028598407) (lf 819744752580083736) (lf 9002776796880513089548) (lf 7305658333200028598407)) (node (lf 33538661834789) (lf 7379517368183718068248) (lf 9003074050948594499626) (lf 33538661834789)) (node (lf 123709085556937) (lf 1144037459110920232) (lf 123709085556937) (lf 123709085556937)) (node (lf 134706483601589) (lf 1004392886386851854) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013756563) (lf 1116999920575774750) (lf 7674692289463813898254) (lf 12013756563)) (node (lf 94300641405253634983526424) (lf 113254932512796) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 16711950553) (lf 1116991671687872558) (lf 16711950553) (lf 16711950553)) (node (lf 8523800639) (lf 950373881993625642) (lf 8523800639) (lf 8523800639))) (node (node (lf 837756402512576650) (lf 1116999922052169780) (lf 1062939682751217700) (lf 837756402512576650)) (node (lf 140200551866527) (lf 900806791724859422) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976446263456) (lf 9150593965840568942644) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244331) (lf 7674485120582419595272) (lf 3244331) (lf 3244331))) (node (node (lf 57728185999399) (lf 83565970948120) (lf 801730897383931940) (lf 57728185999399)) (node (lf 13893214411) (lf 9371873817837565493278) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 9150539935839179931724) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424599) (lf 8781587002582412951560) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3178857) (lf 666609714423037964) (lf 1597573)) (node (lf 33538124898341) (lf 7822131139562495524888) (lf 8707800041680603316260) (lf 33538124898341)) (node (lf 130305886871693) (lf 102258474074152) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429720636300764741676) (lf 1004380791356112904) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13624254603) (lf 10939105308) (lf 8781505939988143390732) (lf 13624254603)) (node (lf 103915996995733) (lf 7600977376260437671960) (lf 1062953972912341048) (lf 103915996995733)) (node (lf 9003002018649834406084) (lf 1144013269854748716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577880247) (lf 90170691575844) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087250813060) (lf 13086605356) (lf 87970862792724) (lf 954862087250813060)) (node (lf 105015911276715) (lf 954862082686615580) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056413) (lf 927853678659469358) (lf 2056413) (lf 2056413)) (node (lf 3318163) (lf 134154579509304) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627843072142) (lf 918841538850160698) (lf 1098971778305130538) (lf 8191210140627843072142)) (node (lf 125907840344261) (lf 900806791724908574) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 8265096208204882935862) (lf 7047258181) (lf 7047258181)) (node (lf 3178809) (lf 6125057697579801018376) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1071944681640542220) (lf 1409392645)) (node (lf 61027123585067) (lf 819738698689380376) (lf 7010609516003201613862) (lf 61027123585067)) (node (lf 100949364644900102929465414) (lf 900819985864507432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960233) (lf 1044957718224109576) (lf 16040960233) (lf 16040960233))) (node (node (lf 13691363466) (lf 123158389325852) (lf 855771899660582926) (lf 13691363466)) (node (lf 31339772796967) (lf 86864505847836) (lf 8707908141265799938108) (lf 31339772796967)) (node (lf 1777863) (lf 918844280247222316) (lf 1777863) (lf 1777863)) (node (lf 136905775554793) (lf 950352990869733412) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 123156241842220) (lf 9002776801278559600660) (lf 1253401)) (node (lf 4094124061) (lf 1008908577555300380) (lf 4094124061) (lf 4094124061)) (node (lf 6510321693) (lf 7527091336166825705524) (lf 6510321693) (lf 6510321693)) (node (lf 3408153) (lf 1071984269629177960) (lf 3408153) (lf 3408153))) (node (node (lf 29140078370853) (lf 1117002671837872200) (lf 1044938478381236284) (lf 29140078370853)) (node (lf 13893165191) (lf 7379517371482252951582) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 7822347331036307374138) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 6936741458422261956616) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1105927) (lf 3244417) (lf 7010510422517748121612) (lf 1105927)) (node (lf 133603213615283) (lf 1008889885857529880) (lf 1062942977796014122) (lf 133603213615283)) (node (lf 5436465225) (lf 1117002666804314152) (lf 5436465225) (lf 5436465225)) (node (lf 16577880243) (lf 122604942196748) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435940873) (lf 900809546275553310) (lf 6936741461720796839950) (lf 5435940873)) (node (lf 31339772813353) (lf 109955994943516) (lf 31339772813353) (lf 31339772813353)) (node (lf 5973385241) (lf 1117009263874179116) (lf 5973385241) (lf 5973385241)) (node (lf 16846250171) (lf 1044957720237375526) (lf 16846250171) (lf 16846250171))) (node (node (lf 972865490711117960) (lf 136352529055790) (lf 8707718968091217477652) (lf 972865490711117960)) (node (lf 69823216672815) (lf 1144027563506122780) (lf 69823216672815) (lf 69823216672815)) (node (lf 1827023) (lf 9371846808334429126708) (lf 1827023) (lf 1827023)) (node (lf 3522847) (lf 7674476113383164837896) (lf 3522847) (lf 3522847))) (node (node (lf 88859811120682653817520134) (lf 1117009266760155220) (lf 7010510435711887654948) (lf 88859811120682653817520134)) (node (lf 128107668971721) (lf 7822320294045380313118) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500509225) (lf 9150512912042392404040) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408207) (lf 7674692286165279014920) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4899282953) (lf 900809545872900120) (lf 9002812825677532119052) (lf 4899282953)) (node (lf 64324987412517) (lf 8264961083723387158552) (lf 1044932977064607794) (lf 64324987412517)) (node (lf 1008921229322191048) (lf 102258474074156) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 134705544077493) (lf 1004406080526581774) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190542357) (lf 10939121704) (lf 9002857862773317533710) (lf 46731190542357)) (node (lf 34638710399019) (lf 139646432804892) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711884953) (lf 954863182198259758) (lf 16711884953) (lf 16711884953)) (node (lf 140204310388927) (lf 1062972119015325738) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478020865789331144716) (lf 878304194132918326) (lf 801732003874881574) (lf 10478020865789331144716)) (node (lf 12819341473) (lf 1116979577059868702) (lf 12819341473) (lf 12819341473)) (node (lf 1892581) (lf 7822257256844736544822) (lf 1892581) (lf 1892581)) (node (lf 3506477) (lf 9002650693891923230728) (lf 3506477) (lf 3506477))) (node (node (lf 57727112224777) (lf 900803493189877784) (lf 846766893926121508) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 9150593953745941037086) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 9372062994310682837068) (lf 7315742763) (lf 7315742763)) (node (lf 3391835) (lf 720654015100207116) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 9002677717688710758412) (lf 1597575)) (node (lf 59927477723179) (lf 83565836828696) (lf 6936741474914936373286) (lf 59927477723179)) (node (lf 121509793800333) (lf 123151745138728) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 1004396184519131144) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 98966985670684) (lf 9002893890470824935436) (lf 11476885643)) (node (lf 134702322573461) (lf 9371864807339775852568) (lf 1099005860212703288) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 927841584031383596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372063017957968363702) (lf 116009886548010) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 3691192343) (lf 107214597963820) (lf 1062937482922655764) (lf 3691192343)) (node (lf 138001260109995) (lf 837769590141796380) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826971) (lf 1144026463994478638) (lf 1826971) (lf 1826971)) (node (lf 3326217) (lf 1044957721713770556) (lf 3326217) (lf 3326217))) (node (node (lf 15100813471) (lf 1008908582051905594) (lf 1044932980823097394) (lf 15100813471)) (node (lf 8412670172896167502018) (lf 1116979577059917854) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564549) (lf 9371954895824997842998) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 7010501413119470108680) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 6567779557548658819084) (lf 4630683653)) (node (lf 61026049777679) (lf 927825091356885016) (lf 8707709970787567370278) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 1008906378532012072) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958121) (lf 639588118470705164) (lf 1958121) (lf 1958121))) (node (node (lf 3154370575) (lf 139651063988252) (lf 1098966279539032078) (lf 3154370575)) (node (lf 93696104730989123407855654) (lf 900806791724777500) (lf 9003074060844199149628) (lf 93696104730989123407855654)) (node (lf 2023635) (lf 1117002666804314156) (lf 2023635) (lf 2023635)) (node (lf 136905708437720) (lf 1004406082002976804) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10330573028832560988180) (lf 136352529055788) (lf 8707664924895688933396) (lf 10330573028832560988180)) (node (lf 4094009373) (lf 927851479636181020) (lf 4094009373) (lf 4094009373)) (node (lf 761933) (lf 9150404814656219037748) (lf 761933) (lf 761933)) (node (lf 3522841) (lf 1099008065611399276) (lf 3522841) (lf 3522841))) (node (node (lf 88255274378863047984037892) (lf 954875284275494988) (lf 1062953976402378814) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 8264961087021922041886) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 9150539925943575281722) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 8781415865796572561416) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 89620398538776) (lf 6567806579146423091212) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 6862999526919656341528) (lf 7674692304856976687146) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 1117004865827602472) (lf 6510223437) (lf 6510223437)) (node (lf 8121131093) (lf 950367282910494732) (lf 8121131093) (lf 8121131093))) (node (node (lf 149538950201356) (lf 927831144039825438) (lf 846754799298215950) (lf 149538950201356)) (node (lf 66524279136297) (lf 136347495235612) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120901705) (lf 1144050653250650156) (lf 8120901705) (lf 8120901705)) (node (lf 958573) (lf 950357389318963242) (lf 958573) (lf 958573))) (node (node (lf 1946378251) (lf 878304193998700596) (lf 765702107344224292) (lf 1946378251)) (node (lf 12819325111) (lf 1117015860944044060) (lf 12819325111) (lf 12819325111)) (node (lf 6510288977) (lf 9371864822732938641460) (lf 6510288977) (lf 6510288977)) (node (lf 3309861) (lf 720654014831771656) (lf 3309861) (lf 3309861))) (node (node (lf 126456052375714) (lf 1117015863829921888) (lf 765702100364902436) (lf 126456052375714)) (node (lf 8560262142083443769540) (lf 7600977379558972555294) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751456828358694338600) (lf 9371900862525073948744) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375445) (lf 9002857859474782650376) (lf 3375445) (lf 3375445)))) (node (node (node (lf 83572078723204) (lf 927848735823216664) (lf 1044912086343680012) (lf 83572078723204)) (node (lf 64325524332597) (lf 7527109335172172431384) (lf 9002857882564526833714) (lf 64325524332597)) (node (lf 1745107) (lf 116553870065708) (lf 1745107) (lf 1745107)) (node (lf 9150688575524852891828) (lf 1044957718626762766) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 83418980840616371454885892) (lf 107214597963816) (lf 7674728318260832927758) (lf 83418980840616371454885892)) (node (lf 67624059232307) (lf 109955994992668) (lf 67624059232307) (lf 67624059232307)) (node (lf 1007709) (lf 900822184887795758) (lf 1007709) (lf 1007709)) (node (lf 1148553160883421374) (lf 950362887414054962) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85837127663780156267462668) (lf 918841538581725238) (lf 936839992696242214) (lf 85837127663780156267462668)) (node (lf 565315) (lf 819741997224263710) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 7527172402059630149686) (lf 1876131) (lf 1876131)) (node (lf 3227955) (lf 7674512142180183867400) (lf 3227955) (lf 3227955))) (node (node (lf 32438747504683) (lf 1008889885857382424) (lf 1062939679261130788) (lf 32438747504683)) (node (lf 42336231399437) (lf 98959536521256) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 9150593980134220103758) (lf 16846266603) (lf 16846266603)) (node (lf 3539291) (lf 6936615359831718608908) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3473761) (lf 8707502790911056789516) (lf 155653)) (node (lf 90068884532267569981440010) (lf 711652307095502872) (lf 7674692301558441803812) (lf 90068884532267569981440010)) (node (lf 59928551661581) (lf 113254932512808) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 9372062998708729348180) (lf 16040943787) (lf 16040943787))) (node (node (lf 109961364447364) (lf 1116999920173121560) (lf 7674692288364302270476) (lf 109961364447364)) (node (lf 64325524299813) (lf 9371783742546483036184) (lf 882808885621522488) (lf 64325524299813)) (node (lf 64327135043605) (lf 837768490630152236) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896951) (lf 950352989795991572) (lf 7986896951) (lf 7986896951))) (node (node (lf 117110136316053) (lf 116561319460904) (lf 8781695092272004923406) (lf 117110136316053)) (node (lf 105016045559987) (lf 136347495284764) (lf 105016045559987) (lf 105016045559987)) (node (lf 679963) (lf 1116994970222805038) (lf 679963) (lf 679963)) (node (lf 991329) (lf 122608163455032) (lf 991329) (lf 991329))) (node (node (lf 10551960982613777399822) (lf 1008913531129298998) (lf 846770199171924010) (lf 10551960982613777399822)) (node (lf 1613893) (lf 954849988058644510) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 7600977392753112088630) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 846764700003172360) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1597587) (lf 3178869) (lf 87970325921804) (lf 1597587)) (node (lf 59927477723149) (lf 918817891967893528) (lf 7010564480006927826982) (lf 59927477723149)) (node (lf 8707800064226900869260) (lf 918833285130780712) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503516619794991923246) (lf 950362884595482632) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5167620109) (lf 107214866432028) (lf 720657313769357326) (lf 5167620109)) (node (lf 846776247694688404) (lf 9150539907251877609496) (lf 7674728343549600366652) (lf 846776247694688404)) (node (lf 680007) (lf 900822184887795756) (lf 680007) (lf 680007)) (node (lf 8121131113) (lf 116011094507580) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282175639) (lf 112161125400620) (lf 7674584206371291693076) (lf 12282175639)) (node (lf 9224218816401005428890) (lf 1008906378532012060) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1663131) (lf 1008922871206674478) (lf 1663131) (lf 1663131)) (node (lf 3440913) (lf 1099000917242314812) (lf 3440913) (lf 3440913))) (node (node (lf 352291) (lf 918844288233209928) (lf 107762877497400) (lf 352291)) (node (lf 1630279) (lf 7527082316872943042590) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 9150485882748046737466) (lf 15638241477) (lf 15638241477)) (node (lf 3178813) (lf 747672308692598792) (lf 3178813) (lf 3178813)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 8560027917512914272268) (lf 13221568645)) (node (lf 32439284441139) (lf 810731499300438040) (lf 801734195918815274) (lf 32439284441139)) (node (lf 8781650092566125265038) (lf 1008908577555300392) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1908945) (lf 122606285062156) (lf 1908945) (lf 1908945))) (node (node (lf 927828394254614662) (lf 89620801241118) (lf 7010501416418004992014) (lf 927828394254614662)) (node (lf 105015642841239) (lf 1116979577059786780) (lf 9003074085033454960744) (lf 105015642841239)) (node (lf 1630359) (lf 1117004865827602476) (lf 1630359) (lf 1630359)) (node (lf 1040507) (lf 1071979317867429924) (lf 1040507) (lf 1040507))) (node (node (lf 84122774184073) (lf 107214597963822) (lf 1062930883168108564) (lf 84122774184073)) (node (lf 34638576148527) (lf 954875276826345500) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832804045) (lf 8264979113515059462196) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 6051162634893771505672) (lf 3490077) (lf 3490077))) (node (node (lf 125356406513826) (lf 954876383787122766) (lf 1062963872007028816) (lf 125356406513826)) (node (lf 99135754527527676485877768) (lf 7600896314765679738910) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257863) (lf 7600977402648716738632) (lf 15638257863) (lf 15638257863)) (node (lf 3539273) (lf 882780298319167496) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13355835527) (lf 107212584632344) (lf 8560054939110678544396) (lf 13355835527)) (node (lf 31339638579237) (lf 8264952076524132401176) (lf 8707718980185845383210) (lf 31339638579237)) (node (lf 123709085573321) (lf 1117009263874179112) (lf 123709085573321) (lf 123709085573321)) (node (lf 112434528969722038816768052) (lf 1071979316256817164) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10134659219) (lf 954870333990141982) (lf 1071934784022183950) (lf 10134659219)) (node (lf 66524279021593) (lf 102258474057756) (lf 66524279021593) (lf 66524279021593)) (node (lf 16711885013) (lf 927840484519739438) (lf 16711885013) (lf 16711885013)) (node (lf 2089087) (lf 950363986388828202) (lf 2089087) (lf 2089087))) (node (node (lf 12550660251) (lf 1008905283517022260) (lf 882795697656070180) (lf 12550660251)) (node (lf 17114325151) (lf 810734797835272222) (lf 17114325151) (lf 17114325151)) (node (lf 8302034753247350751392) (lf 8265096207105371308084) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326247) (lf 639585917635510280) (lf 3326247) (lf 3326247))) (node (node (lf 22542605918217) (lf 711652306021744664) (lf 8707628904894762926116) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 7822347315643144585246) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835915977) (lf 8265069198701746569292) (lf 136904835915977) (lf 136904835915977)) (node (lf 3539285) (lf 7674728314962298044424) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 6124985642184786214924) (lf 1138821)) (node (lf 128654337392778) (lf 7379409281792660979736) (lf 9002857874867945439268) (lf 128654337392778)) (node (lf 100344827939109294114947084) (lf 139646432804904) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1004379691844468744) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 107212987154460) (lf 9002857861673805905932) (lf 9597722763)) (node (lf 93091568025196665124454420) (lf 8265042148516679974936) (lf 1071960072789655608) (lf 93091568025196665124454420)) (node (lf 102762974726246480931749908) (lf 954862082686615596) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130791) (lf 1044951121959649300) (lf 16712130791) (lf 16712130791))) (node (node (lf 954862087250813074) (lf 136352529055784) (lf 747685509006147604) (lf 954862087250813074)) (node (lf 138001394393267) (lf 900818886352863260) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827037) (lf 1008916274136809518) (lf 1827037) (lf 1827037)) (node (lf 3252619) (lf 129756532932664) (lf 3252619) (lf 3252619))) (node (node (lf 8191075032088930599054) (lf 900822190994817082) (lf 1044928582776586282) (lf 8191075032088930599054)) (node (lf 97926681115941660810297348) (lf 810734797835321374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 9371864823832450269238) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408183) (lf 1044923083607834632) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 936836692819181580) (lf 1409359877)) (node (lf 25841409253391) (lf 1143997876691861528) (lf 1044926379994841126) (lf 25841409253391)) (node (lf 61028331806735) (lf 1116991671687872552) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040911055) (lf 950373879711924232) (lf 16040911055) (lf 16040911055))) (node (node (lf 9463480452) (lf 116559171977244) (lf 765699907113009166) (lf 9463480452)) (node (lf 1098981675319459988) (lf 9372062965723380514840) (lf 8560226102284798001212) (lf 1098981675319459988)) (node (lf 103367511432038938879508502) (lf 1008908577555300396) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8121032761) (lf 129757338665068) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282224791) (lf 116559171977260) (lf 6567806583544469602324) (lf 12282224791)) (node (lf 4094124085) (lf 918836583665713180) (lf 4094124085) (lf 4094124085)) (node (lf 6510321749) (lf 1144037459110920238) (lf 6510321749) (lf 6510321749)) (node (lf 3277077) (lf 1062965523690389572) (lf 3277077) (lf 3277077))) (node (node (lf 1400995) (lf 1008916278633300040) (lf 855787294031331388) (lf 1400995)) (node (lf 15503794375) (lf 9150395795362336374814) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 8265060181606887161914) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 8560036922513145774088) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 6272640659568023879692) (lf 11074183301)) (node (lf 92487031301390908245950482) (lf 918817891967942680) (lf 855777391849963562) (lf 92487031301390908245950482)) (node (lf 53331750412365) (lf 927851479636181032) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846332147) (lf 950352989259120652) (lf 16846332147) (lf 16846332147))) (node (node (lf 927828394254614662) (lf 878301993499017246) (lf 7010510423617259749390) (lf 927828394254614662)) (node (lf 1107989974220161174) (lf 98959536488476) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288981) (lf 1117005965339246636) (lf 6510288981) (lf 6510288981)) (node (lf 17114816747) (lf 950362886608748582) (lf 17114816747) (lf 17114816747))) (node (node (lf 972865490711134356) (lf 116559171977262) (lf 8707709960891962720276) (lf 972865490711134356)) (node (lf 69823216705583) (lf 954876376337989660) (lf 69823216705583) (lf 69823216705583)) (node (lf 1040479) (lf 7822320306140008218676) (lf 1040479) (lf 1040479)) (node (lf 3440927) (lf 630578718380752904) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 1008922875703066708) (lf 6272640672762163413028) (lf 1368103)) (node (lf 128107132035269) (lf 9371783745845017919518) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 9371864833728054919240) (lf 15503777959) (lf 15503777959)) (node (lf 3490125) (lf 1098953083654176776) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1122313) (lf 878301993096364056) (lf 801717703244398604) (lf 1122313)) (node (lf 33538661834773) (lf 7527091320773662916632) (lf 846774590507515954) (lf 33538661834773)) (node (lf 14027432137) (lf 1144050653250650152) (lf 14027432137) (lf 14027432137)) (node (lf 136905641205973) (lf 1004393985898496014) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1220629) (lf 1144021518340046878) (lf 8560136005003482988558) (lf 1220629)) (node (lf 11511308765289750265880) (lf 116553870049308) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101272217) (lf 1144013269854748718) (lf 15101272217) (lf 15101272217)) (node (lf 8523735103) (lf 1044951123436044330) (lf 8523735103) (lf 8523735103))) (node (node (lf 15944730714125) (lf 1144013272338382900) (lf 1071946882005975076) (lf 15944730714125)) (node (lf 140200551833759) (lf 927828389891735582) (lf 140200551833759) (lf 140200551833759)) (node (lf 843877) (lf 9371954894725486215220) (lf 843877) (lf 843877)) (node (lf 3260715) (lf 8559928836122088685576) (lf 3260715) (lf 3260715))) (node (node (lf 57727112241161) (lf 810731499300290584) (lf 6936777502612443775012) (lf 57727112241161)) (node (lf 15772262603) (lf 8265096195010743402526) (lf 15772262603) (lf 15772262603)) (node (lf 16712016073) (lf 9371900864724097204300) (lf 16712016073) (lf 16712016073)) (node (lf 3473751) (lf 9002947931467330224136) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138823) (lf 3211625) (lf 6936642381429482881036) (lf 1138823)) (node (lf 24741897609229) (lf 8264852997332330070040) (lf 8707908128071660404772) (lf 24741897609229)) (node (lf 130306155323589) (lf 109955994992680) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 950340894362599432) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403045515) (lf 13086588956) (lf 9002866868873060663308) (lf 10403045515)) (node (lf 134702859460787) (lf 7822338305145354944536) (lf 1044942872669356088) (lf 134702859460787)) (node (lf 8117540287063797563540) (lf 837769590141796396) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114783975) (lf 116009483894820) (lf 17114783975) (lf 17114783975))) (node (node (lf 1237015) (lf 98966985670700) (lf 846764700808478740) (lf 1237015)) (node (lf 105015911211163) (lf 1008905279020367900) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810587) (lf 954875276826345518) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 1004407183125233724) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140077751713934) (lf 927848738104918074) (lf 97867272749106) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 918821190502826014) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 9150539923744552026166) (lf 7047258149) (lf 7047258149)) (node (lf 3211577) (lf 6272631650169745866760) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 1098966279404814348) (lf 2483134469)) (node (lf 61026049810447) (lf 837753097467297816) (lf 7231970444888118886438) (lf 61026049810447)) (node (lf 100948774286038799349235726) (lf 918834384642424872) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960209) (lf 1062965519663857672) (lf 16040960209) (lf 16040960209))) (node (node (lf 112159649513604) (lf 136350381572124) (lf 936836692953399310) (lf 112159649513604)) (node (lf 34638441930791) (lf 810734797835190300) (lf 8781695117560772362300) (lf 34638441930791)) (node (lf 2023641) (lf 927851479636181036) (lf 2023641) (lf 2023641)) (node (lf 136905641238745) (lf 1004396186398179364) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 31337759285257) (lf 123151745310764) (lf 801722101290909716) (lf 31337759285257)) (node (lf 33538661785629) (lf 1116994970222805020) (lf 33538661785629) (lf 33538661785629)) (node (lf 6241820749) (lf 7600878312461798129716) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 1099005866588143720) (lf 3424537) (lf 3424537))) (node (node (lf 24741763391493) (lf 1144024269602144328) (lf 1062952876890751036) (lf 24741763391493)) (node (lf 8486430125394151096454) (lf 7527091324072197799966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041038983332) (lf 8265069188806141919290) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260741) (lf 7010528434717234380808) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2617319431) (lf 107212584484888) (lf 7674593209172499939340) (lf 2617319431)) (node (lf 133603213631667) (lf 1116976278525034520) (lf 1098971775351849002) (lf 133603213631667)) (node (lf 6510223439) (lf 1144024264971190312) (lf 6510223439) (lf 6510223439)) (node (lf 16846315699) (lf 950362884863918092) (lf 16846315699) (lf 16846315699))) (node (node (lf 5435924489) (lf 900827138461597726) (lf 7674611224670521081870) (lf 5435924489)) (node (lf 31339772813337) (lf 113254932480028) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288969) (lf 1144030862041055276) (lf 6510288969) (lf 6510288969)) (node (lf 1144052310303654074) (lf 1062965521677123622) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 1269787) (lf 139651063988270) (lf 9002866873271107174420) (lf 1269787)) (node (lf 69823216672799) (lf 1008922871206674460) (lf 69823216672799) (lf 69823216672799)) (node (lf 2089183) (lf 7600977391653600460852) (lf 2089183) (lf 2089183)) (node (lf 3178789) (lf 8559919828922833928200) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120685952352403462) (lf 1117009263874179139) (lf 8560036937906308562980) (lf 88859811120685952352403462)) (node (lf 119311039013001) (lf 8265042151815214858270) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282196222757368004680) (lf 9371873840927309676616) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3440975) (lf 8560136001704948105224) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40134926082057) (lf 900827138058944536) (lf 846753699786588172) (lf 40134926082057)) (node (lf 64324987412501) (lf 9150404799263056248856) (lf 1062947375842525234) (lf 64324987412501)) (node (lf 696403) (lf 109955994992684) (lf 696403) (lf 696403)) (node (lf 1117027414004498644) (lf 855762000096509966) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46732801155093) (lf 13086605352) (lf 8560145012202737745934) (lf 46732801155093)) (node (lf 67624193466427) (lf 98959536537628) (lf 67624193466427) (lf 67624193466427)) (node (lf 9150593986187708924056) (lf 1008906378532012078) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1148555360443678942) (lf 1071972721200316458) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10478164980977407000588) (lf 900819991971561526) (lf 91270202982438) (lf 10478164980977407000588)) (node (lf 1564833) (lf 1144001175226744862) (lf 1564833) (lf 1564833)) (node (lf 1925349) (lf 8264979114614571089974) (lf 1925349) (lf 1925349)) (node (lf 3522861) (lf 720657313366704136) (lf 3522861) (lf 3522861))) (node (node (lf 57728185999369) (lf 918817891967795224) (lf 855774093315080228) (lf 57728185999369)) (node (lf 1679437) (lf 9371954882630858309662) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 8265096221399022469198) (lf 7449960491) (lf 7449960491)) (node (lf 3440987) (lf 6051171644292049518604) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 738678309214519308) (lf 1204363)) (node (lf 59926403964941) (lf 83565971046424) (lf 7010528451209908797478) (lf 59926403964941)) (node (lf 130305886822541) (lf 136347495284776) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438324303) (lf 950357387037261832) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13624500363) (lf 107214463729692) (lf 8707800028486463782924) (lf 13624500363)) (node (lf 103915996881045) (lf 7822347312344609701912) (lf 1071986461069115448) (lf 103915996881045)) (node (lf 729171) (lf 954863182198259756) (lf 729171) (lf 729171)) (node (lf 2039929) (lf 122606956314666) (lf 2039929) (lf 2039929))) (node (node (lf 3691241495) (lf 102265520603180) (lf 1098966279941685268) (lf 3691241495)) (node (lf 7010609527555859234970) (lf 900819985864507420) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728715) (lf 954876376337989678) (lf 1728715) (lf 1728715)) (node (lf 3178765) (lf 1062965523153518652) (lf 3178765) (lf 3178765))) (node (node (lf 15100813465) (lf 1008913531397734458) (lf 1062947379332612146) (lf 15100813465)) (node (lf 7822338331541218279556) (lf 1144001175226794014) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564517) (lf 9372062982216054931510) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 7674584199774221926408) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 738667308461096972) (lf 4630814725)) (node (lf 61027123585039) (lf 954846689523761176) (lf 8781496947082539794470) (lf 61027123585039)) (node (lf 131405532717199) (lf 1116992771199516712) (lf 131405532717199) (lf 131405532717199)) (node (lf 1958097) (lf 1004380791624548364) (lf 1958097) (lf 1958097))) (node (node (lf 5301854223) (lf 89620801191966) (lf 6125057700878335901710) (lf 5301854223)) (node (lf 93696104730989123407855638) (lf 918821190502694940) (lf 9002893917958615629886) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 1144024264971190316) (lf 1728663) (lf 1728663)) (node (lf 1121531563521933528) (lf 1004407181514620964) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 84628054252196339615170568) (lf 139648916504620) (lf 9002812830075578630164) (lf 84628054252196339615170568)) (node (lf 11658617006051033448476) (lf 954873077803057180) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6241755165) (lf 9371765743541136310324) (lf 6241755165) (lf 6241755165)) (node (lf 3375389) (lf 1099008066416705644) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414891845003001860) (lf 1008918477656555596) (lf 936856485370658884) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 9150404802561591132190) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 9371900854828492554298) (lf 7449927719) (lf 7449927719)) (node (lf 3375433) (lf 6936777487219280986120) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208302727) (lf 107212584583192) (lf 765688906225369100) (lf 11208302727)) (node (lf 8929061900174174208146) (lf 7379508360984463310872) (lf 8560136020396645777450) (lf 8929061900174174208146)) (node (lf 6510223433) (lf 1144026463994478632) (lf 6510223433) (lf 6510223433)) (node (lf 8121131061) (lf 936825693877698572) (lf 8121131061) (lf 8121131061))) (node (node (lf 149538950201352) (lf 927848736225869854) (lf 855761998687174670) (lf 149538950201352)) (node (lf 66524279136281) (lf 139646432772124) (lf 66524279136281) (lf 66524279136281)) (node (lf 5973286937) (lf 819754091852234798) (lf 5973286937) (lf 5973286937)) (node (lf 958525) (lf 116009885696042) (lf 958525) (lf 958525))) (node (node (lf 3959660571) (lf 900827139937992756) (lf 801730904363253796) (lf 3959660571)) (node (lf 12819325087) (lf 1144037459110920220) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 7822347327737772490804) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326245) (lf 6051171642093026263048) (lf 3326245) (lf 3326245))) (node (node (lf 126455045701766) (lf 1117015865977405536) (lf 6936741473815424745508) (lf 126455045701766)) (node (lf 7969930299079227113608) (lf 7822338308443889827870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282196222757367775272) (lf 9150593976835685220424) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3391829) (lf 7231979435594699227144) (lf 3391829) (lf 3391829)))) (node (node (node (lf 900803497552822404) (lf 954852741401444376) (lf 1062926485121597452) (lf 900803497552822404)) (node (lf 31339638464533) (lf 7600896311467144855576) (lf 7674701316454277955634) (lf 31339638464533)) (node (lf 1728707) (lf 123151745138732) (lf 1728707) (lf 1728707)) (node (lf 1103514964915290292) (lf 1062965520066510862) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 83418980840616371656237060) (lf 102265520603176) (lf 8781532962685419290638) (lf 83418980840616371656237060)) (node (lf 34638576115755) (lf 112155286683676) (lf 34638576115755) (lf 34638576115755)) (node (lf 761883) (lf 918836583665713198) (lf 761883) (lf 761883)) (node (lf 9408965512754617893054) (lf 950367285460631602) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164998020038557708) (lf 927841589735833654) (lf 1044926383753330726) (lf 10478164998020038557708)) (node (lf 581699) (lf 837756396002181150) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 7600959378354602573878) (lf 1925351) (lf 1925351)) (node (lf 3277107) (lf 738678308946083848) (lf 3277107) (lf 3277107))) (node (node (lf 25841543503883) (lf 1116976278524887064) (lf 1071946878650089508) (lf 25841543503883)) (node (lf 59928820162629) (lf 100059182366760) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 9371954909019137376334) (lf 15906726091) (lf 15906726091)) (node (lf 3318163) (lf 7010402336126691033100) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155655) (lf 3490145) (lf 8781289767206029213708) (lf 155655)) (node (lf 129205167022219) (lf 6641539518842936737816) (lf 8560136017098110894116) (lf 129205167022219)) (node (lf 100344827939109294114947140) (lf 116553870049320) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846250155) (lf 9372063005305799114848) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 1144003925751349272) (lf 8560136003903971360780) (lf 1138699)) (node (lf 64325524299797) (lf 7527172385566955733016) (lf 936852081955274808) (lf 64325524299797)) (node (lf 102762974726248130400632900) (lf 900818886352863276) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523800631) (lf 116008409301012) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283269) (lf 123156241842216) (lf 9003056021156922195982) (lf 117110136283269)) (node (lf 105016045559979) (lf 139646432821276) (lf 105016045559979) (lf 105016045559979)) (node (lf 614427) (lf 1144016568389681198) (lf 614427) (lf 614427)) (node (lf 211114689232992) (lf 116011630624824) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 10551960982613777367054) (lf 1116992774085738550) (lf 855777398426681386) (lf 10551960982613777367054)) (node (lf 46734412161093) (lf 1008893184392396830) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925283) (lf 7822338321638029361206) (lf 1925283) (lf 1925283)) (node (lf 3506485) (lf 855771899257929736) (lf 3506485) (lf 3506485)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 846764700271607820) (lf 7158066364012550996100)) (node (lf 11068532865973856059404) (lf 954846689523728408) (lf 846767993437749286) (lf 11068532865973856059404)) (node (lf 8707854109071898132620) (lf 927840484519739432) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718443) (lf 1004406080123928584) (lf 17114718443) (lf 17114718443))) (node (node (lf 5167751181) (lf 109964249595932) (lf 666610813934665742) (lf 5167751181)) (node (lf 1098981675319574692) (lf 9371900836136794882072) (lf 8560172059089269456956) (lf 1098981675319574692)) (node (lf 974931) (lf 918836583665713196) (lf 974931) (lf 974931)) (node (lf 8121131065) (lf 122608164274236) (lf 8121131065) (lf 8121131065))) (node (node (lf 10671546515) (lf 112163272884268) (lf 9002749779680795328532) (lf 10671546515)) (node (lf 9224227823600260169882) (lf 1116992771199516700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056347) (lf 1117009263874179118) (lf 2056347) (lf 2056347)) (node (lf 3457297) (lf 1004417078864248894) (lf 3457297) (lf 3457297))) (node (node (lf 417827) (lf 927851487487967304) (lf 127554087092280) (lf 417827)) (node (lf 5302198343) (lf 7600869293167915466782) (lf 5302198343) (lf 5302198343)) (node (lf 15638241445) (lf 9371846811632964010042) (lf 15638241445) (lf 15638241445)) (node (lf 3244349) (lf 6936723444023752441864) (lf 3244349) (lf 3244349)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 8707601870102859120652) (lf 10000375941)) (node (lf 63225610002451) (lf 819738698689396760) (lf 6936777505910978658346) (lf 63225610002451)) (node (lf 8781650092016033906830) (lf 1116994970222805032) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130857723298000) (lf 950349690724188172) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 113259295359110) (lf 107212987285534) (lf 8707601871202370748430) (lf 113259295359110)) (node (lf 135802505322675) (lf 1144001175226662940) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023575) (lf 1144026463994478636) (lf 2023575) (lf 2023575)) (node (lf 1007675) (lf 950352991003951142) (lf 1007675) (lf 1007675))) (node (node (lf 88520954912905) (lf 102265520603182) (lf 1098959680723943444) (lf 88520954912905)) (node (lf 34638576148511) (lf 1008918473160097820) (lf 34638576148511) (lf 34638576148511)) (node (lf 123160135106764) (lf 9150422829054728552500) (lf 123160135106764) (lf 123160135106764)) (node (lf 3522845) (lf 6124949611188743929864) (lf 3522845) (lf 3522845))) (node (node (lf 125355399856260) (lf 1008919579315667022) (lf 1062977066146562152) (lf 125355399856260)) (node (lf 99135754527527676485861384) (lf 7822257243650597011486) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 7822338331533634011208) (lf 15638257831) (lf 15638257831)) (node (lf 3375437) (lf 936823494652919816) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11208417415) (lf 810737553325326360) (lf 8707628891700623392780) (lf 11208417415)) (node (lf 31339638579221) (lf 9150395792063801491480) (lf 8781505956480817807402) (lf 31339638579221)) (node (lf 14027448521) (lf 1144030862041055272) (lf 14027448521) (lf 14027448521)) (node (lf 136905641320661) (lf 1098994316951322636) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10403094675) (lf 1008895937332641822) (lf 7010609502809062080526) (lf 10403094675)) (node (lf 11511308765289750364200) (lf 109955994976284) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 14564368537) (lf 954862082686615598) (lf 14564368537) (lf 14564368537)) (node (lf 8523833455) (lf 1004407181917274154) (lf 8523833455) (lf 8523833455))) (node (node (lf 12550627475) (lf 1008913530995081268) (lf 936838893184614436) (lf 12550627475)) (node (lf 105015911309471) (lf 819741997224230942) (lf 105015911309471) (lf 105015911309471)) (node (lf 1013431976714764448) (lf 9150539922645040398388) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424553) (lf 6936615357632695353352) (lf 3424553) (lf 3424553))) (node (node (lf 57727112241189) (lf 83565568294936) (lf 8781415881189735350308) (lf 57727112241189)) (node (lf 1663051) (lf 8265069173412979130398) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 9150512914241415659596) (lf 16712016101) (lf 16712016101)) (node (lf 3359063) (lf 8560226073697495678984) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 6272559594774731063308) (lf 1204357)) (node (lf 1053944578863022218) (lf 7526983234382605828120) (lf 8707718976887310499876) (lf 1053944578863022218)) (node (lf 100344827939109294114897932) (lf 98959536537640) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693645) (lf 639585919447449608) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403029131) (lf 10939072540) (lf 7674701295563557027852) (lf 10403029131)) (node (lf 93091568025198314593222676) (lf 9150485864056349065240) (lf 1098981670956531768) (lf 93091568025198314593222676)) (node (lf 134705007206549) (lf 1008905279020367916) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130743) (lf 1062965520469164052) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230218758660702340) (lf 139648916504616) (lf 765699907515662356) (lf 7822230218758660702340)) (node (lf 103916399583387) (lf 918833285130780700) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810643) (lf 1117002666804314158) (lf 1810643) (lf 1810643)) (node (lf 3285391) (lf 129757338239032) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627843104918) (lf 900827140340645946) (lf 1062942981286101034) (lf 8191210140627843104918)) (node (lf 97926681115943859833552900) (lf 819741997224280094) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 7822347328837284118582) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 1062937482117349384) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 1044923083876270092) (lf 2483101701)) (node (lf 61026049810471) (lf 83565971079192) (lf 1062940778772758566) (lf 61026049810471)) (node (lf 61028197556295) (lf 1144013269854748712) (lf 61028197556295) (lf 61028197556295)) (node (lf 17114718415) (lf 936823495659749384) (lf 17114718415) (lf 17114718415))) (node (node (lf 112159649513604) (lf 116561319460892) (lf 87970460139534) (lf 112159649513604)) (node (lf 1499191) (lf 86864103194652) (lf 8707800054874742849596) (lf 1499191)) (node (lf 1777875) (lf 1116994970222805036) (lf 1777875) (lf 1777875)) (node (lf 8120901689) (lf 130856850292846) (lf 8120901689) (lf 8120901689))) (node (node (lf 12282159239) (lf 116561319460908) (lf 765693304271880212) (lf 12282159239)) (node (lf 33539064438813) (lf 927843783054671900) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510321741) (lf 1144050653250650158) (lf 6510321741) (lf 6510321741)) (node (lf 3293461) (lf 1062977069569114216) (lf 3293461) (lf 3293461))) (node (node (lf 1466531) (lf 1008916280780783688) (lf 882808891795603516) (lf 1466531)) (node (lf 13490512007) (lf 9371756724247253647390) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 9150503897146556252218) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 8707610875103090622472) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 747674507715854348) (lf 13221666949)) (node (lf 102816619602099) (lf 927825091356901400) (lf 882798990016839722) (lf 102816619602099)) (node (lf 5436465229) (lf 954873077803057192) (lf 5436465229) (lf 5436465229)) (node (lf 16443662515) (lf 950357387305697292) (lf 16443662515) (lf 16443662515))) (node (node (lf 1006739465) (lf 837759151492251678) (lf 8781397854696597929998) (lf 1006739465)) (node (lf 1107986125593821334) (lf 100059182333980) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973385289) (lf 1144027563506122796) (lf 5973385289) (lf 5973385289)) (node (lf 17114816699) (lf 1004406082137194534) (lf 17114816699) (lf 17114816699))) (node (node (lf 972861642219094152) (lf 123156241842222) (lf 8781496937186935144468) (lf 972861642219094152)) (node (lf 69823216705567) (lf 1008919572671741980) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 8265042163909842763828) (lf 778271) (lf 778271)) (node (lf 3473695) (lf 6936606350433440595976) (lf 3473695) (lf 3473695))) (node (node (lf 30239724216359) (lf 1008922877850550356) (lf 747687701855387684) (lf 30239724216359)) (node (lf 119310502109321) (lf 7527172388865490616350) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 7822347338732888768584) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539277) (lf 7010609499510527197192) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2751668233) (lf 837759151089598488) (lf 6936777489418304241676) (lf 2751668233)) (node (lf 64325524299827) (lf 7600878297068635340824) (lf 855781789896474674) (lf 64325524299827)) (node (lf 15101206733) (lf 98959536537644) (lf 15101206733) (lf 15101206733)) (node (lf 136905641205941) (lf 1004396184921784334) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46730922074131) (lf 10939105320) (lf 8707709957593427836942) (lf 46730922074131)) (node (lf 1531963) (lf 123151745122332) (lf 1531963) (lf 1531963)) (node (lf 16711885001) (lf 837769590141796398) (lf 16711885001) (lf 16711885001)) (node (lf 115457101795695841518534718) (lf 1044957720505810986) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 33537051025429) (lf 1144021519816441908) (lf 1098968479770247204) (lf 33537051025429)) (node (lf 1144019321196298398) (lf 954849988058611742) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 942183) (lf 9372062981116543303732) (lf 942183) (lf 942183)) (node (lf 3326251) (lf 8707502788712033533960) (lf 3326251) (lf 3326251))) (node (node (lf 31338833158153) (lf 819738698689249304) (lf 7674647265562168016932) (lf 31338833158153)) (node (lf 13758980235) (lf 9150539910550412492830) (lf 13758980235) (lf 13758980235)) (node (lf 1117020816129425608) (lf 9150593979034708475980) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539287) (lf 8707908112678497615880) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204359) (lf 3260777) (lf 7010429357724455305228) (lf 1204359)) (node (lf 59926403964965) (lf 9150296712871999160344) (lf 9003056033251550101540) (lf 59926403964965)) (node (lf 114912724033677) (lf 113254932529192) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 1004392885984198664) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476787339) (lf 10939121692) (lf 7674728317161321299980) (lf 11476787339)) (node (lf 99517816152213) (lf 8265060162915189489688) (lf 1062957271447273528) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 900819985864507436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 90170691674148) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080579607) (lf 107214463729708) (lf 882793497827508244) (lf 2080579607)) (node (lf 138001528610987) (lf 1116991671687872540) (lf 138001528610987) (lf 138001528610987)) (node (lf 1827019) (lf 1008918473160097838) (lf 1827019) (lf 1827019)) (node (lf 3547567) (lf 950367286131720252) (lf 3547567) (lf 3547567))) (node (node (lf 10805829785) (lf 954865386523361338) (lf 846774597218435122) (lf 10805829785)) (node (lf 117111747289221) (lf 954849988058660894) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 9371900852629469298742) (lf 7315693637) (lf 7315693637)) (node (lf 3227961) (lf 738665109437841416) (lf 3227961) (lf 3227961)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 6125057699778824273932) (lf 4630618117)) (node (lf 34637770711055) (lf 900803493190008856) (lf 7674692302657953431590) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 927841584031383592) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958125) (lf 1062972116733624328) (lf 1958125) (lf 1958125))) (node (node (lf 13691363460) (lf 136352529055772) (lf 1062937482520002574) (lf 13691363460)) (node (lf 34638307680295) (lf 819741997224149020) (lf 9003056046445689634876) (lf 34638307680295)) (node (lf 1777815) (lf 954873077803057196) (lf 1777815) (lf 1777815)) (node (lf 1121531563521933528) (lf 122606552809508) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330428896601853558792) (lf 123158389325868) (lf 6936777493816350752788) (lf 10330428896601853558792)) (node (lf 4094074925) (lf 1144016568389681180) (lf 4094074925) (lf 4094074925)) (node (lf 761941) (lf 7822239241346715402292) (lf 761941) (lf 761941)) (node (lf 3473689) (lf 1071986467847127148) (lf 3473689) (lf 3473689))) (node (node (lf 88253503491431971867082756) (lf 927853686511222860) (lf 1071960076145508412) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 7600878300367170224158) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 9150512904345811009594) (lf 1892455) (lf 1892455)) (node (lf 3293509) (lf 7674611221371986198536) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617368583) (lf 734173610880778264) (lf 8560036924712169029644) (lf 2617368583)) (node (lf 6863008549520194945170) (lf 1143997876691910680) (lf 7010609518202224869418) (lf 6863008549520194945170)) (node (lf 53331750395977) (lf 954875276826345512) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 1004406080392364044) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 149534520999944) (lf 918823944785068062) (lf 8707628892800135020558) (lf 149534520999944)) (node (lf 66524279136309) (lf 116553870016540) (lf 66524279136309) (lf 66524279136309)) (node (lf 8120967257) (lf 1117015860944044076) (lf 8120967257) (lf 8120967257)) (node (lf 1007677) (lf 1062972118746890278) (lf 1007677) (lf 1007677))) (node (node (lf 2080612379) (lf 819754099167117364) (lf 9003074038853966594068) (lf 2080612379)) (node (lf 69823216607263) (lf 1117009263874179100) (lf 69823216607263) (lf 69823216607263)) (node (lf 1826975) (lf 7822338320538517733428) (lf 1826975) (lf 1826975)) (node (lf 3195173) (lf 8707493781512778776584) (lf 3195173) (lf 3195173))) (node (node (lf 127005875298439) (lf 1117009268907638868) (lf 8707610890496253411364) (lf 127005875298439)) (node (lf 128107132035209) (lf 9150485867354883948574) (lf 128107132035209) (lf 128107132035209)) (node (lf 13282196222757368004648) (lf 8265096218100487585864) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3457359) (lf 8707709954294892953608) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79791760605869319544422404) (lf 918841536568459288) (lf 855760899175546892) (lf 79791760605869319544422404)) (node (lf 33538930286629) (lf 9371765728147973521432) (lf 1098976173398360114) (lf 33538930286629)) (node (lf 942163) (lf 112155286683692) (lf 942163) (lf 942163)) (node (lf 1117027414004498612) (lf 1004407180038225934) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46732801187861) (lf 98966985670696) (lf 8707718964792682594318) (lf 46732801187861)) (node (lf 33539064487979) (lf 100059182383132) (lf 33539064487979) (lf 33539064487979)) (node (lf 761939) (lf 1116992771199516718) (lf 761939) (lf 761939)) (node (lf 1148555360443547838) (lf 1071979318270083114) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10478164998020038606868) (lf 900827140072210486) (lf 846768000148668454) (lf 10478164998020038606868)) (node (lf 1548449) (lf 86864505962526) (lf 1548449) (lf 1548449)) (node (lf 1990885) (lf 9150422830154240180278) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 666607515399782408) (lf 3457327) (lf 3457327))) (node (node (lf 10920940888539839889416) (lf 927825091356753944) (lf 936838887815708708) (lf 10920940888539839889416)) (node (lf 44535388921925) (lf 9372062969021915398174) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181262891) (lf 9150539936938691559502) (lf 7181262891) (lf 7181262891)) (node (lf 3473755) (lf 6272532573176966791180) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335435) (lf 3162479) (lf 747685508469276684) (lf 1335435)) (node (lf 33538124849165) (lf 810731499300388888) (lf 8560054953404329705510) (lf 33538124849165)) (node (lf 130306960629901) (lf 139646432821288) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438291535) (lf 74772361183240) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 100066497314844) (lf 8707908114877520871436) (lf 1155085)) (node (lf 134702859460773) (lf 9150512885654113337368) (lf 1099008059235991608) (lf 134702859460773)) (node (lf 729159) (lf 1008906378532012076) (lf 729159) (lf 729159)) (node (lf 66528440393785) (lf 122607493185586) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10268893331) (lf 107214866432044) (lf 6567779561946705330196) (lf 10268893331)) (node (lf 9224227824150620029098) (lf 918834384642424860) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056403) (lf 1008919572671741998) (lf 2056403) (lf 2056403)) (node (lf 3244301) (lf 1062972120223285308) (lf 3244301) (lf 3244301))) (node (node (lf 123156108132504) (lf 1116994973108994106) (lf 1098976176351641650) (lf 123156108132504)) (node (lf 8412634141899923931268) (lf 6715425577628246376478) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 7600959380553625829434) (lf 6778560549) (lf 6778560549)) (node (lf 3440955) (lf 8560027915313891016712) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 6936714439023520940044) (lf 9463472261)) (node (lf 11142112669538808283150) (lf 1008889885857513496) (lf 9002857875967457067046) (lf 11142112669538808283150)) (node (lf 8781650092566125297862) (lf 1144014369366392872) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906709713) (lf 950340894631034892) (lf 15906709713) (lf 15906709713))) (node (node (lf 5301985295) (lf 107212987236382) (lf 6272631653468280750094) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 927828389891653660) (lf 9003056047545201262654) (lf 93696104730989123407757334)) (node (lf 2023647) (lf 927853678659469356) (lf 2023647) (lf 2023647)) (node (lf 136905708339416) (lf 1044957720103157796) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10330573028832560988168) (lf 139651063988268) (lf 846758097833099284) (lf 10330573028832560988168)) (node (lf 12685107381) (lf 1117002666804314140) (lf 12685107381) (lf 12685107381)) (node (lf 761885) (lf 7527109350565335220276) (lf 761885) (lf 761885)) (node (lf 3391773) (lf 5239505895649074839560) (lf 3391773) (lf 3391773))) (node (node (lf 88255274414894044026257412) (lf 1008918479804039244) (lf 1044942876427747396) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 9371765731446508404766) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 9150593969139103825978) (lf 6912794663) (lf 6912794663)) (node (lf 3408201) (lf 7674647250169005228040) (lf 3408201) (lf 3408201)))) (node (node (node (lf 13355786375) (lf 89620398571544) (lf 6936741460621285212172) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 7527082313574408159256) (lf 8707709972986590625834) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 954876376337989672) (lf 114912858317001) (lf 114912858317001)) (node (lf 66528305913909) (lf 1044957718492545036) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 149538950184968) (lf 954849988058570782) (lf 936826793187803150) (lf 149538950184968)) (node (lf 31339638497305) (lf 3087368220) (lf 31339638497305) (lf 31339638497305)) (node (lf 8120901657) (lf 837768490630152238) (lf 8120901657) (lf 8120901657)) (node (lf 892989) (lf 122606955462698) (lf 892989) (lf 892989))) (node (node (lf 3959676955) (lf 918841538447507508) (lf 90170691354660) (lf 3959676955)) (node (lf 17114325179) (lf 1144050653250650140) (lf 17114325179) (lf 17114325179)) (node (lf 123709890896033) (lf 8265069185507607035956) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162407) (lf 6124958618387998687240) (lf 3162407) (lf 3162407))) (node (node (lf 1035927981061849222) (lf 1144037461594194016) (lf 7010528450110397169700) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 8265060166213724373022) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196222757233557544) (lf 9371954905720602493000) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3424597) (lf 7674701293364533772296) (lf 3424597) (lf 3424597)))) (node (node (node (lf 109960357789828) (lf 954870333587488792) (lf 1098955282677432332) (lf 109960357789828)) (node (lf 64325255864357) (lf 7822257240352062128152) (lf 9003056040948131495986) (lf 64325255864357)) (node (lf 1990867) (lf 136347495284780) (lf 1990867) (lf 1990867)) (node (lf 1117027413064843444) (lf 1062972117136277518) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 117108257235091) (lf 107214866432040) (lf 8560226076996030562318) (lf 117108257235091)) (node (lf 94905178124558541550665754) (lf 113254932529180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778315) (lf 927843783054671918) (lf 778315) (lf 778315)) (node (lf 1040505) (lf 1044951123972915250) (lf 1040505) (lf 1040505))) (node (node (lf 1302559) (lf 927848737836482614) (lf 1062940782262845478) (lf 1302559)) (node (lf 1614019) (lf 900806791724892190) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 7822320307239519846454) (lf 1990887) (lf 1990887)) (node (lf 3309875) (lf 765699906710355976) (lf 3309875) (lf 3309875))) (node (node (lf 90067113590792198824411146) (lf 1143997876691763224) (lf 1098968476816965668) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 102258474057768) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 9372062995410194464846) (lf 15906726059) (lf 15906726059)) (node (lf 3375457) (lf 7231763265011608305676) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 9002650696090946486284) (lf 77978150488493595035746308)) (node (lf 102266058326154) (lf 6715326495137909162008) (lf 8707709969688055742500) (lf 102266058326154)) (node (lf 100344237589254090412032012) (lf 123151745122344) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15772246187) (lf 630578720192692232) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 1144021517937393688) (lf 8707709956493916209164) (lf 2885787659)) (node (lf 64324987297813) (lf 7600959361861928157208) (lf 1044938474622779448) (lf 64324987297813)) (node (lf 102762089264516544363790356) (lf 918833285130780716) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712130803) (lf 950362885400789012) (lf 16712130803) (lf 16712130803))) (node (node (lf 810731505810817156) (lf 123158389325864) (lf 9003074035555431710734) (lf 810731505810817156)) (node (lf 103916399648939) (lf 819754091852234780) (lf 103916399648939) (lf 103916399648939)) (node (lf 1007643) (lf 927851479636181038) (lf 1007643) (lf 1007643)) (node (lf 3162371) (lf 127557509644344) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572064459407374) (lf 1116999922186387510) (lf 882798996190953514) (lf 86441664369572064459407374)) (node (lf 97926681115943860034904130) (lf 1116979577059901470) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990851) (lf 8265060179407863906358) (lf 1990851) (lf 1990851)) (node (lf 3522869) (lf 882793497022201864) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1089541) (lf 3309941) (lf 855771899526365196) (lf 1089541)) (node (lf 11068532865973856010252) (lf 1008889885857480728) (lf 855775192826708006) (lf 11068532865973856010252)) (node (lf 8707854107422429315212) (lf 954862082686615592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943823) (lf 855758701561626632) (lf 16040943823) (lf 16040943823))) (node (node (lf 42334217805837) (lf 112163272884252) (lf 738678309348737038) (lf 42334217805837)) (node (lf 1098981675319574676) (lf 9150593950447406153752) (lf 8707746011679214305340) (lf 1098981675319574676)) (node (lf 581655) (lf 927843783054671916) (lf 581655) (lf 581655)) (node (lf 66528306077753) (lf 104464342736958) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 113260637044780) (lf 6567788569145960087572) (lf 12282159251)) (node (lf 1548349) (lf 1144014369366392860) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 1144030862041055278) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522833) (lf 1062972120357503038) (lf 3522833) (lf 3522833))) (node (node (lf 1351843) (lf 954873083104755784) (lf 129753110380600) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 7822230222052832739358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 7600977394952135344186) (lf 16443613413) (lf 16443613413)) (node (lf 3277119) (lf 7010510420318724866056) (lf 3277119) (lf 3277119)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 8781388846397831544844) (lf 11074117765)) (node (lf 92484965266054652776169490) (lf 837753097467314200) (lf 9002812842170206535722) (lf 92484965266054652776169490)) (node (lf 1712209) (lf 1144016568389681192) (lf 1712209) (lf 1712209)) (node (lf 1990771) (lf 1004392886252634124) (lf 1990771) (lf 1990771))) (node (node (lf 113260302033034) (lf 810737553727979550) (lf 6272640660667535507470) (lf 113260302033034)) (node (lf 855784546461073558) (lf 2953117724) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798002143725928598) (lf 954876376337989676) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833403) (lf 1004396186532397094) (lf 8523833403) (lf 8523833403))) (node (node (lf 720660063086346376) (lf 112163272884270) (lf 7010609506107596963860) (lf 720660063086346376)) (node (lf 69823216705591) (lf 1117004865827602460) (lf 69823216705591) (lf 69823216705591)) (node (lf 794719) (lf 9371783757939645825076) (lf 794719) (lf 794719)) (node (lf 3359007) (lf 6272523563778688778248) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682161262724) (lf 1117005970372755534) (lf 1099005863165591656) (lf 1026919682161262724)) (node (lf 128107132035271) (lf 8264979101420431556638) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911015) (lf 8265060189303468556360) (lf 16040911015) (lf 16040911015)) (node (lf 3391821) (lf 1044909887320424456) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 878300893584719896) (lf 8781415867995595816972) (lf 13356032135)) (node (lf 64325255864371) (lf 9371756720948718764056) (lf 8707908131370195288106) (lf 64325255864371)) (node (lf 15101206735) (lf 1117015860944044072) (lf 15101206735) (lf 15101206735)) (node (lf 136905641320629) (lf 122606285078542) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12013707411) (lf 1008913529518686238) (lf 7231970431693979353102) (lf 12013707411)) (node (lf 11511308765289750364184) (lf 112155286667292) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 15101272265) (lf 1008905279020367918) (lf 15101272265) (lf 15101272265)) (node (lf 8523800687) (lf 950367284923760682) (lf 8523800687) (lf 8523800687))) (node (node (lf 12550627467) (lf 1116991674574110772) (lf 1044925284241702948) (lf 12550627467)) (node (lf 140200551866551) (lf 837756396002148382) (lf 140200551866551) (lf 140200551866551)) (node (lf 1013431976714698912) (lf 9371900851529957670964) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162411) (lf 7010402333927667777544) (lf 3162411) (lf 3162411))) (node (node (lf 31338833174537) (lf 83565836730392) (lf 9002776810074652622884) (lf 31338833174537)) (node (lf 5302231115) (lf 9150512888952648220702) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 8265096220299510841420) (lf 15638241481) (lf 15638241481)) (node (lf 3408215) (lf 8707800026287440527368) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3342691) (lf 6567707499954620760076) (lf 1335429)) (node (lf 1053944578863022218) (lf 7600770210677578252312) (lf 8781505953182282924068) (lf 1053944578863022218)) (node (lf 114912724082829) (lf 100059182383144) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 950337595827666952) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476770955) (lf 13086556188) (lf 8707718963693170966540) (lf 11476770955)) (node (lf 103915996995749) (lf 9371846792941266337816) (lf 936853181466918968) (lf 103915996995749)) (node (lf 134704470204565) (lf 1116991671687872556) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 1098994317488193556) (lf 17114783987) (lf 17114783987))) (node (node (lf 954862087049461892) (lf 10939121708) (lf 801728704534691860) (lf 954862087049461892)) (node (lf 138001394393259) (lf 927840484519739420) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810635) (lf 1144024264971190318) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 130856849883192) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627843104910) (lf 918836589504331834) (lf 1071950180540858410) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 837756396002197534) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315726437) (lf 9150512902146787754038) (lf 7315726437) (lf 7315726437)) (node (lf 3506487) (lf 1098966279136378888) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 1062937482385784844) (lf 4630585349)) (node (lf 34637770743823) (lf 810731499300421656) (lf 1098969576328593446) (lf 34637770743823)) (node (lf 61028197556239) (lf 837769590141796392) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144045712696983758) (lf 1004417075240370184) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 112159649513604) (lf 123156241842204) (lf 846764700405825550) (lf 112159649513604)) (node (lf 34638441930803) (lf 86864371630108) (lf 8781587031169715273788) (lf 34638441930803)) (node (lf 1827033) (lf 1144016568389681196) (lf 1827033) (lf 1827033)) (node (lf 113643491687329514818043960) (lf 1004393987374891044) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6715326495144419672198) (lf 123151745122339) (lf 6936741465019331723284) (lf 6715326495144419672198)) (node (lf 4094124077) (lf 954865381221548060) (lf 4094124077) (lf 4094124077)) (node (lf 794717) (lf 6863008549512073887796) (lf 794717) (lf 794717)) (node (lf 3375385) (lf 1062977070374420584) (lf 3375385) (lf 3375385))) (node (node (lf 1351717) (lf 1117002669690388552) (lf 936852087324147772) (lf 1351717)) (node (lf 15503843527) (lf 6863008537417445982238) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 9371864826031473524794) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 765686707202113544) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 3178881) (lf 6936723446222775697420) (lf 13221798021)) (node (lf 133602945179827) (lf 954846689523777560) (lf 1044928579018096682) (lf 133602945179827)) (node (lf 53331750412361) (lf 1008916274136809512) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846348531) (lf 116007872430092) (lf 16846348531) (lf 16846348531))) (node (node (lf 5435940877) (lf 878304192522305566) (lf 765690005736996878) (lf 5435940877)) (node (lf 1107989974220062870) (lf 102258474024988) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901717) (lf 1008922871206674476) (lf 8120901717) (lf 8120901717)) (node (lf 16846315707) (lf 1004407181648838694) (lf 16846315707) (lf 16846315707))) (node (node (lf 972865490711134344) (lf 123158389325870) (lf 9002857866071852417044) (lf 972865490711134344)) (node (lf 34638307647519) (lf 1117005965339246620) (lf 34638307647519) (lf 34638307647519)) (node (lf 1843423) (lf 9150485879449511854132) (lf 1843423) (lf 1843423)) (node (lf 3490079) (lf 7010393326728413020168) (lf 3490079) (lf 3490079))) (node (node (lf 88859811084653856798556166) (lf 1117009263874179107) (lf 6936723459416915230756) (lf 88859811084653856798556166)) (node (lf 128106595131529) (lf 7600959365160463040542) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 8265069196502723313736) (lf 1908841) (lf 1908841)) (node (lf 3359055) (lf 7231970428395444469768) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4899151881) (lf 878304192119652376) (lf 7674647252368028483596) (lf 4899151881)) (node (lf 29140480991253) (lf 7822239225953552613400) (lf 936846584397103154) (lf 29140480991253)) (node (lf 15101206729) (lf 100059182383148) (lf 15101206729) (lf 15101206729)) (node (lf 136905641074869) (lf 122605076414478) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29139004497941) (lf 13086588968) (lf 8781496933888400261134) (lf 29139004497941)) (node (lf 34638710399027) (lf 136347495268380) (lf 34638710399027) (lf 34638710399027)) (node (lf 14564270233) (lf 918834384642424878) (lf 14564270233) (lf 14564270233)) (node (lf 140204578824383) (lf 1062965521945559082) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 33537050976269) (lf 837769597188259894) (lf 765703206855852070) (lf 33537050976269)) (node (lf 1564861) (lf 1008893184392364062) (lf 1564861) (lf 1564861)) (node (lf 106994141370981130044981282) (lf 7527109351664846848054) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457325) (lf 8781289765007005958152) (lf 3457325) (lf 3457325))) (node (node (lf 57728185999397) (lf 837753097467166744) (lf 9002812838871671652388) (lf 57728185999397)) (node (lf 15772278987) (lf 9371900839435329765406) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 9371954907919625748556) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 9003074032256896827400) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 7674512144379207122956) (lf 1335431)) (node (lf 33538124898317) (lf 9371657641756916432920) (lf 9003074047650059616292) (lf 33538124898317)) (node (lf 121510062301325) (lf 116553870065704) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307833233612) (lf 950352988990685192) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13624270987) (lf 13086605340) (lf 8560172032700990390284) (lf 13624270987)) (node (lf 134702322573477) (lf 9150503878454858579992) (lf 1044949469739221048) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 918834384642424876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 122606553661476) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910023) (lf 100066497314860) (lf 1044923084413141012) (lf 1677910023)) (node (lf 102816351084699) (lf 1144013269854748700) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056415) (lf 1117004865827602478) (lf 2056415) (lf 2056415)) (node (lf 3293449) (lf 1044951124644003900) (lf 3293449) (lf 3293449))) (node (node (lf 123705863954585) (lf 954870335869190202) (lf 855781796473192498) (lf 123705863954585)) (node (lf 125907840311429) (lf 1008893184392413214) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693605) (lf 9150593966940080570422) (lf 7315693605) (lf 7315693605)) (node (lf 3277113) (lf 6936714436824497684488) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 6272631652368769122316) (lf 2483200005)) (node (lf 61027123585063) (lf 918817891967926296) (lf 8560136018197622521894) (lf 61027123585063)) (node (lf 100949364644900102929432590) (lf 954863182198259752) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040927441) (lf 1071979315988381704) (lf 16040927441) (lf 16040927441))) (node (node (lf 1171471) (lf 139648916504604) (lf 1071944681774759950) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 837756396002066460) (lf 8781713131959281877052) (lf 93694038668630720082395158)) (node (lf 1728711) (lf 1008916274136809516) (lf 1728711) (lf 1728711)) (node (lf 136905708437736) (lf 950362886474530852) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10330573011789929414664) (lf 136350381572140) (lf 7674647256766074994708) (lf 10330573011789929414664)) (node (lf 4094074909) (lf 918844280247222300) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 8264961099116549947444) (lf 6241820701) (lf 6241820701)) (node (lf 3490073) (lf 1071986468652433516) (lf 3490073) (lf 3490073))) (node (node (lf 88255274414894044227608610) (lf 954875282128011340) (lf 1098981673909780540) (lf 88255274414894044227608610)) (node (lf 40136939708425) (lf 7822239229252087496734) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 8265096210403906191418) (lf 7449944167) (lf 7449944167)) (node (lf 3342661) (lf 8560054936911655288840) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 878288798956634136) (lf 8781397853597086302220) (lf 9597689991)) (node (lf 8929061901273753084066) (lf 6715425574329711493144) (lf 7231970447087142141994) (lf 8929061901273753084066)) (node (lf 5436448841) (lf 1008918473160097832) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 1004407179904008204) (lf 2007157) (lf 2007157))) (node (node (lf 1225023080049508360) (lf 918841536971112478) (lf 8781451897892126474254) (lf 1225023080049508360)) (node (lf 31339772715033) (lf 123151745089564) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288921) (lf 1144037459110920236) (lf 6510288921) (lf 6510288921)) (node (lf 8255283261) (lf 1071979318001647654) (lf 8255283261) (lf 8255283261))) (node (node (lf 1946378259) (lf 837768497676632116) (lf 747687708834709540) (lf 1946378259)) (node (lf 11732696719070832541742) (lf 1144030862041055260) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1843297) (lf 9150503893848021368884) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 8781280757807751200776) (lf 3227941) (lf 3227941))) (node (node (lf 100066766635142) (lf 1144030866671910996) (lf 6567806592340562624548) (lf 100066766635142)) (node (lf 128107668906121) (lf 9371846796239801221150) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282128667113555558440) (lf 9150539933640156676168) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3539279) (lf 8781496930589865377800) (lf 3539279) (lf 3539279)))) (node (node (node (lf 110511187370119) (lf 927831143637172248) (lf 936825693676175372) (lf 110511187370119)) (node (lf 33538930286613) (lf 7379535382582227583000) (lf 7010609522600271380530) (lf 33538930286613)) (node (lf 679955) (lf 113254932529196) (lf 679955) (lf 679955)) (node (lf 1117027414004367540) (lf 1004417075643023374) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 83418980840614172431630340) (lf 100066497314856) (lf 9002866869972572291086) (lf 83418980840614172431630340)) (node (lf 33539064487963) (lf 102258474074140) (lf 33539064487963) (lf 33539064487963)) (node (lf 761931) (lf 1144014369366392878) (lf 761931) (lf 761931)) (node (lf 1148555359906676926) (lf 1098994318964588586) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10478164998020038606860) (lf 918834390481076278) (lf 855775199403425830) (lf 10478164998020038606860)) (node (lf 12752224416) (lf 810734797835304990) (lf 12752224416) (lf 12752224416)) (node (lf 1876163) (lf 9371783759039157452854) (lf 1876163) (lf 1876163)) (node (lf 3162419) (lf 6936642379230459625480) (lf 3162419) (lf 3162419))) (node (node (lf 1400875) (lf 954846689523630104) (lf 1044925280483213348) (lf 1400875)) (node (lf 59928551710789) (lf 3087368232) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 9371900865823608832078) (lf 16040960235) (lf 16040960235)) (node (lf 3490139) (lf 639588116658765836) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 765699906978791436) (lf 1597579)) (node (lf 59927477723173) (lf 819738698689347608) (lf 801731996895559718) (lf 59927477723173)) (node (lf 8707854109071898132676) (lf 819754091852234792) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438094895) (lf 116007603994632) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1946263557) (lf 107214597963804) (lf 9003056020057410568204) (lf 1946263557)) (node (lf 134702859460757) (lf 9371873814539030609944) (lf 8707718990081450033212) (lf 134702859460757)) (node (lf 974937) (lf 1116992771199516716) (lf 974937) (lf 974937)) (node (lf 8121147449) (lf 14161281080) (lf 8121147449) (lf 8121147449))) (node (node (lf 10671562903) (lf 109962102112300) (lf 738671706507608084) (lf 10671562903)) (node (lf 9224227824150620029082) (lf 927841584031383580) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728667) (lf 1117005965339246638) (lf 1728667) (lf 1728667)) (node (lf 3375377) (lf 1071979319478042684) (lf 3375377) (lf 3375377))) (node (node (lf 303139) (lf 1116999922454822970) (lf 103364830920760) (lf 303139)) (node (lf 8412670170696942895236) (lf 6862999530218191224862) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 7822320309438543102010) (lf 15906709733) (lf 15906709733)) (node (lf 3473723) (lf 8707601867903835865096) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 7010501415318493364236) (lf 10000343173)) (node (lf 11142328850567594819598) (lf 1116976278525018136) (lf 8707908129171172032550) (lf 11142328850567594819598)) (node (lf 8191291231262545068174) (lf 900822184887795752) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941737) (lf 87970326142988) (lf 1941737) (lf 1941737))) (node (node (lf 43433863667727) (lf 89620801224734) (lf 738668407972724750) (lf 43433863667727)) (node (lf 93696104730988573316399126) (lf 954849988058529820) (lf 9003074061943710777406) (lf 93696104730988573316399126)) (node (lf 1826967) (lf 954875276826345516) (lf 1826967) (lf 1826967)) (node (lf 136905574121688) (lf 1062965521542905892) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10330573028832560971784) (lf 98966985670702) (lf 855765297222058004) (lf 10330573028832560971784)) (node (lf 12685099188) (lf 1144024264971190300) (lf 12685099188) (lf 12685099188)) (node (lf 15101305045) (lf 7600896326860307644468) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 5460866824533992112136) (lf 3440925) (lf 3440925))) (node (node (lf 125906229436549) (lf 1117004870861127756) (lf 1062957274937262148) (lf 125906229436549)) (node (lf 99135754527527676485877828) (lf 7379535385880762466334) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 9371954898024021098554) (lf 16040927463) (lf 16040927463)) (node (lf 3424585) (lf 846751500763332616) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10134610055) (lf 107212584615960) (lf 7010528436916257636364) (lf 10134610055)) (node (lf 1482805) (lf 7600869289869380583448) (lf 8781496949281563050026) (lf 1482805)) (node (lf 123709085573325) (lf 1144027563506122792) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852564565) (lf 1062965519932293132) (lf 7852564565) (lf 7852564565))) (node (node (lf 3422724115) (lf 954852741804097566) (lf 1044913185855307790) (lf 3422724115)) (node (lf 66524279119913) (lf 98959536521244) (lf 66524279119913) (lf 66524279119913)) (node (lf 15101272277) (lf 900818886352863278) (lf 15101272277) (lf 15101272277)) (node (lf 7852630077) (lf 950362886877184042) (lf 7852630077) (lf 7852630077))) (node (node (lf 10671579283) (lf 927848737702264884) (lf 846766900637040676) (lf 10671579283)) (node (lf 12819292319) (lf 86864371712030) (lf 12819292319) (lf 12819292319)) (node (lf 123709622460577) (lf 9150512901047276126260) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211559) (lf 6272532570977943535624) (lf 3211559) (lf 3211559))) (node (node (lf 1035927981061849222) (lf 1144037463741677664) (lf 7674611236765148987428) (lf 1035927981061849222)) (node (lf 8560262138234951729288) (lf 9150503881753393463326) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712016103) (lf 9372062992111659581512) (lf 16712016103) (lf 16712016103)) (node (lf 3473749) (lf 8707718961494147710984) (lf 3473749) (lf 3473749)))) (node (node (node (lf 900803497552822404) (lf 1008895936929988632) (lf 7010609501709550452748) (lf 900803497552822404)) (node (lf 64325255864341) (lf 8264979098121896673304) (lf 9003074055346641010738) (lf 64325255864341)) (node (lf 1728659) (lf 139646432821292) (lf 1728659) (lf 1728659)) (node (lf 2023543) (lf 1098956382189281294) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190661) (lf 109964249595944) (lf 8707800029585975410702) (lf 99516071190661)) (node (lf 94905178124558541550600218) (lf 116553870065692) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778267) (lf 954865381221548078) (lf 778267) (lf 778267)) (node (lf 1040481) (lf 1062965522482430002) (lf 1040481) (lf 1040481))) (node (node (lf 10551960965571011592206) (lf 954863187500105782) (lf 801734202898137130) (lf 10551960965571011592206)) (node (lf 1630403) (lf 918821190502809630) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 8265042165009354391606) (lf 1892547) (lf 1892547)) (node (lf 3326259) (lf 801728703729385480) (lf 3326259) (lf 3326259))) (node (node (lf 90068884478223274941366282) (lf 711652306692849688) (lf 7010609514903689986084) (lf 90068884478223274941366282)) (node (lf 59928820162573) (lf 109955994976296) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 9150593983432754987092) (lf 16846282987) (lf 16846282987)) (node (lf 3408225) (lf 7674485122781442850828) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p40289 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x69c03193191fc606fc9a393231f6a1e8c7ee8051038a00240ed81d70b8a0ab41608fe51f7a164406f870b05ea3f4414e8feb09061a9c324933d04951c2e03193231f6a1e8c7ee81a700a2071400481db0b8e3fa42f981d705823ef40238f51010e0ab49a381bf0f623de4996881b053a1de47e8870b042e1da410047a380c64d1c3d181be80a31ec47bc85af1fd6018c98c85a507ba4ce47e28fe50d4e16342b893231f6a4d1c0df8fe300720de40d381d903b601440308f6901124d049a18fdd05823ef406f8649000e198c4118706a6830ab43d88f790b5e3fac03193190b4a0f7499c8fc51fca1a9c2c69347037e1e8c7ee82c126814c8e0d39345038a15c42b99322a68f06fc0d381a3034a3ed47de9345038a15c42b981d9049a08229a2c0090016076c2bd820aa6870bc417d9342837f4c647f181a7038606fc0e053439f7a0a3c7e853419f7a192440d933d8cc61ddc411c82f10454cd600481d68f471ec43d18feb266a4cb6153931386ea3e223d1c7b11ef23f140d385af038a070c0058047052e0a747a88fbd1fa205bc06f82ef055e091c3bb87090f460cec11182171fce3ed4643c5fd0415018e0d393131fd616bc0318fd1053a070a40dc0df048d02a6114881b1f69018e7d4806301523ed43d88f79190e3d440b7932d26263fac2d7932b834e4caa3bdc70d0ef54cb60d38fdd1036082c2fe8fe704462b7240dc237046a206a643d3131fd61c762d781fd834e07f238dc20b0c063fa2054c0631fba3ea49898feb0b5e06843d88f79034e08a417880a91ea207f602381c4815305bc0438217067607f499787a280c74c4c7f58fa903421ec47bc8fc5265a3f9c99e8fd100c63ed410c9341004e011c0278f511fc6108c0b780870b2a100c643871d01523ef438d80df05620bd43848777048d4d069898feb0b5e4cfe0d381c480c74c4c7f5932d267a3f442d78fa9034e07147f381a70016011c027820b1ea23f8c21186030806088c0318fe8a67b3f9c2d781a7053a07240058047009e3d447f184230806321c10d8fb5060a081a996d32d06de3f42996d33d26263fac2d78fa91f8a069c31f8fe503d21aac99f932d1f694cfe9898feb0b5e3ea40d087b11ef23f140d382171ea2011c0e482971f7a037c15882f5048e0b943c8c777105e1e4299ed3131fd616bc7d48fc50c7e18d47f28fe903d24ccc7da822d17ed4cce0d3932d8bfa082c995c00b03894c4e7d4932d26563ef41568fc505663f7499981a7051e4c4a99dc37d009e16c41ce53398902120c7f1933786fa013c2d8839ea65b4cb47d45335851e4cce36d8fd0a663138c24b532d9f8a4c647f18599265a3f943538fc503d216e42ea88150e1a1e5c172472d81ee1c46388872ca65b1ec47bc931926563ef40d385a5038a070c023828f1ea23f440b7932ca65f20bc3b3532d9fa23d447f1863f1fce108c201822315cd4cae0d087b11ef23f1406f86490562092c3bb870910464c647f1859909061a9433147b1834e012c3d88fe70b56072414d82a11fa24ca636d8fea87c706940f482b107c54c9e98793258eba1c2440885d487c70f8c002824aa647076c009820a8f634c843d8829b1fa14c86025931f834e0702214c4b5059d108e214850f08451ec6150931e8e3b00d41bc8295052e3de47f5816f090602a41c6871d10521ec298fc6df1fd54c6e326825a837f012c7bc80471ea2009c0058379034e15cc2c685ab0b5e06fc7f38feb0806120c1c687ad0f621c2438587670e3a082c7da81a30be2021c10d820101520bb40b7833f1fa14c660d3804f0b620712491c3731f11018e63a8923045a08e47da8f6900c6025410340638c063fa43038e2f040a31d498c931f1f5208dc7ee83111f7a4c8464b836726363314031861f087a32f2990c2b11f894c7e301860718ea4c642bd8923263b01840ed531b86ca030298ccfe91c5e3da4220823b197a3f7430f80bf198a0da45bf41bd8b2e00dc0de53178c0e026c1065315860e3f4240dcf691fd20254301820a8c2318443b3882f10354c4e181931184aa095c006857503914c3e0d180550456073a986c71f2617210c3a340c98b5a0e62063c0c70026032233cc64d052e19e2984ca6500de353a983c0530b72073a7f0c09b0a4d3ee632685a10ce53ece7d98fe11ede08bc7dc4fe1847608c47af4fb39f663d9c1198fe0a60b153c2af86f30a4210f23e0c8210f814c0e2a784e90ac94c062a7845f07d210fa97fc08f0155083e188825d0b02083a97ec6050415193e26385270c9e162c36586988d9f1b44367858aa5f7058401243e38b7207421eec3e309620f7297cc0b925f1180630085ff0a4d4be650180bd141d4bde277814e8bbb20dc3ed45db8bba15ac2ed52f58a6e121c979c17325e31f74416873ea5df14c40b9855b25db1cf441b87fea5d70f9c20352e989ce153c23192e70a1e158222ec55107520fa422e843ea5cf0ea42a78463087d4b9636686f688d3153c23485410ac14b8e1f4841ea5c31b34329825aa5bf180c10752dd827a4b6e3a388430e5d4b66278814ea5af1d3c403884a863b056c19482fc82a3181c293414782a212d40a3431b863a149418d52d58b6e17cc31152d3824a057c0c952d182c60632967c24305754b364b489670b154b2e08d8180a59302340488526a58f039c12c41b9833e06e2962c0450159) (ReplayFast.packedGroup 6 0x1f843fb81790912122c28483f9099613346008c0708d22ffa98ac4d108e64c529a9d353158d4da6346936789da17ac35e5353a6d22d7c9b38c0508e6152c02f86570a6e05549b886ff180e153c27493530aca1b0c2a08c0106ee0d041ac8bfb25961d1c3a48843106e1cec3ec87f102e6122c9b9c3f90a1121064218840a6e34da45af9367180a195c2a593650fb7055429b84730a9e4d4c0cd8a1909a2045424487db0fba20dc41687490e621cfc0bf813726df03340b95369a6d206649b2536d8d1a04ac9b5c24d05954da602f835b06ed4d9e9b3853f26c94d9e9b2866f17f23ea4563532986ca04ac9684fa9866e14f42a784e30a964d8c0cc819b16be28649b3856080bf017c602866f1f52301c99484e30a7e153c5fc8327158e14f40cc819b0ac22d7c50c854d26cf04540aa80ef02ea1cf441b874902fe02ec2338c029f53017c602866b0cca138c47688ef0dfe3ea46055329a652017c602866f067e4c44605936326cb1bfc603536389c614fc2b2436786ce08029b0c68d0cca138c1b086bd0dea1be42df85251c594d7e0ae86c50a9a046c121834505fa1e6c41b874903013ea63448fa8a6b30ea41f04835906e20d2994c54f0aa64c6c6034fe984860a2202fc473064e195c563853726523fa460384e926a64d5c5af81990aca15a4289854118024d6450c84d109123f740ad8bfd06b6063c968805f08de02c45ff808126bb028c9adc06f1e814d6608f814b031a0a7c1ad833ea6af2b1c9a984e90a6e11cc0aa8fdd091213442668a1917fe066c9aac46f0ad14d4e274853708e603ac0788a19033615940a581470ad21504262806b088e300435e85cf07aa2ffc2668385090a4d461e2934f8fb64d2e41b87bca66b03ac0788a191f3713c47cd532d905a1f72994c54f180e3fa67f4931b8dfe302a98ac48902724c4e3ed88370e613fa67f493118d9a1a247f5c55306ba1bd27f4cac717fa056c29b8473064e195c19f86670cda3ed450c8fe789a203c47f2c4891fbb1f74416873f02e93ed634488ed11de13c47d4cf790d793e6e0ca811f02953de634485530bbe162c36586250de538be091814a9c5b11e433586010b1538ae403874e9c5320dc39e492382461e9634a82ca8ecf05d43abc74710861cea39bc6890e3719bc36ac4e30d7117d626b855a882305840c6433b8a860e3c24943098b96172426342018d9a07fe34a86f483bb06a42e581dc837f16142bd805b03b506de4038736836b1ce43a9416d89da1ae205ac5a70c2d02164918084815302642934085815202140df8f5100a23e6c7158e2f016a3f44183830b06123ed410a8fe7082202c205ac08500a23e6c1088fb5015202140df8f51035a01447cd8307011e3f4410f8c871fcd02c6058800b016902167e280511f36021413a9312810b02a4042824d17f202a4042824d1fba3f140d680511f3607840f78fa91fca0e847b48fc500a23e6c0f08fa9035a06dc6368013045e08ec38d8fb4810b02a41768fdd1f8a06b47168e291fd22fec1598fa903fe097c19e8fd1036a1d4c3ab882f10521d9c3d2833b0a7a3fac7bc816f02da3d4406e86d50e3e210c3f78509266a01447cd819f25fe02ac7da80850bea08027f5c299265107fe7e281ad00a23e6c0ff8bf89fd33f140d680511f3607840f78fa926363f923b4c4f1029907fe13d827d1ef23fa47f541bd8bfa0822054cfdd1f8a06b40288f9b015207840f787691f523f947da83a11ed208bc0de8fd103fe0bc463841bd9f8a01447cd81ef1fca06f498840a99fba06b40548fb5262607fc1788bfc815306b47ee80a9262a4c4e9898fd0815306b45fb8207041202a4009857b03b63ea23b4cfc5035a01447cd81e103de3ea47f285c526a107fe028932d1f3506f60288f9b26963f140d6819f03c23ea42e283a11ed24d3c9a88fb50be2022411781ff0ed220a43ab81bd1ef20a4419f5351840e004c0ed534f80a23e6c10a82211f6a3d449a6c08f040d4d2e7e280511f3609ec13e8f790f463faa160c1ad05824c6e2e281d88f4706b498d45f38b5a19d22cdc5f3046602240ff43a18b8a4c720dbcfc5035a01447cd81ef0f46076a0dac0511f36067c0db859b036a165c7f583a11fcd4c1625884b326094c6e073829926354d2629f8494a68f0254105534386f2100c1c647b58ff61ed20dfc0511f36084c10e81bea6831d743a9441188221074293533d81ce4ce602281068c431bac310531580a23e6c10e821f262a3d42996c21d0422087c7a88fb5262b3f9c04785fd04190eb61d680249fc70de4241838a8743169c0288f9b004e00ec01b80331fc63de47a8837d091e0e822cdc19f0b360a0c0db53118c7e3f9a0eec06703b93fa632692c68d7f193412b46b78d6e12cc35f482582ce059401247078e0e001a411c1a1056209221d0c41b07411dde1bc859909060e320e4c1a700960a6c0e44739905e1dda38ac7150e71203e29084248f630df41d0470d80ce131a384c7b3103e2092308c0df0c9206943d687b30e121c343bb872b104a092c33182db01ed07060d380470381021e2f881a3010e100c30847a38b8a3f92308c61103fd1de600a810e8edb069c988475d905e1d72389c1a7009e16c40e3470b8eda07562b78713101d06fe98a8fb480c7162c01281d50b16009434b812d059d0146028825f037d01463d88f791f8a)) (q (ReplayFast.packedGroup 6 0x4f4609193cf89ca052a9e6c5110a260c7a9e5c65909114ca62aa9328a79314f426e86591fc94f1e2a793b69fcf144c2858fe6a78b053c0a5803f26ad4f0e277814aa7830aec9dfc2fd0f171e2c3cdc8370f354ef6239838509094eee01e80ae8f13210c3c453b789d615923f2c8430fca12aa9d9c68f0d26162a600c54f08de139c2b04bff84d245725fdc8490fab20843ea4bf797f62b1c600805f18122fdc9db8b5f02364eca5fbc05f18124edc5af854d02aa046c9b98c070336286416d8bff0e5e210c3a392cb069e2fda5ffc05f181213742a7813d027201bc0788bff180a11bc29f8560a77301bc09e53b780be30240cc8703180d300e051806f1e9530065638bfb00be30246018b5f023630049d9d373180e13ac26f8a19276630129dac0f1027130069b98c070193153c563805f181223bc2b285690a7e15042378c05180202c45ff865901460e1481980c920514e5e051902ea59f1a0416a92ce98072b1c02f8c0917f6300c9cb8c0709d6137c50c8c0502324ece16d93b18a6e03c49d7c65926294e5e25a84b300be302438093991815300e2aa931b18160d8c601937380be1c0c604536386c6155436693a70de94c6e02f86fd1811300e60385650a22144c37a84c503190c76121831c892b040c24a43b788fa149a0b6c68d0d71017e0b68c0b0a96017c5638c0314320edc98d8c070a9e13a40cc86b916be12e4346815517f60d4c965874710861cec99a853d02e6028c60093498a8211b42b0533581d603c49a48c048fcf03bc19b81748fbb129c09b43b798062864563816d1816152c02f83b716be055498d8c070a9e13a49b185650d72301429485410d1a11cc07884d118021b0c5fd835325961d1c3a48843106e1cec3ec87f102e64dcc243473d80de04da1dbcc0314322b1c0b68c0b0a96017c2aa931b180e13a49b185650d721adc60285290cfe1a349d38473266a13445fd8bfd0232056c19881750e7a1cfc41b882d0e621f9c3ee81370956121c1db9396a63705b498d53ab8b4a070a968c55525a14d5e2aa835f26ae015c0c853578aaa0d7c9a9841102be0092601c4f1158e05b4605854b00be1ae425e868d17f64eac5af835302aa1b0c29e92cb0e9220dc3f886ff26ae301c602819b0aca15a4239854108ce142460083e718054eb6269845b0ab54eae0ca805f09e21ae4262814b029e00fc02f86b9097a131435b816d18161bfc60385650bd6144c0c593a980ae01f29d3c4bd098a4b461ad92d0a74b11e49a447518f561d429d1d19f236e09f48af478d905a1e329d0c139273f2004399c82d0e654e763309314a7231a2c343858aa71b12ac39788430fc905b6563805f0d121ae42748c070a8e13c450c816d180212c42768bff273a138c602852b26222ff42fa87ff106e1cf40ad938d272205d29cec553088e113c60183e9273718b421e53998aa60d8c0c685250de905b60b68ac6a6cb151c0ae855b0ffa210c08a834926c94e5e2f58bfea6e34dc43a3538f89ae151c0ae8083030105b6344805f271e05b45ff53958d961b242c5538f8d12017c35c938d0a7613242718c0508e60e1424385dd271d4e4e23e86c90ca94e46988833117f94e3e29d868900be1ffc35c84c909d213b46038bff0a8e11542ad538d8d12017c35c84f109c628640788c04a66311e4998538b88f2150c24a538988f21252248c38f09214e1e23c8490900b201c402538581ce09529bec17526c338a43984fb582aa04543b3818081074b6c09c4081810200240414f798bca3de235fc5cf0d790fe6333866d0b15017e1fc8c0b0d12154c35f86f906c6017c5af46bf87f2302c9888bfd0d7e1a242a9865711da23bc02f8b5f03320d8c0ca8ac7180e1bd450c853d02b60cc432584d71fca3014335937880bf017c56347db82ba15340c0834917ed017e1fc8c0b26222ff40ae833126c21f6c602866f00bd1f6e1fc8c0b26222ff4198853d02ba153435f86570fb6301c265874f01ea03c45fc8a190cce19b47da53618a7a195c26484f109c628646028fe581e21d3e2398fe480bf0fe4605931117fa1b14344855300be23b44778bf90e9e1bd4288864b26fa2fec9b093838d7a168433d537d855a0d149be474f82ba15341a0836117f64b2c121874f063a201c3d046bf87f2302c35f8c072703154c27485690d121594288863b0de54dfe126831a8d7f1afc1a0805f06ed1afe35f8b5f07f2302c02f836306ed4df612f82570656090c93b46bf8a5e0fe4605931117fa05742a3868900be23b447786bf17f219bc333866d180a0ddc265836117f64b2c3a388430ffa156c7bc86bd09da116c5ff46bf97fa23b412f832b23560d845fd82430d7e46529bdc24d063d4de631293778c52162a9bac4f102954dc642187fca6cb1d1c0c053538aaa0d7c7f3c12b03193ea633f86bc9c5f13c471743f9958e0fe4602866f17f24d9429f8fa887f32b1c9a98bfd066214f41fc8a1902b6195c2398fe687f313c41fc8c0526af1bfc603854f0a7e066c2b2448b8a9e4d8a1fcd35317fa2b1c2458bf9065213c40ad86c70a96017c32b853701ea0fe440387a126ae2d7c0ca837706820d7c18e824317f54d5e32b935689174d4c5fe8ac702b6195c3378c050662122c5af9357a6ca153c9ab448b88e614d42788555266a065437f8c070ad23f742378489099a2ffa1fcc4730e86) (q (ReplayFast.packedGroup 6 0x4d5aa1bc6950de950d62d1839ca867137407893cb28634c4c09b541f8a7e137c2b0541d8d4a1222a0bc3e708614f8e298942aa75b09341634105a70e4e24082839ca737130435e5365809a0e729abd313090d4d162d18398a6870ea41ec53078a7e159297ac2d728394bbe400942a9fcb00fc02184929f6b04b4716c05d098d302e1c99386958f1f3c3e248438cca38b241bc549283d20c62789402905f1144563482d8a6e4f8a415c12b26ad20a62a68fb4904314dc7f2461184ce184240fc47325e920762a392ee90371a14605481989ae4d923f3c53d0fcd18862db8620810f086c043420f835a083a406c285282d202e232939a900f151c9d641bd835606f23fdc59526851fe60d2881a8f5707ac98346ed83564d12104c1a90411060e2a68182849706941254249834a0922123c1a5048d073e0d081ce83a706840e942038346080a1c4c37907110e2e1bc838a870f0de41c3438d86f20e32219c549086512262398488890b11cc24241878a9a061a0bfc54d02fd06162a681848873152c37644378a9210e221ac549086d10c62a484308377152421a419f833e06ea3b9c7ab0ee51e1e3d587868fdb201c3f64743900e1d0a3cac8290f291ebe41887ae8eab20c43aa47c990421f223b7c8210edd1c9641087248e5320b43944765905a1d923fbc82d10551fa641b87e88f8f20dc3e34783906e1e0a3f5c8430fd5038642180e08f33210c3cc47a98f5220623dbc7a90f6d0e9e3fd83a68e2f1fec38b47a7903e1e9a3cbc81f0f2d1cae40f872a8adf20bc2b74707905e1c1a3fac82f103915be405856e8fe720342b745098ff214223f8c7f50a111fbe3f985088fdb1fdc28447eb8fde14223f4c7f10a1112ae3f584aa8f731fb425547298fd212aa1d3c7b9074d038639480e0a85f16e40e8c1a103a150b608d81818a9a0602a15c4d70ab7151c2ad449189c2150c2485429823e0632a13c4f127f110462aa8410a70b06b49c2477780721dda2cdc1a30b354d1e0d59346a63b06a498e46798b5e19e297ec1ab25f94b962a992e4a5c306b497052df83564b7a0e3c1a7038d0e661be8398873f0df41cf465588fa19520e1c1a70385077e0d481de840f06ac10345678a9e159a2b2c54f0ac9158e2a785628ac3153c2b041db8352076a0ecc1a903b1075e0d481d6893311e424c449388f2124a24bc479092d0fc61c083f087370df41cd439d86fa0e7221fc551087d15a62a7856887670dfc1d94fbd83560822106c1ab0419082e0d5820a88831544220443d8aa210f2221c551088511162a884448df7154c37d46f38aa61bca37bc5530ded02160428fbc84b706b412d425d835a097212cc1ad04b109560d6825484af06b412b52c7835a4b1aa12c12325b106462aa8190831715540c5418d8aaa06320c7c555031d1bd62a986f48df3154c37c53db86ca4f6a9c9c68f27250e860d483a0a62f06ac98b446989ce11a2969c55525a5508e0218078a8431b2c36486291ef20fe435b41938aaa064a1d5c3ab098d507e0bf85050865507608c85f589ae151c09e939f0be94e3e08a938ea83700f403c54198a7e3002a0bc27f050e47c2a0ac6651ef1504e3cd8748a8230f24263540f82560b2aa06c2d702324c529aac54f09da4d52a05c6890d79502629e815b066205d29ffc66127fd1f2e40387caa80f195c35b53498a9e4d229a5c3a525d60f049a587c6a80b048c0a654038d121ae435e86671ef150069a783bea797137429e93caa7ff14f419b93e2a7fb4df409a53fb8a9a04540c053ab834e4eaa3dfc82d0f7d1d163d58744a7f31a3435e53f78d8e0d1c18e53f5814640aa563c071158d07fe2aa836b03fd4fce3e787ba890f11cc24353f1814605da9f7c0f126294fb603880dc958f2b1c06d87bf105a1c8a9f5c3a507854fa63e7871ea6e714ec9b9474f8a6e1d3a9f3c4f10d714f960d382a4a7c703d43a753e18d121ae2387c0f502e9071615281c5054d0af63a5878d0579001e00387fb0e1d4f5e08a8138a76f01b409e52cb8a9a0d4c96543678aa60d9a0e2c04b03894ed62a6834f25954e6e1d4939a8e4338a439047e1900e1f82393c7ab0e4d4cd639987228f9f210c3e7531b80da01c451a4c87807a02aa09fc1ab190d04d609f84a10269302e1a887da9813153c0cb93b6980f1ad49c98f78980b141c27c817497fb114c6634bf988a614c42a383e716be1c7c392884310421f3c4018433093a156a5fbc473099e03d432e85370911124623c849096bf028c22680d8867711e419d4ac78ba2136403883a508a20f0a50cc4b5098a1ae2477c68b0bbe1ad2476c5530d121bd2424c4d127691f6e0e682bc8eeb21243a3c8210ee912560788174819311e424a405f980e153c0648bf700be302447688ef2636302c34a819b03320d841008ac714322d7c37a86f917fa056c08a851d0d920cc429e93d727921f6c602874710861cec3f3817517f24cd43389378a7bf14f407787e727bb4d8409c53cb88e603c49e553db8aaa04ac0b18192a7b3056c19480ef02e94dce051817285930fa429340c9980e2b1c9b98bfd02b60b2419380c927af017c60484df09d630149e48a18a7ab03d429b865d0e9d0b261bb8bf706c24c6c605420186b2153c10042c7858e131416453d38a6e03c408a9314a6e72fdc1ac8c070a9e017c60482010dfa302a603d373180d) (ReplayFast.packedGroup 6 0x2242ac8c0f10a6e1a241b186f90c72017c35b86572819563e7bc86b6ab1b0464988939d067a31fc02f82d7281a01b40e686570db63efc91286b72afb016c2e281dea73b55f49ce8c90ab174ed4a4fc8290e921b6ca4f558980de32fc2348cb4ab0f094c126867aab0b002c03d53838d2a0d8437a86c909d24e0aa9dc4e902d94dbe08a815509a203c429b943109121f643f1930b0e8a4dbc0bf54a781765122a25ce2902e950ce26880f10a6e4c44344953b294e1ae2979c11502aa4bcc9e59433019a512aa9dc7d90fc64c2c3a2940916f6324c08a953aab070e94a515581aa721cea3c9c06d00de0b941c487af0f2555fe02380aaaafb32441698ca0aaf71d14a048caaaaf30d7c19e816327b6093418d831f012a4bf2abbc11901e25024ab8c73f0e662124ab0c2d700bd4ede301820a91235024657467d8cfa06644f38aeb155e224457793b715c255c457186fd15e20d8434a86f50df2144430c862d18022b745748ae5069202e422883a52ac255d6a408434aae30804ab953b789a22abc16d93b715c655c4ab9c6fd15e14ede08a94b90e961ccc9db805eaae32abc366835d0dee18b456e950b818e0d3c05c90da912314d426884e926922b9c4488ae10d1a4d9c35c86bd15ca195c2e7806f070a115ca3248918a6a134423981151122542c56f80f32adf0b4c98a489189d20454449889128062bc43618add06a61a142a6952d0e9638ac394884b074610e430c861f15d2119c21e956d8a1e1582ab5c2d302714ede17193b6aad3023c10555678f121cbaab2c4610881506e02d941aaac718fc35b5561822a54f2aafc0430f61544e1c085268cfb54544f38aed0cfa557ca89870315dd544e1b086950df218b4574889311221bd4364937915d6551c7bc8ae50d6e113c33695132a895446a8887fe8cfb2bb457589e72a2a1c0c577867d2abf1bfc578467d95c21a24aaf8aaf06c62b7437c86190c5a2ba422980bd2a8a4d9c3fe8ae50f9e19f2aafd31115c61b1434485470a5611cc449889102ba52e43a4930b0bba1fa43fe949907ca551456f844726ce500c57284b1089e550c574555baaae556aaaec5af0ce5556e66b95598dfa3352aabc7030dfe3362aaac0bf02fd554e51e95518e0628faaa7c70319a1553637f8a40aa570d54a95554b8dfe334aaa4c44f1031551e3449366aa8b14ac2ad55438c5a10f2aa0d30b0ffa201a9c1c6952a6e4e0c9f0553f8dfe52e45209311146554f69fd818502ba02e4638553baa5a52e46385539a61652e2a9bc68d27c20d8435e86f50df219b4a9ac5bf272954ce2628192aa63217c42e8689262228cca5c8a3106c254be37a86f927c21af436586c90b7e16842c5552d869e54ae05c8184aa534e543795527896a12cc1ac936aaa4b0574a91c3490305548698593b4aa3f011c0e3551da6460c6a3f9c7f30f6a0e22a5bc0bb296e06eaa8dc0bb01ad546605d817eaa2f0d849ca86f4a9530574a545515aa2a28ec26b8cceaa2b13442658a3caa271ffc56f95118bba5262a87c06d25e95436036852f25e9542e3308adeaa1313ac9a454f5a9ea10d2a83c155259554160aa8180aa070ecc263550181765162a22c485288a1032a7fc53325d6511424254fd814653ee1c29028a9f31fac3e254f78d8a1faaa7ac7d70ea2060aa79c73b26161f3ca5ed4bd02fd53c62be8674a9df16b41cc54ed8c9619d2a75c12100f942ce05d90b2a9d3022c05554e78246053aa72c3a90879538e0aa8174a9c318b437954df87ce1faaa6ec6870ca9536e262814aa9b301242d6839ea9af02ec0c154d5874a505aa69c39f0b521092a68c6a7234d52361d2948ca5c7118497154cfa6e2156aa66c6890de5532e2d887b0a9930a8c7dc82aaa98f13140a754c58faa200aa61c11f029d530624485dd297f1ffc2ad54bd894e10caa5dc0bf030d52e61a2815d285952de282817ea60f137c98354b589ce11bc2b454b39c5205caa58c54126054e7e9cf93e2a95f1304222547b814651eaa56c11905b62122a55c36b03194d461c2853326a2121aa54c34d27f5529e32b8488a94b0464169813aa947045405d813729431ccca30549f8bba1222a4ec4c50319517e232945ea9370e9405d949b28c150c6a188488a9371efc1e147dd81e650c4a4c43c5878a0f0c24187dca93314d407986610911525e1e087bf28c152562908426a9270274213549188161f243a0541da83a04d2a47c115291b02ec41b548b86d2521aa44c07b002a041aa43c6cd0de9521637a86f3068218640c29483837652063ea874ca8ff4e6c1ef547d816e035aa3dc53b1c521f1c0b98505080d51e602280aaa8ef1a441278654a8eb12ac3e083c2a8e7162ca38c3ef28df189c21e546d82c6064aa35c03f00f551a600d8106a8cf15f43395465878a4d3e9a78484a8c71ca4a30c74b0fa620da300c03d015e004c03d443b8c0210ec1f8545f875210faa2ec5ad0f61516e08c82db027951661d28432a8af010c1cd54558b4e1aeaa29c3eb0a4d512ea2587d8a8a313a42b052f38a7a03c497993caa89f04540aa817ea89b1ff4a25d30b02fd51263ab817ea88f2fec21854458f921f7aa00c533070a500424354438b9e1aeaa20c5ad073950fe1f4843c8cfb0e9421a46778cfa15d433b543d89d215a2a1dc505086550e624c933b05550be617c87eaa6af14ec0788849070a)))) (q (q (ReplayFast.packedGroup 6 0x2eea7abc5352a7d39ce1c294fe9cb7119c2b34e078fc21e12654c46d0acd24be1958fe88f1706dc09c467d95061bf454042bb8232090c1a3868527ee1e2c15d43a382b614f41988176800f19f4003892f033228ec1d18c9b1952132426d84dd196a33442f593f8995328ec5c181151c0e334498d8b830a9a080434a836119521bd437c85110c5a300463c80c7198e32d405c83491ce60e94228946121b61a7c3944e07947604542a6892b125a13a4346938326924d9c35e8cd3197e02c465a80a300de115c0408f511c0e119c31b8cc71eae02ec1d286e728c50e8e51d83a30992136c26e9349196a334465f80b108de028c5fe8c8b021603bc169901097fb17ac9b386b7098219b41f0955f07b10e8e0cc8b83022a05544258c8b0746334416d8e5b19522ff498dc6fd19a5396e29e8155066252e43a4874b1c521ccc0bb945b014656225fecb8306ba4b94316950b18f10e8e27483a3269202c2425c2d327bd0e8e2749349197e028c2a6892b125a500c66986c30d0a0d4ca83874b1c56212c21c861918f2187c66384670ac2143c21e83a307521ca465a84571cb524be4488b83199e24bcaa7835f0a6228ec3469367196a201c3ff8e292a9624ac4969311192632a49ec8c8a925f333caa78ccf2a96326c66785312a2a24ac49693110d120d8c65486f918f21b14316834317fa156c3fe8799063a324c645489182fa067204fc0ef2ad5001e33e80070332027c50081550a6e2244518892f14824c6c37e8a3ea73b0d6419e824d27994c6e274953b0d1a4d2432b93670d7a28dc51a85cf070a115c266805f26365192497c2010d2a0d8451986f50df2144430c862d180228b451c8a3501720d241d2845129e9224629b8891147e196449792f38dfa2902497c681099e046c2a68473125e1d243a585dd0fee1ca424283a307064bcc51a84e708de0f642e786af26af0b6402f52f387460e941c28a39146e119c316943e925f046ca968a2c9123046c0aa854d0a6e11cc2749349146e028c4488a410d860d4ca8386850e921d2c71587e910960f941f3843914721864233843d07460ea439484cd146922460aa93112a6228cc3a483310f2738a40bb409f800e066404f867c8cbf4df409b409f925e2244979809f0dfa2e1a04fd36f0cb204540aa82ad09a203c429b865f27fe4d5c3a4874b1c5217743998173090e212409b809f01461e4a9abd3fb06aa31f2979c4d101e213a4a9d868d2692195c9b386bd0b9e017c9b78b7f16fa01b422b9350912303c429b889125e6195c9b78b79281a017a448c0f10a6e22449ab8b8691234dbc07885370cb2224464f52f389d24d2405892f316f22dfc05186b70bd6017c04082d700da3d2a979c15509a203c429b8933293e4fea499c35306aa31ba497c0f10a6e24bc97989332a76195c9b78b89117e23049c152f3925e4bcc0788b89279608043f1955716f524ce66c8b87040232b41988829069231f2497d3af126613a49ce892f0cae4dbc5c488bf1182500a9cec0f10a6e4e745bc953f16ed4e760788537022a50cc9ce53af81e214dc9799357a75e2de2499cc9f170e1344ac9492f89a213a435b934927c217ac6628b891942017c65d811505ae4d5a448c3530db620a21e2c7430f4106e69b8954482b301b409a411185c24512085c111001a042a0abc2db16f1001e33e8891000e1bfc51e411789da17ac1ec4007aa2a001cac895112ab1001e36180f10a96545429b847328421a349b386ff126a24c465b80071956056c198940927fe208439d873f191a195c98587eb0f7e1ccc35b86b929520f942e785df0bca12c425a8b8500be0d7c03982cb078a093c22384510b1651bc6644007926624bc078853706b2554464693ff2932198419b815502ae05643f1932d170a1e1c38a8745107204ac0bd86e10596027c0378241026e04d4145811705ba165c003875903715546abc819ca84303c429b86ff193a54fc64694212aee32aaa9fc1190cc255baa10c0f10a6e0cf463d83512ae22e141ad805f281a0b5c36d92809123545433e8891147a2904aa8885f10ba14dc23993110d1228cc0ad86c527fe28bca019367096228d46498363140250841b0953f146150862a3874926161fa43fe83e50ab6111c22795431471324e34486f528421be2448d5150cfa324c44880f12a22335466b93cb06ce55ec3f155578e8a5022a88c0f10e06555c49b89390a8e14dc239869506ce0d8437a86f90a221b0429086c90c5a32b4665937902b6502439d873f1c521fac99687ff07ce121c2ad8cc30706111c30a841e9123545434680f1112224d44988cd726220d8437a958d19552246346936701e214dcaca8cbb2a22224471487ff100d544629b819d2af2201ca888c90ab2b1a341b086f50df21494314819d0256064c98e82ce992719f4a8a8c932b2303c429b9591193a33549d7c11905b64ebaac8c0f10a6e1c0caab8c9f02325644ac98b8706c61be497284b3098232b4a04873f1c521ccc99687ff026e121c2ad880700d60e0c22383db1971564eab88c7cab23555c38180f10a6e18643168c7d1996114c05e95450ffa1ffc3e78e290bba06ec24485052b171b6c0ba557181e214dc0aa834f2b15324e33e9515033a03c4ab8891712323284988868906c6324c37a958d82b60cc4364874f1ef2501aab8c0f10a6e0464ac695912ae2) (q (ReplayFast.packedGroup 6 0x59a437f966f8dfa319ab36c70115ad59aeb358b73069e30f2b35c35506a22d92b34c5530a9e31a43818c6aa5af4b5c21c56578aa6595cb3483550692311ab34c5530aaa2dcc1a58b6696d702f405c8b6aaccf319c37f8c6aaccb2b6c37f8ad6a6834d04b2842f99d561b7475242f785ee0be2b31c1db0032162ab30c05b2cbf171c0ed565d8aa21554063565b80a60742b28c05504725942793c6dd1e4d59661a28d04acaf154c2aa9655982230741a68b60aca73bc436e8ee0aca316ec0e7564f8aa2154c2aa8b9b1a4302ec69055598aa61554aac564d8aa215545c780bb19f9592e2a885530c06171c31756498aa2154c30185bf0c5d4b7e04a92deac8f05542988172ac8b1ff4aa256438d7a1ae42ef83f8aa8b132caa256418bae1ea43b1563f8b8e4c72b1ec4f10d79454e13b827b241512a61a5835516f50ae607a9152856f0ae425482b6ac7717f49a3551baa3644cc14091e8aa3709ac134911e85770b4c15d51f58d8a0d1429e8155285a1d24714879b106a05dc17f821b0dc147b64dc89b700494506275819b029544de3268258a247448c8a091f504de49ba891d123226e09ec8f6512384c60994891462b8c560ebc21e54558a860fa423086150726107aa22c3cf0b46010c1cf5245889a546a915c48925e24dca8e9c4cd288903962cf94548127039404980248d5f1a042e886ae90471924411439d8086168c1e7839c9f8f07341a892269f570b7c16a82e1143d3e7631a86f69207240c8fb91d303ce3e72481c90303c207b47d549039f8e078c915482f9206238c4d4882f1385475e42d885710f221cc417c0bb105d41b6007801d015541663019568a07340e48369245043a4162836c211042641b281cd1d723d6085c81c5639ac72480c1099082ac73085c1089040a3bf4964830821d23bd586e15591e381ce0972832d06523c6417410a903ca3c7086cb0d5065a10e481c109925ca08b411410b821d23c541168328211208958de005801b021158d60048015021106260c48093018102ce00f80110165329657180a3194958ceb19963524c6085c84756358432088c82f5633a53e495410d907eac63051403c562f8b564cfaa60c4cb2981588eb118912ac5b1aac839562b8e4e2022b14c195031906e626581b8ac4f0ca4416562581460372b11c9170486246a22fc45f0ac158862d781c2ac3b0284b0e560d8cba5832b0fd01f0422406ab0ec0a51655586e11091da8f271e4c3a45619991e090c656481d81a22072b0bc34506862e2a926c483249958569649478ac27133c41656119c5205c2b07d2ed02ed52fe71494beac1b2fdc07a87e30f0e0a32b05cce703f2350ab04c6031f79581e10a9118a2ef0d0c0e69176ac0b0b440e69172a34346841319160ab772eacadd8bbaac0735a46de82431b2d580608c93dd89ae4f72affc01b021d57f696495d3015549f693e95fd23de09fc88e55fd84fa09ec89d527da4ea44cc14391e8a4e357f493e86a524e157f635586a324e94f5626793d4abf716ac0e155f9808a043aafbc53b014e05e20bdc0a1195505c60b884fb02f557d60dd95f389ee156aaf8c6f70df21a4c9ca45018a021ca2af7c8170bad57b60258498abd7012c0278492abd30ce40bb55e7835a06ac18d8956abcb1d343ea874b0a9a02ec1d287290a0210caa59c749014614eca5955e38c9a57862d38674abbf137c29f95dba70e576c9c455dd82c60672aedc04d020d576628885130641575e37e8d6aa71b028c22b80d69c4f152408c868109ba0e94037945b1c4e4e3219dc4e1067557561a89446aba701140248492a88f187c1d283e7288e10e297dc1250322063c09492faaba34ecc37c55cf81160312ae6c6ff1ad9572e2609528aa23116ca884feb8d9a3faaae4c7a90eb5571e290841eab8b0d6c0b1831eab8712d426183deab832a0c1a28a74ab7f2e3453a535f86564d7a0afd41305f904960af8125031956f637f8aaaab77090c5e455b98dfa2d6aadbc35b031d56d609292d0ab672fdc07a832904860a229eec0ef0a624f749ec55b187ce06ea967d2cf2b2a52e298ac0f3262956be29086f682cb059412c55ad823204545ce4fe982323fa2ad5c65304b156a60519008ab4f198469c408381e213440aa8082ab4b0e14ad1c0a329fd568626784d91511567e08c811515695676a4e85652b3712cc25a9398a93b144c2888363293a56661b186f49953150465454758a920e94a3a53ef8a6e04649f7559782aa4feaa2dc4dd00de516a967c11b259d3d5e0798f56ab2b38ac3c75593817e55d6aba8186a2a719848a954458a660e14a2255918e062ee2967c345259d4c5629a93148107046c041942c9c0f0e94a5142899c0e0a22ac6c5110de95626703892eaaf712d42b255778dfa1c0c6df557181c604baab7c04b2ad716bc0e35559aaa22e365c6835506962eba5c6cb8d069a33b2aa8cbcb068e0d4c5c7554baa9635d46cd834b19e9552e5e58d03068a2e625e5c34f06860d445e543d189aa0f42a9fc11501064feaa98c04d0f61544603785f4a94701bca5143d1899e137455043c787a20f1c26345c18b861704263550b8a561222545c4cb09a2133454554f59546135c6ff549f8b56071aa37c5550aa60db2a19c385090d508629a85391bd14fe605c90f6a7ef37fc37e8e00a75f0c7c97e831aa707002c1054fe9822a) (ReplayFast.packedGroup 6 0x55ba793c12322813c960cd93069e4706549684f198d261a3c9ca93790ded10ee293809708753c4e15582a30c9a19ca787c47b06fe13c434484c69e1b0d141a489429e13135c26889cc9e073c0c7848279050647e2784d289257209f49034f03a53a485c13a92b89deb137c29f93869de315042b24eed8d1258f2772c37d0b0e15dc2728493270e040c33a4edd8da6149a76bd27d228a098c8924ed5802215dc99f4ed186fa0dfc27783de9d9f570c97b4ecdac72477a2fac06d0be93b0e1088f469d8306bc832821f20893aee18985269d731aac8f04eb58e8a05e2759c0f322893abe2a9847b06fe398e34a8e629d4b0d34a6b4e7da1321a8c84b4e7587020dfcaa1411786fa0dfc08b4e718a56583caa24e6d82b61462734c4e30925399e278847b06fe1a34731c123098d398608f93749cbb4f8c97693d8837306e40c04e5182560b3a71dc4f127c138de16881cd243d38c6047820c9c4b1b3c18f4e1988ca4d0a5e5c53f0925208605080a316fd123e247839e8bff55c40718009020d146626888208a2f16fc2ff858a8a2b13a4344952e895302ec05c8c7685f3002400980ae85e3145428c851705f20d041908bcb2d0a59740d484bd097e0b2c12784a92cae38c470882f11dba3acc0f68ed103de386477681bf0b3e598a178c5190a2e0d041909657045e389402d81db0b8a38dc178964c9c6f3c0c78c81ef1d71389670a8e37042238940f68f029c6f3ae410c863f1d8138c628a85190a2e0be41a083212cae2f2cb4284bd097e0b2c2548e57052e38c499f85ab1e4538c602380411c6238dc71d81f31e06085c7284e3b9c16085c7124e379cba085c78c4e319c323bb40f98edc9797154c2aa95592cb239845e583491aed145628a8e3106e615442aa80c71ccd38c62a88555018e39d228ace3705f214547188e3b046639b47724e318a2a38dc17c86351da2594c1158e6304323b347188eb89cc718d476a8e311d8138ee77a8f1f042e084410c8e631d865a6c79b45159c6e0be471d85170a2a12f42a784af1cd21ae435e85df0b42199c31f8ed10c12593cb3c86ff034e253c2c54e698aa2153c2aa964f1cd21c045cb8e6b81763472734c5510aaa391e68f80bb173138ee25e84af0c721af4b404e3785f215442aa8e3718ee02ec5ba4e37816e154425e8553095e38ec71b82331cd63b7472386bd1dda1aac665861f19b1391e2e28e5703b6017c759805b03da386271bcef504563b5c7238e571d8638dc02f4e578b8a169499f800903b5391e7878551097a15542578f310d7a1aac66580bf170d38ee31a863900be391c71d822b1dba07a47764e479d5e598470a4e3bace238c62a885530b8e076c31780092d310be617c8e472c7617f431a8fbd041638c4009800b011e58bc71d8ebb1e2639d47948e57043a39a411c81d71d9d39a631a8f290aa231dc21586411e4938ee72385fd05f2082c005962f011e58ec2548e711cfa39a410e8e3a9cfb391c31a85fd0416023c17c800b2c5e12a47388e7d04763ad273ece63043a3b0a738c6352c7639c478f8ea51d69391e25e84af1c8e597473e8e711d4a5a0435e96491e3e3ad6375964e9d4b08ec11a8f1f2c963b3273ed65d1c8e0be436e8e7d1d4a08ec11a8f372c963b52752c4a9097a154c25783392d021af4b248f370dd62c12723c2f91e4e3c4a499c603268d12a62a9855509522dd463f8933069a38c463844a98aa615547528b891c8e38c42544ea58aa60d541a4834f195e38c46504e618aa61554b2c8bcb2ab22ef272ac295063d391e2a9855517122dd41a88b789c6b081c7de800b2d310be61b98e3505f206f42fe820b00260d640eb4e3585f24c8cb3c8e4700be3c34b3b81ed06b238d40df8fbc9c8f0be49918ea485f30be477885fd0416002c75a962f2d26017a710ce211caa391c10f8e609de306ac9a68311097a12bc78486bd2d2a3bc2784c50b011e082c2c0857303564d3418884af038a19ccae9933f03564d341888ef18546011497f4ee1811e04fa752cea51d56087c74b4ed19da23b8410a8f1c9da3084410f8ef09d9318242c545d58b6e17523d5c1a10f553af62bd820a9d6b18fcb178eaf9d6a3abc75e81e11da13abe0f481ef1d5d3ad67648f0903ca3ad2b4dc0472c5d5a662b9933ead2f023c10356958b4a07f2b49ce431d2e087475256918b8a07620dac1b5033d5a3e14f86b8ad1b05749fd56898b4a5726020933e9c435a24110821d1e39385670a8e211d6917562ea95c9033d5a2e3fa88109c4338840f88f08ad133ae41118ec0ad0f2c84597834716ad020e16b80829d8f056c9e440878b2a021a73cc05b03bd39be2e381d89cdb0dcc74d4e379e1e07bc0f68f312ce638da708ce6f1cd207bc0f68e792ce63842735ce6b047208b47364e6b9cd608cc7635685897a12fc167568380c2075ab2cc5530aaa55645cd965919ed4b5621592d4ad03154c2a7937ba6f634acb3fc7031a594dee37f86fd1a5138c628c851726f5385670a81f303da3af270ace3103de3852b3ec03f00f9598e2e296629c6b38d4712567b80b6076ab3bd6792cee3c367868f02acef07bc0f081ed2cee59c2b3cceb90dba3b02b3bc1d903ae171402d8e30aceb016c0eb4e358dba38d2b39c05b1e7717140ed4f239e763c8c36c8f1c9e1b1b747864f3b8dba1b6c79d56719d9a1b7476a56698a9e))) (q (ReplayFast.packedGroup 6 0xfac3045761852e5d7e326867a987f01b461f539b89624e6abaec0bb0172347abadc0bb21d1591622997592c895bfe05d96ff0375521636694cc89f71bd41a080bb08a613ec250849d290a1414aba54c5874a5312bacc4532e7d5d5e079934c906f114c05d84d3100e0e943fe94c50f9e20dabaac5af0cf55d4e0378c4c86070c0c16757518b4e19eaba7c38106fa109aba6c06f18a15d2e23f847d04b1206e16b881aae8b01b4ba2574989c64e2aba3c07325e95d1616b813cae87006400f837f018210faba0c5e50d6d5cfe3e7930b017650ee0c28183094e50eab9ec115030934ce05d8d328bc3179c2f0858aae77183c205551388f6544aab2c62d2ac95576aae82a29f6b3ed403e5631835a58c2b9cc72b0f6514ae2958484aacb0fa4ab256df88f215441f484610c565b7a164c55105910e561ca8492ae6f1ebc4095735817652dea5b84a70869548e0ae9522ae6701c41e155f380de036aa62c74d26161f543fe95f3086513ee37986f50c320d04b92818309f614142ad94c503755cc6229852d0ab61ff498587cf2e555b7ea2a96de876f11841f4862b0aa20ea4a3883b70c2a0e4497143b78b161b3c1db572f89f6156ab96c69506c21be2b95c3e7297b02eca5e57298c5a202c1b995aeae4f01bc06b57258e9a4c2c3ea87fd2be9550e1f484612a855c8e2f383d8aa4702e4a91572187d2202ab8fc2e305b630cab8ec3af098d5c6e1a781552859531e25994c6ae3303c42445717801e00840835715865a5b4ab89d3890932138499d4f199e321bd209dc0eb02755c4610a9182ae1f00b42cb819e891f0134247570d870a2c72b85c0eb29b55c260d681ab06355c1e0759408ae0b0e9422483c08fb7046c1a787daae0716a42d39386857b046c1a793b5039a0af2b80c04502115bfe3eb875102fd5bf61f394f6a5bb045496e817eadf7504c17f56f981460e1440f54d3a9a61082b69c53b014e05da986d30d01b51fb6b6981828e5b1fe406f872c8efb1fb43d0472d8e5a1df2752c15d1d495bde0508176adeb018406056cd870a5b34a6a56f3a60a18b4233850f0a2210f426086f2a9ab1124a6a56f1a59e2c8ab77c0eb0e9d53b6290851109220e3ca7685a7083d5ba608a93148be7124c2f9938881d30c6c190868f01d20962a79c0bb07ce53cc0bb5491814652449f856cdad9a5ba2b76c3852dd15bae39387e2adbb0f9cb6e56e9899e14cc24243f187e2149a68ec62d1a390eae34b83aaadc702ec1f396e2adcf16a41cc4a4d817202ec52656e588ce507a789c4e71e255b8e0c294812db95b66b6c840a87e31b347f083210c0e0fc2b70c44d25d55b7e3678526a5474a8c2019082adbb1134219550188ae0f9ca8056db89721bca9d2c4df27490eb61bf83acadb3036439387ccadaf1c7c06d56d58e3e0362ae9c4df2ba613dab69d30d01b14c1631684671cb64c142b056d18a9a0f9c05d844d2b4205fc25196cf8fd21d22789c4630ac11bee15585a71e251a4e34986fa8f171e2c3c256cd8faa1f7ab65c3e70f9e1fac2519416ad9315e42c48674ad8f01cc09e54f18ae253c2b62d28d050247f2a8dd51b23e249ac137913cad8715dc2c38674ad830c240ef46998afe161c34c957a9dbb161c2c183811db95afe04596baad7b4b3c6c856bb80ae0302b5cc2cf058e1a4412d56b780e22892a65c04f29951fbe39487eead6b012c0e356b38096527ab0dd61b05495ac604580c0ad5f039c12d56ada6763bd2a20c1d703b2019418444f789be4e94a208bca881b076c03282ca8813102427b840cad575aac1a683451b315aae6df83531ae550d61e59434ad5316c40e456a7896612d416556a58ae6160433a56a380ae01e2a1bc361286d5a7eb4f91a6ad4315cc2c08672ad3f44640998f8c824f0b1c167812704b55176a2e83dc858b0454a8c42c3858a0b0c263569d8d2a1be2b49c64d2c7153de2a694f6ad0b133c26c8dd4ad034b3c6215679acf20d341aa8d00acf336fc1a48d2aacef169c339567188ae57be1d295a086f70decaf7566386ba4b92b2ec3492d19596633b9144acaf1a442c4857d2a2d10a62598428aca70d741bb564f86c20ddab26c0b901b1592e30780a5081554c62d49530ac93016c03e56398b5e19d27f0c5530d9a3f841905439a8724e22a8ec359049a0b1ca8e82a2a8731384a1c5631834e0a8ab14c1f905fd05267f28148ab87002400580c0ab430f9c05d817f290210caaced2692572084490b50d5a1da431410890d4aaf70dfc23d84c6aae315cc2bd85eca9b712cca6d556f835a06a416647b187c20f6c2d187b0aab3015c01e807caaa311cc29987e8aa5b22ac4568024a69f227c44e8024877f4d3c1df54f782ba53daa7ac2ab0546193412e54e39192232c01254d7831e0644289957aa9831a543478258a86714cca1954ab8352598a357c2d90d5d3296b0e8ca4a62b198498a53f18a764fc23eec4d10fb9027e08c809ea6a313349a85401899a5002a4cc03f2c61208e1338822a69b14aca60515384fe454a9a1c3d129e92e3608d952c88ef2e343719550874f14c4a7140e188ee03821bdc37b074d3c3e2a98f0e891f16b4247445f8a82117a97bc11f2c514bb6020931ea3bf1374ad0509989d24f8284bc12b29553cde26894989017154c40547fb806a1fea791c11f1e452f2e26f8bca9e630664ace4f298542) (q (ReplayFast.packedGroup 6 0x60acc188a5105c2609c63d93ab2d6660b4938928d04e644f2c18cce7307260c4c135839ad664bb40a35827b04e196c94e582b99ce0dbc8f7982b04da09e4c1bc28323d1608ec118c7ab06709b48f7425184a25d4ac15cce706de60d4c1958238d6e339c1b7982d275660acc19982304a260d6c1a826704fa47aac1ad1f104e249aac11c36f304644f2c19c36f19ce60ac8a791ef04a30944c12582ba2a620349464f039e0660ac679582f86722c02781c359305d094663d8f0304a260bec0f8d0084a30944673982d86662c02781cf03305e34a4c168ce730630b7c60c582f86de0dcc8cf582d849e33cc7818d2930570b6460c4fc38d4a4ad2781c64d0ca21ae49f384ed14a23c0c673824f04a233cc7e1982985ae3062c0fc32d16013f0e6808d0b14a20dbc60c807318f602041978fbe9e07193432893e714a215d412f981f0386194432686d51a464f9c52880f304be1adc1b7977501ce043401f8c190262097c78186b90daa13b4691810d1a16013402280730c8618fc7e18423070a3452781cd290c7e3c0cc13c65b0dba4a32c12c0e7258e0d6412d582386e6607c5288e2f19e660861688c18b03f0b7460c576f86c21a54bb78922b03b115ca32c38528c955d61d28451017655d2c0dd63d0b4238ea387c5370e1d1e460cb97ea85d318dcbff424b85d21e4412548158f2e2052c0cc30704b556de0cc95b68d43136422887bf0e664fac35083aca8eb0e9426e94750f721aac38a83acb02f1a341654e2586b24dac09193ad0d1a0934a93833d02da0ddc35e866d2bba171471258158d1a0d6409182cb09e205b4a1385a12b0d1f6e16887dab0270ce4b695593874a564ac08c3492cba504cb1457bb86c6065408f92f72f760642bdcd7b90321603e03e814cb01b50dc28897ceac53056c1969628b0171b141979628b0131b14198815b05f95dee2a687d30fae1ca43a8977aa8a7514c2c5536b8d1a4daac03c06703b5601629e93d8b00718ec2b0580189d2502abffcf790d92533209cc11905b604e2bfec4e90d121ad2bfdc4bb095a0532bfcc6150b155fde29f8fe509ed5fd62cf86b68fe70de43f957f38672467abf8c6890df15fbe49b89392be23362764c47b08fa146c28e8ec8aea75d4c88991b704fe467aba9d753222209e488d575384ee0a148d456b7ad6e01b4ba956b7ad6e2a221cfc5a3073d5fb61fd83bb07115fae27585688e13120c7f187090cc55fa68539161045e4562751d1751d4617140ee81df00ca131abf3cc1b0e0630629a0d341033d0236055808d03155f96009800b00f95efebdf8c2aafc72fc437e8bf2afc32aa437e8aa6afbf1c0cade50658026002c03c5045a0ca41141118219206d092e324824aafbb164c0cf57db83c2067a0c2c0bf023606129dcc62d276654a21d6c4db277101de27783ad004a01dc1ed57d98a5a1164a1557d78fb250cabeac5dd01d6542abe9c3c502f15f4602b95ceaf9f066c9e357398f9e4c2c0aa972aa9d7052ca75814681ef03dcb9c838caf9b0a6496343ef87de1112be5c0150036031275aceb50fc55b3e0ae86c52f4e0f9cb6757c98dfe2d72b23c6ff17e951260aa94492c8d5f1e6c78db526be357abe2c09504195f0e3818b96af830da40b1948725ca13144998192af7f30b43808c28af7b065408f868927315eee9cc80938966024abdcc4f10127053c0a58057007e024abdbc5a5038d5ed637e87031ad55ece04a8206af6311fc23c810eaf5f3c1c3528f32af5b151429357aba9b60b2a0a4c4e502020522bd4c64d04ad5e9e0ae811b068a061aa5fc539014652fc1d157a585425ad2bd1c5910f560e243d7875eaf432fdc07a979f8fc61d140b8553380ae01ec253c00b018910ee21d95328787128425383c29cab0a6c72a40c989ca032293cc605041947bebcf91ef24f209d493a579faf3e482c131928caf3f098413491fcaf3b0d64bb9579b84860b4490f579985a20734121921eaf2f0d7c1bb552f86c21a54271952eaf2b12cc26086870d161a24bca85eb1c32119435b837d28e216b42c586ff12755e5634486ff19755e4e2fe85f906415e4621e844107620302bc7c01303b55e3633d8e690ce9447e88f827323f95e2e8b691090906458aa81c3092a055e263028fbcaf0f03bc41454bd8f9e4c2ca5e57858a9214b4a6f578387ce113405e81bb27d22d7abc0c47908fa19eaaf9c45b2be55dfe22c94cf17195df634082d90fb510b6251842d0fd15dee2818186aef3114cbac849d2e5f1ff4b9740298052163c2019777877a0e22bbad13d228a0a0c88f577389e2048ca128e2f0d1a509c0b687a32ce60b32b13c15b2c4d5dc69a580a315b9181e303820aaabb5574153576fa5c21bd2bb6c0b1272d1036163857d0d221032bb5c12d05955da60788828ae6b048c346956e8bd317a42f19394ae5f06140c184a12e5d5c963e7930b2e6912763a697250faa127421a54b781764c2c3e7973f06821be430c94b6981719ac6055767835a06a416389409817138c60546af89b21abaa85c4cb2a1514ae265852aad0b1354b425433899a50ca915c537245557f623c95fc97fb13b45fe51f5867247d2af2c4512bc9511e2249446abab1a14aea484b8232212aa46c451291951962669464aa2f1a54a8b543189a250c29a5c449269552bea5786f8aecb0b742fa54c589a6116c05d94c4aec7) (ReplayFast.packedGroup 6 0x461c8bf81330806099452e562fac5e5aa4c49988f31160a749d59897b12e086c8c586ab2301625e8e286ab234d623e2d7988f312b0a74b52588f8c7e623cc48c6ab31195aa62d7866f03855a96b528616ac5f58bcb54988b3122624e05080a5168d62462719873311316acc41c04b267d5aa6b1780a1014a620cb54853f168a2d1c37f93e116915aa6b8996a9270d620e27084e509c62a5c0378dc8ac5f58bc9d280a1014a1c0c5a2562f8096620cc44962f3115623e8c58217236162368c08217233d62260e485a50b565342c41c21b311246440e485a5310553468e494d12389622ec44918d042e46cac44c2230436460ac43d88523521aac8e358858d4a1a8c8d25883a3021a9c8c55881853a5882c3fc5ab0c2d61f6b9b85dab0f7160430b5879890602840528b428ca7194c12d5877853a55aac3ac0a513e561ce98c8496b0e3139c231956d29c960fe0cd983ea8771f443a4943aa8ff13b4a3f586f87421adac36d3671a996166c2c9432abdb013caf6586ba12e14940ff45c388f2138c26382cf0d7a170c98e58698d2a0b3ac33c0a50c1e1022a18c11b0d0a0d4ca185865874a114421a58638a3a5332c30c3e72c95301e3448c06b0bf073447a585d81e2121ac2dc34b2c5161663ec87cf29a956be29b9718a95f56bca57522b81e2134491555d3814614fc26f93f10e7e1ccc09b80eb2fee574c7a6524581465ce438f9244b0af19bcba458558a6e03c40b9585389d206642b4585183324c1ac27c61f08715b8629d80a32dc16136344948ab0974c2ca825849828e536c1ea963cb0531adc9f385cf305139ce26c86591ce5611e05c984586aa060ac21c5110ded53ce0aa80a3089a53cac20d7390e7560fe19e9652b07b548c3ab83a2b077548c22c94ceabd30284af4583981420372c18d413301560be1a5861f0d8e10e2c16c4ed07c15e96bd2834906962dcabd2cb6706aa311abbbc5af2f4a0c6caec82970c9a1c4cbc65325835a06a41635103846e1bac60e45918b225dda87ec1630d9a0da419050fb8ada07420e7d325039d3dbe2288f6f0c7660b487e4f6fa20643ec1de8f6eb05b3da41de90f88d2707647378692b057150c1c7841e8a035ffc322424b84ce092a21bc74d0faa1d2c2a683a5017e140421b5829a9b6531c075806b26a1609e1268359275a0c6c99182a48cab609c46088bf0dfe1c0c5c48b8726221a245bd94031926056c19884e306822e0c07885192812195c39d86b70f325ffc7bc98090dde090432a5827b04e1c0c5c358278262155c0ce8b77066e60a4c159827233d60ae46088bf05a62de4a9786ff171160a65bb80ef0262042c003911105ba017ac13c33f0dfe4c445c458218d1a1b52c0fc0cd026d5f4e00b801d018933b67318cecaee3048c167814f0296016cb3e5443868a136405d815d286357940c354258cc237a29b6cbab1cc7196c3308bec9c5b14e4b254ced8cb22e9a63dc5531cc531de0908e2c95bb0bec11482b519d928b663d8add18ee28b27d4c62d299931de0cd8c7895bb2b7463d436586ca4db263ac68d0e3531ce1d2854909b611cc0788537286204dc32b872f0e6a1f943e0867f28864faa5bad519293657942e78fa895bb04c463c80070a7e2b746008c7295bb04c463c8007283e111c56e819916ea055408a846d08ce31d4af78c76a6ab1d143dc4c79995231d49aa8a2d260e52d463c8c7309a214cc1c2942518fa50f4233806f2ee231daa12d30718f231d4a5a8c73070a4d5451684d10dfa31fc32c96ed0fb21f7c3e787c12fa61444a12856909661bcc30c862d29aa31daa12c46728495f4e9838c7918ea52d4639838526aa28b42688e5b284b31dc0379704a6ab13ac778942518fa31d429c943d26aa119c9838c7318ee2b7463c838501461334bbad34b00e2017aa12c4eb0aca13ac29f8c790cb2133c56e8ef118ea5faca5a844708ce31ccad28c769f6b50940919375007e1a34275854f26064d542868fb4a8df0d9c938d7892c121bca128cc7b16020944680835919e60d6c5cb835d1a561e4e0aa853d0672541c050879284a349c4694837304a233ccbce8a5106de306463d981f26d202040368f829d470284be9425184a260a452842519d4634ac36382ad05da0db49388d2904a2195c1b78373068213c408f9375029e03ac3d1946f19ce19bc1508d23160214d40ad83312cea31ec05081790e761d143cc883f05fa0bfc370821523e20ac48e7546f86de0cac121982124d53a8ebba86c524e234a4c148a5109e21a24b1e982706c62e5c17682ad28de0dbc1b9834102ba0ab4a5c87490f360bf41588ea2b05360a4c13c36f06e65dd48cf58238c725ffabbac33116013c0e1b18f02a4e32c04938836f06e6467cbba83311a015dd61ae8f02a4e3306416c8cf306c23c0e37e8d2a84a3094435b8d2906e631ec78191a50d4646a2781c2510d6e34a41b78f030581482e006825c84a3094460c836f06e631ecb448e5716025fccc178fc3a2ea079c7c1425184a260bc63d4251a4e20dbc12886b71a520b063558fc284a309441b782a5058249c460c920b03c248f431f86d92471482e1b7920b0c7e1b6490356c583da079c8e756b3a46a0784901527186de0dcc8cf86db04a20dbc15291fd18f6084410f9253253a0c440de480daeea2034b62425186de339c1b98251304634a4673836f06e6))))) (q (q (q (ReplayFast.packedGroup 6 0x407c014819f2c4246448868f7d2302051c099827f14b5067e14e91910906067a0dad319230e1654023871d263e46442418fe3033e06ce36f9182833f0a3c8bf8611230100d600191592d12462c2c780410c164bb4ae485af0b6246448c388270ff6407c147829b0069000e10a8221203e3aa47be803d1d36182c2fc80f9035e1edc0da825f033e000c01d803703661754886829f052202c4055866322fe004c00d8649079e073c35397e5076a12441e685db0212204409881430eba1ce412583e3055a5b048b743cf879e5f920cfc1b504be06bc3db82150442407c7548f7d007a3a6c2cb860b0bf2194c88680ab0026067c8c597e520ca0f5c2c681430b821ed43ac97db03b645ba0cfc60b01f206d410a8653221a0a7c3318221203e3aa47be803d0156097c0d787b70b2e07bc353819f0eb61ea42ed83b52fc9194e0da825f035e1edc10a8ea91efa088480f85970c1603ac8df875b0f521fe40e781ef23360ed432985d6a347004c055519b807a209ebf280aa8ff3165c10a8221203e3aa47be81af0f6e06d412f91bf0eb21ed401e858d00fa556402d90ab22de07849a08639231d163610a8ea91efa165c0d7860b076a0f3c1ea882723120fec1c440af807a020483283b5079e02bc41383f3071106d60d787b7042a088480f8ea91efa00f42cb860b0bf203e48cd858d006e09ec0da918923461fe441383fb237e1d643da838d071212041da83b90cee462c35994eb010146fe01e819f2fb607bc8b7918b2afa016ca0d812300fa0f5c0a547f984f600dc3fc819f2fb607bc8b7918b2afa506c9e894448ff309ec01e8e9b0ea61ce405880ab067e1064964836f05da0c2c8c2917f055e1fe28d1c60b0db2198a329c5b50b7259ec8b741b58b1a00dc01e8e9b0bf203e40d781b50cc602c405583f3082a105c00d92c9104e120c3bb861122fe0c2c32941b5807a163413d80371d3617e407c80b10156105420b92c90c960cfcbc6836f05da0c2c2d0918522fe073c15781ef036a1fe28cdc2150442407c7548f7d007a3a6c2cb860b0bf203e40d780b101560fcc00d810f020e12042a181312592466c20a882700760e3419f87b306de5f3c366830b0f2e46148bf82af04c65ed4173519b842a088480f8ea91efa00f430580ab01620fb4c1597e49d530854110901f0b2e182c0d7806b005a466c41387b703da468c754910d008a46fc8c497ed0f6a1d6405880ab033e006c1f6827d021e107c2469190a37f011405880ab07e6105c00d810f020e1204272838d029e4e1c3da81230eb244dc0cf826322fd468e0d787b703da182c8cd8827005a0854110901f0b2e097cb8787590f6a5fb48c491150b22190c8c5519b842a088480f8049016253a420a90ab01a24622754c1af1d5144561f980b09d531edc099827b03da03ac03581471439209e2ea91628f6f457410a91808e331edc38c80748ff7622c812901f043240ba388d15922d208648af4663a32208548e445f99d32085475445d5a37e08548c3458dac0e44320e7d18b042a471207cc0f9043e5c4207cd18d042246ca019c5b9039d00c601891a3042619e40278f7d0442463401980f923224604352827d2ac6445207cc5a72d4a185c31f86350bf2462c8c794cd06de46048c281bf03de440c8b740338062468c1098221231a00cc12f863f2316164c8c0863503de1aac2ea918e8063013c018988b0cc60104b4492ed2b9261dc98c825f05360a3c2c680f9043646448c38035a21a45fc8c08483006a18443fd40f9a37e472488c919b234e534401a80f88cc73e3410d8f7c8063013c2d595c91efa085c7c18f8103923dcc018931903863e1c12f829d051e3e3c7bf85990d4a03e6241864901be1844331838d104e029c38880f8a34719e48ac821b22d2468c31f9166a3474574355821b22d218d48b580a506de458411886eb1a2e5fc468c404f809e468c10d821322d219040699164a347013c8ac8221231a19040699188a22b02946ab46798cf2456410e91828cf3085c109915e809f013cc4585ab3106445410b804f00d6444cc4681470cf1013e88a804f2c5e46f48d195630b560a7430b96a98b0219ea8d1d88104364464a6591bf30f2472288ad115234646f614d9320a347460488a962f2996461c035910d028e04ccc4096a923214456c4585ab310662348c1806b221a051cc3a404fac5e01ac02791152346460c8de91911e5244340a3988d30eb05bc0999874a37b44548c0804f222a18fc8c586a73125468ea6591870c7e462c2d5806b0392625488681472302464424181330d4e2a8a88ac04f0c7e16acb1794cb00d6085cc48988f235a47048de81c9222a051c8d181330d4e625ac48c63f312a624cc4891b0b12b16acc4a588f809e16acb179883311e446c88886a53125625e0528a96b11f01acc3c8147235219e609981c7814a02844f9404fac5e532c035988b0cf2013c14d8147038e086c8e4969f237e4464b54c483014a2a4a0e3c06b028e463488691912302461c099840309062a4a027d62f0cf24eac02785b1264201ac0a396a8809f4eacc45806b0392071c0a3804f2d535aa410d910d2322462c8c081330d4e09fc53256a9828e53448e4969f237e44642418aa28cf3622c0358f290cf20a74c3b93ab009e051cc4b96a904365a7c8d391192336099453256a980d6051c8c6910d2302) (q (ReplayFast.packedGroup 6 0x51d206fc49f27810246332937881131444a66407581e603bc57540598a5a156a01ac467197900ae6699315192100a6bc880c68007182c0018029043600d404487110f6e458c015901b00923a5c74985f129d201d419f805922ca0bb41b7876b22c25fa43d380b101561064964830b22b60abc1ab86eb22d618e48b386fd01bd00ae12f80030052086c044901b006a458c02487b70c161c4474b8e9301221a6c05880ab08324b241b791610d561a948b3916d0b460f3c149864b053e19cc7bd915b22121204099802b055e0bec39640918112000c014821b20361edc01a916300ea4594048916701bf163c02494e90156429c00980d11ef6038406f97e522d60ed42db82330ba65a2c96a40e18b7207a499340dfacbe455a048c0030052022410d901b006a458c03a9165009253a405590a7079e03447bd4089806a00a410d8089263240a402398770db24702044c0350052086498c91ac80eb105405840398b6e175c408875d045a1eaa01ac03900ea000c01a87b722ce024406f91570742022206fd109026600bc2ca805303ce190c8b283bb0e325fb2048c075000600d48b380290072086c80d804529d20226853864301a2459202cd0a701120cfc1b780e0806b00e403a80350052086c048902d00b20a6c0e04059808e61dc8e391a5005e01ac1c19117028e04cc13f848300b24664147988704950166241859500b1024601c802f006a1654014821b0b4a0724b4a902320124eac099825f053a0a3c81990210906016606f860f01ed00e603a80350052086c01c80591e825a547c54059ad12010481691a530ee4bb48e3829b051e445c0d991988073000c014821b20363dec01e94e9000601d48b380290be2165401a821b2036466c1ea916507f60ed401e87b71d223a541c183790346429c04480910226016403c81310286048c08e91092afa00e48ab838900aa08ac3d687b3265e1c1c395820301be0bb48ad82550526097412f916d2f16191c07d87090fe60e8c34e86a90b7a4d52057c03d20ca02aa048c0750006459c01485f10b2a00d410d901b23360f5c74983c91d2e131c2e090a707aa459401e860b0c7245ac215823301224424a6d81fb0072455c05785bb0f5a1fd431140918c1602c4055801b012260ac087829f0db245b203ac035070600a410d800300ea0ed41de83b9033e091480d8f7b008a209a122c29b1e52012c9768f411f1202c405584170036043c08384e5270d067e03a83bd076a00d4014821b0006067c8848f732222402402092ed0e3a020403e94eb051e446ca6d805b024213c488786a722160b340f482b11875067e03a83bd076a00a410d8003033e406c8cd8f7a833f01d41de83830052086c0cf9621048a120c12285cf25da3d047c086a704fe0bac35b8d6485d712642a180b0849729949988a60848b4bb47c7419f80ea0ef41da80350052086c14e819f1f1e0914819419f80ea0ef41da80290436067c7c09023048b0104413419f890600d4147803900ea0ef41da85950052086c0cf90210c22183c1c6419f8d4e120c02381b31efe01f404094eb00b604849ba84e5033e45c20d9c483007216543089115071901d601a8029036601d20fdc05b2836077c03e8123278506ce10d81fb048a06cc98f92ed038600247a0857103b640740dac1eb036906ce12f829b053a402481981b3204509160fd81a7008e070438e933f053615dc12f85cf06de621c35b94e90162343412292fb08ba391a0fdc1a70b9e086c0fc81fb008e070438e933f04be0a6c2bb836f067a621c35b94e9048a4bec05c8bc8848b42e485190ad03671a9c0d941fb83f60dbc81341fb845208c4117901d206258fc7f840ed83d645ca03ac0290436000c80d80b107e601d2070d7e905da080a03ac60b006a173c00180290436406c03a915701c216542f8836f0f6e4584bf486ab01da02ac00981db0b6a171c2e9916b10221fd431040ed8012009c022803d03ae0e248848f7b055a1ecc09981f30f2e0baa070c08b00c20314b1f864508c202c203ac029043617c40d180030b7203b41228f7b03d603840da930f03f608b403a4245800600a48ae821b203600f42dc81e901c24c3c0e7d4e9214d03b62dc80030052086c80d80350b2a009c01c9109016202aca7483f30036429c3db81e9261e1d7c3b187af0f520e1c2ec84810d4e043c14f916c81c31654b2040d9807a53a203ac59506f2014c0e788111026205c3ae856f0e0e1ebc38b965b08ea5fb42c8838b00ea0464122868307ee134407680d90e3e1c943e780e1037613fc1bd84aa839f16542eb41b58b720ef42ca96410f5500d630580030e221fec01a8028836700e42ca81b30e121ed42b688170ba5067e0f48c62806b086438e86d9236d00a68c0819f230e165401483b50006456430581cf232206d401a931f0386012c02085a5221a3df4767918b04fe07cc0998a1c836b182c001915900520ed40cf91870b2a06d40e7d6210b5e00d499f80470ff506d68c186df232106ce01c8fe2806b00d414d80392219067e001931922b100d614d829d221a46440cf8fe2805300d47be800322b2182c98c91870b2a00bc014918b0b4a4eacb4a933f0ff6407c025829d080644348c8819f0eed00a600191590052012c794931f23220a6c0d94029806a3df400191592632461c1de802f0b2a182c88681b50ff6) (ReplayFast.packedGroup 6 0x54f23d3c85f10ba608a2c6c17d0d120d04bf893670c5a1e9c51a8a390b1a20da3d3c17d0d124d9c316863900be39bc040806d018e12a47b58f6303d23d72174c4ff2622032417481152a7a032427f82e9022a14bcaa38797a6161ff43a5873309ae017c036813d05ae201c64a42e982fa4c443448a3305d216340ae93670d7a28d4271845b037228ea3bbc4930edb19bc083472d8032008c097957a85d31684359865726221a2442f885d1ef21c64bff82e926ce500c332864d2cae0d041b186191cde18b402f96210e5a28023b5c44f2b251d7633080f31e6e0b4cac445f186c20b3a27fc5f109fe1ada2f8c0c9147a17c4036805e8be317c430c80c9147a28b449a89310d124d9c314862d0c4a32dc1fc8cc909b632341d280bd08a210d43e887d30bba1efc79b93eb199e173c27186bc8eb701bc1d280bd08a2036c9f484348be3032451e893512625fc4a6685e9196e136c037875b0be24e54646866b199e03cc79b87e30e2a52941b08c9c8eb70324bf886890cae177c35e84e3199e28f41b18b8526de2bb22f4c68909da17a435e470789c619a67bc86bc8bf34c4419f45f18cda199c9ca937929991566266848887c75b147d240c987c61a24b1e80c909ff24d4498982289f70ab40e682d104861c1c90f43e3819228b449a893119aa5eec5c280b907c632ac1b3835d25ca3274316834f018e4d5c86d43e3819228b449889352f762e1405c8cd506920f8c27d8c9d02461a54167969d0dea171c3169395018e436c35586a521e6168487b43e3819228b449889352f762e1405c8cd506c20f8c64e44fb819224c449a97bb170a335451680b907c75e9c3a5878d2efa017a064c2870e06032464785f90be25eec5c38c7d030a32b41a486c502ba548c195935f0e92327c3cd836105fa0904491418581720d9c1ae92e509fe1864316834f2ef2332a064c2870e0617e42f897bb170e31f4064818526161ff41f18cad06ba4b94316845319950f8e2ac87030a5e06eec1d8453100e0f8a0c2c5f90be25eec5c381bb0bf217c4bdd8b8706ce13fcb8d8aee819313ec38182870bf217c4bdd8b8718fa03242ea95450ffa4c2c3348ccb017e5494656836709fe0d3c0c24669a61618b4b3181bbaa4632b2064c70309ca0324081938b092e2bbc2878511198606ec665862d1016538437b933b29b60dc415541bb82aa1c0c29780bf07ce19a430c81bb093a1f3c3acc17f0ffa1cae250855a8cd3598c656852b866253ca27dc703050e17e42f897bb170e14bc2a386e309f619c4081866926f2598cbf78cad06820d84362815d09fe50b43a4930b0ffa14ac2ad849b09a61fa465c83e50676202c66183e7199514ae08184470a56332c395845919851cae1f495430c56572a295c44f089632e419d8cc289f71c0c14385f90be25eec5c38c7d0baa13ec656836706ba4b9427f862d15de0d3c08d8ccb02aa114c0dc44fb8e065eec5c3834902ba13ec0dc954502361ff464f930b06c25a740c1862d017e332a27dc7032f762e1c27d87492a4513ee223815d0d8a11ccb5086570a5e151c71485dd0fd214ac1c183f519861cac2d393b309f51cae211809d07462bba27dd6a10ce615f432593b90de6332c30c84fa850f1a2498893e72f7a0a1c395890f123622fc9b3834902ba017c48f87590eb619bc495845b03711d6e01081a9035a5dbc48996231c6e245a3acc113023655bc48b42878d125ef49f384f1262200642bf8eaf1e1e2444460891d1e1a077c48c811326ce057402f8921039a0a1c337892d0372111c2278e7512510a1e48c891d122a0cfc143472b8d124f9c32b981b2f7a13c477693110e320d841a088310e2e4d9c7bc82e900be1c1cb1086190c5a1994326872d16f22dec5c08b7716fa113c395472d8e5a32046378c99192a326c05f83a5089e10d489197d50fa11cb63968c71194e320c65181cd05a2113c914472d8e5a4d7c644844f19091cb60ae811b0e5631b4644959319091cae12182d124dd1c6634497f12a6a1bd238bc6892ffe58f2385c34f0c451c261c2934a8e0f154c737986328810a1e121832b2442095c9c2876d0c9a44a48e7828724791aa60e6834324360bd491845c1839a170234ec04d07351a0ea5a8c01048b14fc0034075848a01d456f466389ae027a2fac4d7076f0464ba2402b8a5e046449d893d083217d4a88802b198a114c65d8543076e3332329c5432dbd191e08c881b2b2a54aa311c53d066e5e1a2cdc70b0b350ade9df82b68c2338aca5c45f992621c0c49b45f1926a1c0c49c45db8322063c26285252b3117660ec968303ae15fc00492fa8bab553c66745c18686488a2dec01f004605a4a8945b788ca53922cac15527fd1636518811b140115be03980f126a115b62d086730afa17b227fcc9f0e063272215c19b15d9106622c950e87ef0464a87951108b2114c1f1ccb919865c8466543d78a6660721e7c06d27f909160778244879b14c4077815b06524ff21e4c15527bd0e3637e8ccc87171444a1b438783324ca21bdc15d25b90d5eb1095ed263d0bae26b806d08a602f406d871f0e4a1f3c40195f4855f11b4a0f429d8a6e5da2125c53b29e509160788c8a840704640fdc06f18e5072603792448367055408a93de834712cc9a4419f99ae28f464e8aed057632aa07dc1552a7d03de9f793d316f103862a4845100de))) (q (ReplayFast.packedGroup 6 0x1334498802b09e208fc49a83f902764dd408f8b851c5e327434284c30226190ca388aed2a0e5794664448f819203dc66b955b005604ec7178c9d26ea047c5c283530d26051cb44811d00be127c646913705a2546c24785590f6707345164559a39a09bc90f448f86de44fa09dc13b0d250f5e29a855884d3048c16683590f4504ee064955b01ee335c2f5848f1e521ac465b85cf00be127c01584f1047e190c31f8639027628b464e807107ae323413483eb8c9a5f321ebc657126a24c433783f901fe333c1eb8cc108460fac97f841f0f4f1444304469380be127c07b80c92ab600acb1e94270d6e536ca638c9d1e5201ac51681cd0d261e3e8bd81ef22ad1a4e64e805f0d2628b2134c1cd05a23f1c8e6921f06de09a4912449f8192556c01584f1047e127c3c787af0bd61e9a3d7c1232cf6053a3d3c0f7196e0324015955b09e21e3c3468123093e179402f823f032a2e1403881db00be0024030805b00ce4cfc51680b91c22383c263478f8192556c01584f1047e076224fc0c92ab600ac278823f093d13fe321849fa84e07621e6c0b921510f2605d94c52eb25cba11fc68b0bbe1af20cfc1cd06a2187c05e823e8277048c16783732f3903de06486ff01ee2e24297802b2ab6017c09d9369284e173c27f93691976134c2ad87fd10024c2c3df8af102aa01c41e1817f017231fa09dc05f01921bfc650813b033e2bc20dcc5eb28fd067e06486ff01ee2e240aa811b2ab631fc1a793b50e964c2c3c687fd033e07fc0dc849f19a61f6c3378c90833f032437f852f2ab6114c66684ff100e5e549b3413b81921bfc015955b27ce130434386b70bca24ec49e84f111de162c2f58cbb033e134c65080f7171231fc0ff8af081ef032437f893b127a00acaad84f11e46047c0ca9375029e31fc01f882b1942017cb3a81cd01ee1adc2f584ff0c8645e207bc0eb195e195c3d1979b1922040c5788cd302b60cc4265874e8057032407b955b00561bfc09d41b780e6017a09dd54d192214bc09d868d26d232ec02f80730e36334c57884d701e20f3432b86db036e0f2408a83a70f134d8409b43cd89fe4d3209dcca12ac2017c65083cd000e04ea1e6c93b127a138c33786b70daa23bc2f285eb09821a1c65d858b2e8e067e223844f28e2333209dcca118fe073475086551d3e45cc039944109da32ea015c0c901ee5534aad805f033e04ec6508af102320b7412f84d72c024f7c6578153005504ee16e825f09ae1a349b48cbb00e62bc407781b3079a04ec5c48caf0aaa0d7c3d9419f8dfe03da09ec119103504ee00387a681ef032451e955b15da03dc35b8a190bd6017c65b807309b604ec646833705ba06cc5c281b7033e4b4404083751f7d04ee51e80c92ab6335c07b86b70bd632dc26d805f00e62bb409d8b8502aa04f4397930b259652a464e8cab2a4e05b209ec115026e04f407882d7199e608464e413b8192556c66b80f70d6e17ac57686c3036e1e241ad8cab02b60cc409d4789947a032466b955b00be06dc64e82d70d6e17ac65b807301023f2c7e086db068e3efc19e8caa836f286435b868d06be0b3c36a80070742064209dca3d196e136c02f8073193a046434282d7068e4f04120805f05ae04645169691039a206c7d1878f2d1206dc09d82a881ef195c576853d019228f4aad87890cde54540038ccf2e3203c43f18745281232ac19e837706b20d6c02f8c9d05ae03da3c4caed0a7a032466b8a3d191a0cdc0778789170a20a41aa8a2c8f132bb451e8c8d01de0cdc064955b0f12067c19f936906be04acc0b8cb70f46017c04080731eed1e262aa80c92ab6195c3d7835b0f121a343d9c12b0b864f6a3c4c0c919ae28f40778c9d00be0b4c08c806d026a1cbc3c4881b14591ebe19b8a3d2a2a001c6679627105a3d5c6558155193a4ca45c247ad85a658023d3c10b22211a4e0e686559f0259d48b945d5a3262ffc8cf45918afa1a5c2c6c25b059513fe22d8cba87ef00fca4443c98caa28021bdc65d05aa56ca144cbf7065203d414442e98a5a5dfa0ffc53102aa533c9da4185805e1642064c0c905d2554c0c28a2d19aa017c17181ff06f632ac1b386cd06ba4b9464e86930c6a073491686dd24490dee0ff80c905d2554c0c28cd500be0b8c03684dd145a0dec5c2836306ee001c576853d0662056c9408fbf27fa0d0c04080eb193a5ca419d969d1992330430c978283ff03241749553030a335402f82e300da1374516832706de0dd40ff8cab06f62e14acd949d0bb62bb40ad8f8127925a8c7f285d486f702e41bd41ff86ce4d8c19e8c9d170a3234576811b079106ee1b0969d0c52545a0c2c0c905d2554c381852f03fe2e1c63e84d7030a02e4656952510324c2c3fe81ba83ff0d8c02f83f7193e1a540ff812b059e5a74292963f03250fde16b83f685d3032427f852f05d216343d383630f5718e4bf847a7917e2304c11458d8b1a1a2435b86bd0cae13b427180072b3622fc4608b7d1706017c22d97472eae2de45bb879786c2324a2c6c68914021e9c35e84e3000e566a174c689019205f417483612fe24c9437a86190d92163442f87a70bd24de431686b7146a16b40408a390952031c7b7458d86c25fc40be868926ce18e4316805f010201b435e84a9018e138c0038f5885d313fc988852f0192163417486b727c213b43d381150f2e) (q (ReplayFast.packedGroup 6 0x50f234ec3f30d3a02c43d980a307e600ac3e9819b1e4a50f41c5902908ce0e1466347d3805628e423387b7a83e001ca1e47b380562ba44f3819b0e7b00ac356c46728791a76a8087d70ea21c9c3e980bb074a038c7528b5f0056038c2a589e715c63c94c0a8aeb15c211cc266868502361ca2254c02b170e12a466893070a7e507c2238c0108ce11b465c8ccb19861a740cd8a3e8d3b01bc9228aee89eb136c39e44a995de00ac0aa83ad147e13ac0cd93490ad2330c233842b19950eb6240802b026213440788683000e32e465496f9198509161b5969c82af1a740ab802b1e62155c3568683048a1edc26c83ad145a031c27a84a90f6628e403792dd02aa2ba23d9c6ad048a0eb40158f3102ae1a0c3db869d09b2155c51680c70f6613d630c802b170228041d28451017a01bc21a90dd1ec61f4c23686330c021efc5bf90e11fee100cb8243ad8d5a09143db869d02ae00ac79896632e5a1fe45c08b7914022dec2a483a508a21a0408c806f102e001c1d69475155e507c398850309ea0cc42368e29104205da40bc4d900564c1c6548b8316fe11cc32c88138fca1f64b7647f9ae5a598c35682450f6e055c3fc87b381761ab412287b702ae00ac79887b3000e507c2368811146e10ac4f34811817611441d2811529420eb23fcca391932329c08a94b925b60eb23dbc02b1e621ab43418b7d02ae32cc05d87b3000e2b94a0f842b08da32c2215c53907ce1134b9c80a329e61f1421547b3818e42b2356c69d02ae00ac79884eb03363c94bf59349296a111c23380c70d5a32cc5be80bb21591ab63d98b8117062dfc557869f814639ca34ec02b0d3a066c34f469d8dc6038c0158f31170e055c3418a3f197204541d6872f26161f3ca468ccb048b18b4122438b8d3a515c0a341578056017c0ab9307296a32a434f86ab0d4a0b641c5972d1022326c64a8c97077e32621c5c05f02ae1a7c16c802b1e621b8c071863b0c5a5fac2b3838b0f6d1a7e0158ca9296a155c516805f1e621b8c0718b871972330c03880b908ae1a7c31d862d2fd6031c0408f688d3f1b8c071802b260e33442398f31170e153465494211986598cb968811195a327cb678cca82af00ac2ab8a2d00be1b8c071819b000e507c31d972d02ae327c16b8a3e82af1ab434f972d2cc600ac79886e301c61a0c0ab82450f6e1fe408d82db017e28d451995e52f4d1ede01586830d5a1aac3db8a30848b00ac982824510234c1423385110ad212cc37947f999320b6c51c43bf8a720efa3f9c0a31fe11f6e35586a522091ede0ab8c9519320454037845129351ed632c96cc8f67031c25490ac8f1b57acab547478cae4dba386c02b283e001c2b346a989b601bca4d4157970e055c50046938a6e1252313c4730f7117fe1ec982d0b5a557a2f1c4c10d0e51ca2b7c70d2a050efe266838508920e941df42bf81e201bca1996eb2c49038e01582bf0cae038c0cd97cf1e4a50f42a0856f15e23314669844708de119c65d8ccd070a1334ad1456f8056123e0cd943d1dda5f3c28886372999038e01584e901c650f42b28511091e1a24a66849f8c6e1af2247c02b09d2038c2b285410a5250f42239307057e195c5788a41198a334c26880f12e321f7c3f187c90e8a48ac051850502e210ae36e840a878f055428c40e3857e00ac0cc8007283e19bc21580e315e22e246488cc50a7a0cdca7984671999038e003866f0cca19ac015941f0a7e11e40cc84e90a9e1a2435e80e3078e003cb8b84f6878f00ac003866f0a9e066423c853f283e19ac33284e90d121af407183c706e614521e3c0230022041c27b40e38d120f1c1e585e32f1a5c5c2ff80e32a2e0044083442b8056001ca0f8447057e19bc0cc84e908d2117c2159311093e123c490891f16fa3214651952f26be3252247c02b09d21a2435e85cf09b601bc2478aaf15d20454a4d449fa622217c42e8a01145e28cca97935f1461123e01584e90d121af42e7848f124e24a45c08c890a2a0d04311448f89b64fac3dd87bd296e38a45bb980516f510ae5788a411712324465d8ccd09b601bc0779582857f00ac84c84e90d6e173c5788a1900be08f466982bf03365f3c8a0943d029e1504075844700d60f54662935119750afe669802b09d22904003943d0aca111c2a08cc50ade1a0c65d423da83e4e9477a804d08da50d20a8c11f171104ee0aa83a70eae060207bc68727cd03260a88324805700ac064955b01ee127c09d842b032a2e1411e8c9d02461a3416682cf06b209041a08cab145a548ca099808847b00ac07b80c9027610ac0ca8b8500be127c66b86852a0e0d4c08d874b0e9a1e343a3848f191a189c0e680b9047a0afc0fb82410d260cf41b9831a8d270ab4655836d06ea1aa2313c0f71459123e02f87db145904ee02f849f01ee0324015955b09e21a4c09d93e702da1a1ca6d94c7193a5a242478c8d258e0b443d9922f239a09c490f448f80560324aad813b27ce536ca63803f0d265a2407b84f102da1a1c50c85eb091e2e1479191e300fa0a9402b836f0321123e07b80c92ab6335c34985eb196e00ac09d93e729b6040c66784cd08e62bb429e94c7007e13c411f85e5126224d4343858b02da327433f84c10d86152c08d815500fa541c02b87492bca1fa466483e50c4e111209dc0f70192556c66b86930bd632dc247866f199e) (ReplayFast.packedGroup 6 0x217450d806f18252176036807114911f0e7c686d91f1d17d61ad835f06c609440ca83710bea33cc6808d2b14a22c043e186fd1a520cc442e8d230cde1adc48b8c1890bb046407884d128121cfc3999745183117d6128835b06c62444413819506c622fc1af836310ba0d8c2fa86ff160917d61b8819506b60d8c2fa86ff11de19bc19886b7183a245e2f5806d05ae02047df45f586c61bfc69380f128121cfc39985f51839244637f8d0490bf1bf458247f982064f3a128c2510ff11f0e67987c31a551fe63fc8363104d094612886ff10be0d8c582485f86de0d6c1af83630682217c08f84f1029e3984b3a80eb10ba1bfc6828c7f06625024bf991750e760ac43cc980890bf217445f86ff183a217c63f490f8bd6343a477c1191a0a33ac16993dc91830b4c0779110917f1bfc52a485f85ae5fca0e2d3e50389217637f8cf6904f1bfcb3f47f99e0634a20d0c1a10b7607523e1ca5119ce0aec58047bda75e082c2c082588f770d8434a85e90de91c363488253059510d630594928813040c24b43ad8206615a1c6c44d248907268d0919682af1f142054151867a609a01ac4670ad100ae01a815700561ef465d868301c7066ca5a403581c6055c0158151006a0724098838d2dca001a0e4c0350056066c1d64035839200d420483f300564c1c1da83ad0f860e2c05183c1816240a21d6c0e302ae4bca01ac035075a00ac0e480e302ae05441c6854108ce02c41e043ad80561504071815707590f0622b93f48393038c0ab9572806b00ac9838151076a159c6548e5b016200d45748cc701460e140378f4128ae40a20dbc06f09b20454a4d86ab102105461d280e309b2055c0158557036e0544228806f07821eec98587cf291e07246548a2d017a10d4219861f07ce33120e4c0e302ae00ac0cc86fd1711054620481b701c613640ab802b039203ac38684eb0f7a2bc429d80a32dc24d2c3e2806b0f9e0534a8081508e1b10240db80e309b2279c29d80a32ee9072601581c90e1a4c1c3fc819914011fe6792802a8e1b114420481b7074a038c26c81570f7a2bc43868cd28f7b1bf4071470da802028c35194fe881300ac3de8a370a8211b438641c9836e00ac0e487f90f7a10223fcd5010fa21f1c2ee96e128662baa0e4c02b260e137ca0f853f08a206dc3fc95012f9e1f44a3d89e6836f038c37e8827005606dca0f8447260e14fc0ab8af103325f3c5c481c91481209e0158383036e2f2c075941f09be4c1c3fcc7bd088e0e9407184d9005606649a48a3729462dfa0dbc02b0f8606dc5758385000e32a457347c381c6055c3de838526351ef6015819b0056038c0ab93c70a820eb20dbc02b036e28ec1c28409800e32a451b41b781c6055c98d81b708a207ec07143ad8dfa33120fdc0f10a6e13640fd93eb0d561a8c09a93132e3107ee3de87c30bba1c54a0e40e3805607ec0cc80e284073d44a2b909481c707ec071815719b200ac2ab82030f224f1c22385130a821b0c9a98cc3193e52d42338a2d081232e2101c1fb01c628fc0158683197200ac0fd80e31952330c9838cd109a201bc10184b525a232b41d68aee8813575466543ad83f6038c0ad83ac840707ec071802b260e33441c285330ad22bbc23380a32696332a071c02b0aae13a407193490bfe080c204943d0aca111c23385130d864d4c51687f9146e28d451c95d514611fe608f818b26ea1ede0a784a980ae59f2204c1990055080e3db8131005613a49a485ff01c6155c204800730a6144c2238467145a4d4c040820315ce2b945748ae10d865752101c447005613a49a485ff095200d46588cbf0406325a254c02b08ce04c407184e9269217fc00380b10ff232cc65a861f01e2028c81886330951206e36188178d0a0d44a2347f9826200ac2749349000e06dc05880a31e810afe22b82be8f6f614401544a9814602c4804902f02161b6436e9033053e40920fdc4a903f600ac27493490bfe2dfc5be8539155e1edc983941f1e4a119c50080b11702136c051806f26960e0c5e58ef50cde2ddc1fb833706ea3d323dbc1fb00562abc27493490bfe2df45bf8b83070a13343db819b287a115c051846730522e0432b94fe8f6f07ec01584e9269217fc5be8b83099a2dfc1c28aaf0a722804003985d287a1f7c23387c92dc22e02204c02b0aca5f3c00341fb881200ac27493490bfe32c40718ae702aa07ec0cd8f25287a3ed465f8035192e133439ec0bb286107ee01584e926922b9c2ff8cb1146e045439e943d260e111c01a81fb197d1cf651b84db00562b9c08a815509d2001ca0f8447006a01bc5ba46e9abca1ca428195188d3b0f9c3f597d6847b19bc11e86b68813038c2a5802b0d3a0454204873d0a7e507c22387b70176300457284db074a5b8cad094610dd2140c39447b78056507c2338ae88e7b102434e8115026200ac0038aeb287a1cf4268844715d202ec2378ae500de0e941c2949688131a74098802b0812111c3db440981c61a7408a86e502aa00ac2ab84090e92611c5164409814604c40158e290f8e4fc49b9985501d61b7420483831796001c3568cc68dcb14ec0aa854b07ce1134ad095192dfe128c3a486e50fd11a761f9802b0bfe1a723e9c1550f6761049b945ff89d2300423785eb26ce14fc35b84c10bfd1a76015869d146a2b943d98467085632ca3d9c02b0336)))) (q (q (ReplayFast.packedGroup 6 0x66444580ad02b603c422680a326e6405c39d855d0fd61b042de49c78a5614cc239818102d20f9c2a489c71116056c36283310a121d149f849c7830205a4a1e844709d214ac422801100460df400f80191e6228d436289c7269e22e41a3899300f622941c2806f2baa17d47ed49c78d8a14cc23983e70a92056c07895570a1121161f3876d09d2152443e885310ae056c7988a350d8a221c43595510d0a2114c1788628a5705a43b68a390a5621d44e388569473238c4dc89c7833252c2295c1690eda0044011810912fa004400f88d7114e02b40cc80f12012028449241698302271c3b6816910fa214c29a852a82d3008c00f817d05da05a41f3815d0a9e11ec51c86c51dba14a44e44a3d8892101251cc11502ba05f4274854f0d1228e439685112e5a158430c84472dfd28e6274854f0d1250dc39649c9822a5b424e3c18112fa05740088023003e006443a81152a321db4453874923da0cc429e80f12895101629c8473070a1334a7b87c50fb2101436c8484938b15049e349c38a920fcc1f3853b27e2028c056873b1c7e1faa4dac2432269264e23781168eef0df4008802309c6150c3bb938680b3112c02c497d89d24d224afc06f10bd1db61be801100462f2c3b68ef492931a34143493b89c628d246dc4e30cde125a454c66f081121e62728492830306044e388790e06271243cc8a911b606044e3887912fa08044a4487991b606044e388790dfa507c4e489298c76598a43cc92910f204640c089c705b64ec44e1492991b606044e38929307e2522494c8db030224042c385770ce605444be89c713861964008802312be043c07a82d52289054600880231e4e054408749018a7e3b9246dc181138e264c480897d115214f4198892911b60d1438189c5127626d443c493b927620a24dac181138e22a438189c50022161c00f85771e4a5f3c0cd89c30ce6150432c89b5015a028c81949298302271c38186fd125227124d2c0a1204910262728408920324044e281810e06271a480c181138e11ec1bf890109d631ec4a44901920221e24a4c6fd139124064c988a91202270c0c089c70cb20cc41e386fd11b624a679889c8920322a429e8993066224ec983819911b624a44144711848649d21e6d27d1dae099413791fc850f153c274957a8303060414380110046043c14381810aee161c33d83cd12fa1a3438893e710f11c460c085770b0e0a1c33d895f13861984079914505ba24021e6c181050e00442c380230aee0f344e2810f0e2221e48a0867b14311c4614389c303023d5c4af43cd8302008c2c382ad04b2257c14389c300221bfc4e493111326090c1e68879021a03cc1699132879b1bfc4e48181050e161c2bb867b1c7503e607c871083030a1c4e188a9079a264c4d288db03020cc44a489c50a9e54ec7338657078e21e24a4c331050e270c37f89c90aa6399c43c829d12530d244a44181934a236c1e6899312fa0d14454811b02b606043a48e29074602844944a33a1ca0dcc85749a591520f344c9815b050e270c0088587004615dc4d2825d066228cc43c81090a32195c99f82a894670f344c988a9050e2694198897d02b6270c29b97bd032a39844e480eb068e24a405081790e761e64c058948934b15541e68993050e270c45485370d1a399c519887909d213b407889c5134a201c3ff8e2928110f3651c8f2311b64c444e486ff138a066c1e64a39867a22a414389c30022008c43c810901e254744be8a390cae0cf4a8e897d01e214dca068900947321e400880190d6e17ac480807f134a0b5c49ec0731ee90a1e1be84e3050e19bc77a93e1127a271251ac68d146528b631c86bc850f28e44e284e3145a25f43468a33050e236a516ca39138a28d45168992946b28e44e2895f146a1bfc4e497bd26be236a51ac8a9147227144af887905a61bfcb008a3494730df4008802317963c940834a3593924c444c94a338aaa04acabd482d899a198441643cd803e05f400c80cb1292160c2bf81db1252082c05c83cd000642ac11690b50c6a42da143c287145b4c4449ec6ff13910a1e4a4899306920574143887927f61d243cd980b12510a1e4c986ff1392154c71d8e670cae25f414391f5115124ee1be80eb01e22f2c4e1493782aa52cca8249318cb20f1a496c32d2ded24aeb1595f2924f1a9437049218a62397248fc4dd05c206ca48ed5eb2f6d1aa608a86a892371c0c4ef4917a0fa2446355909e91df029429c95451ce21ffc28287c72c9522fe2d797608f871bfc67547918a920f9c3f581568beb0d6c1b185f5033252d42548d0519f21e44523806f0f8613a437e8d028f8732a467d930719fe14cca5a8cf9070a13342b48af708ce028c9a58cfc8f2332a467d930719fe14cca5a8cf9070a133408f879109d62bdc233814f014633f4035934a894f043c00484a6895317d40cc94b50f86047cbe7914109d6144c0a784a90315217e1d2838507ce5c149f984328f8717d40cc9307195252d41b187c3117e217c5818d0d1a2e34940ad84db070a028c078881e90bf217c0ad833127921bf469348bf94aa1bf452947c38bea0664a1e86430bea0664981851309d250f423387c3047e14442878ca906b61af4262818b2fa60dbc31d864118f202c4bd98ec10c124114b1085af267e00441fc47c38bea0664a5a943d01021adc31e87c310bb) (q (ReplayFast.packedGroup 6 0x9443f9840511490946445869f11a507ee79288a7134626e40ad84d906621964b77819b09d60044a7540b3816606042a4894302d207ec429885710ea21cc0ad853b1e6206641f38887260e1b1c43e8473070a09420fdc9430022006403d8169003e02b4059818103f61e8c0cc888b0186234c03780a313863cf23d1c011003201ec1be8023003e4c1c08487a3114a54b41c2806f1f0d1e8e3d1935d13511e8e07895a883f7229c46b89a3033201bc228930703f626e21c6c8ad135201bc1c640b3816605a4008801f015a250c0be82ed06fa160c2bf857700320dcc1ba91d7041a4cfc0ed8115105e2f2c77a80eb0f46185c1638b771e1a24dc449482f802215dc99f82ed0b06007c10680b306ea05a405680070c2e2dda059c15d02fa0bb40c080110b06008c00f8019195252d49838109016601ec106882f23ae045402780f1114a59c4453404f9ee64024027802a816732a40594a2d8692253a48dc6fd1235270e05e88c492870df4008837f0032139c23788628d33047c34c493b8a765242479c5431dc9218e03c83da90b72f2c7948ef484a353e4b70416980220e0400f8541269211a423684df0156534a044c18102d2114c04482ed06fa00442c1801f0afe006449d807b04a221cc42d8071041a03140ed8863017a3da47af8f5d045a190c7b7425185da022412881691276270c3448011003201ec0c0801f16fe03142bf801903b6160c00f820d08a6161c01185f104ba23cc05e8f5f1ec63d747b082b1045a0bac47c48f391e654344a149c38112094434484b5145a270a5bfc06f00da23fa571c7cf30c9270e01180192e5a1be41b1812e9277551c128416984a21a249b3816904a21a240c0808912760d8cacc85251386260c4408011003e006403d89ad00de03144a780bd06863d9a4e1c01f003204ac062819292772204344855311ce057405d811502fe1d2c399893b0c325cb44c1872d09925d14483493b91ce220408a815d017605fc3a687d5127661949b489ac92772204473811502ba260c396834509da55d44d6426982b614c49f180a1065a583a128c18104a205a404486ff15c509460448169110224ec0c08ae30d8e004400f87f11162056c1988269033a09444e184db1e1226f44d6866f092109a60b4808916fe09a451a898296ff220445880110046007c00c84e309da2734084807b135a03c40378f73000e02ac0508f3e84d305a44588331011222040c08ae305da00442c38023003e0ab41a3825d04d22dfc055893501420dd48134b7fa5020b5c48342698302160c00f857f003217d405e861f0c5e03140ef826884a302240b488810302239c0ae834d022a3a94128898326d226b4373d5750dce579249dc18102d2022457186ff11022594458815b05761f9c4c1873b0e7e4c2c9968ea51e6e239c49d89cc95c7221c4ef845315c622e25bec15d05892b8e29893e31cba1ffc4b68e292812236e1be80eb01e2236c4eb49758022008c4ba8737020d25d6344855306fa138c24985110dea56641b0872c879b0f3493e826704e2447a313c7fd00b1096e2fa8ea684a31a1408a834d02ba1b1c2a494a926be1d243a889651c52213421c842d04a23c2431389cc84a30df4271866f11625c1c24b408981120654bde82ed0046161c12d82ad04ba05a40c08583003e15fc00c897504a208340ef80c50c5e02f413490ab045a42a2134d0d721c60ac48664089811205a41348019003e030c0c08ae3108a22c2571cae30176004400f80ab005602841968ff88113004400f80ab05da160c1068eed04d2022476a8b7b80562dde7609044926f24dc492408986fa0e042c185770c2e18f4318808908412dd6776836f0f5509a6134837505da004400c833f053e536c0a3963d16bf17ac03e4ae391ce2b8637f88ea84d3286435b837504d1292625e86b8895347bc2549837306912a68f7827930690a6633d86b684d313c400880190bd601f40a7425b89e20bb400885870046006413489750952048c346936902da0b2c03e825b05320532254c57f003223e40ef84a892eb007c00c8195023e03140c844a982d2260c0c080110046007c00c80c329c63c3405d845321b6432cbac81e72dad09a60b481810022008c00f8019068209a44c184530952131408f936729c60f244ba44a984d205a44c1834103020044011801f00323c3c4c486c7149201f408b846b12f22b84a7184a9017a2fe49a74ae18a5a0f9c229854902ba02eca1d973109361fa2524c45309e20044011801f0032053c0ca94e3079225d42f58ed084d313c4008857f0032048c346936902da01f40ed826902992906a679504947f1bfc4c44a3984f6464a422c6ff11711fc6297853d116114260ae815b111505a62a781691cce060400f801903365f3c28985410a5614244bc88d7114e0d1419880c3017642bc1b790b08a1306040b4819b2fd65f3c289852b108a11cc1f384470a52152451c888b02b60cc436280a30a121fc43a287c902f25b8407583853092234a3f9c0bb0fe528e60ae83e70a921b14aa887d10e920574b954845af9e14a479280110046007c00c952d066253cc471452b803e006408f80c5031505a60c080110046007c00c81690eda14ac42288e32a5a06644e3c15b0d8a0cc44e14845830205a4295884507ce0fcc008876d004604242a782ed0a92007c2398533138e) (ReplayFast.packedGroup 6 0x10ac42244ff88a626444d08689296e1ff4bec880710de26342f5963c858702cc1e482c2886b13b41ef42c38a5e06042298089086a264445182c3032a21bc26b942b0ffe38a43e385dd0c7a265c4ba84fe8587022416184ff8dfe268221acf23309a060434e984d0a5e114c26b942b0ffe38a43e385dd086a13fc34c98610dfe270234cc893124a18f61f380a301e256bc20586df02e113fe37f89d6886b14bc229942b10021ccc3ff87c706b6138c51a84ff086a618445389790cc6257227fc4e306fa160c00f866f067a4e1c10595d8886b224c48a866312310f260c080b3086a155c00f80190c7a1a6406193110eb21fc437f80bb08a615fc08b89b3079220dc1a08113023626243468e67059e13fc73b47a3893a21123acc4350d324c4457046d38176270a34ccf23086918f6059863d0d3210d4c26869d8dfe221a34cc18108a61ddc43e95450ffa4c2c00880230212214c21a8557003e00640618857033a02ecbac815521460d04a8c80f50226046c433936b10d518f60598699003210d431e801f0d3a03149ed469d83021ddc21a863d0d3a613451f469d89ae114c2ab87f10ab6200439987fd0a920044011801f0032046434e952d114a11cc1d2984d0fca1a1445c469d89ae198c34e80f112c2613437f88da8d3b0464ba284f511fd1a6608b80b28c7b155c0c087f10eee045c26b84530ab61ff49858011004604242ab819d003201ec31e81152a3220dc0aa88a48c7b234c44588e300de18f221ac0890302045c4c684351145045e23581168c7b03c47b944358a62201c40087bf0ffe20d471484d3074a114c1be83810c7a21bc34c86570d3a03ac9a689971152150c4ac8337180a05c421a86e08d3b14c440388010f7e1ff498584d308a61a749f585cf284e3bb4b1e89711342536ca838195119d1a7603888fc8d331adc2e7973311f918f6298880710021efc2698453026201bc3bb93eb132e173c0789407269914ae05f98448a171ffc07896108a13150c7344405822a0554aaa40b38166220c2028011003e006428480c3033205a44a189bf015a1e8a284c1810112267c20285090166220c45a84d511d204540aa817f0e9a1f540b48943137e54044d84509816e02ec47484d582c656da202c01f00320314202447b86723fe2202c089133e101447493db130e276c45a80b31106060422985312a1e242a202c0b31106276c0c084530176045445a8155289a4f8a059c089133e060423d80b311d222d44ed849d0c32598c202449d8a62055422980bb093a5c943ac40b3830211ec4748019003e030c0cd89c5116a004400f80b3137d11ee0448f23133d101637f89e0816702b43f94089811202cc45a8181080a11ec441850913b64c1c26a819911d114262298269127111ee2028089016622d4198815b0d8a0604008801f0032240447989db137e254405680c527e2028c05e8e392f0a1cea202c089016622d4198853d02b606044ea840513b6132c37f89e108f6114c28488e9032a0b0a284c55b0ffa4c2ca5c89870d2a52da23dc9d5116a220c24a8e290ffe114c9f1440588e614f40ad86c50a92101444180f108f623a40cc8ca9296a26fc34e89b0880b5f3c0cd84eb0a82142ca5a97eb137e23a44d8844707ce101223dc0f108f513561be89011796220c075847b88f6502224ac531092911ee39d930b16f910ce29c89c883f71d0ca0440b383f602cc38188b10022007c21989bd0156056c440837d00220e0400c8331279227342a184212e9e11ac31e807b135a24d403780a11ea61aac7a544338e0602cc4588181089a14ec1f3815b066252443078934841b2204008801900f611c44d6806f1ea107ee0fd801f003202cc3818195058603140ca811f05da06042c1801f0afe00640c8820d0c5e253c1af80bd03be10020fdc0b30e0622c40fd89bd0112060400f80190186239c05d88e70b0e15dc51688f3139a19cc198865921e242e41b890f6880342a4855822d216d0b0e00f8019126d07ee059818103f6057416184d52e610b0e0ae83e71162028c22680bb297a5b520fdc40103f613bc008801f07e602b405980890b0e15dc16188b111ce028c2aa82f70a263b9433989cd0cb240ca161c40103f613bc008801f07e602b40c083e7011215242c3847b00460dfc00c84d50a5a01643fe87ff1c520b0c44585550d8a0bdc28981532aa23b94a9642f78d320bce1b192f685870bb40ad80a327e2390c71f82f70fd64084179825d0586409a200c181089a02cc0ca888b11ce1354a5f41fb87e602cc0c0801f003211c40fd81950a12030c2958011003e0fcc05683e706fa113405d94bd1ffe43e43fe84010146229440388b084a31864b9641fb87e602cc2388181003e006441780b303f606044e383f308e2113424083e701120bb42a485830b0e15dc2a2867304a21b143698555023e544c0a995510fa210cc0c885f5017a196488044338166060405b8433074a1c0c4d649c78302113400f801904a224de1b180c50bb507ee1f980b308e207ec0c0801f003220be0be80c3089a42ca0fdc181016602240fd8ee509ca142c295c8d311ce113426c94bf1115142e289850b293a1a620fdd685139a22b422594be81670604008801f0166066c7928ca9296a02b40fd852b138e22b234cd3530d3114aebe7851303365fac0c083e7088e007c00c852b0186))) (q (ReplayFast.packedGroup 6 0x5b2a3d9c5392e751e8e0b38fe08eef5d0c03d476d97f661923acc75727e11b9634585c52c791b4e2988a408d3f0574a91869d869260c22e0c1552bd116f653380f1162d161ec4098728aff17d41b644ffa3ee1a8c8fe44f983623e54216d1f703d647321cac54307290ad615a91e8880f15ccb54438d8356002c00f809525f5063ebd9820702c2063a17bc65b28490a1e8e18403237509be808901904ce403a12ac44d30c1060624b854482d730a40b4c6ff185905461378a38822f2c4c37f8b16822304acb5c41079596073458340fb97d619645f840df898260b2065c7031b25030e2788195298502ce0928255232d02b61948243068a057408d82d32f0e03ec27c80de811307642e0407b816601ec48d808906ba0d9c2bf80ad02fa060400f801902d6260c06581df129e02fc1a790cb039a241a03dc5870aee02cc34d80c30ce62404056807b03020df45e580eb02d2045ca0f8447022213743e98106822305543d988748187045c1be8ef5015a01ec04480b30302004401180c30336044437e89d7307e3fac08794da822302cc056808900f60604061837d0222133c0cd81550cb24ffc8e0838502a254244ae4151833601ec044833d236e0ce40b489248223133c0aa93ff12b660fc37e89b281870df477a80c310e60a1c9b789a881870df477a80c3022205a42164111822205a49b7887482230df477a81691371030e1be8ef523be044406184492b49044632c80c3871a21f203dc111114e060417b88a508920e9405680b3011205ac458815110a6045426e817d0a92004400f8019018601ec05d806f28c21a84706872885ef05ac08b88b082a3229c34d80110b0e008c00f85770032240417b86732a5a054444f86810236101c08b88a4880f133c2398549074a204a17bc37d0cae196c32c889b081222b2088c0b302d21c0c458410790ea268c2288e06811302cc04481070e06266a083c0ad01120604451816908562642056c107011202cc056816b13363cc437e89a0820f13fc0b588b105ee220405680b30d3600442c380230aee041c4e686730212196407893cb0fc61c54a5689832af204444b2410782d60bdc27f80b3015a1a6c1be801100460d6c2de96c3080e041c37e8499096656344ef45bd815a02cc0b584ff06b6058c19e86fd13be1b342de4699888e1a7a27fc4ff015918f6320856885ef02b479180ad02d602cc044899b0aaa13ac0cb869b05ee144cbe746278d0204643f24493a70e0a84249448fad86041c24c442d8cb226e2203c37d0022008c08396c3092d0a1e32c89a881af01ac06b416b8e0602ca056c0b3015a1c0c47340ad82d6238c29f84df111602cc34d81810022007c00c890110ae4d2460088d711a6030c056807b00de028c3698f3c82d705a404488cf0166060446b816b0f6a045c469420d8cb2428208bc4e706fa00441bf8019022d05ae30c9663080e23aa08bd4b508de0f6c0cd8078816702240c080b3041a045c14388cf262223ac445897d1326123c46b88d30d860b0c471816b080f187c46242c39e4a1db20b5d4d50fa21f1c29d83e70a920e14c2c955102d6101a143c2c3050e045c0598181262222e40aa842d12fa264c4e0848f2bde26ca216c113023625244c442c3850e10b416185130a220dd41b985bd8b06007c10583208587045c2168011003e15040568019041a030c05986e3030216f430f82c30fe6225a2dec1810b7a160c2bf862e8b7b02ec85b448f89d20df4008837f0032111ca1e819b10c6113422889a2885b02cc08b81812f9e1db4216887d022a25f445686e5137110b6059811709d2158422397cf0302123c42984d1017610b4453899312be2292247c1172f9e0604216842b0a6e055443a811501e24dbca8c87491c52562a216c11712fa02ca143c0b3022e13a42a7820d011206044518155050e2684216886f0eda265c268853701e2123c2de85610d82111c4e48e07132211a44c6448f914610b43b689970a6e21bc0aa85410d8627244c8442d914605542a785491cce5f3c79286c312e215044cb899107ce55443a49506850f045c0598089041a123c34482871146008c00c812f10de1db4a9d8747132d0b0e4be8946822f0b0c05980891336045c98889de822f0b0c0c0863d0586045c440820d11ce22c436180b30302189c4c19369135a10b405f894e885b04540aa817f0e9a1f54c324117858602cc1be8117139a22a44588965066e1b0c10688e7030210b431ec61f129d10b63138983284e18e4216462786a61a1496b9506885b399c78f83751d59045e16180b3041a239c044899b03021204c0a89830d0a0d4c08d8473116205543f886c30a92541c3a487510fd221341f38439137a10b408b87b9099a26b2245c887309a21ba106c0b3041a264c4be808903020044011801f00320664c29848b088e189c45188a7114a54b426a8f23099a02dc4af88528c4f06642458011003e25f4056899301120df427f8991131a53f44cb44ff803e006406284d4841b0b0c458808913360d6c7918011003e24d405580a109fe51b42628113096a0b0c4588881016606049b389ad08a201bc1068c730eee273227fc01f003203121e4c4d329aa1f3c31342c3879202cc0448181058618f434c8991119e14b437f84fe8d334c4430c81810f462b8231ec6ff0c7a233ca4288ea8c7b14bc27f94851382) (q (ReplayFast.packedGroup 6 0x1d243cd8af330162b7a388c08909d2226c44c84338d121b24334408981122c5421982e3159510ce044878b162614447988ab318025bcc5858811161d02263c586c90d9a10cc7988b591662196c17080891346095c3888b22811310cc79883630f161b24366852529e21e0c04486950256064c98e812681132b5c59882571646090c04447838f1610cc7988b0088671e2c366843316b22b045988115259e2c8c3668b3102ba5cb4580862d06922d3405f81870e921e6cc058aec88671b34219878316662cbc55b82e12dd11e0e21986770262042c3c189930cba2afa4c9c2e10a22045498a8c012de62cec4088b4a8f0710cc5aa8ac31e6e1f64985965d160510ce36686c1283e1e0c5998ac302ba11b4b798b4708662d3a3c1d41f088e1444364894301d61b3432d82e113262adc2368c012de62aec55c8abd00de0e9409a872f0e621f3c3c19417125e1864b968ab493271444364894301d60b8426e93d70e5e1f3c9858115283e264c0bf815d13531b34288846d18025bcc5958b292a022cb24c9c5110d92250c07582e109ba4f5c397930b0d9a264cb2e8b7d2de62bf24c9c0bb2de62cb23c5c78b13411e961b087a48f171c0c4c9878a93475cb4316899186c21a54292812b281e268c0c9478b8f160d8434a8525132204ac0c9972d0c5a503c4d1d7cb25c126463c586cd1666264436485111586268c07585f309c22cf4297972d0c5a2d3caa48b0293474e3c1a48b028f171b3459989910a5e1b242888b250232268c32b811909ae14bca888b3d09c217cc075878b125d268e26b85112a222cf427084910be62d1c07593a12fb126464c889a18e062c524c8c6770262042c381899113270b7456c499196aa2314759465d85c203cc32e9144927b0b7449e495192a205b24c6c4b512a228624c4d3790cd6301a28bc6c92fe23bb441b8516930722e44bcc34927f125c62d185a1270d18461a286110639210e292851109c61b5435e85bf108505061be8f0f028239a24b2c8632ede248c073895facc2051a495c92b12b5257626086f892b714c4403485990b21b247bc49538d1213a484c89518b421af24a7d3772ba12526a0483c530111df63be9236928f28543818a129287137c2f949398e062d4a49bc1232d5e0b2a49ac4e50be5249632d86611b251c3e0ad870f27b229ba48dc703178d246627889159ef2502a485c22b046648ea483c5ab0b4e20323d2c12b0f49184630887a08efb07c48e7475f89e205b23aac24324d51d4e362815b0efa0bfa39cc4b909760b2a2cbcc1d06a62d82177c2ef1e5915ae7468f3909063caa177cf390d4e3c2a124c6df1e65014e28e96da806f5cdc2eb4027867200aa000c0371c2e000475884bb095a009c7948e8331021c7476f8e4b02de3b6c0a6813313ca079c0f98ec51cae3baa013c0371dee009c0008eb100963bdc70b84b7097212b498c933f1dce3b6c2d28eeb0d760f7c35381f300a5009e76d80371d0612ec256814d006e385c09980011d62069c23c93191dce120c51281e703e63b1477585a50b8a009a01bc0011d6200dc7948ef72b9246f42d58edf0dbe3bba01bce831db600047588479097212b4ae49689263215c42d78eeb1dce3bdc35d84830d4e318c0f4967b1d8900be2c981e50b72175a013c63f0c723b22002c3bd005d000676d80011de600dc31a80271dbd000630c80011d8a147428d84b7097212b40028249088a0e8477581ef0de61af41774249800a18640008ec50a3a12e425686f3049259ec2e28eeb0d7a07bc177c6ab18d5092601b8edf0c32147425c86f3096e14342568e1703da1b7462f8eef0c8218fc774856107c211442298c4e800b1bac0028ee2848f190c35e4053877a314201bc3751d3100b602297b0804f1b747774001800200161b98e98800300042cb85931dde18fc775400180021d7c3aa84b90976072c16782472fb6009c01680371c2e3a0c4838e98800312e425d81cb059e091c77182b303c211e400287390ea60004a1781d11dd615acbed803b005a3b9ca228e168003078423c800100a65f6cbee8e170b3a3baca228ee6848f097c131974b1db1001674c800506ea3b7a002cee3056612e425d81cb059e078428f851d08fa11fc19382750642097476c82ef048e092400290fa920f11e423f8145021124064808ebf04323ac2480c21f04223bba47fce870266388a475d33b1e524e1a474c5a72f01006600c801f0181236e26693bc91af4dc4a9146f189821bc421e48d388ae4252453c0950181203640688a722a6448413e914e918b19845aa44a9895260d48f748b9802a006c06044a9b06612a2453c80d22a609d413c9124914b0c5475d4897912e026c22085b700ae0254bd980811e46030244bc933276e026ca2f97e4912742249048221256d21ce07381088c0f181c4a788730e062542439c07b07020dfc00f801910e6254c31684452fe20d8c06048738c0e1bfc4a7460780f6119c3038872910701ec23386078332181a43ac6592dd921ce03d84672de6254ca1e86fd12a100be01797a290d71164a5f413989ba04e212ac53904a9106629684188bb70d8c2ed4863824661a242bc4d130b9214e26f97f6909b1a54a3748378d12606a417c0bb2ef11dde26895ae8c0f0e043bb409b8136181a409c54318151fc673a807a8f734c742bd934680c74c9403147b58a92) (ReplayFast.packedGroup 6 0x5f3c5e381550916584c6db448b8d9a149417985112f9e2f1c364893501fa5dbc6b9868105aa055468082bd18850e9e366851115025f3c6de407f8112020c19b86c90d9a1444383807f09161c0c3968a8102aa24d407580fd1a060e9cbb7873b2a4235d2245c07f0e0e020c04484d70e061b243668c4509160b7412b81b313462f22245c4d70e0614f43668c4505ba06cc5e487a51aea198c08c873310025f64a8897651b5a368c22394ec80ff1c1c0448083066e1b24366868909c6122c09880ef12ea19a409884e32e2e1af40078017026217ac47d807f127a262a245c5110d12138c24f86c90d961b34290848b0e8e1d7477694ab123a00647bc81ad128a5cd447d896f039a0b4408d834f0ab204ea00cc37f00f6006431684448ebb1a2427186c90d9a21b4437866889171b2436686e306c65ef424597f110da4de23a3c6c90d9a233c466891914111cb6366852515020bcc5e447078106022436687030e0e1d1c3968db88e8f0224041870701de0cdc366872d19fe1d1c5e28115074e04ec39d834126165fc4202862d1b611d1e3668083011214f41b189a32fe235c431686631b621ccc22992ee8e5b03bc19b853d0d9a148436085110cc23cdc7ab9757078e1f8c99684470e8a20e40b886e1013a182c1ff84251782268c6b747078d821c0c19b853d0d9a148428887070cc203d42658489269a4ffc3f1932d088e05543a2883902e21b8404e860b07fe10945e08dad2f7a29e2383c6c90d9a36e44cb8995123229f2041c6cd0a22020c6a2870714b25f3c3a347078d9a020c6a280890e0e350439687478e06350a396c6c90d9a1444798941f2de6250c5cf844708da34fc07587d31a791c1e36680831a8a022432c87031a863cc49b78b9e81071b344ac895701121b243448f792c7a29643838d410e5a020c6a1472d8d9a3cc4bfe8747173d020e366868912ae1b244ac8f792c7a296404487071a8233740418b9f06c65fc430c862d1a7e0bac61040838d9a1a244ab86c912b23de4b1e8a590e5a020c610472d8d9a1864316849d1a7d020ebf8972d0682020c69747078d9a1a244ab86c912b21c1a377c3410a291ad6436896f0c460d3c4a2451786e2145224fc9710cd61ad2219ca7f1e6228220a0c6cd0a422a046de80ef1e622f240aa81150fce1cec39f930b0e6605fc05b80bb09ea36d49738da281131b34044849f028227bc59886cd11462284364870312322cca0a0c49f0d921b3429285170282095c37782f30eba1cb42788433113a225427d888c8ebb227c9af888a8e5b1d74396870326be2b0a3aecb592de22b02377c0890a2e127c4fc814113da1c0c4fd86ef2fe20d8c9af89e28ddf050404489ed0a2e27a41a182430d9a1b2412b832b0dde17a619f92768283050424f80890a4a425c2f489f913c65cb44f486190c5a0d2441789f48ea31c0c4fd45e986c205042f4471186c217a64b2972c8a2f127c58989a1011227ac44d88990865050636485e90282226444d89190282127c4d08b1282831c442f4849f26be050439683610a2d1cb659287031645145e34a85e902460b2c970801b002a1c449af81410a221b243668937126a19dc29282f3093e1be428b865b0e062c0406089788a2f23143168b0301825d741a490f682831b242888e3b1dda168433d81410e5a145cb9a889c8e5b144471d86c91dda168433d814106c21bbc44e87168e2314942f482f3093e1b24560888911161c0c48c8ac28bd302242f489e3011227ac24f89f90e0627ec4d189ed04861b34364825706c65fc431689e913ea0d0c229863b24f517a6448849f81121b342888f312f9e278c4f589ef093e27ec161935f13d9127e04486cd0a225f3c4f789eb1e62278c96789ed2e5a186460096f313d227c44fa92f930ca1f5c3a8952288671b2448c40898e22022434481310d921b342888553086617a4195878304ae127c1b1875d260613a41b8872d0d7a1d5444e8f788eab0b4c3aa475d96460b4c121836f24d5127e04497f10f06022438884330bd21a2428885530eba13a424f85608ebb22c44578b2310861d745a94783886602241618b0106c20224344972d0d921b3409385c708660b0c38885e90f16268c56042c386c24c94364953b0a2a254c161867a8bd31b3459888a111462bdc2f48b1906c214522f4c51109d215843668f31156e2e343a687d5135110ce36685e901121c443c18b191eae2cbc27184328f77113cba344338d9a228c45084328f071b342f488a31142022438887bb2a5e2ca4597866108b65d5a2f4c0890e221a2436486cd0f060d84b969325024e171c2f4878b13460d84992972d0d121b242a9888b1ef24da431688430d6e2ae455e8abf0cae264a2f4c6890aa6181c42185e90c5a2bfc57c8afd0cc2264e22797568f1705741b0932506561a2409886c1069259743a4879b0bba0bf479b82411362605c4c693948f07022438887830f160cac1698243132526c64ba88ac93271b34364825713131b3419f926a8f1702241b197f10d9a1b2412b8711113a2624316866101e62c7c229934c8f071e0c79b87d926161d7455a965d15e91e0e3c5868902621b243c189750e0d2626590889f09c626223c5c88926be22723c1cabf26be2c82388c6cd16122bcc3888ab306921e0a388caf301121c4458983632fe218643168b0f05d62b2a3c1c15d27f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14f4360851108665414414874901d638a43cd8835271205dc17f86570dc2086c015437b8a420064364886512290b86041807509c6148400c83cf03f6022403f833102b6163428880830d1201d4122852100321ad436686c9079e095c044807f0662189c3aa84e30a42006436488c9122901d635a86cd0d920f3c12b81fb011201fc198815b021601d417080ef226a090c2db86230fce0d2439f8cf1265a3cda170c33105c2284450380f513690b86198815b0a7a4d7c5378a450e1e4ffc1a4873b0942612a056ca7114a20adc5134075879e07ec03f808900ea28142198a4302b6123c3a4879b301628ba03ac083079e022403f833102b614f40568433053a20a49fd8ce50e921e6cc058074815b148400c815b0d92231c1bd8ba681070f3c0fd807f0112020c08582e081071ad436686c9079e095c0fd808900fe056c28883a718025bcc4a1941f08da03ac0a080830162502493c873b0e7e4c2c39980ad091e56b43348b9d02722eaa334d4b91a6605fa247ca052972295a056d4090e821f24056848f26be29b4518825514d5123e5078a0d04aa2802056d4090e821f2439f8733015a123c121813920722e1a247cb79176a09545d940ada8121cec3e7930b123e02b408a97c7291a36021d3c6b5079e07ec044807f0d921b341d3848f01de19a448f80ad0c460d2467a46698cd2123c12b83310ea90e9e1d386ef1a721c0c69b46ef8662056c36686c1068a52e43a4879b30120bfc3779619301633a2377c7032c16323235ac6cd067d19a6ac88bba891f251c9af8a730e0629c2011c02300220df4247462781de02b4311834106925fc4bb393788b1b1634a0545b7976e198428c458d8d921b047bc885910c221a415bc2d104860ada219c3450692336a1bdcf790d6e195c28c42e18a2219dc170837b173a2e9c5028bab05b61964078914486f70cc41bd84331a7235941a2829c88670cc40ad93c91a6a1c0ca5c8d630e963004399945b1a950dee0ad8a6514c210cc52b84cf18025bcc08d868114b6297caf2951885c30cc436686c904ae19dc1e681af05c216341bd92cf14de3eacb06458d8662056c077891f015a364c492851886f729cc551824301ea198489d42e18cee398c1708a1514220dec50342e181de44ec8a282e12b7515666138b63185624c450e43cfae5a1b2434a83cf0d9a04b4314836103b6049a24fc33102b64f243818d628867298c218c70314c90f3e1b086950d921b342c6869506c21b243668127093e5cb217ec70314c50a3607782dd079d07ee2ac843303f61494179808900fe0cc40ad853d0d921b343608257051a10c412187030b6e2e641a182fd0f421d0caf48b86856f0d0c0e682b68b6f149417986c90a423bb427880191ef222ec27d88c288630a3429282f30d922324465891908610a3629282f30662056c29e86c90a421b0428886110e0605ec00c85b71b2624d4075828d19e916de36086110d921a2477693671ef225cc4a0848b91ae256a219c08900fe149417981fb0866156424587031755122e219815b09160d14a5c87030e921e6c674980b191d15661b0972d2ede218c24fc629002a076a245c7031a7110ce29282f30d92148471d8eed0032195c7bc9735118e25548fa8912851b056c3b3952283f701fc29282f30a225f3c0fd8ba919ce1a7c64641fb8a225f3c29282f300fe022436481fb01d603d4146848b126a19dc2198dff06c25dbc32d89831a45122e28897cf0a4a0bcc36485211dda13c424580191ef206b44a684fb12090a3628897cf0a4a0bcc36488e711ca2fac48c893483f71444be7852505e601fc04486c903f6239c47289190a225f3c29282f30662056c36486cd17e20a345dc869506c2048c16596af126a4f545f5428d8cb61444be7852505e61b0416a892f0f021e6418e83432f8507ee03f935f0a225f3c044807f0662056c29e86c90d9a122c0fd869506c2048c16582412d5e24d40ba89490e7e0d249968d2917ee348a0fdc48b0a225f3c044807f0662365c32d81fb093e0a3416f8c38893f1444be7849f187107ee0fd8784893f1444be781b11939122e28897cf0a4a0bcc36485211dda00647bc9735130110ce6ff96bd17d510c63818bba874f2eac3818ba8858713c411f42af8e864fc2128c77d1f4905ee26593fe8283002ca344083ac725ab203fc08901060cdc29e86cd0a22050403f8f312f9e5bcc4be817b0e8e29eca798a7882f70504288807f2606220c4be96f318020b0cbe78f310106022436680ef02f6188c35a86ee82f72e3c5d78bbf17862f0408c84f500de02f499a938c80ff0504344807f0106022436486cd0a2226644cd8d011ef258f453f817b1ae61c2c5e383632fe24de47ab8db7048b138c24f417b8d9a1a244cd86c913323de4b1e8a7f066e54bc4d18db7178e19841e3414180fe022404186cd055e04c40a0891f0a7a0cdc07782e104a22f1c1b1852102f618b42db94af048a1be46d080b71ae6130403781392a861cd46d58725271905ee157853d066e03bc098814105c2247c12886cd178e26446b981390e6238a40bd817084a3137436685111e623004b798bbf178601bc2a48451074a4ff409a85030a0a1cbc31387cf175e094421842af866e14f43668511074e122c53f843318025bcc0aa8a7714f653cc4168a79055e29f2245c65b066e1b34292851105e6) (q (ReplayFast.packedGroup 6 0x1564141827922b915668d4827522d904960ec81db0d2a5daa088c1250256064408885912639129e37f8c1c890f5e94b2a42d585aa303c608834718390b5616a834b068630f216acc2f06a2311a144d2f70a263022121c68900461bd20bad66b0b2e303a0b4c7592a0d04ee5b68c37189a315462e811b2bdd02460ca811f2f7250a202fc05f01222dba09bc343301502465b38aad16ca1c0c04889ff16e213c437f8b7302b622f445d8eed026e4f845b1817b282a2db209bc8bd117620c2048c33102b614bc3d6811916c61c0c5b880910dfe2dca048c4d70d121c6c5b680f1092a146439f8e290cae1ccc99687ff0d7204dc243855b09da0eec5b4405f8122017c62187031889017e09d817d01220d140b48ad718ce090c0ba8a272d1a1d243cd805f02ba602c60c417586620d140ae811b094e1a0436286570cb21a9463093c102060904272855882d304ec1a2815d01221c0ca5c87490f36306cc05805e8277024461c87031875024609d8acd187223e447b8c2f02aa1bfc61e868902d2307c011817b299a1bd461b83410c46024450f41698dfe30f419888f711f21cdc6498831186e0d0414e8a1e82770a240aa813b188623f447d86ff188e05a439b8c41192620c4608834114424ed414e87490db617743bb416982aa1bfc623868911f623f4610802302f6533437a8c410682188c51080919c7620dc048413b851204ec2db817505aa1b14308816882eb0cc41a281550a7a1634a5c87491c521e6c0ba980901d6090435b8a1905521794ae487688b6f38ec2c6c657094f47d402f42d5a6be30a209dc13b05aa017a09dc331068a1b1408d84a72972184409d86ff0e9205ac0758a2b0f360a74c048c650482138c3378559854e161c15444a786620d1429e8a272d1a188c14e88290e9230a463080eb0f36138c3379857092e602435b82410bd64cec15442d586620d143628155297218443a4879b3016286c606829d0e6e305a144cacf15ae05741a2805f05122794b4687490f36602c56442898512223444788310dfe2b6a144d35f1595090e34d8243094e1632121c69b04862d8c5658c21183e057408d8331068a0a242ac97cf0a82308c9f887572a090a2626f853f183e2d8c610834506620574be78a1d2d1a1d2471493f12692308a121c24316ce2b3c0aa891f066e28840cd930727aa3102121c243159a2d9448f8a1f09d61bf461e819b1e4a32a4b7994b50ad230dc6198c350d3230c2121c65b259e0b541218aad0512056c5b69307033627fc26e884a8b1b163461444a78e06129a2c6cc392d022dba253cb71185631149af8c3a89431b3478c449f84ae5ea432893e6891f5f2c25340dfa6ce17ac06f445f81424fb221dc5f525ed10ce38f87252616200c395817e87c313a422f43d18d9a0c921e7c10b10e60a921d3c20b01363ef40b3852686f74b24962431da4a61a8c92742fd897210ea17dc35b067a0dda164d2f128650ade04a80c4851b18e431d83e0850f000c817918d042645a2122c543059107ee27184c682731c0c67440ad850e40aa044c3311d8d020e9a183d109961344553407fac2e10cc5ce4075901a5abc25440599fb21b647ea402380b201d41b181fb011201fc19886c90d9a268c12b8023015a020c5398a5304860d0c2f44083815a008c0418075134601647988363011201fc0ad86cd01de1f9c39f932d1e6e04e43d684d71242364c4c380b310d6114c6c494551b1d04e669496031b2e0d0c4a440ad80461b3403f808903f601d41b18f3113461b2412b86c10e0604e407780ac827329c4528824306860b5493640ad8e060cc40ad853d28121cec39f87990e6602b45388a5106860c72056c139051a30e2011c08300ea268c02c8f3106c607ec03f8089004602b4075810b28121cfc71487330ffe09143818a63027234da122cd6914ca135c9f1886b08a6355ca2a8d5e815b0cc40ad80ad1ad234e45328ce909ae0d0c4358d570c2a09146b280f10a321b648a842458c2a1b2429085110be60e4c259841f0c761be2056c2fd0d921494288849f0be612cc25a84e10df2064c31695330e0634dc6ae8d4d1c4e0d0c673402380b201d41b181fb011201fc198815b0a2202b4059802310ce4f244b040b38d921b2c4a740ad8d921b2c96689690c525742041c6cd0d9201d44d1825700b23cc40fd8579034e5c5c33a83cd12ce1c0c4b1405980ea3cc41b181fb011201fc198815b0d921b3436097f1134618b412b8083015a5c5c05987e70e761cfc7148799265a1ffc79b824512fe26044bd84d7124201642278977067625ca122c0ef035606a412187ad063a449c8958229129902ce43088690686090c059837524ed02b6366833f00ea0d8cbf8863b03f6144434486c90c5a01ec9bc82450216020c4d18f31011201fc19886c1015a0bec07782d305ba45249b38c311872113c61a40ad8662056c15b817b01590ade5278a6f056e2892041c07506c65fc4316807b0d1207ec36486cb0d9a149428880831ef24de412286b50c6a3ef41bb898d0d6e001c0c985af05c22dda17dc6cd0d963ef403a83630d92268c12b808900fe0cc44c4928105f64922170d4e90012573a041c07506c6268c044807f06621b344aa893f06860cfc0d4985f246101d60fd808900fe1b2429083cf0106006403a84e305c20decad683a7118e24521d3c33102b6) (ReplayFast.packedGroup 6 0x5fe244fc8df11c620c2380c5a50b5e1aea175c12d0e020bac417c36711911c06c0a82eb9e460bac46496630c3218b43718701105e1e5e3818df48e031c0c44f8d928dc71c0c5f642eb9e4614c498886ff1b2a2fbc693971b0e9238a42e0802a825b0bac0968b2f0dc62d54380836716ad1b8e98886838dfe2d5a096c2eb025a212c4cb89950d061bfc3cb8dba8d071bfc3b68dba825b0bac09686e30e160d9c341470ba7b604ac38546e382564f6c37188c90e170d643469817059e4c741d085712b0e1ada096c2eb025a1c2a0d9c19d06ed04b61ac836711921a340d993ad2a4e4dac35e812d1e75232637f868283670d9c26b86ff17de359c0d982dd18c91c2e1758a7d06ce14a637f8aa485d7049c37f870b0a520bac4ca8dbb132e212c462c36319250bae45e86831186598c30c862d0e06318c69282eb1be922f619e9311154a36545ab8d270056319419c80a105ae01b40e690731f7e506c9124529917a14a2385c70b1b76212c3b6c8bb0ed91c2e385835b02c62314a459663098a18b4a3697cb29825f041e848c5954a36545ab8d67066e1cb433187311c5205c40508cd28e171c643b688c30e0635946c98b5517da1c2c69248c38e062a8a45ec557033916469c893668a53164437f852905f626546dd89971096566ca0145298b221bfc2948dbb109622ee1b182428a53042c9b185288bbb02840b845918dfe1644341884b0bba1c0c6c98bed113f0d3c69246838e06380a2c8c6ff0d06164498886891ae226545978bc514fa265c67f93672806135c0ff8d9f0962113caa18db08b232a946ca8d2718ca07342c846838e321db433b868310971c0c6dc4683acc618e4c4386828edb090c9888341165e2f1453e86231a811c665528d9517de2d5c6b384d702aa212a341c10b1b262a8c5aa88c11ac914a65528d9516ae23046b3432b88b609a20afc8090e4e117a093c1271bd614a437f8de6824f14a46f381271b524c4444f41278eda2f6c3418de9024e2a4c77689b9136e20dc38c83611b0a4d7c4188d54824f1db45ed86831bd21a2436282ed137226dc45d8d5526be0cac6c283612e5a1bd436481270b8e4e544a896a70482344c0ae834902be597245dc76d17b61a0c6f486890a52379c29789b9136e500c9b38d130962371440c844f088e378431694e10a4210f23b6c5291bce1db444fc7031bd11db61b189b9136e1a8664982428d0714a43818de685fb1b3417e45298a522f6c79881991bd652d436186fd1b8a37a498186ad0a2637849a98d850d0a344c05e861f06a21db421c4247831a131412345298d062a4c5a186a11bd205540cd93c70a5213ac2b48fb508ce36146f0811b2a321d2471485c1197d1a863418a9303364f1c28884eb0ad21bf46f594b508ce50dc6e28de11b0a344c26c811b171a1a04af24683822a04c43418de12de6119c6f586fd1bd21ab4a288b430a52344ca9587491c5217040034683826202ec3508dc5180214a45a1944f0e9238a42e086828d4302ec08a854d09b601bc22883a528c2227c6f486a10dd1227e08a84db08a201bca4d85cf017613a435e8b430cfe5794a27489b88a206da17ec1630aaa0da4a4582fd25c9223627494029057065c27594e7105600fc79340df88d6037a205c40b195237aa205c88d0816396a446c3e71bee0f9417694b508ce37642b484b1087e10f496f8d2708ae46240fc8cd2881715046f58cd302b614f430780a730261d043e4840b296a115c6ec4883911a220a44cc8991136481411190429137087c110908491334274909821d2561223e0f28fa2911b4cec2494111a6520442441d5eb11d655acb8948738a5a029422c96d890df2f2c20a941e90cf07949124865a026452c10d912e90c71bfc4b5486184363f2242ccfcb03d648ba421c513064520b625884b30b990dfe1bf8381087a01ea414c43d100724cc04d843e8897356c2258d548fcf2edc5d387ad17891f4e29988da8f4b003c01081092c611e3e69183551c0105ceacb81550e9238a4c2a817301de358a3c0c7812cf22e5c1a58bf28f1b0d2c1a18d988f17003c010810e8f0b03d429b8eb517ed1e0e00191a68f0359e45e3477d800646323aec2d71f8d023601e80d901191d5669b8d3b0e0234e23a3c2072f6602640c547359b8207e4696472d81ea03bc552472b8e5644b4929827324851cae395913104ca491a395c27f04ce44aa38fc78d270d1c6e1a6829c8e1f1a3450c82ce8e0f0d3467546ef8cae05b2369c01b001a02aa35ac45318491a6600595fe8cd3048cc0b465582ba5beca5c46278e022c02308c701166117ce50c98168bd315c4a3345ddacc60d7431a802b2372000c9db90590016409c11182212356458419e931e8bab0d8443145b78b6e1e3c8b945b78b6e46940f091668b6f07940f4915c8b2f467c7c181f32361164603682d70ca9163608a84d70da5156e0378b68824b0b1c2e381248503040c0a3416180ae031c062816125ee4192135c26b0ab60a04ba9800d226d156e135982507d615d4b5a828284db4c1c087426b84d609b48ca855b04ea09e48ad8f29233909b6131826704c209948db915f1e52444a135d19f23261754135826d22223ca48d4455ba326465413b910e85035d4cab582808ab30c6cad5832085030a048cf915f04f6444a140c55922ba0a04888455984ea09dc8844283a746))) (q (ReplayFast.packedGroup 6 0x1bf4700936309e62faa0dbc1b707e604b45a98db702b627344e581a30a7a1b141da8beb07c23804691802b2bd21cec3cc985a876b0fcc0968aa1076a2d4a1f0c6892b360d8cacc97f104861b2c39841b787e604b455081a3036e37541f9812d16a611ac6ff89cd13961bf47009721076a2fac2ed8363016618541c882e108450ed66918db70d8a24620dbc3f3025a068c6ff89cd13961bf470081b707d218b4aa184610c56130437985110d924e5446592e30b4619120dbcdff0dfa38045508db7139a272c6f981b717d6176c1b18d23016615cc30a97c50efa00aa0dbc89b1bfd068e0db81a309420ed41f0844e876b0fcc09689cd076912860d181b700f60ed44be844f88d24d242598feb12490ed60d181b707e604b45a98aa11baa0bac6ff84ed26d236444488beb06ca042c6b180ef066e0b4c1ba913c86cb08fc1b242eb939611ac37e8e0106ba3fac25084b309820e44b9141a3836e1b9c41b82eb03320f840d142eb87e604b441b844f17d601bc0db86e70fae37fc17583e9076a1184315837506ca042c6b180ef066e02047bb43659a464c44700835b06ca364463081d90eb920de373817d126a22423ebc6fd1c0218b4b3146e78dce25f43738199036e1f5c0d1cbed0dfa2fbc0d18fea8faf1b9c0db87d715464d2441b84b31fd51f5e08a86e7036e4d242598feb106e2d546fa802b02aa14f4a5385c08dcf0fcc0968df307e604b455081b711222fac03784510dce3804691861f017a61943eb872701b51b9e1ad931106ce3facb318dff1b22131430c945b28da1cbc05b8ae289e7045426d8feb2cc619fc30c8d23086e10120dbc4f3033224d49a484c912fa11a40db89250dce24745f74935a69212c423684690a820fa4496d3012b8653a4a6949259bb21bf46eb46e7906e380c6dc8aa31bea0d34a54815d022a1b9a41bc6fd154a226c6fb41b789e625f4236819908d20fcc09683752de6031c0db8bc505d62f445f18b950662114405e90e8836f249449681b71b722d54bae8331106e43a2496c9f714fa2a6c19884512eb5249659d8d9f1b9a342419880bb06920dcc87241b791362d2c6d88331106e06dc49690e8906f1b1422889191a3513ce1f9812d1b6e2d4c2798dff106e38044488beb124a36441a3853d0d8a00ac0c9873b0f3224beb148d22924b14f4095835f302e00ac12081930e761e64c04834b1a4520de1f9812d139a272c44886c117d51cc634493e10d7a16fc1fc45f1a6be358a279c3f3025a27344e586fd1c0213cc235889117d60d8c05986150adf0e442f38423015e0f72279c3f3025a1bf4700869b16a614f46db86c515423754279856f1b22516c41b87308adf154c1f9812d0d2a0d84b9686f50c5a1474015892517d604ac2b785f0925b02e468d42bd85b20af227dc0b91a45127e24f84fb18c102ce0598f18924b0fcc0968aa116a6604469147218e420372415c35f264a20aa491d7892999247e1a3834d176d247637e8bec889f2a840cc8a1085d72d4c0cc8abe825b049c09680cb123a113c1758683919e1a0a48ec2eb089e1a0c48acb21115622b41768e3b1dda20c457f97a92d222b54bcc8b10889f22ac456844f0dfe2d5c47582ea889f2c8422782eb11b722ac45686830d830d8c350444f93ee14bc45588ad157e1bfc9af94b90e062d5c588930b16aa500c3fe84b109da50acaa18b3b089e2d2a303c5110a421082065c0cb025a181c093464d82461a542f8836112465a74b27829112bd122e9b48d2709163762303c6c10c9a181c08f81952732237c260954300f65eea303c64d0d821b8c30383612d3a1864316802b093a028444fd83d1a35181e29888db0e06181a326c6c12f7a19344678915113d233e27897351d5e233a48ac68926ce2454678848b1af9245629894b911b71d2441bce29032600aa326c6c12f7a1a2441b8e3b09e20bb42ab8023048619eca6694e106c2193430c805f122a12745ca88db09f62eda48acd8d1ab613ec68d46c18d82232247dc2ed00561d1c3bec1f90ef91b0647d8195023e0bb4061802b0e8e0234050901f03f21b0247dc8c911f64da447e891309161b0247dc6c511f223f4a5c87490f3600ac09b86c18dfe349a303cd9329722fb20c9c15b1259032e065812d0326181c3818d248c0f181c4a586ff11d6349a0c9c8fb0656245434a83612d3a1bd431486c10a4a2464371812b0be24c740c94919acba0d243a4879b2c5200aa48ac8c906570cac1b0969d04864c94316807b19250cae9b48913065600aa489c6ff1bb123f637f8bee91f7230c43e887b0a5223ae1b086a091b7008c46d43c5a726563a09bc3432c51032e096813701961c0c0ad85311a4a0d0c362802b2c520f14af44137825a056c29888eb0d124d9c015832d014205dc39d8e290f321ffc4ad8d09026e35f2475c8eb11f31bfc6ca48eb82b614c4015832d014205dc39d87990dfe04dc69348e78f5a239637f8d6691c752e40ad8b83026e2e5246fc70313a1236eacc8ba6825b04b4597876b8dfe2d5c98882eb8e062d52096c2eb025a212c3b58bc511af5ef437f8dba919f0d84278953704851dae0aa8cff0a621dac4258997132a13c43469369047e25446cf95171b765504c23476b909633fc6b8834f023605544cb899509e208fc37f8dbb1dda20dc34487170bd64e54a7086191b3e1dac6d848cb8c26) (q (ReplayFast.packedGroup 6 0x96e0038083025a049c5088a4f1476055429d83392bd2092c39d8a9b26165bccc238aa4800f020c09a812d024e001c0b1835b033213540c694b5096a04a42b484670146573ca9996b71e81001e041812d024e001ca5a80a30575055e5f78bd117c62e5440d8bb6800f0dcc003413b824e055c5b681550275055e22684571b99001e0968127010604d4058800702ae0dd405182ff08ce3004c3883a9100657620abc007025a020c05881270146055c1ba85ff05fd055e003812d010602c409380a3026a0dd417f84e7180211bcaec828d02ae096c226833921050a367f5966309824edc832828c85ff5adc04083391e990aee05896b702e5096e37e8df482af14ec5f78df702aa11344e4824b0dae028c29d83e72e72055a0c1c4630ad105ce0408f40826b020c09a81991e6204b409394b502e636ec36186fd1b7213a4c2993030d5a144c9a9844b057505ce0418199296a3cc409681270d8a05cc5528a890dfa2a8c274985326061ab42898a9b26a629bc40b82ba82e71b14198815b01060664a5a812d024e14ec0b9818330a61ab422393f10e761d04392825b1b9a01bcb1242bb8bea091a12dc54b03320f9c22787eb0dd6187c12d41838dfa056c0418199296a04b409389cf13a6375c22b806f05fe37d423393f50c023e220b9c199296a3cc46ec840b1bee11241f3833102b624ec307802a826b04d4041812d024e060c1da80a3057629f45e2817308ce10dc1958d70886f04b409393691b3e5adc040845701623d4215dc12701460aec508983d149d0aee198812701461b0c9f8873b0e824c2c42087252952237447082ff17c6119ca28850f08aa247c5db82bb0d0a2e9c21c8bfd0c322f442208457086d11569b48bd12d6e115cb1242ff86624fc43a087c90e761f3c3cc86c30a9614ec1f3844d089e095430d861d12761fac375860d094611d417f859b2db90ed637e8db915460ed45f64183826a020c0968127030629f46dd96f302e5060e051818317de60f469341838662028cb798183113e2f8a227c44d0f69112e6b88d9f07c3205c6d842fd97de52e46ca4173814604d429d8bc51b620f9c22689c904965ce436b8156826b05540ad8bc4810704d45a9876b010504d60418135154214a498888c282b30b740ac4135810604b40938545026a05cc17e88c901461164bec880110121ccc39383e111f2198c47286ff11790f8646493db26d202dcb93891282e704d40968127033a00ac05880a308b24fd4320860f205d04d609685450106049c0b982fd1c021bf46ff80a30e1636441f08d6301de0cdc16981710e7e1ccc09a806d18c10f86096812701460cf401580b118c20ce416b907282e704b4093853b01062fac0aa80a3085637cc3eb8dff262238040b98d910657009c0b44173a62227344e58e250f1e05ca0dbc5210a460c7a041c12d024e06dc5a9852d165e27dc45588ad01061bfc5ab88eb15fe2c8446d8abf26be2064588844708aa2ff459d41b7810606dc1958a7d09ae265c4ca812d024e1bfc6dd88eb0d121db467f8d71118a4d9c5e2844b1b3d0cae0db8083065621f443d852911d61b045378a4f06861b141988a110caa07e4015432b836e020c19583e1089e22ec47388f887c304b409384f307c2117c09344f3825a049c01581a31c521ffc9f1844708aa1fc45fe89a71189112e22a81fe865706dc041812d0656113c3f386ff0e321a2412180230682188c2c694e10895113e096812705d623949b4892108aa244a195c12d024e0cac22788f911fa0d142c6845f888e11545fe8912889f0cac09681270d124d9c01581a30e7638a498587990ffe238c9f184551af90f869f187ff1c52068c01541b79b6e2a84041812d024e0f846c881b717d6113c6b182bb11763802227cd91036e2fac6c889cb139a231470083470662056c9f8873b0f3200ac362892e886f01bca3e43e19b6e04b4093808326d23754198815b00564fc422b87410e4a117c63043b58662056c3ac94a8827b0edcab3813c85d7008ca1b41a382b65c52041c083025a049c0d1884b0e0621ac5aa41a3825a049c5a98dff0dfa38046db833102b62a8404181a31b224fc439f8733076e31820dbc33102b61d64a5c41a38662056cb96862d1be6060e01583e70c1e113449d412d87e604b40d1950916a6060ca848f2317d605540db8dff26223804c0a8d9106a614f41f0942c836f27343eb82eb1be63754b4286fd1c020d9c7f596631b2219fc30c8d23023610dc1a794ba8307068c0db83f3025a54246db8b53139a272c0c197731b220ed4700844f068e2fac0488f9b0bea03ac250c02b093f0cc429e815b1d46602a227d5092ee636446db802b297247d43a486571c524f9cb859408876b36442788db7139a272ca018d23093e358a0c1c3f3025a068ca848db716a614f40ad819517d613ec1da8e01069a0f840c143b5834654241f9812d032a2fac0db84f11b6e27344e588cf280617c46c841b7834654240d183f3025a272c4e68db71bfe1bf470081b72f762faa0dbc3f3025a068c37e8e01036e0d946c88b5302b614f41f094b886cb193438841b787e604b40d1819517d6348c34f802a8347068c65483f3025a06dc0d18b5315420ed46ff844f17d64ca49688d91096a0d9408588c11ac5113e29e815509f6513c1f0c7491c5257a401543b5939a1f5c1758df31baa) (ReplayFast.packedGroup 6 0x193629b8856896b139425a46298c521894316807b0b15188e1f995d28b871a342e1461d88b223ba30dc3f32ed900e60f580388bc71a2c2f1450186fe14022ecc1a90bb118362248e728c031a6c67645ff88a21aa22e0c53d0b8117c619d829f092116f6260869128e5166e389885a8b1b5d745cc80bd17cd0376037845101b9020e30f808280ef11ac03b982a8aa3195c8fa438f8362406a07ec5510d2e5c7203bc3ed06760e3c23580fd00ed13ce1f384f28a5b2f9c1d28bd48a5307e466a44fba516492411990d889e71124a2c43ad8cde0eb225ac1010729059618d816506410eb650c83ac820b12d408244c7af964b4a25ac9710d6d0eb633783ad020622a43b4839d0d6d12ae23c88130a8612963679452894734546c381cd18ad12866df8d2b03f2335a1b4c53706d1122e266844910bd11d62a494de88c705540ad8bc888bf35bc7528d8288ab4e44b21444fa9de5d041cc444b86120b3a164c0a701e20b2221bc0a3059110ce22d8e70881f0884812440b8bd63862164c2c902e10f86955920303ca48d21e4c97d0bfd0ed620780b0872f1c840c943818f7e0f0a184c4c70612601a1b5c0f50b790da67ee943286570e5c20f42ffa656082a17ec69506d6394215ed113235a120c8db42bb8dee1b2cbe242a9898a51b2146c36902c60c92135cfbf250a034486c418d8c72502a00cc3810031062e35b85df0bca3de49ca947682af06b40078021034e042415441358a26062a096c155022a1d9ca8c4083817a6192003c1350106055c55f80071e462cbc45688ab01220d7cbde8b5716421a14363812d0dfe2d4a09ac08316aa001c0ab8abf1e462cbc362813516421a0449c812d800e020c0ab8abf032a3c8c09681271e6252d45ab968705125fac59d85f508ce511c5a541578106001c096812702ae09ac988981516ae2c8436186ff16a6066ca5a86ad031a2cea135c157010615340be800716aa1c0c37e8b5316ae066ca5a983f2de608047f5826b16762c4433b8b4b018e2c8433f87d509b2196c05d83a51cfe046c255426b8106001c0968127296a5fac1468b3a82af020c003812d024e2cbc0ab826b164224545ab86ff16a6066ca5a86ad16762d2c05d950129025e9a135c083165e055c00386832ee6066c5a941578106001c5aa81351642046c34087030dfa2d4c5ab819b296a5bcc59d9443169504d60418b55000e1c0c37e8b53301a2d5a06dc19b06ed020e09a8083000e036c7918157262223f20abc135000e036c79186e3010504eeb2680b9086504d6041800701b604b409a813b2622049c37f8459014623e40aa8d2701720d3c3f6413b81b6020c46496630c3218b424e8796826b60544174083800e036c791812d024e04d40cd94b52fd6119c09d82bb057a031c0ab808306ee02c413587f31ab5020e00380db1e46031c096812701460c9c04180b101723fc215ec92901b50aee0cd825ba96a13ac79394e7007e1de403e413b825a049c003819b2fd6028c23393c70a1a52d4275854f01b63c8c9ce80b10c86408c8169441027607a480e4135800e036c09681271e462fac0aa81351b22096c6ff93111c0205a419c8cce84b71a0469182bd18c104d6c0a836727ed036e09a812d024e001c06d825b1b6e235c09a812d024e001c06d8db904b61c0c6db425b932e065479894b52fd620ac1448dbb1b3e119c6b885f50d860f8209ac15b000e036c096812704b604d47cd80c301d601ac05184590e424dca09ac25b000e036c09a88c884b7096c00380db026a065408f82bb1f36030c01f82fd296a4c0c28993a903150bf67cd80eb1a461e3425042bb800e036c0ca811f026a4fdc9e38513031652d427587b72281096e00380db026a15541af932504b62324733809084b706541af8fe7278e4c944e6809127ed04d6bde82f306c6149437b862d00f604d446f97ba826b3cc44e597ba81b7001c096812701b62f1409a8db703365fac233842b1b6104d64cb8995000e04b4093884b0dfe36ec344871726ce18643168d9f079236c206dc0db026a04b4093800703365fac23394b504b62fbc37e8bed1f6a055a12dc33103365fac0518467307a020a09ac00703365fac233844709d6159428894b5025a049ca1b80a306621b14041983d17a22f8c5db83e7017a51643e8879b026e00aa06dc12d024e04d405183a30e764c2c06d88fd11921bfc24582fc81b7028c06d4135825a049c0518007074638a43ff80db12b604d43718bd10bd63bb209ac703025a049c05183a30e764c2cc1e94b919e2001c4678d2481b72facc1e8d2281072e541258d1a800f04b40938083000e036c798819916ae52d459d8135070e4b4459084b50d8615a4233818d9696205c57f4135825a049c003808301b606647988b570a7204d45a586ad031904d60968127000e020c06d8199296a2cec7988b57165e1b1c57f834b08ae152c1f380bd102e511ca2c8b21094a1f449a981530fd1036e00389f7157e04540968127026a2cbc57f80b904b62d5ca95874d0e4a1bf45aa82bb167601bc22b80da8577020c09685fe851b54042338b4a84b702e40418007025a049c10096632de62c8430c8b4b171a0f9c2269482831b1bf45aa4135800e2afc57f869f15d5001e041812d024e04d4003825b1e62058c1ad8199070e2a940c694b514de1b0c25a8a890ad2119c54d8817149d)))) (q (q (ReplayFast.packedGroup 6 0x570c061898b10b9238e4bf88e301a224da20ac02b0c8a0dfc836841513062394485803d016602ac2f397e4930702c4a7482e10092570c97183633085239647583e32fcd10564c6802a807302c4322846b082a23948cd803892332464b048933130526e635e84ed010126deb30972d2ce926c63fd802a87f7247c1f18643073a0fec4d8498386ba260c4a64919acc65ecc48c49b5a0b2598cb4b48ff91fe3c024d9c03d2c9126c6b59928493533ec47d28fcd15ba3eea4d3d249251208548f849a3ac36095a1f1c9a307c648924d1c9a303c65b148f849a39f2e07847df499796f6265c4a6937b12e62daa4cbc061056d00ce34d891f006526560a2808092d325a41174993927a19142308415036a239449b83bd12e6304c05e8c4a9323242c117402f9d963adc78a8f17077a00ba4c6d37b131711c44b4c37301f100de49e88df11ca164c2dc83bd006d247e48f8969250e07849024989989201bc51149878ae2076a4bdcfd11e9a033c7b248e191c248d2002c6d90c1e4ad4002923c836b0184ae74039927a237c0da8039077a3f520dac1b512eb25ec7cb48e591ca4a9a314d2b124b6086c84243fd834e235c6e386b70dfe16bcb108dcb0cce18a21fdc3fb254e0fec1fe422f845e25d242bd2a5246607a4941405187ba215c46b83b900a24aaa1dcc3b907763f4a028c05103d648d24c1c2351295200e0158b7b1266253402a86391132164cb04863b12c21a6c019823512960d6c9cd880316d525864b08983014a420a4c2c45708b2313a4c1c96108b259bc63443ff87fe260406790eb03ca43024c0d03d03ca42122c9c58f0b26481a49ec93d256108be11790c904524342117c235045e48624bfcf971faa25ee10a8fb092f325dc8f58265224125de131827b226925d68729231045649524b4c969123d238e47192ac92e725cc9028f9703e647c24b9c97303da07bc7e94973a50e07c47df4971a566496c11990ea92d749548ff8215253d25a60f481e523e1259668c86ff1a29258662d86fd18b1244e489904e92bf4d1cae1969892b34c74ae18571267d254e0ec81d70ae2002499f48c5a112413c116905c90af249442b88c524711b9e23883730dcd24761fd92ad123a421a1fec3fd210d254695390810436495a42bc92510ae07ac95884032109021e90c9239209e021c9194929a49241cc944808725050946494825085774b9415d494f86e6103a49cd1030dd607946958939240d25368768ff9044243024a5d1ff253e251e110907e9287075c0ec80131d792466489891904424adc11c90ec92834b94bc486f6924752144914915922a48e246fc8df247124f6902821524b524a649481e503d63e5a01cd2b72562481c92e8fd52472164c01c49398c1e1bfc68c4937a1da24d6860821521a124be7d88fd704663d92494d2051fa6078c91b41fb88f207ea492d2a51f9e07ac91946e78dce45d2238c92508e248ec114925e924b4954950822d2461014e02985532d3a1be42599440923f48dc8e781ef244911c611b8231243110d6222843508e124761fe92a69233482411c90c0922b413c11091ce9227422411c8ff887ff413c06790c887f74a8c1ff83fb2101242e1b9878c91fb2604381898491df23bc87780d11fad23e691a8fa501a24322477c237047228ca475c8eb2476486411990c891d723ac485822d21dd23ae92f823921a1239e68884531a292396900821524ad238e92c821524052386957823921d1237e8e782152431220e26f888291bb2d1c37e8b4891b702e42ad48d79b8e1c0c6e448cf93fa01bc59f46279606189c58248c995b259b456d48c58806413a461c6650da91f9e3f38aac91832c1437f8b00917b5a5498f933f0cda1ada45dc78d005522b6009820a8bdb16fc2d285ec91571f5c55848a996021c0c581489f8e062fd20cbc4b109661734a944135832e04d2448cb450dfe2d2243ec9f90dfe27f243dc87b2f922d6243dc7032b71217ea6583cb283d215e7a68fd508063f3a429c07d010213c463b484b89d21af2420ca270dfe28aa2cecf211e2a120c7434389ab7a2a9a01dcb6118323054b228c16805f167401d83892e6e00ba41bc1ab0d9e49e2417c60305fd00de01b8184905716acae4481b93ca01bc56843f18d9a0fc240ccafb15fa112457c481393d207e44f3418389ce060a09ac11f02691fce6df8d99068634aa2adc55b141601c44ff47ed817221722adc06d0ab51fa65a48b3f08922d423f3c9e515a6204456847d7817202ec57e47d595762ae41c28abe8f6f0e1459447b596920e1459f45299b7a14a4694479ba01240a424190328f2f571c211841f0a3658523c7c00322311e3600191b28ef341cc8f882132491103e8d9840f22bd1db6839876ba3e208849444765a5da4c7c025814683eb1d940fa47678aea61ea3acc0e72bf11d3622890e8896b4824844821324bd01de25a80768e63183c8e94721832a047c9e247198ece513a38bc0b91a411c4607580f12e92001a385c6c30d8a3702379c19b2ee51b9e8da822d23051b8e05c80bb1a391b5e05885432bf91b0600586c08d9329a41c28a6a8d8f14dc29d812686d303c41b441a183421d8a360c3ed29a504d609a8c088d53042cb2c43f787ee214a348c06f00e228aa345c06f00e22882300c60126d91a0e34689508b0f46f42c3428d8d9a0a32331c2972d25) (q (ReplayFast.packedGroup 6 0x89e1358f8280cf09744bd4005800a0af417382271e363c7400282bd0dda250c97f837d0c8a019c7ea805b2cf6592403c85c907a6048c184437d8f7259cc321825d1fa9089e00282bd044e0b9e2e3978f276d089e00282bd00561bb44a1822705ce019a104c5710ae622b40ed406780d6001415e8943109a026c376802b0f724c8c97f894d112608240ed801300ce0df41034209800a0af401593230dda4bfc44987b9129a01ac4a1884d013615ec2e5820906fb11149ed8359132e252ca13936905fb08ec42e4227a6464bfc710822700b659ec03e807909de048c1d58eb70442394a173c2bd000a1ee437686431e760b9c97f825c85cf001415e967300564c8c1f88226857b0af400283fb05fa5984b1f82e71fa90bf600283fb16f6254c15e925d1cae191495b802b263225449589087082e5cb47ea83bd019a43b4030931d12b215c41af933f2c66002c11886eb018a119468742bd800a0fec15e963f2cc200ac1be82e78c76097215ec3fb005600145bd8415082e0df431489532e5a0b9c0ed8009267e16bc35b82bd03e60602173c2ad00562dec98c8951077a163c2b885b5267e070c025825f10ca0af417e813305ce20542e94417ab9215c4b3d441587f62dec72b800487f70fc4002965f082a0fec058802b000a105c322846b1366264c7ea4415800a0fec0588417082a171c1f881da882f55fc0fe8013130d1056322846b136600ac4c9897487fb42bc06891ae83bf509c37281de87f7001479d83f18012468a1f6c08f2afd0ee63b484c52c7906161de987d03090af615e907286fb3d3410d8fb085fb1aacb1682bd84364922135d025019a42ba12ec25d21060334874425d81a603447fc42279f2e08847a641af808255aa0c0d6670e061bf4634409d8d621acca088852810f5724b4480518b5e1ada01dc2bd000d00e6827907303ce3d3201bcf83204a034c8d74005800a00ac0d79319007218ec321803b00a22504bf8862908e25f9c01b808680a300ec01c86430c7606bc98c802b000a014471a809b076a02741bb86b7273616bc14b933f2b924f34004800b084e4ebc0c48434813b4dec43d80a1209e41fc11b908880a34c64015862908e2021c01b8032807706bc015800506e60df41b980390c8618ec0d7931900560014113846100f6014471a809b06b6109c4af854303021adc2d795c90076244c05085972cc900ee1b983410b2e00ea028d319013a069c01580512ec61adc9cd85af2c42199c2c593910b99089e01c86430c7606bc98c802b000a089c71a809b06b6257c0c086b7273610d4114c5af2b9106069bd887b0142244a028d37b10f602844624039835e4c640d38005084609ac11485530fe202cc2b985af0b4a191431686b7007238d41da820b0d9a3fac04c8e55096612e40c083f0807300ac0d79319000a254411487f104d6069c05985a50c8a18b42ba891d0846069c01c822f018e5f2c0b090fd05fa5eec12e805107ba26244d44039afce239c01c422984d600140d79319123a108c0158891045238d41da93ad0772028482743b992ca128c37f8c5b039a362a1dac1c3263e15cc9c14229835e4c640028423123a2594448826b00562544b19822908e218e435b86290b5e588414b866f2eee57245fe82c713520ef41fe4229a6f60284827822920b909ae00281af00560dcc135837d86ba0b8671a87fa84d70dcc00281af26322474211802b134a2242113c00506e626c20d7c02b000a2dec48a81af0c76190c449894f129625041709103118202844c041af844e00145bd809b0056245421181af084a150c1be83b512960b84476826b00650df6113800508460df45bd81ab005624541da894b05c25f9c9bd8941016618e49db83912fca0942170c237046a224c499894c84d7247ca2283e2844f00ac002891516f6089c31d8643112622644a7894b128208dc49c4227800a2dec170822704d65fc4988960884d700ac0028227129600ac002891504d6224c31c891f10050b860158005122a2dec1da894b0772250448c863905c10ee69bd887b0142258411b89810c72224a1dac02b000a253a135d1030dd608dc1fd8d18844f253c01541af8a22203a04ec511292900de0f48928805f14dc265817125e21222002c005011e4164058957f015651e41f98011009200f401b864504a20ed420b89b52ad25a5c97e85730b02027428486b70cf60bc415183170a4e00bc711409dacd20274155880d2f7d02762c0857b0ae606ac33a96a1054611e418b84a4806f001404780b1015600f402494792afe416432189b52d2e026c20f8543000e00dcae1835b1e460f8cb328033108203c4894914d046e451a01bc3e311f200cc47788e08067129c60c4005806600ac023933f0aea1c74a74931f26325a540d7809d01621b4cabf88bd006e09ac31d846b11d6598cb9697e511525f9c12e89250f1a0dcc4d482a701d605c43a0876f000a089a135c0332d2a4c6402394e90e3a00acabf80b107da22f401b841f0a2222ec1b9822f0dea5f9c25984c110ae00e41ec97e5077209ac1608d0c807348d494281e9255500de4c8937a806700e431c802b006e24dc4b4803305c3247cbf340338056237c02a893d0b2600ca01bc0b107e60364a74825112fe012401b4039816200ac20a864308c200e417088ea882b191420a85eb233600ac4bf88e329d2) (ReplayFast.packedGroup 6 0xa245ef85c1069a1cecb9f80351bc906fe15e8591024e06fc1ba82f70146001c1b5c0b1005652d4307836a85ef19dc0858007152e355c17b80f109a2165488d819917bd06fe15e80070b2208ec0938327067a1c2c1f08375296a00ac30783f50a9613f46e081bf08690fd605880a308e60fd45408a8d02b6115c1c28629153a119c84a96e721350fd6051847301e256a49cb843702e254c46d1873b2052056c23a87eb07ea374423393f487c302c40038df1152e36b466180f109a2056c38d98930a32207c5ef8657070606643cd9635296a3724a35935a857b164411d8127057a13ac0cd800716ba2d1c2b48473088e0f8458a8661091e52d459e8385099a53fc01a8b4e891f624c57743e18d86066c27585690b222d1c19e8b3305122b0c0ae8467169e0f8423a87c486d719dc819902f0cc25b9ca7d8d4e857b164411d8127064e001c5ae8b4713f61b0c15e8b150cc23cdc99688390dc2183c57742bd800e13442c88127168e02c4577989306d652d459e806f08ae0e1417c82bd04050dae0938aef067a2ccc0cc8ac3026b1a7c5814127864e049c275819b000e15a426785090cea1bf409a836b0146133c233867d0c1a35842ca8be886d7066c275836b0ad104d60cd84eb0ad2001c2c88d5908ce16545f08135023e123c8a046758a12049c0038659033613ac2b48447064e1bf401580a10cea183c8e982890cfb52d42338bd70496374a33ac02b0dfa1644093833d1b5e0a245f0869f1a3114260938007033613ac2b4859111ba1bf4a5a8467167e2d44157860c86d704d408f914108ce123a144c36f05110abe052802a824f049c2c885090d8e001c05186fd0cb20abc33b810b06d602c480c42af864e028c3138659067a00ac307867d0d8a056c37082af1079142600381270dfa19d433b85088ceb14cc193833d166a2bc432c86c50c1e1b84419883d26161f2c3f0825510ea2d4459f92e9296a02dc0cc8b052a4a2b12093c6750b22049c19386fd1532189c358c0a1005519d62c888dc8c5311d43e296e08c4f03c4bcf93ca8a9b1a3409182cc8a57020ca40852a89b30e9426c854d02361a0437494608bff1afc2ff45d3ae4a1bacb9f45cb9c5250ea2e3c6fd162d16d637e8a9e8a5b1bf450b44f58dfa2a3a251cfe917aa2f9c251852d1776136c27a854905a61cbc70e87e48ac7055408a85628b270664654459186ea32a211dc535047515fe26880f10f1205c22b1c4d10d2603c43c4439781420e5a284cb1713fa042c32e44fb89a203c43c49408882f105c50a44a7869a0d4c58c44a5822a055429b80f126fa2122251c06f17a9105e555834d15010f865778b4704aa2d3a1d0c29105950be62998708857b119c5a7423b8a72049a0efc1df1e9503b67c080ed2349077e4308fae837f377c22b8df0836b2f9c2288bd481b30364221419780063e3206cc4410962143c2b1409780da01c45464067ae9a28a202dc69118a5014e029906101a23fd2029c0cd01a6434a002c19700b6014cb3d85cb2cea001441596612c760e8405b860b136e0614320806700560d7c06c826b02c20df425a86eb0c5650fc1f287790d5638144398df080cf031cb7a80970879016e02d8053000a58ec0cb83a1035218d4320837f263a5a0c01585710af6172c0dd8617287e06d406384b51d9a0d7c13586eb12e631a42298c5e80b7065c0298005263a172c2bd85ab267e002cb1f80610c2e1904a1f80c480a7014c0cb9675037e00144159661136e06149bd81810056016c77083f910f602847fc907f0476422202dc05b1e7659840334185acf6172402d8f3b03be26e2033c41712e207bc27d4053832e00141f081850c7e019c02986410579019e0c0864112e65a6c033418587c2065c0028641030a014c15ec3730579061631f86410d36019c2518ee12d3625cc019892f030a0be40ed841b8ae2106a251d0eb1fa6034495544718756164221ac15b1275106e2bd8616882f4824860823323b506161f9841b030a4aa4873823324ad084e868821321810ff61fe8f4c882b299c37f8a6281cb12c426080e487ff495c897848324c1010e04096a309da010c1ec43fd9f62084c7cb4197832e0f8631a800484a3243437f890480bb01741ec419784a200140cb85fd2cc63ef2128c005032e09441e9c5ab26650976009958484a3065c002963b0c82094430a83fd0bfa06ac1e983e104ba04fa1f0c18107c255a41ff4251800a065c2fe86172c7619041fe83ab04a10f4e0cb80052c7619042fe956900cd09460c0825107c20f4c1ff425d803e097483243f986b23ef21e9c08f2775065e0cb800510560ff4002819707a65a6c2d581a70c824cfcafd837f0012002c35b939b00ce03142f194710b9a0fe21fec63f00090fee80990810906422a1d7c43d0de20ebca9443d3800a065c320837f0b56069c99f800900160f4c06083fb06c657c21fdc197000a16ac99f800900160f4cb4d80c11056190431f931907ba00ac1fd81950dce217431380a11e990fee1e98197000a16ac99f800900160304afd979705f60ddc373857e87a700140cb969b0c8220ac03343ab8b4e5fd21bed205210a084c92d426ba3fe4954109907e832f09ac00286410dce0dfc31f837d0d6e169c4788033032e502a1bec6e72fcd0b9e33c90248077042c01d42bd87fa3e0a135c0050c7e247a12ed3912c79))) (q (ReplayFast.packedGroup 6 0x555c5e040e381065bcc03d888c819b504cbd340a381460cfc0418feb0966598c1ba863b0ad1028e1ba9307019a05f405180830b220c9cb7994b5000e0cf4058810507161f5c06380e3070a0abc7fe41058146033404196f306ea52d409a9307000e0cf409381051665049e0518375296a020cb7980cd260e001c19e847502fa0c9c09386590c1e02948e980e2826b4e040414125824a5cb2096d6091281041659e82bd169d038e32e8af881af04d459940cd81c6020c9c080e3260e028c04185912de652d406b8abf15862af455c87d5099e21d430687d90fbe1f3c3e084f3019a5c12071c08301c6035c44588890a2d038e19e80a301061644193853901ae2adc445888915860dc436280b1155e183c05296f301662af412a87c910761b8432c86a5000e41ec26f853f2e05035e79880828147020c2c88f31067a2aec5958ae70d3e2bea041c32701ae1644071824701060dd408280a3025a4c1c0038169287a13341258595047505a62c880e3048e020c06b8375020a028c0969307000e50f42238bad0cc20fd45c4412da60e001c2668be10b2a3562051c0d706ea4c1c003810501460cf4082859101ae0dd498386c701c6001c041824717c210ec6d78cc51532064c379873b2a72362a082c375020a035c04180e3287a091c193867c820b020c2c884371b95035e07180d7260e001c0418105162e19842c88b49086e2cfc3e987d90f9e091c56284e92a0204b2082c0e301ae4c1c0038473048e020c562859109d20cf459a86c502ba041459f87b516922bc429c80a507c204b601a8b50820b038c1238083158a0cf459a815d0d8a035ca1e8591169214e427483d5030606fc4fe40d78106038c1238ac509d2066c4fe811501ae2c5c0828007283e10dc59f812d08ce2d42096c5ff10221a341698b26820b27f424787dc81af020c071819b13fa16445a48539048e2b1419e8105166a2bc405880070d8a057405289c916a20f242338b3f089e1ed446940bb82aa0da2041c353010602ec1ba9307000e028e1c280a3086e4c1c0718591089e0f0205dc08306a610dc12380e3064e0dd498386ad0176035c0aa824b02d22a1c7da8d7a81af038c21b824701060dd43568bcf287a111c0158b91017a187c35940bb800e028c27484d101e205c439f8733265a1ddc32b816d0176092c27e8d7a81772ec41db8b6881070d4c12380e30b2204b41ba93070d5a001c266843b0176020c0aa93ff14ba354c7da873d1a61020e3568ba317b2198407a83d70fb21f3c0418b9281770d4c09680e306ea4c1c003843b287a111c3568591067a035c05d8fb50702541c0bc802a8703325c22f81798eae170205dca9114f228dc05d834d0b96170206bc59101c60cf41a9812d06ea4c1c003843b099a11cc363943d088e1ab42a58247064e28345ec8bc110423ed436183a502b62ecc342834707021ca43f7873f0e46211c0bc843901d610bc06b81468703038c2c893070d8e50f422384e9064e044c8a0814f01d60a7c03581790d6e1cfc2e783808877091c07184e90b220c9c03780f10ac610ec5e0833d10422e8c0b892f11e6d10ee2b1815b09f6146408c865702da2eca096c353086e091c0718591179a04b4542819b287a1ab42238dc30ba61cec2e0802a825b0d4c21b85910a7a091c5e680e309d20c9c21d8007283e08f42338d491b8603bc096443b89fa4dbc3778d7886a710ec0718375260e001ca1e8447086e091c2c886ad06a6122c2818385089a60a432b87d30fb21f7c3e787c92a02619c574444d889a27d2281c59101c6091c21b8375087650f42239307000e0d4c24586ad167202ec57286b30c3e2be2245c6c30d5a278c55c8abd1f6a2ad440b8ab086a71ab44f98b3715762d047da84cd01760e9458e868502360d4c39e977b0a0a516221dc0e306ea4c1c00384d108e650f422384370a96091c27485910d5a140c245843b16720e1422780b115d20294814448b8b22038c27482470a9610dc1ba943d088e4c1c003847309a21ab42818ab9157a01bc24580bd1155140e59b8abb1682045405d86e6889b54043e887c704aa279a21dc1150a721b0c2a5844d0176272421d850315ca136c373c5ff074a19fca3143d5b0920a7c35b86b907aa531a372d41f000d10ee226843a8d7f055438c45138d8a144a359c255158e56c233ac7a10e86064a289c15b0fd5091e071819909d24c0c289985306de091a32ecb2915ca2ce430780a503f2095411287730f990f2e0c987572a0d041633783cb0cde0412314c7330a130b5cb6344fd86a60a72082c4e90b2214fc08243cba83e3bd41e586b6891f27f40368ada85f3133403882f8877f195c1df447588ae113459c443b8ba61f1412a44378792038a21ac13100da206a1fac0a70e610f8622484750f8a4baa1b5c10b0cee197217bc38501e2193497895f6857b0f9c51e40e381c60a261ba93068477119c6b041bf93922d42093c9e7155e2ba444d8ae481c70af407182f7014606fc0cd8007024e16441b540e3837e16440cd80e307160af40588127067a1c2c17b84eb000e08ec193828908c600d4051847327e240a439d838508ea3742071c0e3037d0bde0df97cf0a26066c27582bd000e049c2c88df105ee355c33080f5296a00d46e48de5099a0f5c2ca87d917be1f3c041843a85ef066c2758569088e164419e8dad1986) (q (ReplayFast.packedGroup 6 0x134cb698791151a1cec07d8a9c81c7049c05d83f301620cf4381808301c629fa093c0bb067a049c0538083064e04d422c97d90ffe38a43e393f10a0a1eca09acdbd03461b1439d87410f321f2412a8df90c5a5cb40b941278176029c1f980b1064e183c313800701c61c0c058833d0106266c4cc8375205e04d4338859f20661a8c81640e38c1e029c29d83f3064e068c3628745107e1b8435286a320460dc483d90790c62167c065c6f70d96185a05dc02b01760cf404183270142049c0718a81154e056c29895e91c521ffc4ad8a8d0be25c840658a9d08a639c2071c70306ea14f419e808314fe056c05083a30e761d143cc883f01c60d04098d80b14a1038e19e808314fe1b1443f8881064e038c00386590dc204b40014127952a1c0c54b41058c2a11ac2b740e38a86154c05986150ce20e4c9c3849909661e5c37c8637310d02ee19e80e3020a0dd438180bb024e368c22d895b00de20243939838824f09a4223845308b61fc46e889af07d218b4ab28127075e5ecc68686150ef902ee29880a1067a0c9c2f89721019603c40b8873f0e8238a4996876f0ffe542ca1584531b6a1b6405d8d1e824f18b44ae9542820b038c298854701420cf405883751c7e1c0c6d682690746114c22d873b1bca372407dc51307ca202a071c0a1067a020c0718375020a36f44ed89d90d8a0e8c39d87410f321c940988ddb00de03ec09381bb02e7365c09b8d28824f020c6ed945501ba37e207dc15b01060c9c6ff85190ac613ec07d8119024d04c604180a1067a36f41d1873b0f324c2c362815b064e17c4b908dff1bf2146469482c501f604dc093d86b1b2d04161ba80a1067a020c1938627000e17c4082812713362664098813586de02ca098c54328aa19c41c98db3270e226cacd8bc6824f020c19e83270142189c00385f1020a0e8c39d873f26161ccca2d812706820d841b1968d1771049e041833d064e028431380070be204141d18745107e1b14037853d010204b47c08003124d041605089ad135636840ad86c507461cec9858799020a06ec6bf81371a1504162a194550ce20e4c6e79387058a566c5e940e381420cf404183270a7a02c46f68dab0c4e056c3628193000e1cec98583751c7e39043f583e501c6235c037817281c726f44dd8dab09c2202c6f182c517ba0d8ca4e80b31a2a063cb81877c817707e411240a38cb247d2041c02b010602ec2fc80bb0106028c2c8832701c60cfcb318127026204140cd97eb0c66183c30d410586ba008ca1b8105000e19dc085813514a62994539834f057104d625283c7053a569c1a782d319d104c6b3180a702623c940cd80070cee5fac05886330c1e0832098c155014e5bcc08280070f0a24c41258a5e820b0414b314127810602ec05180e3067e598c30c8f312de6049c5d58be702623c940cd8007296a03d4c2c8bd48263020c79880a3024e02ec011943717762eac19f8feb0cfe5bcc2c88a1501de0b4c098800728320fdc25141318902198435441278146038c05380831e6202ec2c88327067e598c09381311e4a066c33b86012fd602c4319860f214104c60538f31140a5e840984127824e04c2071c083014602ec01194370b22038c09a8d891a2e0d3cb798de5017e05540c141358106028c05d8023286e5bcc2c88327067e598c09a81871e4a066c00394b52fd6133c22381bf0b2a354a0dfc15501421e146708d311a9202fc26c418782aa008ca1b96f31522292c53580bf069e060e08d816982f2061a09ac9310261038e0418f31017616445d18bdf01462e4cb798bd90cb6038c5068f250cee02c40638821017a401a071c08301760cfcb3180e30263001c082c63b283d038e098848106d502ee04196f3020a0a2400380bb02d213a4c00813501c64f842e785eb033621c41df887682d3028c0b48183067a041405380832de60c9c1258db5307a347a0b4c0bb01063cc40b4813501c6066c42a41698306028c144800708e60cf40418f31020a029c29d96f31792118c0b48be717aa1b1430784490f2102ee0c180a30512001c239833d020a14ec04196f3064e03c40df8155078e02ecafb86570e7642640b48da32dfa37420dfc289000e020c79881052de606fc274980101c64f842e785eb11a20efc46c41bf8306028c1448007067a020c7988105064e118c0b482f717a9060e0518289000e0cf408280a701065bcc1938169024e060c0df84eb033615a4223860f0cb2474c1258d07307a36720dfd6f30cb2092c543845707e9060e003812708e63cc4053853b2de6060c275819b06ca15a4223860f0cb2474c5e78bbf17622e442a483e703f20d0c3a94183941e1834505416986ea52d2093c0a70c4d041619e810503060c9c2c8808301460a240038f31024e05a42e0869f0e764c2ca5c81bf026a066c52541bf952e60346c4418381065bcc03d85911b5a263c446416982aa5bcc1e386570d261cec84c930b1bca101468b412781065bcc03d859117be2354446410581460cf41448007020a049c0aa84cf0cb214f404196f30b220c9c05085c10e9e1cec3a280eb261620fc0b486c523ea60f4370837500062134677416994f2369c8a081132a31049e19e80831e625bcc0518591141a2f045ec819b06ca02c45d98b93018e208405e834306de3fea082c0831e62028c2c883270cb24f2c07883c70fc6) (ReplayFast.packedGroup 6 0x3f604189f90d6e2b5c2f582d700da02041b78fc08127020c19e8b3115da061c09a8ac080d714f4030805f01060cf4015806b012603f40988bc702aa1704b55875727f504c604180610a7a0cf4015806b012603f40ce805f064e028c35b81310bd602043c0836d10ba3e1207eca7f14260f2c538409380c200ac035853d012603f4041833d1ae6340409e86570cde001c078940d188504f635b8c430bd604f426d8da081fb0184015806b01260dd407e41318a7a1b0c07fc67530b503f619380a30d6e17ac0408a1900560cf43a3863f11f621740cb4093867a14f40418a7f14e2056c1a381930e761e64098406b80560cf4030805f01060c9c63a8007030e1e0403580f1053a2f1c24f8b9680d729fc509869f14a1018602f80610dfe0cf46578093067a01ac1ba80fe81f70cf40ab977280d70cf437f806100be2a0c37f806100be0c9c6578093166a028429780fb1aee046403580070cde1adc62385eb05ae54446d2406b814218742bf8daf00d601bc06f8da481f74da463a8da51b76142c40340938e063702030c02b06ea1bfc07e82ed00be020c030809301fe227c381887b01f6366a07fc281051217acb4497e5190e18fc10382868127018437f80fd00be047c1b785d9032201ec3818d9b1a5a45dc635407b81863e6c144805701fe2d7a030c6ff01fa0bb402f977300c2227c34f882680c303f4176812306be4d4c208819100f609a429182472f66018498e809308360a1a144d63d0d6e0a7ca6d428189e2531cb47814684d3048c14d828f2f55092e09194c70742051a123c11f011a51e40a3409388c218ac98e407b858e0b3c14894da80c301ec0628061012503f6193805f0dfe03f412586c5048e056c14080a304d20a2439d940930261c445f098111a310a26985879905126044a5c8cf685132e6c09b8bbc85031c0c41381a317e909a6123815b0a5e028c63a9369000e125439d873f1c521e6499687ff0c9a50ac12a8b9b1a1e0eec2b142558d8a07e4c058301068209042f9424b8dfe017c07e8a170d3e2952123cac503462c1207ec0fd0dfe1b14297805f01060c9c381824b04aa09a443d82471b3509a61ba805f064e09a40518b2706de2b6c2ec917684d31adc50c863f11f509564138b05014609a435b845b121d092e362805f14ea27f452a82478cea04da082c18f249503f609586ff0d8a0bb402f8083064e0d7c992824709ae1c0c12587a1030e21ec4f0873502b609a44358301088e114c22d8df1048237f46ef87392d4e0b2c07e81050b79061e1ba818684971c0c297805f100a1d0c0c9880716ba4da459f4247864e017c37f808313fa056c381838926d231d45478007014210ca049d32501260b3a0c3c12b06be1a3416798170526061a0c5c36f0121061ec37819082af0dc43af82930cd104961a0849f0be9028e32b866f1cda001a02fc0a300be38ec14f81250d124d9c278837529d504960078011106102ee91391d103da3e9a02fc0bb0496006402f818b06c20a4c092405f8176092c00c833d00be055c436824682af006439b8007067a0c9c12388cd12de22840c3894480bf02ec125802b00be02ec19386c502ae204c4f689e3068a19520abc0190e6e091c42a81570aa221a202fc05f0175091e1b78c9280bf006439b800701061a249b38a8b067a091c193805f04aa324c1a083710476567c14081a32d1a2bd457c86290e950a0655a8ab105ae07e48c0423b9cda03c411d425582ae195c736888903462252125c3632fe218b403d8c932fa60dd42ed418b8d2a062c50c956e848f5824491423b9292195c12083c48087010c9ac4187869e0a720b9c11f0ff103862828e2c81af046434080e0814700ac05d833d014605cc45988b52f76035c5614173814602ec0b98083067a36f44ce899f2f762f24231853d2bd21cec714930b0ffe256c6d181871aea5c6c681418789de154c34a85d5024650dc28e830882e7028c05d86c502b614f40b08173030e2eecaf4873b0f3204dc5cc41878d3e03ec67a40a381760cf404180a3037e1c0c04188af11625eec560817316462c04066c34502ba02e4066980a814702ec19e80a3030e020c0b0891a830f02ec0b08703030d05861b182f3032a047c0c893990a4a531c37b862d02c1061e05d81730d8a028c29e8083064e2ee40508375172e07e409b83430f3a1e7c24f87f7265a1dbc07582250c16183c5ee8187000e13941ca85f129d5061e041817317720cf42678659090a0e0c0c38bd30d5e2dba0c3cb9717725c842358be5018e108c02f80bd2d2e0b6486740a38176028c19e808302e61c0c0aa8d730b82046c39d930b285a05fca8c8341016e1b8ca578db281471c0c05d808302e60dd410680a3000e040c272828123ea195cc42938b030d083634f8cf282e70dd41b240fbab02170205dc02b0176020c07d875113f103ee0b980bb01f62b0c1b1833d16662c0c09681f906ea61ac8c28343164903ee3818083017605cc560833d06ea0d8c0418b3130d62c040c78b2303f203ea0dfc7031661068e0ae869d2cb9061e1ce849682e7020c05d833d02e62cc40c1c703166505ce04180bb067a04d438180d6826b1a7c58041278e062a0207dc2db0686492a071c543072619c49c3849905225a9a05dc02b017614ec19e8083064e029c09380e315022a9c435815b0d8a151c22c860f0936))))) (q (q (q (ReplayFast.packedGroup 6 0xc9609480e702490a2660e8c2d051202e407786be86031b5400342f793de27a44f189f313e2548c05c845700e24c32153c7f3054e0d1c68042f3a1b6432c0f090c285e31bfc69d42e9966a184459942c594ea1bf453942bd869a0d1c55a42b985462bd41a58b26855f575c6b442ab8dba3fba153c3510fe50a961988d7285470a8c1a1835116690a8e57b8347160909b6073826c853f1bf4532429b8dfa33a2146c5c716290a2e2ba8258847708ec6cb4289866e30b2122cc67005e2b62121cc6700322b6211dc6fd1b31027e366809e844b096425441f78cde04a40fb813083ff5c7c62c41f7852a61ca0cfc41f1dc210820b0d15b04ca4572093c0c31aa10066003801901ea132c298866109121f8c3a2812700550066017817b051e057c37f870300324c44b3186190c5a12746af4019803205ec147819f005e057c00384cb10c60a744b68ceb1a7613c40ff82e9088e116c2298d591aa235849b381610815067e1b39815053905861c885e28033001c2658531003205ec14781f726de05849f186db033d07de2ab8415262210c20bdc55702f5067e078856301a21afa0bdc1050501058640087330ffe38a43fe930b02aa03c408a944f303e615200cc02f00320a3c0af4019800e00bc1478b9f0e062eac00c828c82bf1bfc3818bad26222eaa0adc041007e04a20acc7032c8d00661218341005e00640ad833102f62814463823a824f03d40934119833e1dd414d4043835a069c092402f805e058402140c38a62116c0af8806808700bc0ca81f700863c8c2ab811909e2030c11f8e7902b2089437f8d051aee581462342258dfe351a0fbc02f0aae3c8c122415980be0a0208cc5572aee0a22070c7030dfe366a021c02f032a0d7c791810506ed00be147802f0046010c04fc36303ed010e147802f06c6090c01180e1286e1bdc02184d70e0618b408c8d751b6a027c229939e823324843d684531b1d010e3818557048a3512017c0e109ae1bfc02180ef005600bc093873f0e66027c0ac8c3c805f038437f8043053e00ac077870306b6058c2989325023227840508127005e38a43ff942b2fb2114c1128df082334f6c095835b01c21554c0b82410b860cdc0778531000e00bc79b866102f61f8c99685070f0e20e437082210515010e37f80e1051e14c41518d3b02320a742ab816b00da0b5c97a84192a22111c2298d591aa2358427685eb08ba0ea402142a3851e1bfc14e829f01c24f6c9b480b71256354214fc28f0aae0a3419b82a2851b1bfc2ab8d47048b0cc415142258ca637f2093c3330bb90386093835b051e038401181f7a86e566437b868f0c5a131c12c97c1051903862ab97df051e105409386ff066e221444380050056028401784e301c2144411f82a70d9e19acaed40e1afbe0a3c2ab84150dfe049c19b8005005602840178887110a0a941ad81630aaa091409e829f1532183c1538259064a07dc11287710e861f2c070808c854f0dd4ada424588a6116454f8245153100be19b80070e5a198401742a58aae5f7c1478415024e0d6c2aa812b27b64da42e1800701ea1bfc3308a8f08b64d32122c47904890a7e271813d047e12aa093c28f054a0d8c121829f024d0a9614f86ff15050a7e14f855706520a8e0828004853f0a3c14f8363048610c214fc55708290a7638195cc85371a141a8984e85271ef42ac4291867631620b8c0a1067205c2147c05f0aae0a02144c6ff1b810a06013800484d314cca324255808e22f2125c05f2c35091e02f94f4841b017ca1c41c580be07120cbc53f1105062e13a8976830f217c99d40db8106036a0b9c05f0f49055e0419652827b1a1c461413780be4dfa09ac05f303104c602f82a68253017c155412580be0a9208fc05f0545041602f833e81ff017c474402d80be00b207ec05f25d903ee02f81c081c7017c17840dd8106188a064c6d10191033602f955c8147017c37d409380be5322046c53d2bd101eeb4181d7025251b2035c3390009018630f875a80bf0184041805f00d6335c03d8bf3067a36fc34f8d2a8113137417196c680f701ac02f808300c201ec7028089032a05cc7008659023e06540418b5b19ae028419e8dbf13ba277c69584a10e8e02343f980cc811b047c0ca835f0e42092cb53808d052641a2044c0610106017c0358cd716b614f419e8dbf1552064c3a0876f0e4a1cec3cc807b1c0a022400380a102b61b144ee89df064e34ac250813730160c041128d9906820904307812b059637bc34b85f101c6377403780dd072e37ec22385bc80f701ac02f808300c22d6c29e833d1b7e056c66b832700f62aa40c980a30e761cfc35b87990e6631a42f58ddd09b60edc6cc82551a5501ae041806b00c2017c049887a819b127c0758147011a0dbc82f40938056020c19e86fd1b7a14f436180ff1a5101ae0418061067a024c03580fb1ae62cc465580cd0f262f1a066c083067a266c4cc818a812700ac030806b01f6020c04988af11622c8c58080cd03162b02049c06100d60eb4003853501f61b0c041807b01260f2c07f8b96812708345dc407b832a3e6c08f807b01d604940c8406b80d61b0c0308083064e0cf45768b3113f2024c591834701fa195c33780070a6a0414560819d02ba50b432a874903ee20d400186e0820b020c5988b23068e2bb458081f906de0dd456b82d70209) (q (ReplayFast.packedGroup 6 0x412046c17700be020c589808d0e7e1d043998725017e057c082835b010605dc02f802b014230a403680d5016e4f6ca368d370226131415c986c811b023401540bf817e0414041805f02ee2c4c0aa93111ad600ac046873b2616611c67340bf8106017c0d4810502fa020c0bb805f00560d9cb318b131a6e18b41948ce702aa046c6ae80bf02d105de082805f02ee4c444d0810502ee4c4420a815f00be598c30c862d093a1c0c6af417780be020c08b82f1082a057c0aa85310056017c19380a102ee1cec985971b2a0e33aa178c07700be0bc220ac05f010600bc08b810500be00bc98889a086930d24383415f80be020c5d4815f0209103e2c785b903d6175a1d3c0c9074d102e1518e352542424410b9264880b5f0487e41f789c607da09bc359026d0fd61f880ab072a023c19041ff83fe288a1f9c81b014e262217bc097065a0bdc40d4097944201c453b4067812e019a1f3ce7d07ca4044241907c87cb1a944884085805621740428819065a32946088d03148e0b8c7a543e19b7a0cb45ac43d79e5216bcae4814687ab0d6409b932327590f3e0d8800322d109ee3c1800322d209ec3c743cbafbe5f821e3d6630c4a082a1e2c603071100460088470875f00441d743c3802257c21e0c011106d0efe00884548777004446543b780224e42048c011012102ce00880b2875b00442f141bb802206ea1d1c01130450e860088e24873b00442f04397802214521cac01110490e4e0088830872300449d9438f80221b3a1c5c0110c9d0e26008858a804b0044012415b82b620ac1e780a285930ce45148c51059231621c2cf932396079c8ec41ed844647e48ea81e71f3d078e10f81e31f9207847d641e383da078c91643818e02620a1bfc37f043e3d540f6907a86ff3d0c81a81e720750dc67a181e11e890db67f68fd3044608647a995691f6d0d0e91b923f0446086482a956924390ad60f4903483cb07bc0f2904c847708ec0f788668477473c0f491f0817702ec10f822320810386070823a82930ce40a44161843e088c81d4151856a05440b042b5a21e44441319108855f169cbaf429d81420946818901f0462409a0d6c4af149106a614e82ae8317479410e9066830b01f401540bba422087484d407d84e2103a031c27323510086010806324e609cc94e4063804209fc132927e8043455489c8267228500760c58978801f00441b680830b1216140d38021001e00740d48579002e06144b1836f00c62554431870312ce4c44344895726ce23d449f807d039a0d0c05d418586da06b4008858500420dbc007801d0af2162403183750056069c47b81b10156061444e41ad80560db41b781ad0af216241b8867b2d92138c04182b50d7a1eac12842b581061a2412841ad834e06a40d681b105a247cc15a91cc86e300442c2802106da0dbc007801d0af2162403180830056069c0d68017079a0dc41bf86170c7e124435b967d11fa0e04484870312090e060d381a905a213e21bfc1a706da003c00e8375005606ac055828686e3069c0d6878b07990db61b8836d0b1206ac0d3800f003a15e40d684a90cf6507c055864116f50dc6015836d066a00121b6c02b003a005c49f836d12ae579c1ac835b12aa231c06080b930be06ac0d381a9218e432410890ba86db00ac49f81ab034e06a419781f92432476c47a81e124910dae28895c6820f041c5794365843a478200fc24b038a482c99f40118b06007c1058011015600ac2bb836b267e0d941ba828686d7190431a837e86d3190421043658b06007c1058b7a86c34c440bd419182560d7c0c84301ad4258dc1054289843242f2140c2811fe6088c8624281843e0874801427184e2087c10e902e84e3406c111916883eb40dc82d81ef20c5060e1ba87ae824f079c80e40ef84e2457203bc0770056155c1b0869505d63fac992805f02f60014197818311461a8203bc6ff0056155c03b805f0502001443d8845116e0cbc7128b3480ef00ac2ab807702f604140a4800480ef1bfc297855700ee03bc08b887b10fa1a349b488cf06022cfc403845b10025d5c3df800709c61af456d85cf07865d92077c6ff00ee1c0c015852f005e0ce40938aab17ea35b405084d701de04540aa9449103a197a093c0770aae00bc0ce828100321bfc1ac802b0a5e1a342719369047e1a0c35e93250b0e18e4321837f0d9e0a240fa8126851321041448b7283eb00ac0d88e970dae0616050901a80ef0d6437f802b0a5e155c0918077022e21ec3469369284e0b3c59f85cf15b6072c4038071036207d440040778dfe1c0c015855700320a041ba84e506b2539c976818500ee31ac6b680b131260e3a0c2c1230d1a0614167414b8cb2198458a4149866a0cbc58440778a860d649928479024613943b2814911e61c340a580772bc212420a5c35902461c34a73814b264a5dc4b2497e5097a1a5c163947911960a1c18c83170136149a1b1d31909250d16389871e85cf19e4b0f82e68573136c28442a385720a8c58c42bd857a2c9c1a28ac48603195c330830084c31fb42ad418baa36062c13b826122390d4e23b95c086a322ac3eb80bd15790d3605c8e6a868f2c5c0178d6a867f2a9c50a802f13f50cf6986973c867748a494b81eb1f890cde42c929885bf0cdc16f82d117750cde5ce82d917550cc634386b8865334dc5d4834f19cd) (ReplayFast.packedGroup 6 0x11ea0dac02b01420124058808d0326507c23380c708f5064e015808d0cee001c085822a80df02e402489eb161a2c5c585835500dd05fe015808d032501be037817e81130234044802b032701dc0bcc06b16250226346804909d254ec05886830d7a5884321941f0cf65d7c2c08767081a0fe45bd407196c601dc5d48049174602249b4868d09d254ec5d086bd0cae115c03885cf04d2190c372408980ee2ea40158bab02f23004a5a81bb1566066c0448a0482f32eac03b8ba900922e8c5b18ba102f23c945028081156602c41718c0282f32d8c0388bab0ba201dc5d480491746115c5d3860104d104e60158117811a01ac08b40e9853e299a017c02b036a00bc06ec049016100be57981cb19c20294046813919ce00bc66e832d01ba290c0cd902481bb04e4673802f19ba0cb40e58ce10a7602940468193204a1cec0cc930b171652e4acb8cdb05d60d22017c13919ce05e404680e906b2080418d8ceb04a600bc2cd97552a760a6a017c1cb19c200bc5c5842b19c602340bc80e906b257640aa813919ce0294173819b1e26290c66f8115057e136c0378ce507ee03747618f42839704e40248ce6836b04e467341798272339c0bc81b50bea0664bd994d6836b00bc0bcc13919ce2e2c5798049006a33842158ce281d300bc5c58cdb02362bcc04681790b821cec985950719d63fac36680e882f32bcc0178b8b068205e4a82402f811a058c579802f0bea339c1c381992b6a0a4c1c6855882731f0c09c836115e503967d485210c5a140421e80e5036906860d081d28227072c089407584be01d2153c2ad054d091e1b1834482ef06ac0bb417382e6003a021c043001d06ee29f8006836b0ebc1e141a38f6e2cba0bfc4570679035e28888428093164c234804908da0fa42a0941f0ac212c44964073957a2b0c55c89e301ae2ad2030cf6504323d7a024c0730a8225f42368083283e158423484eb005601242c680070a6a05fc0308b3d17aa03c419c86be80c31634063806f00c22d3c5f380a1067204542bf406188a243a419c8b5d00c22c0a0bfcaab153a2a344fd8a1514a60554295404980561504236856109d611a40638073010601240ae817f0b6a114427a417fa1d21bf419c89fc809332a42a0846d0ac213ac234941f00e625f402480070cb2027c1a880c7010210d47b886fd2d4217a41b9862f1f662c120aed2f9149a280a039d34909d612cc4be807302ba00ac7f58f311502285434f8a5282bb00ac03993490966150460096f312fa11b404186e51fd63cc4063815d15862ccc0d18b0282bb163429b80f106721afc0da90e88113196404f4073811200ac050807308da507c00383390c4d01ce0158089269213acb798f3102ba280c50780bd00e505769a484eb2de62934039d6f31e62031c050846d283e001c2a08c0101060ce432c8ff921e253640394089a69213ac259808900563fac0ae89ef0d3e27a2044c08902bb4d24259854118025bcc236808300563fac7988ab9156e2af40638351065e1d32044d349099212cc2a08c012de611b408a86e51fd614d432c87d700e60e0c24287d90fc64c2c38a817f02ba2b3c0448b2880e74d24275807309663fac2368ca9283e0c0c83686d32e020b3c30a81bb048d0b3e1b582ce848f5a6c12343038a82108429082cf86e61bd207ac069004901ce07a82cf159625f458a89eb0056150423680830dfa507c2b08469162e19dc00384b316163fac32c8073010205247ec42cf859e25f42368303283e19da184c083101a2f2c33b40f5805615044be846d01063004a0f810b0cee001c115833301ea19848a7422b81020ce411580f114ca287452d865900e23f62115cf770456453a181c083101a12a408580e72bbd0b3e2368713038257ec21142aba25a49349294249934e09248ec821f24a10926108821923f108ae32c9308842b24040008f1b042a3ada0cfc51d0a3608ac1248f1680931504236809b033e0aac047804901550aae04d854108da109409f934909ce137c360405980b21b6c15540ef84ba119c0cc80ee84bb00d41f48467269212c441441eb89860484453843e81df026c41484b10ad100d618184672de6020c2a7802b013602c4a0f8829000e12c426184c1096e0ec41d480350ac2229c0cd8441276e5824005963704ba0e6c1b98635279a0c249cd82cf03d622fc19382f102ea0d1c19d833701de1a8c2419292868f1aac35282d905c61b2496042f185e21aac35292bc86533fdc7a580d120ed0c9e058989307f60ce456189fb16ba2c0c56c8647164907ae05881eb113205d417886ab05930b2456c430388ce026c41483b1114e18e422041eb920608ec18181e303d607cc8e6430383c6240c7ca81e91f210bc683a8fc101a64a3a15cc443088212c4ab6427d9dfe099474642639c12382c293422b9e5e3cb429341778b7e0f120b8c1230d1a13c4225416989520dd40b4827d04c646720b4c4a906ea05a4133915a82d312a41ba916c82bf46bc815821d22c9054e74b8ea104c63a72089c401045608e48c740efa022033c85240d5a35203bc8c940bf84fe1e3a05bc303059902360bb805f010602fc0af808d14c63c8c082409f81e21ddc9788170811b0dd402f81770106339c05f815f013e0d1c082835b011a054c9a98d37185217643ae408d817e057c02f8083011a06a404fc05f013e))) (q (ReplayFast.packedGroup 6 0x7fc84992bf08064aea04cc69b05c60b64162403986e6012401580b10332066c04180390356097408b80a326320ed471a885b013258d4b1b829500960e5497e831e81334c6442d83b51c6a4c8c9d683d3018e026c0d5869b0a9e026499f882f05fe002400686450af61604b50812f0aba11bc2af80cd02720ecc18b97af0715026698c885b1c6a0ed499183d301361a6c041854f0ae615d42d7820b019a0264832831902725ebc1b683430a4e15741ee885d05e208d43ed90de82731aac351929d044641f2051c1170072012401580b103361a6c041813902c217f409f86172c6e241c051802282c32264355814b82c241ec10e91f88273045c0cc803904ba031c1b98049005602c40cd80830a7e507c60080810c76190444c82810d56058494d929105fa3f2208bc19900720974024802b0162066c34d808300e201bc0548117283e1904095c8992c5a1aac3b54117810225cc038802b01621a6c00386770602028c44c962d0d56071c89e80f10fcd02a62d781972d420bfa01cc373009200ac058819b0d36020c08b807100de020405481a70b5e198cbbb81970ce602cc2f48767081a58cc15182d503b2028401c411786e6012401580b10332066c34d81172632216c003812b02721d9cafd85ab2cee071414a83e6827304e482d821920f504e609c82190d56427209cc6ab20c504ae0588223042e071c09592670d564942095c1a70d3619043b3841b0c6a57ec41585ab2cee0f0c99f82f1063a002417181db02ea4eb42434117809200ac058869b01062dec3208767283e59dc08b821d042e13fc35291e6822f0f9406c40e98d56410c108906281b3416c108903a81530204058897306fa0ff41f9962c8113190ca0f869b00de15b2039c0710c7e4a2435292b880df012434d8083180201bc29f87670c7e59dc038c2c1250e1a8c946406f980214fc288802b009202c40cc819b0d36020c1b9806f210e4a2494f81c70d561a9417192b1257218e42f38fb90dee19cc206817480df11bc372802b009202c4600808306e601bc839821b044249248f883b51c6a4f3414b8659251901be1b98c010a7e14440158049016206640cd869b010601bc0e3962d20fe421435286390bce422c37b86731f7214b420693cd06a501be1b9846f180214fc288802b009202c40cc819b01060b8c16d806f2c66576424396f30dee50dc0638e6f045e303a037c2e300de4edc31c800b20ca5174160406f9282183c37e8c5a80cb026cbc480a9040d00de0bc83e2805f0d948314023811a00ac03780232bf64c7c0e181c1001615cc10587fa8047019402480b100ca01bca5a802b011a008c04084eb0c7a01f2011c06f0056023401182e6805300a423380c680470234015806f00fa00bc011806500de52d4983802b011a18f40de86410c6a58ec27484eb02ae0d6c372803701b219dc07480890672052c21a8f7080df0dcc011c02300ca0124038802b011a02c40378199022e044c1da831b00e5045e0328049005602c4017808d16f600d4063808901870a044a64089817202f45d2407380fe58ca037c08d06ed008e046837700de008c7ce406f80e601940cc8049016202242fe819b011a00bc7de813f279a002c0a08c0109ee01bc0c9864128a101be0328199033601bc559408980e2023418d802f00fe00ac31a95fb025609ac10e821120bd01ce015807100ca0124044819b0c82507c08586e508e600bc31f8635033202343b382af04ae096435b95d91172300415c822b00de01ca044c13f00361d9c12c40658112030c04680650636045c3288feb0271045e0b58071011a02240618065022e003c0b281670d9a0e3c0ce82c3035105ae038808d0112030c032831b0aea096400d800d015615d404480c300e2019404681650d9a0c6c0898b7b075606a20b3c08d0112030c032831b00e2096401581130da60b9a089d31f038600341454065818600ac046837300ca57ec0e087fa80cb02241ae80710226059cb4881dd03ae076403285710afa17240b581a91c2a07ec14c416786e602241ae80c30056023407c863f0b6e05aa089c373005e030c08b807100560234b3a80f905ce18d431f96bf0b6e044c85480b916c504ae8ee920f046608b4861968323a1041e083821904224832083d1dd043e498a03fc02f00fe2e7c1a78d2e8187045c038808d005e250c1da8107018606f42fe813f0c6a58ec00d81672cc605fcbdf812b173a2eb416f8fc6825701c405c82f3069e1d52061c107025600ac1da80711286026c0178117011a00140618933012a5aec15d817902d5030e08b802b050202e405e8ba915662d8c5d280c328be2e82083c3730256041a0afc02b011a190431a863f088216dc0af86b51851063e01e8045028d04ae047812a82ff18fc31a800f2ac60eac9cd9137076e0c7c2e6838e82f30dfc0f181ec82575a5c1e38138820f00bc038808d025604fc0058095293e18d44a18005020e40747f882392061041e038802b014208740839156825700ac1da807c822f00ac0468089080a045a044c02b011a0524002407180560234038807702f204ac1af804903320e1c05881911fce063c2088e5b0ace03143208009263e2dea038c17f00e2066c792825a80e301c401780b902fe0224175828d009202c40da8c0108de139c29f81bb018e570c1d496a30f6106ee01580a1011a) (q (ReplayFast.packedGroup 6 0x106c00481db00a6419c831905f20b6412c0f4910280a700ac0588071005e00c41ba8373016a032c30b933f0012002c029841b03b618fc4158085209a414482a90571e8a08c435581f31835021601580b100e200bc018837506e602d40658617267e002400580530836076c2fd87670c7e4c64415864107ba6224afd80c50482198c04c80852bb25e4c9d68163041a0624bc880070b1a0c9c7fb9001033607a40c040858016007c03b8429280a14a40cc86e52b865e441fd858d010a40141188ffa818b00ac18d80cd058e507c06c800501a20f8437e84a080a7106c0ed863f263220ac32083dd311257ecab1939b07725ddc14b9471058e0314084805301d2102c19c908880a7014c7a34109a09a414482a8f4503e60b52074c22d10ba3d3c56e8f4881b34184846905315ba41ba017c0b500620dcc31a80cb006201c4058802b06ea036431f80e9005e02d431a818b06e604fc375841b0c2e17bc0ad810900ee07640d48c3c82b70ab415981d9206a413c108904a827f09ac82f8211207d0426375870510a2213c3ca87f50c4208c40fa903720ba09d417240b5805616a42d3859f0b5615c4038803101620dd41b986412ac6026401781e1016a04240cd8ef50dca042c0ad81df07ba0b22084c02b1d9a06cc0a281df07ba261462c40b5805606641228167000901c601880b10bfa04240be8199032a01c405a86170b56167cab18099048a04fc104833f00da41941b88f4a816b17f405a40718bfa00ac30b85a70b3e16ac01880b10756624c1ba80708213042404185fd0c2e16ac2d381e1021217f430b85a70b523bd4018819b2c6e04fa084c03106ea17f4c3f85fd006258ec31f863506e62504320809b088204fc009810882d3624c2c69001200a3fcc7fb8ffb0dd607bc6354109816200ac20d861703b6169c1d580710b1a624c7f9900103ca0602038c0710132087427f86a50d564852073c1e1064a039c2548022806300c42fe86170b4e16ac0848105060e023406ac16901a9057ec4981fe821300c408485fd0c2e02c431a81bd2cc6082404d963b0b4e167c2d583ab0506057c2db988703d9042601885fd0056185c2d485a7016201cc98380070c8204fca1e97eb0016006cc4981090f3503460bd804f88b2116c59b403183f6034401581b5016218fc320882b2632065cc4483dd006206440278f41203e04cc42e81f9012d07ee01581b503f5059e0d4967b02cd034601581b501620b9c2d5933f036a16acafd81a708360e3c0208201052e5714058802b0c82570c0188f411fe203448154201816200ac2d586172bf6002c2fd86350c7e1904ab182fb2b865e44018988703ff16347f841b580be18d4058802b03fe18fc1b7841b0ece0414b3182010d6e5d4427186bd0d1a4e9c0ec85b7006206d2100c635020a598c058836f010600ac018825126f507fe02f95fa8317062c25a41fb81620b9a0c5c18b042e084482341ed91920a3c6334103820621e20f0c129101a008a0efc02f12e6059e0ef81ef0422059a0efc1df042e03640f98f4283bf059c0f98f9283bb285c1a58a02817b0d345cb80bd17c9036606c907283974834847821d253d06ee095889903de07cc7a1897304463e7a0dac175204d06468cf9181042e408a093d1a722fa049c0c881e12d1245a20d4c23b0352087410b816703d2472a0d4c0d903ca0ad20cbc82b3112051a0c9cf0b03d23b4a0c3c193234d049e0c391a681db03b4b4a8191024e064e8cf82232045049e0938fc28323469c8be81e71f1903b62cb80ed024e061e8be81e92389049e001822307da049c7a040f5897612dc23f80f4820f041c4b5416ba1aa24d410f816a82ff09241f181e302fe0e140f3821923a905fe7c982191f3d05ae14490d48297084c08b412b82961db2017c37d005e085c0954167a3b2416c10e924882c3485c850821d257104e678d8e5f043a3afa032c54f08f214fc032412f8e2e2fa405e8b9a822f3fd47f982111ff103a601580e90d560df2074c02b022e03a2095c2112085045e015821d042e3ae2067c941025a1bd49db84b90f4502ee058807c8153026c45280648147567410c821f23cd01ce01c8083009200ac05880730146621c31f807c814701cc01c80a30c7e621a051c039010601cc024802b016252d434d98872ae2169417f87fa8133026484f86a520f10266351891680e700e40418049005602c4a5a93070d36026405480730ff5026601c8083009200ac05894b5260e1a6c2b68073012705840954089a6320e64b73839b0ae64e0c0588b7a80e71d9cb3b406f8bfa61fa01cc049005602c40cd869b010600e4321863f283e1b9404c808900e601bcab893450126169499f82ff00960fec10d83fe81271a6cab8808316f6082cb1b80930612008a04cc0390c86507c31f8049005602c40cc819b0d36020c04c8b7b01760974063828102961a9406780a32092087c85040a38cee0c040494099833600e4321941f02e61b9431f863906e6012401580b103321a6c04181871cae5a242d293ab01664cfc02595c30572028cb19809908524eb41638561090e090414b824f0a1e1444304839d010a3ecc17b82e30652085c1554099ac6605d408b809905c60b64bbb95be822f077c194821700a5028e99f804b0d3638d417f93ad2d4202641948223253a4a54241914281331a6c352809902ea) (ReplayFast.packedGroup 6 0x19c03284b301062dec042853f048d0196041969700ca0212033c06100a61304798802b005a020c366835d2cc6055c03389b50136033c499853f279a15747dc8663087e024c03ac58d0185018602986950d1e12e4041855300c201d4366835d2cc6036c03f8b7b2bb20594b0a812880ff1b3404180cf276e14fc9e6801b2c6e04a412c407580c2014c34a868f098212cc798802b005a020c125807500fe025c98b97b3136a582422280c3013301cc2c640978056020c5bd810701620dcc77840618092010c02984b309823cc4015802d010602c403086cd06ba598c0ab80db00ce180c9a3809b019e0e442ae85b10b4a10fc1ec808100e6624c2c6809880cf020c1ae966300a612ccaec980280c3025c0cd8053096613041b9812d014a507c2b094cb0a221bdc039802b016200b4c498f31005600b404196f30c72031c2c683d9200602040338060814b025c0cd802b01623cc4016855d00e65bcc6009893018e1634040809980ce3cf204bc02b0162020c1704085ad4219cc7de85af16f501c604180dd16f501a6024802e80a701240588f312de6031c01680730b1a0124017802b0106624c01590031ff208640298ff480ab1aac35292c280a73fac93840478dba43d200ec01d2a3500e604b868b187d00b6274802d28a214440c694cc805b190ca05402580ae0092000c479000e0004016847900724cdc28d850d06d200ba016d69b000311e423f802d00a600b423c8039266e01c40428297014a01c423c8039266e00b404282970b3a01540d38047005608640009323011e0264ae480688133023c9918047034e15cc9a38c8701e9021623c8039266e01c404288bf005902162ce8099004501c602a802d08f200e499b847d08fe017c01580fb026a000410d8e591c7a58842418e6480ab00b423c8039266e015445f856a80ab11e423f805380960a54087402d80a63c2c77f802d011a09f41338f291e7100b60298eff1e1611e401c93371e56146c286802d084e12e425d8f1b014e000499182cd1da60ac402a80cd2e1a2c6a02ad3231da602d478582b10056069423c8039266e3cac1bc8f2900e21664324808505da208c3bf877b0ec2075402a85ef268e39ea05ac47d0b7616e479a8f2d0b4a05da02aced300aa00e425c84ad03a6074411c81931e6a0e042f68f2c810b192415896092f663cd473d85bb047201540d085ef1f79014e01680532646000404280a7816a00aa042c08d005646f4c40821b0109014e23c847f014e012c029805f021d014e0158053014e12e425d82cd0a36143423c8039266e00b4213851f019603640748f29056203141118f151e42388c20182671af234c41de8109033d014e053851b0a1a11e401c9337005a109c07e8f2900565a2402986df00e1029e01680a701fa08a406840a7805a146c286847900724cdc213802b2ff612e425d82cd08f200e499b80a700be02349d581331e0a393c70f8e851e0e100c1de80f3150904ce09982d302b604fc726415b84ca0ac4740413f88f200e499b8efb1c363bf420183bd150904ce23c8039266e04cc09f80f304ca1b2477d413f88f200e499b8e891d16384c20183bd1af104ce23c8039266e396471e80f30d91029ebfd84b909760b3428f851d0a36143406580d901d20ac405388ff044638f40998262814f11e401c933713da29ac36480a71cb103a672782231e01036677c82231c99032e76582231c9100b60d3851f0a3a011c065802d02b603ec1919323011e01a6a7480f4805b011c0d3851f0a3a11fc25b84bb005a0c8c06c9323011e15cc01295c929d201a2065c02b027e0004074802d1e52032c10c86d91e4103a609f80012d2a011c23c8039266e056cbfd81631e563c2c7468eff0ad63cb47199877077a04cc07482f514ed058e01580fb043203a20adc71d02624bb209fc047034e4c8c0478e312f6615ccae480f481d311e401c93370e3a167206cc51f0a3a55a419140d188f200e499b80a480734c6401c40b5816a3c6c10d8e5280e339941118f38807300e40154053897212b435d8f151e423c0478b8e531d96100c35381e918b100e60388053052a0a8425b84ad02120f7c41584ad00e2014c1508295021212e435d805f00720364068822304363c547908f011e2e000420186a7264631640f48eca81a301c402982a1052a0424068805f1e3603a405a9323000104262d281c481d301c40298f0b052a3bfc76982b1097212ec16682a1095a1aec1778f2d032630ea06cc07100a60a8402f80d11cca394c36f8e5e816b086410b8e5e80a702d425684b700a502d611480b501a300e405840b5895a12dc029882b0169033672f8f1b02de3a32065cf1b0db63ce2062ce530dbe399205ac07100be029601580b50b3a15ac05282231cc902d623c8006814b16742b582231c7a120c72c409981323a3c13b8f10813309e41428e84810b38f473282731c9901c625b84ad25da014e1ef864307b500e623584b7095a0f6cb4483d88063045c10e90bc805f00bc01880530056066c0e3808506e60dd4038863f0c8200e4a0f989302e613a41cb945107921af4aec80810d1a5874151832f086a3f32029c03106ea00bc01580050c6a0cbcb0e966300a50216358802e80a7014c03586ff014a2d22029c0a1014a2d12017c0b5005e17dc30b402f805e02d4038803101620dcc31f80cb267e)))) (q (q (ReplayFast.packedGroup 6 0x151201dc04d073d00de321800d003617ac2ef85e5006e57245bd80e72fca083c1e081c529ba033201bc00d1432006c2f585df0bca0dcc0ec943d25b200f401b803b00b100de00680ed006d00f60068423263201f201dc00d00764c649b281e0807726244c280ac8037010c2f585df0bca02cc01d8a190c86076401e9689267e4eac02581f701e6006c1c7803e80a3003402c403f801a00f498c8001035a0ddc02881992b86016401f885d11b60172028c00d08465774190809b2f5900fe00680590db61b7442e88db220d00f60068377014e078401e8995006d00f6006817530a601acb32403b801a1794346803916f607840738a190e1e1d7c36a82cb0dda3cec086824d0026081a01cd33f2756012c098824d003716940d3933f275600241d18f3b001a4cfc0058207003613a4002801f06e61c3c07d9632803f00343fd401b82da0cc400f400d86ea0034015805f00360234afd9881237a00e2006c00d005500ce03289030066223c7ca403383e210b2006c03300360dd414383750066003400d827b01190036082836f06ea00ec022801b00be003c046808307e21b4c1ca933907a200341e781808077006c02f830b267a1d642728066806700cc01d801b00be003c046808306de00bc31a812d26f606040d891d923f608c48f9403b807a00ce1d5803300be003c0468375005e107431f95630c2603fc01d83b700a21af4ba884af0c9658540a8403d8066017c007808d01060dd41b7802f025a06049bd81b105a20b7407083cb0222063c01f80b9039d00ce00d805f001e020c1ba836f005e18fc31a8613025a00f4b32829d006500f604680830362406c050887b007a017c007800d021d00f603f915c804b00f404580248077017caf180512ebd006e0468105060e018c01d801a80c7041402f830706ea620403c820b0112003433b8479061e018a044c08d00be05040a8407980be15ccbc0840731020dd4187830700c702340a98151091a03d2028c05f001e04f427180d8807f0564bf1403b860e02341ba91bd00c5006e1ba80d4802b020c00d8015296200fc058802f03090056011802b066a00540e1801b260e19dc041801b00a200bc2a0856708265424983803a80a3020c00d802b00fa014400a951f0036020c254880d008a09b2028c01b260e19da00dc02b0036166c29f8481033606640298083009201cc3728c0108ce014401783f70c860dcc31d81bb014e031c0ba807902d1014600d819b0da603a4058403f802a070a00dc0150386066c085808303c2066c085801501065d7c06840158036020c00a85af0b360124039802300561c4c99081c1000e624c19a83fa8037014400ac015001e15c42ba809c802b00542d085a31dea006c0cd810b0106078200dc083005602ec2a08565095a00fa00ac0dd0036066c0cc85730ae2014c015808316f60dcc9a380a70256024c061804901de008c317815d02d20b7400a81748037006c2d99307010652d4024808880374c1c2b9802b010602dc5bd9347018601cc0778fbd0416135400d86990b1a020c00a80ca816f4c1c05894b10ced00fe01580830a9e0ddc05480f8802b13a4341400d89e2003434694270246041405b85c503050036006805f002a44dc08e83eb06ea4dd200ac00d00be00fc015962101fa101c00a83750d32531ca3c820b2c7a18fc14340fd80be0034082803f09e208fc00786650cd60e2407e8375028d03f623c805f001e0404246837506de053c25f8121072a032204ec3bb005d00fe082805f001a06bc5ba84f1047e0234b3d854d002a0514791836f007e05d40e4403f80be00340d784f1047e59ec00a81450b6e017c00681af002a00fcbd88145028602340a9809c802b02341ba8150801b4f9c0068375298d0036046805f0d6e4eac00680fd079900369f3868714321adc3af84f100be09649638015001a2d7c0a641198d860462096c615016504a60db9316823f00ac19c832f005904564fd828f154d041e5558a1506aa294a07dc2a302f60a9c15240e583ba282201cc00300721e0a031c06301ca446c132919c81cb099c13f910e817f403c806901515ba402a032c90303de0192010c0fb0e56086c0104063a326018c8884039817e4722016c02d1666041c02981be805b00b45988077163200ac4508acf020a001437f852f02922cd4344839326ce27bc59497470f76111c0728b2c805b00b401c410f80220202083c2e9007301240838039165a00acb0e8b2b166a0f24594810f260e001c17c8ace821f0e94274819903362adc4f781150bfe5b8c34684a68073041c1e481072dca00ac058961d16562ca40d1845708ce1ab4101819b0071041e0398b3281fb051406a40fb84de03ec838826520f903ee13f827320d503d61828307061a0e9a079c7692d1204a2074d33910dd036e19085232e122dec058832b07e9036611f838881a74b9437a85f70721010698c96890081016e02d869100da2a3a068c01d023e008a03cc68d109501767fc8f6501a643a2020c041010201e423784e700b901462d28050819b039c11280228197008c89b801c818b0cd401140b58a1e1e9a053c1cb014e088c10f903e814f251c8ff40a583fa025e047947903c1021627883be80ff3dec0f9916680cf000c1438eab0dad01960f481f31f2101863b187a9077a103a029c06901ba00b4029868f00c2) (q (ReplayFast.packedGroup 6 0xe8403d9311016202bc06f80190066078c31c8027118221f421a8f991f2208dc7d040038002007c0018036803f06ac8368082801b03140154003800200ac0068003033a09c2001c001001a020c015805f0cda000c0029311010a180c10296bb018602f444b83ef0c864e6a006c003000a4c44000802b190e1b4c012808f2fca025402c80bc800700ac0029311000200dc001906d07e25ac400681d7003600cc05c81e30c8618e404d8441017a42fc85d81e71eb5006e015801986725992006c00500560e840104003806e0014988802b0076024c001835902e202d2001c0830056250c0bc817504e20dcc05340018056069c98c80030032007c016800106e6038c04382550082001403b803726220e841e9800d0112109c0dc801b0b5e3ca417f933f0c0a08140648009015a577406084f10772053432181eb06720d44b328047009e1fa440c8b2302322d32023cfff044643fa020c02d1c6a00640018373005a4c8c00f93ad0332257c015804d00a6021c024801b006a0a5c04494510c860104023817500960ce436e83511ed9012e03c806503d201f2023cfdf0dba01fa020d319003e021c0dc802d000606644af804d0336014c1b9885d00b609842ad8355008e01d2016c01f000600ac98c82550082216c0cd8199009213a4003802f047e006c1b985af1e5222fc04680a5267e00240ed82c70059010600f825500060dcc002807700cd006600a81c10031007e00f80050006010402583730149012e02085af267e002c00f80052c42198c001931905fe4bf4b5080ad033a040c1b980888083007c002800300020dcc02083ed2afe022c04e8043808a00aa020c00306e60014015801900960714098810900ce02ec2b9932304164eb40099499030221ec9bd80e1014207347a2905503e6413200fc003009202c400f8049005e01cc0cc802b2632216c02980150b5e0a5c33996a1267e002c1b9820b081a0234033954a803f00ac0018049016200bc0cd804100e6066402983730086000c1b9802b009202c4017819b008201ccc49819900a6005400f825d00524c8c04c93ad1ff601bc19c80d2803f00ac0468137020e007c0ba404380ba105c243801f80da0142001c043000600ac98c801f005e0154002804b016e190421086070a4601aa02ac02b00d2007a021c055002a0f4c021800300564c8c71a807305f6257c12e931902be50f4043805f0c76190c06680a91e520f5c03082232d3e071a030d01d205a40a481790311fe23d04030965080ab000c00c80e3000a018c18a800101360c4c29383d307aa250c0218545000a025c001801907aa012c01580cb01aa042402f988700aa038206ac5af0cde572406a40438056000c98c842300c602fc9918e35076a0bec188804908c211ac4af8043038a017c2b9820b2fca035606681808087018c05f8003005616bcae480cd2cca02f40508ff080070fb40fe85af2d2a0954b4d806301ba00141ac89530056000cc438042817b02f437f812e817f014c1ae80048177022403386cd017500b60028053005a0a8c05f80f106a60392069cb2515860d3c581402d805602840164055a632010c20482d70229012e03b8005034e00ac06a804b0b56034c022404b806e1b6c36e80d5000a0064126829700ee069c015929d21424afc10b92692646490415980e101664b94025895f0b4a18b488380550b19034e36680d281ab001403b802b06ba0116022887a80ef006414b802b00bf1adc31f801a803300dc00c802b0226008603b805e8033001400c8357076a02da00cc02b006e017c03b8113005600dc02f80192bf600ac9d58005263e5884990800b0d6e008c43d83c700410036006812881a3003406d40cf801a077a066c00d01d9030e00680c2814f003405340cb801a061a05dc00d019d02e6006817e816f003406b40b5801a06ca056c00d2b8902a60068226814b0034bbb40a3801a5c2200ec00d0039027600687a2812f0034b294095801a05aa049c00d1c410236006963281170034aec4089801a4f32041c00d16f501fe0068fcc80fb00347e94079801a3e9203ac00d21c901be0068ff880d700341914067801a0c6a032c00d1f7d018e006837680bf0cd419c8b128007000c093405d801a58cc71a80a6805b0af40164059a6ce17ac2768e1908ca0eb42d686b68063003408b814b042e00340184057801a5f4402b82b716f50136024806e809700342024045801a01aa021c02b18ce306c56c8245048601dc29880a116e230ec0aa80b9023604eca24845b08b203ac1488c508053026c04a8933005100f6006807c800b003408f80048073003401c803d00f900fe0068b7b04ba00fa01ec00d00722dec00d803d009201cc0cc8035007f031c03a403d801a00e4002803d0db6058201ec00d0dba001201dc00d0272087c1118e44807303740068039000a1b6c00680a28073003404b401b80361ada01bc00d0009006e006801b2d2a010c2ef85e5035a00dc27186d5027a1a34066824b071e1b5a01bc00d00365a540f080450bbe179431c8037007600e400680a48077003407381e1019a03dc0864039801a08540d681e10086049401c93e7010a1a1c05a89a3071e5d8c1bd4039801a039cb8081e0806f00340f080e70ebe5c0200dc00d0bd6179400d8643006e1a34a9d803916f638840f086d50d7212b4054803b0846) (ReplayFast.packedGroup 3 0x18c05f80030085002600283730146000c017802b025a0112001c0010056017c001802f0756184c31f8009001e008c1db963d0d7a138cbaf810b003900260018641005e18d431f939b287e184c1d5802b000a4c4400080091e46021483680c7035602f401840098056017c33380030c7e190431a802f0c260eac0029311000200dc006801107420efc1c4882d1286075c00480130156033c00d40118056017c3378172801b4e6c04084ed00220f6400b94228007000c0068036800700ac000801f000a4c441d0800306b6024403d8037004200640bc808100b24d9c02b82a8804300ac000801f000a000c1ad8091006e))) (q (ReplayFast.packedGroup 2 0x2ec05980b509661314260863b0c72004c00583eb0b5a0f64c07400f800e001401597c1001b000c0224007801200040388001005601240588009000e066c01e4007800200240158049016200f40048049000200ac0588073002a066401a803f007200a411e86570186001c0ae809f06a1002601780490012) (q (ReplayFast.packedGroup 1 0x4004801f0016001c002835d25ca1b34059808b0c760342005c00b0056001c006400b805600240008039000e001400781ab06ba521c9728367078e) (ReplayFast.packedGroup 0 0x1c0158003008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40289 : (runProg 6 (evenMask 217) (s40289,get4 s40289 0) p40289).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [40] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [40] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 15] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 30] [40] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 57] [40] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h62 h64 h78 h88 h92 h96 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u120 (R u96 (R u88 Z1236 88) 96) 120)
  have u86 := (R u120 (R u96 (R u88 Z1242 88) 96) 120)
  have u84 := (R u120 (R u96 (R u88 Z1245 88) 96) 120)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40289 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,Z6896,(R u1 Z3 1)⟩,⟨Z1067,(R Z4922 u86 86),Z7454,Z1067⟩,⟨Z1961,(R (R Z5319 u84 84) u86 86),Z1961,Z1961⟩,⟨(R u113 Z2719 113),Z5856,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4104,Z7002,(R (R Z192 u72 72) u84 84)⟩,⟨Z1324,Z5009,(R Z7733 u92 92),Z1324⟩,⟨Z2155,(R Z5431 u86 86),Z2155,Z2155⟩,⟨(R u43 Z3009 43),Z6178,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z500,(R Z4288 u84 84),Z7161,Z500⟩,⟨Z1491,(R (R Z5110 u78 78) u87 87),Z1491,Z1491⟩,⟨(R u45 Z2306 45),(R Z5537 u87 87),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3270 64),(R Z6534 u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4494,(R (R Z7322 u16 16) u92 92),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5215 u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),Z5677,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3563,(R (R Z6769 u16 16) u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R Z6921 u16 16),(R u65 Z31 65)⟩,⟨Z1114,(R Z4941 u84 84),Z7513,Z1114⟩,⟨Z1991,(R Z5341 u84 84),Z1991,Z1991⟩,⟨(R Z2809 u56 56),(R Z5992 u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4146 u78 78),Z7032,(R u8 Z261 8)⟩,⟨Z1353,Z5042,Z7773,Z1353⟩,⟨(R u43 Z2214 43),(R Z5453 u86 86),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3061,(R (R Z6256 u16 16) u92 92),Z3061,Z3061⟩⟩,⟨⟨(R u107 Z547 107),(R Z4336 u86 86),Z7193,(R u107 Z547 107)⟩,⟨Z1516,(R Z5132 u78 78),Z1516,Z1516⟩,⟨(R u109 Z2325 109),(R Z5571 u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3393,Z6594,Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4552,(R (R Z7354 u16 16) u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,Z5238,Z1782,Z1782⟩,⟨(R u113 Z2550 113),Z5720,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3595,Z6790,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,Z6940,(R u65 Z64 65)⟩,⟨Z1254,(R Z4965 u86 86),Z7562,Z1254⟩,⟨Z2046,(R Z5367 u84 84),Z2046,Z2046⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z6039 u16 16),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4196 u86 86),Z7073,(R (R Z347 u72 72) u87 87)⟩,⟨Z1397,(R Z5068 u78 78),Z7825,Z1397⟩,⟨(R u107 Z2238 107),(R Z5483 u86 86),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3105,Z6336,Z3105,Z3105⟩⟩,⟨⟨Z592,(R Z4374 u87 87),(R Z7251 u92 92),Z592⟩,⟨Z1572,(R Z5165 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2357 109),Z5602,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3455,(R Z6715 u16 16),Z3455,Z3455⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z4648,(R Z7381 u16 16),(R (R Z930 u84 84) u86 86)⟩,⟨Z1859,Z5260,Z1859,Z1859⟩,⟨(R u113 Z2603 113),Z5751,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3656,(R Z6840 u92 92),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4066 u87 87),Z6965,(R u65 Z126 65)⟩,⟨Z1308,Z4985,Z7603,Z1308⟩,⟨(R u120 Z2078 120),(R Z5403 u84 84),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u62 Z2965 62),Z6088,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z429,Z4231,(R Z7133 u92 92),Z429⟩,⟨Z1429,(R (R Z5090 u78 78) u86 86),Z1429,Z1429⟩,⟨(R u107 Z2270 107),(R Z5513 u87 87),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u62 Z3183 62),Z6416,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u109 Z659 109),Z4448,(R Z7299 u16 16),(R u109 Z659 109)⟩,⟨(R u96 Z1605 96),(R (R Z5194 u84 84) u87 87),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R Z2482 u128 128),Z5637,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3503,Z6737,Z3503,Z3503⟩⟩,⟨⟨Z991,Z4728,Z7418,Z991⟩,⟨Z1888,Z5291,Z1888,Z1888⟩,⟨(R u120 Z2660 120),Z5817,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3713,Z6860,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R Z6901 u16 16),(R u65 Z19 65)⟩,⟨(R (R Z1090 u86 86) u87 87),Z4926,Z7458,(R (R Z1090 u86 86) u87 87)⟩,⟨Z1966,(R (R Z5324 u84 84) u86 86),Z1966,Z1966⟩,⟨Z2731,Z5954,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z206 1),(R Z4122 u78 78),Z7006,(R u1 Z206 1)⟩,⟨Z1330,Z5023,(R Z7737 u92 92),Z1330⟩,⟨Z2178,(R Z5436 u86 86),Z2178,Z2178⟩,⟨(R u107 Z3031 107),Z6206,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4302 u84 84),(R Z7173 u16 16),(R Z507 u78 78)⟩,⟨Z1498,(R Z5116 u78 78),Z1498,Z1498⟩,⟨(R u45 Z2312 45),(R Z5553 u87 87),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3318,(R Z6552 u92 92),Z3318,Z3318⟩⟩,⟨⟨Z752,Z4512,(R Z7326 u16 16),Z752⟩,⟨Z1754,(R Z5221 u86 86),Z1754,Z1754⟩,⟨(R u113 Z2519 113),Z5684,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3572,(R Z6773 u16 16),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R Z6925 u16 16),(R u1 Z36 1)⟩,⟨Z1159,(R Z4949 u84 84),(R Z7525 u92 92),Z1159⟩,⟨Z1995,(R Z5347 u84 84),Z1995,Z1995⟩,⟨(R u120 Z2818 120),Z6005,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z272,(R Z4164 u78 78),(R Z7054 u16 16),Z272⟩,⟨(R Z1357 u92 92),Z5050,Z7779,(R Z1357 u92 92)⟩,⟨(R u43 Z2224 43),(R Z5458 u86 86),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3068,(R Z6278 u16 16),Z3068,Z3068⟩⟩,⟨⟨(R u107 Z556 107),(R Z4344 u86 86),Z7206,(R u107 Z556 107)⟩,⟨Z1525,(R Z5139 u78 78),Z1525,Z1525⟩,⟨Z2329,(R Z5578 u87 87),Z2329,Z2329⟩,⟨Z3401,Z6620,Z3401,Z3401⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4600,(R (R Z7360 u16 16) u92 92),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),Z5242,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),Z5726,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3613,Z6800,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,Z6944,(R u65 Z68 65)⟩,⟨Z1276,(R Z4970 u87 87),(R Z7588 u92 92),Z1276⟩,⟨Z2050,(R Z5382 u84 84),Z2050,Z2050⟩,⟨(R u49 Z2902 49),Z6046,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4206,Z7086,(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1408 u92 92),(R (R (R Z5074 u78 78) u84 84) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2242,(R Z5489 u86 86),Z2242,Z2242⟩,⟨(R u109 Z3143 109),(R Z6364 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z613,(R Z4396 u87 87),Z7259,Z613⟩,⟨Z1586,(R Z5171 u78 78),Z1586,Z1586⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5617,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3462,Z6720,Z3462,Z3462⟩⟩,⟨⟨(R Z934 u86 86),Z4672,(R Z7393 u16 16),(R Z934 u86 86)⟩,⟨Z1873,Z5265,Z1873,Z1873⟩,⟨(R u113 Z2616 113),Z5793,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3675,(R Z6844 u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z139,Z4074,Z6969,Z139⟩,⟨Z1312,Z4993,Z7628,Z1312⟩,⟨Z2086,(R Z5411 u84 84),Z2086,Z2086⟩,⟨Z2982,Z6112,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z449 65),Z4244,Z7139,(R u65 Z449 65)⟩,⟨Z1437,(R (R Z5095 u78 78) u86 86),Z1437,Z1437⟩,⟨(R u107 Z2274 107),(R Z5518 u87 87),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 Z3218 64),Z6426,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4460,(R Z7303 u16 16),(R Z665 u78 78)⟩,⟨Z1614,(R Z5199 u84 84),Z1614,Z1614⟩,⟨(R Z2486 u128 128),Z5644,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3521,Z6742,Z3521,Z3521⟩⟩,⟨⟨Z998,(R (R Z4907 u78 78) u87 87),(R Z7434 u92 92),Z998⟩,⟨(R u109 Z1918 109),Z5297,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2668,Z5825,Z2668,Z2668⟩,⟨Z3719,Z6871,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3793,(R Z6907 u92 92),(R u65 Z23 65)⟩,⟨Z1100,Z4931,Z7475,Z1100⟩,⟨Z1979,(R (R Z5329 u84 84) u87 87),Z1979,Z1979⟩,⟨(R Z2757 u56 56),Z5960,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4130 u78 78) u86 86),Z7013,(R u65 Z227 65)⟩,⟨Z1339,Z5029,(R Z7744 u92 92),Z1339⟩,⟨Z2202,(R Z5442 u86 86),Z2202,Z2202⟩,⟨(R u107 Z3041 107),(R Z6233 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4316 u86 86) u87 87),(R (R Z7178 u16 16) u92 92),(R Z511 u78 78)⟩,⟨Z1503,(R Z5121 u78 78),Z1503,Z1503⟩,⟨(R u109 Z2316 109),(R Z5559 u87 87),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3326,(R Z6562 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z775,Z4524,(R Z7330 u16 16),Z775⟩,⟨Z1769,(R Z5226 u87 87),Z1769,Z1769⟩,⟨(R u49 Z2525 49),Z5693,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3581,Z6779,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R Z6929 u16 16),(R u1 Z40 1)⟩,⟨Z1163,(R Z4954 u86 86),Z7531,Z1163⟩,⟨Z2017,(R Z5354 u84 84),Z2017,Z2017⟩,⟨(R u120 Z2867 120),Z6012,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z4172 u78 78),(R Z7060 u16 16),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1362,(R (R Z5059 u78 78) u87 87),Z7787,Z1362⟩,⟨(R u107 Z2228 107),(R Z5473 u86 86),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3080,Z6298,Z3080,Z3080⟩⟩,⟨⟨Z565,(R Z4350 u86 86),Z7225,Z565⟩,⟨(R u62 Z1529 62),(R Z5143 u78 78),(R u62 Z1529 62),(R u62 Z1529 62)⟩,⟨(R u45 Z2333 45),Z5590,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3433,Z6680,Z3433,Z3433⟩⟩,⟨⟨Z894,Z4612,(R Z7365 u16 16),Z894⟩,⟨(R u107 Z1828 107),Z5249,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),Z5732,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3635,Z6809,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z88,Z3889,Z6951,Z88⟩,⟨Z1287,(R Z4974 u87 87),(R Z7593 u92 92),Z1287⟩,⟨(R u8 Z2056 8),(R Z5387 u84 84),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u113 Z2934 113),(R Z6064 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4218,Z7098,(R u8 Z360 8)⟩,⟨Z1415,(R (R Z5079 u78 78) u84 84),Z1415,Z1415⟩,⟨(R u43 Z2246 43),(R Z5496 u86 86),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3151 109),Z6384,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4412 u87 87),Z7268,(R Z617 u92 92)⟩,⟨Z1590,(R Z5177 u78 78),Z1590,Z1590⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5624,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3467,Z6725,Z3467,Z3467⟩⟩,⟨⟨Z960,Z4682,Z7403,Z960⟩,⟨Z1880,Z5279,Z1880,Z1880⟩,⟨Z2648,Z5799,Z2648,Z2648⟩,⟨Z3682,Z6850,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4086,Z6990,(R u8 Z160 8)⟩,⟨Z1316,Z4997,(R Z7692 u92 92),Z1316⟩,⟨(R Z2097 u72 72),(R (R Z5420 u86 86) u87 87),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2992,Z6136,Z2992,Z2992⟩⟩,⟨⟨Z472,(R (R Z4258 u84 84) u87 87),Z7143,Z472⟩,⟨Z1468,(R (R Z5101 u78 78) u86 86),Z1468,Z1468⟩,⟨(R u107 Z2278 107),(R Z5526 u87 87),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3255,Z6436,Z3255,Z3255⟩⟩,⟨⟨(R Z692 u16 16),Z4472,(R Z7309 u16 16),(R Z692 u16 16)⟩,⟨(R u96 Z1654 96),(R Z5205 u84 84),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2506 113),Z5657,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3533,Z6746,Z3533,Z3533⟩⟩,⟨⟨Z1005,(R Z4912 u78 78),(R Z7444 u92 92),Z1005⟩,⟨Z1939,Z5304,Z1939,Z1939⟩,⟨(R u49 Z2688 49),Z5836,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3735,(R Z6885 u16 16),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,Z6915,(R u65 Z27 65)⟩,⟨Z1104,(R (R Z4937 u84 84) u86 86),Z7492,Z1104⟩,⟨Z1987,(R (R Z5335 u84 84) u87 87),Z1987,Z1987⟩,⟨Z2787,Z5980,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z237 65),(R Z4138 u78 78),Z7020,(R u65 Z237 65)⟩,⟨Z1343,Z5035,(R Z7761 u92 92),Z1343⟩,⟨Z2206,(R Z5447 u86 86),Z2206,Z2206⟩,⟨Z3047,(R Z6242 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u43 Z522 43),(R Z4324 u86 86),(R Z7184 u16 16),(R u43 Z522 43)⟩,⟨Z1510,(R Z5127 u78 78),Z1510,Z1510⟩,⟨(R u109 Z2321 109),(R Z5565 u87 87),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3359,Z6584,Z3359,Z3359⟩⟩,⟨⟨(R u96 Z813 96),Z4534,(R Z7348 u16 16),(R u96 Z813 96)⟩,⟨Z1778,(R Z5232 u87 87),Z1778,Z1778⟩,⟨(R u49 Z2530 49),Z5701,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3589,Z6785,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,Z6935,(R u1 Z44 1)⟩,⟨Z1167,(R Z4959 u86 86),Z7535,Z1167⟩,⟨Z2022,(R Z5358 u84 84),Z2022,Z2022⟩,⟨(R u120 (R u88 Z2873 88) 120),Z6029,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨(R u8 Z308 8),(R Z4188 u78 78),(R Z7066 u16 16),(R u8 Z308 8)⟩,⟨Z1382,(R Z5064 u78 78),Z7792,Z1382⟩,⟨(R u107 Z2233 107),(R Z5478 u86 86),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6316,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4360 u86 86),Z7244,(R Z588 u16 16)⟩,⟨(R u62 Z1539 62),(R Z5158 u78 78),(R u62 Z1539 62),(R u62 Z1539 62)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5595,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3439,Z6694,Z3439,Z3439⟩⟩,⟨⟨Z906,Z4628,(R Z7373 u16 16),Z906⟩,⟨Z1849,Z5253,Z1849,Z1849⟩,⟨(R u49 Z2579 49),Z5740,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3649,Z6815,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4058 u84 84),Z6960,(R u65 Z116 65)⟩,⟨Z1304,Z4980,Z7599,Z1304⟩,⟨(R u8 Z2064 8),(R Z5394 u84 84),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u62 Z2958 62),Z6074,(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4226,(R Z7128 u92 92),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1422,(R (R Z5085 u78 78) u84 84),Z1422,Z1422⟩,⟨(R u43 Z2250 43),(R Z5507 u86 86),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u64 (R u62 Z3169 62) 64),Z6406,(R u64 (R u62 Z3169 62) 64),(R u64 (R u62 Z3169 62) 64)⟩⟩,⟨⟨(R u45 Z627 45),Z4428,(R Z7294 u16 16),(R u45 Z627 45)⟩,⟨(R u96 Z1599 96),(R Z5184 u78 78),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u64 Z2452 64),Z5631,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3495,(R Z6732 u16 16),Z3495,Z3495⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4698,(R Z7413 u92 92),(R (R Z984 u84 84) u87 87)⟩,⟨Z1884,Z5285,Z1884,Z1884⟩,⟨Z2652,Z5806,Z2652,Z2652⟩,⟨Z3707,Z6854,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),Z4096,(R Z6996 u92 92),(R (R Z188 u72 72) u84 84)⟩,⟨Z1320,Z5004,Z7703,Z1320⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5425 u86 86) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2996,Z6152,Z2996,Z2996⟩⟩,⟨⟨Z484,(R Z4268 u84 84),Z7152,Z484⟩,⟨Z1473,(R (R Z5106 u78 78) u87 87),Z1473,Z1473⟩,⟨(R u45 Z2300 45),(R Z5533 u87 87),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3262 u128 128),Z6498,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z696,Z4484,(R Z7314 u16 16),Z696⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5210 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2510 113),Z5672,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3557,Z6758,Z3557,Z3557⟩⟩,⟨⟨Z1044,(R Z4916 u78 78),(R Z7449 u92 92),Z1044⟩,⟨Z1950,(R (R Z5314 u84 84) u86 86),Z1950,Z1950⟩,⟨(R u113 Z2712 113),Z5844,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3741,Z6892,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3761,Z6897,(R u1 Z5 1)⟩,⟨Z1068,(R Z4923 u87 87),Z7455,Z1068⟩,⟨Z1962,(R (R Z5320 u84 84) u86 86),Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z5861,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4112,Z7003,(R (R Z193 u72 72) u84 84)⟩,⟨Z1325,Z5011,(R Z7734 u92 92),Z1325⟩,⟨Z2175,(R Z5432 u86 86),Z2175,Z2175⟩,⟨(R u43 Z3015 43),Z6182,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z501,(R Z4292 u84 84),Z7164,Z501⟩,⟨Z1493,(R (R Z5112 u78 78) u87 87),Z1493,Z1493⟩,⟨(R u45 Z2308 45),(R Z5539 u87 87),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6536 u92 92),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4496,(R Z7323 u16 16),(R Z748 u16 16)⟩,⟨Z1731,(R Z5216 u86 86),Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z5680,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R Z6770 u16 16),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,(R (R Z6922 u16 16) u92 92),(R u65 Z32 65)⟩,⟨Z1115,(R Z4944 u84 84),Z7514,Z1115⟩,⟨Z1992,(R Z5344 u84 84),Z1992,Z1992⟩,⟨(R Z2810 u56 56),Z5994,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4148 u78 78),(R Z7037 u16 16),(R u8 Z262 8)⟩,⟨(R Z1354 u92 92),Z5044,Z7776,(R Z1354 u92 92)⟩,⟨(R u43 Z2216 43),(R Z5455 u86 86),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u64 Z3063 64),(R Z6258 u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4338 u86 86),Z7196,(R u107 Z548 107)⟩,⟨Z1517,(R Z5133 u78 78),Z1517,Z1517⟩,⟨(R u109 Z2326 109),(R Z5572 u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3394,Z6596,Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4592,(R (R Z7355 u16 16) u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1784,Z5239,Z1784,Z1784⟩,⟨(R u113 Z2551 113),Z5722,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3598,(R Z6796 u92 92),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,Z6941,(R u65 Z65 65)⟩,⟨Z1255,(R Z4966 u87 87),(R Z7578 u92 92),Z1255⟩,⟨Z2047,(R Z5368 u84 84),Z2047,Z2047⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z6040 u16 16),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R Z348 u72 72),(R Z4198 u87 87),Z7074,(R Z348 u72 72)⟩,⟨Z1398,(R Z5070 u78 78),Z7844,Z1398⟩,⟨(R u107 Z2239 107),(R Z5485 u86 86),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z6340,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨Z593,(R Z4376 u87 87),(R Z7253 u92 92),Z593⟩,⟨Z1583,(R Z5166 u78 78),Z1583,Z1583⟩,⟨(R u109 Z2360 109),Z5603,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3456,Z6716,Z3456,Z3456⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z4652,(R Z7384 u16 16),(R (R Z931 u84 84) u86 86)⟩,⟨Z1862,Z5261,Z1862,Z1862⟩,⟨(R u113 Z2604 113),Z5789,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3660,(R Z6841 u92 92),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4068 u87 87),Z6966,(R u65 Z127 65)⟩,⟨Z1309,Z4986,Z7608,Z1309⟩,⟨Z2080,(R Z5405 u84 84),Z2080,Z2080⟩,⟨Z2970,Z6092,Z2970,Z2970⟩⟩,⟨⟨(R u65 Z434 65),Z4232,(R Z7134 u92 92),(R u65 Z434 65)⟩,⟨Z1433,(R (R Z5091 u78 78) u86 86),Z1433,Z1433⟩,⟨(R u107 Z2271 107),(R Z5514 u87 87),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3211,Z6418,Z3211,Z3211⟩⟩,⟨⟨(R u109 Z660 109),Z4450,(R Z7300 u16 16),(R u109 Z660 109)⟩,⟨(R u96 Z1608 96),(R Z5195 u84 84),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2483,Z5638,Z2483,Z2483⟩,⟨Z3506,(R Z6738 u92 92),Z3506,Z3506⟩⟩,⟨⟨Z992,(R Z4904 u78 78),Z7419,Z992⟩,⟨Z1889,Z5292,Z1889,Z1889⟩,⟨Z2662,Z5818,Z2662,Z2662⟩,⟨Z3715,Z6863,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,Z6903,(R u65 Z20 65)⟩,⟨(R (R Z1091 u86 86) u87 87),Z4928,Z7459,(R (R Z1091 u86 86) u87 87)⟩,⟨Z1967,(R (R Z5326 u84 84) u86 86),Z1967,Z1967⟩,⟨Z2734,Z5956,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),(R Z4124 u78 78),Z7007,(R u65 Z221 65)⟩,⟨Z1332,Z5024,(R Z7738 u92 92),Z1332⟩,⟨Z2180,(R Z5437 u86 86),Z2180,Z2180⟩,⟨(R u107 Z3033 107),Z6214,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4304 u84 84),(R Z7174 u16 16),(R Z508 u78 78)⟩,⟨Z1499,(R Z5118 u78 78),Z1499,Z1499⟩,⟨(R u109 Z2313 109),(R Z5554 u87 87),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3322,(R Z6554 u92 92),Z3322,Z3322⟩⟩,⟨⟨Z772,Z4518,(R Z7327 u16 16),Z772⟩,⟨Z1755,(R Z5222 u87 87),Z1755,Z1755⟩,⟨(R u113 Z2521 113),Z5686,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3574,(R Z6774 u16 16),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R Z6926 u16 16),(R u1 Z37 1)⟩,⟨Z1160,(R Z4951 u84 84),(R Z7526 u92 92),Z1160⟩,⟨Z2006,(R Z5349 u84 84),Z2006,Z2006⟩,⟨(R u120 Z2819 120),Z6006,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4166 u78 78),(R Z7055 u16 16),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1359 u92 92),Z5055,Z7782,(R Z1359 u92 92)⟩,⟨(R u43 Z2225 43),(R Z5459 u86 86),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u64 Z3070 64),(R Z6280 u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4346 u86 86),Z7216,(R u107 Z557 107)⟩,⟨(R u62 Z1526 62),(R Z5140 u78 78),(R u62 Z1526 62),(R u62 Z1526 62)⟩,⟨(R u45 Z2330 45),(R Z5580 u87 87),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3417,Z6638,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4602,(R Z7362 u16 16),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),Z5244,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),Z5727,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,Z6801,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,Z6946,(R u65 Z69 65)⟩,⟨Z1278,(R Z4971 u87 87),(R Z7589 u92 92),Z1278⟩,⟨Z2051,(R Z5383 u84 84),Z2051,Z2051⟩,⟨(R u113 Z2924 113),Z6050,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4208,Z7087,(R Z352 u87 87)⟩,⟨(R Z1409 u92 92),(R (R Z5075 u78 78) u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2243 43),(R Z5491 u86 86),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3145 109),Z6366,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4398 u87 87),Z7261,(R Z614 u92 92)⟩,⟨Z1587,(R Z5172 u78 78),Z1587,Z1587⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5619,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3463,(R Z6721 u92 92),Z3463,Z3463⟩⟩,⟨⟨Z936,Z4674,Z7398,Z936⟩,⟨Z1875,Z5267,Z1875,Z1875⟩,⟨(R u113 Z2617 113),Z5795,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3677,(R Z6846 u92 92),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z141,Z4076,(R Z6982 u92 92),Z141⟩,⟨Z1313,Z4994,(R Z7688 u92 92),Z1313⟩,⟨(R u120 Z2087 120),(R Z5416 u84 84),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2986,Z6116,Z2986,Z2986⟩⟩,⟨⟨Z459,Z4252,Z7140,Z459⟩,⟨(R Z1438 u32 32),(R (R Z5096 u78 78) u86 86),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u107 Z2275 107),(R Z5520 u87 87),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 Z3220 64),Z6430,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z676,Z4466,(R Z7304 u16 16),Z676⟩,⟨Z1617,(R Z5201 u84 84),Z1617,Z1617⟩,⟨(R u49 Z2490 49),Z5646,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3522,Z6743,Z3522,Z3522⟩⟩,⟨⟨Z999,(R Z4908 u78 78),Z7435,Z999⟩,⟨(R u109 Z1924 109),Z5298,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2671 120),Z5827,(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3721,Z6872,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3794,Z6908,(R u65 Z24 65)⟩,⟨Z1101,Z4932,Z7479,Z1101⟩,⟨Z1981,(R (R Z5331 u84 84) u87 87),Z1981,Z1981⟩,⟨(R u120 Z2763 120),Z5962,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4132 u78 78) u86 86),Z7014,(R u65 Z231 65)⟩,⟨Z1340,Z5030,(R Z7749 u92 92),Z1340⟩,⟨Z2203,(R Z5443 u86 86),Z2203,Z2203⟩,⟨(R u107 Z3042 107),(R Z6234 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z512,(R Z4318 u86 86),(R Z7179 u16 16),Z512⟩,⟨Z1506,(R Z5122 u78 78),Z1506,Z1506⟩,⟨(R u109 Z2317 109),(R Z5560 u87 87),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,Z6572,Z3328,Z3328⟩⟩,⟨⟨Z776,Z4528,(R (R Z7343 u16 16) u92 92),Z776⟩,⟨Z1774,(R Z5227 u87 87),Z1774,Z1774⟩,⟨(R u49 Z2526 49),Z5695,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3582,Z6780,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R Z6930 u16 16),(R u1 Z41 1)⟩,⟨Z1164,(R Z4955 u86 86),Z7532,Z1164⟩,⟨Z2018,(R Z5355 u84 84),Z2018,Z2018⟩,⟨(R u120 Z2869 120),Z6014,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4178 u78 78),(R Z7062 u16 16),(R (R Z298 u78 78) u86 86)⟩,⟨Z1365,(R Z5060 u78 78),Z7788,Z1365⟩,⟨(R u107 Z2229 107),(R Z5474 u86 86),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3092,Z6300,Z3092,Z3092⟩⟩,⟨⟨Z579,(R Z4351 u86 86),(R Z7238 u92 92),Z579⟩,⟨Z1536,(R Z5145 u78 78),Z1536,Z1536⟩,⟨(R u45 Z2334 45),Z5591,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3434,Z6682,Z3434,Z3434⟩⟩,⟨⟨Z895,Z4620,(R Z7366 u16 16),Z895⟩,⟨Z1833,Z5250,Z1833,Z1833⟩,⟨Z2574,Z5733,Z2574,Z2574⟩,⟨Z3637,Z6810,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4052 u78 78),Z6953,(R u1 Z91 1)⟩,⟨Z1293,(R Z4976 u87 87),(R Z7595 u92 92),Z1293⟩,⟨(R u8 Z2058 8),(R Z5389 u84 84),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u113 Z2937 113),Z6066,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u8 Z366 8),Z4220,Z7101,(R u8 Z366 8)⟩,⟨Z1416,(R (R Z5081 u78 78) u84 84),Z1416,Z1416⟩,⟨(R u43 Z2247 43),(R Z5498 u86 86),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3153 u126 126),Z6386,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z618,(R Z4420 u87 87),Z7270,Z618⟩,⟨Z1591,(R Z5178 u78 78),Z1591,Z1591⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5625,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3488,Z6726,Z3488,Z3488⟩⟩,⟨⟨Z962,Z4683,Z7406,Z962⟩,⟨Z1881,Z5280,Z1881,Z1881⟩,⟨(R Z2649 u56 56),Z5801,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3683,Z6851,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z161,Z4088,(R Z6992 u92 92),Z161⟩,⟨Z1317,Z4999,(R Z7693 u92 92),Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5422 u86 86) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2993 u126 126),Z6137,(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z475,(R (R Z4260 u84 84) u87 87),Z7147,Z475⟩,⟨Z1470,(R (R Z5102 u78 78) u87 87),Z1470,Z1470⟩,⟨Z2294,(R Z5527 u87 87),Z2294,Z2294⟩,⟨(R Z3258 u128 128),Z6438,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4478,(R (R Z7310 u16 16) u92 92),(R Z693 u16 16)⟩,⟨(R u96 (R u88 Z1659 88) 96),(R Z5207 u84 84),(R u96 (R u88 Z1659 88) 96),(R u96 (R u88 Z1659 88) 96)⟩,⟨(R u113 Z2507 113),Z5658,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3534,(R Z6748 u16 16),Z3534,Z3534⟩⟩,⟨⟨Z1009,(R Z4913 u78 78),(R Z7445 u92 92),Z1009⟩,⟨Z1943,Z5306,Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z5838,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3737,Z6886,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R Z6917 u16 16),(R u65 Z28 65)⟩,⟨Z1105,(R (R Z4938 u84 84) u87 87),Z7493,Z1105⟩,⟨Z1988,(R (R Z5337 u84 84) u87 87),Z1988,Z1988⟩,⟨Z2801,Z5986,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z239 65),(R Z4140 u78 78),Z7023,(R u65 Z239 65)⟩,⟨Z1350,Z5036,(R Z7763 u92 92),Z1350⟩,⟨(R u43 Z2210 43),(R Z5448 u86 86),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3052,(R Z6244 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R u43 Z531 43),(R Z4326 u86 86),(R Z7186 u16 16),(R u43 Z531 43)⟩,⟨Z1513,(R Z5129 u78 78),Z1513,Z1513⟩,⟨(R u109 Z2322 109),(R Z5566 u87 87),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3372,Z6586,Z3372,Z3372⟩⟩,⟨⟨(R u96 Z822 96),Z4536,(R Z7349 u16 16),(R u96 Z822 96)⟩,⟨Z1779,(R Z5234 u87 87),Z1779,Z1779⟩,⟨(R u49 Z2531 49),Z5706,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3591,Z6787,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R Z6936 u92 92),(R u1 Z45 1)⟩,⟨Z1168,(R Z4960 u86 86),Z7536,Z1168⟩,⟨Z2038,(R Z5360 u84 84),Z2038,Z2038⟩,⟨(R u120 (R u88 Z2876 88) 120),Z6032,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4190 u84 84),Z7068,(R u8 Z309 8)⟩,⟨Z1383,(R Z5065 u78 78),Z7801,Z1383⟩,⟨(R u107 Z2234 107),(R Z5480 u86 86),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3102 u92 92),Z6320,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z589,(R Z4366 u86 86),Z7246,Z589⟩,⟨(R Z1540 u32 32),(R Z5159 u78 78),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u45 Z2338 45),Z5597,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3451,Z6696,Z3451,Z3451⟩⟩,⟨⟨Z907,Z4630,(R Z7377 u16 16),Z907⟩,⟨Z1850,Z5255,Z1850,Z1850⟩,⟨(R u49 Z2588 49),Z5742,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3652,Z6830,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4060 u84 84),(R Z6961 u92 92),(R u65 Z117 65)⟩,⟨Z1305,Z4982,Z7600,Z1305⟩,⟨(R u8 Z2067 8),(R Z5396 u84 84),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u62 Z2959 62),Z6077,(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4228,(R Z7129 u92 92),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨Z1423,(R (R Z5087 u78 78) u84 84),Z1423,Z1423⟩,⟨(R u43 Z2251 43),(R Z5509 u87 87),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 (R u62 Z3171 62) 64),(R Z6410 u92 92),(R u64 (R u62 Z3171 62) 64),(R u64 (R u62 Z3171 62) 64)⟩⟩,⟨⟨(R u45 Z628 45),Z4436,(R Z7296 u16 16),(R u45 Z628 45)⟩,⟨(R u96 Z1601 96),(R Z5186 u78 78),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2457 u16 16),Z5632,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3496,Z6733,Z3496,Z3496⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4700,Z7414,(R (R Z985 u84 84) u87 87)⟩,⟨Z1885,Z5286,Z1885,Z1885⟩,⟨(R Z2653 u56 56),Z5808,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3708,Z6856,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4098,(R Z6997 u92 92),(R Z189 u72 72)⟩,⟨Z1321,Z5005,Z7706,Z1321⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5426 u86 86) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2997 u126 126),Z6154,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z485,(R Z4270 u84 84),Z7155,Z485⟩,⟨Z1477,(R (R Z5107 u78 78) u87 87),Z1477,Z1477⟩,⟨(R u45 Z2301 45),(R Z5534 u87 87),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3263,Z6506,Z3263,Z3263⟩⟩,⟨⟨(R Z697 u16 16),Z4486,(R Z7315 u16 16),(R Z697 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5211 u86 86),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2511 113),Z5673,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3559,(R Z6764 u16 16),Z3559,Z3559⟩⟩,⟨⟨Z1045,(R Z4918 u78 78),(R Z7450 u92 92),Z1045⟩,⟨Z1955,(R (R Z5315 u84 84) u86 86),Z1955,Z1955⟩,⟨(R u113 Z2713 113),Z5846,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3756,Z6893,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,Z6898,(R u1 Z9 1)⟩,⟨Z1088,Z4924,Z7456,Z1088⟩,⟨Z1964,(R (R Z5321 u84 84) u86 86),Z1964,Z1964⟩,⟨(R u113 Z2725 113),Z5867,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z194,Z4118,Z7004,Z194⟩,⟨Z1326,Z5021,(R Z7735 u92 92),Z1326⟩,⟨Z2176,(R Z5434 u86 86),Z2176,Z2176⟩,⟨(R u43 Z3018 43),(R Z6194 u92 92),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z505,(R Z4294 u84 84),Z7165,Z505⟩,⟨Z1494,(R (R Z5114 u78 78) u87 87),Z1494,Z1494⟩,⟨(R u45 Z2310 45),(R Z5541 u87 87),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),(R Z6542 u92 92),(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4502,(R Z7324 u16 16),(R Z749 u16 16)⟩,⟨Z1742,(R Z5217 u86 86),Z1742,Z1742⟩,⟨(R u113 Z2517 113),Z5681,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3569,(R Z6771 u16 16),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R Z6923 u16 16),(R u65 Z34 65)⟩,⟨(R Z1119 u24 24),(R Z4946 u84 84),(R Z7522 u92 92),(R Z1119 u24 24)⟩,⟨Z1993,(R Z5345 u84 84),Z1993,Z1993⟩,⟨(R u120 Z2815 120),Z5996,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u8 Z263 8),(R Z4156 u78 78),(R Z7043 u92 92),(R u8 Z263 8)⟩,⟨(R Z1355 u92 92),Z5046,Z7777,(R Z1355 u92 92)⟩,⟨(R u43 Z2217 43),(R Z5456 u86 86),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u64 Z3065 64),(R Z6260 u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4340 u86 86),Z7200,(R u107 Z551 107)⟩,⟨Z1518,(R Z5135 u78 78),Z1518,Z1518⟩,⟨(R u109 Z2327 109),(R Z5574 u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3395,Z6608,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4596,(R (R Z7357 u16 16) u92 92),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1789 43),Z5240,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2552 113),Z5724,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3601,Z6797,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,Z6942,(R u65 Z66 65)⟩,⟨Z1270,(R Z4967 u87 87),Z7579,Z1270⟩,⟨Z2048,(R Z5370 u84 84),Z2048,Z2048⟩,⟨(R (R u120 Z2887 120) u128 128),Z6042,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4200 u87 87),Z7078,(R (R Z349 u72 72) u87 87)⟩,⟨Z1399,(R Z5072 u78 78),Z1399,Z1399⟩,⟨(R u107 Z2240 107),(R Z5487 u86 86),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u62 (R u45 Z3115 45) 62),Z6350,(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨Z602,(R Z4378 u87 87),(R Z7255 u92 92),Z602⟩,⟨Z1584,(R Z5167 u78 78),Z1584,Z1584⟩,⟨(R (R Z2381 u78 78) u126 126),Z5605,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3458,Z6717,Z3458,Z3458⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4656,(R Z7388 u16 16),(R (R Z932 u84 84) u86 86)⟩,⟨Z1863,Z5262,Z1863,Z1863⟩,⟨(R u113 Z2605 113),Z5790,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3671,(R Z6842 u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,Z6967,(R u65 Z128 65)⟩,⟨Z1310,Z4988,Z7609,Z1310⟩,⟨(R u120 Z2081 120),(R Z5407 u84 84),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2975,Z6094,Z2975,Z2975⟩⟩,⟨⟨(R u65 Z437 65),Z4234,Z7137,(R u65 Z437 65)⟩,⟨(R Z1435 u32 32),(R (R Z5093 u78 78) u86 86),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u107 Z2272 107),(R Z5515 u87 87),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3213 64),Z6420,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4452,(R Z7301 u16 16),(R u109 Z663 109)⟩,⟨Z1610,(R Z5196 u84 84),Z1610,Z1610⟩,⟨(R Z2484 u128 128),Z5640,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3510,Z6739,Z3510,Z3510⟩⟩,⟨⟨Z993,(R (R Z4905 u78 78) u84 84),Z7420,Z993⟩,⟨Z1890,Z5293,Z1890,Z1890⟩,⟨(R u120 Z2665 120),Z5820,(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3716,Z6869,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,Z6904,(R u65 Z21 65)⟩,⟨(R Z1093 u86 86),Z4929,Z7464,(R Z1093 u86 86)⟩,⟨Z1969,(R (R Z5327 u84 84) u87 87),Z1969,Z1969⟩,⟨(R u62 Z2751 62),Z5957,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4126 u78 78) u84 84),Z7010,(R u65 Z225 65)⟩,⟨Z1333,Z5026,(R Z7739 u92 92),Z1333⟩,⟨Z2200,(R Z5438 u86 86),Z2200,Z2200⟩,⟨(R u107 Z3035 107),Z6218,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z509,(R Z4310 u84 84),(R Z7175 u16 16),Z509⟩,⟨Z1500,(R Z5119 u78 78),Z1500,Z1500⟩,⟨(R u109 Z2314 109),(R Z5556 u87 87),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3324,(R Z6556 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z773,Z4520,(R Z7328 u16 16),Z773⟩,⟨Z1756,(R Z5223 u87 87),Z1756,Z1756⟩,⟨Z2522,Z5687,Z2522,Z2522⟩,⟨Z3575,(R Z6775 u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R Z6927 u16 16),(R u1 Z38 1)⟩,⟨Z1161,(R (R Z4952 u86 86) u87 87),(R Z7527 u92 92),Z1161⟩,⟨Z2008,(R Z5351 u84 84),Z2008,Z2008⟩,⟨(R u120 Z2821 120),Z6007,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4168 u78 78),(R (R Z7058 u16 16) u92 92),(R (R Z295 u72 72) u78 78)⟩,⟨Z1360,(R (R Z5057 u78 78) u84 84),Z7783,Z1360⟩,⟨(R u107 Z2226 107),(R Z5461 u86 86),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3071 64),(R Z6284 u16 16),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4348 u86 86),(R Z7217 u92 92),(R u107 Z558 107)⟩,⟨Z1527,(R Z5141 u78 78),Z1527,Z1527⟩,⟨(R u45 Z2331 45),(R Z5585 u87 87),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3418,Z6674,Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4604,(R Z7363 u16 16),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),Z5246,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),Z5729,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,Z6802,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R Z6949 u92 92),(R u65 Z70 65)⟩,⟨Z1281,(R Z4972 u87 87),(R Z7590 u92 92),Z1281⟩,⟨(R u8 Z2053 8),(R Z5384 u84 84),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u113 Z2928 113),Z6058,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4210,Z7092,(R u8 Z354 8)⟩,⟨(R Z1410 u92 92),(R (R Z5076 u78 78) u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2244 43),(R Z5493 u86 86),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3147 109),Z6368,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4402 u87 87),Z7262,(R Z615 u92 92)⟩,⟨Z1588,(R Z5173 u78 78),Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5620,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3464,Z6722,Z3464,Z3464⟩⟩,⟨⟨Z941,Z4676,(R Z7401 u92 92),Z941⟩,⟨Z1878,Z5277,Z1878,Z1878⟩,⟨Z2626,Z5796,Z2626,Z2626⟩,⟨Z3679,Z6848,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4078,Z6983,(R u8 Z158 8)⟩,⟨Z1314,Z4995,(R Z7689 u92 92),Z1314⟩,⟨(R u120 Z2089 120),(R (R Z5418 u86 86) u87 87),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z2987,Z6120,Z2987,Z2987⟩⟩,⟨⟨Z463,(R (R Z4254 u84 84) u86 86),Z7141,Z463⟩,⟨Z1466,(R (R Z5097 u78 78) u86 86),Z1466,Z1466⟩,⟨(R u107 Z2276 107),(R Z5521 u87 87),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3237,Z6432,Z3237,Z3237⟩⟩,⟨⟨Z677,Z4468,(R Z7305 u16 16),Z677⟩,⟨(R Z1624 u87 87),(R Z5202 u84 84),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2496 49),Z5651,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3525,Z6744,Z3525,Z3525⟩⟩,⟨⟨Z1003,(R Z4909 u78 78),Z7438,Z1003⟩,⟨(R u109 Z1925 109),Z5300,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2678 u84 84),Z5829,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3724,Z6874,Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3797,Z6909,(R u65 Z25 65)⟩,⟨Z1102,Z4934,Z7481,Z1102⟩,⟨Z1982,(R (R Z5333 u84 84) u87 87),Z1982,Z1982⟩,⟨(R u120 Z2772 120),Z5972,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4134 u78 78) u87 87),Z7016,(R u65 Z232 65)⟩,⟨Z1341,Z5031,(R Z7750 u92 92),Z1341⟩,⟨Z2204,(R Z5445 u86 86),Z2204,Z2204⟩,⟨(R u107 Z3044 107),(R Z6235 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4320 u86 86),(R Z7181 u16 16),(R u43 Z519 43)⟩,⟨Z1507,(R Z5124 u78 78),Z1507,Z1507⟩,⟨(R u109 Z2319 109),(R Z5561 u87 87),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3339,Z6574,Z3339,Z3339⟩⟩,⟨⟨(R u96 Z809 96),Z4530,(R Z7344 u16 16),(R u96 Z809 96)⟩,⟨Z1775,(R Z5229 u87 87),Z1775,Z1775⟩,⟨(R u49 Z2528 49),Z5697,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3583,(R Z6783 u92 92),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,Z6932,(R u1 Z42 1)⟩,⟨Z1165,(R Z4957 u86 86),Z7533,Z1165⟩,⟨Z2020,(R Z5356 u84 84),Z2020,Z2020⟩,⟨(R u120 (R u88 Z2870 88) 120),Z6016,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R Z4180 u78 78),(R Z7064 u16 16),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1371,(R Z5061 u78 78),Z7789,Z1371⟩,⟨(R u107 Z2230 107),(R Z5475 u86 86),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3099 u128 128),(R Z6312 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4352 u86 86),Z7239,(R Z586 u16 16)⟩,⟨(R u62 Z1537 62),(R Z5147 u78 78),(R u62 Z1537 62),(R u62 Z1537 62)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z5592,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3436,Z6690,Z3436,Z3436⟩⟩,⟨⟨Z904,Z4624,(R Z7367 u16 16),Z904⟩,⟨Z1837,Z5251,Z1837,Z1837⟩,⟨Z2575,Z5735,Z2575,Z2575⟩,⟨Z3639,Z6812,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4054,Z6954,(R u1 Z100 1)⟩,⟨Z1301,(R Z4978 u87 87),Z7597,Z1301⟩,⟨Z2060,(R Z5391 u84 84),Z2060,Z2060⟩,⟨Z2942,Z6068,Z2942,Z2942⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4222,Z7103,(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1417,(R (R Z5082 u78 78) u84 84),Z1417,Z1417⟩,⟨(R u43 Z2248 43),(R Z5500 u86 86),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 (R u62 Z3162 62) 64),Z6388,(R u64 (R u62 Z3162 62) 64),(R u64 (R u62 Z3162 62) 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4422,Z7288,(R u45 Z622 45)⟩,⟨Z1592,(R Z5180 u78 78),Z1592,Z1592⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5626,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3489,Z6727,Z3489,Z3489⟩⟩,⟨⟨Z982,Z4684,Z7407,Z982⟩,⟨Z1882,Z5282,Z1882,Z1882⟩,⟨(R Z2650 u56 56),Z5802,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3684,Z6852,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z165,Z4092,(R Z6993 u92 92),Z165⟩,⟨Z1318,Z5001,(R Z7695 u92 92),Z1318⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5423 u86 86) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2994 u126 126),Z6140,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z478,(R Z4262 u84 84),Z7148,Z478⟩,⟨Z1471,(R (R Z5103 u78 78) u87 87),Z1471,Z1471⟩,⟨(R u45 Z2298 45),(R Z5529 u87 87),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3260 u128 128),Z6440,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4480,(R Z7311 u16 16),(R Z694 u16 16)⟩,⟨(R u96 (R u88 Z1665 88) 96),(R (R Z5208 u86 86) u87 87),(R u96 (R u88 Z1665 88) 96),(R u96 (R u88 Z1665 88) 96)⟩,⟨(R u113 Z2508 113),Z5660,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3540,(R Z6754 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R Z1012 u24 24),(R Z4914 u78 78),(R Z7447 u92 92),(R Z1012 u24 24)⟩,⟨Z1944,Z5311,Z1944,Z1944⟩,⟨(R u49 Z2700 49),Z5840,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3738,Z6888,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3818,(R Z6918 u16 16),(R u65 Z29 65)⟩,⟨Z1112,(R Z4939 u84 84),Z7496,Z1112⟩,⟨Z1989,(R (R Z5339 u84 84) u87 87),Z1989,Z1989⟩,⟨Z2804,(R Z5989 u92 92),Z2804,Z2804⟩⟩,⟨⟨Z247,(R Z4142 u78 78),Z7027,Z247⟩,⟨Z1351,Z5039,(R Z7764 u92 92),Z1351⟩,⟨(R u43 Z2212 43),(R Z5449 u86 86),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3056,(R Z6252 u16 16),Z3056,Z3056⟩⟩,⟨⟨(R u107 Z542 107),(R Z4328 u86 86),Z7191,(R u107 Z542 107)⟩,⟨Z1514,(R Z5130 u78 78),Z1514,Z1514⟩,⟨(R u109 Z2323 109),(R Z5567 u87 87),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3375,Z6588,Z3375,Z3375⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4542,(R Z7351 u16 16),(R (R Z825 u72 72) u78 78)⟩,⟨Z1780,Z5235,Z1780,Z1780⟩,⟨(R u49 Z2532 49),Z5718,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3593,Z6788,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,Z6937,(R u65 Z62 65)⟩,⟨(R Z1169 u24 24),(R Z4961 u86 86),Z7537,(R Z1169 u24 24)⟩,⟨Z2043,(R Z5362 u84 84),Z2043,Z2043⟩,⟨(R u120 Z2878 120),Z6034,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u8 Z310 8),(R Z4192 u84 84),Z7069,(R u8 Z310 8)⟩,⟨Z1385,(R Z5066 u78 78),Z7810,Z1385⟩,⟨(R u107 Z2236 107),(R Z5481 u86 86),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6332,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4368 u86 86),(R Z7248 u92 92),(R Z590 u16 16)⟩,⟨(R u96 Z1546 96),(R Z5162 u78 78),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5600,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3452,Z6713,Z3452,Z3452⟩⟩,⟨⟨Z908,Z4632,(R Z7378 u16 16),Z908⟩,⟨Z1853,Z5257,Z1853,Z1853⟩,⟨(R u49 Z2591 49),Z5744,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3653,Z6833,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4062 u86 86),Z6962,(R u65 Z118 65)⟩,⟨Z1306,Z4983,Z7601,Z1306⟩,⟨Z2076,(R Z5397 u84 84),Z2076,Z2076⟩,⟨Z2962,Z6084,Z2962,Z2962⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4229,(R Z7131 u92 92),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨Z1427,(R (R (R Z5088 u78 78) u86 86) u87 87),Z1427,Z1427⟩,⟨(R u43 Z2252 43),(R Z5510 u87 87),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 (R u62 Z3173 62) 64),(R Z6412 u92 92),(R u64 (R u62 Z3173 62) 64),(R u64 (R u62 Z3173 62) 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4440,(R (R Z7297 u16 16) u92 92),(R u45 Z634 45)⟩,⟨(R u96 Z1602 96),(R Z5191 u78 78),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2476,Z5633,Z2476,Z2476⟩,⟨Z3498,Z6734,Z3498,Z3498⟩⟩,⟨⟨(R Z986 u84 84),Z4706,Z7415,(R Z986 u84 84)⟩,⟨Z1886,Z5287,Z1886,Z1886⟩,⟨(R Z2654 u56 56),Z5810,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3710,Z6857,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4100,(R Z6999 u92 92),(R (R Z190 u72 72) u84 84)⟩,⟨Z1322,Z5006,Z7725,Z1322⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5428 u86 86) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2998 u126 126),Z6156,(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨Z489,(R Z4272 u84 84),Z7158,Z489⟩,⟨Z1489,(R (R Z5108 u78 78) u87 87),Z1489,Z1489⟩,⟨(R u45 Z2303 45),(R Z5535 u87 87),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6514,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z724,Z4488,(R Z7316 u16 16),Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5213 u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),Z5674,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3560,(R Z6766 u16 16),Z3560,Z3560⟩⟩,⟨⟨Z1063,(R Z4920 u78 78),(R Z7451 u92 92),Z1063⟩,⟨Z1956,(R (R Z5316 u84 84) u86 86),Z1956,Z1956⟩,⟨(R u113 Z2714 113),Z5851,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3758,Z6894,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z6899,(R u1 Z18 1)⟩,⟨(R (R Z1089 u86 86) u87 87),Z4925,Z7457,(R (R Z1089 u86 86) u87 87)⟩,⟨Z1965,(R (R Z5322 u84 84) u86 86),Z1965,Z1965⟩,⟨(R u113 Z2726 113),Z5953,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4120,Z7005,(R u1 Z200 1)⟩,⟨Z1327,Z5022,(R Z7736 u92 92),Z1327⟩,⟨Z2177,(R Z5435 u86 86),Z2177,Z2177⟩,⟨(R u107 Z3028 107),Z6198,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4296 u84 84),Z7168,(R Z506 u78 78)⟩,⟨Z1497,(R Z5115 u78 78),Z1497,Z1497⟩,⟨(R u45 Z2311 45),(R Z5552 u87 87),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3317,(R Z6550 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z750,Z4504,(R Z7325 u16 16),Z750⟩,⟨Z1752,(R Z5219 u86 86),Z1752,Z1752⟩,⟨(R u113 Z2518 113),Z5682,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3570,(R Z6772 u16 16),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z35,Z3848,(R Z6924 u16 16),Z35⟩,⟨(R Z1121 u24 24),(R Z4947 u84 84),(R Z7523 u92 92),(R Z1121 u24 24)⟩,⟨Z1994,(R Z5346 u84 84),Z1994,Z1994⟩,⟨(R u120 Z2816 120),Z5997,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z267,(R Z4160 u78 78),(R Z7053 u16 16),Z267⟩,⟨(R Z1356 u92 92),Z5048,Z7778,(R Z1356 u92 92)⟩,⟨(R u43 Z2223 43),(R Z5457 u86 86),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3067,(R Z6261 u16 16),Z3067,Z3067⟩⟩,⟨⟨(R u107 Z554 107),(R Z4342 u86 86),Z7204,(R u107 Z554 107)⟩,⟨Z1519,(R Z5137 u78 78),Z1519,Z1519⟩,⟨(R u109 Z2328 109),(R Z5576 u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3399,Z6616,Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4598,(R (R Z7358 u16 16) u92 92),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1807,Z5241,Z1807,Z1807⟩,⟨(R u113 Z2553 113),Z5725,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3610,Z6798,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,Z6943,(R u65 Z67 65)⟩,⟨Z1275,(R Z4968 u87 87),Z7586,Z1275⟩,⟨Z2049,(R Z5372 u84 84),Z2049,Z2049⟩,⟨Z2893,Z6044,Z2893,Z2893⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4202,Z7082,(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1407 u92 92),(R (R (R Z5073 u78 78) u84 84) u86 86),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2241 107),(R Z5488 u86 86),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3121 45),Z6352,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4392 u87 87),Z7257,(R Z612 u92 92)⟩,⟨Z1585,(R Z5169 u78 78),Z1585,Z1585⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5607,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3460,Z6718,Z3460,Z3460⟩⟩,⟨⟨(R Z933 u84 84),Z4664,(R Z7390 u16 16),(R Z933 u84 84)⟩,⟨Z1869,Z5263,Z1869,Z1869⟩,⟨(R u113 Z2614 113),Z5791,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3672,(R Z6843 u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,Z6968,(R u65 Z130 65)⟩,⟨Z1311,Z4990,Z7623,Z1311⟩,⟨(R u120 Z2083 120),(R Z5409 u84 84),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2976,(R Z6108 u16 16),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z440 65),Z4236,Z7138,(R u65 Z440 65)⟩,⟨(R Z1436 u32 32),(R (R Z5094 u78 78) u86 86),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u107 Z2273 107),(R Z5516 u87 87),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 Z3216 64),Z6422,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4458,(R Z7302 u16 16),(R u109 Z664 109)⟩,⟨Z1611,(R Z5197 u84 84),Z1611,Z1611⟩,⟨(R Z2485 u128 128),Z5642,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3517,Z6740,Z3517,Z3517⟩⟩,⟨⟨Z997,(R (R Z4906 u78 78) u86 86),Z7421,Z997⟩,⟨(R u45 Z1892 45),Z5295,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2666 120),Z5823,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3718,Z6870,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3774,Z6906,(R u65 Z22 65)⟩,⟨(R Z1094 u87 87),Z4930,Z7465,(R Z1094 u87 87)⟩,⟨Z1973,(R (R Z5328 u84 84) u87 87),Z1973,Z1973⟩,⟨(R u62 Z2754 62),Z5958,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4128 u78 78) u84 84),Z7012,(R u65 Z226 65)⟩,⟨Z1338,Z5028,(R Z7742 u92 92),Z1338⟩,⟨Z2201,(R Z5440 u86 86),Z2201,Z2201⟩,⟨(R u107 Z3037 107),Z6226,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4314 u86 86) u87 87),(R Z7177 u16 16),(R Z510 u78 78)⟩,⟨Z1501,(R Z5120 u78 78),Z1501,Z1501⟩,⟨(R u109 Z2315 109),(R Z5558 u87 87),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R Z6560 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z774,Z4522,(R Z7329 u16 16),Z774⟩,⟨Z1768,(R Z5224 u87 87),Z1768,Z1768⟩,⟨(R u49 Z2523 49),Z5690,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3578,(R Z6777 u16 16),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R Z6928 u16 16),(R u1 Z39 1)⟩,⟨Z1162,(R Z4953 u86 86),(R Z7529 u92 92),Z1162⟩,⟨Z2012,(R Z5352 u84 84),Z2012,Z2012⟩,⟨(R Z2839 u87 87),Z6008,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z4170 u78 78),(R Z7059 u16 16),(R (R Z296 u72 72) u86 86)⟩,⟨Z1361,(R (R Z5058 u78 78) u86 86),Z7784,Z1361⟩,⟨(R u107 Z2227 107),(R Z5463 u86 86),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3076,Z6296,Z3076,Z3076⟩⟩,⟨⟨Z559,(R Z4349 u86 86),Z7218,Z559⟩,⟨(R u62 Z1528 62),(R Z5142 u78 78),(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z5587,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3432,Z6676,Z3432,Z3432⟩⟩,⟨⟨Z883,Z4610,(R Z7364 u16 16),Z883⟩,⟨(R u107 Z1827 107),Z5247,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),Z5731,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,(R Z6808 u92 92),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3887,Z6950,(R u65 Z71 65)⟩,⟨Z1284,(R Z4973 u87 87),(R Z7592 u92 92),Z1284⟩,⟨Z2054,(R Z5385 u84 84),Z2054,Z2054⟩,⟨(R u113 Z2930 113),(R Z6062 u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4212,(R Z7097 u92 92),(R u8 Z357 8)⟩,⟨(R Z1411 u92 92),(R (R Z5077 u78 78) u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2245 43),(R Z5494 u86 86),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3150 109),Z6372,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4404 u87 87),Z7263,(R Z616 u92 92)⟩,⟨Z1589,(R Z5175 u78 78),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5622,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3465,Z6723,Z3465,Z3465⟩⟩,⟨⟨Z959,Z4681,Z7402,Z959⟩,⟨Z1879,Z5278,Z1879,Z1879⟩,⟨Z2628,Z5797,Z2628,Z2628⟩,⟨Z3680,Z6849,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4080,Z6986,(R u8 Z159 8)⟩,⟨Z1315,Z4996,(R Z7691 u92 92),Z1315⟩,⟨(R u120 Z2092 120),(R (R Z5419 u86 86) u87 87),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2988,(R Z6132 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z471,(R (R Z4256 u84 84) u86 86),Z7142,Z471⟩,⟨Z1467,(R (R Z5099 u78 78) u86 86),Z1467,Z1467⟩,⟨(R u107 Z2277 107),(R Z5524 u87 87),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3252,Z6434,Z3252,Z3252⟩⟩,⟨⟨Z688,Z4470,(R Z7307 u16 16),Z688⟩,⟨(R u96 (R u88 Z1653 88) 96),(R Z5203 u84 84),(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,⟨(R u49 Z2505 49),Z5655,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3531,Z6745,Z3531,Z3531⟩⟩,⟨⟨Z1004,(R Z4910 u78 78),Z7442,Z1004⟩,⟨(R u109 Z1930 109),Z5302,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,Z5831,Z2681,Z2681⟩,⟨Z3733,Z6879,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,Z6911,(R u65 Z26 65)⟩,⟨Z1103,Z4936,Z7484,Z1103⟩,⟨Z1984,(R (R Z5334 u84 84) u87 87),Z1984,Z1984⟩,⟨(R (R Z2785 u86 86) u126 126),Z5978,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4136 u78 78) u87 87),Z7017,(R u65 Z233 65)⟩,⟨Z1342,Z5033,(R Z7754 u92 92),Z1342⟩,⟨Z2205,(R Z5446 u86 86),Z2205,Z2205⟩,⟨(R u107 Z3045 107),(R Z6236 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4322 u86 86),(R Z7183 u16 16),(R u43 Z521 43)⟩,⟨Z1509,(R Z5126 u78 78),Z1509,Z1509⟩,⟨(R u109 Z2320 109),(R Z5563 u87 87),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3357,Z6582,Z3357,Z3357⟩⟩,⟨⟨Z810,Z4532,(R Z7345 u16 16),Z810⟩,⟨Z1776,(R Z5230 u87 87),Z1776,Z1776⟩,⟨(R u49 Z2529 49),Z5699,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3585,Z6784,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,Z6933,(R u1 Z43 1)⟩,⟨Z1166,(R Z4958 u86 86),Z7534,Z1166⟩,⟨Z2021,(R Z5357 u84 84),Z2021,Z2021⟩,⟨(R u120 Z2872 120),Z6020,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z300,(R Z4186 u78 78),(R Z7065 u16 16),Z300⟩,⟨Z1381,(R Z5062 u78 78),Z7791,Z1381⟩,⟨(R u107 Z2232 107),(R Z5476 u86 86),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6314,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4358 u86 86),Z7242,(R Z587 u16 16)⟩,⟨(R u62 Z1538 62),(R Z5157 u78 78),(R u62 Z1538 62),(R u62 Z1538 62)⟩,⟨(R u45 Z2336 45),Z5593,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3437,Z6692,Z3437,Z3437⟩⟩,⟨⟨Z905,Z4626,(R Z7368 u16 16),Z905⟩,⟨Z1841,Z5252,Z1841,Z1841⟩,⟨(R u49 Z2576 49),Z5738,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3641,Z6813,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4056,Z6956,(R u65 Z115 65)⟩,⟨Z1302,Z4979,Z7598,Z1302⟩,⟨(R u8 Z2062 8),(R Z5392 u84 84),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2946,Z6072,Z2946,Z2946⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4224,Z7125,(R (R u8 Z375 8) u16 16)⟩,⟨Z1421,(R (R Z5083 u78 78) u84 84),Z1421,Z1421⟩,⟨(R u43 Z2249 43),(R Z5502 u86 86),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u62 Z3167 62),Z6392,(R u62 Z3167 62),(R u62 Z3167 62)⟩⟩,⟨⟨(R u45 Z625 45),Z4426,(R Z7293 u16 16),(R u45 Z625 45)⟩,⟨(R Z1594 u32 32),(R Z5182 u78 78),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨Z2435,Z5629,Z2435,Z2435⟩,⟨Z3491,Z6728,Z3491,Z3491⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4692,Z7412,(R (R Z983 u84 84) u87 87)⟩,⟨Z1883,Z5284,Z1883,Z1883⟩,⟨(R Z2651 u56 56),Z5804,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3688,Z6853,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z176,Z4094,(R Z6995 u92 92),Z176⟩,⟨Z1319,Z5003,Z7697,Z1319⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5424 u86 86) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2995 u126 126),Z6148,(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨Z483,(R Z4266 u84 84),Z7150,Z483⟩,⟨Z1472,(R (R Z5104 u78 78) u87 87),Z1472,Z1472⟩,⟨(R u45 Z2299 45),(R Z5531 u87 87),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3261 u128 128),Z6442,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4482,(R Z7312 u16 16),(R Z695 u16 16)⟩,⟨(R (R u96 (R Z1674 u92 92) 96) u128 128),(R Z5209 u86 86),(R (R u96 (R Z1674 u92 92) 96) u128 128),(R (R u96 (R Z1674 u92 92) 96) u128 128)⟩,⟨(R u113 Z2509 113),Z5662,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3553,Z6755,Z3553,Z3553⟩⟩,⟨⟨Z1042,(R Z4915 u78 78),(R Z7448 u92 92),Z1042⟩,⟨Z1949,(R (R (R Z5313 u84 84) u86 86) u87 87),Z1949,Z1949⟩,⟨(R u113 Z2708 113),Z5842,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3739,(R Z6891 u92 92),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R Z6919 u16 16),(R u65 Z30 65)⟩,⟨Z1113,(R Z4940 u84 84),(R Z7512 u92 92),Z1113⟩,⟨Z1990,(R Z5340 u84 84),Z1990,Z1990⟩,⟨Z2807,(R Z5990 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u8 Z258 8),(R Z4144 u78 78),Z7029,(R u8 Z258 8)⟩,⟨Z1352,Z5041,Z7772,Z1352⟩,⟨(R u43 Z2213 43),(R Z5451 u86 86),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u64 Z3059 64),(R (R Z6254 u16 16) u92 92),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4334 u86 86),(R Z7192 u92 92),(R u107 Z545 107)⟩,⟨Z1515,(R Z5131 u78 78),Z1515,Z1515⟩,⟨(R u109 Z2324 109),(R Z5569 u87 87),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3392,Z6592,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4544,(R (R Z7353 u16 16) u92 92),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1781,Z5236,Z1781,Z1781⟩,⟨(R u113 Z2549 113),Z5719,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3594,Z6789,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,Z6938,(R u65 Z63 65)⟩,⟨(R Z1173 u24 24),(R Z4963 u86 86),Z7557,(R Z1173 u24 24)⟩,⟨Z2044,(R Z5364 u84 84),Z2044,Z2044⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z6037 u16 16),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z320,(R Z4194 u86 86),(R Z7072 u92 92),Z320⟩,⟨Z1386,(R Z5067 u78 78),Z7813,Z1386⟩,⟨(R u107 Z2237 107),(R Z5482 u86 86),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6334,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4370 u87 87),(R Z7249 u92 92),(R Z591 u16 16)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u126 126),(R Z5164 u78 78),(R (R (R Z1570 u78 78) u86 86) u126 126),(R (R (R Z1570 u78 78) u86 86) u126 126)⟩,⟨(R u109 Z2356 109),Z5601,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3454,Z6714,Z3454,Z3454⟩⟩,⟨⟨Z929,Z4640,(R Z7379 u16 16),Z929⟩,⟨Z1858,Z5259,Z1858,Z1858⟩,⟨(R u113 Z2602 113),Z5746,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3654,(R Z6839 u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4064 u86 86),Z6963,(R u65 Z125 65)⟩,⟨Z1307,Z4984,Z7602,Z1307⟩,⟨Z2077,(R Z5402 u84 84),Z2077,Z2077⟩,⟨(R u62 Z2963 62),Z6086,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u1 Z414 1),Z4230,(R Z7132 u92 92),(R u1 Z414 1)⟩,⟨Z1428,(R (R Z5089 u78 78) u86 86),Z1428,Z1428⟩,⟨(R u107 Z2269 107),(R Z5512 u87 87),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u62 Z3176 62),Z6414,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u109 Z657 109),Z4444,(R Z7298 u16 16),(R u109 Z657 109)⟩,⟨(R u96 Z1604 96),(R (R Z5193 u84 84) u86 86),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2479,Z5635,Z2479,Z2479⟩,⟨Z3500,Z6735,Z3500,Z3500⟩⟩,⟨⟨(R Z988 u87 87),Z4708,Z7417,(R Z988 u87 87)⟩,⟨Z1887,Z5289,Z1887,Z1887⟩,⟨(R u120 Z2659 120),Z5815,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3712,Z6859,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4102,Z7001,(R Z191 u84 84)⟩,⟨Z1323,Z5007,Z7728,Z1323⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5430 u86 86) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2999,Z6161,Z2999,Z2999⟩⟩,⟨⟨Z499,(R Z4280 u84 84),Z7159,Z499⟩,⟨Z1490,(R (R Z5109 u78 78) u87 87),Z1490,Z1490⟩,⟨(R u45 Z2305 45),(R Z5536 u87 87),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6518,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4490,(R Z7321 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5214 u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),Z5675,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3561,(R Z6768 u16 16),Z3561,Z3561⟩⟩,⟨⟨Z1065,(R Z4921 u84 84),Z7453,Z1065⟩,⟨Z1959,(R (R Z5318 u84 84) u86 86),Z1959,Z1959⟩,⟨(R u113 Z2718 113),Z5854,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3759,Z6895,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40289 ok40289)
