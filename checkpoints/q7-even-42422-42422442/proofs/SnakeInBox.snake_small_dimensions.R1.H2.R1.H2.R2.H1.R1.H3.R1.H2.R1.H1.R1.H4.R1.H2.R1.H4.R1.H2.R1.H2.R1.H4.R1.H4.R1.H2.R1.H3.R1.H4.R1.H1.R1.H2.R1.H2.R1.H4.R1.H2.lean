import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s19232 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371729699350954491928) (lf 57349) (lf 57349)) (node (lf 8781442908838841073806) (lf 1080980466318344268) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 1098992669696852010) (lf 1744981) (lf 1744981)) (lf 8121032761)) (node (node (lf 7748434236364146507923) (lf 900806794946347038) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 134156257165407) (lf 8120639543) (lf 8120639543)) (node (lf 6510321749) (lf 1099005865581412420) (lf 6510321749) (lf 6510321749)) (lf 3473695)) (node (node (lf 158333969612824) (lf 1008911876090232876) (lf 158333969612824) (lf 158333969612824)) (node (lf 140200686117051) (lf 6567779561946705330196) (lf 140200686117051) (lf 140200686117051)) (lf 15638257831) (lf 3490139)) (node (node (lf 6789194545579406164104) (lf 8855301946572114755638) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135164195684672269221896) (lf 7231952429390097743908) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9372026984762366017742) (lf 107214598504502))) (node (node (node (lf 11208302727) (lf 1080947480969445400) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607919) (lf 9371954912317672259668) (lf 132504104607919) (lf 132504104607919)) (node (lf 1777875) (lf 8707709976285125509168) (lf 1777875) (lf 1777875)) (lf 140204310388927)) (node (node (lf 10671546515) (lf 92367030157352) (lf 10671546515) (lf 10671546515)) (node (lf 106115288604825) (lf 6494001586253917896712) (lf 106115288604825) (lf 106115288604825)) (lf 1843297) (lf 3211569)) (node (node (lf 1368103) (lf 113257751363628) (lf 1368103) (lf 1368103)) (node (lf 9371810785588751548590) (lf 7010564470111323176980) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 128108474212521) (lf 3408249)) (node (node (lf 33538124898341) (lf 8265042167208377647162) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302231115) (lf 8707800041680603316260) (lf 5302231115) (lf 5302231115)) (lf 7584194665) (lf 1008916280780783688))) (node (node (node (lf 11342651529) (lf 7379454321087469649950) (lf 11342651529) (lf 11342651529)) (node (lf 3825623061) (lf 950360687451242532) (lf 3825623061) (lf 3825623061)) (node (lf 6510288981) (lf 8707718984583891894322) (lf 6510288981) (lf 6510288981)) (lf 991345)) (node (node (lf 972861642219094152) (lf 8855337967672552390696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 138001528610987) (lf 8560136001704948105224) (lf 138001528610987) (lf 138001528610987)) (lf 1990887) (lf 3522875)) (node (node (lf 31339370061863) (lf 837765196256067630) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115557171377) (lf 6494001601647080685604) (lf 106115557171377) (lf 106115557171377)) (lf 15906726059) (lf 83570937323544)) (node (node (lf 61026184060943) (lf 8265042170506912530496) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125297862) (lf 7674692302657953431590) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507057660081) (lf 1080987068958376032))) (node (node (node (lf 13892968591) (lf 7379517371482252951582) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 1044957720908464176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680011) (lf 8707718990081450033212) (lf 680011) (lf 680011)) (lf 3211529)) (node (node (lf 1810581) (lf 900819985864507436) (lf 1810581) (lf 1810581)) (node (lf 1564735) (lf 6936741461720796839950) (lf 1564735) (lf 1564735)) (lf 16443580645) (lf 3457359)) (node (node (lf 97318121824421) (lf 8265096203806836424750) (lf 97318121824421) (lf 97318121824421)) (node (lf 125358554259650) (lf 6567833613938326896676) (lf 125358554259650) (lf 125358554259650)) (lf 62129856700463) (lf 113262784528428)) (node (node (lf 105015240155303) (lf 1008911877701107776) (lf 105015240155303) (lf 105015240155303)) (node (lf 123709085573321) (lf 8560090984400371990570) (lf 123709085573321) (lf 123709085573321)) (lf 134706416615636) (lf 8264898033328603856920)))) (node (node (node (node (lf 1335443) (lf 8855256894083166552088) (lf 1335443) (lf 1335443)) (node (lf 35737416622125) (lf 1144037459110920268) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544182333624451366932) (lf 6936777509209513541680) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1040507)) (node (node (lf 5704425477) (lf 8855364983772758523934) (lf 5704425477) (lf 5704425477)) (node (lf 66524279136297) (lf 7010402333927667777544) (lf 66524279136297) (lf 66524279136297)) (node (lf 761933) (lf 1099009166800699500) (lf 761933) (lf 761933)) (lf 3195173)) (node (node (lf 352291) (lf 927851479636181036) (lf 352291) (lf 352291)) (node (lf 106115691307167) (lf 8707601874500905631764) (lf 106115691307167) (lf 106115691307167)) (lf 15503777959) (lf 3178857)) (node (node (lf 8560118009301034107016) (lf 1080963973643862070) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147913) (lf 8781478931584518651940) (lf 128106595147913) (lf 128106595147913)) (lf 9372026984762097385646) (lf 1080971125435793466))) (node (node (node (lf 13356032135) (lf 8855364980474223640600) (lf 13356032135) (lf 13356032135)) (node (lf 16174686377) (lf 1080987063925211232) (lf 16174686377) (lf 16174686377)) (node (lf 1777815) (lf 1098982774494707760) (lf 1777815) (lf 1777815)) (lf 1148553160883421374)) (node (node (lf 12282159239) (lf 8855220874082240544808) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 6789167505832317108232) (lf 1531963) (lf 1531963)) (lf 123709958095064) (lf 3375413)) (node (node (lf 96218610196615) (lf 116556286296108) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362592305) (lf 7010591491709087449108) (lf 4362592305) (lf 4362592305)) (lf 8855486620552901755048) (lf 3219847)) (node (node (lf 59926672416805) (lf 102262635069498) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947140) (lf 1099008062457217060) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584161873) (lf 131954482479180))) (node (node (node (lf 2885804043) (lf 819741997224263710) (lf 2885804043) (lf 2885804043)) (node (lf 4094107685) (lf 1062972118612672548) (lf 4094107685) (lf 4094107685)) (node (lf 8120967257) (lf 1099008063396741170) (lf 8120967257) (lf 8120967257)) (lf 925761)) (node (node (lf 3959676955) (lf 8855364989270316662824) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150619963546) (lf 8560172030501967134728) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1925283) (lf 3195205)) (node (node (lf 57728185999399) (lf 864786794020339758) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115624304816) (lf 8560036937906308562980) (lf 106115624304816) (lf 106115624304816)) (lf 16846250155) (lf 107212987891742)) (node (node (lf 34637770743823) (lf 1008911876090331200) (lf 34637770743823) (lf 34637770743823)) (node (lf 1712209) (lf 7674701309857208188966) (lf 1712209) (lf 1712209)) (lf 1085498367919390896) (lf 131954482544752))) (node (node (node (lf 1712271) (lf 8264961087021922041886) (lf 1712271) (lf 1712271)) (node (lf 105015777091751) (lf 1004407182454145074) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810635) (lf 8781532987974186729532) (lf 1810635) (lf 1810635)) (lf 3326217)) (node (node (lf 1302559) (lf 1008906378532012076) (lf 1302559) (lf 1302559)) (node (lf 34638576148511) (lf 6936804512115580141582) (lf 34638576148511) (lf 34638576148511)) (lf 15906676933) (lf 3375445)) (node (node (lf 97318121824393) (lf 1008901982096457774) (lf 97318121824393) (lf 97318121824393)) (node (lf 15503843527) (lf 7674638258362913259556) (lf 15503843527) (lf 15503843527)) (lf 110621361578709332299202606) (lf 10939727916)) (node (node (lf 131403519221903) (lf 1144019866925072448) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206735) (lf 8707691958588081111082) (lf 15101206735) (lf 15101206735)) (lf 8121147447) (lf 837753097467297816)))) (node (node (node (node (lf 4630585349) (lf 837753101628162072) (lf 4630585349) (lf 4630585349)) (node (lf 35737416605737) (lf 8855392031758801862734) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406036) (lf 7231952435987167510576) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114816747)) (node (node (lf 116558434312338) (lf 8855446048566051340318) (lf 116558434312338) (lf 116558434312338)) (node (lf 8120705081) (lf 8707529810309797806088) (lf 8120705081) (lf 8120705081)) (lf 794719) (lf 3211559)) (node (node (lf 1466531) (lf 1144024264971190316) (lf 1466531) (lf 1466531)) (node (lf 140200551866551) (lf 6567806583544469602324) (lf 140200551866551) (lf 140200551866551)) (lf 62129453998121) (lf 3162479)) (node (node (lf 102266259726498) (lf 8855392018564662329398) (lf 102266259726498) (lf 102266259726498)) (node (lf 128107668906121) (lf 7674692301558441803812) (lf 128107668906121) (lf 128107668906121)) (lf 7584211053) (lf 927848738507571264))) (node (node (node (lf 9740061028098481635332) (lf 954846691940007960) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 133602945163411) (lf 765690007548936206) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827015) (lf 1099008063262523440) (lf 1827015) (lf 1827015)) (lf 1040481)) (node (node (lf 3825410069) (lf 819747499211669544) (lf 3825410069) (lf 3825410069)) (node (lf 105016045559987) (lf 6936768480020026228744) (lf 105016045559987) (lf 105016045559987)) (lf 876647) (lf 3408183)) (node (node (lf 8486285992611741450374) (lf 1144037459110920236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 532541) (lf 7674692292762348781588) (lf 532541) (lf 532541)) (lf 1925227) (lf 3506557)) (node (node (lf 26941189349415) (lf 954865383637680186) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 6789194543922755797030) (lf 1695823) (lf 1695823)) (lf 132507192107241) (lf 1080977173353726030))) (node (node (node (lf 9961448981879698046982) (lf 927828389891768350) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1387141674337452068) (lf 1004403883113906214) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 15101272277) (lf 1098982775031578680) (lf 15101272277) (lf 15101272277)) (lf 8120967233)) (node (node (lf 1532059) (lf 1008898683561574440) (lf 1532059) (lf 1532059)) (node (lf 35738222026797) (lf 6789140487533087719438) (lf 35738222026797) (lf 35738222026797)) (lf 8929278100447367282850) (lf 3408201)) (node (node (lf 57727649128485) (lf 900815591039369262) (lf 57727649128485) (lf 57727649128485)) (node (lf 1614019) (lf 6567806592340562624548) (lf 1614019) (lf 1614019)) (lf 62129722466349) (lf 927848736896958504)) (node (node (lf 61027123585063) (lf 8265069192104676802624) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750412361) (lf 6567833617236861780010) (lf 53331750412361) (lf 53331750412361)) (lf 16846332147) (lf 7379409281792660979736))) (node (node (node (lf 1712265) (lf 8855274911780210950174) (lf 1712265) (lf 1712265)) (node (lf 9076653869361651925158) (lf 1044957721445335096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728715) (lf 1098992670904811580) (lf 1728715) (lf 1728715)) (lf 3326223)) (node (node (lf 999903581552459926) (lf 102259682132012) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705567) (lf 8560136005003482988558) (lf 69823216705567) (lf 69823216705567)) (lf 15369543845) (lf 3490133)) (node (node (lf 128104447402121) (lf 1144009971320422446) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 6789203550022498926628) (lf 57729259987013) (lf 57729259987013)) (lf 140203907735783) (lf 1008901984982138926)) (node (node (lf 105015105904783) (lf 954873080219074632) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948553) (lf 7674692304856976687146) (lf 16174948553) (lf 16174948553)) (lf 17114783987) (lf 954846689523761176)))) (node (node (node (node (lf 2617319431) (lf 864774699392434200) (lf 2617319431) (lf 2617319431)) (node (lf 11216124835161333678120) (lf 1080977168320561230) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 974931) (lf 7010609521500759752752) (lf 974931) (lf 974931)) (lf 1711434935858593852)) (node (node (lf 10268893331) (lf 9372026940224896368670) (lf 10268893331) (lf 10268893331)) (node (lf 66524279021593) (lf 6936714436824497684488) (lf 66524279021593) (lf 66524279021593)) (lf 1843423) (lf 3162411)) (node (node (lf 125355601207458) (lf 8053686316) (lf 125355601207458) (lf 125355601207458)) (node (lf 105015642808479) (lf 1098971777499217940) (lf 105015642808479) (lf 105015642808479)) (lf 108807751488355205353373736) (lf 3342703)) (node (node (lf 1053944579064422562) (lf 9371954895824997842998) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8560262138234951729288) (lf 1098981674177757220) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856913457) (lf 1080971125838446656))) (node (node (node (lf 9740205152083657170948) (lf 1080947481506611224) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1089973376418857106) (lf 1004392886789505044) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1630359) (lf 8707691962986127622194) (lf 1630359) (lf 1630359)) (lf 8523817025)) (node (node (lf 101715094462613) (lf 864783495485456424) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001394393267) (lf 6936804508817045258248) (lf 138001394393267) (lf 138001394393267)) (lf 1990885) (lf 3391803)) (node (node (lf 26940786663461) (lf 8264961095818015064110) (lf 26940786663461) (lf 26940786663461)) (node (lf 532529) (lf 8707800032884510294036) (lf 532529) (lf 532529)) (lf 7449960491) (lf 927848735823216664)) (node (node (lf 34637904994343) (lf 1080966173204283450) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644900102929432590) (lf 1098976176753754150) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192074417) (lf 1008922877850550356))) (node (node (node (lf 11745222791) (lf 86869472018462) (lf 11745222791) (lf 11745222791)) (node (lf 34638307680295) (lf 134154579951658) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272217) (lf 8707800052675719594040) (lf 15101272217) (lf 15101272217)) (lf 3252619)) (node (node (lf 1269909) (lf 1144006672785539112) (lf 1269909) (lf 1269909)) (node (lf 4362575917) (lf 1098968478561632270) (lf 4362575917) (lf 4362575917)) (lf 7315693637) (lf 3457357)) (node (node (lf 31339370061833) (lf 1144009971320061998) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681079912863791333380) (lf 7674611236765148987428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16108069098) (lf 107213658980392)) (node (node (lf 97318524510375) (lf 8855392024062220468288) (lf 97318524510375) (lf 97318524510375)) (node (lf 62128917192781) (lf 7674638261661448142890) (lf 62128917192781) (lf 62128917192781)) (lf 9224480056519836713138) (lf 711652312061558808))) (node (node (node (lf 10403094675) (lf 8855301933377975222302) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 1062965523153518652) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 1099008064067829820) (lf 1663131) (lf 1663131)) (lf 3473689)) (node (node (lf 4362330137) (lf 900825483422728236) (lf 4362330137) (lf 4362330137)) (node (lf 96114251527134608856825886) (lf 8707908115977032499214) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 7449927719) (lf 3473751)) (node (node (lf 101716168319113) (lf 7822257256844736544822) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535120437257) (lf 8707664933691781955620) (lf 44535120437257) (lf 44535120437257)) (lf 132507191861423) (lf 1008906383028650038)) (node (node (lf 131404458746023) (lf 1080973869785677896) (lf 131404458746023) (lf 131404458746023)) (node (lf 1745107) (lf 1098981674580410410) (lf 1745107) (lf 1745107)) (lf 16577781943) (lf 1143997876691894296))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7084369463003828371480) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715651726) (lf 116556286296140) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544200349672429731908) (lf 8707908131370195288106) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 8120901689)) (node (node (lf 1220629) (lf 1008893184392658974) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 6272532570977943535624) (lf 35737953558553) (lf 35737953558553)) (node (lf 794717) (lf 1099008064604700740) (lf 794717) (lf 794717)) (lf 3490079)) (node (node (lf 158336117375000) (lf 1080969471201902636) (lf 158336117375000) (lf 158336117375000)) (node (lf 106115691372719) (lf 6789140490831622602772) (lf 106115691372719) (lf 106115691372719)) (lf 16577847527) (lf 3318163)) (node (node (lf 8560118009301034123428) (lf 864791192066850870) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877768) (lf 7674674287159932289060) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9372026984762366017710) (lf 927848738104918074))) (node (node (node (lf 11208351879) (lf 83570937397272) (lf 11208351879) (lf 11208351879)) (node (lf 16174686383) (lf 1080980466855444564) (lf 16174686383) (lf 16174686383)) (node (lf 1827033) (lf 8781496952580097933360) (lf 1827033) (lf 1827033)) (lf 1148555360443678942)) (node (node (lf 12282159251) (lf 7084333443002902364200) (lf 12282159251) (lf 12282159251)) (node (lf 105565532897448) (lf 6936723444023752441864) (lf 105565532897448) (lf 105565532897448)) (lf 794705) (lf 3244337)) (node (node (lf 30239724216359) (lf 1144027563506122796) (lf 30239724216359) (lf 30239724216359)) (node (lf 1581121) (lf 7674647256766074994708) (lf 1581121) (lf 1581121)) (lf 132506789159081) (lf 3449251)) (node (node (lf 59926403964965) (lf 8855337977568157040698) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772278987) (lf 1098992669294198820) (lf 15772278987) (lf 15772278987)) (lf 62129722695761) (lf 1080973874818842696))) (node (node (node (lf 13490135177) (lf 8264898036627138740254) (lf 13490135177) (lf 13490135177)) (node (lf 4094058533) (lf 1004403882979688484) (lf 4094058533) (lf 4094058533)) (node (lf 5973385289) (lf 1098982774628925490) (lf 5973385289) (lf 5973385289)) (lf 991329)) (node (node (lf 972878684850667668) (lf 900812292504485928) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 7010609527555859234970) (lf 8707709954294892953608) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1892547) (lf 3162431)) (node (node (lf 26940786663433) (lf 9371783754641110941742) (lf 26940786663433) (lf 26940786663433)) (node (lf 869299194305118384) (lf 6789149506826970382372) (lf 869299194305118384) (lf 869299194305118384)) (lf 16846282987) (lf 107212585238552)) (node (node (lf 34637770743847) (lf 8855337980866691924032) (lf 34637770743847) (lf 34637770743847)) (node (lf 8191291231262545068174) (lf 8560136018197622521894) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132506789224625) (lf 123156242038880))) (node (node (node (lf 927837191354310790) (lf 819741998700740638) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 105015777091763) (lf 1062972119417978928) (lf 105015777091763) (lf 105015777091763)) (node (lf 679963) (lf 8781505966376422457404) (lf 679963) (lf 679963)) (lf 3227913)) (node (node (lf 14832607381) (lf 100060658843692) (lf 14832607381) (lf 14832607381)) (node (lf 35738356244535) (lf 8707628892800135020558) (lf 35738356244535) (lf 35738356244535)) (lf 15638241477) (lf 3539279)) (node (node (lf 101716168335525) (lf 954858786567913518) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302198343) (lf 6789194542823244169252) (lf 5302198343) (lf 5302198343)) (lf 110621361578709332567834670) (lf 123156241842220)) (node (node (lf 97318524477583) (lf 9371954901322555981888) (lf 97318524477583) (lf 97318524477583)) (node (lf 132505178595529) (lf 8707664936990316838954) (lf 132505178595529) (lf 132505178595529)) (lf 134706416615636) (lf 8855193843688383250456)))) (node (node (node (node (lf 1597587) (lf 819738703118647320) (lf 1597587) (lf 1597587)) (node (lf 62125695688749) (lf 131949449314380) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704470204565) (lf 8707664940288851722288) (lf 134704470204565) (lf 134704470204565)) (lf 1007675)) (node (node (lf 10268876947) (lf 8265096195010743402526) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136281) (lf 6051198663690790535176) (lf 66524279136281) (lf 66524279136281)) (lf 15101305045) (lf 3227941)) (node (node (lf 1351843) (lf 954873077803057196) (lf 1351843) (lf 1351843)) (node (lf 140200686117039) (lf 1098968478964285460) (lf 140200686117039) (lf 140200686117039)) (lf 1908841) (lf 3228009)) (node (node (lf 32438747504683) (lf 100063611813942) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107132035269) (lf 1098979475154468900) (lf 128107132035269) (lf 128107132035269)) (lf 9372022478413690945710) (lf 107214866939962))) (node (node (node (lf 7305658333200028598407) (lf 927825094175735832) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16174817457) (lf 9372026976508780085344) (lf 16174817457) (lf 16174817457)) (node (lf 1728711) (lf 8560172052492199690288) (lf 1728711) (lf 1728711)) (lf 9408965512754617893054)) (node (node (lf 6715326495144419672198) (lf 783718702192640040) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576115755) (lf 6936741458422261956616) (lf 34638576115755) (lf 34638576115755)) (lf 123709958095056) (lf 3424565)) (node (node (lf 127005875314855) (lf 1144030862041055276) (lf 127005875314855) (lf 127005875314855)) (node (lf 532543) (lf 7674674278363839266836) (lf 532543) (lf 532543)) (lf 1049465172316979368) (lf 3375485)) (node (node (lf 59927477755949) (lf 927843785873408058) (lf 59927477755949) (lf 59927477755949)) (node (lf 12249052440094493458500) (lf 6494019617145101828134) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 7584161841) (lf 13087211596))) (node (node (node (lf 5033287691) (lf 864777994169057310) (lf 5033287691) (lf 5033287691)) (node (lf 4094107669) (lf 134154579902500) (lf 4094107669) (lf 4094107669)) (node (lf 8120901705) (lf 8560136028093227171896) (lf 8120901705) (lf 8120901705)) (lf 794689)) (node (node (lf 3959644179) (lf 927833890268758056) (lf 3959644179) (lf 3959644179)) (node (lf 9224218816401005428890) (lf 1098959682468478990) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1990851) (lf 3227973)) (node (node (lf 57727112241161) (lf 7600959373956556062766) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115624272048) (lf 8707610890496253411364) (lf 106115624272048) (lf 106115624272048)) (lf 15772246187) (lf 783718705078321192)) (node (node (lf 61027123585067) (lf 1080969471202000960) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535523156041) (lf 8560145025396877279270) (lf 44535523156041) (lf 44535523156041)) (lf 1085498367650955440) (lf 139651063988344))) (node (node (node (lf 11879440521) (lf 8855256897381701435422) (lf 11879440521) (lf 11879440521)) (node (lf 101717107859607) (lf 134152364646450) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 8560226102284798001212) (lf 2056413) (lf 2056413)) (lf 3162383)) (node (node (lf 4228112399) (lf 1080963973643681836) (lf 4228112399) (lf 4228112399)) (node (lf 69823216705591) (lf 1098979473678073870) (lf 69823216705591) (lf 69823216705591)) (lf 15906676901) (lf 3391829)) (node (node (lf 128104984289447) (lf 9371954891426951331886) (lf 128104984289447) (lf 128104984289447)) (node (lf 13893165191) (lf 8560081973902582349860) (lf 13893165191) (lf 13893165191)) (lf 140203907735787) (lf 13087211564)) (node (node (lf 105015105904807) (lf 1080973869248512072) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948559) (lf 1098979475557122090) (lf 16174948559) (lf 16174948559)) (lf 7986896951) (lf 864774695634173976)))) (node (node (node (node (lf 2483200005) (lf 864774696439644184) (lf 2483200005) (lf 2483200005)) (node (lf 62125695672361) (lf 954876378753957966) (lf 62125695672361) (lf 62125695672361)) (node (lf 9003002017000365523092) (lf 8560118009296671146032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114816699)) (node (node (lf 2080579607) (lf 1008893186003435550) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 6125057697579801018376) (lf 3825541145) (lf 3825541145)) (lf 778319) (lf 3227943)) (node (node (lf 3020234789) (lf 113254932774956) (lf 3020234789) (lf 3020234789)) (node (lf 105015911243935) (lf 6789167512429386874900) (lf 105015911243935) (lf 105015911243935)) (lf 66527500509225) (lf 3244399)) (node (node (lf 1053944579064422562) (lf 954863184614424630) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8560262142083443769540) (lf 8560136017098110894116) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129856946257) (lf 954870336271843392))) (node (node (node (lf 9740205143286557491204) (lf 8855446045267516456984) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 837769598262853778) (lf 792711605313208334) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2023647) (lf 1099009162774167600) (lf 2023647) (lf 2023647)) (lf 1040449)) (node (node (lf 3825410057) (lf 8264979106917989695528) (lf 3825410057) (lf 3825410057)) (node (lf 105016045559979) (lf 7010555456314998652936) (lf 105016045559979) (lf 105016045559979)) (lf 106994141370981130044981282) (lf 3424567)) (node (node (lf 8486322021408760414342) (lf 131949449314348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4362543153) (lf 8707709960891962720276) (lf 4362543153) (lf 4362543153)) (lf 7449976939) (lf 3539325)) (node (node (lf 34637904994347) (lf 8855446063959214129210) (lf 34637904994347) (lf 34637904994347)) (node (lf 61028331806735) (lf 6936768496512700645414) (lf 61028331806735) (lf 61028331806735)) (lf 132507192107217) (lf 113262784872526))) (node (node (node (lf 9961593105863866925062) (lf 954849988058644510) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1387141674337452052) (lf 950362886608748582) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 14564368585) (lf 8560172056890246201400) (lf 14564368585) (lf 14564368585)) (lf 7584096321)) (node (node (lf 10671579283) (lf 9371954888128416448552) (lf 10671579283) (lf 10671579283)) (node (lf 4094124077) (lf 6936714440123032567822) (lf 4094124077) (lf 4094124077)) (lf 7315726437) (lf 3457353)) (node (node (lf 31338833158153) (lf 1008901980485681198) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 6789167521225479897124) (lf 1630403) (lf 1630403)) (lf 7315497005) (lf 1008913530189774888)) (node (node (lf 61026049777679) (lf 8855365002464456196160) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843434569) (lf 6789194546121779052586) (lf 62127843434569) (lf 62127843434569)) (lf 16443662515) (lf 711652309108768792))) (node (node (node (lf 1712305) (lf 837756400163045406) (lf 1712305) (lf 1712305)) (node (lf 9076653869361651925142) (lf 134154580066360) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056403) (lf 8707908141265799938108) (lf 2056403) (lf 2056403)) (lf 3375385)) (node (node (lf 999903581552459918) (lf 1008908577555300396) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 34638307647519) (lf 8707709957593427836942) (lf 34638307647519) (lf 34638307647519)) (lf 9003074085041038983332) (lf 3539285)) (node (node (lf 101716705222821) (lf 7379535399074901999670) (lf 101716705222821) (lf 101716705222821)) (node (lf 40136939708425) (lf 6936777502612443775012) (lf 40136939708425) (lf 40136939708425)) (lf 132507192058063) (lf 1008913530592428078)) (node (node (lf 131404458746027) (lf 8855446071655795523656) (lf 131404458746027) (lf 131404458746027)) (node (lf 16175079633) (lf 8560136020396645777450) (lf 16175079633) (lf 16175079633)) (lf 16577880247) (lf 1008889885857513496)))) (node (node (node (node (lf 2617368583) (lf 8855337958876459368472) (lf 2617368583) (lf 2617368583)) (node (lf 11216124835161333661736) (lf 9372026966613175435342) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 974919) (lf 7231970450385677025328) (lf 974919) (lf 974919)) (lf 2089087)) (node (node (lf 10671562903) (lf 1144001175227400222) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719529) (lf 8560027915313891016712) (lf 106115288719529) (lf 106115288719529)) (lf 1827023) (lf 3309867)) (node (node (lf 125355601207458) (lf 954876376337989676) (lf 125355601207458) (lf 125355601207458)) (node (lf 140200551833775) (lf 6936768486617095995412) (lf 140200551833775) (lf 140200551833775)) (lf 128108608430249) (lf 3482023)) (node (node (lf 26941055131685) (lf 1080963974181027894) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769480) (lf 8707718976887310499876) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7584211025) (lf 105564055994432))) (node (node (node (lf 10268778631) (lf 9372026936926361485336) (lf 10268778631) (lf 10268778631)) (node (lf 8929061901273685835922) (lf 1004393987374891044) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2023575) (lf 1098979476093993010) (lf 2023575) (lf 2023575)) (lf 8523751521)) (node (node (lf 101715094446217) (lf 9371810772940340330536) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001394393259) (lf 8707691939896383438856) (lf 138001394393259) (lf 138001394393259)) (lf 1876163) (lf 3440955)) (node (node (lf 31338833174565) (lf 819750797746552878) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691421881) (lf 1098992668220456980) (lf 106115691421881) (lf 106115691421881)) (lf 16040960235) (lf 1008913529116033048)) (node (node (lf 26941189316623) (lf 9372026955618059157562) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364644899552838074382) (lf 6936804525309719674918) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507191877809) (lf 1080980471888609364))) (node (node (node (lf 13892706439) (lf 1144001175226777630) (lf 13892706439) (lf 13892706439)) (node (lf 93694038668630720082395158) (lf 1004403883784994864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564270233) (lf 1098992670636376120) (lf 14564270233) (lf 14564270233)) (lf 3293443)) (node (node (lf 12684845205) (lf 1008901980485435436) (lf 12684845205) (lf 12684845205)) (node (lf 499757) (lf 6936723447322287325198) (lf 499757) (lf 499757)) (lf 7315693605) (lf 3359055)) (node (node (lf 57728186064937) (lf 8265069182209072152622) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115941660810297348) (lf 8560054952304818077732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906717924) (lf 105564055535660)) (node (node (lf 105015240155307) (lf 954868682172563520) (lf 105015240155307) (lf 105015240155307)) (node (lf 62128917192777) (lf 8560081977201117233194) (lf 62128917192777) (lf 62128917192777)) (lf 134706416615636) (lf 6715371531134182948888))) (node (node (node (lf 12013707411) (lf 864777997927317534) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 1062972120223285308) (lf 4362543159) (lf 4362543159)) (node (lf 2056347) (lf 8707800059272789360708) (lf 2056347) (lf 2056347)) (lf 3522841)) (node (node (lf 6509813785) (lf 105558217064492) (lf 6509813785) (lf 6509813785)) (node (lf 106115691405495) (lf 8781713106670514438158) (lf 106115691405495) (lf 106115691405495)) (lf 16040927463) (lf 3359067)) (node (node (lf 128105521160357) (lf 8264979114614571089974) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729259970569) (lf 1098976176619536420) (lf 57729259970569) (lf 57729259970569)) (lf 140203773485231) (lf 1008913531129298998)) (node (node (lf 131403384938639) (lf 9372026963314640552008) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728707) (lf 8707718980185845383210) (lf 1728707) (lf 1728707)) (lf 1144050111280365750) (lf 8264925054926368129048))))) (node (node (node (node (node (lf 1204359) (lf 7822239225953552613400) (lf 1204359) (lf 1204359)) (node (lf 8781505959783715618958) (lf 1080987063388209228) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 102762089264516544363790356) (lf 1099008062859870250) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13872496543862660726840)) (node (node (lf 5704425491) (lf 1080950779504328734) (lf 5704425491) (lf 5704425491)) (node (lf 66524816023607) (lf 6493893499862860808200) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241820749) (lf 1099008067020619880) (lf 6241820749) (lf 6241820749)) (lf 3522847)) (node (node (lf 303139) (lf 105561169854508) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 7010501419716539875348) (lf 106115691372703) (lf 106115691372703)) (lf 16040911015) (lf 3514795)) (node (node (lf 8560081976655523119240) (lf 8855337975369133785142) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485861384) (lf 8560118002699601379364) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 8855513644349823500462) (lf 1008908582051905594))) (node (node (node (lf 13355835527) (lf 1143997876692156440) (lf 13355835527) (lf 13355835527)) (node (lf 12953460905) (lf 9372026969911710318676) (lf 12953460905) (lf 12953460905)) (node (lf 1777863) (lf 1098981674983063600) (lf 1777863) (lf 1777863)) (lf 1148555360443547838)) (node (node (lf 10671546503) (lf 783718699239850024) (lf 10671546503) (lf 10671546503)) (node (lf 105565532897432) (lf 8560036922513145774088) (lf 105565532897432) (lf 105565532897432)) (lf 1013431976714764496) (lf 3260721)) (node (node (lf 88859811084653856798556166) (lf 1008922871206674476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4362592313) (lf 8707664924895688933396) (lf 4362592313) (lf 4362592313)) (lf 1080992019110461640) (lf 3539321)) (node (node (lf 59927477723179) (lf 900822188109135930) (lf 59927477723179) (lf 59927477723179)) (node (lf 128656686538946) (lf 8707908128071660404772) (lf 128656686538946) (lf 128656686538946)) (lf 7584194641) (lf 109964249989192))) (node (node (node (lf 13490266249) (lf 8855193846986918133790) (lf 13490266249) (lf 13490266249)) (node (lf 4094058517) (lf 1004406082002976804) (lf 4094058517) (lf 4094058517)) (node (lf 8120901717) (lf 1098992670233722930) (lf 8120901717) (lf 8120901717)) (lf 991297)) (node (node (lf 972878684850667656) (lf 1080956277062467624) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9224227824150620029098) (lf 8781496930589865377800) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1990891) (lf 3350935)) (node (node (lf 57727649128487) (lf 8265006131814288850990) (lf 57727649128487) (lf 57727649128487)) (node (lf 869299194305118384) (lf 6936723459416915230756) (lf 869299194305118384) (lf 869299194305118384)) (lf 16040943819) (lf 1008913529518686238)) (node (node (lf 25841409253391) (lf 900825486644019264) (lf 25841409253391) (lf 25841409253391)) (node (lf 8781650092566125297806) (lf 8707709970787567370278) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1085498367919587536) (lf 123158389522528))) (node (node (node (lf 1171593) (lf 7600878300367170224158) (lf 1171593) (lf 1171593)) (node (lf 101717107957927) (lf 134154580000816) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608356753915930) (lf 8560172059089269456956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3260681)) (node (node (lf 1810621) (lf 927841584031383596) (lf 1810621) (lf 1810621)) (node (lf 35738356211743) (lf 6936768483318561112078) (lf 35738356211743) (lf 35738356211743)) (lf 15638241445) (lf 3244369)) (node (node (lf 92919941079177) (lf 9371900848231422787630) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893181639) (lf 6936768495413189017636) (lf 13893181639) (lf 13893181639)) (lf 110620845065368920025317422) (lf 123158389325868)) (node (node (lf 131403519221927) (lf 1080969471739166784) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 1098976177022189610) (lf 14027448521) (lf 14027448521)) (lf 16443539668) (lf 756688308335345688)))) (node (node (node (node (lf 106663500726406) (lf 8264979098121896673304) (lf 106663500726406) (lf 106663500726406)) (node (lf 35737416622121) (lf 1144046255204073548) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834406084) (lf 1098976177424842800) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523833403)) (node (node (lf 14295408787) (lf 8855392005370522796062) (lf 14295408787) (lf 14295408787)) (node (lf 4362543145) (lf 6272559592575707807752) (lf 4362543145) (lf 4362543145)) (lf 1843421) (lf 3326245)) (node (node (lf 1368227) (lf 1080973869248479276) (lf 1368227) (lf 1368227)) (node (lf 140200686117023) (lf 1098969578475929620) (lf 140200686117023) (lf 140200686117023)) (lf 66528037642313) (lf 3309929)) (node (node (lf 90068884478223274941366282) (lf 8855364996966898057270) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906181) (lf 7010609514903689986084) (lf 128107668906181) (lf 128107668906181)) (lf 1974385) (lf 900827140743299136))) (node (node (node (lf 1122313) (lf 8265096191712208519192) (lf 1122313) (lf 1122313)) (node (lf 1466419) (lf 1144037459111116896) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 8707746005082144538672) (lf 2023635) (lf 2023635)) (lf 1040505)) (node (node (lf 1253401) (lf 9371729708147047514152) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 7010528434717234380808) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123709958062288) (lf 3506485)) (node (node (lf 6715398561535624495238) (lf 1080987063388209196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4362575929) (lf 8707691946493453205524) (lf 4362575929) (lf 4362575929)) (lf 1080992019110232232) (lf 3416479)) (node (node (lf 59927477723173) (lf 8265096210403906191418) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124504285802504266) (lf 6936741474914936373286) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 62129454063665) (lf 954876383787122766))) (node (node (node (lf 1171471) (lf 900806791724892190) (lf 1171471) (lf 1171471)) (node (lf 3825508373) (lf 134155385208868) (lf 3825508373) (lf 3825508373)) (node (lf 5973286937) (lf 8707709980683172020280) (lf 5973286937) (lf 5973286937)) (lf 8121098337)) (node (node (lf 1302683) (lf 954855488033030184) (lf 1302683) (lf 1302683)) (node (lf 9224227823600260169882) (lf 6272631653468280750094) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1990819) (lf 3342661)) (node (node (lf 31339370061861) (lf 8265042160611307880494) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115490054320) (lf 1098969579549671460) (lf 106115490054320) (lf 106115490054320)) (lf 7584194637) (lf 878297596123529256)) (node (node (lf 61026049810447) (lf 105561169952832) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750412365) (lf 8707908129171172032550) (lf 53331750412365) (lf 53331750412365)) (lf 1085497268139327664) (lf 6198817661073102192664))) (node (node (node (lf 14026924169) (lf 819742001653530654) (lf 14026924169) (lf 14026924169)) (node (lf 105015642841255) (lf 134154580017202) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810587) (lf 8707800054874742849596) (lf 1810587) (lf 1810587)) (lf 3244303)) (node (node (lf 86441664369572064459407374) (lf 100063611633708) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638576082975) (lf 7010609502809062080526) (lf 34638576082975) (lf 34638576082975)) (lf 16443547845) (lf 3424597)) (node (node (lf 101716168335497) (lf 1080959576134516782) (lf 101716168335497) (lf 101716168335497)) (node (lf 8486430125394151096454) (lf 8707655926492527198244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507192090831) (lf 837765199141748782)) (node (node (lf 96218744414351) (lf 8855365006862502707272) (lf 96218744414351) (lf 96218744414351)) (node (lf 132506252353737) (lf 7010609518202224869418) (lf 132506252353737) (lf 132506252353737)) (lf 8523800631) (lf 900803493190008856)))) (node (node (node (node (lf 4630814725) (lf 8265006119719660945432) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446957) (lf 8855446074954330406990) (lf 62126769446957) (lf 62126769446957)) (node (lf 778329) (lf 8707691961886615994416) (lf 778329) (lf 778329)) (lf 16846315707)) (node (node (lf 3691192343) (lf 9371954882630858309662) (lf 3691192343) (lf 3691192343)) (node (lf 8120639529) (lf 6493992579054663139336) (lf 8120639529) (lf 8120639529)) (lf 1040479) (lf 3309863)) (node (node (lf 88255274378863047984037892) (lf 123151745384492) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866543) (lf 8560054943508725055508) (lf 140200551866543) (lf 140200551866543)) (lf 108807456308923179341512744) (lf 3285391)) (node (node (lf 128654538793122) (lf 8855446061760190873654) (lf 128654538793122) (lf 128654538793122)) (node (lf 7969930299079227113608) (lf 8707709969688055742500) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7584211049) (lf 1008911880586788928))) (node (node (node (lf 9740205152082650513412) (lf 1008889887468552216) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1089973376620322978) (lf 950362884998135822) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1826967) (lf 7010591508201761865778) (lf 1826967) (lf 1826967)) (lf 8523817073)) (node (node (lf 84628054252196339615170568) (lf 837761897721184296) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001528627387) (lf 8560081958509419560968) (lf 138001528627387) (lf 138001528627387)) (lf 1892581) (lf 3506487)) (node (node (lf 8486322024707295297670) (lf 1144046255204073516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 1098981673104015380) (lf 4362543153) (lf 4362543153)) (lf 7315742795) (lf 3383707)) (node (node (lf 26941189349391) (lf 1008908579166224442) (lf 26941189349391) (lf 26941189349391)) (node (lf 100949364644900102929465414) (lf 8560081975002093977638) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192107185) (lf 1144027568137027662))) (node (node (node (lf 9961593105864873598982) (lf 1008893184392396830) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1387141674337337364) (lf 1004399485335765034) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 14564368537) (lf 8707746009480191049784) (lf 14564368537) (lf 14564368537)) (lf 3162371)) (node (node (lf 12550660251) (lf 1080956277599633448) (lf 12550660251) (lf 12550660251)) (node (lf 499771) (lf 7010501416418004992014) (lf 499771) (lf 499771)) (lf 7047258181) (lf 3375437)) (node (node (lf 57728185999397) (lf 1080959575597350958) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 6936741473815424745508) (lf 1663171) (lf 1663171)) (lf 131957302051044) (lf 1080971124227833896)) (node (node (lf 61027123585039) (lf 927847084408291392) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750395977) (lf 6936768498711723900970) (lf 53331750395977) (lf 53331750395977)) (lf 16577880243) (lf 8264852997332330070040))) (node (node (node (lf 114361021612168) (lf 864777994974527518) (lf 114361021612168) (lf 114361021612168)) (node (lf 9076653869361651826838) (lf 134155385372728) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728667) (lf 8781695117560772362300) (lf 1728667) (lf 1728667)) (lf 3408153)) (node (node (lf 999903581552427150) (lf 1080966172666970156) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216672799) (lf 8781496933888400261134) (lf 69823216672799) (lf 69823216672799)) (lf 7449944167) (lf 3359063)) (node (node (lf 97318121808009) (lf 837769591349788726) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 7010564478907416199204) (lf 57729259986953) (lf 57729259986953)) (lf 140203907735759) (lf 107214061633582)) (node (node (lf 131403384971407) (lf 1008916275747618888) (lf 131403384971407) (lf 131403384971407)) (node (lf 1080987069898670280) (lf 8707709972986590625834) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17114783975) (lf 1080947480969183256)))) (node (node (node (node (lf 9597689991) (lf 900803496411463704) (lf 9597689991) (lf 9597689991)) (node (lf 106114751783081) (lf 1144027563506466894) (lf 106114751783081) (lf 106114751783081)) (node (lf 974871) (lf 7674692308155511570480) (lf 974871) (lf 974871)) (lf 8523735103)) (node (node (lf 10268893319) (lf 1008898681950535720) (lf 10268893319) (lf 10268893319)) (node (lf 106115288719513) (lf 8707601867903835865096) (lf 106115288719513) (lf 106115288719513)) (lf 2089183) (lf 3457327)) (node (node (lf 125355601207458) (lf 1008919572671741996) (lf 125355601207458) (lf 125355601207458)) (node (lf 140200551833759) (lf 8707655917696434176020) (lf 140200551833759) (lf 140200551833759)) (lf 132506789388489) (lf 3252619)) (node (node (lf 33538393350187) (lf 9372026953419035902006) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443753096) (lf 1098982773689401380) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7584210993) (lf 107215269593152))) (node (node (node (lf 11342520455) (lf 1143997876692516888) (lf 11342520455) (lf 11342520455)) (node (lf 4094107699) (lf 1004396186398179364) (lf 4094107699) (lf 4094107699)) (node (lf 9076798002143725928598) (lf 7674692309255023198258) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523751489)) (node (node (lf 119309428007061) (lf 900812289551695912) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015911276715) (lf 7231970428395444469768) (lf 105015911276715) (lf 105015911276715)) (lf 1876131) (lf 3473723)) (node (node (lf 22542605918217) (lf 9371765740242601426990) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691421873) (lf 1099008061383475220) (lf 106115691421873) (lf 106115691421873)) (lf 16846266603) (lf 1080971123154092056)) (node (node (lf 61026184060967) (lf 1144016568390189114) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967755) (lf 8560118003799113007142) (lf 131405666967755) (lf 131405666967755)) (lf 132507057856721) (lf 116559172272212))) (node (node (node (lf 11745353871) (lf 8264925058224903012382) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855654) (lf 950362887279837232) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627771322520) (lf 1099008063799394360) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3547567)) (node (node (lf 1548443) (lf 1080959575597105196) (lf 1548443) (lf 1548443)) (node (lf 12953559227) (lf 8707610878401625505806) (lf 12953559227) (lf 12953559227)) (lf 6778560549) (lf 3408207)) (node (node (lf 57727649128457) (lf 8855364992568851546158) (lf 57727649128457) (lf 57727649128457)) (node (lf 116561655931074) (lf 8707628904894762926116) (lf 116561655931074) (lf 116561655931074)) (lf 16108069092) (lf 107215269134380)) (node (node (lf 97318524510351) (lf 9371900858127027437632) (lf 97318524510351) (lf 97318524510351)) (node (lf 12396716465226540220488) (lf 1098975077510545450) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 16443654372) (lf 6862945483724127797272))) (node (node (node (lf 12013723795) (lf 9371810767442782191646) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 134155385405500) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956932425629850) (lf 1098992671441682500) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3408159)) (node (node (lf 6510092319) (lf 927847081589604396) (lf 6510092319) (lf 6510092319)) (node (lf 106115691405487) (lf 6272631656766815633428) (lf 106115691405487) (lf 106115691405487)) (lf 16577798375) (lf 3391835)) (node (node (lf 128104447385737) (lf 8855274924974350483510) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 6936804524210208047140) (lf 57729796874249) (lf 57729796874249)) (lf 140203773452463) (lf 1080963977066709046)) (node (node (lf 7010555477762724118670) (lf 1144024264971583560) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1990867) (lf 1098982774092054570) (lf 1990867) (lf 1990867)) (lf 8121147497) (lf 8855220865286147522584))))) (node (node (node (node (node (lf 1597575) (lf 8264961083723387158552) (lf 1597575) (lf 1597575)) (node (lf 26941189365801) (lf 123153356161100) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544200349672429731860) (lf 1099009162371514410) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 2056315)) (node (node (lf 5704458261) (lf 86869472280606) (lf 5704458261) (lf 5704458261)) (node (lf 31339772715033) (lf 6936615357632695353352) (lf 31339772715033) (lf 31339772715033)) (node (lf 761941) (lf 1099009166532264040) (lf 761941) (lf 761941)) (lf 3277089)) (node (node (lf 319523) (lf 109956263641132) (lf 319523) (lf 319523)) (node (lf 140200686117047) (lf 7674584206371291693076) (lf 140200686117047) (lf 140200686117047)) (lf 16577781927) (lf 3309923)) (node (node (lf 8560118009301034123400) (lf 1008906378532192310) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147973) (lf 8707691955289546227748) (lf 128106595147973) (lf 128106595147973)) (lf 9372026984762365821102) (lf 1008913531397734458))) (node (node (node (lf 11208417415) (lf 8265069170114444247064) (lf 11208417415) (lf 11208417415)) (node (lf 132504104607913) (lf 1144030862041350228) (lf 132504104607913) (lf 132504104607913)) (node (lf 2023641) (lf 8707718983484380266544) (lf 2023641) (lf 2023641)) (lf 1148555359906676926)) (node (node (lf 12282224791) (lf 8264925063722461151272) (lf 12282224791) (lf 12282224791)) (node (lf 101717040758936) (lf 6494019600652427411464) (lf 101717040758936) (lf 101717040758936)) (lf 1013431976714764496) (lf 3309873)) (node (node (lf 100617059377319) (lf 1080980466318344236) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362592305) (lf 1098976175545794580) (lf 4362592305) (lf 4362592305)) (lf 1080992019110461608) (lf 3187075)) (node (node (lf 33538393350181) (lf 1080966172667117626) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162629) (lf 1099005863433928740) (lf 59928820162629) (lf 59928820162629)) (lf 7584194609) (lf 123158389325900))) (node (node (node (lf 900812294652502150) (lf 756691606870229022) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 3422855189) (lf 1044957720103157796) (lf 3422855189) (lf 3422855189)) (node (lf 5973385241) (lf 1099005864373452850) (lf 5973385241) (lf 5973385241)) (lf 925793)) (node (node (lf 972878684850651272) (lf 92367030419496) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9224227824150620029082) (lf 1098981672298709000) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1925315) (lf 3547567)) (node (node (lf 31338833174537) (lf 8855301942174068244526) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115624304824) (lf 7010510435711887654948) (lf 106115624304824) (lf 106115624304824)) (lf 16040943787) (lf 1080971123556745246)) (node (node (lf 61026049810471) (lf 9371846814931498893376) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125265038) (lf 8781496947082539794470) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1085498367919587504) (lf 1144037463741677664))) (node (node (node (lf 1450127) (lf 7822239229252087496734) (lf 1450127) (lf 1450127)) (node (lf 101717107957911) (lf 950363986925699122) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810643) (lf 8707746011679214305340) (lf 1810643) (lf 1810643)) (lf 3293449)) (node (node (lf 120958896783508) (lf 954863182198259756) (lf 120958896783508) (lf 120958896783508)) (node (lf 34638576148527) (lf 1098975075631497230) (lf 34638576148527) (lf 34638576148527)) (lf 16443613413) (lf 3293521)) (node (node (lf 128104447402149) (lf 8855446057362144362542) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490512007) (lf 7010555471708161441828) (lf 13490512007) (lf 13490512007)) (lf 110621361578709332567638062) (lf 131954482479148)) (node (node (lf 131404458762415) (lf 9372026958916594040896) (lf 131404458762415) (lf 131404458762415)) (node (lf 132506252353743) (lf 6936804527508742930474) (lf 132506252353743) (lf 132506252353743)) (lf 2023543) (lf 783709901133545496)))) (node (node (node (node (lf 2483101701) (lf 8855274908481676066840) (lf 2483101701) (lf 2483101701)) (node (lf 62126769446959) (lf 139646433427532) (lf 62126769446959) (lf 62126769446959)) (node (lf 8117540287063797563540) (lf 6936804530807277813808) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114816755)) (node (node (lf 14295441557) (lf 954849990474891294) (lf 14295441557) (lf 14295441557)) (node (lf 4362543129) (lf 6936642379230459625480) (lf 4362543129) (lf 4362543129)) (lf 1810645) (lf 3162407)) (node (node (lf 1400995) (lf 109959216431148) (lf 1400995) (lf 1400995)) (node (lf 105015911309471) (lf 6494019607249497178132) (lf 105015911309471) (lf 105015911309471)) (lf 66528037642281) (lf 3342697)) (node (node (lf 90068884532267569981440010) (lf 8265096208204882935862) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107668971721) (lf 7231970443788607258660) (lf 128107668971721) (lf 128107668971721)) (lf 62129856946281) (lf 107215269232704))) (node (node (node (lf 40134926082057) (lf 8855392002071987912728) (lf 40134926082057) (lf 40134926082057)) (node (lf 3959873587) (lf 1144046255204139120) (lf 3959873587) (lf 3959873587)) (node (lf 1728663) (lf 1098992670099505200) (lf 1728663) (lf 1728663)) (lf 1040497)) (node (node (lf 1677893641) (lf 8264961092519480180776) (lf 1677893641) (lf 1677893641)) (node (lf 94905178124558541550600218) (lf 1098971776693911560) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 843877) (lf 3522869)) (node (node (lf 8486322024707362447522) (lf 123153356161068) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 4362575921) (lf 1098979474080727060) (lf 4362575921) (lf 4362575921)) (lf 1080992018976014504) (lf 3441021)) (node (node (lf 1433647) (lf 8855392020763685584954) (lf 1433647) (lf 1433647)) (node (lf 12249124504285802504260) (lf 1098971778707177510) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 7583965233) (lf 1008919579315667022))) (node (node (node (lf 43433863667727) (lf 86866519228446) (lf 43433863667727) (lf 43433863667727)) (node (lf 4093943829) (lf 1004399485067329574) (lf 4093943829) (lf 4093943829)) (node (lf 8120901657) (lf 1098981675519934520) (lf 8120901657) (lf 8120901657)) (lf 8121098305)) (node (node (lf 1269907) (lf 8855446054063609479208) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 6493992582353198022670) (lf 1548349) (lf 1548349)) (lf 1597603) (lf 3375433)) (node (node (lf 26940786647049) (lf 8855337970971087274030) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 6494019616045590200356) (lf 565315) (lf 565315)) (lf 7584194605) (lf 878307491728326696)) (node (node (lf 34637770711055) (lf 1144019866924712000) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843434573) (lf 8781713119864653971494) (lf 62127843434573) (lf 62127843434573)) (lf 16577896691) (lf 711652306961285144))) (node (node (node (lf 1450121) (lf 8264979101420431556638) (lf 1450121) (lf 1450121)) (node (lf 7010591510958326464662) (lf 134155385323570) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827019) (lf 8781587031169715273788) (lf 1827019) (lf 1827019)) (lf 3293455)) (node (node (lf 999886538786652302) (lf 900822184887795756) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216705583) (lf 7231970431693979353102) (lf 69823216705583) (lf 69823216705583)) (lf 16443547813) (lf 3473749)) (node (node (lf 128105521160359) (lf 9372026949020989390894) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646665) (lf 1098975077107892260) (lf 1646665) (lf 1646665)) (lf 132507192090799) (lf 878304193596047406)) (node (node (lf 131403384971431) (lf 927851482454802504) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206729) (lf 7231970447087142141994) (lf 15101206729) (lf 15101206729)) (lf 7986798647) (lf 927825091356885016)))) (node (node (node (node (lf 1006706695) (lf 8855301930079440338968) (lf 1006706695) (lf 1006706695)) (node (lf 11216124826914795126824) (lf 1008919574282502222) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 680007) (lf 1098979475959775280) (lf 680007) (lf 680007)) (lf 1144052310303654074)) (node (node (lf 3691241495) (lf 1080950780041494558) (lf 3691241495) (lf 3691241495)) (node (lf 8120639513) (lf 6789140484234552836104) (lf 8120639513) (lf 8120639513)) (lf 778271) (lf 3326247)) (node (node (lf 11275640994) (lf 131948912148524) (lf 11275640994) (lf 11275640994)) (node (lf 140200551866527) (lf 8707628896098669903892) (lf 140200551866527) (lf 140200551866527)) (lf 108807751488355205487591464) (lf 3309935)) (node (node (lf 128655344099490) (lf 1008906380142968886) (lf 128655344099490) (lf 128655344099490)) (node (lf 8560226109437932765320) (lf 8781496945983028166692) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856913489) (lf 1008913531800387648))) (node (node (node (lf 9740205152083657170950) (lf 9371954879332323426328) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1089971177395601554) (lf 950349691261059092) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2023623) (lf 7674674294856513683506) (lf 2023623) (lf 2023623)) (lf 8523817057)) (node (node (lf 84122774184073) (lf 8265006128515753967656) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399648939) (lf 1098975075228844040) (lf 103916399648939) (lf 103916399648939)) (lf 1925349) (lf 3359035)) (node (node (lf 1384489) (lf 139646433427500) (lf 1384489) (lf 1384489)) (node (lf 532537) (lf 1098982772615659540) (lf 532537) (lf 532537)) (lf 7315742763) (lf 878307490654584856)) (node (node (lf 61026184060971) (lf 9371954898024021098554) (lf 61026184060971) (lf 61026184060971)) (node (lf 100948774286038799349235726) (lf 1098975077242109990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507192074449) (lf 1008922875703066708))) (node (node (node (lf 10671480967) (lf 1080950779504066590) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 1004406082405629994) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 1098986073566511160) (lf 15101272265) (lf 15101272265)) (lf 3187075)) (node (node (lf 12550627475) (lf 9372026945722454507560) (lf 12550627475) (lf 12550627475)) (node (lf 4094124077) (lf 8707601871202370748430) (lf 4094124077) (lf 4094124077)) (lf 7047258149) (lf 3391821)) (node (node (lf 57727112224777) (lf 95665565302830) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412161093) (lf 7010528450110397169700) (lf 46734412161093) (lf 46734412161093)) (lf 131957302051044) (lf 92369916461096)) (node (node (lf 91277957943850287122137102) (lf 8265096213702441074752) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843418185) (lf 7010555475006696325162) (lf 62127843418185) (lf 62127843418185)) (lf 16846315699) (lf 8855148807692109463576))) (node (node (node (lf 10134659219) (lf 8265006123018195828766) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1062952873400885308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056395) (lf 8781713131959281877052) (lf 2056395) (lf 2056395)) (lf 3424537)) (node (node (lf 8191210140077751713934) (lf 102262634922028) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 69823216607263) (lf 1098981672701362190) (lf 69823216607263) (lf 69823216607263)) (lf 7047274535) (lf 3424599)) (node (node (lf 128104984289445) (lf 7600896327959819272246) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874309) (lf 7674647265562168016932) (lf 57729796874309) (lf 57729796874309)) (lf 140203907735727) (lf 927848737836482614)) (node (node (lf 105015105872015) (lf 9371954905720602493000) (lf 105015105872015) (lf 105015105872015)) (node (lf 696403) (lf 8781496949281563050026) (lf 696403) (lf 696403)) (lf 17114783927) (lf 83570937135128)))) (node (node (node (node (lf 10134560903) (lf 1008889885857775640) (lf 10134560903) (lf 10134560903)) (node (lf 12953460911) (lf 1008922872817385556) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038938879508502) (lf 8560136023695180660784) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 140204578824383)) (node (node (lf 12282175639) (lf 1080956277062205480) (lf 12282175639) (lf 12282175639)) (node (lf 101717107875993) (lf 1098968478158979080) (lf 101717107875993) (lf 101717107875993)) (lf 1826975) (lf 3178801)) (node (node (lf 15302172834) (lf 1080977167783411756) (lf 15302172834) (lf 15302172834)) (node (lf 140200551768223) (lf 1098975076034150420) (lf 140200551768223) (lf 140200551768223)) (lf 132506789388457) (lf 3375481)) (node (node (lf 59926672416811) (lf 1144014369366933558) (lf 59926672416811) (lf 59926672416811)) (node (lf 1663051) (lf 8560172045895129923620) (lf 1663051) (lf 1663051)) (lf 62129856716849) (lf 109964249628744))) (node (node (node (lf 110511187370119) (lf 7084306415907579953182) (lf 110511187370119) (lf 110511187370119)) (node (lf 3825623077) (lf 1004399484933111844) (lf 3825623077) (lf 3825623077)) (node (lf 1777753) (lf 1098981675117281330) (lf 1777753) (lf 1777753)) (lf 8523620417)) (node (node (lf 828746454143238280) (lf 8265042157312772997160) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015911211163) (lf 7674692286165279014920) (lf 105015911211163) (lf 105015911211163)) (lf 1925351) (lf 3506491)) (node (node (lf 57727112241189) (lf 8264979110216524578862) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691389105) (lf 6272640672762163413028) (lf 106115691389105) (lf 106115691389105)) (lf 15906726091) (lf 83570937061400)) (node (node (lf 34637904994319) (lf 7600959383852160712768) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405532717199) (lf 7010609516003201613862) (lf 131405532717199) (lf 131405532717199)) (lf 132507057856689) (lf 116561319755860))) (node (node (node (lf 13892837519) (lf 783713204634501150) (lf 13892837519) (lf 13892837519)) (node (lf 93696104730989123407855638) (lf 1004406082808283184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778333) (lf 7231979464182001549372) (lf 778333) (lf 778333)) (lf 3178761)) (node (node (lf 1548437) (lf 95665565057068) (lf 1548437) (lf 1548437)) (node (lf 12886450362) (lf 1098969578073276430) (lf 12886450362) (lf 12886450362)) (lf 15906709733) (lf 3440975)) (node (node (lf 57728185999369) (lf 927837188803641390) (lf 57728185999369) (lf 57728185999369)) (node (lf 125357748953282) (lf 1098971778572959780) (lf 125357748953282) (lf 125357748953282)) (lf 1957999) (lf 13086851116)) (node (node (lf 131403519221931) (lf 8855446067257749012544) (lf 131403519221931) (lf 131403519221931)) (node (lf 12396716473473078771784) (lf 6789203553321033809962) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16443654356) (lf 7084306412609045069848))) (node (node (node (lf 12013756563) (lf 8855337962174994251806) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 134156257165395) (lf 3825655833) (lf 3825655833)) (node (lf 1810525) (lf 8707908145663846449220) (lf 1810525) (lf 1810525)) (lf 3440927)) (node (node (lf 6510092313) (lf 954868679756480556) (lf 6510092313) (lf 6510092313)) (node (lf 106115691405471) (lf 6493992585651732906004) (lf 106115691405471) (lf 106115691405471)) (lf 15638257863) (lf 3440987)) (node (node (lf 128104984289417) (lf 837769594302578742) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877828) (lf 7010591500505180471332) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 140203773255855) (lf 1080971125167358006)) (node (node (lf 8781505959783715651750) (lf 1008922871206674508) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 8560172049193664806954) (lf 1728659) (lf 1728659)) (lf 8121147449) (lf 783709906099617816))))))
set_option maxRecDepth 524288 in
private def p19232 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4ba096c10d0259104e1fc8412881f0fe420743a586aa0e921aec35106b90d7e1a8835e8787126c1e144ad893212b21b6c35306d9064e0878192832b043c0ca43c589360f121e0c49b07810f1e24d83c68c5712743154623893a188a313c49d0c4d08e608882388477044411d4237822208da11ac111046932360888c8c81eb127c07a40ef893e03ba078c49f01e1189624e86248c53127431445d98be2176265cc10f197133be0868cee990b043c6424d6f801a345404c80c09adb123469944a7891a32ba1f6c48d0932115c1f684a69ad70334053831901ef127c07b4c93893e324a6b4c36507ca0e6a6b3c3a10751359602e80d5062603ce24f80f29abf12746af4d63814200326b0c4c10a4d357e053831d1925343e2fa8d0e9abb241432189009ab7123c0738d59811a00326abc4fd0a55355621d80c29aa7126c1b2843c9aa31bc43984d1186c632941c08d110dad353e375837e9a9b0fc402180c11a9710e41cd4d498136010c0604cff893e0c7467f440587ee1012254c4990951196e287851312190e0e1b183828007000c381865a9a4f010c1f88074862312741884d0b86ca349a369c439018119e636986788de31c1437846db8e6a1b6a67ac10f19e9326618b849d1a151a7624f8c9884c3048c13042718e361a72137c26f087609c26a3c08f013e11540614d0188d611b4163440787ee101a187c49f061d0c461888d009a8b010c28c4d33893234ca6a1c03b00193506115834c9a7f0ba40648d3e99670fe46594d3f84be34f61568d3b8d621ae639686b89a730fdc1ab84029143123424f8459095115ee2bd889e8deb1cd437a841e913f17c42fa84d0913b228469c889d09321234255864107e6227a69cc643114134de24e8d23061a10ec3124cb187f232c269ac08301cd1b8638d86e0992f17a41408c969a670fcc2554d31893e0c5c64c4d2f85f60b741a14d17819a345a696c3eb078d34a624f8d289a5710cc21d8d2985fe3262675c3f919d51a16363868480db01b406246b38e461aca33bc7230ced349e2ba83c09a4b1274186862508f603c2691c49d061a324a690c6110c1e13422ecc3fd0c1e176268fc1cd1845347624e8613062e18aa208c3f9082110361fc840c9a3714ec2d88ce88afb15ec2be84d09a3315ac2b884d09a2f127c18280a701e1015e05280569a2b022c0064d13845e094a375c6eb1a231cb436846ed8e461bb2187c30f014e326233ac6eb0e5a19d2687c4fb0c451a0e38286829a1b027c2fb82729a17026c64c455d8932157208ac01502293426229848f081d341e0f78aac9a0b00d4347c68f0e4e197a283c5090a0e10f2681c5470b0534063098cff8bee189266bc10d0a12335a03fc4c5099201fc11c4cfd89be156a67dc4df0a4d33e62a38197821e065a389c4c10bb91a4e349861d0e3a1c4c2b146a1898a1772344c6a10d1133de2c6855883b7139c2ad419983b6066267ac541032933ce2df84df0a0205ac2934cf186460b7a677c1e30a0205ac6624ced80f608ce088823299d7122c20841dd83ba0652674c4df0aa9339e25c84c50ab53396111855899c7139c2ee4ce189c2177266fc367001933760888005046d336e08884bf098a04d4002823a99b3044411a84c5032d335e014813299ab0b745534cd38d461c2e38e870a81af035c0064cd189d6047a667c4e5023d195632a8002999b07b40118195097e04d2665c54908f9195e32b82188cf70374660855a8cbb197433d4cc989d60462663c5010a4d0d861a883608a5313ec2944cc5804604c2350c7290d4104660858118954f042c5534cc38e4e1a3a08ec10b09de047238ac4fb0a4d196632c86928d0f1c543434cc18a7a14fc23e469981c611f232bc68f0e4e1a7a10bc6990cae1a7c10b4cbf82c2045a65ec0d1058d32ee277811f8216047a278c35109e20d7a65cc541032d32de08584e5023132d639386989967114c658c48f08211b2e38e86ca9913174c11c4c8783b6064208bc10b022d046e08584f102351a2e38e868a990b152c0cb4ab38a82156a556c54703292a9e11a84b9023d15762458451094d15662ac84b70ab92a16084801b038a04922cac59515092a2608880cf01a208e22cac5950b223212542c595190d2a0e00c84f7024921064508511121d16562d08595191106fe42081bf155a06d454441bf837e06cc541484195662a140e48aa6833315040cc452f8a5e2104440850f10fd1b4e38d86d2995f126422b83ef094d015e02b8ca28a5f14bc423850d108914be2888513112d14b629784b50a592a6e0a281391535328e06680ee871b126c6514387871a0e1c21e4cad8a8e16121cec54903290e5e1ce8425072d102e1a8840b09da0d82655c10b09e2047a654c5450a8611f2653c0cf0019146622d80c48a2f1cb437544af8a3212bc28b4ca587420eaa651c365078d328630986268b13184c2eb82388b0f151c0cc42c58b1212fc2c340c78322065406885490a9611f205fc0c7085202fa161c2c508f60b0a64fc4f50a72159264ec1fb0269326e2708524993303540784c97845e097a64ac5970b2631ca648c0c101860104151445f88be21ec4f080fb1031117e648889301f220d220ac3f7082a117c2034c93819a03c24c1cc93051e09fc4c14c93903209ec4054c9181fe03f43ec4c8f899212dc08f4c8d80f608da645c1050229) (ReplayFast.packedGroup 6 0x1bb439786191b1e1ab6405886d01f6265c2468d33133615344c5441985860a840418279083226c44088487088e101c37786f30db21abc6cd887301f6367c24684ab195e34cc1f483c9134a26e44d489ab0a9a359a20cc22f0c16177c14d82c319da0a8404182791b3636bc16a86ad1062223c06482e901f60ab450f86bb0d7e1acc12f8419091a223c24b84ab07d236745018a1307421bf2356c2d504f2121c6cc8c3f0d5a0cec3788c43080e0ba422387d89b3720b41508d8e9b2f36846cc4d8f9b46348a416c2c305420a6c4168d8e9b2b148c1f883969b1f33b404182791b36363c6ca8db31b2e18c424689969b2b3654318848d143d36ce6cd808304f2121c22384070de61abc3188d9f1b6312346cb4d9f9b3226d26cdc5df19da020c13c89bd144e20f44cf82d5045e30fc0718d96905b0b0c041829b04f220b4250848d0c5a19046cf8d9b0c8218b424684a9087e121c20386f30d5e36646b689ba905b0a6c16182a1010609e438fc71f0e4b18b432189b68e3f1c7c316864313311c7e1ba862d0c86288441b8d990ce7368464e4449833606a40d38bf4815706840d18c2080ef01dc055441581f621ca1bac44910590dc61fb83710dd21bcc28b86f50cba1c8405a83750c0910261b18aac880b018403a4373890a0e8455685a108090dc61fb841508120dcc05a86730cba1bd4392837086e70dcc1bd86f50e3e18126d7c097012a1f62416c445089e20b26d6c485080d13f627f84fd0879344e1698d129b53216407d87f69b3b121c2448a0295ef20c450f80fb111d201640280fb10cd29f62ea8c8c858729f415082dd01a20d2410e809100f60b1c1ce82c294fb038415080d105ba024403d83ff06020bf419f808304f2177c53e82cb0c0e2bdc320862d0c8636a416d8c251b3a36ae16d8445090e101c37986ed0d5e1cbc12a81a90c3136a64988d3312692bde6d5862f0c622bdc6c98069090e12ac49788351b52281a6d5ca27107a24dc50784871b53111c64e82db0aa6369e376872f0c312bde31786311b4e34cc497896905b6309457b81b517f1369e4998a0b0ab20b6c2a98c789b4b0f9c2554a7d832a031c6478a7d14de090c5264d8f8bbe363a6d1c0a10121368637886ac9b3f190431686431b3b28946998a209b37267469989989b2f111c64e86f30d5e365c6cc89bd0c5e18c44dc8d331369366616a8d129b2f267c3178631133634cc4cb4d95944e18bc3188d93944634cc50f4d9189520cec21480f09acf0d5c6b34d8f90220b5441e880b05d608bc6c6cc43067630fa6c5c5770c5136262bb862690930a2c4244d8788861012480c901077136161aa847c9abb18c449b4ca98aee32821b8c3710c0932962ba83c09207049c0c1451b8a36148426848ff89ce14ec26848fd8c260b1a346c6cd0d1923ee22c88f88fd713a41af472d8e5a1fac047872d1aba1fac2458459081e10442768caf195123e624684a88fd723fc6ae848d0fd6110c6c288f88fd71cb46ae8459091a12941e488ff11f6121465288fd07c20f9c47c890306ae15341d7c4030fd60eba652c72d1aba116424684a5079223fc47d8ca506ae32bc47c4ca5890a32943f584029b0b32bc6ae47338c161bea360c2ad0d821cca6c1c5d10bb92a0e0478455150536066a680c09aff109c21d80c09afb0d8c1da46c780461b1a6bdc517080535e602080be9aef015c68a4d758136328a6a7c43b0189353604e8d6e9a5b10b423e4d0b863a03c2666c09504fe02d2654c35f081d14d621d80f0800714d40014c9d890e021c20349058c2618923aec0d10c261d72480c6e10d01107e65286d9083d0e161c286eb8dd6100a425c89f0c450efe65483bf07491d6e1b283c28e4702a4391472d8e5a1d6c1f989030c822412202c357080a0ea61d487eb8db21bba3aec623077a11f23adc7eb120203ec425872d0eb61d7454dc05715352ab624283571a9e101254dc0691ac6328a541c48f081e104439ac4ed06bd1cb66ae85e5891a12aa2efc5e50972177a344cc8b0d12086a259c0a10101000e00184b28e5317dc312472789c60d7a1dac3a107691c8e051800c8e3b0ea41da86db0da9031e08780c68e37116c6a6471987c6342a388c49b1a59045626e81148e1f043c6664199821e0662383c10f15591c160a18a9a8e07052c54146c7821a3272092c10702490636084818c831f04240c74359869e0d621adc34f06b510261fb8408876f124c1db440387ee100a076c49701d90eee24983ba8773124c1dc43b589260ed2360c6c70d811abe36386ae8dfb1c1437e46638e3a198a364c7290d911b6638d86d88def1c8c37b46ab8e461aaa37cc72d0df11b5e39686d68df71cd437d46b78e6a1ada362c6c50e311c06362870e8d9b1b1436646e78e061b9a337c7030cdd199e38186668cab1c9c32a46ff8e4e1c42361c7270d8519ae393866a89671c1c25944658dfe119237ec70108c91bee37d84648df31bf4232441f8df2107a37bc6f7083d099e2e9807d04ce08da6b9c0cd1ae3026c0784d0f893a343a6a4c45b1a9134261fc8d0883bb043c0ee4cc5821a3312683c10f1a0d015e24f80569947127c6514c89822232221cec10f0739328624e8ca08b1304442c44587821e161a040c3ff010104ce0868132826b043409a4191821e0642255c4990955129624c84a482630434098412f821a)) (q (ReplayFast.packedGroup 6 0x95430c8341163e06a4476400384f2202c0018375061a142e318883c86eb0334408880b045e03cc35d82e700ba1ffa129c22f10e501f6025808305420a6c13c807d132e20d450f8253088e021c64e8da11b3d094e41a8a1f010e0b742ef8b3505b624ba03ec04b00fa094c3dc87b700ae18b451083719ac6348a129c04b053601f44c7888b044a094c20c89ac84a70b74355822d86020d2203ec0830bbe19cc0438517059e0a6c150804b00fa142c1ba8279193a1bcc3578253045a0b74437897b06e21c7a28bc673010e177c0418b3505360a84025807d0a160b6c31688f3009624c418085168a17177c04383750a160aa413c834106762c7c59b86ad05d21aa2356c60b0d8101f633980870096020c14d827900fa177c356897b05aa182c59a8341163e1b066d588e88d5b1de43bd8d290d621856052800c80fb01f433980870096020c14d85df0d8205cc19f834116162cd4356824301aa1ac459380f3046e131430a81dd05911b0613c8b1f0d820b743928d3711e6181c6d546c18d5a0bfc1a446ad819a039c2358d370e4901f6339808701060a6c154822f0bbe2c9c119807d01a603c419d850a8967034c25946738542012c14d88070d5a203433986fd0faa1b043788c9300ba02843fd823305ce177c62146fd901a201c20cc0c905aa182c20c46f1819a03cc360c30d0c5a20da35dcc9318860284119425185d2025c12880c90d6a1a0c07646ad80960b742ef86ac8d63028469446ad8542207c3f982db0aa631e42ac82270c5a0d2418088368d5718b45104407880e36846894673900e08bc406465d8a2a00d4306c6670e1918163098d2b0c4917be11b82c68bd720dc31a88328bb302946b1453580ba03ca20cc22f05d234f412842c387d212aa12cc30900ba03d210ec21d0952109c2148d24843b11b4235830d0a6a06ce1868624810b15dc2e3404b85360a84041821d010a09641618445091a102413c822f0366021c2ef8673009506ce1618445083212342ef84a9084e17ac24285d906ae100c37486ed0d6e1cbc0d94251812e219a0d9c22f08120b54305862d04a218642a987cf0ff2032417481b28bd712342548427045e106420482d504a218b43e98825012e032417481b31a76325a2ecc48d090a32bc2ec85530fd9176611787d105aa182c06482e90d821862161c419091a102413c8caf1a661114320880f10e2021c4304259843a0214041848d08120a6c69982590c8226ba12cc5df091a1064204822f04b20b541284259891a34cc24c833b095612a41f4842104b208d411984c50bae033e067825f874a11f212cc22f10c60ba4621425181ce30fc067823283670b3c19d82ad0c0e1892042c08504f20a84041848d0832087420489b10366289c14d84a9084e32bc4f884ab0792223c174822f1b5e12841128d3307d2364c5018a1306c6094419d86250ab2183c2a682351881094620489b10192039c1a4847b0616188c4b1855f009e02220d9c88f05d203241178daf0c1a17b412f86b10d720ab41698928810b0a84041821d05360212044c90101d902162ef848d0952109c13c84090832000c04380850112189459b862908f6183c30880e7046a065c1a08b2716322c7c1178259036621cc586894101d607ec565408988120cec19f830b01ce2cd458f847b019e188c1198587164e2c64117819d11ed021600180871b61012e593825304660b3c06780e680070fdc6d787410e7e20443ec822f01920ba424b84870c160b5415686bb0d7e1adc35586b30d061bf43958d9904a2096c12f80ed0c32022404285eb0bde012c00d84db00050876041848d08120a8414d82c312fe202c4c98087043a0cec2ef850b85aa2cd210ec29b0586264c150880b088e020c20c886d091a10244bf850b05da24ec10e83490d5a0b3c243860b1b4e3272285c29b0586264c150880b010e020c2ef8b3685870a6c161850a8a2f08941a4450b8c8235b44c84419891a03346c880e68587020c24682c30813034416e80e6875f12141ab83ae8587020c2ef848d05360b0c699864112f90b0e14d82c305420a6c3208d6d10110b0e16a860b091a09e40438b3506822c7c6d586411a6623aa041c40905360a8416184191b36020c28583750c8625ec40384870c160b5464e86ed0e5e1bc430c450b900a263a041c2a108320dd46cd882d0bbe0a6c1618ced010609e443283710c8626b44c382d513550dc604b84970bb209e42f48487080e145c39086050a161bcc32e86af0c8619041508d99101a1e143c389b306e2333411389a1005a0fc42e585cd072e13a468c486785d2325a432c3750d52190c44546a9890e101c32186f310ca21ba204cd9b0832177c14d82c319da0a840418279091a12ac65784a9079210fc69983e908121aa44318487080e1904379887110cb1abc6cc48638c822232354c8610c82125c4d78a111402182c1178d9901920e842448a6b0df61aa2430c097092e17a424384070c821bcc3578d99101e0dc44d1440990c2218c4b9897912fa25d4204897690c7125c06488630c822642398c6fd0e61218e30583f7090e101c37486fb0c8226241d0898c90c32194430886710d6102443149ab85d23632204c50d0811262e0c8819703ea18443154987935a08bc4c746f191d2154c4c34419905a0a84161829b083225fc40589930c16111c24382d5193a) (ReplayFast.packedGroup 6 0x132c25d85e3073208943a983d985ba0d321ccc8fb06a2122c26584bb0bc60d54005835302321eec47e822b0f52240411b806f00e6222c1cc857307b221846388243174524063d4834706a2122c26584bb0bc60bec3a948fd869a1ea616e87a890db31745d4824918f11eee26184bb0a5621b429347a986a2122c26584bb0bc61d4a2b9c4c70976156c1a887bf0f561e943e4875f0ae51d4e26387a9032e132c00582390976047c26384cb099e130c47d84d10f761f04115855b0ea621c23ddc351091623ec3dd86430f9221b43d287ab0aa60f541d747bb8f7e190c3dc47a991f61d9e3b286430ed51d7e3af854d0aa61d9a3afc7a90a9e1d7a3d1c2dd01a20c0447e45ef81a2184c2f74557899612ec2f1448b891e2402025c55700951036228848b08191d561a884cb097611442458c588097130c25d882d094e149402587550c821eaa3aac54d0eaa1e8c32087a48f470d5c32087be8eab0d4463f85ab0c8230b43d282250a221d62025c4bb0986149426585db06a21f243d487a30f760d5c64085130c021d540258c56992f0c2c1a54c7b86a2132c25d845518b317742064ab58c2e11f2552c863165e08fc5854557898e12ec2ab486d87e2302a382c86d156a1c145a4814f15490e661a8835308b60e6239ec73d0f81311e2de807110da210215fc2bf08f91d4e0898753044e0a84432823f17d331045f481a917a531060cd81a3182930e61538303069130de60d8aef036a2fba480c4551201302e1a883530086116c1ca4be38c7e1f2a38dc45b0e352f6e1aa835319492ad64368ab516d604f45da417782ee32da268c64709a109f6117827c89a3134432087c497a30bf41a44b5f8f1e0d5c3c9440f8916103a52bc3151209295627d854309a107d62a381f4948b29545228a57034e28f2522c19d1489295652f8a3f03422952531ccf505fa32e20d5cb5f0356069c0d68a62835728fc0d58a48974313a41b0487d81d621f2381ca29086b18c4517418783f2061a165c111021e0b2a083c1070e0510c62188435025200aa5bcc435084603025b0c4bf032929160cd8a4496bf29ec52f81a914890666159819896a309a45a7c501025d2ce6272817d023114de0b8853694b714140994a51886a108c0614a4f8a0204ca51dca3b14b628fc09d8a4e94772ce451d814d14a12ce60a08139148514de28080210265063629b818c965714140974af7804604b2565c62d12d12a860108130952b00840964a938a0204c2398c7310c3129c6468863111b1264e00c899294d714140984a618b32291e27a8514935b006c0e98992935702cc018499389f204924c7c6630d45262e28a87018e021a5a20ec5051989097612e8a7114b60544521424b849609345cc425d84ba29840aa8a3e84bb05340ad8a4684b70ac41368234816f097420e825a80ef02dc03b43d183da06520eec54103b907d60fa8194876f0d8c1e883b6930f261c5958b83048e30da4c3c987164609345bb4987847e0904583497f92fe09341208b7892ff2e1c1238c3892f32ce45d0824d18b115ce1ab83d718f50da62b9836907811c6e021871b0182147421c897786c20e521d7c443075d01e603c800c92eb029c18280f48823023c2478455081e1044276835f008636024b9c1df03292406047840e90db21b40a8814502ba2a4a436c86d02ae04fc550486d90da2a52420c84117e62e4c0cd8c1e908321040ce81a716b521065b581a117b5196e44e865b108224ca475c3c30b0914be075852e9117019c03983c290e708ac1a44845827e05145b2473d81f61cf23cfc7e301f621121edc3db0f3e2e6c0d58b8c8f3f069c0d48c6087b72d9c61381ad18310f6643983db0f460f643cf43db87b60f543d448738f821e841e987ae8de7000c15346af845e23da12ac6f30d5e0952433c18b10cd21c65af8ba9033e2dba436c14b1681219e1038b4e82eb05d408b425384a621b2432c86510ce302c0cd8b7890cf067c0d18b6090cb2f8c5e881a916a109f613e8b7090c730ec5bd824d164d2186623860118751b1e28286c6905b122c22884a8904b189c31485f51a41207e02b841506761c7a405c7d1082a201625e84cd0bb91f4625d84cb0bb9118623086f68f7b130c26385848f6f12dc2c24785891e10322eac2350bae175431247798bba13b420747418a7e0e9239fc45307351cbe0ca85470a821722395c4bf0a491c8666884df03091c7e6538d5a8c2b020c30a80f48dfb227c31446f180b20032360cccb032d00f601e800c8af718942bd862687c70f8c2ba85ca86e3015c1b846bb85ba0d22358c61306021892356c0d501e51aae1b5805b07851aa60d48b568ce713142f0407d808a3652001c07d0c86000a20ac083014b015c006400380061ef43df807d014a015c1b88631144d029600182a100962bda041c0d3014203c2001c2a10106000c05284150bbe0a8441182dd044a1fdc16d8553184a31e46688b99048e066c61f8bf90a2f0af41a444158bbe0b7459a82db0fed029604180030bbe01f414d808705ba2cd416d83751a520bfc3588409014a340411b8111099600321bac0fb10b1000e03e84810882020c150829b0bbe000c0438c9d0de61bb4357872f06ea10541128b1f0a2e2cd416d88f68a2f033413c82cf0676095407880f311ee066c318843b1632262c4de437584f20b543058d99166a))) (q (q (ReplayFast.packedGroup 6 0x1bda1b4c371108e23ec46880fd117218c446c87590eae38642ba822b07d617242e583a309be355c295862308ee0da21b8c8fb11a20edc45c87570eb218c41b888d8876f0edc31f88ca875b1b541d644818dae0eaa069c0d301dd0ede3ac875701fe1f9431e809b1a92233465188c30902110402688c706ae0edc6bd86dc8c7f017c23688d101fe18fa236c3e908d918fe6ba87e48c7b1d643ab84108c7718ec31f863d0ca628b231fca290c7e28ba70dc64f13ce18dc4ef464f8c72193c3288a2a8c7718ec4f04e198c86191c46a4e178c62226a70ac7870ef61f1420c8744931f263c0004e13883224fa708c6430c822652707c6471371371e0c48183004204d2106cdc7041a084446d4e0d8c8618b43208a2a80f3026c691401d818a030c00e80789c17174c11a43ab86ae0eaa704c0c9012e0ba4076469189aa041c1ac86c90d21381e46d864311bd313e2a48196847b08f45bd8c3f049230ea11ec23d173208fc627423d847a090c5c54d85893e03346c2427d822609f25b9c2d3045e044c5b94d47853a351a702c01b03760492701cb63170a05145a14e01819a03ca6ffc3230522260a6fec5490325321e1fc83fd0bc517a62f4828904c111b602f8c8708d211b41e18dfb887203ba231c46301d937c630986229b130dec1ac48dd8c8223722a5c54b0329336e054827293bb192c31889dc938f18c432589c698e3192c6f846f38de60a921dfc479077d311e1858d88857b034c638426d84da07ac15e8cdb03251d760398c4686e70f4c1b9449b89361d721c2c443070934461e58d109bf3049c6da4df78a0a16126fac00b012137ce1ff83fd046d27a632389e48c7727a431d89e49be318c44f448038c62191c41d44358c8e10d214bc2970502200a6c2c3fb1b0937be63c8bf9033e30926f6c17d0b990c5618a857a9bd717dc1838628994b0fac6524d4f86ca378a47ec4271a9d1f7e47e8624852b0a5c14a87de841f083c3fe82090fe937a636286969bcf044408682769bcb050c4c94de380c215e43884de1804604ca130c09705e6098233cc0b50cf20e0a2b0c3d306c6013c2b0481381f6204a6efc3071b3d1c6e1f8871a9bbb0c1c1a5456185da158404446b783160bb435b86e88db70d5c36d8d7c9bb70f9c234846b0782376621b86229afb0f2c6be4dd7824e17dc18d827493d723ec15248bd917a27ac28988c4917b143c28688bc9bab0fbc2ae4dd382f2045a6e8c3f10b99373622c848d07e6129236dc6db1b99373e1ab8dcd888a12142014a15942a15d42bb895a942b28542bf8966955b0d8c55643e188ae0f842524cdf8a960e92654c315195113a61a98cde872713a426f83928c5717dc18d862a9b9717dc18d8d8a9b931be433e4dc7914e082444e46ef825206121c6c3e507191b6e37086ee876b0e8436d86fb082e0ed26ccc5751b311c4e25a87129b8b2cbc627824f171534de08f81808bf7130c26585fb1a6d2ad626584c706aa2ad268ac3551a2917ce13a826f0be608e263dc48f18f610426e1c0730955314e1ae8c529b8312dc25f85269b7f137c0c44617896e12e430b4ceb891e326e2098cb319d60d7a55dccbb09e210324dbc12d025e009c283440f81be103a28dc44f012602d217ac1890a36326a178c2f505e20ba44cc42f5936e0bd44bd4a9195222aea64dc1890302140464d4d678602359c254438b87161c9a6dec0d908f936ee213842904e51a8625b86a09b73174430b84b71b0536de1838728952302c40598a909b6b09bc13a80a3047136ce2768360964b08fc5924db18bee18a26d7c42308f936b62e98d6299d7139c274841295772cb40578aba881f1144675840f094e1cd2399c4970e6536ae20c88b29b4f126c23e4da38a82064a6d0c02d00e91bb637684649b3f08ac1a542f79b3e0bc417b893e9b3f26dc176896a9b370b7418088729b330fac1e24d95891e35566598d54874715d41d14cb1891e11f2425c57900c20f123bcc1131731147624783e38ef232c21d1c11507c611dc1d1851d1095364e1808ca08d6f1adc1574d9191fa18a26c7c5770e0d363618083449a9335dc6a44d8180be328a6b3c4271209358e27785dc9aab13c42094ccb8086116c6658d6e86ff0d9c1bf4d2f83160aba3f3c2970502202210ac29b044a34ba107c20f042a1f9a6a6c09101cd2b8e5798ad703422b8a69dcc8f032d34de1a983fb0879033e1ff80ce9a5710a46a64c91884e10ec2fb8c909863108421780c090e321c4602cc310352066c6024c319862068c5ee425584aa36b2694c4b7097e14aa689c0990101342e210842f018533b62138d54999b027401546eb99a20622369c22307d61012225c4250da50dfe1cd839509c60d8201cc44b09120d5c01bc6eb06fd000601b800100711cce06487329997027401f80c086270c4c34e4673896e19ca64ec08715590c6605383191925321e1f484a5084a10a41e18c8188f203ba1dfc469077d2ab62218aac98e302840774605862e1812055c19b0155316624682c280ef007c03b49738a8e25ca62bc0a71a151c662238c9c822b127438c4105820a0452616c10f190d240604d8d28881f114420748fd8bea17c46908d190c4d222e1fc848f10c30efc23e471d87421c723ddc0d501dd1ea61a884cb0976123c62c43b787420eda3a9c64b0ae7190c3ce4535819a14d21ccc3510916) (ReplayFast.packedGroup 6 0x24c4302889d04f223dc05c855f0aea24840278e090cfe1a0435986e104c2106c25183b88173190c47b80b90cee1da43b380b504e224c43028279074612e427086af046a2ee21d1c89d1a4214ac31183a30bce2484130804f0d6a1a0c70440b98cee24c424e861b096a343c2b885f509fe1b54235847308f60cec18680e710b203ec35c80bd017210f2428c6430cee24c430380f1016a18146cd88f710a204bc59584b5097e156c2e34851816a19dc13880f10c86237c1738bcb06760b545e146078cee25d2078c67712620c2c05a8271129609e44ae8221188e362c65483490c0e11ec21d85e7059e03c4428885b0c8625f242dc09711ee1abc69f485190b2190c42a47698ec6190c3b441b381ea03cc21d847b0365207e492864312511fce1108bd08d731fcc32187f68cf313042954677816a181447d82a68ceb19043fa451b92521904493444f921e190448642af91da190431a427191da190c47441d79a5233f205ac1d7103e1cb414e80b50fee190431687f50cf21fe205ac0b503ae207c3968d1704e20abc428862d07d2216c33b84aa855f129c4168605113a09e4320862d0d72113c01780870e3219d428d427198b2248205ac1d7103e1cb4302889d04f220b42538d1704e224a44878859010e1c64223802f012619d405a4271903e1cb40eb8d17094e20b4302889d04e220b4302889d04f2190431682af0d73249c49586799a6619de2358db6855f024c253844f005e0aba227cd6d12190abe28982af070b0f242f242af889e021c33c427190a6213c426848707960d5c01785130709075e40f872d129624c42fb83070c4a11ec3038db10abe0c4414e8605113a09e462b88db125e1fcc49688f310aa113c6e5857504560b5404980c911862474176804f01da19f433f86810d7219dc13882af055a075c08b8ad516ce10740d88b4683af091c05a813d029e075a46dc5f7060e189423d8c57053a190c6d4481f928a1aee6b688da8c0b181414d872d0c8a207a302c6bb11f6181246dc6450c9224ca40fc649126635b430246bb8c0a20b4379460591b618143b28763082a181449786450e5a0a6c150894b125a089c46d86bb13011816498864b0c861cb415087f7103e03ec3028858903f190c325872d05420a6c001876b0ed2207c4c048db91b60a8414d88dd130a24c64c486430c5a24c24c4cd5d125d2616180830d130326046d4892e9303190c474885512fb106447949759296257649986431259252e3238641125d236e4a589eb0e5a0a7c322872d0fee236c319893691b70c7446d494b8e5a25163258645125d2376416800291b703e442c48a3856208d2380c8a30c96229a348cdb10bee07946da43b7809207341d983b7031d19c60f28a6a8a2b13dc0a585150e022a1232ac59309f20ecc02985650d8a19c2019c017002213641bc803306b104260848049002e1952083c14b09ee0dec00884d90d22041c2a8898a91b30d7c659836091ab131427382df0bc6123c0688cc08d1b1a842ad44dd89ba0d6c346810490d70a742fb8274901308d426285d7019d0ad6066849f07f6361415a8ab48eff15141d246358c6a2604322899a8c6b18d4404877d10d61dfc07d89948eff1234657898513361df4435877f133a359c416897d132231641fb8487131226346e783a10e661ba2465c82d0de60d2a3bfc62d13351df6465877d0efe1052465c30d133a232c4cd821d0c5a2672465c6311329231e69580c48c6b18d447d89948c6b266c2508e10871310f41c480c487af18d431b88ce859313546c440d581aa184c18b82c8879f0f3c1eb83cb12b90f3e4a783cf1295118634086e10cfe125c1b1804f08c20eea366c64313d10ff61fe82388cd319143e440338d9a19a401948c391b635b446e88de8893112464a8c6b0b1e31b2224cc6f18ea168c63b40ef80ce03ba055c8c3089202ac5ea48c396ca2e540cf8b54916b017c4ba48b185fe0c1411d414782a6051c5a2489380f6323417d82388b130c1c2fb8d0d0b12189241bc2b704711eee0de85648dc7026c3dd46df884e12a2342c6b90d090076186809b1ae203d4692842700391a1630582d71a5d118e24b86df0dc61bdc34284628eaf00a4098403f813a00fc28c46dd8c260b7a36bc19505fa065a36ac7690ed6364449b469b83da14046624359874e0de41ac464f88b212b2133c52d09c2099c2e9852709fa0f7622985e084d7164c1d983dc804f10a413580268c7718ec3278e1b0c9a18d44f1402799ae04cc013843c8cdf16fc67d463f8ea618f63cb86450f89138e27189690c8a2512271c64b0c86252201cc3630071124631e849109c6090c593463d96162e641228b7a89c72cd4248c24f048e30fa232c8930c5a2252220c8370c5a20d21c7c38f0a590ede029866f0d3503de23d80f686e3138c295436986e223442468d3311aa231c1b487e506e2234425388c3089a316441688cb119a0d8c242835706e602bc688437186d21f9407f88b901f6211c68b8e190c62236418682a71b3d0da647d88d106e2211c07e88b906d222c414e86311c32377c46c436991f623441b8884701fa22e431888d906d2366c70c436991f623441b8884701fa22e431888d9012e18f4466844107ee120c24888b50192182c1b488cb1c3208ac46383a10df2119433e8e09009a013c69388ab11860c2c6c583630bce)) (q (ReplayFast.packedGroup 6 0xa1a14cc28906120c346b6862d12dd0a26184830d0c8218bc4b8428787960d8c1fb848506ae107a02bc30d0612015c400862d0ffd09f6186830900db190c318897080af0c14184830d00ae24f449d88a10c6e24e202bc309061a015c4b88631061222844b4405786120c3402b88a104fa25aa02bc06d0542015a036c63700d909f6321897080db026c1848ca3073201b43b88d771af2015a036c45900da193a13ac3cb12a5079e54c81431689015e17f8309003a079c02b811102161d2c3b68b730216044419d827c83cf0c24186801d09761d3408c81e701ca0ad20f4c97f1659079e18482ff0ede002c26588b116e5015e12b830900ae033417f801d03ce026c2088d770322045c0068d13046a12e4262855b03d203bc12ac2db015507a62ef833d10e1079e17f8309061a007412b849f04aa0cec08b81e703d22004456827504fe08bc08983f9091e2dc44ac82350aa612e433d8b8683d318b4317863103d225a212ac057019a0bfc184830d003a356c0f382d704ea18b4317863103d21fec4b08953114e044c13f8447010e095213ac9651002121c223808704fe101a0f4cd6d12d9079e4a1862d128104ae09d8c12816f12346b3405d80ba0c8205ac09b0625025e18f8534806f07a40f38e00803b02d404b8037003a04ac4888641016d02d600e80b5006e1234255812b07d2248a095c62d012d02d604b8037003a23ec09580b50c5a1fe2095c385003902d604b862d003a20b41b18097006e24ac6b68935016a143464e40b58756025e01b8937012e18bc4994037803a00dc35d872c812f35b400e40898dea1ba46e74037803a35b401b801d016a022449984a7105a156448c844f0a3615341ab835d18a9022600e84a7089e20b428d83ab06ae00dc05a80890a5a196c6294089803a12346b384a7089e20b428d83ab06ae156410e841b006e02d4112834b06ba30441838c550b4e0abc20c88f4806f007462c812b003a0a2422c87f7011200dc05a827511da0a1c04b42758852109c6db83071b6209d430881e51bed0a2647c801c8257007447c82c30512022400e80b5084e10a422c867505160a64157889d1b6e0c1c6eb82750c2204ac2c242c3803a02241dc82af1b6e11ac16143b9803a022414588fb0ce90eae32089168513022401b8deb055e0a2404bc225113902261158037806e02246f588ed0a1e007201bc01d094202d423d8089090610f430185ff1bd6364c00e821d07da0eac24b8461006e0ee404b828b009e1fb43f48e0906c619fc37b83f7105a1fc201bc01d07da180447088e51a6620b4471847f006e239a230c01d1bb636921dcc8e505161fba044c55f077215c42ba801d094215dc46180890c0617fc300821d016a20b41a583ed05c20c0418384611212244c48d88e506ae0a2c3f7864f06ba16dc615446188c6241c42788e311e2013c04b84611c11118e2c3846310a62134244803688c70e84249804f012e118c48588ef09120fdc30580c91b923822231c36308c635f22c3c8e10db6239a044c01d043a02d442c8921009e0d2c1f682e106020c1c487891911ee23b41b183cb0192025c04445718906007405a834b060e0abc287c27f11f61fda241c641016a10f43fa828b1bba18d223dcc97118510f647d801c8837190442b43b9803a02d41a5830b06020c1c30f85871ada0074253882d0abe146c22782af0772169c499891705161b6c3fa891f07d2193a1dcc41b003a156425088c3094e0ee46878525096e31642c2441b8c0216ac49943b9980606c40da8bcd0d8e2be21d5c85910921f3a01bc44306ae0f2c1b180368747173447f85ca803b0074498439f898217e4139c23904e50dd66a2803f01320032164c011059100764a2872d129625741158375128a1cb405a801d10aa0c341a5401d928a1cb400e80b5073e37740748980873f251439680b505ba36321bac01d0d72190c4a2894b12ba0dd439680b5061a367a156c0870e3209fc6cb4271977a05445d84251828e2a8a00ec3b904e2230c4a5892d0ec602d43b289450e5a007442a83a3125e367c183830111d209444794271877202d424186470c96190c396895d0ece1da446f801d10b208ac6cf834d05c20c1c18082cf04e223dc117860b01920ab425186bd0d7e1b643418e09009a013c69389211232243c5418d99103e0e7c1d543b9816a106c323864b0c861cb41dc89328837106c4a5892c883702d44a2872d0773088464b426197662b940e28bd481e30ffc1fc84751a9902e61348b2a816f0fb449a40b5883603c405b86770c0a227405c892f0a1e24b405a88e90836230c13088550bd21ad434183b90879098630280b50836098421ec677126102de33b89310c86106c33b80b50c0a10f413080f11c0e21646cd8279016a23b4302889d02460bcc47b80c911ee182c35782d51a7a02da21ec6471265106e05a8605054502e605a8605054603c433b80b50c0a22741388e07024619dc05a82711262181c0788605113a02e449788c304c221542f486b50d060ee61d18e091b3623ca1d1c04d009e24742ba8d990e2211dc6ec40b98cee24c430380f1016a181432188df04c221641d1833f060221445a780b8874703c430383a3045621421d1c64311be02d433b82710c0a24c4130885905e62d3c2518bc90b86366c05c4261819a0c346b882a6817302d433b82710c86) (q (ReplayFast.packedGroup 6 0x111e0f68190888b279c31689e48887058c05c443f84d207dc57b443d82ca2a8221dc167196d107e0bd8cb6883b13dc70242bf837a379214cc299057e31c44f0441b87f2177c52c4417802e00d2206c4211b5d101e09e84028103037c00680dd010109ae1d3826a880713e44d68de90ac90fee2738c8687ef12d425b858287af0fe465842998c5a0a621dfc24905620c4a1ddc4431a710ee63198649145d0d6632589f4858310dc31083c0857f18cc14c424b8c8a2722124cdc50492092c59a42499b8a092c1248b0a831b0b0415f416982d20632135c35906f21b2c372826a86b70dec1ad40278876009a18ac61306290a061b1828083670c340d943b5802a137204fc09f10d50d6626c83588283067c0a040b983f202e21ccc26311450e0e0b78b5086e7173c670436188e20efa16acbdb000d0a560f68cc5097e0f42148c49307690a06221837284fb12146c3427185220a5211dc48f06c106360108670829b2e8439f87ea829307ec20e4141836a01240c6412b829a04ac701814102922daa0a6c23b04e205340aa8bb484772d0c5a0815b169104ae09c813f025503b60768bcf03822b72076c1bd03762bea044c0a70be5012e25c8d6080730bfc02f86ac806f190c31687c6800f001c01c400b888a0fdc24983630111001e0038643009600dc16e80070996002c31687c706020c442f7404b91f600dc3aa82dd009500de003803701da190c3c340ed9ada00dc3c48641000d02d668e843b1a61026e2888382800f00dc3c5809b000e02d43a4823b0f8a001c01b878b04fa184c0768c4701fa1e7213ec3b90f8908ee47d809a800f026c00388fb0f89001e14080370f16026c3ba823b000e09f43a4806306a2122c3ba84cb098612ec00380fd0f3a0e64001829d0bb61d64098878102462b7a13ec90119322f8c3ce423b809a013c371874881370a0404d87c50e8600dc3c580fb01fe1d243ce82ff1a2e324c21487a9099612ec2ed87bf0f021d0c3798df5010e09fc597409b8e861eac1d084a70eaa1dac3d28d9d0f7e154c1b183cb089a0d5c2408d870da209f2025c0d1091a002c6a64037806e00e402587c5077608ec3a4809b05aa0ee631887ca85ab08ac1dc423b806e012c3e2803905520d44265800b097618c43e583d70e86122c1f685db04761e0417482d5045e30fc621833b07310f5e01b804b01f61f121ddc03701db012c26384cb099e130c25d84d10f91012e6b6804a817b0a746ef403787f635b432183fb017a00dc06480e900720aa4140873b0126182c11587a70742122431687c707ae03b46e58e1481db03a41408493098e001c0c980630ee6013c076867d0d021be43708417146228cc0db83ba87f7012c05e80370c821cf2025c04b007102f601c80bd009600e41cc829d006e03a415486431c2902f601b8039017a0aa407486431b9a002c3e38e1507db0a742c443d785da0ba43b98dcb0ef502f601c8dcd006e03a41548399053a18dc70a4037817a00dc6b686430e8902f601b8039013608ac68b80cd093e0aa41fd83b9156a123c37980bc8773345c691830d08520d2c3d486f280fb2fc45ec81a716b100de01c82a907f600dc24c848d0772087403e43b98c821d1a01bc0370e8a19343a340378072345c04d83b90f5200dc00180bd899612ec2ed82a9001608ec08f8df5062500de01c80bd1a4610ec1868d170c521ef401b82a706950abe1eb82ae817b00e426183ed09760ee4263858109961ea42ed80bc87db0ee43d48039093e0aa406683fb00062ad411280e506990ee601c8d170552131c26184bb000e10a46918c930b020c2409a83b9044a0fb422e8003008a34da1f6c4291a46033424f83fb07d90ee6066849f07f60ee41f6c48f15690ee62ab80bd8976130c2938d17098e15543af86f318ba16543f3409b8552002c26580391a2e08ec24f83510976122c6b9809b061a0e642fd8003067602f408c83ad8bc2124203ec0cd156900e603e80390c9219a218ec48d063a01a4255431d994610a447c407d9ada00e403e87530f8901f6328863c807301f43a9879705021d3c3ce8351098612ec0038039094e20b439b878d0a56011c5af8513005e2b2201cc78f0c9e129c41683c907e61e343c987990a1a00e203ec28106a20c743cc807d0f1a15cc3cb878f07e60d4426584bb079615745af85db18f90eae0648560863b19043ce40f7863a33fc05380f68703345c3be405d9926017465140db81b61a62182c48907ee0d5c22187330dd2100a140c2810f2219143d942818f660c1414087b3091a359c31687b485030a043d687d10f660d4420683058c861eba140c00b099608e43c187b3097610042ab83050eee0a041178c3b00061d4408c8b7b02261d82182c7b30802002c2658239060a0e046fa864311f61eba1c0c4010aae12ec08f831390c62a94120824717150c163c1800b099608e420085570f66131c25d8003053a046439c80910922021c19d8b270c8218b459b87b10f6a0aac6e5819316310b0e2a083d0856b159c258856885330a646388a2c855f235c32688d28533191432189e2851314cc32a42878a32116c6a5427d815e0e0204ac49307421bec1d64057861209f402b8969061a0c2413e80570c5a25aa02bc057060a0c24186846d05120a6449d809512da0fcc1f6897112be20b4256895112ae12542f68963087e) (ReplayFast.packedGroup 6 0x14cc5c885630242186c4aa83cf0432129c2db418d81da1724055801d0c6e368438784470622008c0f68295042a0c3c31d8c5900c5040663b81a9172d03b60808019015600740d580ed16ca308452e8c23001e164429984f900d22b944d681d3080e1a5434b83b10cce1b1466f85630c3a306401880af16360364070818d0d81048627c81af03e2264c34983da81db17fc034812108ce2bcc0768c77064a26b2233c01d03522e5c15f81bd064b330c34f8339043109b60d48b970a66119a080c101003a09b41928c21184616442a988c4864b17fc136801d0c6e040446286510aa62e52136c01d0c6e0e2c055816f00d20c945b2826d15c90c962ff8639171e2e5c5698b7d00220c9231cc01d0c9e18f231bc639168917fe2d383378b3a31da080c0ab021e00740808b65172a2e5c5a28337052a2b4c0e085ff03d60f6c19485e9069203ac54d883e8bff154c452433787162e3c0088b9716ca1634034816f15a62df4192c0170c99040600e81ab0b1a02ac31c83370a020a5431e8651020207ac1ed8325004e0d2407a80eb065620fa192cc230c3a043c60783450c6e0c9445d84b71942065a080ca5d169e06440808c0f018e0e0c2ff4651803a02ac14a863d0a0206ac32780270ca207ac1ed8329069203d4075883e8ca30e745a783830322099465e4337803a1634055816f00d218f4327826d981e040600b800f01660cdc01886650d0e040411f80eb181209b460c464f802e003c00e81a9189a31dc326c3350382184630882188c7b2b940d48af28c732ecc0d48bc48c6f0d146078c2318321874192874f04e622ea308c6a30cc626aa0bfc17f0a020764550441d8b5a1072306c01109aa181e20b860d14c1181609b81168c07006468282be88cf0afc6f484668bff0994680458f8b1e291a28ac4d30a2917ee46e834c8bf3184c3138905077a109c25245f587e20dfa2cac30b069116264438589111d15362468dc28a2317d4496854d122913662ca889a8933144424c819b09b117d62a78553140917ce2a78553104117be2a7855313950ebe2a983ae8b2b190444c447f956230741bc8c1a824b04946f4856288df062c4bd812311650a260e9828888cf13e43dd442f84521652146c323051909ae008826a86b713541ad40f188ce03c2013c42f004d0d86007847e85eb11bc1b0418183020bd21c4c3110d210dd622d83888513006c144435186a20dd22f6c4e70d1915ee47d88ca89d313a41cd44038766074c201427384e615ea2f4c00707d60bc22f3c63313ba28822f0c1930155176e00386f081a7034c01c4001895e183400040c5813a00ec06245078a0e1d5a0c0c10d021606022dbc6490c9618cc51545958a4637422c4c357110115b627d87b70e290f4e5728d1f17a900be1e9802e88d711ac36f451982722e42231c3eb1095113623187de873f0e7c4ff864314050e7e50186411ada2802190c3170c26033424f848d192602d4700842f10c10b2e2a9854f117a282a04dc30f073d00be226802f013503ce6ea8aba814f04440858490807316dc2b685790aea00e402f82f707d6165425e810b021e360421c80a70a3211dc23c80f305960c84115855b08db095400e403988da00e21e0c369078216222e7c9dd13ad0a3e5948b7f048e30d2146c271051e0a343f2446d8aea16da01cc03908da0a6201cc05f05ee0fac01c85948b6f017c1f583c50e2211e46fd459580be00342ec8c810d5500e606f84cd021612f445a80390466017c700833b0bba0c4a2c4c8b9116e18dc45d43c18ca218e4469419d83362fe203ec07d033a06841e0419d833a2e422c3c235097219e22bec2a11af10dfe021845b1ade31ec1bf4573828a10760dd8657083915c600784f7803213dc32e456997ee070457042f786aa0bda2b3ccd30431067603e819d16d10f065f8819b18390bc61a983550782001a175c2f110d221bc1758894877712141dd41a7834e2df45f3819b181d069e2b38bd3034e2d4a2b3c1a1033a2d8a29ccb3f168206745a2450f8a1e2eb40cd8bb28a1f069c0d08baa876f14e41db42f786a6146400342ef8a1e0bdc42e82ef112914462888afe8ac306ec5d6455d8336305a2abc11310cd14661f583c289631464258450f85ee21ba258c4b116c5137626e850e8aab171c1f88d288a6b14d405780b1155114d654680b31625146e5f58b1904822f92287c50f16cd14665f48b53033e2e1a288c499033e2c220f4cb2503d113f627e852a8a1f309c0d18bd68a1b12dc0cb44dd89ba2e6c0cd8bfa89bb067c354409f89ba027c59044dd847e090458244d983462c72258cc4117a5126658b8b0f03522bf213ec3a104f9125e41688fb01210abe1578368892b04bc09885f719b502a60548728873f020c05380f501120e7c662449389163864468448b9c32190446744838c260b32240c0310d1e264a23fc4d702ae322a23dc6331411085e3208649129105060cf81b5042e0502055c0ab003911c64178641106109ce30786110afa1bf2054c60f0c2617dc6da8deb0a0a04c400280a904e50b9e173885c88c7183c3088d190df90ffe1ff8aa280f70c1c03d8dea88c30a6c6fc43ed8536375a04fc24d16e901ee14e809f07da34341a5807b02d202fa1ffc3ff1785115622a83e288bb07140e68bc6889f2ac40a58c1e87ff055c5a243fd87fe0ff2202c3e90809))))) (q (q (q (ReplayFast.packedGroup 6 0x4c10581af062a0ca460f8059030e2ecc1a68dd102f213c41a2cab11836041c00e418782ca058c0c34329862a10b418a856f080602aa18ac5770531084e05585470805082e00a8013085e07be65d8c24836306c409c8145172506c65a28151178500ae5f881b1178100560f78015002600ac08b80ab0a8e082c055802b003a1c1c0f983db06520d2436688b70426085214ac6530d9900ae01585fb052a00ac055854704170f84383402b8416101c10a8315021612741a6817902c6000c1a48cbb1956047c30f8d950f0a12ec06c8d59084a10a4445802a866b30f45c882471661082e27d820b09ca05ec29284a7069a08542d38c4d066a1b3432089e0841702ac2a3831504160d141f0c8f9084e295c0cb4345891a02ac2a384fb195a178406883450c421794254842109350d16309849d0bf234b448243158b2a085e0558547045a1782105c547021e085431f85a70b5e31b438381970afe0c5429083f483df0054009820b042e07bc1f0840707060d140db43e189ca1c520f7c0ab0a8e07bc0f98431091a0f84203834907050f8627d852d07c21602218c1b70b4e124c5ca81391789085e1058217086217ec1c1840709f613942538524886306dc31d8445080d085e055854703e6085c2fd8383080e13ec62c8580842f0d2431d420b87ee10bc08c801d086217ec1c1820b042d10c60db820b00d910be38380aa880f169c2d58c72824b0c941ab85ce81db17646514059882e02aa00ac013024a016424e8575002a21cc30f834d00261dfc08b8003091e0f5c65d80d91aa9005600980590aee049400a8d6d09c600741048207080d005600a80711bd900562bb8d6d09c600741048707085e13c409b858d086203c461b844902ce058c00a80ed06f618044e2443180d2333c2e64059824a016408b434591f630e41a640f188a22b840d88ada80b3111c092810b002610b42e683f107d60d3427880070542000c0bc871f01e2123c3bf834500b21fcc218811f1976185c6de8412868b047c64784b50b15061e0c3834488a306d42b04449950e06d455544479ada0a62092c0130156151c2018124882f07cc1a444038dae21ca136c1830a0a371a0d5c37b082d04966b680ab1b1e0a62009c12504da004c0d58402858f309447c84510bbd06ae61082c70bf6308c2c881ab07050b1e6108c230b2206dc0d5cc2509de06ac6b14215842a19143258a28856b0b1c15a4125824a004c2e38445996e10b60bd834c824b004c1368d6d024a100a0a0c141080f22dc0a086431171100e08e8c24824b171c2e48c2102fa2ac40b38bb3003204dc61185330b220a6430d812503a601a4572412589f204921e8c42d08e6188a1e7ce19119d0ee618d8db08707111432283b8864b271c4e042c78c9611ea15ac9cf0c622722136c01304da045c00e85c70bfe0ad42fd81b71976364c69d8dee856b171c14ac01d19760ce42f78c7884db333c00942158d9a277a108c15d02862f0a0f3c9670c8625b2036c06d159625aa0dbce0d0e0506ae6c185f10c450506322864b11a1040e28588348203360c31140f581ea2b040ac8c4a81eb05740ad8ab881db2ba4626814117cd009e2b481b7036a2bd200acbf318e605045784013802603b400a401381da02ac5b28013156204f45d98157183e054c6078103026e297c28080270d3600745728c19184203d41a4832b03cd03b6009801d01da084408085ff026e02ac03885c90bca085409c826d035618da10acb95042a2e42136c151035231ca0d5c0710b9214dc2808aa103d60f6c1a48db10c3a279a076c01d0156004c06b812101da053c0ac8b7d020604dc0d58501004e0a5410883db15a62e5407a834903cf03ac2a988748243048454c815d172504860a8814f1581040e0f5838281af079c0a781391545004e06b80131562005661080710b92040c60e4013802617242ff80d7003a04040768065002a2e545c88103894617942884015815606a431e8c6d03820ecc251833904321a8c34f86a50d4e196437f86870dce26b415a810307be18dc30e80ad06de00841ed804703d605b41a68946802717fc06b807115322b0c19c81a909b61a2400a8013158e2af42058a8e81db2a640d48ac281af00b405580ed003a0484178844904da30745b28c211846307c1be800f09b6163c386866709ee00d431b801701ae2b92136c44905e200b4080826d172a2e4c5c8853309a613d41be8a610e12330c37f82bf0c6e035c56981c10766159206bc10f052a111c1e8870f0046062406b854904ca09a4163426d801e06a46368c7306fa135c53084f70e1a18dc33384170c7a0f443508c78824309b45b28c211846307c00784db00d22b9400b83250e1a199c0908034864b163c090c36f06f60484612426d803a171c05585ff020209b45ca8b9309a601a456981c1031a2e3c19c85ef04320d2435186d70e1612dc2c7836f06bd09b600e81a918e6135c0348af303820634633833904321a8c3858a6103db0dbc39a8c78831b0dec30641218e6a306a076c0ab01da17240c6801d035607b460e8c2114ba308c2c9853308062b9409080c7091a0856251851083db03b40c6801d003217242ff8101057e1a543338215035214cc1368b9108060ec40f68ad2842b31b45ca800f006a07c61b783790e4e319a0f6c2bf19861a7c34b86c5037a13e400e80ab0352) (ReplayFast.packedGroup 6 0x4c2d985b50b1a33d41088065008a03c40e5801d00fa128c50a8275129908462d885b5042100ae0158c1c842333440c241ff8f3e233a082c1050b5e16a460f4105983a16ac635403d807a00a2046cb93020a319201ec01319a2015c00985b10b6a04ec0ff82990a76156c25d84bd09ce06cc0c18003091e326c046803c83ff004c6688057002616c42da818502d606ca0d8c19b17dd015e0098057036207fc6c98cb883ff051c0098057036233d46548cb8836300a402b8013036207be2758ab2836307fc0f7801300ae15040d8855a83df07bc0ff813b036507fe115829883df00a414c80130b7e004c02b8a63069105ae0b58bb302d6084455141cb99a2004a06bc5eb1069015e0098cd100ae02e62ac801280af02e400980570362035c1a680d9000506c639084df030f01c42e540d9803a156c522853f0a7a1a841eb80d919d5035e0a380b900ae004c14c80d700d20194390813f8b96148c2f480130fd600742ad813f099214fc29e88250582188a09fc07d094607bc09e833908fe055209ec9c10796274206bc0f10402138a05cc05700b308a402c40918012024202bc0b900ae098406b8177036603c40e582bf08a2364c6f5830d00d20b8409e84a3115e210c4598e09019219f4342801c81af07fc18581b28173015c130822b043e02e40338186817302e4454405780ae04fc06b807100ca06c40788201052a128c61185af12cd0a562cd84a312cd04fe02b8013027e33a425f866e80af0984009829501ae04ec2de81b100ca03c4100834900ae128c42e806d1b2637ac4b48e1312710a56115826182820a5413080d709c6019407842bf97662f540e38c22852b0504130820100ca035a0d8cc1d0a322f0209dc1b11766211460f40d78276035c5d9426180ce098209fc06f027d09860c384e319ca004a0afc4e5198d009e01383d281eb03d460f8c0f02be2ac2090c12116ca2ac40ab8c1e84a312dc0ca421580d21722105c1bd0cae0afa0e7c1cf1531079e14c857709c5073e0828abc81e303c413041b78b2a05020d9ca710c8618b4469416b889e05140a18ac082a7344c6a1413b81ae082c5b241079392190c4e64029805206da054c307015100564b98d93185a005203bc8330c8620e2014c641086a18bc51640159b26041a009c013002a00a402cc225028d00a608b801300e6085402c80150026087c03b8225027600a40db413b8026005402c8215043e01dc112806f027501de192832b19de05ac03b80298a0a05245958131060e17dc014862508ee150c475413b802a004c0db83cf1bd607445a7833f02a502e632388a680ef13ec162858307ee15143ad852880b3004c03982150026089409d82510366004c19289730656085400a852d0e2a15b41fb806700ee02e400e8e19060e0c0402c851108de2fd20d9c6410c8e25a209dc015042a004c12881e7036e019c0378225079e04ec19f80b912e60d1203bc365039e06cc05c83c3067e0c1c310846908f204ec073839100ee354a128c215043e004a10ac015028f085414a86410c92278209ecbc117e2071c637413b827609445dd413b827604f40a38b7c82772a6409d8ab886570cac63685a118d50cae2d285a918e50c961928c6f0b2231b2192c59b0b4a31da178c26902a5070e178832482ab19141ac40ab815631941be8abc8173070c0aa40ab86ee0de45604015802a08a408b80150456005405582290171084e1098c72862b0df42b840b982820e9c14c85771656052407b816912e616e42dd815301720f6c00e831506520cac07584a310ed0f6e6358b9102ae2afa1d3c06f0b7204fc0a041cf883628d40e28a528387073c56d81c315c1073e0e781c9175905565768bbf038a2fb20a9c15317262a640af8b7c82a70e9c0a9815515810a4e138828d052620621d3cc4b02ae2ae21cecc7517e60734578432997da2e340d18c6082ef22ac32188a6815702ac00a8177065104fe09f83fe870f2d840974345994237f431340ab802a02ac194c0730b89016602c8bc484272e4c0d18bf2827f084c09f814b15310c561638af285e3271c31989f6858f2b4c0d18ae0849735fc152421795562b140e68a8684272e4c560813d1785072e10981cb178e070c5fb421397da318c0e38bbe83a30f4424e8db10c52109c4db41cb83a2072c5d64125824a0d5c2f34107989e189a055c01d044608ac11485c300ce084c0558c7717ea2bcc0e684e281570bc405584a30532138c0f7849d07a2061c1d3810d169e041c39185f7070e1c9a109c06f044608ac11485c3032a152c0c8839d096e12fc06882990a5612746f883d7084e10dc4bb41ef8496281a0c3c187178e2eb40e68ada830f061c22e81c715e9061e5fb81d315c1041e5c781a317dd02ae5f881a3172101665a281a3175900560098015058d004e00a801300b207bc08380ab082e061a105c13d1561061e05581071842085c68181b709f6168460f41079842085400e85110ca617ba02cc0151842004c0c3820b020e06bc02c8873196e37440fc8c1f0b9a2ecc27880710689041e1058187002a3084009821310e60d3465b8dd10886307c2e684f118362ecc0388315003a041c55843158e0e01a4130420b80260c540c38015002610bc1058c1f0b9a138c0a0870717aa01c40348ab115ca09840af81c9181e110c60c420b996e10ba0c3c0151842)) (q (ReplayFast.packedGroup 6 0x18c444c41678c86385a0afc06f017d055e3218e0e8207191c31a40d589421c9431889bc81a7190c318899e8143109c2f883e280bf128432181028073017c050803880bf017c06940b596562d3c2e3406b816a01ac06a414b82ce057a09fc137052504861e58120815737fc055413d82ba063209dc00b068d04960a584f6820b302c1bf40c98606118205cc3fb11a9024e18d8388810f143c29c40418da6118c6f180610af201046428cd7040101666f186d306d6011a017c1e31ad5002e00e800b1ada1564082882d0bbe0b7416780590aa6021c62c8641043a20b425388fb005e11c43ec8811103a04ec415402f8c8229fc540882d00560874253835d1906162404989b10c1600ba049c35713de024c4d240878aa6179410e882d094e23ec62c8a7f150200ac05c80870fae203c40d813b1051021e53f8a8100560f241ae8087190502e644689af1422182c06483a10e61021e043835713da268c049c3a10e32182c06486ec810f222409e887e805f20b425389f118b2284c06485e5079223e4214842701260eac4b1830b043e18a42bd855f07da0a4446686cf005d01660058d6d020a0b7447d82cf18b20164416802b073e15642ef8087141626a42a7860b027d021e10e882d010e0e7c05c8641134e255438c860b01921ada05cc4a70bca001c47c8429084e20b4185821f0af6379c1f6812506ba0e3c08b84f2810f2214320888680b3208c3208820801723ec20784a71ada3164005805913b627944e6881913aa2714043828080b335b418e800b11f6192402c806280170c7420785e5079231646b684a711f6191405c86411396205c4e1815713b2274c0498aad0bfa002a05cc0b910f104861ab84850241055e4ec8087102d04d64fe862f13f10416167810511f6129c416801d026a283c41e8a2713fa35b462c8087145e0a0450e413591f635b409a8609091218bc2a98a23107204fe30c8d510e3104d63178a0a82430d8c38e4105826a23ec25382dd105a35b462c8121020a18b409f8641144904fe32089bb141a27ec156813b0702136209ec08704f904ee1d08304826b35b4320838282530f9c2f24125863609ca090c62d0c8220ea082c62d0c82286a015c487005503de2a78553110903d652d82028173190443d40ab852e260a046c4b70e5501f606f80be80d707d435640638c8a20e202cc0f9112d00ae244839e804f31fc5cf81a317fd009621c85068047005c1db4013804e008c0358025004e008c0f18cef0026072c01580b90b6a018c57b814100b20a62031c023045202e202cc2f103a100ae011822b004a009c01181e30056052457b8deb005100ae1128023804601940134023804a009c0158149004601645498af700c601f40e8826901ea050203ec063053101660318025004e00ac0a48059002600ac6648025004e07dc0318023021a378452784b50986048413983c080c70094013802b069a10fc1a4402b804e019401581cb0156009c012801300fa0b0c034829900c6172c26f813e80c7008c03186c680fb01a41a6816f05361b1c2e5402b828e009c03480ab002633d40e58137004a008c191834d02de0a6c0018105026a1004284814d072e023403e802b094627ca046c08d0d46086c5b2847f076a306a031cd5f0aea018a06cc2990c7e1132055c025004e07ec05580d902de01a42e5814681b30094013806500c2001c0fb810d0026036413984eb1b7d03660128027053202ae0fb8348807b12d406c402b805621041bd803c80b30ee414c402b81562ac2013c025002600ac664802700de03dc67a8cf3017216d411584e300b20e7410b8157028103de0138223043e051a013c0130056332405c80f7025233d401381250b9601c40908176824b00ac09480250172004c2de8501024904a607b80b9002600ac66481290b9601c409081b7036504a605c8025002616f409d8dcb025104ee14c801309be03dc09d83031566080a09dc0b9002600942de81298a6e01d207bc0b9002600ac01285050b6603dc092caa100e903de05c8025035e07e41a481e681b312fc2ad4059972e2b4c0e68b5480570164012810d002602e417b802b01ee05bc2e583f101b21fac09e8cf5197204a40f58ca91aca0ad40e1813b0e3e049209ec01d02c6043401384e3025204f4273855b0e3e19ca09ecc25033a2e6209dcc6915de306c62f83390c3a21f206cc01d017200ac01280f702de172c1f8816d02c60bdc086801300061fac1a48a63004e210401e80d909ce1c7c0948ac706f62534321895081ef00ac05c802501ee05c40c340f780261bac05c80130b7a01d2078c13d07aa0f344df40ab9556066c54c403d971e06c460d402b8172009400985b3005600f2046c68b0d96073c0468361171e015e008835a807b004c05c85b1004a015c2bb834d007a09b40c480f7008200746838841034e180422f4057869a0a6201ec0b9002600942d9816500e900ae0b68074804b00f402b80b90aee004c2d885b5042200946648cf500ca04ec0788176804b084401e8057017215dc00985b30b6216d42c6816b199233d401287010056007442084a3116e08345d98b651562135c18a402584c200f402b80b90aee004c67a8211199216d42d8816b0aea16cc1a4830d00c600940a68397003a01f405584a3117d098602b80b9002616d42d98074842300f402b80b90aee) (q (ReplayFast.packedGroup 6 0x2e0c01185bf094e040c5c3402380e601bc1cb811b1482290c5c18023044604340128b8708a62e82011c06700e601bc5c28a4114862e0c5688023073635a40128cd703c2079418c8b7f171203ac1d985971111008e0398b8300de0e5c212814d00462e1a086c07300de0e5c08d8a431482088c012802388ae008c5c54025804a0e6a081c023196e2e2a011c01d00ce01bc08e8023152e2b442708103170209ac5c485b9198d040e033811d15a201bc54b840b017e2c0c05785f30b720e345c484a30766209a011c073072e13b4081810d00462d4c0ec8195097e1314098800507ba13a2011c007003a01cc1cb84ed02062e142d1806715a204340d28b7d00460cf4115861516fe128c0758890804701cc1cb84ed020600740d28b7d00ce2b4454b828701be0b7c58182a91b6602bc01184530be62e241cd822306ce29aa081c1610231035e5c38b5316862e1454b851515a1028e04182b1096500de00e800b01ae14440518d1701ee00dc03fc11700fd028e03f811701ae0074051833b00161444081807f1956000c15087850be610a407d8c9302d5028e00e80d705ba0954051822f00fe2a9c005851102b2040c1a5816d022e064418480f7006f03ec01b85f282db007406f851b033e30320acc2dd02b2040c1a0807f01ae002c00e851104aa03ec0b58d17154e028c117827f187505ae06b80f70039056606b801d068201fc0ba807d0be5040e65d807e81af01fc65d855900fe037c16e815901ae002c0b58aa702ae040c1178c4882d70a6c08b40d780160d2c0888175154e02fc54880d71b6e17dc3078cbf1b69056616e80df00fe1564005833b02222a9c18380288223317459e82411891032616e80ee80ff0b7403f40a38a9e18d203fc0c9044a03241a080df003a028c089807f02be01bc1a085590016007408881a30a6a17ca088ca910fc2191c3f140c981be0074051811300fe04442ac800b093209345f48c051c160a6c24940a380fe04441fe85590016007405180c909620cec26e816d02b229240b58d1704ca0a6c0f48267175105ae00582330baa020c0b5415980160564288416d8676002c14e85d5005105660038009003a17cc07d841501ed0326051855900160d045c38511094601cc5c140a381be01fc0888559001609e406480a31752382c68b8159067a087c0398225173602a44bc84a305dd056600381110ab201fc06f80c901462c245d48e0b1a2e02c413c800b16da062454e81590d4205b40ff86470fc106262ac811100fe037c06480a316da2c245d48c891c1600142e980b116ba09e4032807115ae25e40da8b6d0bba177c27684e11a122e9402385ad12061ff2064c00704f2002400e80bf00de104413440a380fe007406f85590be602cc0588a8b00de126203fc11107fa156400e8c8519b206440cb80df19f213142a4807f0c5620dc051825901ca03bc20684330192086c0c48a49045a030c52180b10be508b62ac8a4900160a74139421b8016007408982ae831328e4116415782ae0622088c00704361564004800b003a04441a0833b10ca137406f8499048e21c4072826d082a00a438980a10c4a1744690845509c209cc5b68b5d174a0aac2d58157136509ce00e85110be603ec07b426d868200742ac82698bbe21c20f4cb6d174a2d2c2d5814503fd05ae0b582ea8223086c2ac801d03d20442130ca3d1492067c51f41e98ab2086c005801d067a037c0f4826112fe14442518073130d098657e8b01160a2c2415582558aa6153c4d341e983d2091c126897f03462f7a0f4c1e903462c4c11f8b108473002c014416b82d603ec401422d946e03ba10dc21b0d42065a10dc21b0676085a10dc21b149a292c077421b800e007410b80090016044c06f80e50322065c25b88d904e6104c00182ae81df321406e80e50d81033616b80d11371024605c81da80130024066879b0c860242066c64b0123033404886450f8503360048795012323ec005882d099a12f404840a7819a03bc2148073095902462f18091014d0446258886501be090424c40098012133426484bd0bba156c00e810f021621c2004c805021600241a08111042f037c1894009899a042c00484bd0222084441684970759084600e820d85b6004a101c01d0992043c08584bd0ab60952094c4b50f6d0456003803b194e344c006403781be15f2003c00706aa0d4c09486430c82045401b87c0822b1d5408a4129822a131c26584cf098612ec09487c90eaa1342094c00706aa0d4c09487c50c62080a08ac00718b20452094c129000d045600e84cb0976131c26784c309a2083408a4037994a00da106c00706aa0d4c32186310f92080e65287ca822b130c26784cb0976131c268800706aa1f143dc87c1006e045416a87a10f4e07ee1e483ae83ef07dc1978333189907de610832d182907d6198801283cf002c11641e3861e08e20e8c1a5159901860308202839f064412a418781d62b5c567819f1599018603085da82770c1c09d41038206061a0d3c1a710de069c49f82f312f5072e1ba852c836f211c3218842836336ac46841a7834e21a41768938834f0ba4173419d833a0a6c1508806833b1f8414e88ae831b1c944da417182e2265a0c4c9b30c8226d20c3ce11132d035e40180d6825b04bc09684c119b9060607d816682e318b44cc416d9b5a174c0c0416b8c8e) (ReplayFast.packedGroup 6 0x2424f80df01ca027440484b280ef037c004809d01460b7a035c299010a138a031c01d00c6002c03b4063816e018c3eb80bf1076031440b806b063e0c5c3fe820f101e062c0648191014e2f52064c0b7002501ae0628817016e018c3eb80bf1076357c0358635101e15642f982e318c1031605b80630fae02fc41d821d002502de03187d7017e20ec167801d05ae0b64407881705fe01aa031c0b700c6205a05bc0b7018a203a05bc0bf107602dc03b40c5818a18d420c8838818b01dc00e80bf10760c4440782d7001620b409d829b0bbe045c3bc87e2818303f405e40bf8c3618c4015c02b017b02f401b8210817b277c3228a28815b06445ea409b81f221fa044cd6d0ab100be0418233011200bc04d40a581c236f202ccd4f00b1017e02f8440800f001c665409d800e0292045c00701d902060038080810f001c226407b800e0e8a03cc0070bb1012e0038d2a8087001c3914041800e295201fc007113d0036003800c807708ac01b4033806600fc01d8a0e807f18bc0154033805600cc01f8357003a1544416800b094e0d746b6801d0ab20b6c633403f805620b401d862f144d00ee320802a806700ac3208d6d094e04d2015c4a71ada00ac4fd862d13f100ae01d882d0016129c1ae848d1ada00ac50583cb144600742ac80330aa6033469a827c80570e1400e882d1ada00fc01d802b008218b4506404187420eec1ab8553075100fe3168a24807735b42f283e9143618b450c40339416288c1ab855318cd009e01982a1004d00ce019804106d100ce020803311f6122a019cdcd008206cc03c8d9b004e373402080ad036e00cc3218368806706c40ce4027800e010c0458009001a021c1a68043011e03142138423084200ec01f809d010e012c056801d043e08941158191022e072c2ac85df00ce01cc1ae807b00fe009c6398af118d600cc560408781be010e05f806f010e002c1018042810f02fc0258087006e15f402081b3017a03d2043c00918f615f408b85df049101ee165886c8097002402183d9045601bc47e81028087001c22c84ad018a01c46b7404191f60104025804300260074014807b05a6055c35887a314fa35fa03fc07f174a0684601407f835a06945ad404b80de010c0038137008201fc0608dc10a5a129c025808700120a740cb8ccb191a1e8c01440c1826e045c003808700fe002414e80c90076329c060851719b1032603f80870e0a0a7409b838703d60d22043c041026e045c2ac846c80ff04dc08b80430686010409b807f08da1b5c25b84bf0a4e04ac0f5812f05f6026203fc0410ab1010e020813700fd010609b822b00820a7408b811d069501060208d9b008204dc064804304561fcc05a40438192181402180411b9a08ac00e80870fe601b409180d302e1010e064822b00820d24115813705fa298c38380430dad032616e80408183001c05d81528087155439740418012373400e804301920cec6b986050082336406080070a1a1132060c0c3022603040b882eb045e2dd2060c16701a608bc1748b748083001c302804301920cec0048dcd045604dc00e80e501be037407a84111afe30c469585df0182010405a870501aa113426f887081ab030c2ab806c8083001c2118009082208ac00e80411b16035413440f5800e00246658071022a08d425c84c1098a14ac2ad85cc816b04bc01e80b481ab33042ad83a50c2e1032064c137022e001c02180091b9a08ac09b801d0692032418580991b46035407a803d025e1d7403a80bb0076329c0068d1319ce08d207ac13700ca2bdc0eb870481ab00241f881048193004c16980c381aa063204cc1cf0039010e6a08137022e08ac09881370086030c115811704ba08ac04c80df017e342c01d8065019203d2061c537017e037c6a04043826e045c115812b0086116c0618d4101320d2a021c137022e0534115812b0012010c0618d2902b201940cb822b040207f42d8809908d9056600388c680870fc402183510729030e09b81171a52064c0eb822b01850536115812b147604dc2128439086e10ac27f80c506ea13f4694836d09be01040c980c3826211b204cc00700120bf402080e501be02fc6a18115013208d406184c50bae108c0674131800e002409b80df0bea02fc54a81150b0e04aa08ecdcd1a8e177c1818307003a01b4089820716dd043611a83128207051c358802881af09c414688b8818f29cc525823f14d9013616e8cb8804b001c20a40238446290c520806f00e6019c54b8b8315a2008c4b98025032a2e245c380c7096e09ac11d8b80804b17040ee8b8315a2128c0118973171204740ea8b7f07660f2402682230a960f1411580250b8a06645be83311ada2742012c02312e62e2408e81d3168608a40bf8a97004a0432011c01d0452088c1158b5301ae07340c581c517122d0c2dc85b5165605a45c28b87152e0694011837d16fa002c25189a10622070a06bc04d0946035c5c483b30205035e5a9801d0452088c2c685b90b6a2e145c381a500de2df454b800b06fa035c011894c8207128c5a9858d1712040c2df8b85193e1c5c37383df06de0ddc3f58b8082072e245a9804904520f245c385c5051201bc5a18a97004a040a08ec97317120ecc111854b079201341e28d6d0946256a086c22919de2b44081c5010b7e16e45c38b8904d60dc45c0402580e6)))) (q (q (ReplayFast.packedGroup 6 0x24a011c023009e002c0a3800b0b6a019c14c84e7093a02e401f40678b6a0b7c005829919420ac410b402380ce0014005814700460502033c00500de01f406b404f844e00da026c4550bbd00ce0bc8118802b0074019804f00660acc00a812303be3284111804d001618ea026c2dd00670b7c0c88015044600da00ac04d002a00cc16f40158bbe019c06f811d009a002416f80d101ca0acc00a8087017d005627084e7002a171c2e681210819019e076804d809a0b7464280df032e064407280dd023a12dc26286a1081a047c1f18067069601ac01386f280d7037c16e8191032e131435084b7023e019c1a58cf900d609941028215006d01ae08080b503522934525808880cf0cec181806680b7059c232404f85ba00ce01981ef056e037c0278033003a07bc15b80d901be044415980090016333c09d813f035e01ac02d40d981be00cc6e982b300160a64188824b120900ce019807b862202fa019c03301da002c14c8ca900f502ee004800b01b2051a019c0e301b60adc159800b028e0a640108ca91a0e138c05d803281c70acc00581470532088c383802081b70acc004800b0546051c14c851f010d00ce07181010372036a001c003006503861f7835e81b72d345868247177101062708040819b03ac43c40c7984231cc2cc8c768073047c2778d950071022e3098c4e808f011c08840438016010a03dc2b700f6022a03fc00b00fd022e15d82b70a960c4c06380da809f045c65d817301160442021c043019a013c07f87d281ab037c04580b481a711d406940c589660272023c047033e146a05acba91892091c59e409996f205e4528408981de21c203fc815009e1f52023c047182d01ee08a8a7480cf0efc0864065930e0c440708065066a019c1528009016d019e00483410d62364c2f8850306e601ea032c0651646093c5bb4065848a090c583406183e61c1a023cb1f04823032021c0c510e9008e0898022807b042c087846c80431b74313401589721472001c021007a0224010882d00060cfc04c8005043a007400580150262011c25380670a5a010a023c5bb0bc9010e092852f00fd00f607980398006045a010c54d0269007e2a3853b08d90016002822b0ab1001600280df19a202241084005800a32e416e855914c621ca002c5ed004e0354002848f000603946688491007a0a9a002c00501aa334464d80030812339c2ac804300160cec01c801f046a0994032807102b207f400e83230042011c089806118522f7457381c902ed0186089819b17fa2ebc0dc8176808f2dbc5d38b4d025a2b62010cba3185e066c600401f81aa33440028c9b0006339c2ac80430676038c004800b0812009c032807102b2172c070853b0946156c00f8081008e10a421c8392803f007c01081fd05de03a40d3404381ce2a24248403d84c60d22002c0d5020a039467380050006338c64d400581aa3344081810519ce0b740218235006e00e419d80e501ba009c0048159000a1c143ee87db029208bc0718a6914ce33040ed4005807a04cc6f080b5000a01d42d9806082931f743ed82e90f99010e06a8cd10206041401b833b0016009c004829b008605640a482650e0a1f9432187e08293009c02f8deb01d216cc0a48074820b00742ac8d6d0419040e2f68cd1020600740b080af155e066c55b4103961602bc54f40d599a2339c2f680d50492055c1a340d58bda0b7465c801d19ce334406f803700160c4c11a822b06960c1c12d8303020603540d941038016060c061806d1a3604140c5810282c32c7c0cd8b1882b3137c2ad8d1b01ba03940ac849d07a233020acc4df003a156c673800b0bba06cc0898a4b149a33020abc8930479054e5f5855d171505360d382ef092a09ba09fc0790d3904ee6478194826304c4194412595c60b1c0d681d115c50266314846b0c4d02260058349006604941858089013104d6005834c80ff01fc1094131826206940d08b9a82632d5c0d68bfa825f337c3a0846c815b0824168818b0159016e01b805a825b051420e412b804e3242042c011010904960f3803282471a840ca4121877a1dfa06bc13f01ad047615d8c4e822b293411f8a6e813f027c147410598662f740e38bb682072ebc0de8c0681770a8c15280bb030904065b78b1f048e3032071c0e3166d020e1cc808303c608da07bc265025903d64c38e0b17462cec1268c5a807f002401f810081db002c0a340e98bee09da071cb9d048e310a070cba3188a091c59d40d388e637cc16640cd8016220c02789c881170894114808b00b60072045c00900ce022a064cb5b162a091c5f040c59026272202dc5ef01ee013e02782a919e1013e07e805b009e002c3228633062228b205fc00b0531013e027800b01fa19144cb405b81fa016a047c08f08a9016e005805a809f013c00e405b8c8a26d2027c0fd0c8a002c02786331459013e19182df0c8a03a4005845f009e02fc52b404f8c8a002c5038553064603a416f80d10012117c63d85df143e1b7424e827b05ca095c4b48209028e033402d8a17009e032406280d301c6324438d862302aa157c09040d388fa019c53240c585be0bd406240c995ce0324575405b801215d41f58df1058210dc648871100b63452066c5df18523144064c229054503166f880bf81be324205bcc7b0bbd021626a837b024900e601c8d1705ba) (ReplayFast.packedGroup 6 0x31dc610803915e6008c00d8c7302a2009463683b311920e341e383c51182109423488c507aa129405e4025800a2e5426b8c2102a2007c63b803915e601c4561800f027a319c0f686068037001400f8023003600b456180250a5a0fbc0094025800a31dc01c8af3004631b41d988c9071a00ec460401b800a00045ca8c21029e00c2000c005184200045e28011028605145618b3918e50046002803915e6006c610801f18ee26b434a8667004a167c0638cb7000a31b40bd817d189a2b0c1c58c67002226aa012c00500722bcc00f8c77135a330c34f8c210382086408b8005004e009420f81f6804b00140128ac280030014610843b18e600040ae80308003001400f843b018e31cc01c8af3184231dc000802f158604f42788c66805f0014011807102ca31b4460811b06ee319a000c005003e10ec0638c7318ee308401c8af300460e34000811b1192319c1d9813d18da01c45614001800a0dbc00f80c718e600e45798c2118ee0704011804502c6049c5618c4d0c6a0004142828b131e0862000c001095e0a0c2b3401f800a008c00f8bc5005e052c0028c73005a00d201fc327019900d6002801f178a341c01c8af317ea012461081b51586005c0ae803503f2318419380eb00a219ac34f85ab043100d60028c21005e008c00f8bc51a0e2fd4561803900ea00fc094803518ce03840094035800a008c610802f003e2f146838bf5158600e403a803f0a0a161429883c902ba2bcc00b8049036a29dc1a7801106f600d432f8661196a19ac08486c9031e014c1648057019612143058094807f00140ae803915e6005c02481b507620f9402984f10cda319c3318011035500be002801f178a341c236401f800a00bc610801f028604e4561803796722e5200fc005003e00c6561802d80e200da00fc005005e13ec01c8af30036008c53c8a7b005a01d41c58c67002200fc01880b3015e3134599841f08da007c38381210082160420280128083022c052403f800a00bc01c84fb15e630840dd801b0046197c33586c3199e11b400f81970e0e0aa40f98c61064e03ac17c80550c360ec42c0403b800a07c2017c005184231cc017846d006e01c456185ab004900be0028c73000a308401d8327005d00ee002803915e616ac2b9403980d200da00cc143003206f42404037800a1794009402f80c23182014c07118d9009e002817903ed00960028c73010a32ac6334023800a35b40094021800a0d3200ac0050419002e002834880130ccc308400783ea00160048239000e001400a800b003a32ec16e8023023e037c25c8021008e0d2c183823480473344002400b81da00260028cd1003a00240058023054a01ec16f400981be039406e8005023e12dc005811702c6001c20f85cd1ba6002404c8c31053e112c1f580690096097c666808105722a9a011c0df0016008601c80048017001c0028cbb002a008400580df008e333c08f85cd0b8e12d425b82dd01ba03941fe8aa70c2e0d2c18181211b4e162a005c00b0532008600380051976005424e80210dba037c0238ccf023e03742e384b70aea039416f83110562034c12f402181be001c0028cbb002a011c6ee8cd50009001e01d80050016051c1148116800b00a400e8015000a21c40118027004100160058007000a0a62011c0df000e008c00480c5013a009403c8083014608c419d805c8053008c1a08020804f009c00a80050bbe0fe400580070d420074011833b09ba00dc02f818105ba123c06e82eb05de36e414d80590366097c0898260804302fc003c01d0052008c00482df06220a9405b802900160b7c0a38ca909c6008c18882a505461b7406f801500120084158802f0c4615d401f8871020216cc1048065020e001c078403f8b6a0352017c02900460b7c18882a501be04aa010c02905be0c44005814701a21b7424e8015004202ec24185750ad612e411b80e5019d00a606f8023002a0d0400280e500520284134402980460d0400a800504d2008c19d86250c1e18a407280df0012023c01283e308a600a43898041006e0054011833b0682001426e80df09320b7400585770b9a00bc14d85d5034e21941238643002a094c0348186805f008c1a0801509320cec01780710226005426e84990046002c38280f7198a219401f80430ffe217c07d89688087219c0df80af102100fe3218015001600fc49f894d0556144c064403f822600540058867037e02bc406402f854e095c19d8341002a002c1b481770c8601c4034819d015e06fa014c01500460d040028870804700740148023002a00bc438800505bd00be06f80e50052008c00a800b05be0d2c00284b10932090405888651c16174c183804d00bd00a6014800900160b7414c80df18f633b42ef83bf120900a616e8023002a00bc01484b0805f002c017849d053100be0118015005202440a9402980160a6418880aa8047037c014815f004500a601480768047008c01480df00e601bc0218553152225e4251807e8053087c017833d01be00a418985df01ca0284312860f0a3a36ec00480250e26013c16e822500160534251807301e900a6014802f007e0cf406f880b0625013e06f809e807f0b74112833d009d00be16e8225067a00bc01f8029009f005400581b300da030c02d811303160bb45ab402980160884014403f867a17546db80a90bae)) (q (ReplayFast.packedGroup 4 0x123425583f30c82270a008c0ff0019003e07e800d8006270432289f48017154c000400380060022002c00501590026002821080030014000854d0025000600280231842007c63b8001001604dc0048bc5001a2e54236802d15860614007860306de02340ca400d800a002c09b800900222f12004c00b0012058c0108005001600240b1800d000200e45798c21003e31dc0e0802303ee251a004c005005a2b0c0058137000200e45798c21003e31dc5ca846d001e0024639813d09ae319c303836f04a20d7a004c00d005a002c01c8008801b0014610801f066d002e002800100722bcc610801f18ee0704011800b18e6031c4548151028a05740ad8b95178a2b0c626843d096a00ca005c0051842002c5e2800d1586005c09c8036802f00140068ac3000200e45798c21003e31dc0e080231152167c014400d800a00e457980011842007c63b81c10046050c2ce88a8801700140008023198e052c25b819508d90006002801f18ee30842ce80010072006c016800b001301d40028b95005a2b0c007803915e6005c09b846d1842007c63b81c1004629e453d8009189a05bc5e2820b003203fc05780bd00562ccc1f4812f0081002e0028001003600b42368c21007a00e45798023030a1bbc0f58c61001a0af4005803e803700140008b95003e) (q (ReplayFast.packedGroup 3 0x2001cd6d001e00240058003091a20b425485e5003a001c0fd80048017002c00d80c100170034442800b0039003e00e831d0029001622b80048007000c4e5400d800621e2003c00313b1001600680051ada0552002c019001a001403188fb000d00160068019003e268c007887f0026025c4a780050021003e00c800f001a005c00dc8fb01f2018a007c00d1ada003a009c0130035007e00f80070019002e2ac82d90015007e0068d6d0032004c4fd88fb00c60c8404d401b93fa19140064005814e001400e4019803a163400682d90a9e15640004017801e0032009c633001b000c4e280130c860032009c003138a) (ReplayFast.packedGroup 1 0xa00740018000800b001400e400399ee000a002c54f0007000c004400185b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19232 : (runProg 6 (evenMask 217) (s19232,get4 s19232 0) p19232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 57] [40] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h26 h58 h62 h64 h70 h72 h78 h90 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u78 (R u72 (R u70 Z275 70) 72) 78)
  have u66 := (R u78 (R u72 (R u70 Z284 70) 72) 78)
  have u86 := (R u78 (R u72 (R u70 Z287 70) 72) 78)
  have u102 := (R u78 (R u72 (R u70 Z288 70) 72) 78)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s19232 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4978,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1197,(R Z5824 u102 102),Z1197,Z1197⟩,⟨Z2155,(R Z7621 u58 58),Z2155,Z2155⟩,(R u64 Z3070 64)⟩,⟨⟨Z455,(R Z5282 u124 124),Z455,Z455⟩,⟨(R u26 Z1417 26),(R Z6695 u58 58),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨(R u45 Z2330 45),(R Z7825 u58 58),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3464⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z5468 u86 86),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1602,Z7191,Z1602,Z1602⟩,(R u113 Z2605 113),Z3739⟩,⟨⟨Z1036,Z5668,Z1036,Z1036⟩,⟨Z1859,Z7446,Z1859,Z1859⟩,Z2834,(R Z4504 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5032 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1236,Z5856,Z1236,Z1236⟩,⟨(R u107 Z2226 107),Z7656,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3255⟩,⟨⟨(R u107 Z551 107),(R (R Z5324 u86 86) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1456,Z6794,Z1456,Z1456⟩,Z2435,Z3546⟩,⟨⟨Z936,(R (R Z5491 u86 86) u124 124),Z936,Z936⟩,⟨Z1620,Z7240,Z1620,Z1620⟩,Z2670,Z3859⟩,⟨⟨Z1100,Z5720,Z1100,Z1100⟩,⟨(R u45 Z1892 45),Z7475,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u64 Z2851 64),Z4604⟩⟩,⟨⟨⟨(R u72 Z184 72),Z5199,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u26 Z1310 26),Z6310,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2243 43),Z7708,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R Z613 u80 80),Z5386,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1507,Z6851,Z1507,Z1507⟩,(R u113 Z2512 113),Z3596⟩,⟨⟨Z994,(R Z5539 u124 124),Z994,Z994⟩,⟨Z1662,Z7399,Z1662,Z1662⟩,(R u113 Z2714 113),(R Z4111 u124 124)⟩,⟨⟨Z1158,Z5756,Z1158,Z1158⟩,⟨Z2043,Z7533,Z2043,Z2043⟩,Z2882,Z4696⟩⟩,⟨⟨⟨(R u72 Z336 72),Z5249,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1385,Z6476,Z1385,Z1385⟩,⟨(R u45 Z2306 45),Z7772,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3352⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z5445 u86 86),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1572,Z7098,Z1572,Z1572⟩,(R u113 Z2550 113),Z3684⟩,⟨⟨Z1016,Z5572,Z1016,Z1016⟩,⟨(R (R Z1782 u66 66) u102 102),Z7423,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,Z2797,(R Z4344 u86 86)⟩,⟨⟨Z1179,(R Z5780 u124 124),Z1179,Z1179⟩,⟨Z2080,Z7583,Z2080,Z2080⟩,(R (R Z2996 u90 90) u124 124),Z4947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4998,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1203,(R Z5831 u102 102),Z1203,Z1203⟩,⟨(R Z2179 u58 58),Z7634,(R Z2179 u58 58),(R Z2179 u58 58)⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u26 Z479 26),Z5294,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1422,Z6740,Z1422,Z1422⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7849 u58 58),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5474 u86 86),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z7198,Z1606,Z1606⟩,(R u113 Z2617 113),Z3793⟩,⟨⟨Z1041,(R Z5683 u102 102),Z1041,Z1041⟩,⟨Z1873,Z7450,Z1873,Z1873⟩,Z2838,Z4540⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5038,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1246 72),(R Z5863 u124 124),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u107 Z2230 107),(R Z7665 u58 58),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u107 Z558 107),Z5336,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1466,Z6808,Z1466,Z1466⟩,(R (R Z2484 u80 80) u128 128),Z3563⟩,⟨⟨Z968,(R (R Z5496 u86 86) u124 124),Z968,Z968⟩,⟨(R u64 Z1634 64),Z7249,(R u64 Z1634 64),(R u64 Z1634 64)⟩,Z2677,Z3868⟩,⟨⟨Z1108,(R (R Z5729 u102 102) u124 124),Z1108,Z1108⟩,⟨Z1964,(R Z7484 u58 58),Z1964,Z1964⟩,(R u64 Z2857 64),(R Z4636 u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5210 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u26 Z1318 26),Z6336,(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2248 43),(R Z7728 u58 58),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u45 Z634 45),Z5399,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1516,Z6864,Z1516,Z1516⟩,(R u113 Z2517 113),Z3633⟩,⟨⟨Z998,(R Z5548 u124 124),Z998,Z998⟩,⟨(R (R Z1675 u80 80) u128 128),Z7406,(R (R Z1675 u80 80) u128 128),(R (R Z1675 u80 80) u128 128)⟩,(R u113 Z2725 113),(R Z4244 u124 124)⟩,⟨⟨Z1162,(R Z5763 u102 102),Z1162,Z1162⟩,⟨Z2049,Z7540,Z2049,Z2049⟩,(R Z2890 u128 128),(R Z4712 u124 124)⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z5253,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1391,Z6504,Z1391,Z1391⟩,⟨(R u109 Z2315 109),Z7779,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3359⟩,⟨⟨Z724,(R Z5449 u86 86),Z724,Z724⟩,⟨Z1584,Z7128,Z1584,Z1584⟩,(R u113 Z2554 113),Z3707⟩,⟨⟨Z1021,(R Z5578 u124 124),Z1021,Z1021⟩,⟨(R u107 Z1827 107),Z7428,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2812,(R (R Z4358 u86 86) u124 124)⟩,⟨⟨Z1184,(R Z5787 u124 124),Z1184,Z1184⟩,⟨(R u72 Z2084 72),Z7593,(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u43 Z3009 43),(R Z4955 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5009 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1212,Z5839,Z1212,Z1212⟩,⟨Z2204,Z7645,Z2204,Z2204⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z5303,(R (R Z509 u66 66) u90 90),(R (R Z509 u66 66) u90 90)⟩,⟨(R u26 Z1426 26),Z6760,(R u26 Z1426 26),(R u26 Z1426 26)⟩,(R u45 (R u43 Z2383 43) 45),Z3500⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5480 u86 86),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,Z7216,Z1611,Z1611⟩,Z2647,Z3818⟩,⟨⟨(R (R Z1089 u69 69) u86 86),Z5694,(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨Z1883,Z7455,Z1883,Z1883⟩,(R u64 Z2842 64),Z4564⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5044 u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1296,Z6117,Z1296,Z1296⟩,⟨(R u107 Z2235 107),(R Z7683 u58 58),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u16 Z577 16),(R Z5360 u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1493,Z6820,Z1493,Z1493⟩,(R u49 Z2495 49),Z3574⟩,⟨⟨Z985,(R Z5502 u86 86),Z985,Z985⟩,⟨(R u64 (R u16 Z1641 16) 64),Z7259,(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,Z2681,Z3878⟩,⟨⟨Z1149,(R Z5740 u124 124),Z1149,Z1149⟩,⟨Z1996,Z7502,Z1996,Z1996⟩,Z2867,Z4660⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z5215 u86 86),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R u26 Z1329 26) u58 58),Z6364,(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,⟨(R u107 Z2269 107),(R Z7746 u58 58),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u64 Z3283 64)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5409 u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1521,Z7072,Z1521,Z1521⟩,(R u113 Z2521 113),Z3653⟩,⟨⟨Z1002,(R Z5556 u124 124),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7412,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2750,Z4288⟩,⟨⟨Z1166,Z5769,Z1166,Z1166⟩,⟨Z2054,Z7567,Z2054,Z2054⟩,(R u113 Z2924 113),Z4928⟩⟩,⟨⟨⟨(R u72 (R u70 Z392 70) 72),Z5264,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1408,Z6552,Z1408,Z1408⟩,⟨(R u109 Z2322 109),(R Z7785 u58 58),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3390⟩,⟨⟨(R Z773 u80 80),(R (R Z5456 u86 86) u102 102),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1588,Z7140,Z1588,Z1588⟩,(R u113 Z2558 113),Z3713⟩,⟨⟨Z1025,(R Z5585 u124 124),Z1025,Z1025⟩,⟨Z1840,Z7434,Z1840,Z1840⟩,Z2818,Z4402⟩,⟨⟨Z1188,(R Z5804 u124 124),Z1188,Z1188⟩,⟨(R u72 Z2094 72),Z7599,(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R u107 Z3037 107),(R Z4960 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z5018 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1226 u8 8),(R Z5847 u124 124),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u43 Z2217 43),Z7652,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u62 (R Z3183 u58 58) 62)⟩,⟨⟨(R u107 Z542 107),Z5309,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1433,Z6784,Z1433,Z1433⟩,(R u109 (R u107 Z2409 107) 109),Z3517⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R (R Z5485 u86 86) u102 102) u124 124),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1615,(R Z7225 u58 58),Z1615,Z1615⟩,Z2654,Z3825⟩,⟨⟨(R Z1094 u69 69),Z5701,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨Z1887,(R Z7459 u58 58),Z1887,Z1887⟩,Z2847,Z4576⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5051 u124 124),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1305 u90 90),Z6176,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2239 107),Z7693,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u64 Z3271 64)⟩,⟨⟨Z594,(R Z5379 u124 124),Z594,Z594⟩,⟨Z1499,Z6839,Z1499,Z1499⟩,(R u113 Z2508 113),Z3591⟩,⟨⟨Z990,Z5527,Z990,Z990⟩,⟨(R u64 (R u16 Z1645 16) 64),Z7279,(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,(R u49 Z2694 49),Z4096⟩,⟨⟨Z1153,(R Z5747 u124 124),Z1153,Z1153⟩,⟨Z2021,(R Z7520 u58 58),Z2021,Z2021⟩,Z2873,Z4676⟩⟩,⟨⟨⟨(R u72 Z332 72),(R (R Z5219 u86 86) u124 124),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1371,(R Z6442 u58 58),Z1371,Z1371⟩,⟨(R u107 Z2275 107),Z7755,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3322⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R Z5416 u124 124),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u62 Z1534 62),(R Z7080 u58 58),(R u62 Z1534 62),(R u62 Z1534 62)⟩,(R u49 Z2528 49),Z3675⟩,⟨⟨Z1006,(R Z5565 u102 102),Z1006,Z1006⟩,⟨Z1754,Z7417,Z1754,Z1754⟩,(R (R (R Z2784 u86 86) u102 102) u126 126),(R Z4304 u124 124)⟩,⟨⟨Z1175,Z5775,Z1175,Z1175⟩,⟨Z2063,Z7572,Z2063,Z2063⟩,Z2942,(R Z4934 u124 124)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5273,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,Z6586,Z1413,Z1413⟩,⟨(R u109 Z2326 109),(R Z7792 u58 58),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3436⟩,⟨⟨(R u16 Z783 16),(R Z5464 u86 86),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1596,Z7163,Z1596,Z1596⟩,(R u49 Z2588 49),Z3721⟩,⟨⟨Z1029,Z5657,Z1029,Z1029⟩,⟨Z1850,Z7440,Z1850,Z1850⟩,Z2823,Z4494⟩,⟨⟨Z1192,(R Z5811 u124 124),Z1192,Z1192⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7603 u58 58),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3045 107),(R Z4965 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4992,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1198,(R (R Z5825 u102 102) u124 124),Z1198,Z1198⟩,⟨(R Z2176 u58 58),Z7623,(R Z2176 u58 58),(R Z2176 u58 58)⟩,(R u64 Z3071 64)⟩,⟨⟨Z459,(R Z5287 u102 102),Z459,Z459⟩,⟨Z1419,Z6735,Z1419,Z1419⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7828 u58 58),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3465⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),(R Z5469 u86 86),(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨Z1603,Z7192,Z1603,Z1603⟩,(R u113 Z2612 113),Z3756⟩,⟨⟨Z1037,(R Z5669 u124 124),Z1037,Z1037⟩,⟨Z1862,Z7447,Z1862,Z1862⟩,Z2835,Z4528⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5033 u102 102) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u72 Z1237 72),(R Z5857 u124 124),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u107 Z2227 107),Z7657,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u107 Z554 107),Z5330,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1461 u90 90) u124 124),Z6797,(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u64 (R u16 Z2455 16) 64),Z3547⟩,⟨⟨Z941,(R Z5493 u86 86),Z941,Z941⟩,⟨Z1625,Z7242,Z1625,Z1625⟩,Z2673,Z3861⟩,⟨⟨Z1102,Z5721,Z1102,Z1102⟩,⟨(R u109 Z1930 109),(R Z7477 u58 58),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2852,Z4608⟩⟩,⟨⟨⟨(R u72 Z185 72),Z5203,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u26 Z1312 26),Z6312,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2244 43),(R Z7710 u58 58),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R Z614 u80 80),(R Z5387 u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1513,Z6852,Z1513,Z1513⟩,(R u113 Z2513 113),Z3606⟩,⟨⟨Z995,Z5541,Z995,Z995⟩,⟨(R Z1672 u80 80),Z7401,(R Z1672 u80 80),(R Z1672 u80 80)⟩,(R u113 Z2718 113),(R Z4112 u124 124)⟩,⟨⟨Z1159,Z5757,Z1159,Z1159⟩,⟨Z2044,Z7534,Z2044,Z2044⟩,Z2885,(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z5250 u102 102),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1387,Z6480,Z1387,Z1387⟩,⟨(R u45 Z2308 45),Z7773,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3353⟩,⟨⟨(R u78 Z716 78),(R (R Z5446 u86 86) u102 102),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1573,Z7103,Z1573,Z1573⟩,(R u113 Z2551 113),Z3688⟩,⟨⟨Z1017,(R Z5574 u124 124),Z1017,Z1017⟩,⟨(R u43 Z1789 43),Z7424,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2809,(R Z4350 u86 86)⟩,⟨⟨Z1180,Z5782,Z1180,Z1180⟩,⟨Z2081,Z7584,Z2081,Z2081⟩,(R (R Z2997 u90 90) u126 126),Z4948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4999 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1205,(R (R Z5832 u102 102) u124 124),Z1205,Z1205⟩,⟨Z2201,Z7639,Z2201,Z2201⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨(R u78 Z486 78),Z5298,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1423,Z6749,Z1423,Z1423⟩,(R u109 Z2356 109),Z3491⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5475 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1607,(R Z7200 u58 58),Z1607,Z1607⟩,Z2628,Z3795⟩,⟨⟨Z1044,(R (R Z5684 u102 102) u124 124),Z1044,Z1044⟩,⟨Z1875,(R Z7451 u58 58),Z1875,Z1875⟩,Z2839,(R Z4544 u124 124)⟩⟩,⟨⟨⟨Z139,(R Z5039 u124 124),Z139,Z139⟩,⟨(R u72 Z1247 72),Z5865,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u107 Z2232 107),Z7668,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3263⟩,⟨⟨Z559,(R Z5337 u124 124),Z559,Z559⟩,⟨Z1477,Z6809,Z1477,Z1477⟩,(R (R Z2485 u80 80) u128 128),Z3566⟩,⟨⟨Z971,(R Z5498 u86 86),Z971,Z971⟩,⟨(R u64 (R u16 Z1635 16) 64),Z7251,(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,(R Z2678 u124 124),Z3873⟩,⟨⟨Z1110,(R Z5735 u124 124),Z1110,Z1110⟩,⟨(R Z1965 u6 6),Z7489,(R Z1965 u6 6),(R Z1965 u6 6)⟩,(R u64 Z2858 64),(R (R Z4640 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z5212 u86 86),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u26 Z1319 26),(R Z6342 u58 58),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2250 43),Z7736,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u45 Z637 45),(R Z5400 u124 124),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1517,(R Z7051 u58 58),Z1517,Z1517⟩,(R u113 Z2518 113),Z3635⟩,⟨⟨Z999,Z5552,Z999,Z999⟩,⟨(R (R Z1676 u80 80) u128 128),Z7407,(R (R Z1676 u80 80) u128 128),(R (R Z1676 u80 80) u128 128)⟩,(R u113 Z2726 113),Z4258⟩,⟨⟨Z1163,(R Z5764 u102 102),Z1163,Z1163⟩,⟨Z2050,Z7541,Z2050,Z2050⟩,(R Z2891 u128 128),(R Z4728 u124 124)⟩⟩,⟨⟨⟨(R u72 Z385 72),Z5254,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1394,(R Z6525 u58 58),Z1394,Z1394⟩,⟨(R u109 Z2316 109),Z7782,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3382⟩,⟨⟨(R u16 Z732 16),(R Z5450 u86 86),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1585,(R Z7135 u58 58),Z1585,Z1585⟩,(R u113 Z2555 113),Z3708⟩,⟨⟨Z1022,Z5580,Z1022,Z1022⟩,⟨(R u107 Z1828 107),Z7429,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2815,(R (R Z4360 u86 86) u124 124)⟩,⟨⟨Z1185,(R Z5792 u102 102),Z1185,Z1185⟩,⟨(R u72 Z2085 72),(R Z7595 u58 58),(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R u43 Z3015 43),(R Z4956 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5013 u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1214,(R Z5840 u124 124),Z1214,Z1214⟩,⟨Z2206,Z7647,Z2206,Z2206⟩,(R u109 Z3147 109)⟩,⟨⟨(R u43 Z519 43),(R Z5304 u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1427 26),Z6779,(R u26 Z1427 26),(R u26 Z1427 26)⟩,(R u45 (R u43 Z2393 43) 45),Z3501⟩,⟨⟨(R u26 Z894 26),(R (R Z5481 u86 86) u102 102),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1612,Z7217,Z1612,Z1612⟩,Z2648,Z3821⟩,⟨⟨(R Z1090 u86 86),(R Z5695 u124 124),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1884,Z7456,Z1884,Z1884⟩,Z2843,Z4568⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5047,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1301 u90 90),Z6121,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2236 107),(R Z7685 u58 58),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u16 Z582 16),Z5368,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1494,Z6821,Z1494,Z1494⟩,(R u49 Z2505 49),Z3575⟩,⟨⟨Z986,(R (R Z5503 u86 86) u124 124),Z986,Z986⟩,⟨(R u16 Z1642 16),Z7261,(R u16 Z1642 16),(R u16 Z1642 16)⟩,(R u49 Z2682 49),Z3879⟩,⟨⟨Z1150,Z5743,Z1150,Z1150⟩,⟨Z2006,Z7503,Z2006,Z2006⟩,Z2869,(R Z4664 u124 124)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5216 u86 86),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R u26 Z1330 26) u58 58),Z6366,(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,⟨(R u107 Z2270 107),Z7749,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u109 Z657 109),Z5411,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1524 26),Z7073,(R u26 Z1524 26),(R u26 Z1524 26)⟩,(R u49 Z2523 49),Z3656⟩,⟨⟨Z1003,(R Z5561 u102 102),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7413,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u62 Z2754 62),Z4296⟩,⟨⟨Z1167,Z5770,Z1167,Z1167⟩,⟨Z2055,Z7568,Z2055,Z2055⟩,(R u113 Z2928 113),(R Z4929 u102 102)⟩⟩,⟨⟨⟨(R u72 (R u70 Z395 70) 72),(R Z5265 u124 124),(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1409,(R Z6562 u58 58),Z1409,Z1409⟩,⟨(R u109 Z2323 109),Z7787,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3432⟩,⟨⟨(R Z774 u80 80),(R Z5459 u86 86),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1589,Z7141,Z1589,Z1589⟩,Z2574,Z3715⟩,⟨⟨Z1026,Z5654,Z1026,Z1026⟩,⟨Z1841,Z7435,Z1841,Z1841⟩,Z2819,Z4404⟩,⟨⟨Z1189,Z5807,Z1189,Z1189⟩,⟨(R u72 Z2095 72),Z7600,(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R u107 Z3041 107),(R Z4961 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5025,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1227 u8 8),Z5849,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u43 Z2222 43),Z7653,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3211⟩,⟨⟨(R u107 Z545 107),(R Z5311 u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1444,Z6788,Z1444,Z1444⟩,(R u109 (R u107 Z2419 107) 109),Z3524⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z5488 u86 86),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1616,Z7229,Z1616,Z1616⟩,Z2664,Z3830⟩,⟨⟨Z1096,(R Z5702 u124 124),Z1096,Z1096⟩,⟨Z1888,Z7464,Z1888,Z1888⟩,(R u64 Z2848 64),(R Z4578 u124 124)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z5053,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1306,Z6296,Z1306,Z1306⟩,⟨(R u107 Z2240 107),(R Z7695 u58 58),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u64 Z3272 64)⟩,⟨⟨Z605,Z5381,Z605,Z605⟩,⟨Z1501,Z6844,Z1501,Z1501⟩,(R u113 Z2509 113),Z3593⟩,⟨⟨Z991,(R Z5529 u124 124),Z991,Z991⟩,⟨Z1652,(R Z7281 u58 58),Z1652,Z1652⟩,(R u113 Z2708 113),Z4104⟩,⟨⟨Z1154,Z5749,Z1154,Z1154⟩,⟨Z2022,Z7522,Z2022,Z2022⟩,Z2876,Z4680⟩⟩,⟨⟨⟨(R u72 Z333 72),(R Z5221 u86 86),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1381,Z6456,Z1381,Z1381⟩,⟨(R u107 Z2277 107),(R Z7757 u58 58),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3325⟩,⟨⟨(R u78 Z703 78),(R Z5426 u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u62 (R u26 Z1537 26) 62),Z7086,(R u62 (R u26 Z1537 26) 62),(R u62 (R u26 Z1537 26) 62)⟩,(R u49 Z2529 49),Z3680⟩,⟨⟨Z1007,Z5567,Z1007,Z1007⟩,⟨Z1755,Z7418,Z1755,Z1755⟩,(R (R (R Z2785 u86 86) u102 102) u126 126),(R Z4330 u86 86)⟩,⟨⟨Z1176,(R Z5776 u124 124),Z1176,Z1176⟩,⟨Z2066,Z7573,Z2066,Z2066⟩,(R (R Z2993 u124 124) u126 126),Z4940⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5274 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1414 26),Z6588,(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2327 109),Z7819,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3439⟩,⟨⟨(R u16 Z784 16),(R (R Z5465 u86 86) u102 102),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1599,Z7167,Z1599,Z1599⟩,(R u113 Z2602 113),Z3733⟩,⟨⟨Z1030,Z5658,Z1030,Z1030⟩,⟨Z1853,(R Z7442 u58 58),Z1853,Z1853⟩,Z2828,Z4496⟩,⟨⟨Z1193,Z5813,Z1193,Z1193⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7608,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3047 u124 124),Z4974⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4996,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1199,(R Z5828 u102 102),Z1199,Z1199⟩,⟨Z2177,(R Z7628 u58 58),Z2177,Z2177⟩,(R Z3076 u58 58)⟩,⟨⟨(R u26 Z469 26),(R Z5288 u102 102),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1420,Z6736,Z1420,Z1420⟩,⟨(R u45 Z2334 45),(R Z7844 u58 58),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5470 u86 86) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,Z7194,Z1604,Z1604⟩,(R u113 Z2614 113),Z3763⟩,⟨⟨Z1038,Z5676,Z1038,Z1038⟩,⟨Z1863,Z7448,Z1863,Z1863⟩,Z2836,Z4534⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5035 u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z1244 72),Z5859,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u107 Z2228 107),(R Z7658 u58 58),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u107 Z556 107),(R Z5332 u102 102),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1462 u90 90) u124 124),Z6801,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R Z2482 u128 128),Z3548⟩,⟨⟨Z959,(R Z5494 u86 86),Z959,Z959⟩,⟨(R u64 Z1632 64),Z7244,(R u64 Z1632 64),(R u64 Z1632 64)⟩,(R Z2675 u124 124),Z3864⟩,⟨⟨Z1104,(R Z5722 u124 124),Z1104,Z1104⟩,⟨(R (R Z1939 u69 69) u102 102),Z7479,(R (R Z1939 u69 69) u102 102),(R (R Z1939 u69 69) u102 102)⟩,(R u64 Z2854 64),(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u72 Z186 72),Z5204,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u26 Z1313 26),Z6316,(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2245 43),(R Z7721 u58 58),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R Z616 u80 80),(R Z5393 u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1514,Z6853,Z1514,Z1514⟩,(R u113 Z2515 113),Z3613⟩,⟨⟨Z996,Z5546,Z996,Z996⟩,⟨(R Z1673 u128 128),Z7402,(R Z1673 u128 128),(R Z1673 u128 128)⟩,(R u113 Z2719 113),Z4236⟩,⟨⟨Z1160,(R Z5758 u124 124),Z1160,Z1160⟩,⟨Z2046,Z7535,Z2046,Z2046⟩,(R Z2887 u128 128),(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R u72 (R u70 Z380 70) 72),Z5251,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1388,(R Z6486 u58 58),Z1388,Z1388⟩,⟨(R u45 Z2312 45),Z7777,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3355⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z5447 u86 86),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1578,Z7109,Z1578,Z1578⟩,(R u113 Z2552 113),Z3691⟩,⟨⟨Z1018,Z5576,Z1018,Z1018⟩,⟨(R u107 Z1815 107),Z7425,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2810,(R Z4352 u86 86)⟩,⟨⟨Z1181,(R Z5783 u124 124),Z1181,Z1181⟩,⟨(R u72 Z2082 72),(R Z7586 u58 58),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R (R (R Z2998 u90 90) u124 124) u126 126),(R Z4949 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z5007,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1206,(R Z5834 u102 102),Z1206,Z1206⟩,⟨Z2202,(R Z7641 u58 58),Z2202,Z2202⟩,(R u45 Z3121 45)⟩,⟨⟨(R u78 Z492 78),Z5299,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u26 Z1424 26),Z6751,(R u26 Z1424 26),(R u26 Z1424 26)⟩,(R u109 (R u78 Z2359 78) 109),Z3496⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5477 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1608,(R Z7213 u58 58),Z1608,Z1608⟩,Z2645,Z3799⟩,⟨⟨Z1065,Z5689,Z1065,Z1065⟩,⟨Z1877,Z7453,Z1877,Z1877⟩,Z2840,Z4556⟩⟩,⟨⟨⟨Z141,Z5042,Z141,Z141⟩,⟨Z1254,(R Z5867 u124 124),Z1254,Z1254⟩,⟨(R u107 Z2233 107),Z7669,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z565,Z5339,Z565,Z565⟩,⟨Z1489,Z6810,Z1489,Z1489⟩,(R (R Z2486 u80 80) u128 128),Z3569⟩,⟨⟨Z983,(R Z5499 u86 86),Z983,Z983⟩,⟨(R u16 Z1637 16),Z7253,(R u16 Z1637 16),(R u16 Z1637 16)⟩,(R Z2679 u124 124),Z3875⟩,⟨⟨Z1113,Z5738,Z1113,Z1113⟩,⟨(R Z1967 u6 6),Z7492,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2859,Z4652⟩⟩,⟨⟨⟨Z300,(R Z5213 u86 86),Z300,Z300⟩,⟨(R u26 Z1321 26),(R Z6344 u58 58),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2251 43),Z7737,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5405 u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1518,Z7069,Z1518,Z1518⟩,(R u113 Z2519 113),Z3641⟩,⟨⟨Z1000,Z5554,Z1000,Z1000⟩,⟨(R (R Z1677 u80 80) u128 128),(R Z7409 u58 58),(R (R Z1677 u80 80) u128 128),(R (R Z1677 u80 80) u128 128)⟩,(R u62 Z2748 62),Z4260⟩,⟨⟨Z1164,(R (R Z5765 u102 102) u124 124),Z1164,Z1164⟩,⟨Z2051,Z7557,Z2051,Z2051⟩,(R Z2892 u128 128),Z4921⟩⟩,⟨⟨⟨(R u72 Z386 72),(R Z5255 u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1397,(R Z6526 u58 58),Z1397,Z1397⟩,⟨(R u109 Z2317 109),Z7783,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3385⟩,⟨⟨Z750,(R (R Z5451 u86 86) u124 124),Z750,Z750⟩,⟨Z1586,Z7137,Z1586,Z1586⟩,(R u113 Z2556 113),Z3710⟩,⟨⟨Z1023,(R Z5581 u124 124),Z1023,Z1023⟩,⟨Z1833,Z7430,Z1833,Z1833⟩,Z2816,Z4378⟩,⟨⟨Z1186,Z5798,Z1186,Z1186⟩,⟨Z2092,Z7597,Z2092,Z2092⟩,(R u43 Z3018 43),(R Z4957 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1216,Z5843,Z1216,Z1216⟩,⟨(R u43 Z2211 43),Z7648,(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u43 Z522 43),Z5306,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1428 26),Z6781,(R u26 Z1428 26),(R u26 Z1428 26)⟩,(R u45 (R u43 Z2394 43) 45),Z3505⟩,⟨⟨Z906,(R (R Z5483 u86 86) u102 102),Z906,Z906⟩,⟨Z1613,Z7222,Z1613,Z1613⟩,Z2651,Z3823⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z5698,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1885,Z7457,Z1885,Z1885⟩,(R u64 Z2845 64),Z4570⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5048 u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1302 u90 90),Z6134,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2237 107),Z7689,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u64 Z3269 64)⟩,⟨⟨Z589,(R Z5370 u124 124),Z589,Z589⟩,⟨Z1496,Z6824,Z1496,Z1496⟩,(R u113 Z2506 113),Z3578⟩,⟨⟨Z988,(R Z5505 u86 86),Z988,Z988⟩,⟨(R u64 Z1643 64),(R Z7263 u58 58),(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u49 Z2687 49),Z3881⟩,⟨⟨Z1151,(R Z5744 u124 124),Z1151,Z1151⟩,⟨Z2017,Z7507,Z2017,Z2017⟩,Z2870,Z4672⟩⟩,⟨⟨⟨(R Z325 u8 8),(R Z5217 u86 86),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R (R u26 Z1333 26) u58 58),Z6404,(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,⟨(R u107 Z2272 107),Z7750,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3317⟩,⟨⟨(R u109 Z660 109),(R Z5412 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u62 (R u26 Z1526 26) 62),Z7074,(R u62 (R u26 Z1526 26) 62),(R u62 (R u26 Z1526 26) 62)⟩,(R u49 Z2525 49),Z3671⟩,⟨⟨Z1004,(R Z5562 u102 102),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7414,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R Z2781 u102 102) u126 126),Z4300⟩,⟨⟨Z1168,(R Z5771 u124 124),Z1168,Z1168⟩,⟨Z2060,Z7569,Z2060,Z2060⟩,(R u113 Z2934 113),Z4932⟩⟩,⟨⟨⟨(R (R u72 Z404 72) u80 80),(R Z5269 u102 102),(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1411,(R Z6564 u58 58),Z1411,Z1411⟩,⟨(R u109 Z2324 109),Z7788,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3433⟩,⟨⟨(R Z775 u80 80),(R Z5460 u86 86),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1591,Z7142,Z1591,Z1591⟩,(R u49 Z2576 49),Z3716⟩,⟨⟨Z1027,(R Z5655 u102 102),Z1027,Z1027⟩,⟨Z1847,Z7436,Z1847,Z1847⟩,Z2821,(R Z4412 u124 124)⟩,⟨⟨Z1190,(R Z5808 u124 124),Z1190,Z1190⟩,⟨(R Z2096 u102 102),Z7601,(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R u107 Z3042 107),(R Z4962 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z5026 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1232,(R Z5851 u124 124),Z1232,Z1232⟩,⟨(R u43 Z2224 43),Z7654,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u64 Z3220 64)⟩,⟨⟨(R u107 Z547 107),(R Z5322 u86 86),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1445,Z6789,Z1445,Z1445⟩,(R u109 (R u107 Z2420 107) 109),Z3540⟩,⟨⟨(R (R Z933 u66 66) u90 90),(R Z5489 u86 86),(R (R Z933 u66 66) u90 90),(R (R Z933 u66 66) u90 90)⟩,⟨Z1617,Z7234,Z1617,Z1617⟩,Z2666,Z3854⟩,⟨⟨Z1097,Z5704,Z1097,Z1097⟩,⟨Z1889,(R Z7466 u58 58),Z1889,Z1889⟩,(R u64 Z2849 64),(R Z4580 u124 124)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5055 u124 124),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u26 Z1308 26),Z6300,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u107 Z2241 107),Z7699,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u64 Z3273 64)⟩,⟨⟨Z607,(R Z5382 u102 102),Z607,Z607⟩,⟨Z1503,Z6849,Z1503,Z1503⟩,(R u113 Z2510 113),Z3594⟩,⟨⟨Z992,Z5531,Z992,Z992⟩,⟨Z1653,(R Z7288 u58 58),Z1653,Z1653⟩,(R u113 Z2712 113),Z4108⟩,⟨⟨Z1155,(R Z5751 u124 124),Z1155,Z1155⟩,⟨Z2025,Z7526,Z2025,Z2025⟩,Z2878,(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u72 Z334 72),Z5230,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1382,Z6458,Z1382,Z1382⟩,⟨(R Z2294 u124 124),(R Z7764 u58 58),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3339⟩,⟨⟨(R u78 (R u70 Z705 70) 78),(R Z5427 u86 86),(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R u78 Z1548 78),Z7091,(R u78 Z1548 78),(R u78 Z1548 78)⟩,(R u49 Z2532 49),Z3682⟩,⟨⟨Z1008,Z5568,Z1008,Z1008⟩,⟨(R (R Z1779 u66 66) u102 102),Z7419,(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,(R (R (R Z2786 u86 86) u102 102) u126 126),(R Z4332 u86 86)⟩,⟨⟨Z1177,Z5778,Z1177,Z1177⟩,⟨(R Z2072 u8 8),(R Z7576 u58 58),(R Z2072 u8 8),(R Z2072 u8 8)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126),Z4941⟩⟩,⟨⟨⟨(R u65 Z446 65),Z5276,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1415 26),(R Z6596 u58 58),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 Z2328 109),(R Z7821 u58 58),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3462⟩,⟨⟨(R u16 Z787 16),(R Z5466 u86 86),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1600,Z7189,Z1600,Z1600⟩,(R u113 Z2603 113),Z3735⟩,⟨⟨Z1031,Z5659,Z1031,Z1031⟩,⟨Z1856,Z7444,Z1856,Z1856⟩,Z2831,Z4498⟩,⟨⟨Z1195,(R Z5815 u124 124),Z1195,Z1195⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7610 u58 58),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u64 Z3057 64),Z4975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4997,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1202,(R (R Z5829 u102 102) u124 124),Z1202,Z1202⟩,⟨(R Z2178 u58 58),(R Z7630 u58 58),(R Z2178 u58 58),(R Z2178 u58 58)⟩,Z3105⟩,⟨⟨(R u26 Z475 26),(R (R Z5289 u102 102) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1421,Z6739,Z1421,Z1421⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7846 u58 58),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3472⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5473 u86 86) u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1605,Z7196,Z1605,Z1605⟩,(R u113 Z2616 113),Z3773⟩,⟨⟨Z1040,(R Z5682 u102 102),Z1040,Z1040⟩,⟨Z1866,Z7449,Z1866,Z1866⟩,Z2837,Z4536⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5037,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1245,(R Z5861 u124 124),Z1245,Z1245⟩,⟨(R u107 Z2229 107),Z7663,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u107 Z557 107),Z5335,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1463 u90 90) u124 124),Z6806,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R Z2483 u80 80),Z3550⟩,⟨⟨Z967,(R Z5495 u86 86),Z967,Z967⟩,⟨(R u16 Z1633 16),(R Z7246 u58 58),(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R Z2676 u124 124),Z3866⟩,⟨⟨Z1106,(R Z5728 u102 102),Z1106,Z1106⟩,⟨Z1955,(R Z7481 u58 58),Z1955,Z1955⟩,(R u64 Z2855 64),(R Z4632 u102 102)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z5205 u124 124),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u26 Z1315 26),Z6332,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u43 Z2246 43),(R Z7725 u58 58),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R Z617 u80 80),(R (R Z5394 u102 102) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1515,(R Z6854 u58 58),Z1515,Z1515⟩,(R u113 Z2516 113),Z3620⟩,⟨⟨Z997,Z5547,Z997,Z997⟩,⟨(R (R Z1674 u80 80) u128 128),Z7403,(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,(R u113 Z2720 113),Z4240⟩,⟨⟨Z1161,Z5760,Z1161,Z1161⟩,⟨Z2047,Z7536,Z2047,Z2047⟩,(R Z2888 u128 128),Z4708⟩⟩,⟨⟨⟨(R u72 (R u70 Z382 70) 72),Z5252,(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨Z1389,Z6502,Z1389,Z1389⟩,⟨(R u109 Z2314 109),Z7778,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3357⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5448 u86 86),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1583,(R Z7116 u58 58),Z1583,Z1583⟩,(R u113 Z2553 113),Z3694⟩,⟨⟨Z1019,Z5577,Z1019,Z1019⟩,⟨(R u107 Z1819 107),Z7426,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2811,(R Z4356 u86 86)⟩,⟨⟨Z1183,Z5785,Z1183,Z1183⟩,⟨Z2083,Z7588,Z2083,Z2083⟩,Z2999,(R Z4952 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5008,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1210,(R (R Z5836 u102 102) u124 124),Z1210,Z1210⟩,⟨Z2203,Z7643,Z2203,Z2203⟩,(R u109 Z3143 109)⟩,⟨⟨(R u78 Z498 78),(R Z5300 u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u26 Z1425 26),Z6755,(R u26 Z1425 26),(R u26 Z1425 26)⟩,(R u109 (R u78 Z2362 78) 109),Z3498⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5478 u86 86) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,Z7215,Z1610,Z1610⟩,Z2646,Z3800⟩,⟨⟨Z1068,Z5693,Z1068,Z1068⟩,⟨Z1880,Z7454,Z1880,Z1880⟩,Z2841,(R Z4560 u102 102)⟩⟩,⟨⟨⟨Z161,Z5043,Z161,Z161⟩,⟨(R u26 Z1255 26),(R Z5870 u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u107 Z2234 107),(R Z7676 u58 58),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u16 Z576 16),Z5358,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1490,(R Z6816 u58 58),Z1490,Z1490⟩,(R u49 Z2490 49),Z3570⟩,⟨⟨Z984,(R (R Z5500 u86 86) u124 124),Z984,Z984⟩,⟨(R u16 Z1639 16),(R Z7255 u58 58),(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R Z2680 u124 124),Z3876⟩,⟨⟨Z1148,Z5739,Z1148,Z1148⟩,⟨(R Z1969 u6 6),(R Z7499 u58 58),(R Z1969 u6 6),(R Z1969 u6 6)⟩,(R u64 Z2860 64),Z4656⟩⟩,⟨⟨⟨Z320,(R (R Z5214 u86 86) u102 102),Z320,Z320⟩,⟨(R u26 Z1324 26),Z6356,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2252 43),(R Z7739 u58 58),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u64 Z3282 64)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5408,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1519,Z7070,Z1519,Z1519⟩,(R u113 Z2520 113),Z3652⟩,⟨⟨Z1001,Z5555,Z1001,Z1001⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7411,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u62 Z2749 62),Z4276⟩,⟨⟨Z1165,(R Z5767 u102 102),Z1165,Z1165⟩,⟨Z2052,Z7561,Z2052,Z2052⟩,(R u113 Z2921 113),(R Z4922 u86 86)⟩⟩,⟨⟨⟨(R u72 (R u70 Z391 70) 72),Z5263,(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1407,(R Z6528 u58 58),Z1407,Z1407⟩,⟨(R u109 Z2319 109),Z7784,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3388⟩,⟨⟨(R Z772 u80 80),(R Z5455 u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1587,Z7138,Z1587,Z1587⟩,(R u113 Z2557 113),Z3712⟩,⟨⟨Z1024,Z5583,Z1024,Z1024⟩,⟨Z1837,(R Z7432 u58 58),Z1837,Z1837⟩,Z2817,Z4380⟩,⟨⟨Z1187,(R Z5799 u124 124),Z1187,Z1187⟩,⟨(R u72 Z2093 72),Z7598,(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R u43 Z3019 43),(R Z4959 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5017,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1224 u8 8),(R Z5844 u124 124),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u43 Z2216 43),(R Z7650 u58 58),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u43 Z531 43),(R Z5307 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u26 Z1429 26),Z6783,(R u26 Z1429 26),(R u26 Z1429 26)⟩,(R u45 (R u43 Z2395 43) 45),Z3506⟩,⟨⟨(R (R (R Z930 u66 66) u86 86) u90 90),(R (R Z5484 u86 86) u102 102),(R (R (R Z930 u66 66) u86 86) u90 90),(R (R (R Z930 u66 66) u86 86) u90 90)⟩,⟨Z1614,Z7223,Z1614,Z1614⟩,Z2653,Z3824⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R Z5699 u124 124),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z1886,Z7458,Z1886,Z1886⟩,Z2846,Z4572⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5050,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1304 u90 90),Z6174,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2238 107),Z7691,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u64 Z3270 64)⟩,⟨⟨Z593,Z5377,Z593,Z593⟩,⟨Z1497,(R Z6827 u58 58),Z1497,Z1497⟩,(R u113 Z2507 113),Z3589⟩,⟨⟨Z989,(R (R Z5507 u86 86) u124 124),Z989,Z989⟩,⟨(R u64 (R u16 Z1644 16) 64),(R Z7270 u58 58),(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,(R u49 Z2688 49),Z4084⟩,⟨⟨Z1152,Z5746,Z1152,Z1152⟩,⟨Z2018,(R Z7510 u58 58),Z2018,Z2018⟩,Z2872,Z4674⟩⟩,⟨⟨⟨(R u72 Z331 72),(R Z5218 u86 86),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1360,Z6416,Z1360,Z1360⟩,⟨(R u107 Z2273 107),(R Z7752 u58 58),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3318⟩,⟨⟨(R u109 Z663 109),Z5414,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u62 Z1528 62),Z7078,(R u62 Z1528 62),(R u62 Z1528 62)⟩,(R u49 Z2526 49),Z3672⟩,⟨⟨Z1005,(R (R Z5563 u102 102) u124 124),Z1005,Z1005⟩,⟨Z1742,Z7415,Z1742,Z1742⟩,(R (R Z2783 u86 86) u102 102),(R Z4302 u124 124)⟩,⟨⟨Z1173,Z5774,Z1173,Z1173⟩,⟨Z2061,Z7570,Z2061,Z2061⟩,(R u113 Z2937 113),Z4933⟩⟩,⟨⟨⟨(R u65 Z434 65),Z5272,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,Z6585,Z1412,Z1412⟩,⟨(R u109 Z2325 109),Z7791,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3434⟩,⟨⟨Z776,(R (R Z5461 u86 86) u124 124),Z776,Z776⟩,⟨Z1592,(R Z7143 u58 58),Z1592,Z1592⟩,(R u49 Z2579 49),Z3719⟩,⟨⟨Z1028,Z5656,Z1028,Z1028⟩,⟨Z1849,Z7438,Z1849,Z1849⟩,Z2822,Z4488⟩,⟨⟨Z1191,Z5810,Z1191,Z1191⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7602,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3044 107),(R (R Z4963 u86 86) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z5031 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u72 Z1235 72),(R Z5854 u124 124),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u43 Z2225 43),Z7655,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3252⟩,⟨⟨(R u107 Z548 107),(R Z5323 u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1447,(R Z6791 u58 58),Z1447,Z1447⟩,(R u109 (R u107 Z2421 107) 109),Z3545⟩,⟨⟨(R (R (R Z934 u66 66) u86 86) u90 90),(R Z5490 u86 86),(R (R (R Z934 u66 66) u86 86) u90 90),(R (R (R Z934 u66 66) u86 86) u90 90)⟩,⟨Z1618,(R Z7236 u58 58),Z1618,Z1618⟩,Z2667,Z3858⟩,⟨⟨Z1099,(R Z5706 u124 124),Z1099,Z1099⟩,⟨Z1890,Z7469,Z1890,Z1890⟩,Z2850,(R Z4592 u102 102)⟩⟩,⟨⟨⟨Z176,Z5198,Z176,Z176⟩,⟨(R u26 Z1309 26),Z6304,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2242,(R Z7703 u58 58),Z2242,Z2242⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z612 u80 80),Z5385,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1506,Z6850,Z1506,Z1506⟩,(R u113 Z2511 113),Z3595⟩,⟨⟨Z993,Z5537,Z993,Z993⟩,⟨Z1656,Z7398,Z1656,Z1656⟩,(R u113 Z2713 113),(R Z4109 u124 124)⟩,⟨⟨Z1156,Z5754,Z1156,Z1156⟩,⟨Z2038,Z7531,Z2038,Z2038⟩,Z2879,(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R u72 Z335 72),(R Z5232 u124 124),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1383,Z6460,Z1383,Z1383⟩,⟨(R u45 Z2297 45),Z7769,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3351⟩,⟨⟨(R u78 (R u70 Z714 70) 78),(R (R Z5428 u86 86) u124 124),(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R (R (R Z1567 u86 86) u90 90) u126 126),(R Z7093 u58 58),(R (R (R Z1567 u86 86) u90 90) u126 126),(R (R (R Z1567 u86 86) u90 90) u126 126)⟩,(R u113 Z2549 113),Z3683⟩,⟨⟨Z1009,(R Z5569 u124 124),Z1009,Z1009⟩,⟨(R (R Z1780 u66 66) u102 102),(R Z7421 u58 58),(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,Z2787,(R (R Z4340 u86 86) u102 102)⟩,⟨⟨Z1178,Z5779,Z1178,Z1178⟩,⟨(R Z2074 u8 8),Z7578,(R Z2074 u8 8),(R Z2074 u8 8)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126),Z4942⟩⟩,⟨⟨⟨(R u65 Z449 65),Z5281,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1416 26),(R Z6693 u58 58),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨Z2329,Z7823,Z2329,Z2329⟩,Z3463⟩,⟨⟨(R u16 Z796 16),(R Z5467 u86 86),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1601,Z7190,Z1601,Z1601⟩,(R u113 Z2604 113),Z3737⟩,⟨⟨Z1034,(R Z5660 u124 124),Z1034,Z1034⟩,⟨Z1858,Z7445,Z1858,Z1858⟩,Z2833,Z4500⟩,⟨⟨Z1196,(R Z5823 u102 102),Z1196,Z1196⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7613,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u64 Z3059 64),(R Z4976 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19232 ok19232)
