import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s26849 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 100066833784966) (lf 112163608428616) (lf 100066833784966) (lf 100066833784966)) (node (lf 48933166948361) (lf 846751500763267080) (lf 48933166948361) (lf 48933166948361)) (lf 15906676941)) (node (node (lf 110511187435657) (lf 7600815246673852039192) (lf 110511187435657) (lf 110511187435657)) (node (lf 95119232770189) (lf 122606285078542) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 9003074034455920082956) (lf 1728659) (lf 1728659)) (lf 136905641238745)) (node (node (lf 9731956877) (lf 9371765731446508404766) (lf 9731956877) (lf 9731956877)) (node (lf 134702859460757) (lf 1004406082002976804) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827037) (lf 103364830920760) (lf 1827037) (lf 1827037)) (lf 3359007)) (node (node (lf 10671579283) (lf 112162400469046) (lf 10671579283) (lf 10671579283)) (node (lf 12886450356) (lf 116011093688376) (lf 12886450356) (lf 12886450356)) (node (lf 16443613413) (lf 134148203675696) (lf 16443613413) (lf 16443613413)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 6641584550441164013584) (lf 1409359877) (lf 1409359877)) (node (lf 31339370061861) (lf 136353669906516) (lf 31339370061861) (lf 31339370061861)) (node (lf 15772262603) (lf 87970325856268) (lf 15772262603) (lf 15772262603)) (lf 16040960233)) (node (node (lf 13624254603) (lf 136349643374616) (lf 13624254603) (lf 13624254603)) (node (lf 35737416605713) (lf 1071979316391034894) (lf 35737416605713) (lf 35737416605713)) (node (lf 974937) (lf 8707709957593427836942) (lf 974937) (lf 974937)) (lf 140204578889919)) (node (node (lf 3556974613) (lf 1376296) (lf 3556974613) (lf 3556974613)) (node (lf 105015642841255) (lf 116009617260582) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241820749) (lf 90163711967268) (lf 6241820749) (lf 6241820749)) (lf 3326247)) (node (node (lf 105014166282383) (lf 123159530176596) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200686117047) (lf 1062972120223285308) (lf 140200686117047) (lf 140200686117047)) (node (lf 16040911047) (lf 1044938474622779448) (lf 16040911047) (lf 16040911047)) (lf 3539285))) (node (node (node (lf 11074183301) (lf 98965710602256) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 116007603929096) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854107422429315212) (lf 747674507178983436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13724918087123332661300)) (node (node (lf 95117487743109) (lf 8265006119719660945432) (lf 95117487743109) (lf 95117487743109)) (node (lf 133052988022930) (lf 1044951121959649300) (lf 133052988022930) (lf 133052988022930)) (node (lf 2023647) (lf 846758097833099284) (lf 2023647) (lf 2023647)) (lf 3252619)) (node (node (lf 954862087250813060) (lf 8265006128515753967656) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953558553) (lf 1004406082405629994) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304993) (lf 9003056033251550101540) (lf 15101304993) (lf 15101304993)) (lf 3277107)) (node (node (lf 864779649745617040) (lf 7822347327737772490804) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35738222010417) (lf 1071986467847127148) (lf 35738222010417) (lf 35738222010417)) (lf 16712016101) (lf 3539297))) (node (node (node (lf 13356032135) (lf 112159850332176) (lf 13356032135) (lf 13356032135)) (node (lf 24741897609229) (lf 122606285062156) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101190289) (lf 846753699786588172) (lf 15101190289) (lf 15101190289)) (lf 8523800631)) (node (node (lf 927820697673220230) (lf 136349643374616) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 64325255864357) (lf 122608164274236) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120901657) (lf 93469226237994) (lf 8120901657) (lf 8120901657)) (lf 3375377)) (node (node (lf 31337759285257) (lf 136350985551916) (lf 31337759285257) (lf 31337759285257)) (node (lf 94300641436780481642561560) (lf 116011630624816) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 133056612319460) (lf 855777391849898026) (lf 133056612319460) (lf 133056612319460)) (lf 3391803)) (node (node (lf 99517413499013) (lf 123157516910646) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 801728703729385480) (lf 117111747322053) (lf 117111747322053)) (lf 15906726091) (lf 3211631)))) (node (node (node (node (lf 155655) (lf 6346364587667236257808) (lf 155655) (lf 155655)) (node (lf 126456052375686) (lf 123158724870216) (lf 126456052375686) (lf 126456052375686)) (node (lf 12101532535098123534344) (lf 7231970428395444469768) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 1067481769849749676)) (node (node (lf 7379382255801213173892) (lf 94568200896536) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739125901) (lf 950352989393338382) (lf 130303739125901) (lf 130303739125901)) (node (lf 64327135043605) (lf 738668407435853838) (lf 64327135043605) (lf 64327135043605)) (lf 1121531563521933528)) (node (node (lf 88520417976457) (lf 112160789856286) (lf 88520417976457) (lf 88520417976457)) (node (lf 1098981675319574676) (lf 1044951123033391140) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810587) (lf 882808891795603516) (lf 1810587) (lf 1810587)) (lf 3490079)) (node (node (lf 156134677839884) (lf 116561118134336) (lf 156134677839884) (lf 156134677839884)) (node (lf 1564735) (lf 116011630624824) (lf 1564735) (lf 1564735)) (node (lf 16443547813) (lf 1062952873400696880) (lf 16443547813) (lf 16443547813)) (lf 3375437))) (node (node (node (lf 2483134469) (lf 7822176171160722800656) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999397) (lf 139653010145376) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 882793497290637324) (lf 1679437) (lf 1679437)) (lf 15973843176)) (node (node (lf 13624500363) (lf 7379508360984463310872) (lf 13624500363) (lf 13624500363)) (node (lf 1369121227708629008) (lf 1004392886789505044) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 581655) (lf 87970862792724) (lf 581655) (lf 581655)) (lf 1148555360443547838)) (node (node (lf 83418980840614172431630340) (lf 7822230227550390878248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505322663) (lf 950363986120392742) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804045) (lf 1062939679261065252) (lf 14832804045) (lf 14832804045)) (lf 3260715)) (node (node (lf 8191210140627843072142) (lf 1835104) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139650863194294) (lf 1062965523287736382) (lf 139650863194294) (lf 139650863194294)) (node (lf 9076870068535266164902) (lf 882809985133166648) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473751))) (node (node (node (lf 1006706695) (lf 100065222246416) (lf 1006706695) (lf 1006706695)) (node (lf 1342130966025822218) (lf 122604673761288) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 12322920488879339945998) (lf 6936741460621285212172) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 136905641205973)) (node (node (lf 918828891648401546) (lf 8265042148516679974936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638579237) (lf 1071972719723921428) (lf 31339638579237) (lf 31339638579237)) (node (lf 2023575) (lf 8707709960891962720276) (lf 2023575) (lf 2023575)) (lf 3350935)) (node (node (lf 2080563207) (lf 9150485872852442087464) (lf 2080563207) (lf 2080563207)) (node (lf 35737953542185) (lf 1044951123436044330) (lf 35737953542185) (lf 35737953542185)) (node (lf 876645) (lf 1044926379994775590) (lf 876645) (lf 876645)) (lf 3506485)) (node (node (lf 8265006124671624741008) (lf 123157382692916) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 11806208975238779568176) (lf 720652915320127496) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16712016073) (lf 3178857))) (node (node (node (lf 40133852274697) (lf 123154966773776) (lf 40133852274697) (lf 40133852274697)) (node (lf 59926403964941) (lf 122604942131212) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843405) (lf 1098955282677432332) (lf 1843405) (lf 1843405)) (lf 16712130743)) (node (node (lf 1187857) (lf 9371702681051725103134) (lf 1187857) (lf 1187857)) (node (lf 64325524299797) (lf 129757338665068) (lf 64325524299797) (lf 64325524299797)) (node (lf 14564368537) (lf 1062942981286101034) (lf 14564368537) (lf 14564368537)) (lf 3178773)) (node (node (lf 10330573028832560988168) (lf 9150404810258172526636) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4228276267) (lf 129757338239024) (lf 4228276267) (lf 4228276267)) (node (lf 7047258181) (lf 1062942977796014122) (lf 7047258181) (lf 7047258181)) (lf 3350935)) (node (node (lf 1026915284316102788) (lf 9150485886046581620800) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1026937276964864197) (lf 6125057697579801018376) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16040943787) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 9150269686876188377104) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 116561923440716) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564270277) (lf 720654015100207116) (lf 14564270277) (lf 14564270277)) (lf 1648378493627318350)) (node (node (lf 7379454317793767399556) (lf 7822194189957278826520) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 130304812884109) (lf 122605076414478) (lf 130304812884109) (lf 130304812884109)) (node (lf 134705007239381) (lf 78069084061710) (lf 134705007239381) (lf 134705007239381)) (lf 1040507)) (node (node (lf 720655664502898824) (lf 123155906297886) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 31339772796967) (lf 1071972720797663268) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728667) (lf 747687701318516772) (lf 1728667) (lf 1728667)) (lf 3227941)) (node (node (lf 1279072875734794252) (lf 136352864600136) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 35738356211743) (lf 129757338239032) (lf 35738356211743) (lf 35738356211743)) (node (lf 7449944167) (lf 1062957271447273520) (lf 7449944167) (lf 7449944167)) (lf 3408207))) (node (node (node (lf 4630814725) (lf 9371702673355143708688) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128457) (lf 950336496316022792) (lf 57727649128457) (lf 57727649128457)) (node (lf 12249124504285601153036) (lf 1098966279404814348) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16577880243)) (node (node (lf 5167489035) (lf 98966247473176) (lf 5167489035) (lf 5167489035)) (node (lf 1466419) (lf 116008409235476) (lf 1466419) (lf 1466419)) (node (lf 1827033) (lf 6936714443421567451156) (lf 1827033) (lf 1827033)) (lf 8523817057)) (node (node (lf 99516071190661) (lf 7379517376979811090472) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986125593821334) (lf 1062965521677123622) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1040479) (lf 1044925280483213348) (lf 1040479) (lf 1040479)) (lf 3211569)) (node (node (lf 123705863954585) (lf 7600878312461798129716) (lf 123705863954585) (lf 123705863954585)) (node (lf 139650796011678) (lf 1062965523690389572) (lf 139650796011678) (lf 139650796011678)) (node (lf 13282128667113555558440) (lf 8781532987974186729532) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440987))) (node (node (node (lf 4765048839) (lf 8265006115321614434320) (lf 4765048839) (lf 4765048839)) (node (lf 128654404575370) (lf 950367282642059272) (lf 128654404575370) (lf 128654404575370)) (node (lf 16040714383) (lf 76969572433932) (lf 16040714383) (lf 16040714383)) (lf 1117027414004498644)) (node (node (lf 43431850270727) (lf 112160387203096) (lf 43431850270727) (lf 43431850270727)) (node (lf 33538661834773) (lf 116009618112550) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973385289) (lf 90170691354660) (lf 5973385289) (lf 5973385289)) (lf 3293449)) (node (node (lf 10268893319) (lf 112161460944936) (lf 10268893319) (lf 10268893319)) (node (lf 66524279119897) (lf 1099000916034355242) (lf 66524279119897) (lf 66524279119897)) (node (lf 942187) (lf 7010609516003201613862) (lf 942187) (lf 942187)) (lf 3424567)) (node (node (lf 10773348927599370633253) (lf 105565330604086) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 12953567392) (lf 630578718380752904) (lf 12953567392) (lf 12953567392)) (lf 9150634525732254580904) (lf 3309929))) (node (node (node (lf 79791760605864921497911300) (lf 6641539518842936737816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538393350157) (lf 846753702135431180) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101141137) (lf 8707709956493916209164) (lf 15101141137) (lf 15101141137)) (lf 17114783927)) (node (node (lf 26939175837705) (lf 1294366) (lf 26939175837705) (lf 26939175837705)) (node (lf 103915996995749) (lf 950352990869733412) (lf 103915996995749) (lf 103915996995749)) (node (lf 16711885001) (lf 10737877040) (lf 16711885001) (lf 16711885001)) (lf 3408153)) (node (node (lf 119307280490633) (lf 9371864818334892130348) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548349) (lf 950362887414054962) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 8707709972986590625834) (lf 7315693605) (lf 7315693605)) (lf 3473729)) (node (node (lf 1324087979945549830) (lf 9150512907644345892928) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1026937276964839556) (lf 8560027915313891016712) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1941613) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 6641539514444890226704) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 116562057658446) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638143177) (lf 6936642381429482881036) (lf 15638143177) (lf 15638143177)) (lf 17114718415)) (node (node (lf 2885804043) (lf 109961363914776) (lf 2885804043) (lf 2885804043)) (node (lf 1062952877763674252) (lf 1044951121556996110) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834406036) (lf 846754799298215950) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523833455)) (node (node (lf 10403094675) (lf 100066832859176) (lf 10403094675) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 950352991003951142) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 765702099828031524) (lf 1810525) (lf 1810525)) (lf 3162407)) (node (node (lf 1288081174635470862) (lf 139651667968076) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 8523341879) (lf 950367286131720252) (lf 8523341879) (lf 8523341879)) (node (lf 16040927463) (lf 1098976173398360114) (lf 16040927463) (lf 16040927463)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 136349106503696) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 950349690455752712) (lf 128104447402121) (lf 128104447402121)) (node (lf 13758931085) (lf 6936714439023520940044) (lf 13758931085) (lf 13758931085)) (lf 66528305913909)) (node (node (lf 5167751181) (lf 7379562404179991855128) (lf 5167751181) (lf 5167751181)) (node (lf 133602945179827) (lf 122605479067668) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728711) (lf 846758097833033748) (lf 1728711) (lf 1728711)) (lf 211114286383168)) (node (node (lf 810731505810817156) (lf 9371765736944066543656) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813353) (lf 122606955397162) (lf 31339772813353) (lf 31339772813353)) (node (lf 2089183) (lf 8560136017098110894116) (lf 2089183) (lf 2089183)) (lf 3326257)) (node (node (lf 106113677861009) (lf 7822320306140008218676) (lf 106113677861009) (lf 106113677861009)) (node (lf 4362592317) (lf 1062977069569114216) (lf 4362592317) (lf 4362592317)) (node (lf 16712016103) (lf 8781713131959281877052) (lf 16712016103) (lf 16712016103)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 109960827043856) (lf 13355786375) (lf 13355786375)) (node (lf 33538393350187) (lf 1062972116733624328) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695949) (lf 1044912086343614476) (lf 1695949) (lf 1695949)) (lf 1103514964915290292)) (node (node (lf 9961593089371192508422) (lf 9371873814539030609944) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538930286629) (lf 14966587440) (lf 33538930286629) (lf 33538930286629)) (node (lf 8120967257) (lf 91270202982438) (lf 8120967257) (lf 8120967257)) (lf 3293453)) (node (node (lf 12282159239) (lf 136350717116456) (lf 12282159239) (lf 12282159239)) (node (lf 66524279021593) (lf 14965735472) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990885) (lf 8781496947082539794470) (lf 1990885) (lf 1990885)) (lf 3227961)) (node (node (lf 99517413531813) (lf 9371864823832450269238) (lf 99517413531813) (lf 99517413531813)) (node (lf 55530505183301) (lf 6936615357632695353352) (lf 55530505183301) (lf 55530505183301)) (lf 7449960491) (lf 3244397))) (node (node (node (lf 84122371432583) (lf 92369177608216) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723173) (lf 1044957718492545036) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728595) (lf 8707718963693170966540) (lf 1728595) (lf 1728595)) (lf 8121131065)) (node (node (lf 1225005488064806920) (lf 98966650126366) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 134702322573477) (lf 1004400584444756004) (lf 134702322573477) (lf 134702322573477)) (node (lf 761931) (lf 129753110380592) (lf 761931) (lf 761931)) (lf 3440925)) (node (node (lf 972865490711134356) (lf 116560312827956) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 499757) (lf 1062965522482430002) (lf 499757) (lf 499757)) (node (lf 15906709733) (lf 97860293378096) (lf 15906709733) (lf 15906709733)) (lf 3195205)) (node (node (lf 1324114369164140550) (lf 9150593972437638709312) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 15503794375) (lf 8560036922513145774088) (lf 15503794375) (lf 15503794375)) (lf 1639370194860736556) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 126456052383911) (lf 113263120072776) (lf 126456052383911) (lf 126456052383911)) (node (lf 57729259970569) (lf 1044909887320358920) (lf 57729259970569) (lf 57729259970569)) (lf 15906676909)) (node (node (lf 110512261177481) (lf 7822176175558769311768) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125925) (lf 950349690858405902) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 720657313769357326) (lf 1744981) (lf 1744981)) (lf 1121531563521933528)) (node (node (lf 88520417992841) (lf 105563719991326) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702322458773) (lf 950363985986175012) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 127554087092280) (lf 1810643) (lf 1810643)) (lf 3408159)) (node (node (lf 10671579275) (lf 116560447045686) (lf 10671579275) (lf 10671579275)) (node (lf 12886450348) (lf 122608163455032) (lf 12886450348) (lf 12886450348)) (node (lf 15906676933) (lf 855787287454646320) (lf 15906676933) (lf 15906676933)) (lf 3375433))) (node (node (node (lf 2483101701) (lf 6715371526736136437776) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 139652204838996) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278987) (lf 801728703997820940) (lf 15772278987) (lf 15772278987)) (lf 1958125)) (node (node (lf 10403045515) (lf 1245208) (lf 10403045515) (lf 10403045515)) (node (lf 35737416572945) (lf 1098994317085540366) (lf 35737416572945) (lf 35737416572945)) (node (lf 729111) (lf 8781496933888400261134) (lf 729111) (lf 729111)) (lf 140204578824383)) (node (node (lf 5704458261) (lf 139649252048936) (lf 5704458261) (lf 5704458261)) (node (lf 105015642841239) (lf 122606687027238) (lf 105015642841239) (lf 105015642841239)) (node (lf 761941) (lf 846766893926055972) (lf 761941) (lf 761941)) (lf 3162411)) (node (node (lf 105014032031887) (lf 136353669906516) (lf 105014032031887) (lf 105014032031887)) (node (lf 140200686117023) (lf 1071972722408276028) (lf 140200686117023) (lf 140200686117023)) (node (lf 16040911015) (lf 1062952873400696888) (lf 16040911015) (lf 16040911015)) (lf 3359063))) (node (node (node (lf 13221666949) (lf 7084369458605781860368) (lf 13221666949) (lf 13221666949)) (node (lf 127554691580040) (lf 122604673695752) (lf 127554691580040) (lf 127554691580040)) (node (lf 1695823) (lf 6936723446222775697420) (lf 1695823) (lf 1695823)) (lf 136905641320661)) (node (node (lf 774698310208405636) (lf 9150449835259330035736) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133053122240658) (lf 1044957719029415956) (lf 133053122240658) (lf 133053122240658)) (node (lf 1826967) (lf 1044916484390191124) (lf 1826967) (lf 1826967)) (lf 3260675)) (node (node (lf 1237015) (lf 9150449844055423057960) (lf 1237015) (lf 1237015)) (node (lf 66524816023607) (lf 950363986388828202) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101272225) (lf 6936741474914936373286) (lf 15101272225) (lf 15101272225)) (lf 3309875)) (node (node (lf 1008894837821472912) (lf 113261777895476) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4362575929) (lf 1099008065611399276) (lf 4362575929) (lf 4362575929)) (lf 15638241449) (lf 3162467))) (node (node (node (lf 1122313) (lf 9371864802941729341456) (lf 1122313) (lf 1122313)) (node (lf 59926403964965) (lf 1004392886252634124) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695889) (lf 882782497342423052) (lf 1695889) (lf 1695889)) (lf 16712130803)) (node (node (lf 927828394321764490) (lf 139648178307096) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64325255864341) (lf 122608298491966) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101272277) (lf 846770199171924010) (lf 15101272277) (lf 15101272277)) (lf 3408145)) (node (node (lf 10330428896601853558792) (lf 1409068) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228358195) (lf 122608700391472) (lf 4228358195) (lf 4228358195)) (node (lf 1876069) (lf 1062942977795948586) (lf 1876069) (lf 1876069)) (lf 3440955)) (node (node (lf 125906229502117) (lf 136351656640566) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 87970057486344) (lf 125908377215173) (lf 125908377215173)) (lf 15906726059) (lf 3244399)))) (node (node (node (node (lf 155659) (lf 7084234350616960499728) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 136352864600136) (lf 1384489) (lf 1384489)) (node (lf 12101532535098123517960) (lf 8560136001704948105224) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 1957999)) (node (node (lf 7379454313395251101828) (lf 6641602569237720039448) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 103915460010125) (lf 122605076348942) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632900) (lf 6936714440123032567822) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905708339416)) (node (node (lf 9731940489) (lf 9371864810638310735902) (lf 9731940489) (lf 9731940489)) (node (lf 1098977826827436180) (lf 1044957720103157796) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056415) (lf 1044938478381236284) (lf 2056415) (lf 2056415)) (lf 3522847)) (node (node (lf 156136825323532) (lf 1572928) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362592311) (lf 127557509644344) (lf 4362592311) (lf 4362592311)) (node (lf 15369543845) (lf 1071960072789655600) (lf 15369543845) (lf 15369543845)) (lf 3391821))) (node (node (node (lf 4630618117) (lf 8264898028930557345808) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 139654620758136) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 1044923083876270092) (lf 42336231399437) (lf 42336231399437)) (lf 1990771)) (node (node (lf 7453250302387237781643) (lf 7600869289869380583448) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369129474381414416) (lf 950350790772703252) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 974871) (lf 846764700808478740) (lf 974871) (lf 974871)) (lf 1148555359906676926)) (node (node (lf 99516071190675) (lf 9150395800859894513704) (lf 99516071190675) (lf 99516071190675)) (node (lf 855784546461073558) (lf 1004407181648838694) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123160135106764) (lf 801730897383931940) (lf 123160135106764) (lf 123160135106764)) (lf 3309867)) (node (node (lf 8191210140077751713934) (lf 2031736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1144019871287656606) (lf 1062972120357503038) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1908841) (lf 8707718990081450033212) (lf 1908841) (lf 1908841)) (lf 3539287))) (node (node (node (lf 2617319431) (lf 9371765723749927010320) (lf 2617319431) (lf 2617319431)) (node (lf 11544125578) (lf 950362884595482632) (lf 11544125578) (lf 11544125578)) (node (lf 12322920488879339913230) (lf 7010528436916257636364) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 136905641205941)) (node (node (lf 918828891447050372) (lf 109961363914776) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638579221) (lf 1098994317488193556) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002143725928598) (lf 9002857866071852417044) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3178761)) (node (node (lf 3691241495) (lf 109962437656616) (lf 3691241495) (lf 3691241495)) (node (lf 35737953542169) (lf 1062965521945559082) (lf 35737953542169) (lf 35737953542169)) (node (lf 942181) (lf 6936777503711955402790) (lf 942181) (lf 942181)) (lf 3522869)) (node (node (lf 1008911880453030032) (lf 136351522422836) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115691421857) (lf 6051162634893771505672) (lf 106115691421857) (lf 106115691421857)) (lf 16712016041) (lf 3211625))) (node (node (node (lf 40134926016521) (lf 136349106503696) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538393350181) (lf 122604942196748) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101173905) (lf 7010609501709550452748) (lf 15101173905) (lf 15101173905)) (lf 17114783987)) (node (node (lf 9346855575561) (lf 94568603549726) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987297813) (lf 130856044986478) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272265) (lf 1071950180540858410) (lf 15101272265) (lf 15101272265)) (lf 3227925)) (node (node (lf 10330573028832560971784) (lf 105564659515436) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8254808107) (lf 130856849883184) (lf 8254808107) (lf 8254808107)) (node (lf 7047258149) (lf 7010609518202224869418) (lf 7047258149) (lf 7047258149)) (lf 3375425)) (node (node (lf 1026919682362613892) (lf 109964048269376) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 954875284611965060) (lf 738665108900970504) (lf 954875284611965060) (lf 954875284611965060)) (lf 16846250155) (lf 3178869)))) (node (node (node (node (lf 1204357) (lf 83572547584016) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 123158993305676) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012101) (lf 6936615359831718608908) (lf 15638012101) (lf 15638012101)) (lf 17114718443)) (node (node (lf 1138699) (lf 9150359763266782461976) (lf 1138699) (lf 1138699)) (node (lf 846771849111306380) (lf 950362884998135822) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 134704470204565) (lf 846754799298150414) (lf 134704470204565) (lf 134704470204565)) (lf 17114816755)) (node (node (lf 1543675923) (lf 136350046027806) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508531) (lf 1071979317867429924) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056395) (lf 747687701855387684) (lf 2056395) (lf 2056395)) (lf 3260709)) (node (node (lf 1302559) (lf 1638472) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 130856044576824) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047274535) (lf 1099005860212703280) (lf 7047274535) (lf 7047274535)) (lf 3457359))) (node (node (node (lf 9463472261) (lf 105562780467216) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 1004379691844468744) (lf 57728185999369) (lf 57728185999369)) (node (lf 12249124504285601103884) (lf 6272631652368769122316) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16846315699)) (node (node (lf 3020038157) (lf 7600878297068635340824) (lf 3020038157) (lf 3020038157)) (node (lf 3691421747) (lf 122605479002132) (lf 3691421747) (lf 3691421747)) (node (lf 1777863) (lf 9002749779680795328532) (lf 1777863) (lf 1777863)) (lf 8523817025)) (node (node (lf 117108257235077) (lf 7527091329569755938856) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220062870) (lf 1071972720931880998) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 778271) (lf 1098968476816965668) (lf 778271) (lf 778271)) (lf 3244337)) (node (node (lf 106113677910161) (lf 100067638165556) (lf 106113677910161) (lf 106113677910161)) (node (lf 1581121) (lf 1062972120760156228) (lf 1581121) (lf 1581121)) (node (lf 108807751456828358694338600) (lf 8707908141265799938108) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 9150449830861283524624) (lf 9597689991) (lf 9597689991)) (node (lf 15704875146) (lf 1044951121154342920) (lf 15704875146) (lf 15704875146)) (node (lf 131405532684431) (lf 846753699786522636) (lf 131405532684431) (lf 131405532684431)) (lf 1117027414004498612)) (node (node (lf 43432789811215) (lf 9371864807339775852568) (lf 43432789811215) (lf 43432789811215)) (node (lf 29140480991253) (lf 122606687879206) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901717) (lf 846766900637040676) (lf 8120901717) (lf 8120901717)) (lf 3326217)) (node (node (lf 12282175639) (lf 9150539916047970631720) (lf 12282175639) (lf 12282175639)) (node (lf 35737953443865) (lf 116010422517808) (lf 35737953443865) (lf 35737953443865)) (node (lf 1594336947366314084) (lf 7231970444888118886438) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3506487)) (node (node (lf 10773348923201055662084) (lf 109963377180726) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12953551008) (lf 6936606350433440595976) (lf 12953551008) (lf 12953551008)) (lf 1925227) (lf 3342697))) (node (node (node (lf 79791760605869319544422404) (lf 7084261376612771282968) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477755949) (lf 1004406080392364044) (lf 59927477755949) (lf 59927477755949)) (node (lf 1646737) (lf 8781496932788888633356) (lf 1646737) (lf 1646737)) (lf 16577781943)) (node (node (lf 10035244958226898321416) (lf 139648580960286) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 103915996995733) (lf 1004396186398179364) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564270233) (lf 103364830920752) (lf 14564270233) (lf 14564270233)) (lf 3424537)) (node (node (lf 119307817394313) (lf 9150539918246993887276) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362575925) (lf 950363986925699122) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 8781496949281563050026) (lf 7852564549) (lf 7852564549)) (lf 3506497)) (node (node (lf 1324114369164148775) (lf 113262583201856) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1630279) (lf 747672308155727880) (lf 1630279) (lf 1630279)) (lf 1639370194860933196) (lf 3342709)))) (node (node (node (node (lf 80273610948740) (lf 7526983229984559317008) (lf 80273610948740) (lf 80273610948740)) (node (lf 31338833174537) (lf 136353267253326) (lf 31338833174537) (lf 31338833174537)) (node (lf 15638012041) (lf 8707529812508821061644) (lf 15638012041) (lf 15638012041)) (lf 140203773485263)) (node (node (lf 9597722763) (lf 112160387203096) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763625100) (lf 1044957718626762766) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9002984002601856041108) (lf 855761998687174670) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523735103)) (node (node (lf 12013707411) (lf 105564391079976) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 116009617195046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321749) (lf 6936741473815424745508) (lf 6510321749) (lf 6510321749)) (lf 3211559)) (node (node (lf 10551960982613777367054) (lf 136353267253326) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8523341855) (lf 1044951124644003900) (lf 8523341855) (lf 8523341855)) (node (lf 16577798375) (lf 7010609522600271380530) (lf 16577798375) (lf 16577798375)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 1179664) (lf 10000375941) (lf 10000375941)) (node (lf 128104447385737) (lf 1004392885984198664) (lf 128104447385737) (lf 128104447385737)) (node (lf 14832738445) (lf 7010501415318493364236) (lf 14832738445) (lf 14832738445)) (lf 13724918087124272316468)) (node (node (lf 81000834017446539126980612) (lf 7527136356769936703512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100067639189650) (lf 950362885400789012) (lf 100067639189650) (lf 100067639189650)) (node (lf 2023635) (lf 1062930883168043028) (lf 2023635) (lf 2023635)) (lf 3162371)) (node (node (lf 954846693886673028) (lf 7379562412976084877352) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772813337) (lf 950357389318963242) (lf 31339772813337) (lf 31339772813337)) (node (lf 1826975) (lf 8707709969688055742500) (lf 1826975) (lf 1826975)) (lf 3162419)) (node (node (lf 123705863905425) (lf 109963242962996) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738356228145) (lf 1062977070374420584) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638257833) (lf 9003074060844199149628) (lf 15638257833) (lf 15638257833)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 9371846788543219826704) (lf 11208351879) (lf 11208351879)) (node (lf 26941055131661) (lf 1071972718918615048) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101190345) (lf 1062926485121531916) (lf 15101190345) (lf 15101190345)) (lf 1117027413064843444)) (node (node (lf 87420906365067) (lf 9150539907251877609496) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538930286613) (lf 116010423418930) (lf 33538930286613) (lf 33538930286613)) (node (lf 6510288921) (lf 846768000148668454) (lf 6510288921) (lf 6510288921)) (lf 3326221)) (node (node (lf 6715326495144419672198) (lf 139649252048936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 94298575369917379513745432) (lf 116011093688368) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1925351) (lf 9002857875967457067046) (lf 1925351) (lf 1925351)) (lf 3277113)) (node (node (lf 125905692598437) (lf 113261912113206) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953940561512800755716) (lf 747685508200841224) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7181262891) (lf 3309933))) (node (node (node (lf 110512261111943) (lf 6641584554839210524696) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926403915789) (lf 1062965519932293132) (lf 59926403915789) (lf 59926403915789)) (node (lf 696403) (lf 8707745985290935238668) (lf 696403) (lf 696403)) (lf 66528306077753)) (node (node (lf 1225005488064790536) (lf 9371756724247253647390) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 134702322573461) (lf 116009483042852) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007709) (lf 130852622024752) (lf 1007709) (lf 1007709)) (lf 3473693)) (node (node (lf 972861642219094152) (lf 136351522422836) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575925) (lf 1071972721737187378) (lf 4362575925) (lf 4362575925)) (node (lf 16443580645) (lf 846774590507466800) (lf 16443580645) (lf 16443580645)) (lf 3227973)) (node (node (lf 100616656707719) (lf 123158187999296) (lf 100616656707719) (lf 100616656707719)) (node (lf 1035941177416278150) (lf 765686706665242632) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1639370194458083372) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 126455112851590) (lf 9371873840927309676616) (lf 126455112851590) (lf 126455112851590)) (node (lf 12101532535098123534404) (lf 846751500763332616) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 15906480301)) (node (node (lf 110512261243017) (lf 9150341748868272947224) (lf 110512261243017) (lf 110512261243017)) (node (lf 103915460059277) (lf 1004392886386851854) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327672045637) (lf 87970460073998) (lf 64327672045637) (lf 64327672045637)) (lf 136905708437736)) (node (node (lf 9731956873) (lf 109961766567966) (lf 9731956873) (lf 9731956873)) (node (lf 846776247694688404) (lf 1004407181514620964) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810635) (lf 134151156957240) (lf 1810635) (lf 1810635)) (lf 3440927)) (node (node (lf 86871821664394) (lf 1490998) (lf 86871821664394) (lf 86871821664394)) (node (lf 12685050028) (lf 116011227922488) (lf 12685050028) (lf 12685050028)) (node (lf 15906676901) (lf 882808885621522480) (lf 15906676901) (lf 15906676901)) (lf 3408201))) (node (node (node (lf 4630585349) (lf 7084306408210998558736) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128485) (lf 136354475212896) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197963) (lf 87970325921804) (lf 13893197963) (lf 13893197963)) (lf 1958121)) (node (node (lf 11476787339) (lf 139648178307096) (lf 11476787339) (lf 11476787339)) (node (lf 11215908654132547092496) (lf 116009215361044) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 680007) (lf 765699907515662356) (lf 680007) (lf 680007)) (lf 140204310388927)) (node (node (lf 46732801155093) (lf 7379508369780556333096) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322675) (lf 950362886608748582) (lf 135802505322675) (lf 135802505322675)) (node (lf 761933) (lf 855774093315014692) (lf 761933) (lf 761933)) (lf 3195179)) (node (node (lf 8191075032088930599054) (lf 1736788) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200551833759) (lf 1098994320172548156) (lf 140200551833759) (lf 140200551833759)) (node (lf 16577781927) (lf 1071960072789655608) (lf 16577781927) (lf 16577781927)) (lf 3408215))) (node (node (node (lf 13221798021) (lf 7379517363785671557136) (lf 13221798021) (lf 13221798021)) (node (lf 127554691563656) (lf 950357387037261832) (lf 127554691563656) (lf 127554691563656)) (node (lf 12322920488879339946054) (lf 765688905688498188) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 136905641320629)) (node (node (lf 918813498284261508) (lf 105563317338136) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1482805) (lf 1062965520469164052) (lf 1482805) (lf 1482805)) (node (lf 2023623) (lf 1098959680723943444) (lf 2023623) (lf 2023623)) (lf 3285391)) (node (node (lf 2080579607) (lf 105564391079976) (lf 2080579607) (lf 2080579607)) (node (lf 31339772715033) (lf 950367284923760682) (lf 31339772715033) (lf 31339772715033)) (node (lf 1013431976714764448) (lf 91263223595046) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326259)) (node (node (lf 1008911880453079192) (lf 9371873829932193398836) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362575921) (lf 1099008066416705644) (lf 4362575921) (lf 4362575921)) (lf 136904835899593) (lf 3195235))) (node (node (node (lf 40134925950983) (lf 113259361976336) (lf 40134925950983) (lf 40134925950983)) (node (lf 33538124898317) (lf 950352989259120652) (lf 33538124898317) (lf 33538124898317)) (node (lf 15101173961) (lf 1044912086343680012) (lf 15101173961) (lf 15101173961)) (lf 17114800375)) (node (node (lf 927828394321764486) (lf 92369580261406) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 33538661720085) (lf 122608701145156) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564368585) (lf 882798996190953514) (lf 14564368585) (lf 14564368585)) (lf 3457297)) (node (node (lf 10330573011789929414664) (lf 7527082324569524437036) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4228358187) (lf 127558314950704) (lf 4228358187) (lf 4228358187)) (node (lf 7315726437) (lf 6936777505910978658346) (lf 7315726437) (lf 7315726437)) (lf 3506491)) (node (node (lf 810742502202318980) (lf 139650191573046) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125908377247941) (lf 846764700003172360) (lf 125908377247941) (lf 125908377247941)) (lf 16846282987) (lf 3285391)))) (node (node (node (node (lf 1161938600137375748) (lf 7526956208386795044880) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 26940786663461) (lf 139651399532616) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638012103) (lf 8707709954294892953608) (lf 15638012103) (lf 15638012103)) (lf 69826438324303)) (node (node (lf 7379454317793297612932) (lf 6715389545532692463640) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304812884133) (lf 950357387439915022) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762089264516544363790356) (lf 6936723447322287325198) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905574121688)) (node (node (lf 10805715085) (lf 113260301500446) (lf 10805715085) (lf 10805715085)) (node (lf 1098981675319459988) (lf 1062965521542905892) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728715) (lf 1071960076145508412) (lf 1728715) (lf 1728715)) (lf 3178789)) (node (node (lf 156136825651220) (lf 139650862661696) (lf 156136825651220) (lf 156136825651220)) (node (lf 4362592287) (lf 127558314950712) (lf 4362592287) (lf 4362592287)) (node (lf 9003074085041038983332) (lf 1098981670956531760) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3457357))) (node (node (node (lf 2483200005) (lf 9150341744470226436112) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061833) (lf 116009886015530) (lf 31339370061833) (lf 31339370061833)) (node (lf 59928551661581) (lf 1062937482385784844) (lf 59928551661581) (lf 59928551661581)) (lf 7852679219)) (node (node (lf 1155085) (lf 7822230218754297856024) (lf 1155085) (lf 1155085)) (node (lf 1369129474381381648) (lf 950352989795991572) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 103367511432038938879508502) (lf 6567779561946705330196) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1148553160883421374)) (node (node (lf 117108257235091) (lf 98967321215016) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 950367284655325222) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 794719) (lf 9002812838871671652388) (lf 794719) (lf 794719)) (lf 3326251)) (node (node (lf 88521357598865) (lf 139654620758136) (lf 88521357598865) (lf 88521357598865)) (node (lf 139650863194270) (lf 1071972722542493758) (lf 139650863194270) (lf 139650863194270)) (node (lf 66527500509225) (lf 8560172059089269456956) (lf 66527500509225) (lf 66527500509225)) (lf 3359067))) (node (node (node (lf 2617368583) (lf 7379562399781945344016) (lf 2617368583) (lf 2617368583)) (node (lf 15704883371) (lf 1004406080123928584) (lf 15704883371) (lf 15704883371)) (node (lf 16040714439) (lf 8560054939110678544396) (lf 16040714439) (lf 16040714439)) (lf 136905641074869)) (node (node (lf 918828891648401540) (lf 7822338305145354944536) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64325255864371) (lf 116009483894820) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777753) (lf 765702107344224292) (lf 1777753) (lf 1777753)) (lf 3211529)) (node (node (lf 10268893331) (lf 7822338313941447966760) (lf 10268893331) (lf 10268893331)) (node (lf 66524816023605) (lf 1071972721200316458) (lf 66524816023605) (lf 66524816023605)) (node (lf 876647) (lf 846767993437749286) (lf 876647) (lf 876647)) (lf 3359031)) (node (node (lf 1351717) (lf 139650057355316) (lf 1351717) (lf 1351717)) (node (lf 12953567420) (lf 6272523563778688778248) (lf 12953567420) (lf 12953567420)) (lf 15638012073) (lf 3228009))) (node (node (node (lf 40134926082057) (lf 139647641436176) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055082509) (lf 846753701330124812) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679505) (lf 7231970430594467725324) (lf 1679505) (lf 1679505)) (lf 16577880247)) (node (node (lf 26939175854093) (lf 105563719991326) (lf 26939175854093) (lf 26939175854093)) (node (lf 93091568025198314593337364) (lf 950350791846445092) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950553) (lf 1098971778305130538) (lf 16711950553) (lf 16711950553)) (lf 3277077)) (node (node (lf 88520954929289) (lf 7822338316140471222316) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414197357364871218) (lf 134155384815664) (lf 1414197357364871218) (lf 1414197357364871218)) (node (lf 7852630117) (lf 7231970447087142141994) (lf 7852630117) (lf 7852630117)) (lf 3408193)) (node (node (lf 1026919682631049348) (lf 9150503900445091135552) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1026932878649892996) (lf 738665109437841416) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15772246187) (lf 3195253)))) (node (node (node (node (lf 1138823) (lf 9371630615761105649680) (lf 1138823) (lf 1138823)) (node (lf 31339370061863) (lf 136353133035596) (lf 31339370061863) (lf 31339370061863)) (node (lf 13490495625) (lf 720657313635139596) (lf 13490495625) (lf 13490495625)) (lf 16040943823)) (node (node (lf 1006739467) (lf 98966247473176) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763674276) (lf 950363984509779982) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002018649834406084) (lf 855761998687109134) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 17114816747)) (node (node (lf 3422724115) (lf 139648580960286) (lf 3422724115) (lf 3422724115)) (node (lf 34638441930791) (lf 1098994318561935396) (lf 34638441930791) (lf 34638441930791)) (node (lf 2056347) (lf 6936723459416915230756) (lf 2056347) (lf 2056347)) (lf 3309861)) (node (node (lf 1288081172555022350) (lf 136353133035596) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 69823350956063) (lf 134154579509304) (lf 69823350956063) (lf 69823350956063)) (node (lf 7449927719) (lf 1099008059235991600) (lf 7449927719) (lf 7449927719)) (lf 3539279))) (node (node (node (lf 10000343173) (lf 112159850332176) (lf 10000343173) (lf 10000343173)) (node (lf 92919941079177) (lf 1004380791356112904) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980237) (lf 738667307924226060) (lf 13758980237) (lf 13758980237)) (lf 9224480056519836713138)) (node (node (lf 5167521805) (lf 7822239225953552613400) (lf 5167521805) (lf 5167521805)) (node (lf 63225610002451) (lf 950357387842568212) (lf 63225610002451) (lf 63225610002451)) (node (lf 2023641) (lf 6936723450620822208532) (lf 2023641) (lf 2023641)) (lf 8523620417)) (node (node (lf 117110136316053) (lf 7822239234749645635624) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 1098994318696153126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843423) (lf 7010609514903689986084) (lf 1843423) (lf 1843423)) (lf 3260721)) (node (node (lf 123705863954577) (lf 9150449850652492824628) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738356260921) (lf 1071972722945146948) (lf 35738356260921) (lf 35738356260921)) (node (lf 13282196222757367775272) (lf 8781695117560772362300) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3539291))) (node (node (node (lf 10134560903) (lf 105562780467216) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 1044957718224109576) (lf 1417261) (lf 1417261)) (node (lf 8781650092016033906830) (lf 855760899175481356) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1117027414004367540)) (node (node (lf 43432789794823) (lf 9150512885654113337368) (lf 43432789794823) (lf 43432789794823)) (node (lf 64324987412517) (lf 116009886548010) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385241) (lf 1044925284241702948) (lf 5973385241) (lf 5973385241)) (lf 3195149)) (node (node (lf 12282159251) (lf 116559507521576) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023593) (lf 122607492284464) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892581) (lf 8560136018197622521894) (lf 1892581) (lf 1892581)) (lf 3178809)) (node (node (lf 10773348927599102173188) (lf 9371846809433940754486) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1613893) (lf 7010393326728413020168) (lf 1613893) (lf 1613893)) (lf 7449976939) (lf 3178861))) (node (node (node (lf 79791760605869320014209030) (lf 86871619387416) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926672416781) (lf 855760900584882188) (lf 59926672416781) (lf 59926672416781)) (node (lf 1843345) (lf 9002857861673805905932) (lf 1843345) (lf 1843345)) (lf 2039929)) (node (node (lf 1224988445433233416) (lf 6715425577628246376478) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 134702859460787) (lf 122606552743972) (lf 134702859460787) (lf 134702859460787)) (node (lf 16711884953) (lf 107762877497392) (lf 16711884953) (lf 16711884953)) (lf 3375389)) (node (node (lf 720660063086346376) (lf 109963242962996) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 532541) (lf 950367285460631602) (lf 532541) (lf 532541)) (node (lf 7852564517) (lf 9002857878166480322602) (lf 7852564517) (lf 7852564517)) (lf 3547567)) (node (node (lf 1324114368224616454) (lf 8265096213702441074752) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 5302198343) (lf 747672308692598792) (lf 5302198343) (lf 5302198343)) (lf 1639370194860933164) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 86871082516496) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 139651802185806) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262138234951729288) (lf 738678309214519308) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140203773452495)) (node (node (lf 10403029131) (lf 113259898847256) (lf 10403029131) (lf 10403029131)) (node (lf 35737416605737) (lf 1062965520066510862) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 7231970431693979353102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 115457101795695841518534718)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 122606686961702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321741) (lf 7010528450110397169700) (lf 6510321741) (lf 6510321741)) (lf 3227943)) (node (node (lf 105014166282395) (lf 1687630) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216672799) (lf 1044957721713770556) (lf 69823216672799) (lf 69823216672799)) (node (lf 15638257863) (lf 855787287454646328) (lf 15638257863) (lf 15638257863)) (lf 3473749))) (node (node (node (lf 11074117765) (lf 139647641436176) (lf 11074117765) (lf 11074117765)) (node (lf 92919873962120) (lf 950350789967396872) (lf 92919873962120) (lf 92919873962120)) (node (lf 15906480269) (lf 8707601870102859120652) (lf 15906480269) (lf 15906480269)) (lf 112434528969722038816768052)) (node (node (lf 95117487743115) (lf 7600923333064909127704) (lf 95117487743115) (lf 95117487743115)) (node (lf 133053122248883) (lf 950363984912433172) (lf 133053122248883) (lf 133053122248883)) (node (lf 1728663) (lf 801722101290909716) (lf 1728663) (lf 1728663)) (lf 3187075)) (node (node (lf 954862087250813074) (lf 7527136365566029725736) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 66524279136309) (lf 116009885696042) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843297) (lf 8781496945983028166692) (lf 1843297) (lf 1843297)) (lf 3195187)) (node (node (lf 123708011454617) (lf 9150503893848021368884) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592313) (lf 1071984268823871592) (lf 4362592313) (lf 4362592313)) (lf 136904835915977) (lf 3440993))) (node (node (node (lf 13355835527) (lf 8265060158517142978576) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416811) (lf 1098994316682887176) (lf 59926672416811) (lf 59926672416811)) (node (lf 1695945) (lf 1098955282677366796) (lf 1695945) (lf 1695945)) (lf 8523817079)) (node (node (lf 711647915559436422) (lf 116558433779736) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 64325524332597) (lf 14161281080) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120901705) (lf 93469226172458) (lf 8120901705) (lf 8120901705)) (lf 3162383)) (node (node (lf 1253401) (lf 100067101294636) (lf 1253401) (lf 1253401)) (node (lf 94300641436780481776877608) (lf 122608163455024) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1990887) (lf 93462246850602) (lf 1990887) (lf 1990887)) (lf 3326265)) (node (node (lf 99517145063557) (lf 9371873831031705026614) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940565910847266820) (lf 765699906710355976) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16040960235) (lf 3342701))) (node (node (node (lf 84122371432581) (lf 7084306412609045069848) (lf 84122371432581) (lf 84122371432581)) (node (lf 59927477723149) (lf 1099000914021089292) (lf 59927477723149) (lf 59927477723149)) (node (lf 1745107) (lf 9002893890470824935436) (lf 1745107) (lf 1745107)) (lf 8121032761)) (node (node (lf 79724190736521) (lf 7600878300367170224158) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915996881045) (lf 122606552809508) (lf 103915996881045) (lf 103915996881045)) (node (lf 680011) (lf 134151156957232) (lf 680011) (lf 680011)) (lf 3490077)) (node (node (lf 972865490711134344) (lf 1474612) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 4362575917) (lf 1098994319501459506) (lf 4362575917) (lf 4362575917)) (node (lf 15638241477) (lf 103358120001584) (lf 15638241477) (lf 15638241477)) (lf 3260741)) (node (node (lf 127005875314855) (lf 136352327729216) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 6936741458422261956616) (lf 1646665) (lf 1646665)) (lf 15906726061) (lf 3416479))))) (node (node (node (node (node (lf 90119) (lf 3277185) (lf 90119) (lf 90119)) (node (lf 1035927981128999046) (lf 116561655005256) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12101460469257547055112) (lf 1044909887320424456) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 130307497500845)) (node (node (lf 6198790635083801870468) (lf 92369177608216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304812884139) (lf 950350790370050062) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327672045589) (lf 846764700405825550) (lf 64327672045589) (lf 64327672045589)) (lf 136905708437720)) (node (node (lf 10805715087) (lf 9371846796239801221150) (lf 10805715087) (lf 10805715087)) (node (lf 1098981675319574692) (lf 950367284521107492) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056413) (lf 855787294031331388) (lf 2056413) (lf 2056413)) (lf 3473695)) (node (node (lf 4093812749) (lf 113262583201856) (lf 4093812749) (lf 4093812749)) (node (lf 105565801316524) (lf 122608297689144) (lf 105565801316524) (lf 105565801316524)) (node (lf 16443547845) (lf 1044938474622779440) (lf 16443547845) (lf 16443547845)) (lf 3424585))) (node (node (node (lf 1409392645) (lf 7527028265980833103888) (lf 1409392645) (lf 1409392645)) (node (lf 31338833158153) (lf 9372063005305799114848) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053955576194228362) (lf 846764700271607820) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1941737)) (node (node (lf 11476885643) (lf 6715425574329711493144) (lf 11476885643) (lf 11476885643)) (node (lf 1369129474381414440) (lf 950349691261059092) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 679959) (lf 87970862727188) (lf 679959) (lf 679959)) (lf 1148555360443678942)) (node (node (lf 5704687637) (lf 7600869298665473605672) (lf 5704687637) (lf 5704687637)) (node (lf 105015642742935) (lf 1004406082137194534) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 1044925280483147812) (lf 15101305045) (lf 15101305045)) (lf 3244331)) (node (node (lf 8191210140627843104918) (lf 139652204838996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105565935550622) (lf 1044957721847988286) (lf 105565935550622) (lf 105565935550622)) (node (lf 15503777959) (lf 1098981670956531768) (lf 15503777959) (lf 15503777959)) (lf 3424599))) (node (node (node (lf 1105927) (lf 7527091316375616405520) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 116007603994632) (lf 1400875) (lf 1400875)) (node (lf 12322848423038629232654) (lf 765688906225369100) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 134706483601589)) (node (node (lf 7527046280383705464964) (lf 7822320290746845429784) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 33538930286643) (lf 1062972117538930708) (lf 33538930286643) (lf 33538930286643)) (node (lf 1630359) (lf 7231970434992514236436) (lf 1630359) (lf 1630359)) (lf 3293443)) (node (node (lf 3691192343) (lf 7822320299542938452008) (lf 3691192343) (lf 3691192343)) (node (lf 66524279136281) (lf 1004410480452206634) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 846767993437683750) (lf 843877) (lf 843877)) (lf 3391797)) (node (node (lf 1008911880453079184) (lf 9150539922645040398388) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 4362543153) (lf 1099009165123027054) (lf 4362543153) (lf 4362543153)) (lf 136904835899561) (lf 3228003))) (node (node (node (lf 22541666230281) (lf 116557896908816) (lf 22541666230281) (lf 22541666230281)) (node (lf 59927477723179) (lf 116007872364556) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679561) (lf 1062926485121597452) (lf 1679561) (lf 1679561)) (lf 16712130791)) (node (node (lf 927828394254614662) (lf 92369580261406) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325524299813) (lf 127558315409512) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711885013) (lf 1044928582776586282) (lf 16711885013) (lf 16711885013)) (lf 3522833)) (node (node (lf 10330573028832560988180) (lf 7822230229749414133804) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4094058539) (lf 129756532932656) (lf 4094058539) (lf 4094058539)) (node (lf 7852597349) (lf 846770192461004842) (lf 7852597349) (lf 7852597349)) (lf 3522875)) (node (node (lf 1026919682631073957) (lf 8265042170506912530496) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 117111747289221) (lf 1098966279136378888) (lf 117111747289221) (lf 117111747289221)) (lf 16040943819) (lf 3342703)))) (node (node (node (node (lf 1106053) (lf 7822104113566684741648) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 113263388508236) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512009) (lf 8781496930589865377800) (lf 13490512009) (lf 13490512009)) (lf 1648386740300103782)) (node (node (lf 7379454317793767399558) (lf 7527046284777389129752) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 130303739076749) (lf 116008006647822) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726248130400632852) (lf 6936741461720796839950) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056315)) (node (node (lf 10805715081) (lf 116558836432926) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 1062972118612672548) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 1098981673909780540) (lf 2056403) (lf 2056403)) (lf 3195173)) (node (node (lf 156136825651212) (lf 113263120072776) (lf 156136825651212) (lf 156136825651212)) (node (lf 8523358271) (lf 129756532932664) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 882809985133166640) (lf 1892455) (lf 1892455)) (lf 3359055))) (node (node (node (lf 4630683653) (lf 92368640737296) (lf 4630683653) (lf 4630683653)) (node (lf 57728186064937) (lf 130856044576863) (lf 57728186064937) (lf 57728186064937)) (node (lf 12249052438445024641036) (lf 1071944681640542220) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 16443662515)) (node (node (lf 1140957195) (lf 9150395792063801491480) (lf 1140957195) (lf 1140957195)) (node (lf 11215908654132547092496) (lf 1004396185324437524) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1777875) (lf 738671706507608084) (lf 1777875) (lf 1777875)) (lf 9408965512754617893054)) (node (node (lf 117110136283283) (lf 7084369471799921393704) (lf 117110136283283) (lf 117110136283283)) (node (lf 1107989974220161174) (lf 1044951123167608870) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778319) (lf 846766893926121508) (lf 778319) (lf 778319)) (lf 3178801)) (node (node (lf 106113677910169) (lf 2080894) (lf 106113677910169) (lf 106113677910169)) (node (lf 1144019871287656606) (lf 1044951125180874820) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 13282196222757368004648) (lf 8707746011679214305340) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3391835))) (node (node (node (lf 2617434119) (lf 7527136352371890192400) (lf 2617434119) (lf 2617434119)) (node (lf 128654404575370) (lf 1004407179635572744) (lf 128654404575370) (lf 128654404575370)) (node (lf 13893165199) (lf 8707628891700623392780) (lf 13893165199) (lf 13893165199)) (lf 134705544077493)) (node (node (lf 1171471) (lf 8265060162915189489688) (lf 1171471) (lf 1171471)) (node (lf 33538661834789) (lf 122606553661476) (lf 33538661834789) (lf 33538661834789)) (node (lf 6510288981) (lf 90170691289124) (lf 6510288981) (lf 6510288981)) (lf 3227913)) (node (node (lf 10671562903) (lf 9150503887250951602216) (lf 10671562903) (lf 10671562903)) (node (lf 31339638497305) (lf 1098994318964588586) (lf 31339638497305) (lf 31339638497305)) (node (lf 942183) (lf 1044926379994841126) (lf 942183) (lf 942183)) (lf 3408183)) (node (node (lf 10773132750418941878276) (lf 7379562420672666271798) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 106115624304800) (lf 630578717843881992) (lf 106115624304800) (lf 106115624304800)) (lf 136904835670185) (lf 3260777))) (node (node (node (lf 79790579942186610048679940) (lf 86871619387416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926672416805) (lf 950362884863918092) (lf 59926672416805) (lf 59926672416805)) (node (lf 1843401) (lf 8560136003903971360780) (lf 1843401) (lf 1843401)) (lf 17114783975)) (node (node (lf 26939175854089) (lf 136350046027806) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593222676) (lf 1004393987374891044) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 15101272217) (lf 97867272699952) (lf 15101272217) (lf 15101272217)) (lf 3375385)) (node (node (lf 88520954912905) (lf 9150503889449974857772) (lf 88520954912905) (lf 88520954912905)) (node (lf 1414197357364871210) (lf 116010422566962) (lf 1414197357364871210) (lf 1414197357364871210)) (node (lf 7315693637) (lf 8560136020396645777450) (lf 7315693637) (lf 7315693637)) (lf 3440961)) (node (node (lf 1368103) (lf 112163071557696) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404100) (lf 6936714436824497684488) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 9224444023324234301610) (lf 3228021)))) (node (node (node (node (lf 1204359) (lf 86871082516496) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 139651667968076) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 666609713886167052) (lf 128106595131529) (lf 128106595131529)) (lf 17114718439)) (node (node (lf 2885787659) (lf 105563317338136) (lf 2885787659) (lf 2885787659)) (node (lf 1062944631225090188) (lf 950367283044712462) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117540287063797563540) (lf 1044913185855242254) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2089087)) (node (node (lf 10134659219) (lf 94569274638376) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 1099000915631702052) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956932425629850) (lf 8560036937906308562980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326245)) (node (node (lf 1288081174635470870) (lf 1671244) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4228309023) (lf 1004407183125233724) (lf 4228309023) (lf 4228309023)) (node (lf 6912794663) (lf 846774590507515954) (lf 6912794663) (lf 6912794663)) (lf 3375445))) (node (node (node (lf 11074084997) (lf 123154966773776) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 950340894362599432) (lf 128104447402149) (lf 128104447402149)) (node (lf 15906480325) (lf 738667308461096972) (lf 15906480325) (lf 15906480325)) (lf 2007157)) (node (node (lf 42334217707533) (lf 100065759117336) (lf 42334217707533) (lf 42334217707533)) (node (lf 11289920813158069854226) (lf 116008409301012) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1777815) (lf 765693303735009300) (lf 1777815) (lf 1777815)) (lf 8120967233)) (node (node (lf 117110136283269) (lf 100066832859176) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 116009885630506) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827023) (lf 7231970443788607258660) (lf 1827023) (lf 1827023)) (lf 3309873)) (node (node (lf 123708011454623) (lf 105565196386356) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356260913) (lf 1098994320709419076) (lf 35738356260913) (lf 35738356260913)) (node (lf 13282196222757233557544) (lf 9003056046445689634876) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 7822320286348798918672) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131685) (lf 1062965519663857672) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101190349) (lf 882782497342357516) (lf 15101190349) (lf 15101190349)) (lf 9150688575524852891828)) (node (node (lf 9961376916589078724614) (lf 113259898847256) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64324987412501) (lf 122606956314666) (lf 64324987412501) (lf 64324987412501)) (node (lf 6510288969) (lf 1062939682751217700) (lf 6510288969) (lf 6510288969)) (lf 3244301)) (node (node (lf 12282224791) (lf 123156577386536) (lf 12282224791) (lf 12282224791)) (node (lf 66524816023577) (lf 14160429104) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925349) (lf 8707709970787567370278) (lf 1925349) (lf 1925349)) (lf 3211577)) (node (node (lf 10773348927599370608644) (lf 112162400469046) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 46734412161093) (lf 8781280757807751200776) (lf 46734412161093) (lf 46734412161093)) (lf 7315742763) (lf 3195245))) (node (node (node (lf 79791760605869320014209028) (lf 9371657641756916432920) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 33538124849165) (lf 1004410478438940684) (lf 33538124849165) (lf 33538124849165)) (node (lf 1008919579920498832) (lf 7231979437793722482700) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 8121131113)) (node (node (lf 1225005488064806924) (lf 7600869293167915466782) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 99517816152213) (lf 950357388916310052) (lf 99517816152213) (lf 99517816152213)) (node (lf 761939) (lf 127554087092272) (lf 761939) (lf 761939)) (lf 3391773)) (node (node (lf 7969714099905612644488) (lf 112162266251316) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 499765) (lf 1044951123972915250) (lf 499765) (lf 499765)) (node (lf 6778560549) (lf 8707718980185845383210) (lf 6778560549) (lf 6778560549)) (lf 3178821)) (node (node (lf 10847144912192706764806) (lf 116561118134336) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 13893181639) (lf 6936723444023752441864) (lf 13893181639) (lf 13893181639)) (lf 13429720636300764741676) (lf 3449251)))) (node (node (node (node (lf 872488965) (lf 92368640737296) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 123159530176596) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 765699906978791436) (lf 5302231115) (lf 5302231115)) (lf 1144045712696983758)) (node (node (lf 11476770955) (lf 116558433779736) (lf 11476770955) (lf 11476770955)) (node (lf 26941055115281) (lf 1071972719321268238) (lf 26941055115281) (lf 26941055115281)) (node (lf 729159) (lf 8560136005003482988558) (lf 729159) (lf 729159)) (lf 140204578889967)) (node (node (lf 5704425491) (lf 113260972589096) (lf 5704425491) (lf 5704425491)) (node (lf 93696104730989123407757334) (lf 950357389050527782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 794717) (lf 8707628904894762926116) (lf 794717) (lf 794717)) (lf 3260711)) (node (node (lf 105014166282391) (lf 139651802185806) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115691372703) (lf 1062965523153518652) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638257831) (lf 882808885621522488) (lf 15638257831) (lf 15638257831)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 7084360451406527102992) (lf 13221601413) (lf 13221601413)) (node (lf 127554691580068) (lf 950352988990685192) (lf 127554691580068) (lf 127554691580068)) (node (lf 130305886822541) (lf 6272640659568023879692) (lf 130305886822541) (lf 130305886822541)) (lf 13724904574675183108148)) (node (node (lf 112711552835723) (lf 7822284261949826400280) (lf 112711552835723) (lf 112711552835723)) (node (lf 1089971177462849682) (lf 950367283447365652) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1827015) (lf 9002812830075578630164) (lf 1827015) (lf 1827015)) (lf 3219847)) (node (node (lf 954862087049461892) (lf 7822284270745919422504) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35737953558569) (lf 950362886877184042) (lf 35737953558569) (lf 35737953558569)) (node (lf 1585320401457348696) (lf 9002857874867945439268) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227955)) (node (node (lf 123708011454609) (lf 112162266251316) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362592305) (lf 1099005866588143720) (lf 4362592305) (lf 4362592305)) (lf 136904835915945) (lf 3514795))) (node (node (node (lf 11208417415) (lf 9150503874056812068880) (lf 11208417415) (lf 11208417415)) (node (lf 33538124898341) (lf 1004384090159480844) (lf 33538124898341) (lf 33538124898341)) (node (lf 1843407) (lf 6936777489418304241676) (lf 1843407) (lf 1843407)) (lf 8121147447)) (node (node (lf 7600770206283894702214) (lf 123155503644696) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339638464533) (lf 14966587448) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973286937) (lf 801734202898137130) (lf 5973286937) (lf 5973286937)) (lf 3293455)) (node (node (lf 31337759301641) (lf 116559775957036) (lf 31337759301641) (lf 31337759301641)) (node (lf 94300641405253634983526424) (lf 122608297689136) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1990891) (lf 846770192460939306) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 125906229469349) (lf 116560447045686) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940565911115702276) (lf 87970057420808) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16846266603) (lf 3162479))) (node (node (node (lf 92919001391241) (lf 7527028270378879615000) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915460059301) (lf 950340894765252622) (lf 103915460059301) (lf 103915460059301)) (node (lf 1990867) (lf 9003056020057410568204) (lf 1990867) (lf 1990867)) (lf 136905775554793)) (node (node (lf 88520417992845) (lf 100066161770526) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702859460773) (lf 950362886474530852) (lf 134702859460773) (lf 134702859460773)) (node (lf 12765696389844770111562) (lf 846774597218435122) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3522845)) (node (node (lf 972865490711117960) (lf 139650057355316) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115557138605) (lf 103359663538232) (lf 106115557138605) (lf 106115557138605)) (node (lf 15638241445) (lf 127550328602672) (lf 15638241445) (lf 15638241445)) (lf 3293509)) (node (node (lf 127005875298439) (lf 139650862661696) (lf 127005875298439) (lf 127005875298439)) (node (lf 40136939708425) (lf 74770549178376) (lf 40136939708425) (lf 40136939708425)) (lf 130307900154029) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p26849 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1582794c14502cd3706299839d1b813c9e02081e8810302040ba46e38dee1b8a3cfc7bf0f3d1b9e3ba86e68f1f20043c7416b8066030a0b1c16b0946058a783c53503623c1a792c6f30edd3c8e23d84d3024e18e4291848e87c311f41f04e9b88fa3a6a2d6c5ad09ba01ac1fa84089e0712dc26486868257135478140db829e14ec0d681a502fa05e406d812a9ba335241198dd0825704ac7884f218246063224cc47d09313c7e77181669e3b0ddc090818c9e3702d40c5432d824e148c31c8eba86570cac264832c9e33054c27481789e2f14d47834f1588a2038a768c5090a023b42789c0811bbd3c4603e807900353c3e18e8f0d86da1d3e3a78f0b8ffa1d82784c47b07ae122a3a6c8010e993c1e27785448f4720043d184ac9e0b19ac33785608f271fa43c94f038246059a6e2c65f067a3712780c2b302fd126609a84989dff19a43434efd8952059277dc06902c93be62bf81e68a7f135c29f4e6988fa39a2385c7750e151d463fb87509def1ef4379c7f70de53bd633386630ac11fbe3fa87ee9dab14e41d181a70a2a1aa2380ced50e013bce26d852d1b96065a778c6950d261582777c47f0d2618d2776c52d0a7d3bae23e85290931125623e849887c30f8424a4ee988fa1252773c37503193b960c68ee38dee1bc2754c1451d52065a6e5cdcb02cd02460a28ec2811f023c00780909d6f170475b4ee18c8a192c2b04edf82463aee23d8eba9dbb0acc6cd4edb8c263b6630b85609daf13d40bc4ed590021ee2769c53b073e3b460ab81a69d9f13d475a4ec58a6a3b120c1c18301b6069275fc4d508f63afa766c7bf0ee53b2e3348ec989e2172434547ff90021ffa763c0eb03153b1627385270a893b0e299838d032d3b0620587998f321e163fe87848f371fdc3cd48038ffa200a75fc48f02ce3af63cc87fd0de13aee2478eb98f361fdc37c818c9d6f199429c85b90ac21a5430986a69d6b054c0bc4eb388fa19242f285609d631efc38446f78ffa1bda757c1531d5b19c41974eab9b863aa60c68ea78e02200437a4ea58cca3a8e3268ea189ce1a1a74fc4db0a7d3a7601881d29d3714a41f084969d33027c6f9471980e21c643fc86ca9d2f169c2d284ca9d2b19c43544e938ace19dc2d746c98b4e1b22748c55b1d1f015c1024e8d8ae217da745c3bf054d1c9639287fb0e620aaa744c5870926196a743c70f0ff61cc41544e85885217da741c4f10d0d09462f1809f05120942715ce2b0e1d399e18a85951ccd3a062cf8e509cff19f42d740cd814e145a064c0c90022033273ec4f502f539ee2d185e91c0a082273cc42d0bed39de2c386529ceb17647364e71809a39c40fa85470a9a39ce0e88e631cd939c638c871b0ff21fec386872503a215247364e6f82360bec6fe47578ad619f40e8835d0e1e1fec3ab4e6d81320922735c1a1074d39a629384989ccf083c0f94e65885a0f7a731ce0f0e191dfe3db877e9cc312241ee4e5f8ab6157c10480170585397600a8019041215741614e5b8aea0b9c0e84e598baa17d272bc4e5099539560218493027d1fce2fe85608d93018410345e78086179a346c6c90fe51a1634284b50d19394e39987cd8fea1f32728c05b04111b563fd86d49c9f1c9c2298dea8d771aec0064e4d80b6093c725c55b0411392607682a49c8f1c643fc872f054939162f1824e8d7f17ac28b45f38d7e1f5c2f94e438fea1f62720ce23055938fe21f83f09c7b15cc24483de9c77010417e81ec9c7319ec2da4e3784aa18242b9848908521af41ef473b8ff21cea71ac061099538ce33c863a8efb1df43f8c7e50fe138c62fa8e2f854e38ac3eb46c58bc6182235ec1150c5a1ddc3be86bd0d8a1cec37687f1056e18f41a381289c4f175c04b842d1c4d38b602d82049c571fec3984e298402080c00a855b04a5389e6f882488fbb1b243ee4dff8ff21c6238ec0450b1607aa360c4291bfd114e360871c80bb017422985a107f51c8e39186bd0e5e0a9a712c2a71c471c643fc872e9c431cbc1544e1f878a0a9a70ec3bb054d386e38d8e198ff61c9270bc00f0022081470ac55b049d1d0636287409c2701142c583ec9c2301142c583ee9c1f1fe4391473d8ff61cf2706c009008e0adc18782069c0f08741888e069c1737ac704c7190d7a1f242d74e079bc6002415b4e05802a093a701c7db0db31edc36c4e018fea1dea6ffc7d50bed37f631782c09bf701142c581e89bf312244484df78fb21c463fa87109beb15c401681d68f8f1b043e385529be717a41274df18bee1c8c3fc87d49bdf16442d74ded885a27b26f5c04d03e91b8637080e590021c02071c0e3002a03926f4c04b0b2607d26f3c0a50bc6094a6f2c53508fa138c2654b638a6a13b42a24b6196c62d842654de38b2607da2f3c4930b0e0fc22f2c5e70bca145a6f0c4f302f5377e279817c8b6f1ff43cc45b58b6e151c2da4ddd8a4612340c58ddb8f361fdc37c4dd98a3e062c29f8dd78dee1ff43dd4dd5883e10ba212c42508a9374e29c84cb0d42145a5f0c13502f52f6e5f18bdb06222f82319c633058137465f98bff043a300a6e7c5e904a537360b48dcb8e0220043774dc98ce20eb26e3c4f502f9201638487bf100905fe1bb836c82eb05fc25b81749b8714cc6e14dc585660c726e1c3911b83052c0cb40a1813a028428b4dbf82360afa6dec03b0189) (q (ReplayFast.packedGroup 6 0x106420684ca8b3716742cd84caa043133c26a84d11191407e2c2828f03d9407629d85390761406e0a38166a0330f5c24650178c7221023cfc86d0d6221a23a4c79f0e911d3e31c88dc863b051c15983990cc23cfc3a7831ca02b386439850038242400a809c6f7031d40463808ffa86b30d640a0c06702c504f60a080130279403e0368f4e8fd302d43f44f658cca1aa47b286aca01b167c104500b80220222804c4ed1dfd3b1e0a284d50246148c759848f0f2e1e8407286ff1d8e1dd2803c6f70319401601e80c29c9b029472650038676059a3a6c74d0ddd400676d86a69fff16243284ffd87120f327fdc51b1dd93fe60728faa9fef1aa43568f2f0d161a543498ff58b3215ec2b04ff39de21a9a7f8c5811fdf17742b045cf8b9e1a2a7f6c3a11de21aa27f5c0671c4d18763c087168c37187430d85609fd3160c1f64fe787ae049c3f64fe38d4e1aa430583891fc6112a7bbc3fb099510ce2458f7708653f962908dd51eee122a7f1c7950e1606627f0c6f501ca1e3c7d7cfaf0ee93f7e07281989fbb15743294fdb8b0e0fa27ecc09b01853f5e0a9817c9fab060c0964fd38c321a9a7e8c41f0f553f3e01f83ea9f9b13d47e18fcb899205e27e4c58707dd3f1e06981989f8b0fd42224fc389ea3f062e5868a9c631324345460d8c1a38c27dfc07f02e93ef633286a69f7701fc0be45c78b8e15822c5c58b07e137860428de09f7313240be4fb7829e05f27d9cfb3091d3ed62468fb38b6e3ec63dd8eec9f5f12a42234fad83ba006a7d5c3971ed938de2718e369f53015c11f4fa7898a11527c7c0b51f1d3e960a3834702553e8e1d281a69d830f5c2908ec109193e861cd8f489f3f00fc1f64f81828a034c0b286f31f013e7626481a69dfb172c3424eb39d66123a205c40b0812122477e44eb89d615127cdc11d092d3dc6272864907c63ba23aecf710eb910c62188f998f1a1bea7cbc0530111065606981949f2b022400b81389f271e4c3834f91887a031a7c7c5250dee062a75ecebd02c53e3633682b90c693e2e05080c69f1317542b285b10bee1f0c3e54f87806a02227c2c01902713e0e20587998f32122a7c0c70503293dfe01980c7002a02220b4c147068e05a27bec3f5088d1ec62d787b10f953dee01c83ea900f05644034f79828a1dd27bbc78d0f393dd60e88f738e2e3dc63db85ae9edf161c1f6465b8c760d74346875c8cab196c2ac86549eb3074c71582ae9e63168c1044ef78ce21aa276fc57d07d93ace75e8164888b107c2224ea985ee08dc1984e9d8a3e3daa09bcee9092a04dc1f64e65898a1a2a72cc669041138de29385449c4f0d1477b4de9806a00e424b4ddd82b2376602c84ca97c30f94774480782aa006a400c2cd1c6d1ff63218eb2832b14bc0ca412d89d204b23fdc4f51ea51fe62918f308fef14cc75447f58a463b7a35ec2cd0d791d5e11487568fdb11ec6ee47e98a5a37623f3c2691c4d0ba61748f588a7f14b429f47e58aee3a723efc5651cb11f5e2b78e648fa7087c6f447bf89d22f820ccc5330331111e2978446891f11ec247448b88f6122a3bac5330329066e299819a8d3b14c434e444b8a5e112a222c52f0889112629784488ecf1dd43b3474b8eea1d2a3d6c7bf0f591bf63df86fc8dd71fd437546cf8fea1b3a3acc7f50eb11ec63fd87b08f8b1fec3f647798ff61de2387c7fb0e1d1f0e3fd87d68f1b1fa43c646e58fd21b923d2c7f70f491ea63fe87a88e8f1ff43a347ab90021eaa3afc8010ebd1da63b487e68f6f1da43e947818ed21e0236fc7b70dbd1b463db86d08f6b1f94403475b8fca1d6a376c7e50dd9154e3fc85528d771fe435d47b38ff21f7a36ec7f90db9154e3e185528f631f142a944ff8f6a13fa3d7c7b109fd1eb63d984fe8f571eb427f47a98f5e13fa256c7a909591e9e3d584ac8f4b1e9c25646c38f4a12b2006c6c300193db60a581978a66065a7b5c4db1dd90f86272852907c13da60a781a69ecf13d47a04e3d805e38f2212c537084918d623f86348a8b14d42a2449d88fa127224bc47d092d126e23e849a88ab14dc22a46af8a721aba353c5390d4d1aae29c86aa9b8f054c6e341a98a7606a20d2c53b0349069e29d81a68d5314e435446ad8a721ab2777c66b1ddd3d9634a86930c2e3adc7708684835714ec0d54f6387f2132a77bc1471d3f136c29681691dee3a7a779c1451de53d862e486829ebf00cc043431f828e0c7a7aec59b0ba13d6e5e98c43043e31ba7acc2e305d634ba7abc6870d163afe3218eb6825b05e40be812d1e21060e29d81829c870d140a38ebe8f171994345477b8bee390c3bd478587ea375420387850f153d560a9817a9ea71994343868b0c8a3ada7a8c6370d0d3d3e77281629e9b06c40bc4f4b88d607027a4c533028a065a7a3c52302463b9a6e6c4df00da37323c3c7f70f0d3d0e03683531e853b361e48f2502d11c263848ecd07913d1679a83c88dff1dd437f4f438a46048c0b18ee31dcd1cfe3fa873e90071be437981628ec3200c3b04f418cd21a2a79fc69107323c0274ac53b074a3a523c1c78f0f05123623d848c9e7b02d40c74f3b8242148c31c8ebe9e7314d42a28f3788ea070279ac6f70ed93c6e2928f1a9d77148c75d4f3389ea1a1a798c1271d753cbe33286869e5b049c0c64f27860e3c9c18446c7801a1edc3634f2b8af2) (ReplayFast.packedGroup 6 0x15ac2c8903d03a1297e2c885b0887f0954399872f0e22383c3f281cf03a2000c011802d0ac615242b585750ae229641448249168e2abc5a8843f09263a7a52cca59177528ce25f87e304aa28ca48fc1cf123e0742519ca73058a396c48f8e1f039d247e2ba8a7d0ad629e42bb8a77004600b4519891f14bd396e53982c503a2387e38787311c3d2f160268cbc96c314e429d83ac897f1f8c8558255058a14dc29d8a6916ba2d8414a8b39097e1c346ff8e0f0c462dac73a8a8b0136039c02d8047197a2c725d9c0fd01c52d8653487e32156095414482c516d215c40e887170fba41cc563c5d30be9179e851823e897f12fc26084c309621f940e78e5b16c200b45b6843f0bce2aca472c5390a76248c1cd88e494b329645638bc51766247e249907a8fc742ac3f1909d123d428671281f2a13b2bd484e85390a760eb458283bf131542761bf8627052932f62ca81f4923f42ac5858a6304aa0b1465e815d213a0ecc57e891f15e9388e2ec8e22a13b14d429d90a1159d247e33e891f06c132f629a853b213a2b3a4cfc3ab1609247e153875b0e69207e1e38afc8fc742ac53187e315ea0a14580809f04aa14dc29d899f217e2c4c40f8aef0b2a247c54280e301ce03a40238cbc923f01340fa8dff0e5e387a40fd093150a429448f90b9103d429657a9093150a14d411c8a3b01de42e441b85cb0d6220e24cfcaf505122c3c1428b0104aa2c2c4cf90a31626429407482a90e621f0c3ef50a596162c4c2c88af5161e17542b285370a6a2bf41e082a70e661cc43e687c30b6217dc1fe842908ed428e29b85391c41267e12a85370a7642f45778b0b15ea34ac11f891e8fc742ac5318af505122c3c04f82550a6e14e485287e321262a148608b0b133e2c4c710c5e92145267e29b85390a7617542c888f3133e183c06987b31c4143068498a8515ea14e411c8a3b01de42e441e47e395ea2bbc11f90bf162617543f150bf8a6e14e42f485990c3d42f6542810101c542ee2c8860e8fc714dc29d85950c1e1f8c3d984530e5e07d41548047009a03a406f8a84a173043456750b7814a373a85ac595197942ce08781c6a16305ec0e250af86ce2d52856c161110d42ae0ec8920a14f429c34550a98a6a255a853c6870b723b826ccc64d1b31429629c895a9ff7133c7fd491f8a6e14ec47280d3123d428e2d1861ea14304340e3509f862224da84ec10d0385426e59c828114d1426604c8e239c460a9284bc5a31c59425601481cea12714dc29d80a500b6039a848d091171a2d641128afc9a7f13d434542db85b60b7c69f5091a1222d941148af4a12308841178b0a863719dc5b24319863612ac18c508f89e213d4046508d814a093a845c02303a542262b890871bee17da841c0972105421e01481d287db384c1f680390489421620a8e12a10717641548e23a02a0922695c04d0b2632f61548e2303e91e062a3854d0bed1b4e3c086d285a3025c12442cf859e32f41728d2a859f0b441678caea1030cec18e507f89de06f40bc507d89921a9c35485a3064e082282ac03301fa415283dc4170afa00e41f74d9989ea04d47758d99093510ce268843281470464051801aa0f3127c25490779dda1c040cb507598a6348c13d8d88a0e70934129809f0535366633481530d1205ec5f9c0390afa105c1f64bf1850200f40654beb97d634c468b821b17e12fae5f5820f044e2fe25f5cc070422353a5f4cbeb044a08641188be897d72fac115821317e52fae6cc8beaa0e3186423b506f8022006409d4d77801e005c09d4d6b842608646914c6b98d635ac6bb826518f135ae133827d189531ae6d58d6b04d231aa836c16f010d41ae2c281e89f67133c7d950698cfa3182833c1af034d40462679010a0cb0ddc3fc5063816a03ea0f3c58903cd0bbe31c82ee908f02e40598846a027404c3814fb19bae063a3a5c6f71f610bbe79181270f421d2c1774f1f8bd209326ccc21f1a2134b60a38cbf89b63c7a656cd99197e34b41718cac997f0b8416f8cbe9b33366465e82eb1a554186269832ca0bf16140f3505d8a4a02e40c84e518b46394282dc44909f23bb282cc6ab0d5a19bc7785057807e415604d80c4a0a7114431450518082011424b44fd8e0e1e4c382853301a60fd43d284fd088d3e3e7c78702a09f13840b34dbf89c6149c825862f1b7e4132824cee920921252826c6530b0e125a825c4951dd2046c824c04302713a6e2728e9aa08f00ec01f8496a08b36cc2018daea0873c14356501f807a407a820c09b01c140fe2dd85c3098a3fca81ec5b120771edc38b4fa589b63e9437987bd1ff5187630e83daa07315ac7ac47499e46049c1bb82b30e9140de2d88071206b1b443e84f1f8242147c78f8f1ca05f00cc0624753a05e1d4c7d550338a261aaa6e5c12309aa372a786c2b3072e3c348174f9d9f3a151425a84b71da93e76284850707463e741d186a8a06313840348168a05f052c81747539d621d4a219c52107ae10ca817c3971b89372e0a58dcb1ed940b624787498e920bb2813d027205e40b46af8277188940be12b826d04d63122816c25f04c2314a813d0271a4630d41328d18a04f409c61982711a3540ae12b826f04d635c2814c25f04c63622813c25b04b230e2812c041204716240f64f81828a372c7a44e9f80860fc22cec0691d3d10660348f80881b))) (q (ReplayFast.packedGroup 6 0x7e4105859f0406261c84d8b59000a207c26084b1030e2acc1818b6d0d0e19e44d5498786ca0d9c5af832116a9247e0fc80050416428c2d18b3904060f3419090ae83f32d640028b1d043a2d940fc862516d507e648f8a8b163a01345ac8005103e09542ca81f91cea426c4c381871565261e58e8b590982130c17b8b5506620c444c241f98e4e114c0fc830f062a40745af491f800a14dc29d80cf01c6247c58e8b590436261a51ac05b0401247e10585370a76247c54580e31c5a167c5b28b590466261e521810315b1247e105891f130e2a6c2cf820500ae2a441168a34930f08bc548491f841614dc29d80e31c5a167c48f810315ce08bc56f491f930e247c52a4987846208b45c64833930e034c4194a3b8baa17da4cfc5390a760e341c788f2923f08bc1188a488d9b082c5af8b87042a08b411786cd1655239601a808a9063207c002482b8b3e158240fd091106220ac40f8b58906342441058af515fa08541168aef076a28ea415c20b041a08841118b23076a292240fc20f044e082c8488b1d076a290a366c2030402167c02b8a548bcf015c10043b797062d741db8215164d0ede1058b5d170608b41178a4d173a0ed602b80e78b3e081206fc9590d62255a002c921076e0ed400280df015a095416281d905360a4c2f380e7103e425438b87b70d9a2a84548882b0c4e2a6a415c56b0b2239fa366c81f212a1c3c398870d1bfe0ecc3668e49178a2d6458e882b04722d9480e830f0ead207e40f8a8481cf424c05280e70479207e5898af507663924076873308a62f145778acf103e20ae3138244903f2bf426084b104722c2c345867d021e20e2366c6cd16d520160758737809201ba36ec8050d390ede1db83b48d9b2c4c55090951c563922280c04d21690ede00283cc876b00145b0850110560edc5ae83b516b1140600280df015a1404149829b128a1b3429c853b0dba10fc1d68ae28dbb178c29a853b0dba071403f823d048a15e42cf85610572397412945e78c42179a366c6cd128a1b3429a89fb0d9a14e44ff86cd0d6227f426084b11f811b3600287370d9a20c440f463b8c5a18ea418c38f0a7214ec1c5838d120120ae002881f972e2d7a39bc4c109862d8419746dd8a6a14ec0e346cd8a7214ec1d7450183b2251400284bf86ea2e0c1e38b5c850b1ad44ab40058a7214ec1bf8005050a076417e8945097e0e341c788e8897f14dc29c8535098614ec25883ad01c62b8c0e2810302f50a16142837f0a7214ec415837f050a2bd440f843f8a7214ec476839b1319001606f8285097e2a1404a837f04aa0b1429c853b15ea10fc48f8001000a009c554881f06020bcc1528b1715f21ccc397862d0e7e1b7415b80d7061e0e5c4cf44bf86fe076417f90a9128a12c426086b70d0e256221fc43f050a0dfc29a853b147642cc567443f850a037c12a8063097e0254075843f0d9a1b4436a87370176140457a881f054920ae1d68b048a0310a41bf80df0a6a130c29d8501096207840f1828d05fe0bf40bd8495038a0fc4574842d15c912fe142837f0a6a130c29d84b1150a0bf40bd81c5150110fe031828506fe037c05685390a6a14ec02480eb00de05740e28111159e0764412882b0d6a20c2142c8e5097e0dfc14280630a6a130c29d84b11672296421f90b115b1239625f82c504aa037c84a87150da21c346ff8029039a0dfc14288e516d62abc58e8ad321262a2a569c5350a760124075806f02ba071456c4aaf809632f2472c5390a7623941d68b5e91cb018c47290bf2146090248fc5350a7603a407681c715011f8e02b85a3040912fe142837f0a6a14ec52190b315b110fe179836916a90efe18a81f2850b0b1412a80df212a1c3c398837f050a3a2c12a90950e1e1cc4569428586fe2d8206fc255058a14e429d87e3087e0dfc1df891f05220a1425f8a5901be0eb45d54a5996c22d7a06fc2550522296438787310e2e1f743868e0f050a2abc2eb82490132024c2b882a90bee03a421480c5001e00cc06f8a34955f14d429d8b90897f0b1452c870f0e6214d429d8aaf097e2e4615480e9038e2b5a25fc2c514b21c3c398870d1c1e2e4425f8e1d14912e465c88e1d152129663f281cf03a200b42b5857514b12e461628e6d0a92175c0e8870f0e6238745c84aaf94862da459c84bf0ae2175c7398a8a923f0954534891f0e1e1cc474640df8a6e14ec049800301be073c0748e86877f0efc53483bf0fc6095421f837f05220a145b48b3916c22d7c2eb8571058a008c0e787170fba1c54368870d1c1e14dc29a8249000e17dc214836916aa0bcc5598b5902c201cc03783fd155d0efe16287e304aa008c0e7870f0e6210fc1bf85390a763a341df83ad15a714d429d82a901d2071c57143bf858a008c0e7870f0e621c346ff83bf0a6e14d429d80e901de071c540809b01be011c02d8ad303e20c5456f43bf877e0a92746c255055214d429d80e9038e298272dc04b03ed387e29c85350d662eee35b8a28972f0f145cb4bb380ae29f611c8a338836022a25fc5370a762eca073c5370a76014c073443f84aa1f8c25f8a33058a10fc53e8bba94b315c452c4bbb84aa1f8c25f8a33058a10fc15384bf0a6a14ec1d98bbb0782071c56f4bbb8a6a14ec0e38ae0876f0edc1dd8b8296a317547464b478bb20922557c0e908ed29f607482a894ef) (q (ReplayFast.packedGroup 6 0x312217c41f1f3210ba859c3e515c942c61c889849fbf3f7c3b550af8a2e17942134e77892e39dc24a508987aa42227f0c0d3083e3f840c750ab8dfe1e52852c4d30c724292218c0b508622da2852c12706f63aea453c343069a0d5c45344a5894a4292854c3d7214b134c290848a9ec7104c12146738ce63d8a84ec1531bc12276069889ca13717b4213509389761a9a734c4e31cd142461ea8736a113047439b508389c6411c7d146e18f36122a07bc6e101ed41f633886a6a0e31ea438147198fa6012c38c506d861a1604579479d96b6145a252c7930f39111620f878f0f561294222506b8aae180c1298296a0cf00f429b4fdd8aaa3f72172cda705ca34ca167c2cf1a5e365c1698cc0a07b08f47408244a053014c06e480f910601ac4075025882a104c1229019808a162a808c3eb07d2384c01c857d0489400e31186a68f4b1e943d74ff786a20d1c4d94fcb808207aa7ddc09b01b93ed608d82c080f7387403d82449f67384c5724fa98402080c02f8e969f47138c7348f6f0e6d3e8605482529f3b076414d4edf88263b7a7c9c58503d53df625a84b7065d3cf62ab855f0ca53bde1d08ef69e23155c2af86509d830c84161415586560ccc0aa82c09d57161c01f83f09d3f19c435644b18962145a748c62f1a553a362f1824c95eb16140f645378b1207aa1fbc53707ee2bd2739c3f518b9387670e82449caf3e845064e3f93a601a4424474f8e9e22c2715c3a10799387e53581d91c3b3ea40444df3a0e218a26f2c775019e11526e5c057011534ae2c4865298cf18e42474c5d883e034c3ba8f93088d305e2dd85c31de12fc64db863913ed2fae0ec823c8183093c2ab81ec817b02f4060801a97d331742448c169757155c2ad85d0974f12d47e54b9d897611fc1608330970f36146c6848919711e661c68b86880b014c019808a80ef1e64202407580ea000403b4b9782a63eea5c8c30d060a18bc1614b8d8a4240625c3c38b071e240253bc22514ed2db613d908896d708646954b698a4a3cf25b2c14720052d862688ec085a3096c1684b5f806a41b25acc37f07992d5628d8fb285b70b8c16d4b3984ae40a20b4c4e102d12cae28f818c8927161c2494b23829e419a58ec05f20f92c5e04f8bf0962713b47974b0f82ae3e8a3ebc02b0fad2c2e267851b1f691cde2718736960b06dc7ce4afd8606409257ccde508de0172337c1bd1c6d19ae337866b1de23b6c3554af588fa395a3dfc153010a1efa579c30d060a18bc3284aef835a053c0be81831e212ba620f8f7c95cf368c630842d1b3d2b9627185271dd12b8e1bf83d295c3199469f4adf995a33141648cb295b32fa45f54ad78b96090a569d07305292ae63388ab8959f3144633825d188d2b0e28d8fb11ff52ae60a984ca9567053c76b4aa986ee0632550ce9d1bae3c7254dd011032d29861bd8a609503055c1994a7987423aba535c1d90489173e27885ce94c3049c2918eaa8feb13d479747378a4e125a249c49307dd171e2df85c68d9b13543fa44c389da19947fb44c1814a37ca25fc0ef0e6d031e0078015018d097e01f85831c7d094600284bf12d6130426186cd16ba2bd412f8279167209445b446cd800a12fc4b584c109861b34580825904e62bcc1288b0e8d9b001425f896b0982130c1358257150209445a044c1953629842608a7914d5130618184c109621b32530c005097e25ac56c8ae114c209641398ad704a22ba254dc005097e25ac54d81e9007a010401b8a6b14c32b64570827114c12a6e26084b10b121b3206fc0df12b52a462f785609517015c0434a8197422d741378b0094e700f48354a69813e092a531c57f007a07a2527ce632129290e11e8916933f167c10144c3898629a4539826b14c5130e2618af504e22c02261c26d04ee2d7225fc99f097e290c54083b3098214d4261853b0962071453c8a4e950b0c043434a818a7242a435a895a949f293c0bd4a43897e0ecc29a853b1486071440f8005098612c417e8a5902f5290e1d984c109621a2c5214a798a6a14ec0e3807f038929662bf8a5894d714d4261853b096242c252cc23b14ab00dc0f4431b84720c6a526ca4d0e29293e18086cc949b1b440374a4984b6420a4cfcad9078e2b7a48fc3451b951f9e2cf82068d9b1a1c521443f8ade1f9a18dc59f00ae081a0fcc5d70491001629d853903f20dfc1d680051316267c26084c3103e1b34178832e83f307e480e800503f20c6c36641f9887e07e41e685350a760e244d488f11063228c415cf49076f1c0474e41f99062130426184b103f20cc417c83b68f3f1e7c43541f99062130425881f906060ede343891e83f300140fc83b71062082c26184b102f6015c102859f0b4620ac1478628905720ac1178a79030e2b0a415cab9030e29aa21fca491062078c0fc80050a7214ec1d6820b0982130c197843f05722e1c117822d174e293c748882a949313042618b61066507e60fc8b6103f210fc5af4a438a7214d45218e1f14561ad45124a438a7214d44ff89fb0d6227f221fc99f087d261e2d18202923f14e429a87df935e26a431dc6b113550c6e29c853b135e23c41ce898483f32d74002820b04aa0b140fc881f16b2247c5b58a4916ca08cc52180570402261c59c909b05062da43ef85650fb21fbc0c38ab305ee0c0c5aa8b6d063618ea524c005103e) (ReplayFast.packedGroup 6 0x1374069819b89fa066a861c9130c72243a30dcef10c352ae629c8ab89bb305446ec502ba056333a68cc2691a3140ae66e82611841405e435901710cd2fc65f889fc9f0743fc4d240f3816a3c6c079811d21e53db63348fc28f4719a475144f7828e2d94090837b0dde1bc43d186f709ee06323d3c6ff0f4d36de6e381531dae00d433484ef0a6a11d45b18fc308de140c87e4d1ba24e3c7c3534b399a3640ac59c8d5e9a37348c69d825d1a350ba61cf82c285cf19f46db42e585ce0ba41724db78cf236da796c3d71f053b5669f857b0fe91abe25186af0de91eae2918f2c8f5313d4332814f0a7606c478b85030a0e14242658fbd00ba06923cac625022516ce0108567080612241ee90f90b651e46334832e8ecf3b3c6e38035027d1c2e2aa859f0cb21a220d4c3a3035e053c5918ed5035114ce09f817a89ff430c31e41a78f2a1c2c0cd416785320bf414b40a3836213bc051911c80c3018410241139d6e1a4c7de40a38146069a06ac147068e059a058c38d083e149429987ab09fe1ea437a870b0ece1e440c78ee70b8a3b0c1b78fc5004e02c408980d51cea1b1c3954709866e1c247b6516f897a12bc0bd516d9bd23dba8b5c5271bd23e8a8b4c5790d09459e89187b89c9f0a9c399845317892a467278e6c918f199435648578b3e38b2414c47f0a1a143c548477d8ae61df2407c80f105201b40338856901f203c46351658afa0fba8b1c41307d11df62448e610efa1902279c15309e619ca364c6c9040e017c2655161935626a435b898aa2bf0054008808aa1f743ec4704cc7a2be00b40188cc6a2bf32c40178d36a2bb0454094515b8c5a0ada175c57505d600b40ea40d9813239d406c86df0e5545662b581d4a27f0c4489f5157841e0752390c7210e5a45560fa80070491454e28a81aaa0370d0480d51518c323c147f941bb83763c5a7b5c51d1ed5453e029904095df053c0c0c17d15de04140c081a4a29b06f478b4ebd9d7a2e32217c5251cd22b9408e83d5085e06228a5c28b14c5108e2118454a293005c00c80e0823304640c2514783720f428a2c5251425450e26c851f22831d2c595408183720202895c245047e015c1044cafa25632ba89fcdff0e76396c2a782b68da715a420180750da60f6a0f2cf930532079276aced5096a028e0be817900a600d4051513d806e44ee2bf81eaa27302941255137890211f409f51358d622732899cb8b0cf22efa317c62f05793f2e1818fcaa263012400f80eb00e11de62b487d307b61de438d512f814a094a826c0f117c93c8e79181270f421bfc0c4494780a60224254c01101c109e613c89468813128c2548408893313a424c43bf842a0efa775c4e90a524134775424f802a0812060c2f104fe093c1608019018144b62169075812a02ea690c057046a023266acd211a6208646894caf999e33441178cd485af32bc16b8d3284f309e483a826b04da31c283ac27918b609dc83a427984f209ec1378c52928f44b44a38c3504fa41d24a3c273128d44b66948c3d04e234ea895d12b044a0884681512b99ee08a467851299d2e3dda893c5eb0499449609087f6a24714bc28e8fd0a24311f423f8658a23f19c412985eb0d4d44760a781b10351093e009801104fe093c2af82c0a237007c2b2842d2233100c1ed42e7998233141738cae81b7036c0c08aeea22f19947e150f78bda093a87ac1231f012e5e0dc8b969b1b3634184415982b20cba6f2c1230fed17161c68198898f050c2638de48b7b17142de8ef0a0b727dc35a8a229f8f1e3c07290f6893f1c1c82d8793093e112a7d0c0d301ca1e3c7e383890d5a182c87a4be18c92139c5f04b8d89a22e32202c0fd0809397e2f68fa09cbb0c8472e8e5f04a5102e26f840a900300ac4004f8389a23e0a7f3c4d11fcd3fb63388fec9d6713547594fa79f4e1ab288ac4370c51108621085eea1a318bc32c4e6589663992224c0d321a21122889c5c10d1144462e48684a21f27ac35a8a0ca21b0d2c19d89d0a21727f435a8a2aa213162432c494784ea30e2414c82900d2251a883c48108fe0afa882c5c70489440e2738eea9c4f01b471351018b821a127e3c0e51f8d319e26c8c66a1ff18e44be4fff82de090a6c6cfff060935d66dd8d7504ba363287ecddd0115319e28d8c6687cf0f9c24b50fb8d62238a87cc7790f9543de06990f5832a12a422550f380c63d52878c0e50f1e3eba877c51d1dd943b633883a10d593ebe20f80d31f5d416e38380e50f261ee482d4eef9dde3b6a7dcc4b51f71123e091848e9e7705141a88f3aa1d70de4860449d892a12742728e128cd719ac35450e98b060fc2873c0230ae20752872c041027d438e03184088927010c24950e184f633e2754c2431d5208f286fc7690e41437608e8ee69edf125c7b784948fc31f0c3f050db84d629da86cc217155d1abe0728ec28c37186c35750d786fa4302203c3f5080d43562c185811dd1434e01d813aa1a31e543858774a19f3b8c79450cd87420f426aec5f1159e09a413a8d5ca197014c00d4f359e6a063a864c145029622da863c997132602d41eb87eca18b219c42c83d710c13f3e21c8fcea187154c3f550c18a4a02e40c750bf933a034c41d40f781ee0662701c0bb1c0617da85ec64f07ca127231ac6470c6942e6059818ea16b016c06e44a587ae12947e24f99a08e)))) (q (q (ReplayFast.packedGroup 6 0x147c1b8869108d61eec0c6853f0dea1d7c1b689a7060244444c949a792fa1b0e159898488d7147c8034181935a3b144d340db874626bc0c089a90a62036c0d9839f08c238dc238846b130a26744d28993132e051c330847b09aa14841fa83d70d8616dc8c040db81b6228a0c0c0db1146060466c83a319e325f484089ae99b3060406d81b3073e0e8c577837106fe228c4d08cf10c6e1a1477e85c91242267c66c899299e31b344d2864d1a0a3bf41a2892099b30d1466c806d19e208345f18a5919a12bbe0d983d283030e7c4c240db81b606040c1c63b074626ba0c0c1811351036e06d81b3030613d45774183873e26144d5897d0e92060a4d0c63b135d060e0c183a31342269c7ea84f50d62268a7eac1b315dd26860d9814f1fa9060e0d9814f0306060409689a0830306cc0a784ef0301403611e900d04893f163c98fc4a36b02d421951b3841e35fa7c5c517086a3e2a8d8c2b102fd463e3348ed6893704d424d4fc1826a440a76bc4ed1f813b4e0648c289c633b4c0a781a51dae05f4029918f11c9251e04789470b9638c40d2419b81a6066a8d7c64d1dbf3b7c34250f1a1e23c6a8d6c6691f813bee26f8efaa3570e9474f43eb87d63dec0ba51a98a463c82809c525016a404c6e151a799ee0f0c67251a58342038a8d1c4ed0cca1e5434551a1963a44a671a912880ef13441eb83f500ed467e3328fbd0c4a1a2a76fce6915ca010c2348edea33b049c5aa519b96563a9c0cb51999bae2da23b0c6610d223cfc3b0869ca32f08e41da519582a639bc198519382a63a3c0be51918cce16e4345518f9f863bf42e5866715fa44aa2cec3450b390596771816497db2ffc5fa820d17d944fe1cf83cc9a5b0cec696511983660f427cac0351f2943d61cd9124a19b06e41e947498c720cf43a44fe19bee1f927efc12316a93d5e33284e71ead0ede1db8faa9e7b0d040a38f471dc604aa6e9c19d1ba53cde01291189e5b0e8474f86171fd93b76273868a9d6311b43044e619a9e08946a24e0b8eea1ee4704c4a31dd937960dc90cc99fb19940898d3e99f7132c02e81aa99f30f5c3c243eb80860faa67bc4d521e933d67588faa99df0ddc1964ced80d633ae2908f2c99d3019c7a749678242259a673cfdf079133962918de499c314947f049678246259a66fc38b1db93376771901a999b3cdc71b44dd89ba13f2250c4a11e1d13de26f83f509ed3296024840300e240d42da4c2f859a456a615c4391dbd308e33e85b4983f164c10e8e0a982b004c16048cd8d7a23341ef4bdf805e39825eec115227d1fae6ff87ea979300540614af5861e0b0a466c429019116ce2c98e088b17122401586bd0fad157e01c8fe889cb02e4059880c83cf10b424488cc83bb02cc0f34045a31a07742c587c509ca00dc022825b17ba03c427fc0b910c1079e05c885e808b46340ee87c50b16139401b8045003a33a42c2825518522f2427f8c3105fe079c304820b0abe3cf432c86750b96120c8c78c2a89ff46340ee87c50b16139401b8bc9008a30a412a8ce90b0a38ec60a863709fe417c10586230c4e30bc61585910cee16ca3e2c7c5183e095c60e47c584da096c666458b8b1609c412d8ce28b17309c12c8c1e89cb0954674858503d2082c57a82c5231a462c17887c5184a30c4611862d09fe384c2c583fd0906173461585670cf613942da44ff98620bc4611862d0b0a095471d8c250c1230c46148573182a12242ee8c2f0ba60b143138c2b0cf2164427f47c599d2095457a85851c76462c0f481dd04b633b46528bdf0bba33ac3e28483091233e25efc2550b0a18223e2c1dd04b633841788cdf19d2161412a8e3b194a33b4162862d004e1f147098ce50ae62f7a3e2c20b07fa173467385670b2219ec27285b083bb4634674825519ba3084132826119e6333c2c28e3b194e009c30485dd19f6464467e81dd1c2637ec022858b07fa17341058af5090633dc16282f10ace16446778cf10b6218b433d84e58f961f1431e41dd84aa09946798261199e161471d8ca7004e18248c88cfd0ab633d424481dd0166219a0eeccfd19ea15cc1308ccf04ca33cc12a85851c76329c24480270936139427381dd15ea0bc46778cf117bf1af405c8e3c83bb15cc2c28e3b194e122401b8bdf070a0bc40ee8cef19e2174435e8cf7080639828c8c55f05fe079c8c58f3d0cb2082c02280370cea172c2418cf517be33dc8c7c56908060f7487cd0f90b69463612a80c8a3131f343934ce984aa33a40649188a3170bfc8114cf98b163392674cce904ea09a466e4ce999d2096c67c5189984230b412e8c1e9e4b3c941e45187961e145474a51858ce20cca0cdc14b0cc20e740cd518387ea112a58dcb5716a60c4458d5181824612328bfc78f1f89123e291848ea0670484401c80303113e9e8198fa6a2fb02d429384e316d21be43798165023a45ac8418bd2a2071934881517b802a03120c5c5230246062a8bcc525016a37528bbc0e5032d036e27a80daa2eb193424c4fe1816a3f82878d0f10de945ce13a8c0ca0af10e482b40a3829e028a7e5c5891f9544662b49118a2e3002c0038311056e153c0fb51558b2a17648aa4e6d9bfe383c6f5854d1cd9382670481f4a1a319a427a8f670d0e15ec8684ddf810a377a88ec353024601b475e50ff81d6059287ed0c311f143ce32f814b072e) (q (ReplayFast.packedGroup 6 0xc5410781f306c62cfc5a18315041e153c7338b3b056e00240f84e678b262d245a18e67169a0c5425d84bd03de0ccc107847f09020afc17982f5155a2d3c31082eb16961c543bf81f108fa01340258a89147e41ec7308b4514ca10b471e4363968612ec25e81ef066611fc24082c306c62cea730c0330902026c8654d6988fa12046aec16f0275347e23e848121a530f655d8161149529365588161148112c625784b08423084401182df02c229348ab4c33a1be1842134c25918e1099e6198269188a099c629426984fa09a46af4c3398b6358c1328d88959f3574567825b1ad1095e12b826d04ea096c68f4257986630f412b8c4e986709741378c329aeb19547308d7504e209cc6404e61a02e0a845f84e4384da09d45864e359c263f2c77448478b02448216dc675108e0b6c35889fa9c63134478443af85b627f2172c3af0d150b6e42386b50d66289216cc2e505b20b6c65882e1199532ce00b801901b90b762bd865685b30b9416d82d905ba32ca705c3a720fa0eb26e4cdc9074d2ffe3f28bff1b5d37de216861c9ba317646e843af8cd219941d74dd1955e386c1244c57823604ea5f4cbe918ad1f163e2902a9b27026c080845100b603823bec02f0ef91de601287788da70094369461d80621872402c01f1009035627080d480ef148403b441989be10623b0c3990ec1360628e8fea9aff054c8c24d6189aa46026a7c4e322d5346e3388d1a9a93199476a4b9d89022e7204cc25d013135160809056891f13542474bdf8ae62f7a690c0371a41350628f914494e70a3c53940a98152426a699c0a921ed2f862948be09a6338b42ad908c888b14bc222407b801e01ea693d02520212e7625e8b9c9a4b149c8414d1d9d4e2da268bd01d0412017c71a4d138cce167c69f45bf8aaa157433385bf1a233b7432c4d058a3e41da678c37d217133660198fd88cb715b433c865a84f309e466ac29b12c53076019809f0216030a603c16100e518762bb861d0fc9300e1d4804507612ffe2b881d2813302640fc4bf984de09d460e43e78a520f9a5facbff17ea3744117822d17f12fd65ff8bf51a8a08c46a74bff98062ffc10b8219180d2ffe6018bff043e35fa601c215043a086c601421399b2084c66a8215043a349a66cccd91cc208841148d4899b3344c688822f1a2d084e1068213236513ee18889b2825b04fc00d8151025912861bb82b3072e052c19d91251f0213ec25047c184b6359a36ecee90606125a1cec39d0cc21b746e046e78f821b9c07a4cad8712065a63fc1232035127e28f80d3093e3f1c7054c7d837e38da634c51f1e41312e1d18b2297db0d5c0348f4e886314942184ae58e6e2bf45724bdb874a3a540ab915297771ee43c7918296c3147c74e80b306f23ec216bcdd71d390b561d1911885a70b4c65682cd05aa0b5a56fc1b315b301141e8497592ea349468e825b18752a8627a86691d9e464c8ca8efe944f1bdc3dd8ffa935b1bdc86b49a79dca3ca224dc64d0935266e1bf8f9c893713a424d42d3995a2b7c16582d31a65264611d913c930706f41e949819f1e065a285c50f0a16132a4bcc5d50ae217d46fb908a92eb25d413682611ac125d662a82571895251e2f1908c923b0de485c491986fe258a44cc51f1541211e423910b144d21e68678188908f2eec4ff47f39afe19e46c947ed817202cc4314783821a03222cec59d0cee19e46bf8d3104da31922cec59d0f0619f4699826d18d11e0e6a0826d18fd16766c9853b8cfa3602264c6030fe512a636c86df0176000406b446b879a0f4c0818447834240a2203c5d705a10db66de8292830304fc00784a881b7014c8af80e0808b01140db8e3708d211bc06d8181029e453483f84ef07d6117c284811d02fa0694031803520aa014c067914901c204fc05283d315c60c0417e89631c62265c05c836d18a230dc12b8c4686db0db44d2899307ae2d8433d8c7c86db26444d1899b053f13441fa83d7083e101c3c184468303036c41d8045036e38dc234846f0302228c14f8991132a268c174c4df07ae02d409187ec853f13844d28123218d060602281b71c6e11a423780db073e0e8c29d867516c613b4281850908be251c1b6863708d63ea40c182e90b560f4c1b884c903022b8c17f82f512c603242ce8bed053e0d144238bce830321e40c084d519d61fe44ba418193060604840897890f326644c0908112ed132644c889b19d6227a174c045036e11bc06d8b630a1213b422f894708d6060c281839f0a763ea41b68e370d16132433181a522920ba42ce83d315b20bfc884459d97b62462235c4ed232206dc5b18509073e3b5c2e582430992082402d81a486db036c02281b716c6142423784ed08be251c281839f0a763bf478186871f520694331914905d20db40c1c18310f201a448e436d97b626120c1c06700d62262022c9a9008a0e8c4d081af11460e7c4c280db07460db441d89af0a3e42044be864d03050db606d883b0746147c0a384db135e42044be89a50246060c31b8ebb1c863acc1bc892100c6258c2e58a6a8307051c77e8685124217242ce4045808a060c4d4404593520f4c06d839f07460db4559838908d6147c1b8837f12c620ec4d780b30d22063c37a86f70ebe1eec1b7853f048e264c23380448b3b16744c9446b930a33c4451436d874626bc1c4839f023a) (ReplayFast.packedGroup 6 0x3440afc3fd08063f3c5a240d18046007411081cf0e2a1b440008b1914ee01cc5a690971511010e13780d11695006e51f8023044200740008b19039e1c543bf86d1008601cc544848100b6026c00d803b155a167c0688b4b0ae235146c98b4510520f742bd8489169d01ce02480ef00e1010e51f8023003a08840e787150da2000458c8043155a347c0ae80d1169625e45a68d93097e2a22021ca3f0442000458c8073097a12bc08e816102f600fc5a2804301de2a246c98b4d01a225e45a540d1852210f43c14043821a11f4433880907ae0dfc40684690395002e59b822100e600740008b1908fa2994014826d039e1c3438a873b0db21b440688211147e03c417083fd00162d142be916507d2010c2148aad01760584003806e801700a400e81cf0e2a1b443bf86d90e261bb4386873b00e6002c0b0806f000e002405d83d70251002e1b88a2d08f22ab418082f3169e2cec00587d70c4e2d2a005c3ff080212141eb80bb000e002c037915b031a057c18987a685c303c4898807500e22a240b08009155a0c041798b4f1676456c1878e808423167c59b8a6504da073423f8239122e132414b40d194ca00a400e8b37044209b40e787130eb62d24068811e83ab00e423e8fc91ef60fbc5a784290b0619ec5a587810b5d03465a48b37044201cc0e6847d090212e425d84af02ba034451f824502c22ab4180813b169e1a24021867b168a1074201894881a305740008b190a221434240805701a207545a28039003602ac08184151f2d07562b58a6500520074110826d039e1c543bf847d07be043c05a886681a309dc0918aac80e700740008b1908fa12ec2578211155a01cc51f81d5166e08841708b4901a22d3c344867b0246271a068c211155a00b40ea8ad5166e088400e81cd00022c640398a3f05c22d248ac87150efe15ac068815d00ae11f42408847169609bc17580330212006c70e896707fa02fc0918eab07ba2d12175c84705910b8623e8239024624a20eac073147e0844556802d003a000458c847f08fa2cdc11082e1047241ec18d8929168a0c3c2bb848903aa2d3c389857b0eb60d7c32b42e184222cdc1108aad005a00745a491590e261d6c59b82df9692047e33e83c706c103461088aad005a2cdc110801d169245643868001163201cc51f8057039a11f4240892905ba211c5a5826f122e0a5c05e80331cc2208400d808b1512024c22e811f01a2249a16ecb49097612bc5a786890cf624aa068c0d10d7501ce1088aad003a000458c847f08fa12f42578063044e05840bd887b115a01cc5a782eb09121c545a286d105ba167c2be8b37007e158416f8a6501e209b403a888b07fa17fc80842df966e07345a5826f052e222a01fc03f18550b765a784bb095e2d24344867b115d01ce00e84af042212f4031817b155a0584113887b005a000458c81cd108e2d2c87387150da20b7c53282dd15120124039806e85bb018c287850d1b2617bc23f847d048a441416e42df908e2d2c0e680ad04f60b2614b8962842311f42408315027e010c164884704222d3a164cb45003a29940e6850d0a062d2c220827b085a0a5c4b24211803a11f409e815d097a12bc240813f006a05f451f822700862d142bb831514ca00a40ea87130eb60b2438a86d10db208441c342c9876619e41b04211900a2a2423e8255166e03c40378075000e02ec1eb8546803b0b1416f82e105922ab45a78b3b003a2d24114831514ca120472a82fb168a084451f4315807644da108c847169600745a4840304f637da00ec57b224100060f78001058a2e747334001841e11f400e87150da200042bb85710aea15ac5a28b4b169e2d2412f907b14ca28fc014804b062a01c403783fd02c2124c556400180020c4459d847f061e1204161407381de2cda000c00114ca00743868dff041e01cc51f804b03e101ce0f8804d1cc22a22000c20f000200743868dff0e761c540398b450062084460387f09abb061c55642fb88fa120401a82fb027d301e23e8481030e2ab401a8b438276290e0b78ad48fe32cfc3f88ad486bf19d41af47f18efe0f2c13b8aad14861fc45a78e3d016a16c2521c1ef097612f41988b3b22e20454363804d1cd62a223f8c47f09020bd416045b188fa1224087886684ef11f424080351ab9084600e8073168a00c438a86d10e261fc410781ef08fa28fc0258315042201bc556815d04ee04f418082f3169e2cec3168e3284ef02b40e68b3f04ee0a4c5214547820e219a039c7150da201cc53285470e2e1edc107847d0b6228fc83d841516923f242c98e93169d16c6014820f08fa12040258315042201bc556815d0275151e01c8043147e2ab40258211062b03c459b40738e2e1edc38a86d1041e11f401f8315169241ec8b28a3f07fa008c0258073180e05741b1cd1f15590c5623e803f0b2616c42d783fd0cf63f245a7401d803a083c23e83628003083c0f7847d097612f41998e6700021c6c387831506c715dc2b88b451696097c532909504da2cda18ac0010e361c3c25d84bd03de0ccc733801da2ae0074011802d147e2ab40fbcd6915a9000625d84bd03de0ccc7338b43062a083c23e83630e761c340008de303ee2d242a391570062008c5a28eb3a0f628fa000c20f08fa0004025915722b228fc2bb8b4920f62d12733c2c50592441c59d43639686))) (q (q (ReplayFast.packedGroup 6 0x2f60008af1004200dc021828b23162d3c0168b4508fa0bf455684890216219a016c00115e2008423e82c680432cf451f804300022bc425e84af027e2ab40bd816100422d2405e815f14ca00f4145826b005a462c45482e3169d057e0008af108fa057c0f0d01908ce38420afcb37147e03c405e8021169200045788043027e2ab40b084af097a05ec11684b9168a10743698403085a22a45a582e3108e2d3a05ec021169228fc0008af1008604fc5568161095e12f40bd8b37045a11f425d82ff169e1a2433d88db110a12240ec8b4511264064708826b14ca10dc13a8b4a804328fc0008af1008604fc5568161095e12f40bd8b37045a11f40108a65017a08dc441815f05fe2d3c2448b4503ab104c708415f94ca010c0008af10a1a140c77c871d051a2d142208b4b085a21fa09fc47d0902010417e813e817b2c64025801f166e03c4116816100de1b2c05e813b16760b2c5ee413b88fe120416040bd966e08b4021800115e20b141788bdd167500860008af10afe28fc59b822d008612ec25e84af007a0a2c8a581ed1c7608dc16282f1155a05ec58c8331167600840b08bdd00960c443658755111a01bc150835a80872cdc0008af1167e057c162813b00860c0c17b8b4f16762cf431683c104220a3c0ec81e31696075405e8a3f052208b45a4859f1052261c187865a817b04ec0008af1008600f40fb404383c204ec0af8b3f166e0004578825f169609cc59e83c112d6076459b8481128a08bc10a822d16922c6451f80571cc202f4544804310a90b6e2149018852328fc59b800115e216ac118802d04d6252a12fc13b00022bc453981e102be2cfc59b84bb097a2cf41e0825f05f22cec148823516320cc418889d085232ab40f08b3f166e2cf41e084bd095e28fc0bd81611189097e59f8b37167a0f0409d847d04be2d140008af114e60a3c0f08aad097a12bc5a78291091215cc45f817b041604ec0af82c500022bc47308a59046a2a245a48b190cf603443f5864083c32ab40008af102be078417c8b4f07662cf414882db168a122423e89a485b70004578815f05f22d3c09d82c5167e2cdc23f847d0902406412f8429169609cc2b685fb0fb21d64161830f06b608bc1168eb316910a4659e800115e211f40b08a3f05222d14163c4151c210a4656a813b02c228fc084815d169e0004578803d02be2cfc59b847d09120a445a5827312c60764043895500ae085458c429180022bc409d8161147e2b54084815d02be0b14147843d14b23dfc5a483fd0cf61df20f0c1e100022bc40af81d904232cfc1bc896283c32ab459e815f166e11fc23e84bb097a12bc6c6868b03aa465c51f817b045a42b20eacb3b167a2cdc25d84bd16320cc410a909e82770004578813b006e11f42408b43042104ee59b8b3f14ca09c40af800115e204ec0e8c1d912c504ee5328a3f166e03c40e883b3167e09c40af800115e211f424084bb095e0a4414c81e1167a08b41088303169e07545a486890cf62b5441681b90275075659b822d166e18840ea8b4d1632391c86c41d588fe0752148cb37122e08b459e41d1966e2cfc532827102be000457881d103c225ac1e08b3c83a311f424081d10276084659f8d5d14c9074659f8a6503a235720eac59f099107465328a4300022bc40af8b37167e09c459e83c112d6076451f822d1289057e23f84810582057c0e881d514c9074659d8b3f00022bc425d84bd007a084459e8331058e0a4411b913a82bf11fc24082c116762cfc0af847f09020b0459d81d514ca2cf41088a3f00022bc401e8b37045a0b6c89d81d085b708440008af1052208dc27d8b18852328fc0008af1169200b44dd826b88fa12e4257841d08724062108cb37167e0004578901f169609cc01e89911692057c59e83c1045e084411a8b190b260c448504211966e2d24117800115e214dc16e41d5967e00045788d5d08fa120487241d19692018c0008af1097212bc38e8b45083a100c492415f858e2cf2068c5931bd500e601c90e880631664068402d88fa057a00ec489085a25b200dc2db075d002e201877880032cf40008b19003a002c59f8b37078209ac110801b005a1c4c387875b0e6200c415240d188fe15e47f74031966e010c544805b167e0f04018404381d203b40778a65147e00cc5d940318b3e08141048239061e28fc1ad80f102ba05841b18a64805b2cdc110800b167e09ac00e81cf03a200b42b88b4a80372cdc0058b3f04d6073400d829512c5006e00d8ad4805b11f40188029168a097c532401b803628fc59b8221003a002c59f826b169215ac0e887170f6e1f74016841503a900b600d8a3f166e002c59f826b169207345a2802d0526258a016c0011632015c59b8221003a002c59f826b0ad60744389875b006604246b48aad005a0ff4044815d023d00b659b8221003a002c59f826b0ad6074438a877f00022c6423f90db17be2d345a785a31fe1006e5a48b370442002c59f826b039a11f40318245122e0344149840304be2d12005cad5166e002c00d8109005a095413780c9087a2d2a016c277155a00b40848001163200cc02b8221003a073c38b87b70086084453e8b4884230884611404384ee2ab4016801d0442073c389875b00022c6402b803302120ff404580890472057416f401b80162cdc0e6847d147e010c00d8b49048a) (ReplayFast.packedGroup 6 0xa86148831104b6091c05682c505420bfc14c895c85430c445658bc3022a101c393873f08a60adc2a7826a85230c44158825b058a11fc2c28291054217742b0858f04d61c6c39e8e1905a2154415b811515760bfc56542a197460bfc5e342918c6e0c24146829100622964564916f14b6058444642918c6e12ec257868912d219ec89941f784b6019459281f704b615b404b81f90e5a1f742eb847d0521010606b825b012e11f42ec8b470e4e1cb422987dd00820a2c0328b25027e2cc42b68291887e17dc16d8b2c8517085418882778b2a07ca135c215062207ca09dc1e30c16091c25c84bb0b520a4414688288083025c12d8b470e56182c09d827703c60a2c2cf829105fe0a34020809704b62d1c39687dd0e561c9c2ec847d04d62efc5dc90190ada3a12020c09704b62d1c707872f00810a4604b825b168e383c3978b9b00830f1c020428b812e091c414828d1576009c08a86c7008e081213bc13b012e096c5a3872b0e4e176412389171bf608bc116826b14b2292c52882ff005a2972135c097058a2b045cd8baf004e045417f8277177d035e12d8097058a035c57d826b0bb22d1c393872b0e5a1f7455b8b81004e045417f8b9503a211f413b8b89203237ec214828d171e15b42fb42778c5a1cfc2b986c70f8e163c706426b84b6025c1628ab717022e4c013811505fe168c5ca81d1040a080c023830f22b6097e3638742842317645a385910e5a1da430742078a1e424a06bcafb06d20ac412d8097097612f45c0833116422e1406b81f9027e2e3a06bcb81012e1cac36f8add07960e9c0c981a1151e03b402680d68157144428684810b46394410380ab1f5907de09f8b3083cf11fc2d182050ac2077c18585811619059e117867b0b5d057e0148221039d01965928b3505fe2bb2020c22f054d00b62bf8001005a0084020823703b2019471d82f703ce2d6a032cb5708fa12ec25e84af02f6059c5588a4d05e2122458d833111690106010802d0002025c2bf815f04aa07a402084af097a05ec2b9802b058a11f45208b5702ce2ac40b082f10912220c5a981150d7a45745ef86e900ca1aea0afc021005a00042bf815f03ee07a402084af097a05ec23e8b57156229346fc41f7851a2d6c0b382f703cf0d9c5a9416796b6061c558415f805a0084056850307aa1434220847d097a12bc0af817b15622d5c5b38a4d03cd057e016802102be02b40b3415f8afe12f425781e9008205ec00e8ab1005f02b428183d50a1a110423e8489112225b40b0842d171d0076056850307aa1434220847d14ae007451b4021805a0f54056857f0002143423e850304b600bc220815f03ee295c216802103d225b40208489146d008652b842d015a00ac00080970532059c1788a37004229120fbc0ad0002096c2b9847d097a12bc07881f70532059c178817b042208b412f8ac509120584441425f84b600ac04b842d0bae380a108c02b012e2e3c55b8b6f085a0086244802083ef02b428183d50a1a110423e81e9122e01041168ab7003a2e3a0afc00102770764021c25b12c500be000825b03a200c4000825b005a15cc04b857f08fe04ec0218ab71726010417b85d9168e07a40178b6e808700b4000825b006204ec0af809703ee0844078804305ee2aec56483c11c45010e0168031000204ec12d815f03ee08440788917012e097c1e0804284bf388c5d1836716f508460008a3714960bdc1b38a4483ef15fc23f822d042a28dc51e80410b3e13240f4415f85fa0a3455b8a37045a245a09dc25b091204ec09fc28d12c504ee08e8187095e12f40bd847d1702292c61e822d110500b6313802c817b03a4076808b00a629fa021c03104aa15cc23f8abb17460bdc2ec8b71049200be31687270f8e163c264402d805a29640568298805b08ec52c83d5015a143423e850305fa0bc41468441005a00bc5b78b79156a2c7c5a9842d091208544a6402f897612f40168331015a140c1ea850d088208ec0178489156e2ac4562842d155608541888932805f296412a802b0002025c0178021087e2b12017c23b08fa12ec25e842d16ce2e3c0168331166208541888934805b08ec1da40218ae638f43bb86bd1c1e07e45c7400188fa00045788043004200b452c899120f60a2c14682ff05fa0bc45a28a6516962d3c59e8aad167615cc2c5402d80022bc40218021027e2d3c05e802d168a00bc09d82fd155a16c456a402f80022bc4021813f169e2d2459e867b166e08bc25784bb0d1200bc532802d168a143428185851696110413a842d129e076c4b7413b80022bc40218021027e2d3c5a48b3d0cf612bc25d8689005e29940168b45006e143428181ed051a2d2c220813b085a2cec16689bc827f11fc23e84bb095e162417f815e817b0004578847f08fa12ec25780bd027e2d3c2c4815f8d16195a09fc02d168a008456a8277155a122431b80bd169211f425d84af167a1a2409f40bd8042010c59b802f14ca2b5413b8aad005a2d140158b490ad20004578847d097612bc17f82f1169e2cf43448b3b091208bc33d86bd12a638f40ec80b712e500be5a4802d168a15a40008af1004200dc021828b23162d3c0af82fd05e202f459e8aad167603a4244802f1199057e0008af1004200dc021828b23162d3c0168b45169211f425d84af062a2ab459e8689091204fe171867b138d)) (q (ReplayFast.packedGroup 6 0xb60048f1f0001003623f8ff4801302b40068009048e01d4021400d801a00b400440d7847e084c48b402d85e2096c123802c80eb188c14c40418052009c5534031845e2bea010c3c71eb100360068ab50012008412d8247015a188c0184021848e025c12d8021005b02b431182c8804311f425d84af05fe2dbc5be802116ea00b4244868916ee08bc33d895303b225ca010c02708fa4064708842907fa008405d86d70f9a1b3c0208a45045a058403a404187fa11f483d8b77045e38e2010c0f1082a2912004c00d04b6025c162847d097a01040b3802106e20bc417f8b7b156a2c7c5b78b7d0bb22d1c0138595042a1c9c6e88a9108a61bac5228a8d077e32f45b9800915b60f2c08181a103820574094848916ea384483d8de10276245a010c041001a096c04b802116f62dc458f8b471c1e1cbc5b783c1042a0a9a010c1670082008409f804102ce008406b81871591035e02081670042035c0f9c1871555035e12d8097168e1c9c229847f0902165410a80d680430be412d8097048e11f45928ba3174a2e0410a81f71ba22e6c525802120f62e620f3cb9509122e220b3c041001a0b140b3825b012e2dec58f8af7168e0834527416784b6025c162847f0902059c5888afb15da2d1c10a85950e4e114c06b416784b600a40b3870d02be079c0e7416784b6025c23f84811bfe383c5a38b9316660884168854d01af2bd40f94041801a096c04b82c50082035c55d8ab515922adc1788b4704be2a9a06bc00d0082059c12d8097058a035c124829105ea2f1c5ca828d16290a4612d809717462e0457f828d968e097e731815e84930be41788ba481af00340208167048e11fc23e825f01ae0bc45cd859f046e15fc01088290ac22e6480c85ff1bf5035e006804104be009c12d8097058a09245a387270e220a3406b8afa851b096c12380ad058a057c584859f12c60a5c23f84c912c509ae23f84811d81092612d809708fe2e4c5888bbd02be167c3868e0f0492174c2eb85610af22f0212fc02702ce096c04b82c503ee0bc412f8b93162208bc0af870d0e2e383c3db8e930a9a092212fc567168e1c9c38887cd03ae07c457d41f78ace2e8c5c08b47231207c20b3c25b012e091c1628b7b16e22d1c39387110f9a2dbc0af8af705fe2df40fb8b770b22159c0b341f785fe2df42cf82370afe00844148b75051a37ea0f8c59102cd04fe0c38ab681af15d40eb4041830e003423f8481156a0b0c1908365157900361b3800c80630a644b1400d806200340e682b104b6025c12380ad058a2adc185815f0e1a37fc7078b4715920b1c06b8aaa80630034014825b012e0b1408a803100822d1c393872b0e221cfc0e781d704160894106854b056e1b1c187804716421f9c5c54041806200340208369056212ec25e813f17022e1456e8a8f066207da09fc13f03cf0834590413f84b60b147388b20808300c41b48b85006200341628b9303ce04fc56e8041151d079e2d1820b04463a3c523413f81da096c7439094806304540068029039a0da4158825b012e0b1423f847d097612bc110815f060a0c2c386870f1bfe383c39d8731168e00c40fc82490ba6154435d82b7008e0c3c7988bc10b0219442b0859f0d15035e2d182c9015711fc7f84041820e068478a4031856212ec25e8331012e096c124854d04d62ca4568803101da07dc543403184b60aa2006c2c501ae0034553811500622bb418882cd0e820adc2a8854f05a2386c1354031801a2a9c01380d705620c2c12d8097058a11f40188b11168e1c9c39586cf0dd61b640208a3901e208b40b08075017645741fe842907ae3f6c583404184b6025c08a80ad06d22c0c12382c508fe11f44b182970b02194433a8041232e2c22020cb470e4e1f3439f822f042216442d786970a96300c18782b68063096c12380ad0062010402b82c90be217740f34041961208bc55384bd095e28e40bd8245215900c601882c8801b035c158825b048e02b423f84bd095e01040f8800d06122e8c2c485a30ac207ec2ee817b187a0a64444400d81ae01040f882c5097a12bc17f800d027e168c0fd817b015507ee11a8e8e81570b1417f813f056212ec25e80ab065e0c3c2d1825b03f6097c1488161154a0f2c1e3896303b2246a148c0ed04b6025c52e8a370c5a045415b87450e761d04346872f0e520a94124812306ae152431e425f85fe025c162820b045a081452e8a37008e18b4013811504be0ada0fdc88906fe0f1c44b40ab84b6091c05684bd095e02ac02b817b097612bc4c3823703b21a24444895d068e258209fc0ed04b6025c23e8ac9178e009c316813f04921c9c39587ef0db202ec2149019176a15cc244863e827f175c09f8bc0801b0bfc06b804103e20da41b5825b012e11e423e800d05b628bc5648bad178e0454150830f185e1d0439481f904922bac5e085db07960684146896b11d6257c2e2848720e1003617f83690562096c04b8a7f153e2a545518027022a168c148830f185e1d04394800d03f209240fd85d303cd0036102804700190b6e12d81d1212d0a8615082911746394454942a1952a39445d64291852239440fb8aea85232a7c0e8898683ef0f2c73541f181ae0ac425d84bd0662010416281f7042a0c4414882a1059a1d048ad8009022a07c4562871b1c32101a166c71f0e520b1e135854d05a1) (ReplayFast.packedGroup 6 0xbfc25d8689003a256403282ff08fe002400080c104fe02ec00e800d058a02f45dc8ac517822de45e18b8f022a18b42b381f10f921f446ff873b0da2456c703830f1662393411a8a9d14ae058440240bd8012000413f8e8c80eb2f0c33d8b8e80cb11f40f082750be202ec17f847f00120004060827f06e2007400680ad0a1a140c220807500ca10b45da8baf16ea2edc5c485d50b221594316867b0f61019648b84af09761a240e6847d12da25bc0f380bd178e2efc5db8b7d0baa16442b28f890bee100c3ea8a5d1bfe08d41458064817b19ec0ef4075815a140c2868441095e12ec3448ac100ea2b2c55b867b12dd02ee00e800d0012000405682c50a1a11fc25e8503095e189c0ea8441017609fc06082ff14b205ec05e8275122e08dc09f8ac9146e2afc03a85d503ae092209fc4bb097a0cc40b38a5116ea2e2409f8b2c82cf11f4216896d111e12240f3816114b902f625784bd02f6075423e8ac514ae2ec45bc8bc3171e009c244816122ba220c374823717ba2cc205dc0ad0a06189c28681d5088200740b3823b01762e7c5cc842d12a102ee0b3862703aa097c52c8255047600dc05685030c4e14340ea8441003a00340c38ac9158a2afc552856f005a00ac3ec87db1c021b641ed83fd017a209c05d8103012a29fa0b3c62703aa00740068167048e061c51b42478c4e0754123825f830e01d2123c2710c4e0754006818715922b140eb8abf0ade00b20ebc01f01e21f543ed8dff0db2436405d8aab012a08dc2cf8e2d14fd059e5cf8a4b15762e8c5cc827501e2007c2b7842d005a1f643ed8e010d9e1b643eb80bb000e048c037413f82c20c444464031850e258a00ec01d041a085457d801d042a04fc00e8219042e08540048001148e2e0413f8a591715007600e820b0012000423f8aab006207340b3825504e209d46fd8b2500ca2cc459680c10bc6161458f88011641059e018801d08fa059c70881d5165e10541188a3c82cf00740b38b3100620734555800d16662cb42b7842d005a1f647008e3d030e01920b3c031001200041418962806300745768221164100b62ea8e78803b082c006800900020b1423e8167004e007401888570b3e00b472181d70442088c523907b171e37d41238715153e2ed436c809501da10b405d424788fa41ec16285711bea175438b87dd0bee10b45c441d78b3e00b4721820b10ae11f45888a8303ee1f6c58685d5048e2c1c83d81d6848f091c124c56f0bed00b623f802c83ef03b404a802708fe1b643bf81f7160e091c71e80bb162a390c2c085e30ac1091e2168627161907de36c80ed012a11fc23e857d0ac2178c72180bb0852458a018c01d03ee00c458441f7844208945c541d7947208b457d402f95fe08845c0401d83ae07ec0fb80090002075c0f9820b048e00bc5258a5714ba09fc13a8dfb003a2942017c1f7048e002400081d703e6059c10584bd095e08b45c0827f1bf62e540bd8b8f171209d4017424785fe292c1168b8083ef061c0b341d588fa07520f9c47f0bc616142b041d78b3e075c11682311715077e2448bae83af167c0eb8a53045e291a0ebc20b001200042aa803703d209fc2cf816703ae061c5cd41d7841600240008555006e07a413f8167045e057a0b3c1670b3e2b041178ab682cf0b14004800102ce07ec51b822d156d059e105847f08fa0104553826d044a088c5608a3710ae167c83d8a7f157e0254076857703ae1c5436c80bb00ea00b62f18f2a801b00b40068ab6805b002400090b7030e00b2068c27112c502ae10c80d0805b02ac020800d058a00b40b3825515f62a3c10680ed1d0e073a0b3c02d04aa02ac020800d00120004162847d17020a1c57d8a8f16422e3c04a80ed0b4637d46e78715002a1b6410280bb085210b46938b8881570024000800d156e02ac0afc187170102ae13f8f1e801b0024000800d0043095478f400d801a0024000802104fe258a010c00d001200042f4847f0042168c2b081e31e3d00860068009000217a423f80ab0ac2077c0f1857f0042245a055c5990012000485b81f30156061c5498093173502ae53f80931581008610a822f165d003600480010bd20084186800d005a02b414d80ab0b46084c2c78255058a120485b8b91061e04ec0af870d1bfe059c6f581f383e62c920b3ca9315320f043ab413b95fe061c55340218042082c10a822d04422bb43f18a3880430024000802d06fe010c23f85e9004208fc2cc813a804300b40048001050e0dfc010830b008617a423f85a304d615840b3858d0a1e11f425d86a90c3e116469341678bd211fc2d1813b8b861582094c0151b9d010e1e3894480430024000802d216e0dfc1438255008217a416282f5001a008411f821300862a0c5768b09012703b45b54043897612f419880010bd2003485b815f0e1a1c546ff86d90126025407680bb008604a458f80d116ed04a6214847d06222cc42168b2d1b9e161c00883f0812712ec25e8331151a2a1c1888043878e24ba010c009000217a417a802d216e0a1c12a8041058a11fc2d185611b9e158c2c3801501260814104820b061e010c0af870d0e7600845468a7f153a2a5c08a842d056e15445b64075958a10b455f402181da00042f4847f0ac2158c010404380822a9c5418b0d15ee2c1c0768115085a02ec36b86db0e7e1f7415b85510bed))))) (q (q (q (ReplayFast.packedGroup 6 0x2520f0c1170d3e1a8c4be80430d26141c0f08381118a0ddc7838f171206079403f80d1012a27dc09381f083cb0af44e882b3072e366a0f0c507022e4534451411783ca045c4d441398a2a143c1fb8cfa822f057434f897d00861a4c283853903c2138c123815f04be155486a813904fe09ac22b83e5022d09fe63e846113e509ae090869f04d6149478e86f90de609fc50d84e106a227cc7948b05121909fe22d844d0a16050c0fb886b1df6282a135c45f141d04e628381e109c60574123869302be097c86a85551c6e1a7c305897d00861a3c29c844304d63a24143811713de2c140df827e822f138c289850f0a0e119422090470272005c08b8f7684ff242413f8860850f149422286f51e3909fe0a28fc708921bd427c8f1c84d71554287850720923ba400b811707c63dda12fc5070d3e1a4c3298ef12092168408b850a848f091c0f0424989422122123cb130c921a4c76d41e192fa0ddc090815d0d46010c09e824703c206fc12441e18a0e091c0ae813d12fa0ddc09086a300862d8c0f081f0848f25f4351815d027a0ddc0908043048e092626181f0848f1a8c58284c3048e079c26a8866848f0ddc090860b0d1e091c124846508b6097c50c890f21e2284212fc52309aa0cb43d58a1b142a111437a424986ee281c50584d50659091e1bb84df048e243c1968912848f0ddc09081451df61bc437b87ab134907c632a81f083ef0d4482741f389aa33ba0f8c38117e2332a0f3c37710d60cb443341e5913225f20f0c1bf07a1077e0dc81531e25075e41588b083ab147c29f4043808625f20e8c04d0b65073e1298166835b162477841879db2410a0bfc3891d3d057e2718e7680ff1a4c33880d102a6143c29c84f5098605540bd81c71d2e01fc74740d182a63ed419740bb8d263b3c058cfb51d5d02562748e76812313b479c407599c2276a021c07500860dcc1d9838111e20e3405886a31a0e025404889aa816323c41c680b11b3a0cdc74f8984816323c41c686930d2a1a8404a89ab19fa171c451868b069604842668f80812b1adc4d4845f08d211d44ce899719c220ea048c69f0b961a2c69f84ed038901d6021837307660e0447883b30d1e143c29c838d12420d246ce86a1074e01d41e4876b0eda03943af86f701223b0c0bf87ab1146050c15889a5066213a474b8061157101d6490834916fe1a3c14e815f08c62674239846d132602c44cb404387660e0434986950a2a010c03a867102ae0e940d580950a7a44bc05d81cb01fe059c06881e500260b0419a90971d3d034633886930d2a03420b3c293204e258a068c333065e07f47da856101a20a644b18c6b04ce0eec56740bb8d2a01d41d2851502ae06ac897867100860dcc1d983810d26141c0d6816706660cbc0fe86331f6a0064009909d0ac2034405d8e7d03f604ea05dc0bb09d23bac7b740bb8caa0b640ed80bb12c5059e33886930a1e14e4199832f00b608143198fb50aaa3a5c00981eb09ea3f7416c415f907604fe151892082770a5459c896281a316142c082d8812b0ecc1c083730086025403a40c186920a8c6be40bd83b60a4c14a8607018902ee12a80c3204e16146ba8266812b0e940ab8693135206c4451834b02423ab47da8cc080eb0dcc4c283370d260af41d983810039010e3498515161e0af41b983b307021b0c67f404199ea1d92018cc01043e361a013c4f51dfd00761598d96801b068408381c68013009c03a80ad001a335400682c5003a009c02080750086073c38787310012000401883c51bce02ec5494031804e0104162801d00ea010c0e7870f0e620a9a006c075001200040188095001a0b1400e8027008201d402181cf0e2e1f7423f80bd0ae218a42e185bb158e158205ec075058a007401380410086073c387873101820a9a04ac00d00ea010c162801d004e01040e787170fba00240008917050e0dfc314870f0e621c346ff8715017a3a2c5d48095016a0abc060c3c7171d02565e0850f09761a9c70583a903260c3c13b8b3110ae2a7404a80ed095102f62b880c10bf611f4214842d017a2ed2060c57108fa17540168b6d085202f45c483c7016a0aba05ec57d22c5010e03a800d001200040218963017a0a1c31440bd804e04ea05dc0ed0551010e01380750176003405e8aa7003a00240008acd16222c342ea850f09761a9c4b1837f00862c542b685f50fb61f7439c8e8b160603042e585bb003607dc23a845f234a2a0a060c945078e2bea021c37f08fe11f42bd865115f6172c02140bd815a335205dc027154e01d400480010062061c57f4075804e00240008e4300cb09547464027801a002400084b9097612bc05d806500ea009c05e8271027e07cc2d4823501a245bc61e9191114102f60e88027801a007405d806500ea00240008027122e0a0c3144027897212ec12a8271027e37ec55d8b9b0b0a07cc5cc802703d216a401b8d3114962a4c0788ca480eb019405d800d0012000425c84bb017a01d412a80c1027d01d600e80bd122e078c33a8065017611fc23e865100ea2b04565867b156d01d633a847d08fe19440c38074827f09c408ac275173d03460af8ab6817b076403280bb017a03445c040bd92c609c433e8b9a80eb2e6c5c0867b1749019605d8009000209fc17f8065017a3a3403a8bb8818316140f981e91c2e16a205ec4af0176) (q (ReplayFast.packedGroup 6 0x12e64208a61109112a627a86650a72053c3d48f070a06132c2068e6489433bc47de449587660dec1b944938a1206920c6c523031a1abc75d44879e7a2782242c37b139112061bd88b088f311d44334457816a0a321c5c14706820e4c766435786ea0d5c818838b1e4911461ba818e86fb0df44b141318b960764895407d826201f2226c1b915c5112e007917a88930ddc87a444188be338450c443f80863bda20ec0d307ea3f8a20cc1211df5061e0c3866a882b449c7de43df87be005c102440797760752200cf8313450ffe7b385cb09ea464455043f783860f4a1f9c3a5030e3a521f8c1c315c50fbe1c08caa87cb0e8c0e143e380863ef21efc4f523223f0c1028e8f001e14ca1eecef51d910f6e7b282c88783048420c43bf9b8a1d340fb43bb89da3d4a1c3c3af070d0ed6193832922510ebe70986dc870f414471a8537093905de27781b1029e05da1b9c375136d0dae01e913a850b2514142895a86d31ad44e64367a0b627d21b2c5cb00350d8e0dc8fbe8197003c00a80ca86bf012c2c9903686b704241e94349804a329219ace5305590cb608683d284cf099c4b1432b828a123c3cb83cd01ca32b218ac5211c610c4e31b906484d31c040cc426784ce0c4c18a825b04d10c561898d7104e2313a189c27304ea0974624430b82421282136d197066109861308bf919ae09b46164261999e4384610425784ae098213dc03714b2408c342426387363392130c26104c609ec68c4263986a098c622430989ea18dc77f42fb8b361742111c2fb186e088c5e842fb844208b45e542f38032004c06142eda182375c87742eb9d92023a16dc2db18a90b860a9879085bf0f5c58542dd86a20484270887885b731e41378c3a85b30e846bf42d191462614478891f13490b360bc814d1721056619585a30406081433881588593199402186a880fb06e403e8174858f144c3518454858334746e042bd829639ca15bcae11d7e1fd2152c2bd0c5e18c47994181a2920602150c14b1a090a763738ffa85270114591426184ae34a46b1826118b50a4637e8b68851b3cd41e44287827a315c183427f89e219947b0426b8976179477a425f83622aca124c37b024e1eac123cddb171903860298451020a038210fc56f00560f6a070c0a501c107ce2b5822b03a507c610f801f0e31079e27384ca83cb09740778099202a0aa20f0c64f0929061e3498695030d065637a84a322ed05fe1cb8ce4827304841a78ce8824b00447c240bb9a563eca048c4e7012a1924341401d8676007203fc351024a18e466240438a2a024403f8c4b0086262a03fc07f008602444c58507229a26a203fc07f11e102c686a8629012b15f42bd8ee880ff024403f897d016243b405d88c70a3e025437a86f701ca1eec77684a309b2065c1cb89e2812b231c349868f0a0e025205dc6930d1e141c1c483a1017633f404ac37716561eac08e809514423c344ef40bb8a3e1bd437b80e50f7638240cb40b1812201fc4be80430d26141c1bb8cfd13fa136419689f7012a04748a1409180fe25f402180b10176024428f813912060ddc696912502fe274209cc091017602c403f897d027243b406a41398272231c0a28cbf06a226aa09cc51f02420e241d080d506ee1fda06acd2d11fd024605d897d0162048403f809101aa244425090ed13c103564be837701aa01fc05d897d016204e433284ed02261a2a09cc1bf21da048434781e109c20d440f286ad03ce051479486ef01ca1dd40678fa70272065412441e786a21384090869511fe207478282b316ca1d24378890f0dee1d1c5b482ed121218dc85941e587123e0447841e18242244c25089e281ab01fc87680bb016225f42838b631c6e151409e8655096a1334356838901aa0d4419d89e281ab04847c090c31989024605d897d016201fc02189fb1206141c06a809113f9035609084a113a213841a8817f1f0102ee058807f12fa010c05d838106ee46ac34982bd13a2443400e40bb81622c144be807f11320e8c05d40d196d2284a05dc8c7144a07cc50f837702421a54289850721da1ab482189e1096a435406a86f10dee3c740c48d41015a0f9422040b180fe25f402188c5016221d458288df0a3e02ec45b80d10f762c1446f83a3118e238408bc4d91dd9034605888750746231c470874911ba2c1446f851f06ee1a4c28386f7031a047473b84b50d5902ee02188c500fe43b2058c68f21da22dc020c39700823c0203fc07f022e228a03fc6930a2a141c29c807f0fea2b846a485990ffa196203fc97d03c21a8c03f83d1135206e435185151646182c05d80d10162049c487849f03c902c6068860b0162079c1bb8b2a83cf1be43cd81e518ce186450d41e58c322862068c867099e079a05dc69f0d461a4c3478507012a047406881e5103a21ac05d884883cb182c34780b10c3204e650d89db121a02ee1bb8f0c8163147c24f891306ee13648a0407f83c2045c34f86a30c1625f402186930a2a143c283853913f623141bb851f00fe240c0a781ab019e02c44fe84d9065a27dc27480950272132c08e89f307e60634855844a81631a7c34986950a1e141c29c84f50996168402e85610b7a3dc434189f70c6e467203fc97d00860ddc08b88c503c227ec1c086a30d26064c0f280b100fe02ea058c6930d460ddc0f2850713fa136419689f70162) (ReplayFast.packedGroup 6 0x3044ad44cd9b32153219bc3e9029e11447ab837507660c3c24d89cd07020acc19b82a51b2d126e326849a87d312e428f84511eae0dd427384b707d221b42a688e3235a1e8c4e6813912b50fa625c84511eae12dc43688e31a5a27341f4864d1dfa285c6c0895a897311447ab8a2889373f0409a849b1cfa2fcc34244b788ea115e2ba8456863b1a5c2a689c906820c72243c6970766121682d8a1e88af26bc7ab845181b626921f4c3750766440c3268fc11dfa1e8c08e83e111c615341a08a290a3e443c807895a87bf0dec4e643ab8a4614da06dc0db135509260c186f4832b02d47f3418d816a047412341838a5e3f420bec42d10bd036e06d84870ac6060c0be846908ea0eac1ca818d06f6065431b802706f61eac37a878f01ca298425c89d71f5e09244ed845b13a506361d5848307be06344d943df88ea19846e1814b108211bc4dd84d109fa0eb622f89c287570eac47c418da31e43440c643ab86f6049c23a84691212207405a8247067f11bc482417d8ac6036c24381830b1a1ad41ca8485067e05f44e4433f8b1627220c6c4f52322054c33483df0661060e2b1848701b6060c2bd846908ea11bc22b8395067e054c8c780271ece18dc2d583ab06ea063408e8e7d00c60eb44308ceb10b10eb6013866902a60ecc15183ad065e0bd46c143ab8a4620bc4a8894b016a38c46ed8450867f060c06d84870ac615ec1d9845708d211bc23a852309060eac25b83750b620fa434286371fb60cfc27d43e9872a120c2e083e9067e21244e982a307ae363a19fc395067e0b048628da8896f060c06d84870ac615ec22b847508d212dc417893712a20dd416044b789ea4644234846f08ea148c2e58ed71dfa198c31b864b06ea1a4425b84cd09f721244e98b691bb638c2266c4fb073a258c30584cc896f275c27d839d0ac2258c30585fd0c51115e234846f08ea115c8c780271ece18dc2d588e712122074676890488af11a42918799096e082c484881d0a8e0dd41518456896f11a4237852311ce242440e890506ea3bf45b484d107ae12da2d8c469132d13ee6e184fb0e0626b443045739272276442589d50ae62da22d0c6670cc613222cccfdb22020fa22c6c6b51221162e53089e08b0f02d4123437d8546248a06dc487090615ec1be814f03623c1c28481a508be11bc23a818102ee3f3406d437d829e06c47838509034a36dc237847509ea097c8c88fb700a6239477e830107b604c41be457d93521ad44d7457b8ac615d635a89a88ae70a8c37185668ac7060c4d74533942e1ad45094487890e11d40c18533114a11bc23a8563231e11a427686690d0e1a2c31b85ab102623444658ced110d158e23784690ac623441ba8523102622dc44380b507260cfc151828c8acf01ac831453389da14cc3348f510acd14ce23785670c6e11a477e83750a65159e24787a10dfe3d1a123c2470311158e2348efd0c6e234440988cb016a13441eb8fe50aa3117c46b4141937e2544430834b028114ce091853313ae154405a81890df21bcc3cd8b8d12620d4c0a04551908a4474411454f86ea3d1455445338246148c7728532890f060c2a786b50306153c1ba848711be19a409184d51d7618dc7418a091e863bf44ab454f8a9e0ecc4718a2913ca0dd433486cd1d9218dc8878efd1e86256a2a7c30f0a9e121e35a84868a9f3cf4471454d93ca0c2635a89e082fb0c240ca415180c20cc203cc15100f205f22a5c7870811102e2d5840a80c3132c74b80608a8f239c19f88fe8a6f3ae45c6453389aa31fa289cd131d1d143e1d9916089f7370c7538cf089f3117450d44c3816a2b0a0c1c183135512fe2aa85c3225512f633883a5150112de31b86e10df112062b481d08307060c3fd83ef80863ef433286251a7d053600b814d1eed0f6e25f8d008307468c0c1429d80863ef427686250f15060e1d9848307b603a40e58183027a010c1648fbd0712186414e8193234e038c4588127113a320a14ec3b301d2072c14e91870a650a7607483b30396144c27c418387b6060c14e850d0c6e3b1c451429d8766130c0c1c3750cca3b241d983db01d2072c24083ef053a060c45b833f110d060e074808f03062f8a14ec3b307b603a40e584810cca3b241f78efd0b9618dc34584fb096e12f425f838305fe01ec098900d0c2e018c7de86290a2a17c430281a5019e143c14e80b511a1143e46491b5119d12fe1e38cf2897b172c10582c51a02340c1c182ff04aa3344098856b0b1e3dd2240d1870a1d0fbe1ba86651d921b3431b8efd09790f6e1ed84bf090604f416483890766064c0e291a70902225409383ee897f0f6c16484bf074a14ce1d981c510ea144e241813d024632a41e38ca6897f0f6c25f45118f761bdc55444bf892a12fc27cc49507660e0427c88b1066e22da27cc483027a330409388b0897f048c3328ec9204212fc31b8eba87b70f6c1ba84f90a1a18dc36688a289f30ecc261c19309850f6e1ed84f90a1f143431b84fb86ea13ea286c6850b72170475b8ef11f1913ee366887489f30ecc261c3a71ec90f6e26183a507b513362648628898712fc31b864b0c8a199476490210a4611ec76d8fbd0d1e121c7ef881308c6235c2368eed22ce234225fc6651d923bf445184bd9e7a24dc7a189d2890f121c46f440d881a44a225dd073027506563d581950ff1))) (q (ReplayFast.packedGroup 6 0x1c0c37b846906ea0a8c07c8b6906aa254203ac19301d2117c07190bf08d201d41e18c9080eb42c40c982a301f20d0c03a40f981d20a3467380b5217e11644cb405d803a0734478805d078a04fc07c88a309de053c0d884691bbe05e44cb818d132503e629182a302462fb4237899280bb148c02e84ef029e06c478385091ed206941c480cf01f20dd415184d3079219e40bc811d1d7503e63b687710dee1b9407c806321ba05da02ec2b1130a055c33883a51d3e3a548c3851508de06ac02e85430a150ac679e88a2839b24541ba82a3003a148c26982b111c611a4237845f142e283450e80b50b0e0f5c08e81cd0f090ac6151801d0a46048c5f6846f141907360318176803b00744d2414d803a053423a8867003a07340a6837b08d21104508429b89263c1a0e6c1cd05460d341bd82c5003a02441d9865507020a6c31c8da685370ecc1628381003a243c00e8091058a19541bd81b10802343a0e6c2a3069a0dec00e8091134a134c29181270c720bbc81682b1039a0b1409e865505a50a5e7ca8d4e8523138c2939047018a0494692421f8b2a18420f9c02303e50786216821e837703f466c41a785f23a420cfc5231ac1053685282a2826713a409940918cea024208cc55d0e1503de052846a81a719d487e401d803a38da068c52709c60a6c14a809f1f31007615186b3003a03440d88915037621b4234811908be285c1dc83c5143a02d406980f68233007406881b1122a06ec436846908be285c6708a1c814302847cc40d185461acc1d98ccd003a0dd4471852709c60a8c0da886d08d211bc22f8a17141a034429283d51f362fb200ec52709c60ecc234846f003a04640d8813522da0d047aa83a6823311a415183b3199a05344c289970a4a228c2708119023a0b9208cc3b3003a138c2348ccd029a149c23783af1cd23dbc08c864700260dc4161830482330a8c271846908be11bc0d383b3003a33340a68985132e0d0c29383af0a6a11f40f0916d068204641c4819f0d423bc414891290b36090409f41198766333400e8341033a138c234846f0a4e3dbc0098e690c8e34940f0814d075e04620d3c4751075046629a847d2002145c7828e5f0bc22e4414b8382803b11d4237845f08d2010c00e81b10232069c47890b1217e0b3c0cc837b0e0e26ec4e189bf0f262ba2167c2a300ea197c8098dc30296283c26e8a0080eb23fc03a89d6834f2074424886110ca216485890bf0296069c574411988de117c27184690a4e14d423e8ab920fa185c1fd800f002a3e8c08c90ae803b11d423784e308d2149c1518675076633340a68495070236fc453801d066e0b3c0928f951f32301463080b501e223441ab8a00859f1cdc6928e1318c20b3c05a89be866f0cdc45b401d9026212400e88408683138c29381e1030d0c7608e8aa885cb3374773429185220f2207dc06901f50a461488772857b21ac50a8ce114350a8e04889aa829b055c33883a51d2a46ac28a8af90355050622f8a1a82733c1480140c18c06030206dc66502721934321831c8123036c04884570a6a13b40a089a508fa04dc237845f1dbe0a8c33481531ece10341989191029a37f2151c45f08de04dc23a8469068223c41ca82e510760a8c1bd89bf1366270c15e89ba85470e5415182c100e90a8e4eb8951137e0a8c38442e588be11d427683b30b960b9407190bf19360f1c64a4341826e12541b484ed06a60d2c237813708ea11a41a0837d0ae625fc1c8870886d304dc23a84ed068220f21a9c34b08be04dc23a8469222e0f7c41e8999202633844ee434b826e13b447983418086467a18ec665008640020a0c4ed076633340a0831d235a0d0218ec1410766333448789df06ea11a450882c108f105061ba83b3199a288c1a9834b076613b479c8507199a05042348a1108be0e347de860b0c26185c770846f063a227a1a9c4ed076633347978a2286970ecc666890e8683243c1ca846f11ba255450381451e920d4c6e641bb8a4e06ea18ecf49224a1c1c4dc8fc513810a5e14c82ff052d050628c85250a8a3d2c508413989ce192488941378c9a04da099c13307cd04de781849a8183078c14b40a39dc23bf2048c0c101220ecc25481b11b6e0ea40514091896e03042288091026e11a48c787a3092a20ec09c838f12fa04fc451812106960f242a7876f0a4a1bcc0a0413991c6285c4ad89cd0a4a04e209bc52709da11a4237845f063a0d0409b8368863b117c436837506390c263af8f3e826f19341848136868311bc23483b306ea238c4f28a17141a051c03484df235e0e048be431d88d22184292846f10b2204c424831d068219347348efd023a403c41740918a4e13b43328ea50122010c797864320010da64c2897d11461984298899d09ee264a19bc9b313ae38fc1bd8121069602d4401431d8a62204c424884110ca216433084f68613025434240d1942e283450e8525016a01a426f878481830cdc35a80db096e0cdc24384e70d2e0ecc1ba80d106120e04434854d235a27240608956861303443d1830881a30dd434b83b3061e03441d4831d070227241528cde863b0da4068c375061e0e4c434831d0c9a237c1a08efd12ae019c151838b0792137c3b68a090dee0f84068431d863a237a1b4c14f09350cde25b83b308a2139c7ab837509720fa419b84cd070215344368369235a) (q (ReplayFast.packedGroup 6 0x15c66da8e75193d15ae2b88c0e83e715ac2c981f317a508ae2be8cda845336840f98c04844f089c69c8bef046634ba113c22b044e08a4605422b9b4208ac6024201840608042aa800f03d1160e01b81fb00ae423c8c841ad8cca3ef43428e650b5206b22becc2719a615ae2c9856b0b5e40ec84344559d96399422a84768af7080410180151c2915d689386aa884713142114573a32208220f9c56b04563dcc0f942c788ee022c02c82c68ae32ff473a8bd88ac715f44c541e788fa079a2aec2070a723a7c35684b51f511016202845d229d153e1eb84848a9b00f458b80c9018a357c12a809b0bae2a44649454789c60e1a2a1c85510d61acc43645378c2e184c30c83d301463bf41e6804301b60f94086833704cd14ce0e28cf28a5f3bd42e74515a21e282209fc13f18a5143e6c3821d1af9132e30b86131de23cb41298e5f1e3e006405381d90576145c77785290ca90e561c9867d072905b60b9816d0995142e0868ae2896f185c30c86130a721a143c584b71dc2036c257826700860cde236852b066d14063218ea0866f02a419b43e5a22e0f9214cd13f1ece070a0adc6170c3214e42f482d5079a0f4c71586a50d4606e41298e5f1e3e005400c80a703b2076c0ad83fb05763b6c777847f0caa0a6428b44b38c2e12cc01e8209002a005c80280bd030a12c424d44ff893a076c24d44bb827617a425d444784860f3422383d289fb13f410682191a7113f668a82251aa913ee12a824c89ef16fc34244dd9a16336c5b58c8688af17a4127825286cf115c1eb8366899b36b464e8b6b1aa512e663680ed19390d061a08c86896f3b8483344b385023a62254c67d1bd90ef61de8854893b346c73d449b8c32185c30985391db63c14778847f23410f0e5d0825d168100065cf825d00010d861d7839507260f1c33e894286bb0f0c643428d851a09120b0c20b058a0be41b0835d1af605841888c01046a351a24ac0371515124e4038330891710b40e98d84875716541d544878a6627ba1d5c4290baa298c21c8255050236146af856f0bee1f543ee8e0f0e4239d410d8c93080a30021d3c3ab128907f634a8ef1208607f41d3447992261ac448a4071803e01c2235c5a91fe5021e05290b480ab0154043816d07a50a6e0d8829a88af443c4f344518afe093c102800f002e44ec0f4818504a600142f5851706970024537421f98da36c46048daf193a09d410b8500805b0d2c5e98c0d181e10346048bf70baa15bc10f87e1005911066ad8d53091232d220ecbd3181a10b4604434b81e231cc638834b188510062008bd301da2f6214cc4910995099e14c8266881b45cc5e9440181de03c460943e981e2303a1f3c68b096616a21f0c6851f7a19943498d1087bf022c04784f51bb108c611882171aa90f5610a8c04879f08b46a641c9834207221d5c3ab12b10f265fe8c0f17ee0a9c399872f08a6383c8aa43c59c4a43621e1c0ef17c90ef643586b710d10ee66d78c9d013235b21d7c3af181608b46d043af846208bc60243ab8d6e255a1d2cbfd181a02645ec4395980a32646d181e51acd0e4e6b78c0b1b66079464f4391842a34ba1c7c22118090e362b88429087217dc7f08d8487173a2c6a8426f97de09bc606437d8b2216546aa43699aa61f943878731054e0f1c6a642a9807e0d3460487e50e1e1cc415383c718090a562f9871a83470df4651402384aa04ec13c809f00462c0457f8d3b1a6e17542b785f70faa1f746ff873921b20aa47458d151916068c69a402384aa04ec13c809f00462ffc38687170e1e37fc3ee873121b20aa4745836916a22e7c5d08d571b56068e85a81a3052901ce201807286f716546198aae869717541a543759a2a351c1378d5686d332746518ca10aee28ea01dc3691a4634dc6978c8b01de009415480490e661b3c03781611962334c01d810d01890da612a836906ea0434643837d19e50da60118daf1b3e361464e8571078e0da21bac13b04aa1f9438a86d10046027c1ba804906f601bc1be8d7d02c236f465c437d8fca1c3c39882a886f709540778d8912f2362a1bac255194625e4650436981de3d621abcd7d1b16360c34d83bd13190d3602b823906990d563bd8f3686a70a3c08580c883a7104c7094003968e000c0e94073804a15a4039903514bd0d36019810b14650d2e86c90df043d0aa607782a8851737fc14543438b063e7a028c59700a207d214dc14f05350d0641988ec866f033412942f3920a0f5c48742ef85de285a14ac29515a6397c35f42ef87362422172c0b309fd0b4e17f82fd09390b3e00e852513dd0ac617990d2854713bc0a78f4c851b00cc70e426d84aa0e12030c81f00c107362168dac814311f405041c182a619a47eb90d104da3d9a0d5d04d184d06961a388f48327064c412806d1099064e034806712750636091858682f306dc1e74177837a0ffa0a6c1db097d04fe60080eb192503e62ec804b01e716540fa90df0c1d02468348c6e803b0074048850e80eb148c2928a1080bb048c1d5401d85461acc23a883b00ba00744d78075078a117c4ce846919c2265a03ac2a3071a148c03a8671032603a4269814d0766117c07190bf03321c0c38386f70b6e1b94678896301f2082c64281c109de03cc2348c91137e283c33e867903b2325c2458c89182e107430e40f981d2117c85f838d0332) (ReplayFast.packedGroup 6 0x1a5c2658d8b0baa03ca003c0590b9a000413c823b0416001c000805904f208ec20085cd0b7615fc31284770f3e305c8a884231fa5001e6c48c010c4a11dc6c5844303f1000602c8033017e08ec00583d302120f3410a80590416007401980bf0476002c00083d3021201c421d86290d0a162410e83cd000e08bc12a83c3008a40140e1809d04d63f0a05fc0590002172c11f403380b22b5c000c00b03ea0d6c0fa8059018608fc000828118390006005805903ea0074061823f041601c40008255017e111c0034001887600cc4b181bb200a08bc04e800107863e2c1e686290d461f7a061c0330016007402c820b047604ec1e983cd013e03dc81780c304aa189401f820f008a0a9c0e1873302de1c446638bff1916393c69e420f9b12348c6c585d5071907d602c824303ea11b41ae820f043b027c1409004841f07d402c86250b861f7c60b83a883eb007402c820b03ea090458b820f01d211cc0808e13043a0ab41c987330e5e114c70787d30749083e58b803d0192031412a809b041d07d600583d3021a07d210cc4d71a0907d602c835d007a1734062809b0c4a11dc212903f0fbd073660b86a6814f145c0538dce80e3032458b905504aa001a005c059041607d41338279039a03a423991610cea172c314846d1c26002c087810519e607440388db3194212046d7407184ea1372005c0e9003a087410c800b020e130412a82af0e661f3470086cf081a01c482284171b5a164c2b285ae882f446c685440d981630242c980938ad216ba005c219003a002c26682af00561ccc39886cf0daa024c03884031b6644b464f40939816024c5ec400b881a09d405c8db3001636ba10ccc6f18e22f4c10c8c6c880f390420343df9c820f7a203c3df081a09d486c8db887bf2f4c86c8c72839b07d413c826700b2082c1af86290bd20dec07081cd1dfa18dc2c48ef50d163f0c27381cb19e607441c880ed190d0e4600e885110163f7c43341cd8c52099c070860b003a0734233845907220ef40e880ed193e326433e89f913d2101c4f841d198de31c460990690aca07421c8cd891afa361c64985650cfa07420e6c279003a42141c881cd09720f5407680b5193e326433e89ec87ab31bc609906909010736427885315ce19f46d981cd18dd0e466c48d7d1b0e314c2548d8486f70d7c1e742ab803a214441f880b1a5a210a0fcc5d506f507d60fa835f02160f3a0fac01d00b2082c1af83ab055609541408391000e02ae829914e800f08bc15387330e5e114c70780ab1cda328464f81f90b26001c0fa40ab9ade02ac6474391807a00741c8820f01363514062842906aa012c15387330e62114c3e187d303ea1e046d943559b12357c6c38d850aca175c1aa420f807a0e441078d891926357c6c383d50aca39b42eb86c0841f083c1c943d59b1215342c98d8685570d7c1d5803d00b203240618467002a0f3c1558088879f090c02c43ab847e01621d4c6a708423c121c8cc01181a2ff415387330e5e1cc42298e0f0f860e940fc809b000e03140fa84290f010d7e02c85cb22c10d7611e805886af0d74679426f84de300217bc40321f23cda155c563222e4582077c0ef213108be6c48d471b0e35f464985650b1508865ae8b5b072108766c48c011b0e361410cc565080600941af4215a0a64692107ce250fa50786074801d07a60f340d98389055a1cd43da88e710561ae20d1c1130509016602c89208047095421483d3079a09e401f843b08b2008c8d28d3d034636c2018c0310432085c605405980b20784107810f19b5083e0f08d47079e2fda0f0c20f00b2078410a810f1a01083608783d283c3043c6794059841a01640f08bf7006e2c9c5928d471aae35341178d550afe29644c88255058a087433a85c9011e0f7c09b867f1dea41ec6ad85d30ada17d43ec87ef1c661904316844105ee352a10ec20d00b207845fb8d4d1a8e08bc6aa9161164a2c9c2bf803700aa0f4c20d808f02e60bea0f0c059079e351a02cc20d00b20784107821d0432085401b83d317022e0c6d089910b92023c1ef813702de19fc4d2907b1982369c2448d9e843b2d6c5ae820f006e0f4c6be821d1b0e26442e4808f07be04dc0b7867f134a41ec5c341e180b2083410782210756086410a8da104ce00dc02a857f14b2264412a8005003a0f341e98c611b462e0407b8c9901da011415581c30e6605cc70082fb07fa105c0f08d9e84430164107820d0442086410a8da1006e0154531857f06d600141e683d3170201140e1817308360bea02cc20d003a016410783d506ae086410a8da1006e1724045805318c23264076885486af099c107850f16b62d7401b857f0b920f7c33486651dea17a41d4835687ab0164106820f07aa086410a8da106d61724047859b89ea3d4c2b143d58a1e2d6c5ae80370b920f7c332856280b3083410783d5043208546d080370afe29644c8841b000a023c0458f5d00b22e040b68d0087ab083c1d5c50f16b62d7401b857f0836023c0458f5d00b20e460b68cf2844336246be8037043a361c2cd8625083603141d58d8a841f083c10b83d4841f300410d8d7c841b08346a38d1504423532106c20d0722348a106c20f041a35f2038c04b00e116a66218c6104362f4a175cd3f05d5166e20d915e8b2f168c22b458d8d1613c4047458b8cfa307a2bec04d01e5)))) (q (q (ReplayFast.packedGroup 6 0x18a412a8022807718a4105813b04f2027c01f803b019100be314800104f20164073899f00be001c225825508ce02141e98669227e070c27a802f00470274011820e805f01840178b5a810b04ec5d5907280b3000402c85a3017e158c29c86190c2602bc239846d010a1274054809909fe076c2578ef1030e39740538eef09220cda04cc099015e02fc13c810b0489021604c80af08da11cc07480590ac6184c05f820b0002168c00e813b04ce08d401e8e131b2602f41c9839522c2028c77e902304aa021415787330e5e1f3470785b508060ee205ecc01192635f46c28d870cfa0d22057c0590ac6186400085a3003a02f485b80af17b6030e0948208817b01642b18619017e00042d1801d0276099c11a803d1b2602bc5ed8209002a001c22580bd03b2119c21a843b1de2061c24d84b1033a0d5c1de9117055502fe04c800100b2168c00e90970ac6186474782050406165c0078015002e2f6c09d8267015e11cc236810d019602fc0f184b706c214cc0968174817f168c10280150c32184c2138017212e080c5ed81850ce2003c0f585611de2126c15c84b10c6a14aa057c1c7068102ae6c284031b0d02663128059803a0004314859f00b209e411b857f01160264239846d0ba2074c0d180a501ce267c007913b0f46121c1b38ae7083a08b46c240a5846e167c2bf85d1063626440878d211d9e0c0c0134099800209e411b8857003a01c4016885480e308dc20d80371b9501660008629007e0d34038809f00b211b40808b170ac602641058c1720fa4034065803b84aa00ec04ec34d18020aa45f740998ac601c404f86290002447c4cf405980e2027c0008629069a087402c8099013a447c81e409d800218a404c8071043a0d342e185cb00b2081c60b818720fa2c7435384b5098a3c1480685ed089637241de843b1ba60d5a04cc059000218a41a688570f2a0ef41ab81c717b6267a045c59f1de241f44cf40598c520d9431480710002007404580590896039a02cc467050a016442a408b843a0d34600826f17de0e3c1544071800218a41a6859f003a04ec11b803d14c615fc89d82551052094403880e908e6043408085d10226068c28a808b118a01b4042408b9b8e13d47dc86c8810b300439283a480e318a4000813b046e15fc2b1859f1de20ea483e844b0fcd01660358514809b3d9c2c640478aaa155c7028204806700dc02b849509e6022a006d08f0d15002e7b38d130411001e0078bc880030164105801d0002355c6a3800b0cea00340198d55048608fc0238267188603dc13a8c8d000e3922023c23f04860f4c105804c801b002c33a80011aae351c00e80590416011c13c8c4304ea00cc6aa80071c92323466d800d0715001e2b28006808f011c01980011aae007402c820b021602141d54047879e00ce00585cb00b1002e0008d571a8e007402c820b0016011c1338279188609d40198d550aca01c46a680f70cfa323472480078e661cc43e687c30b6a16bc1fe80070f0101c60008059008e090c019cd571a8e310c13a8279003a082c11d8bf701e20abc39887c3006610b400384131aa50136084821d00e2026c22340478002355c00e80590416011c026810b047e021610e80ab00e3351c6a1825d191a1c8c04c404d8002351c02c820b047634541ba803f06d1011e02c824300022fdc0058059047a0f4c0868059007a00046ab8d47003a082c10e8d4304ba0794646809b018a10a401f86251aa635642b78e2f1475002e0008d471aae007402c837b0016099c13c8c43047635543148d4d01c219f464680ed10a611cc236800713d9002e1bd80011aae351c00e805906be355408583ab001635346a1867d04ba258c0ec8cdb136a072c7ff8cb505c60b2c6ad81a71a95002e58b846d0439001e214842d1c26354a000c0070016083402c8001048500ce2fc85490bf50006005800104f201641e98007003a082c08380e908da18940e9803307be087c20382ad0e621b540238bd9078a328a023c02b1c9e41d42168db8806736246298c931b0a362c245856f178a175414a400780160164003800104f2099c019803704761a142c483d305320f341f286290bd214bc1d881af02520222019c05915ae001e003800104ce01643148071000e011c21480010c52002c02c820b009a0744019883a809b099c1058d891afa361c64985930cfa159402685af0f9237fc6f1830f062235ec6e780191e3e266c15d40478002099c003862900b2011c038c0e10485011e003800104f2002c02c820b0486421402381d100e202d4019c0ed0166327c6508c990b2619f42b2803280e30f341e980450f3e070c0428df28097327c6508c99193a19f40be4047841636246be8d8718a636142c9867d0aca10b40ee80338b5e1f2c3e185fa805b100409f400780160f341e98007234a11640008267000e0294005827900b20f4c1e681a101ba011c8d284431966033c2e683890476384c02580330c4a00b2019c835107220dc40b852509b200ca025c5cd04f2384c11d820b1b1230046298d850916007c2b786251b1616542ea804b015e02cc4b185f713361f546ff86bb0aa6396c31582b5061e0afc6bd404b90be217440d84d90a3e00ce1348eec800f0164005800104f208ec0038033080220ea019c2790afe08ec133820b16ba2d6c6c48c0118a6324c02580eb0f3e) (q (ReplayFast.packedGroup 6 0x59c11b84731c2602f415787330e5e1f343678e0f010a15ac04b80990ad2100c52f9131194502666d88a491ad9025e2b88d6e805300a481c409380921282045c0fd229d02260b681c2806300c4043c6230001013e69c87e51b59012e61c87e518d900ee6b7825b18dd00c600080310bc6012c1268283009e000401885e3049a0a0c313803b1241013e11f857900b1012e00080310bc6012c2c282831d6201bc018800100960a0c2c285e3009e021c03780010062178c02582830b0a013c0458609087a445410589630f3e090c07b80b30111022e027806f0062000402582830b0a178c00d80879dea090c01b808703d9022662183d518d9013e018800100960a0c2c2804e810f0f9c051404b80de08fc0254071802a402a025c00100961814037843d08ce11b401d86010062178c06f882f1dea34fc04789470059012e037823f00de00ec0188001050a037c33a804b04aa0a2403890cd010e043c1158d0a810f01bc01d8887000200c4144825501be19d404380df0cea078414240718002012c018828904aa01bc01d80df0cea0a141d9882f012e00ec0438071011203c41e28c4281132fbc5fb81f31815021e01d8d471a4607cc6c3404b80de00ec06f80010062178c025404f83d20044722403f9a7e00e62e78088806301bc01f80010062021c027809907a60f340878039011616847e1408b808a070a01cc031007e0004027808700de026477e83b30cea258c13d8afd0c9a022c04984370071024e17c820b012602746a38d871afa361465c85930ad21d740b0409d84b6027c6a18d731ace02746b2409398a631cc6218c610126317c04ec28b0f91026601b858503d20f4c08780978b420baa018c04f15ae01bc0188920801b00dc0064087807e013c2b181130359017e0ec8042806300c46a3803100bd01c61f48c72809f4584027820d00e102166398c491cea304a038c06f0486013c0378473007e11b4709800101d229cc4908f5b0062029402fc23117ed013e000803f22c21f7c34b80a700be189c038820b07a60f3404380cf010a46944b184591076013c04e40879076026404380ed193e328c647809704b60842043cc73188631240438c128133351c6af8d8b1926021e2ec857c80e300dc2c281e90c0a17f404281871e0a01c4353840f058d017e05391610fbe1a5c1d9806f0132021c02f883b01e22ff412d83c88133026441d40a7800200fc0458001007e29cc3138242814b351c6008d87015607c2028cc1918da122463a404f807e00dc000858503da0b144b1916100c60ecc842809f0f921f3c6ff875b0f6a013c12d80b71ade359c33e8a14809f29c46398c4314da03d46378c61197a014413b86e520d2047c02783170d72136c256409f8126096c6b98d6d1ade359c1be85691cfd024e6398c6d18de0df48348092813b314c6c38d7d0cfa077204cc0311eb62fdc0788d46811710f41a9408798e6310c62480f917a5017e02f8d46810b161430285fd1e0a01c4353844f1de20fe423b403d807a0a3c04d8f90807f00fc037823e80e33c14235406f8c4e000202fcd5f1b1603e460040599e0a073201fc03f1241012e30480498b0245a201fc0010c4e00ee27e8d471ad6361a011c0ff0045000e15387330e5e1c447078002805f06ac679402b8b3e169468980258b9e0a32011c05b03423eea00fc3af1b0e35f41198c008003000402c8023003e009413382792146165c23984631e3e38840ed849b02b612bc29b402580b20cb400fc0010046168c02c802f007e0f4c1e6805f04ce428c2f48f1f03b6007c22c8e210ac20f9423f84ca803f00bc01f800100b2008c1e6805f04ce3c7c0ed803b0b46007c1f68d270822117423e8e211e5a1a9468b401f80020164011802f007e0f3402f82671e3e095411a803b07a60854016820b003a02f415787310daa007c5e98bd9181210740159074803f007401f820b005e000411a803b00b20f3401183d3042a017c01682671e3e095405e82af0e661b3c2d180c3003e0f4c89f82990386057403780490096304a00fc025003e31b202fc05907a6017c01d82991c561f7a02fc02f043a00ec02c8001007e0f3401183d3042a08d410585a3003a0824003844b04aa0764214846708b210d421c843b00be0e8c02184b280bf017c1c9861f0ba61f7c33a807105ee32740778d6c80e330341d28c090ade37c202fc355180100fe00080230b4600fc22b8266807f00ec00080230b460814225843b08b2001c00b8015040600bc0fd803d00b20f4c715913f0532187c0c2855703d6001406f85e5075e2d6a01dc02f000208dc011805907a60f344c3919707420e7c194832703861f7c73e8fcb1e6500be25d802380b20004314859f004608dc2bf803b005e118c239846d014a1744866803f04ce044405481b3000208dc2bf859f049e0f34073899f001e005c194913b03d206141298ea3000a17ac2958d7708a21e7201fca630a160daa01dc23710ad00be0008629004601c42bf823700b200bc045821d005a15fc11b859f07a6039c4cf805f227e070c01d85d1004e3f2c73e403b8b921e7a017c0230c52000411b826714c60dac002857f0b3e20a402c83d3079a039c4cf805f089644fc194832102a2119c0e184f50ba1008e02c8279065a04ec02c8001005e0f4c1e680230342021a011c279027629a4105803b04f2) (ReplayFast.packedGroup 6 0x1664d2807502461b3433c8f4e80ab00742348371070609544ff82cf13de1a4405a8b690dea1be437d87870dca1e34237845f00aa016407d841f22f216b4222843107b2183202fc01d1189016e00e89fc80b300744f94057803a240a02ac9eb141a1acc505402f8caa22c43a7802f024e3312027c8cb11ae21d44b190f3123a22dc37a86711f41013647c8ff70051012e0a28032809326941b881b710da098c40e4047836e26940238655027a01fc4dd404782460dc41bf89630166062437a80e51cae241201bc147006d00f64fb89eb13e60a7c4f7403b8d220dba01bc4d5024605940c4403389aa46a4091816480630074426402f9fee22c419e88b6805705740598c25056232a2014c1450a46048c772812a8047197c18f401f85720cba001c1b1000500362908cf8800713bc7db40018062007c0008003004600a40068105080a00aa006ce2d0b4a016c0738a35212e00dc0068f9304a2006c1038105006500a67168a3500b60f4c0818b5f007616942d3855514e600dc52a84951f26372c02a8173044200141a58672804700c400f800300b6039c027400b8a3a389a001c031003e000400182351bce059c045845920a9000e0058031003e016c0008029007a00bc6f381671f76410400d861908ba11648d58343041215542ad90590c12008c12a820b003a334c6718cf31a1a34242bb8002805f00f40148031003e016c023802f1f75011e014801f0056000201ec029003e00046f3810102cd00be89f903c8053007c0008029051e026c0809004805300042c2800b0062007c02d8029008e0ef400d802f030e188c0d0805903fa156c01e404780520004018801f0b0a002c02d83d3079a469422c87df1c5608242ad85a50c12017c8014029806200042c2800b003e016c023801b010e11b401486090ab6177c01ed07d041100a62c285fd03b23c140219002801700c400f805b0b9600a411a800b009a13c401e80fd051900f60008031003e00a411a802b9bce059a014c04b0b96007c00082450052021c024803d005500a600f8101005101368d685728057172c0148efd0c6e00c400f805b0016012c0e4802b00990126463856280530004018801f0b96091403880490096082c02d80e9010e11b4239810707da0f6c014805700de1824273855b235a0822038c283128d01be02480570c12156c0498367090d015e02485cb03b20f84042404d805e0e42025c5cb0062007c02d83d300160f340d081c3008f007c08383d280770f3407b83d30046059a015c68509ce19347a084f7041100a60258d84803f00ec8b08031005200ac74785a500ae039c2f3801f009900ee018802900563a3c2d185e7003e43b43ef8e8f0b4a015c073800b0b1900ae0159161005600c40148239010e08d400f83cd07a61f7c0228539040e38ac89585a70b4a0222015c0290062007c00082350472015c01d816700563964012403b80ae08e400585e3007601c4129402d8aaa020a014c001003e00b441d862700522482016c01f00620004016808700de1f7c8b090ed0c4e10f4122828f008e031c725406f800200b4043801f0062172c21e8245051e011c063855b0bc21154104402d805a007c41d405983fa04e2023c585051e182201dc04907b900a60168a73044d00967e18024803f0004014801f14e601bc08582271241007e043802900620004236803b003e011c0b38d1b0af5011e2c282010c12177c83e401f810e00a4018803b0aba081c00085390c4e118c23980590c0617f478286a71de2007c0b38e2904a60ed40ff8011008e0e9c113808d09d205c48368042808f021c00080310052189c23684730bfa00ec3018f05003e059c12980111fd21a9c7788e2903fe14e42ae8463040e0ed41938e5d0b4e163c12a805901d219d41f081e7211e0c14113811d017a011c1e382291a5d011e4a0893d12760b7c49f401f80620004014862700b224848b08583003d00ee00080310052189c2368059007601cc0b385e3008e1822041c55b0c1101ce000858503d200dc00f82848077016401480310002181400d8285090e1684764851500de34fc00f868b1a42157c273854f0076361202cc02900020f4c313810f009f007c490403b9b5a089469b40298076042c0008087005200ec056806f048a11b4239901f021a0f4c027820b01d216141f680bd07b60ab439787b30036182434b85d300b234346438d0b00e62f9202ccdb1217636b2027c5850be23bf432686090c6e156c04984870a2a10cc242403b8052258c04380310002016401d8235204e178c23686090092006c68d84be80770004043802912c6082c074846d0c4e11cc1228e130b0a1b1405e803b0096025c33e83c7066a013a02cc3d3021e0ecc4b1820b01d211b43138473048a384c2c280bd0c12178c01d82ad0e661f34025804f20d219f43e0404f8ad216d42d784030b22303a025c09918d900a6043820b01d200c400082550c0617f43028059046a08e4041855f0216043c1e983db0052021478286a71de2163c4f789eb00520f640258733055e33ca025c7110f9a012c02790870b5e19f469740858c0a006c24385a11dba0d9a014cc6d1a6e36b40148d8480b300042fe8603010e00c4042828f048a01642e587de810b181412a820b01d2189c23982451c260a0c05e8085078e025e6d28c611492359a042c20b01d2))) (q (q (ReplayFast.packedGroup 6 0x11c00684ed08ea204c42081c1024e01244244077801a11bc03b407f800606fc006883a808f11a4006805500060dfc01591af134a11ec237807707ae11d422f852510ca258c1728691008d01de23a885880ab0034234847510c10036074846f00560dc403b80b500fe015471b845f134a0f5c0c6800d19c20b047f38085136236dc455400d86e201dc03f80551c6e26940c683d709a2117c05a80e908de00f42c3811d024e021443888f702ea018c00640859c6e00ac001846906fe1664769405580fe01dc05a80e908de00ac00184ed08d20dc40de805519c20b045b486fb0dca021404389a50a4e46bc14b829108be22cc8d685471102088c2b3408796d21be43cd84ed062a18dc77f845f1165021602a807706e22da437c86f319c201fc015818d028a269477d91af02420eb202ac003037a00f443a8003079606f403f8077016a03a4237803d005613b4234837100d206344d291af052e0a4422f8bd517a21a6c5eb86250d1619a402a88f7067623f202ad17f00a901fe03b846f06e201fc670845f131d01fe237803d120901de02b802b00ee38dc4d2804b09a211a403f845f141e23440cd8db713ad01fe234803d121101de0018469037a2344015805700ee269422f91af007a11a45078909078226fa03bc003037a11a4468804b807a11a41b880690096242202bc46f08d22802024cb8d06121e5a01ec003006306dc56c4009923a3a9c6e04003803a27fc1c080090062000c234837108ea01c402b801d10aa0b044e8400380560a6c001803d020a012201bc945068a2742018c00908d20b3c00e802b08ea46bc2378031117222fc40588bb07ae134405a80771dfa18dc7f2803680ef22e445d880b117e13441eb887d00d61e1401bc45f117900c68d78475003a27dc018863706e21b32018c46906e23bf400e8193024601c401885871d7a20941a288428063007401889cf016a00da038c01d13dd002601584ed0cd21a2c34382f5060200240a98f55066208e4289400980560024234866909da1a1c17a86370d1616ac3d1801d0a6a3ce4765918f0a0614140388873117e22ec45c90a7062a01dc3cb88bd01ca1854263815080e31e8c276866906e21a1c31b801d00a71b344fb4009805619a4276868705ea14d40ab83310012118423781b52252140c2a24009805619a4276868706020bd400e84690cd2055c19884ed0d0e18dc34585ab0f4614d4765918f011e0544073844b08be00240c9880f117222ec03b88bc801328c40048a40807b000c01e825e80930a6c151800300a60c0477e88e4807b0c0420d8684805711d401e802b10d500f623a803c808f060c3c48dd4807b00ac436802b00e211a41b8865d10c2149401e88671c6e19bc237845f036e0f2c409885910ca2074270841f07ea0514023884102420d444d3404790c21494298837f12c60324348839b017229d43d2403d805611a443085250a6201c423d8483009211bc42c803d202e42a43cd845f10ca107c25286990f5d00f6234848308de431442c84d310c20dc41bf8963019202e401e881308be0fac0238864809301c401581bd0092204a038c02b08ea150a02cc13d0caa01fa01ec3d70246067c6ed905c805711a41b8803d005619bc71b81b700e20164041c8e1122628ac50a89cb0a4a43d2038c03d005638dc0db866f08d20dc402c807080e7117c4e2407180e602d403888f910ea0d448198069067d01ce46889bf12120bbc270812106a23e02038cce108be270c16e88d680b311a4074803d005638dc1bf80c90a4e0b4c1e581b709c60dc44b180b300b20bbc22f807119c20e6c50e40718a4a243448a80550d221a6c222405992ea0b6c86a86c4805700ac01e805908d228541b88071122633840a04071a29a14241494059807a00ac4d2846900ea0dc403889a511c228544e5812309aa02d40c485870df2282c379879b16ca123c4f1805921fa06dc1cf8ed109d5016609185871416338402c407188f600f4234837f11c228ac50a896321d61a4417486f51416060c02cc45b143500ae1b88059007a00ac4d285b101d201bc14d814f20fe117c0c0406f816a134c237845f00de338479189c280df43f41798fe51219016601e802b0b6201641bf896308d203a4064837108be01bc50e8ce11229016601e802b0b6211bc23481bd07d60dfc4b180e9019202d44d2914d0a32117c02c406f86fe0a6c151913906020bf412b86270b39016623d8c2907ae280c348824921d5011e63186791fc900ae02c80b5134a0dc4015813d008e269479188b0808f02d41b8812303123c8c2c386f913761bcc3cd8359091e24b433b86790b9a330a015c0470056238a023c469134a11ec02c807500561a4423788cb07ae01bc2a8402b807a0dfc4b1846901d2032402c80b5134a0dc409181890df21e6c247867900560dc44d28059016a048c0c486f90f36123c33c80290cee1bcc1ac8587007a06dc02388e70b9a319202cc46906e223442378a0100d2016202ac0b50dea1e240c4908922f100f600e805508d20dc401e8e37036201c44f7403d88de007402a846906e227bc01e80719206338422f89f2807b11a414d800308be033c031803c80ab007402a88c308d227b405a846f13d20ba403489a51186137c23489ed0a4a0dc41c0845f13e210bc3c283012121015600e8055118901be0c1878922f1) (ReplayFast.packedGroup 6 0x4582012c025008a01ec332846d00e202347518093803a27da046c66502460b7c764808b803a27aa03dc025008a14f400e807b20b619343d18efd050a11b424384730a2a002c4e8407b8a7a048c236848705be11cc28a403f8c6e2d52012c01d008a2312008c1d9000e2bbc2e5813114d601ec2ad8667007e009400881ce811300244b140878c062b4a022c04500d902167c3900c8103001c5c8407f800e3c9a011c347004501de293854680eb001c1364073800e38aa037c00307a501b600383cc80b3198c2804057800e0c3202ac007060d014e00383848097001c1c040499d6a0b32017c667023100a60038af2801b001c89f400986f20002003c003135200344d786b50052262c006804900960dfc4b18007005e04dc4d2851b11e22614004883a8097001c0068049006706e41ff83b1228d00a6014800d009100a6014896306fe262a014c00704aa0e0c0d78adf0065001e35a800711461ac44d5837100523bf434285c90a3e26144908e271325012600187de800f18ec003896306fe231402487a313ed01261b882d718d100560918874800f1e8c4d2800706e223c413188a2800f0954334815707060e7c3c8833305ea0bc488c8efd0d0a039c00a80070496189c12b402f805e0ffa019c255006601242e585c914b2457c0b582550f8a3914130401f8cda007a024cd3f0d0a0c045d3403389ea3ee45428174805f0f2c01382f505c100a631b864d0d9a2692006c01d005e0034014402f80ae00363fd800c805732ec6c884891b290036029804b005e003428683a105ea00aa006c04b005e00cc02980030092237c024802f0cca3b2475289a500060dc44ab800d12210126451802f0cca3b2475289a506e20124006805480670e8c7b2400d828a0034036803280ab05fc49b404986e223fc4738147068a0122025c04b00060dc402c805513f2230428687a30c6e1b344fa405580b2014c0258371070601544fe87a300dd015600188c310fa14347a9805505fe1a040e28cae80df3a743dd86f718d2262202ec60b093d016600189fb118a015c0298371006e27440a38ea5009227da029c05900a600bc02e83a10ce21a1434582f51ef9017602985cb005d0166029837f005e258c2e58efd0c8a192c17f8edb22563d9420a86290ab60f2c304843d0f89014e02b88c51d4a3bf431b837100a5015e4fe804b803a012a02ac4bd23562f6c1f98d93216e0302025c6750052262a024c12b1dc631a201ec135007900a61bf8963005e00a402481a912250126014804913c6000c512851f005e0dc47d5814b072e1c0c072919b0dee1ee408e891d10d6020429f8a0a809300a40018a25009600ba014c02f0052012c02482d5228e23c41c4804f89b201361508984809306a426c851f009a012440e404d8a3e26147d587030dee247441d404b86fe0dc453c8de51dee43b468d82f505e20ae42838edb0932269402580ad1585012e12b86011076130c4cb402f86fe258c01788a2808f11b4484402f805e0dc4014846d09b60bb44cb402f86fe258c0178813005e2384023851f09b201263a5891c808f000c46f402f805e20ea01ec529217900be5b08029800626a2006c8cb02fe274a001c00308d20dc422f804f160a013423a800d057a23ba006c00d009e19bc4d2800308ea01340258b0508d20dc40149061009100a68308976801b0134001804b0086013c77b800d08d214d401e84750096013c4d2802f009a000c0218ef7160a117c1b8804711de00a44088ce111a90136025829d0005011e4d28469005e000c1b88047113500be001804b0086013c77b800d08d214d41b88675005e00f671b84e30a4e31f402a402f80863bdc58289a50cea04f401e802f1e76013201ec6750caa04f4069886f0cea048c01e81a51989015623780a1052e0f2c0c385550ab202540af80bb048a0494101906b01ad013e1c0804b801a246400e898a805300a44f1833b12f501264d2806f10810036006826c807b05742418058801b00f4024800d0b62117c1b88475143633844354049807a00340248003160a244a006c049001a26942d880b904aa000c234837108de012c02a804f037a11d4064800308be2c1407190bf1821013e582845f08ea149412a804f102501564d2804b160a02e412a8875037a11d41f580c905e630a2025c05d13250036006804984aa0e0a023c6cd0c6e2c4c4ca400d800609542348e3709c6149c16987830796003201ec3bb000500ae0ac90ec801b0034355857501621a543048256801b188c78f8256800711d4234800d0092011c0018a171c6e269443681951399000e23a800d10da012471b89a5008e000c1eb83fd016a0212001c00306fe011c23480491c6e01d401589a5001a00f44858863009625c4469891d02ee1bd47fc89d8808f0034023847114190126006803d0056000c2348371037e012402a886d037a285c02b8ce100e6117c46c4073816a14940c786f90de633840a28efb024201ca02bc0b5037a13b443b88fb00d240cc19d834f120246b4474405580920ff400183cb037e06f4006803d005611a41b8837f235e03244b189a50b321fb402a83d7048e31dc091881510ee33841cb808680ab012400181bf037a003423488d30096218a024c003037e011e006803d06e2015c237890710b6338422f8a04801b0dc402a802b00fe38dc4d2807700ba)) (q (ReplayFast.packedGroup 6 0x241447383391e1e0c646bc82170811002e00d88ff002a21d4034864d1dfa1a1447385c900162412017c01509ce006429e87a300b2011402f803f005e27341bb80011d96011a017c0190a7a00543d1804500be00fc27386690d1616ac02c839b0d223b2c8d683ff037201840268377005e0002026c51f137601344964061837200543d1851f0a7a216442084d706ee3bb400087b907961d7c8d882e0809b135c29f806b1a0a152c3de403f84aa00543d18ecb009a018401f89cc80c3147c1cd8061028a112410c89ba80c3147c0308691073622c403a83770946129c25581491dda1ee4072875f0ffe448c0cc803b01b21a72030c9bf0892234202fc01500b21e8c273801b0a7a23e476583770002226443a804787fe06e4017c3cb00ce30541704027828a106200cc02f004e006402380431dee25f44d587531309011e4d08019804e005402382b70031011e29e802708ce0054273802f008e03a4026813300b225f41bb800100ce261428f8fab0082039434887b90a7e2832026c07d06ee14f400d80e90386147c1e88389224a228a01ec39b1a09009e01780470a7a006c00a80e9009a14a423e800912c6001430289ab09b21ac402f84e9007a126409a849716b2191c74d8389004e018476d9115087234144cd814305f5018615089e4804f017c00a80470a7a006c074804d13561ac401389ae809b14a4026917507e1012629c83a10ce22ae416c8f551bba169c30d83fa808f005400d8047009211b440e884100c2010c77b82b710921d4c435406188da011c00a853d009221041bb80010036207409984e908fa1e7c436869100b2010442481531ece19a48d683ff105e44ec1e5806102a9019e0a986691dfe46b41ff83cb05c205547378dcb02f5012600a804709d200f409a80491075011e28f804700be11b4409884108920c2c436843f1091017e00d853d08da017a026cbe10f4619348818efd00fe016409782c2808f006c236881c806706e46f28f19063a2732013c2d909d211f455c85a7007a3fb200ccbe10a520f8c27380db20963bba00ac9a50032005426790650c7226aa00ac033134a0064093851f002a2aa437a80e51f56261200ac015003226942678313004d00fe44c88e2802b006400a80e9134a226401f4033934a00640938015099e006c28f8aa90fd21bdc48487bb0a7e119c482401992fa0064017853d0012258c5ac8389134a133c02640198a7a00641d08b59008900664d0802f003200544d2851f0a7a13d47b385ab235a3b2c004896316b20e24490899300d614fc3de854b153500be00d88f0803300544d284cf005e00644588e9d0f7a1bcc3dd86f70f72039409181451ef243fc0c5402f803623e400cc015000e14f400d80e907ed005600c8015134a133c4d58cef12f9006600c8007219a20ea00cc019002a26940178073006601cc8648007134a0f341c481970e0a1bcc4518123065619e4827403391c20edc4f1402fa1f600bc5158123000e0cac33c8ffd1de500660038015134a006c00c8033219a2072019c01b00e6244c43a8fa511fd006600a801b08f10056023807907de01e40238015134a133c00c803306ee41943d586370dea1a1407285c91f5621244e9806708da275a019c01b0066210200cc9a5099e009c00c863720ca210203cc047002a269403c82c90712010c77b8089024e0ddc864919a81130e240eb4079934a0054023853d00f200041bb807d916200bc4e6407986e201e451387aa80f322c413189cc808f00544d280470ff6006c29e807900f700244b183b116b101e600390cd099e147c29e8ecb02a6009c7b386370b5600244b18b5910b20e247fd907916aa1ef408e878721c639f2023c015134a133c0238f6507120e848648d0480eb0864465406d8432274a02fc1c300bd011e00a806d0712011c41588e2808f00bc4514015934a005402383ef008e006c267807508f6147c2968915103a23e447f8691024e0ddc79f87630eca1e6c37e87ad08da12340c8842b121101d61ff8027037218dc8328818808f01a4765801b11f2241440e8067008d00564d2801b00f219947648905103a1fec236801500e901e6003801b0a7a00244b18b59103a433400a83b11d962414236807585be2422038c8b71e3a26ca034c01b11f2035443a4049800e01f40dc844d06c607a4024402f873620aa00cc4f5037201e45cb87670cd23b3c00c80130236124c017820480cf049c16f4037a32204c200dc53d00ce006c01b405ba33243ba00dc01b0cea019c038401b80ce14f400d859b00b5019e00d81af15b1017e0038ae3011101164b1800980ea002200dc8a31132006c4be403f824e133c28f88130fd22aa446886f70f76119c0ea88ca806f012c000837706e5009689a89ca80370114012853d0396006c8c39161003600dc7528092806f017c00d8123007e017c091801d0a3e09fc045803710a9006e29e801b0a7a00740e588c510aa01ec03484871ed602d43dd85b7011a123c82d864d1dfa30c4142844b1ebe019c5f3408d8a7a18dc77e89d11b020a12034c53d003a231442a807b0a3e01a482d864d1dfa0a147f589d080d301ec29e851f003a048c01b84670a2900de034853f16aa1ef431b86f31dfa00dc0b1407b8a3e14f43d18ecb090a145409180690a7e2d543de86370f0e1bcc2058684804b009402280718a7a) (ReplayFast.packedGroup 6 0x3a262c004800d0012001c0008469001100060008009000a00e40018535004e150400d40038066000a003c0370009000e0018a6f14f609cc5334003800604545ad400384e209f45b340018036000400181bf0011000e17280048003001401480010bba005a000c01100020de400240018026008400280070416008c1d98c73000214f4001862708de002c7098c6d0ad237bc3e787b50d71002e626801918dd001e01480050046007c0128007005a00c40108013000a002c007820500560054620825918850056002800b124216a410d801480572f3461f821b124100a62c280238042004c0198166804301940024013800a00cc01583d28007000c037400b988e314412c8c60800719d40098003037e11a4002918d037a11bc313806502ce384c01789a5001618dc011803500760242005c029001609c4010403b8d9a139201ad18d004209c413284e5024632da010c02118a209646234021807619f400cc25918b1004e00181bf08d200148c68267002600843144013837a06fc2348005231a000c13c81d3005e269413380351e22004c8378018807719f4626402985ce368433b8da6804f009c01480cd003100e60198266806f11a48c6403589f60012019c011009500160028962805b0954016403184aa2952017c25515c900ae12a878280530954893402784aa34ca012c25520bd008e12a8afc803f09540f4401984aa092a00bc2550c11005600a827104b22f3200acbcf04ca2fea009c013002a09c41398c7b1902122460d4015805609f45f44013970e014413a8cc91b5e12246dd401180a600160048005001b06fc037400b8fe619dc29d4005802a0014008918f0022001400a800d00150046002800b002a0064008806f036e2d641d881d91d4a004c0408d77002d004600c8005002a00440054019803e00160058005002a0024012802316b2006423e84e30a4e00e4237845f1bd20ed45f54019800e00640ec803508d200a4788803a804b008c0048015001607640a6846f005e138c2938039001e37a480640238016008c004400d9eda0032008cae30022070a011c1bd15c50036571800d0385007e005801509ea00da005c0150012000c005806f036e0f3400f918f0761007e0048033001725f40048023001623c400480031076007c0908145079a0e247a489810e0a1bcc23481f71429008e0128009002a009c45889b313962104011803111f1008e27083471f560e5c67b87051f0226943798751023a40c40b480230e6e26ec03181ef1ec5009e0138003079a0f4c1c481b710ea23fc4898121028e0efa013c003219200fc1e68389032e1c1437980410242009c4c081f70079010645b875311c100fe409830b109100f650a8465141500960128008807741bc129836c806b015c02a8287064a0c8c19080351d5100e60ec800308d211bc06886271c3d005e332900d0b9e3e1a009c013002e199401c900c806700543328ed6805f00a46bb8084804b000c4c140159242006c0048003037a06dc01283cd071200544d28469114600bc40e890905d20cfa017c12300063d241958cf70e0618dc33c86f7201221ac78d8a14802b000c1e6853508fa138c293846908de117c1c383b5002a084a012c00900060f341c4801b036e06f416880030a6a11f4271846f08d23ea40478077002a2fd200fc01b001206f4451401b80de002600489a88033155c0ed80868017000c00540158c4e0342005c39f02f1002600d88f10012002c01789850ea625f2005c009003210fc00584d90d62273450b8377002a016c43640158012147c00586b109b2009400a874b0065002e004843f0016006429e8a15139628ac1bb839b003e1e7c5b486f50dee03943dd8197094643ba00fc00b0012272c01280150a3e077c0dc8a0b1e32135c08e85111dd9002629e801f0012258c5ac8389009e009429e800912c62d641c48007219a007c00580190a3e28544f1886b0296086483c8a0b18ba13e200fc025002a002c29e801f0fbd009600580190a3e00ec012843f007a045c47089cb1a5a278a01ec51f0f721eec07286f71f5601c2012c01b004a43ec1bb8145197e0d44041403b807e432401d84d9000e00f201fc03b0d621364003807311c6051401ec3cd0712341201dc00b11c2136c0a2803b13c60e5c682403b801623840a284db00e600f4515402f8016006450a89e313960e5c7d5814b06ee08643818a0b0dee2da4239886a803f04d42748f5502a611f429c867107420b646ee801f1d2e08140fd87bf00ae193c024400b802a002c75280431dee00bc15b8068805f005400582b70016005475282c9071220c2005c015003214f4017800b007e04dc022803b142e27344f28377072e3eac0a5870304321bdc5068b6908e621b201dc01509ce464412a805907361a4402383770082132401d85c908ba11cc31489db00ba212201dc9d70d220e6c28f806d0946129c25581491dda1ee43dd80e50ebe1ffc89186f7033200ec34e8b6901b1011e4d984c902960e7410c860b13761724314403f801600bc01f8047139a238c18589e4808f432428f839b032e1c0c37b8f0b00e23cfc0eb403f805e006c29e807a801700bc00a84e70032006c29e8909122a23fc34883990cc2002c09b82a500b2464402288f909920ddc79f82b30ec21d8c30587870ea218a42d585c90b96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26849 : (runProg 6 (evenMask 217) (s26849,get4 s26849 0) p26849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h62 h64 h78 h87 h88 h92 h93 h104 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4413 u23 23) u62 62) u87 87) u126 126)
  have u81 := (R (R (R (R Z4414 u23 23) u62 62) u87 87) u126 126)
  have u33 := (R (R (R (R Z4415 u23 23) u62 62) u87 87) u126 126)
  have u97 := (R (R (R (R Z4416 u23 23) u62 62) u87 87) u126 126)
  have u14 := (R (R (R (R (R Z5113 u23 23) u62 62) u78 78) u87 87) u126 126)
  have u29 := (R (R (R (R (R Z5540 u23 23) u62 62) u87 87) u93 93) u126 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s26849 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z983 u81 81) u87 87),(R (R Z5794 u62 62) u126 126),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1852,(R Z6820 u88 88),Z1852,Z1852⟩,(R u120 Z2772 120)⟩,⟨⟨Z185,Z4945,Z185,Z185⟩,⟨Z1127,(R Z6108 u16 16),Z1127,Z1127⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7032,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3092⟩,⟨⟨(R u104 Z383 104),Z5257,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1352,Z6316,Z1352,Z1352⟩,⟨(R u109 Z2313 109),(R (R Z7353 u16 16) u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3460⟩,⟨⟨(R u109 Z657 109),(R (R Z5524 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R Z6534 u92 92),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2553 113),(R (R Z7650 u88 88) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4786,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1000,(R (R Z5860 u62 62) u126 126),Z1000,Z1000⟩,⟨(R u109 Z1924 109),(R (R Z6920 u16 16) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2867 120)⟩,⟨⟨(R u65 Z227 65),(R (R Z4976 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1215,Z6160,Z1215,Z1215⟩,⟨(R u43 Z2213 43),Z7141,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3250⟩,⟨⟨(R u14 Z471 14),(R (R (R (R Z5338 u23 23) u62 62) u87 87) u126 126),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1397,(R Z6362 u92 92),Z1397,Z1397⟩,⟨(R u45 Z2334 45),(R (R Z7424 u88 88) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3506⟩,⟨⟨Z758,(R (R Z5572 u23 23) u87 87),Z758,Z758⟩,⟨Z1605,Z6588,Z1605,Z1605⟩,⟨(R u113 Z2613 113),(R Z7736 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4836 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R Z5982 u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1994,(R Z6947 u88 88),Z1994,Z1994⟩,(R Z2972 u62 62)⟩,⟨⟨Z285,Z5016,Z285,Z285⟩,⟨(R (R Z1305 u81 81) u93 93),Z6214,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u107 Z2236 107),(R Z7248 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3322⟩,⟨⟨(R Z511 u78 78),Z5377,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1419,Z6416,Z1419,Z1419⟩,⟨(R u104 Z2476 104),Z7481,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3559⟩,⟨⟨(R Z824 u78 78),Z5632,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1636,Z6690,Z1636,Z1636⟩,(R u120 Z2665 120),Z3764⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4881 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1101,(R Z6040 u16 16),Z1101,Z1101⟩,⟨(R u104 Z2084 104),(R Z6992 u92 92),(R u104 Z2084 104),(R u104 Z2084 104)⟩,(R u43 Z3018 43)⟩,⟨⟨(R Z349 u87 87),(R (R Z5054 u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1322,(R Z6260 u16 16),Z1322,Z1322⟩,⟨(R u43 Z2252 43),(R (R Z7322 u16 16) u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3392⟩,⟨⟨Z579,(R (R Z5428 u23 23) u87 87),Z579,Z579⟩,⟨Z1439,(R Z6466 u88 88),Z1439,Z1439⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7570 u88 88),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3591⟩,⟨⟨Z926,(R (R Z5700 u62 62) u126 126),Z926,Z926⟩,⟨Z1768,(R Z6768 u16 16),Z1768,Z1768⟩,(R u113 Z2713 113),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4736,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5809 u62 62) u126 126),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R Z1862 u40 40),Z6849,(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R Z2785 u126 126)⟩,⟨⟨Z189,(R (R Z4952 u23 23) u87 87),Z189,Z189⟩,⟨Z1131,Z6118,Z1131,Z1131⟩,⟨Z2175,(R Z7070 u88 88),Z2175,Z2175⟩,(R Z3102 u92 92)⟩,⟨⟨Z390,(R (R Z5290 u62 62) u126 126),Z390,Z390⟩,⟨(R Z1356 u92 92),Z6330,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2317 109),(R Z7363 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3465⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5545 u23 23) u87 87),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1572,(R Z6542 u92 92),Z1572,Z1572⟩,⟨(R u113 Z2557 113),(R Z7656 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4793,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1004,(R (R Z5868 u62 62) u126 126),Z1004,Z1004⟩,⟨Z1943,(R Z6925 u16 16),Z1943,Z1943⟩,(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩,⟨⟨(R u65 Z239 65),Z4982,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1224 u23 23) u56 56),Z6176,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u43 Z2223 43),(R (R Z7178 u16 16) u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3260 u128 128)⟩,⟨⟨Z483,Z5346,Z483,Z483⟩,⟨Z1404,Z6370,Z1404,Z1404⟩,⟨(R u109 Z2360 109),(R Z7430 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3522⟩,⟨⟨Z775,(R (R (R (R Z5579 u23 23) u62 62) u87 87) u126 126),Z775,Z775⟩,⟨(R (R Z1620 u87 87) u93 93),Z6614,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨Z2626,(R Z7741 u92 92),Z2626,Z2626⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4847 u62 62) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1065 u17 17) u23 23),(R Z5992 u92 92),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨(R Z2020 u40 40),Z6962,(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2986⟩,⟨⟨(R Z297 u78 78),Z5024,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1309,Z6222,Z1309,Z1309⟩,⟨(R u107 Z2240 107),Z7261,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3328⟩,⟨⟨(R u43 Z530 43),Z5387,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1424,Z6430,Z1424,Z1424⟩,⟨(R u49 Z2491 49),(R Z7507 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3569⟩,⟨⟨Z828,(R (R Z5645 u62 62) u126 126),Z828,Z828⟩,⟨(R Z1646 u16 16),(R Z6715 u16 16),(R Z1646 u16 16),(R Z1646 u16 16)⟩,(R u120 Z2671 120),Z3793⟩⟩,⟨⟨⟨Z159,(R (R Z4896 u62 62) u126 126),Z159,Z159⟩,⟨Z1105,(R Z6056 u88 88),Z1105,Z1105⟩,⟨(R u120 (R u104 Z2089 104) 120),(R Z6999 u92 92),(R u120 (R u104 Z2089 104) 120),(R u120 (R u104 Z2089 104) 120)⟩,(R u107 Z3035 107)⟩,⟨⟨Z353,Z5207,Z353,Z353⟩,⟨Z1326,(R Z6280 u16 16),Z1326,Z1326⟩,⟨(R u107 Z2272 107),(R Z7328 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3412⟩,⟨⟨(R Z590 u16 16),Z5451,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u29 Z1477 29),(R Z6480 u88 88),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2525 49),(R Z7593 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3613⟩,⟨⟨(R Z932 u81 81),Z5758,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1778 u97 97),Z6779,(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2720 113),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4748,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,(R (R Z5826 u62 62) u126 126),Z992,Z992⟩,⟨(R u104 Z1874 104),(R Z6885 u16 16),(R u104 Z1874 104),(R u104 Z1874 104)⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z193,Z4960,Z193,Z193⟩,⟨Z1141,(R Z6132 u92 92),Z1141,Z1141⟩,⟨Z2193,(R (R Z7108 u88 88) u92 92),Z2193,Z2193⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z400 u88 88),(R (R Z5305 u62 62) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1362,Z6338,Z1362,Z1362⟩,⟨(R u109 Z2324 109),(R Z7399 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3491⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5556 u23 23) u87 87),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1578,(R Z6556 u92 92),Z1578,Z1578⟩,⟨(R u49 Z2576 49),(R Z7669 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4798,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1008,Z5954,Z1008,Z1008⟩,⟨(R Z1967 u40 40),(R Z6930 u16 16),(R Z1967 u40 40),(R Z1967 u40 40)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u14 Z256 14),(R (R Z4989 u62 62) u126 126),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1254,(R Z6186 u88 88),Z1254,Z1254⟩,⟨(R u107 Z2227 107),Z7193,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u64 Z3270 64)⟩,⟨⟨Z499,Z5354,Z499,Z499⟩,⟨(R Z1410 u92 92),Z6386,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7448 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3546⟩,⟨⟨Z810,Z5591,Z810,Z810⟩,⟨(R (R Z1624 u87 87) u93 93),Z6638,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R Z2651 u56 56),Z7779,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4863,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1093 u81 81) u93 93),Z6002,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u104 Z2032 104),(R (R Z6972 u88 88) u92 92),(R u104 Z2032 104),(R u104 Z2032 104)⟩,(R Z2993 u126 126)⟩,⟨⟨Z307,(R (R Z5034 u62 62) u126 126),Z307,Z307⟩,⟨Z1313,(R Z6238 u16 16),Z1313,Z1313⟩,⟨(R u43 Z2244 43),(R (R Z7297 u16 16) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3357⟩,⟨⟨(R u107 Z547 107),(R (R Z5395 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1429,Z6444,Z1429,Z1429⟩,⟨(R u49 Z2499 49),Z7531,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3575⟩,⟨⟨(R Z905 u17 17),(R (R Z5670 u62 62) u126 126),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R Z6721 u92 92),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,Z2678,Z3799⟩⟩,⟨⟨⟨Z164,Z4924,Z164,Z164⟩,⟨Z1109,Z6067,Z1109,Z1109⟩,⟨(R u104 Z2093 104),Z7005,(R u104 Z2093 104),(R u104 Z2093 104)⟩,(R u107 Z3044 107)⟩,⟨⟨Z365,(R (R (R (R Z5233 u23 23) u62 62) u87 87) u126 126),Z365,Z365⟩,⟨Z1338,Z6298,Z1338,Z1338⟩,⟨(R u107 Z2276 107),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3433⟩,⟨⟨Z606,Z5487,Z606,Z606⟩,⟨Z1519,Z6498,Z1519,Z1519⟩,⟨(R u49 Z2529 49),Z7601,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3617⟩,⟨⟨(R (R Z957 u17 17) u23 23),Z5771,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R Z1782 u97 97),Z6788,(R Z1782 u97 97),(R Z1782 u97 97)⟩,Z2734,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4771,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,(R (R Z5841 u62 62) u126 126),Z996,Z996⟩,⟨(R u104 Z1880 104),Z6908,(R u104 Z1880 104),(R u104 Z1880 104)⟩,(R u120 Z2821 120)⟩,⟨⟨(R u1 Z206 1),(R (R Z4970 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1145 u88 88),Z6150,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2204,(R Z7128 u92 92),Z2204,Z2204⟩,(R u64 Z3213 64)⟩,⟨⟨(R u65 Z437 65),(R (R Z5328 u23 23) u87 87),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1381,Z6350,Z1381,Z1381⟩,⟨Z2329,(R Z7411 u88 88),Z2329,Z2329⟩,Z3498⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5565 u23 23) u87 87),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u29 Z1585 29),Z6574,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u113 Z2602 113),(R Z7695 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4823 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,Z5970,Z1025,Z1025⟩,⟨(R u104 Z1982 104),Z6937,(R u104 Z1982 104),(R u104 Z1982 104)⟩,Z2962⟩,⟨⟨(R u14 Z267 14),Z5012,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1284,(R Z6196 u92 92),Z1284,Z1284⟩,⟨(R u107 Z2232 107),(R Z7229 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩,⟨⟨(R Z506 u78 78),Z5362,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1415,(R Z6404 u88 88),Z1415,Z1415⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7456,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3551⟩,⟨⟨Z820,Z5619,Z820,Z820⟩,⟨(R u64 Z1629 64),Z6674,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u120 Z2659 120),Z7791,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4874 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1097,Z6016,Z1097,Z1097⟩,⟨(R u120 (R u104 Z2078 104) 120),(R Z6977 u88 88),(R u120 (R u104 Z2078 104) 120),(R u120 (R u104 Z2078 104) 120)⟩,(R Z2997 u126 126)⟩,⟨⟨(R Z323 u23 23),Z5041,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1318,(R (R Z6248 u16 16) u88 88),Z1318,Z1318⟩,⟨(R u43 Z2248 43),(R (R Z7310 u16 16) u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3378⟩,⟨⟨(R u107 Z558 107),(R (R Z5415 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1433,(R (R Z6456 u88 88) u92 92),Z1433,Z1433⟩,⟨(R u113 Z2508 113),Z7536,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3583⟩,⟨⟨Z920,Z5686,Z920,Z920⟩,⟨Z1743,Z6739,Z1743,Z1743⟩,(R u49 Z2694 49),Z3813⟩⟩,⟨⟨⟨Z172,(R (R Z4938 u23 23) u87 87),Z172,Z172⟩,⟨Z1113,Z6084,Z1113,Z1113⟩,⟨Z2102,Z7012,Z2102,Z2102⟩,(R u64 Z3065 64)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z5245 u62 62) u126 126),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1342,Z6308,Z1342,Z1342⟩,⟨(R u45 Z2299 45),(R (R Z7339 u16 16) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3454⟩,⟨⟨(R Z614 u92 92),(R (R Z5515 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u29 (R u14 Z1527 14) 29),Z6518,(R u29 (R u14 Z1527 14) 29),(R u29 (R u14 Z1527 14) 29)⟩,⟨(R u113 Z2549 113),(R (R Z7633 u88 88) u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩,⟨⟨(R (R Z962 u17 17) u23 23),Z5780,(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨(R u107 Z1818 107),Z6801,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2758 u56 56) u62 62),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z5800 u62 62) u126 126),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1853,(R Z6824 u88 88),Z1853,Z1853⟩,(R u120 Z2773 120)⟩,⟨⟨Z186,Z4946,Z186,Z186⟩,⟨Z1128,Z6110,Z1128,Z1128⟩,⟨Z2155,(R Z7037 u16 16),Z2155,Z2155⟩,(R Z3099 u128 128)⟩,⟨⟨Z384,(R (R Z5275 u62 62) u126 126),Z384,Z384⟩,⟨Z1353,Z6318,Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R (R Z7357 u16 16) u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3462⟩,⟨⟨(R u109 Z659 109),(R (R Z5526 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R Z6536 u92 92),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2554 113),(R Z7652 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4787,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,(R (R Z5862 u62 62) u126 126),Z1001,Z1001⟩,⟨(R u109 Z1930 109),(R Z6921 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u120 (R u104 Z2869 104) 120)⟩,⟨⟨(R u65 Z231 65),(R (R (R (R Z4977 u23 23) u62 62) u87 87) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1218,Z6162,Z1218,Z1218⟩,⟨(R u43 Z2214 43),Z7142,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3252⟩,⟨⟨(R u14 Z472 14),(R (R Z5339 u23 23) u87 87),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1398,(R Z6364 u92 92),Z1398,Z1398⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z7425 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3517⟩,⟨⟨Z764,(R (R Z5574 u23 23) u87 87),Z764,Z764⟩,⟨Z1608,Z6590,Z1608,Z1608⟩,⟨(R u113 Z2614 113),(R Z7737 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4839,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5984 u88 88),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1996,Z6950,Z1996,Z1996⟩,Z2975⟩,⟨⟨(R Z294 u78 78),Z5018,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1306 u81 81) u93 93),Z6216,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u107 Z2237 107),(R Z7252 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3323⟩,⟨⟨Z512,Z5379,Z512,Z512⟩,⟨Z1420,Z6418,Z1420,Z1420⟩,⟨(R u104 Z2479 104),Z7492,(R u104 Z2479 104),(R u104 Z2479 104)⟩,Z3560⟩,⟨⟨(R Z825 u78 78),(R (R Z5636 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u64 Z1638 64),Z6694,(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u120 Z2667 120),Z3765⟩⟩,⟨⟨⟨Z141,Z4882,Z141,Z141⟩,⟨Z1102,Z6044,Z1102,Z1102⟩,⟨(R u120 (R u104 Z2085 104) 120),(R Z6994 u92 92),(R u120 (R u104 Z2085 104) 120),(R u120 (R u104 Z2085 104) 120)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z350 u87 87),(R (R Z5056 u62 62) u126 126),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1323,(R Z6264 u16 16),Z1323,Z1323⟩,⟨(R u107 Z2269 107),(R Z7323 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3393⟩,⟨⟨(R Z586 u16 16),(R (R (R (R Z5429 u23 23) u62 62) u87 87) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1467 29),(R Z6468 u88 88),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨Z2522,(R Z7574 u88 88),Z2522,Z2522⟩,Z3593⟩,⟨⟨Z927,(R (R Z5705 u62 62) u126 126),Z927,Z927⟩,⟨Z1771,(R (R Z6769 u16 16) u92 92),Z1771,Z1771⟩,(R u113 Z2714 113),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,(R (R Z5814 u62 62) u126 126),Z989,Z989⟩,⟨(R Z1863 u40 40),Z6851,(R Z1863 u40 40),(R Z1863 u40 40)⟩,Z2787⟩,⟨⟨Z190,Z4953,Z190,Z190⟩,⟨Z1138,(R Z6124 u88 88),Z1138,Z1138⟩,⟨Z2176,Z7073,Z2176,Z2176⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u104 Z392 104),Z5291,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1357 u92 92),Z6332,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2320 109),(R Z7365 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3467⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R (R (R Z5549 u23 23) u62 62) u87 87) u126 126),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1573 29),(R Z6550 u92 92),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u113 Z2558 113),(R Z7657 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4794,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1005,(R (R Z5872 u62 62) u126 126),Z1005,Z1005⟩,⟨Z1950,(R Z6927 u16 16),Z1950,Z1950⟩,Z2893⟩,⟨⟨Z244,Z4984,Z244,Z244⟩,⟨(R (R Z1225 u23 23) u56 56),Z6178,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u43 Z2224 43),(R Z7179 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3261 u128 128)⟩,⟨⟨Z488,Z5349,Z488,Z488⟩,⟨(R Z1407 u92 92),Z6372,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7434 u92 92),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3524⟩,⟨⟨Z776,(R (R (R (R Z5584 u23 23) u62 62) u87 87) u126 126),Z776,Z776⟩,⟨(R Z1621 u93 93),Z6616,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2628,Z7772,Z2628,Z2628⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4848,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),Z5994,(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨(R Z2021 u40 40),Z6963,(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2987⟩,⟨⟨(R Z298 u78 78),(R (R Z5027 u62 62) u126 126),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1310,Z6226,Z1310,Z1310⟩,⟨(R u107 Z2241 107),Z7263,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3351⟩,⟨⟨(R u43 Z531 43),(R (R Z5388 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1425,Z6434,Z1425,Z1425⟩,⟨(R u49 Z2492 49),Z7513,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3570⟩,⟨⟨(R Z829 u78 78),(R (R Z5650 u62 62) u126 126),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1654,Z6716,Z1654,Z1654⟩,(R u120 Z2672 120),Z3794⟩⟩,⟨⟨⟨Z160,(R (R Z4901 u62 62) u126 126),Z160,Z160⟩,⟨Z1106,(R Z6064 u92 92),Z1106,Z1106⟩,⟨(R u104 Z2090 104),Z7001,(R u104 Z2090 104),(R u104 Z2090 104)⟩,(R u107 Z3037 107)⟩,⟨⟨Z354,(R (R Z5208 u23 23) u87 87),Z354,Z354⟩,⟨Z1327,(R Z6282 u16 16),Z1327,Z1327⟩,⟨(R u107 Z2273 107),(R Z7329 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3415⟩,⟨⟨(R Z591 u16 16),(R (R Z5471 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1484 29),(R Z6484 u88 88),(R u29 Z1484 29),(R u29 Z1484 29)⟩,⟨(R u49 Z2526 49),Z7597,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3614⟩,⟨⟨(R Z933 u81 81),(R (R Z5759 u62 62) u126 126),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1779 u97 97),(R Z6781 u88 88),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2725 113),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4749 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,(R (R Z5830 u62 62) u126 126),Z993,Z993⟩,⟨(R u104 Z1875 104),Z6892,(R u104 Z1875 104),(R u104 Z1875 104)⟩,(R u120 Z2815 120)⟩,⟨⟨Z194,Z4963,Z194,Z194⟩,⟨(R Z1142 u88 88),Z6134,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2201,(R Z7109 u88 88),Z2201,Z2201⟩,(R u109 Z3143 109)⟩,⟨⟨(R u1 Z408 1),(R (R Z5310 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1364,Z6340,Z1364,Z1364⟩,⟨(R u109 Z2325 109),(R Z7401 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3493⟩,⟨⟨Z724,(R (R (R (R Z5557 u23 23) u62 62) u87 87) u126 126),Z724,Z724⟩,⟨Z1579,(R Z6558 u92 92),Z1579,Z1579⟩,⟨(R u49 Z2579 49),(R Z7680 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4816 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1009,Z5956,Z1009,Z1009⟩,⟨(R Z1969 u40 40),Z6933,(R Z1969 u40 40),(R Z1969 u40 40)⟩,(R u113 Z2937 113)⟩,⟨⟨(R u14 Z261 14),Z4995,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1255 29),(R Z6188 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u107 Z2228 107),Z7200,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u64 Z3271 64)⟩,⟨⟨Z500,Z5355,Z500,Z500⟩,⟨(R Z1411 u92 92),Z6390,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7451 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3547⟩,⟨⟨Z811,(R (R Z5596 u62 62) u126 126),Z811,Z811⟩,⟨Z1625,Z6640,Z1625,Z1625⟩,⟨Z2652,Z7787,Z2652,Z2652⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4865,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),Z6010,(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z2041,(R Z6973 u88 88),Z2041,Z2041⟩,(R Z2994 u126 126)⟩,⟨⟨Z309,Z5035,Z309,Z309⟩,⟨Z1315,(R Z6240 u16 16),Z1315,Z1315⟩,⟨(R u43 Z2245 43),(R Z7298 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3359⟩,⟨⟨(R u107 Z548 107),Z5405,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1430,(R Z6450 u88 88),Z1430,Z1430⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7532,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3578⟩,⟨⟨(R Z906 u17 17),(R (R Z5678 u62 62) u126 126),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z6722,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,Z2681,Z3800⟩⟩,⟨⟨⟨Z165,Z4927,Z165,Z165⟩,⟨Z1110,Z6068,Z1110,Z1110⟩,⟨(R u120 (R u104 Z2094 104) 120),Z7006,(R u120 (R u104 Z2094 104) 120),(R u120 (R u104 Z2094 104) 120)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z374 u16 16),(R (R Z5234 u23 23) u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1339,Z6300,Z1339,Z1339⟩,⟨(R u107 Z2277 107),(R (R Z7334 u16 16) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3434⟩,⟨⟨Z609,Z5496,Z609,Z609⟩,⟨(R u29 Z1520 29),Z6502,(R u29 Z1520 29),(R u29 Z1520 29)⟩,⟨(R u49 Z2530 49),Z7602,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3618⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z5772 u62 62) u126 126),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1784,(R Z6794 u88 88),Z1784,Z1784⟩,(R (R Z2755 u56 56) u62 62),Z3849⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z4776,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z997,(R (R Z5850 u62 62) u126 126),Z997,Z997⟩,⟨(R u104 Z1882 104),Z6913,(R u104 Z1882 104),(R u104 Z1882 104)⟩,Z2827⟩,⟨⟨(R u65 Z221 65),(R (R Z4971 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1147 u88 88),Z6152,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2205,(R Z7129 u92 92),Z2205,Z2205⟩,(R u64 Z3220 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z5330 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,(R Z6354 u88 88),Z1382,Z1382⟩,⟨(R u45 Z2330 45),Z7414,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3500⟩,⟨⟨(R Z749 u16 16),(R (R Z5569 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u29 Z1588 29),Z6582,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u113 Z2603 113),Z7697,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z4824 u23 23) u62 62) u87 87) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1031,Z5972,Z1031,Z1031⟩,⟨(R u104 Z1984 104),Z6938,(R u104 Z1984 104),(R u104 Z1984 104)⟩,(R Z2968 u62 62)⟩,⟨⟨Z270,Z5013,Z270,Z270⟩,⟨(R (R Z1301 u81 81) u93 93),Z6198,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u107 Z2233 107),(R Z7234 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3317⟩,⟨⟨(R Z507 u78 78),Z5373,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1416,Z6406,Z1416,Z1416⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7457,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3553⟩,⟨⟨Z821,(R (R Z5623 u62 62) u126 126),Z821,Z821⟩,⟨Z1630,Z6676,Z1630,Z1630⟩,⟨(R u120 Z2661 120),Z7792,(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1098,Z6018,Z1098,Z1098⟩,⟨(R u104 Z2080 104),(R Z6978 u88 88),(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R Z2998 u126 126)⟩,⟨⟨Z328,Z5044,Z328,Z328⟩,⟨Z1319,(R Z6250 u16 16),Z1319,Z1319⟩,⟨(R u43 Z2249 43),(R Z7311 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3380⟩,⟨⟨Z559,(R (R Z5417 u62 62) u126 126),Z559,Z559⟩,⟨Z1434,(R Z6458 u88 88),Z1434,Z1434⟩,⟨(R u113 Z2511 113),Z7537,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3585⟩,⟨⟨Z922,(R (R Z5691 u62 62) u126 126),Z922,Z922⟩,⟨(R Z1754 u33 33),(R Z6765 u16 16),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 Z2700 49),Z3816⟩⟩,⟨⟨⟨Z177,Z4939,Z177,Z177⟩,⟨Z1114,Z6086,Z1114,Z1114⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7018,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3067⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z5246,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1343,(R Z6310 u92 92),Z1343,Z1343⟩,⟨(R u45 Z2300 45),(R (R Z7340 u16 16) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3455⟩,⟨⟨(R Z615 u92 92),(R (R Z5518 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u14 Z1531 14),Z6522,(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u113 Z2550 113),(R Z7634 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3635⟩,⟨⟨Z970,(R (R Z5781 u62 62) u126 126),Z970,Z970⟩,⟨(R Z1833 u97 97),(R Z6806 u88 88),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R (R Z2760 u56 56) u62 62),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z985 u81 81) u87 87),Z5801,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R Z1858 u40 40),(R Z6839 u92 92),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u120 Z2776 120)⟩,⟨⟨Z187,Z4949,Z187,Z187⟩,⟨Z1129,Z6112,Z1129,Z1129⟩,⟨Z2172,(R (R Z7056 u16 16) u88 88),Z2172,Z2172⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u104 Z386 104),(R (R Z5283 u62 62) u126 126),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1354 u92 92),Z6320,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z7360 u16 16) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3463⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R (R Z5530 u23 23) u62 62) u87 87) u126 126),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(R Z6538 u92 92),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨(R u113 Z2555 113),(R Z7653 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1002,(R (R Z5866 u62 62) u126 126),Z1002,Z1002⟩,⟨(R u109 Z1931 109),(R (R Z6922 u16 16) u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u120 (R u104 Z2872 104) 120)⟩,⟨⟨(R u65 Z232 65),(R (R Z4978 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1222 u23 23),(R Z6170 u16 16),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2216 43),(R Z7175 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3255⟩,⟨⟨Z475,Z5343,Z475,Z475⟩,⟨Z1399,Z6366,Z1399,Z1399⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z7426 u88 88),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3519⟩,⟨⟨Z772,(R (R (R (R Z5575 u23 23) u62 62) u87 87) u126 126),Z772,Z772⟩,⟨Z1617,Z6594,Z1617,Z1617⟩,⟨(R u113 Z2616 113),(R Z7738 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4840,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z5986,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R Z2017 u40 40),(R Z6959 u88 88),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2976⟩,⟨⟨(R Z295 u78 78),(R (R Z5019 u62 62) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1307,Z6218,Z1307,Z1307⟩,⟨(R u107 Z2238 107),(R Z7255 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3324⟩,⟨⟨(R u43 Z519 43),(R (R Z5380 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1421,Z6422,Z1421,Z1421⟩,⟨(R Z2484 u128 128),(R (R Z7502 u88 88) u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3561⟩,⟨⟨(R Z826 u78 78),Z5637,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u64 Z1640 64),Z6696,(R u64 Z1640 64),(R u64 Z1640 64)⟩,Z2668,Z3767⟩⟩,⟨⟨⟨Z151,(R (R Z4887 u62 62) u126 126),Z151,Z151⟩,⟨Z1103,Z6050,Z1103,Z1103⟩,⟨(R u104 Z2086 104),(R Z6996 u92 92),(R u104 Z2086 104),(R u104 Z2086 104)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z351 u87 87),(R (R Z5194 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1324,(R Z6268 u16 16),Z1324,Z1324⟩,⟨(R u107 Z2270 107),(R Z7325 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3395⟩,⟨⟨(R Z587 u16 16),Z5435,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1468 29),(R Z6476 u88 88),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2523 49),Z7579,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3595⟩,⟨⟨(R Z930 u81 81),(R (R Z5707 u62 62) u126 126),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1774,(R Z6770 u16 16),Z1774,Z1774⟩,(R u113 Z2718 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4743,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z990,(R (R Z5816 u62 62) u126 126),Z990,Z990⟩,⟨(R u104 Z1869 104),Z6852,(R u104 Z1869 104),(R u104 Z1869 104)⟩,Z2801⟩,⟨⟨Z191,Z4954,Z191,Z191⟩,⟨Z1139,Z6126,Z1139,Z1139⟩,⟨Z2177,Z7086,Z2177,Z2177⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u104 Z394 104),(R (R Z5296 u62 62) u126 126),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1359 u92 92),Z6334,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2322 109),(R Z7367 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3488⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5550 u23 23) u87 87),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1575 29),(R Z6552 u92 92),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨Z2574,(R Z7658 u88 88),Z2574,Z2574⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4796,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1006,Z5903,Z1006,Z1006⟩,⟨Z1962,(R Z6928 u16 16),Z1962,Z1962⟩,(R u49 Z2902 49)⟩,⟨⟨Z247,Z4985,Z247,Z247⟩,⟨(R (R Z1226 u23 23) u56 56),Z6182,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u43 Z2225 43),Z7191,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3262 u128 128)⟩,⟨⟨Z489,(R (R Z5350 u62 62) u126 126),Z489,Z489⟩,⟨(R Z1408 u92 92),Z6374,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7442,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3525⟩,⟨⟨Z808,(R (R Z5585 u23 23) u87 87),Z808,Z808⟩,⟨(R (R Z1622 u87 87) u93 93),Z6618,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨Z2648,Z7777,Z2648,Z2648⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4859,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),Z5996,(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨(R u104 Z2028 104),Z6966,(R u104 Z2028 104),(R u104 Z2028 104)⟩,Z2988⟩,⟨⟨(R Z299 u78 78),Z5030,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1311,(R Z6234 u16 16),Z1311,Z1311⟩,⟨Z2242,(R Z7294 u16 16),Z2242,Z2242⟩,Z3352⟩,⟨⟨(R u107 Z542 107),Z5391,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1426,Z6438,Z1426,Z1426⟩,⟨(R u49 Z2495 49),(R Z7522 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3572⟩,⟨⟨Z883,(R (R Z5652 u62 62) u126 126),Z883,Z883⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z6718,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,(R u120 Z2673 120),Z3795⟩⟩,⟨⟨⟨Z161,(R (R Z4903 u62 62) u126 126),Z161,Z161⟩,⟨Z1107,Z6065,Z1107,Z1107⟩,⟨(R u120 (R u104 Z2091 104) 120),Z7002,(R u120 (R u104 Z2091 104) 120),(R u120 (R u104 Z2091 104) 120)⟩,(R u107 Z3041 107)⟩,⟨⟨Z356,(R (R Z5225 u23 23) u87 87),Z356,Z356⟩,⟨Z1330,Z6294,Z1330,Z1330⟩,⟨(R u107 Z2274 107),(R Z7330 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3417⟩,⟨⟨Z596,Z5482,Z596,Z596⟩,⟨(R u29 (R Z1489 u13 13) 29),(R Z6488 u88 88),(R u29 (R Z1489 u13 13) 29),(R u29 (R Z1489 u13 13) 29)⟩,⟨(R u49 Z2527 49),Z7598,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3615⟩,⟨⟨(R Z934 u81 81),Z5765,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1780 u97 97),(R Z6783 u92 92),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2726 113),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4750,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z994,(R (R Z5835 u62 62) u126 126),Z994,Z994⟩,⟨(R u104 Z1876 104),(R Z6901 u16 16),(R u104 Z1876 104),(R u104 Z1876 104)⟩,(R u120 Z2816 120)⟩,⟨⟨(R u1 Z195 1),(R (R Z4966 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1143 u88 88),Z6138,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2202,(R Z7110 u88 88),Z2202,Z2202⟩,(R u109 Z3145 109)⟩,⟨⟨(R u1 Z414 1),(R (R Z5312 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1365,Z6342,Z1365,Z1365⟩,⟨(R u109 Z2327 109),Z7402,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3495⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z5563 u23 23) u87 87),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1582,(R Z6562 u92 92),Z1582,Z1582⟩,⟨(R u49 Z2588 49),(R Z7683 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4818 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1018,Z5960,Z1018,Z1018⟩,⟨(R u104 Z1973 104),(R Z6934 u88 88),(R u104 Z1973 104),(R u104 Z1973 104)⟩,Z2942⟩,⟨⟨(R u14 Z262 14),Z4996,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1270,Z6190,Z1270,Z1270⟩,⟨(R u107 Z2229 107),Z7206,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u64 Z3274 64)⟩,⟨⟨Z501,Z5357,Z501,Z501⟩,⟨Z1412,Z6394,Z1412,Z1412⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7453,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3548⟩,⟨⟨Z812,Z5614,Z812,Z812⟩,⟨Z1626,Z6642,Z1626,Z1626⟩,⟨(R Z2653 u56 56),Z7788,(R Z2653 u56 56),(R Z2653 u56 56)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4866 u62 62) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z6012,Z1095,Z1095⟩,⟨Z2048,(R Z6974 u88 88),Z2048,Z2048⟩,(R Z2995 u126 126)⟩,⟨⟨Z318,Z5039,Z318,Z318⟩,⟨Z1316,(R Z6242 u16 16),Z1316,Z1316⟩,⟨(R u43 Z2246 43),(R Z7302 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3373⟩,⟨⟨(R u107 Z554 107),(R (R Z5406 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1431,(R Z6452 u88 88),Z1431,Z1431⟩,⟨(R u113 Z2506 113),Z7534,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3581⟩,⟨⟨(R Z907 u17 17),Z5679,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1731,Z6723,Z1731,Z1731⟩,(R u49 Z2682 49),Z3810⟩⟩,⟨⟨⟨Z166,(R (R Z4935 u62 62) u126 126),Z166,Z166⟩,⟨Z1111,Z6069,Z1111,Z1111⟩,⟨(R u120 (R u104 Z2095 104) 120),Z7007,(R u120 (R u104 Z2095 104) 120),(R u120 (R u104 Z2095 104) 120)⟩,Z3052⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z5235,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1340,(R Z6304 u88 88),Z1340,Z1340⟩,⟨(R u107 Z2278 107),(R (R Z7336 u16 16) u88 88),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3451⟩,⟨⟨(R Z612 u92 92),(R (R Z5512 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u29 (R u14 Z1522 14) 29),Z6506,(R u29 (R u14 Z1522 14) 29),(R u29 (R u14 Z1522 14) 29)⟩,⟨(R u49 Z2531 49),Z7603,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3620⟩,⟨⟨(R (R Z959 u17 17) u23 23),Z5774,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R u43 Z1789 43),(R Z6796 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2756 u56 56) u62 62),Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4782 u62 62) u126 126),Z35,Z35⟩,⟨Z998,(R (R Z5852 u62 62) u126 126),Z998,Z998⟩,⟨Z1887,(R Z6917 u16 16),Z1887,Z1887⟩,Z2830⟩,⟨⟨(R u65 Z225 65),(R (R Z4972 u23 23) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1212,Z6154,Z1212,Z1212⟩,⟨Z2206,Z7138,Z2206,Z2206⟩,Z3237⟩,⟨⟨Z459,(R (R Z5331 u23 23) u87 87),Z459,Z459⟩,⟨Z1383,(R Z6356 u88 88),Z1383,Z1383⟩,⟨(R u45 Z2331 45),Z7415,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3501⟩,⟨⟨Z753,(R (R (R (R Z5570 u23 23) u62 62) u87 87) u126 126),Z753,Z753⟩,⟨Z1591,Z6584,Z1591,Z1591⟩,⟨(R u113 Z2604 113),(R Z7733 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4825 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5974,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u104 Z1985 104),Z6942,(R u104 Z1985 104),(R u104 Z1985 104)⟩,Z2970⟩,⟨⟨Z276,Z5014,Z276,Z276⟩,⟨(R (R Z1302 u81 81) u93 93),Z6202,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u107 Z2234 107),(R Z7238 u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3318⟩,⟨⟨(R Z508 u78 78),Z5374,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1417,(R Z6410 u92 92),Z1417,Z1417⟩,⟨Z2435,Z7458,Z2435,Z2435⟩,Z3555⟩,⟨⟨Z822,Z5629,Z822,Z822⟩,⟨(R u64 Z1632 64),Z6678,(R u64 Z1632 64),(R u64 Z1632 64)⟩,Z2662,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4878,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1099,Z6022,Z1099,Z1099⟩,⟨(R u120 (R u104 Z2081 104) 120),(R Z6980 u88 88),(R u120 (R u104 Z2081 104) 120),(R u120 (R u104 Z2081 104) 120)⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z347 u87 87),(R (R Z5045 u62 62) u126 126),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1320,(R (R Z6254 u16 16) u92 92),Z1320,Z1320⟩,⟨(R u43 Z2250 43),(R (R Z7320 u16 16) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3382⟩,⟨⟨Z565,(R (R Z5419 u23 23) u87 87),Z565,Z565⟩,⟨Z1435,(R Z6460 u88 88),Z1435,Z1435⟩,⟨(R u113 Z2512 113),(R (R Z7568 u88 88) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3587⟩,⟨⟨Z923,Z5692,Z923,Z923⟩,⟨(R Z1755 u33 33),(R Z6766 u16 16),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2708 113),Z3817⟩⟩,⟨⟨⟨Z178,Z4942,Z178,Z178⟩,⟨Z1115,Z6096,Z1115,Z1115⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7020,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u64 Z3070 64)⟩,⟨⟨Z380,Z5251,Z380,Z380⟩,⟨Z1350,(R Z6312 u92 92),Z1350,Z1350⟩,⟨(R u45 Z2306 45),(R (R Z7341 u16 16) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3456⟩,⟨⟨(R Z616 u92 92),(R (R (R (R Z5519 u23 23) u62 62) u87 87) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u14 Z1533 14),Z6526,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u113 Z2551 113),(R (R Z7643 u88 88) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3637⟩,⟨⟨Z971,(R (R Z5786 u62 62) u126 126),Z971,Z971⟩,⟨Z1837,Z6809,Z1837,Z1837⟩,(R u120 Z2764 120),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3890,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z986 u81 81),(R (R Z5805 u62 62) u126 126),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1859 u40 40),(R Z6843 u92 92),(R Z1859 u40 40),(R Z1859 u40 40)⟩,Z2779⟩,⟨⟨Z188,(R (R Z4950 u62 62) u126 126),Z188,Z188⟩,⟨Z1130,Z6114,Z1130,Z1130⟩,⟨Z2174,(R Z7059 u16 16),Z2174,Z2174⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R u104 Z388 104),Z5284,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R Z1355 u92 92),Z6322,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2316 109),(R Z7362 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3464⟩,⟨⟨(R u14 Z688 14),(R (R Z5544 u23 23) u87 87),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R (R Z1571 u78 78) u126 126),(R Z6540 u92 92),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨(R u113 Z2556 113),(R Z7655 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4791,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1003,Z5867,Z1003,Z1003⟩,⟨(R Z1939 u97 97),(R Z6923 u16 16),(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u120 (R u104 Z2878 104) 120)⟩,⟨⟨(R u65 Z237 65),Z4979,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1223 u23 23) u56 56),Z6174,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u43 Z2218 43),(R (R Z7176 u16 16) u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u14 Z478 14),Z5345,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1403,Z6368,Z1403,Z1403⟩,⟨(R u109 Z2356 109),(R Z7429 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3521⟩,⟨⟨Z773,(R (R Z5576 u23 23) u87 87),Z773,Z773⟩,⟨(R (R Z1619 u87 87) u93 93),Z6612,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2617 113),(R Z7739 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3719⟩⟩,⟨⟨⟨Z88,Z4841,Z88,Z88⟩,⟨Z1042,(R Z5990 u92 92),Z1042,Z1042⟩,⟨(R Z2018 u40 40),(R Z6961 u92 92),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2982⟩,⟨⟨Z296,Z5023,Z296,Z296⟩,⟨Z1308,Z6220,Z1308,Z1308⟩,⟨(R u107 Z2239 107),Z7258,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3325⟩,⟨⟨(R u43 Z522 43),Z5384,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1423,Z6424,Z1423,Z1423⟩,⟨(R u49 Z2490 49),(R Z7503 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3564⟩,⟨⟨(R Z827 u78 78),Z5640,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u64 Z1643 64),Z6702,(R u64 Z1643 64),(R u64 Z1643 64)⟩,Z2669,Z3769⟩⟩,⟨⟨⟨Z158,(R (R Z4892 u62 62) u126 126),Z158,Z158⟩,⟨Z1104,(R Z6054 u88 88),Z1104,Z1104⟩,⟨(R u120 (R u104 Z2087 104) 120),(R Z6997 u92 92),(R u120 (R u104 Z2087 104) 120),(R u120 (R u104 Z2087 104) 120)⟩,(R u107 Z3033 107)⟩,⟨⟨(R Z352 u87 87),(R (R Z5206 u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1325,(R Z6276 u16 16),Z1325,Z1325⟩,⟨(R u107 Z2271 107),(R Z7327 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3399⟩,⟨⟨(R Z588 u16 16),Z5437,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1471 29),(R Z6478 u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2524 49),(R Z7588 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3596⟩,⟨⟨(R Z931 u81 81),Z5756,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1775,(R Z6777 u16 16),Z1775,Z1775⟩,(R u113 Z2719 113),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4745,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,(R (R Z5821 u62 62) u126 126),Z991,Z991⟩,⟨(R u104 Z1870 104),Z6853,(R u104 Z1870 104),(R u104 Z1870 104)⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z192,Z4958,Z192,Z192⟩,⟨Z1140,(R Z6130 u92 92),Z1140,Z1140⟩,⟨Z2178,Z7098,Z2178,Z2178⟩,Z3105⟩,⟨⟨(R u104 Z397 104),(R (R Z5301 u62 62) u126 126),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1360,Z6336,Z1360,Z1360⟩,⟨(R u109 Z2323 109),(R Z7368 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3489⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5552 u23 23) u87 87),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1576 29),(R Z6554 u92 92),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨Z2575,(R Z7660 u88 88),Z2575,Z2575⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4797 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1007,Z5943,Z1007,Z1007⟩,⟨(R Z1965 u40 40),(R Z6929 u16 16),(R Z1965 u40 40),(R Z1965 u40 40)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u14 Z249 14),Z4988,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1227 u56 56),Z6184,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u107 Z2226 107),(R Z7192 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3263⟩,⟨⟨Z495,Z5353,Z495,Z495⟩,⟨(R Z1409 u92 92),Z6382,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7444 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3545⟩,⟨⟨Z809,(R (R (R (R Z5586 u23 23) u62 62) u87 87) u126 126),Z809,Z809⟩,⟨(R Z1623 u87 87),Z6634,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R Z2650 u56 56),Z7778,(R Z2650 u56 56),(R Z2650 u56 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4860,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1091 u81 81) u87 87),Z6000,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u104 Z2029 104),Z6967,(R u104 Z2029 104),(R u104 Z2029 104)⟩,Z2992⟩,⟨⟨Z300,Z5031,Z300,Z300⟩,⟨Z1312,(R Z6236 u16 16),Z1312,Z1312⟩,⟨(R u43 Z2243 43),(R (R Z7295 u16 16) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3353⟩,⟨⟨(R u107 Z545 107),Z5394,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1427,Z6442,Z1427,Z1427⟩,⟨(R u49 Z2496 49),(R Z7526 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3574⟩,⟨⟨(R Z904 u17 17),Z5663,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z6719 u88 88),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,Z2674,Z3797⟩⟩,⟨⟨⟨Z162,(R (R Z4923 u23 23) u87 87),Z162,Z162⟩,⟨Z1108,Z6066,Z1108,Z1108⟩,⟨(R u120 (R u104 Z2092 104) 120),Z7004,(R u120 (R u104 Z2092 104) 120),(R u120 (R u104 Z2092 104) 120)⟩,(R u107 Z3042 107)⟩,⟨⟨Z359,(R (R Z5232 u23 23) u87 87),Z359,Z359⟩,⟨Z1333,Z6296,Z1333,Z1333⟩,⟨(R u107 Z2275 107),(R (R Z7332 u16 16) u88 88),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3432⟩,⟨⟨Z602,Z5485,Z602,Z602⟩,⟨(R u29 (R Z1490 u13 13) 29),(R Z6494 u92 92),(R u29 (R Z1490 u13 13) 29),(R u29 (R Z1490 u13 13) 29)⟩,⟨(R u49 Z2528 49),Z7600,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3616⟩,⟨⟨Z936,(R (R Z5766 u62 62) u126 126),Z936,Z936⟩,⟨(R Z1781 u97 97),Z6784,(R Z1781 u97 97),(R Z1781 u97 97)⟩,Z2731,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4770 u23 23) u87 87),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R (R Z5837 u62 62) u126 126),Z995,Z995⟩,⟨Z1879,(R Z6905 u88 88),Z1879,Z1879⟩,(R u120 Z2818 120)⟩,⟨⟨(R u1 Z200 1),(R (R Z4969 u23 23) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1144 u88 88),Z6142,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2203,(R Z7113 u88 88),Z2203,Z2203⟩,Z3211⟩,⟨⟨(R u65 Z434 65),(R (R Z5325 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z6344,Z1369,Z1369⟩,⟨(R u109 Z2328 109),Z7406,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3496⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R (R (R Z5564 u23 23) u62 62) u87 87) u126 126),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 Z1584 29),Z6572,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u49 Z2591 49),(R Z7688 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4821 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,Z5962,Z1019,Z1019⟩,⟨(R u104 Z1981 104),(R Z6936 u92 92),(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z2946⟩,⟨⟨Z263,(R (R Z5000 u62 62) u126 126),Z263,Z263⟩,⟨(R Z1278 u17 17),(R Z6194 u92 92),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u107 Z2230 107),(R Z7215 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u64 Z3283 64)⟩,⟨⟨Z505,(R (R Z5361 u62 62) u126 126),Z505,Z505⟩,⟨Z1414,(R Z6402 u88 88),Z1414,Z1414⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7454,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3550⟩,⟨⟨Z813,(R (R Z5615 u62 62) u126 126),Z813,Z813⟩,⟨Z1627,Z6646,Z1627,Z1627⟩,⟨(R Z2654 u56 56),Z7789,(R Z2654 u56 56),(R Z2654 u56 56)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4870,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1096,Z6014,Z1096,Z1096⟩,⟨(R u104 Z2077 104),(R Z6975 u88 88),(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z2996⟩,⟨⟨(R Z321 u23 23),(R (R Z5040 u62 62) u126 126),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1317,(R Z6244 u16 16),Z1317,Z1317⟩,⟨(R u43 Z2247 43),(R Z7303 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3375⟩,⟨⟨(R u107 Z557 107),(R (R Z5410 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1432,(R (R Z6454 u88 88) u92 92),Z1432,Z1432⟩,⟨(R u113 Z2507 113),Z7535,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3582⟩,⟨⟨(R Z908 u17 17),(R (R Z5685 u62 62) u126 126),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨Z1742,Z6728,Z1742,Z1742⟩,(R u49 Z2688 49),Z3811⟩⟩,⟨⟨⟨Z167,Z4936,Z167,Z167⟩,⟨Z1112,Z6076,Z1112,Z1112⟩,⟨(R u104 Z2097 104),Z7009,(R u104 Z2097 104),(R u104 Z2097 104)⟩,(R u64 Z3063 64)⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z5240,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1341,Z6306,Z1341,Z1341⟩,⟨(R u45 Z2298 45),(R (R Z7338 u16 16) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3452⟩,⟨⟨Z613,(R (R Z5513 u23 23) u87 87),Z613,Z613⟩,⟨(R u29 (R u14 Z1525 14) 29),Z6514,(R u29 (R u14 Z1525 14) 29),(R u29 (R u14 Z1525 14) 29)⟩,⟨(R u49 Z2532 49),Z7608,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3632⟩,⟨⟨(R Z960 u17 17),(R (R Z5777 u62 62) u126 126),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u107 Z1815 107),Z6797,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2757 u56 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4785 u23 23) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,(R (R Z5855 u62 62) u126 126),Z999,Z999⟩,⟨(R u45 Z1892 45),(R Z6919 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2839 u87 87)⟩,⟨⟨(R u65 Z226 65),(R (R Z4973 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1213,Z6158,Z1213,Z1213⟩,⟨(R u43 Z2212 43),Z7140,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3248⟩,⟨⟨(R u14 Z466 14),(R (R Z5333 u23 23) u87 87),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1385,Z6358,Z1385,Z1385⟩,⟨(R u45 (R u14 Z2333 14) 45),Z7419,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3503⟩,⟨⟨Z756,(R (R Z5571 u23 23) u87 87),Z756,Z756⟩,⟨Z1604,Z6586,Z1604,Z1604⟩,⟨(R u113 Z2605 113),(R Z7734 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z5978,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1988,Z6946,Z1988,Z1988⟩,(R Z2971 u62 62)⟩,⟨⟨Z283,Z5015,Z283,Z283⟩,⟨(R Z1304 u81 81),Z6206,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u107 Z2235 107),Z7246,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3320⟩,⟨⟨(R Z510 u78 78),Z5376,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1418,Z6414,Z1418,Z1418⟩,⟨(R (R Z2457 u16 16) u40 40),Z7459,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3557⟩,⟨⟨Z823,(R (R Z5630 u62 62) u126 126),Z823,Z823⟩,⟨(R u64 Z1634 64),Z6682,(R u64 Z1634 64),(R u64 Z1634 64)⟩,Z2663,Z3763⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1100,Z6036,Z1100,Z1100⟩,⟨(R u120 (R u104 Z2083 104) 120),Z6983,(R u120 (R u104 Z2083 104) 120),(R u120 (R u104 Z2083 104) 120)⟩,(R u43 Z3009 43)⟩,⟨⟨Z348,(R (R Z5049 u62 62) u126 126),Z348,Z348⟩,⟨Z1321,(R (R Z6256 u16 16) u92 92),Z1321,Z1321⟩,⟨(R u43 Z2251 43),(R Z7321 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3388⟩,⟨⟨Z573,(R (R Z5425 u23 23) u87 87),Z573,Z573⟩,⟨Z1437,(R Z6464 u88 88),Z1437,Z1437⟩,⟨(R u113 Z2515 113),(R Z7569 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3589⟩,⟨⟨Z924,(R (R Z5696 u62 62) u126 126),Z924,Z924⟩,⟨(R Z1756 u33 33),(R (R Z6767 u16 16) u88 88),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u113 Z2712 113),Z3818⟩⟩,⟨⟨⟨Z184,Z4944,Z184,Z184⟩,⟨Z1126,Z6102,Z1126,Z1126⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7029,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3080⟩,⟨⟨Z381,(R (R Z5256 u62 62) u126 126),Z381,Z381⟩,⟨Z1351,Z6314,Z1351,Z1351⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7344 u16 16),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3458⟩,⟨⟨(R Z617 u92 92),(R (R Z5520 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1556,(R Z6533 u92 92),Z1556,Z1556⟩,⟨(R u113 Z2552 113),(R (R Z7647 u88 88) u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩,⟨⟨Z982,(R (R Z5788 u62 62) u126 126),Z982,Z982⟩,⟨Z1841,(R (R Z6819 u88 88) u92 92),Z1841,Z1841⟩,Z2770,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26849 ok26849)
